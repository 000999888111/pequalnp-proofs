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
namespace PEqualNP.Outside.V_meta_125023__k15_aux
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def j9:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j9 k (nu - 1) (insert z av))
def m7:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m7 u (un - 1) (insert z d) av)
def Es (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def p8 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Es bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i6:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (p8 bop uop false s z s'/\i6 nu zs s') \/
   (0 < nu/\p8 bop uop true s z s'/\i6 (nu - 1) zs s')
variable {bop uop goal}
lemma B5 {k d nu2:ℕ} {av:ad α} (h:j9 bop uop goal k d av) (f:d<=nu2) :
  j9 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma H4 {k n d nu2:ℕ} {av:ad α} (h:j9 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):j9 bop uop goal n nu2 av:=by
 have h1:j9 bop uop goal k nu2 av:=B5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D7 {k nu:ℕ} {av1 av2:ad α} (h:j9 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  j9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma U1 {u un:ℕ} {d av1 av2:ad α}
  (h:m7 bop uop u un d av1) (f:av2 ⊆ av1):m7 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ds {u un m mn:ℕ} {d av:ad α}
  (hr:m7 bop uop u un d av) (hb:j9 bop uop goal m mn av) :
  j9 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B5 (D7 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma De {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av) :
 m7 bop uop (u+1) un d av:=inl h
lemma Dg {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m7 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dh {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m7 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Db {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m7 bop uop u un h s) (hs:p8 bop uop isU s z s') :
  m7 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using U1 (Dg hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using U1 (Dh hr ha hz) (ce z e)
lemma Dc {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i6 bop uop goal d zs s) (g:d<=nu2) :
  i6 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dq {k nu:ℕ} {av:ad α} (h:j9 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i6 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Dc i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Cx {nu:ℕ} {zs:W α} {s:ad α} (h:i6 bop uop goal nu zs s) :
  j9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D7 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D7 hb f⟩)
lemma o2 {nu:ℕ} {zs:W α} {s:ad α} (h:i6 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Uc (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i6 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Ud (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i6 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma U7 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i6 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o2 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o2 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def H0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Es bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H0 bop uop false ls s z s'/\n2 nu z zs s') \/
   (0 < nu/\H0 bop uop true ls s z s'/\n2 (nu - 1) z zs s')
variable {bop uop goal}
lemma n6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n2 bop uop goal nu ls zs s) :
  i6 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Uj {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Vl {k j:ac} {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:p8 bop uop k s0 z1 s1) (h2:p8 bop uop j s1 z2 s2)
  (v:¬ H0 bop uop j z1 s1 z2 s2) :
  (∃ s' ⊆ s0,p8 bop uop k s' z1 s2) \/
  (z2 < z1/\∃ sm,p8 bop uop j s0 z2 sm/\p8 bop uop k sm z1 s2):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[Finset.mem_union,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[Finset.mem_union];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def E5:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E5 xs ys)
 | _,_=>False
lemma Ui (d:W ℕ) {xs ys:W ℕ} (h:E5 xs ys) :
  E5 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Vx:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E5 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[List.eq_nil_of_length_eq_zero h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def q4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (p8 bop uop false s0 z sm/\q4 bop uop un zs sm s) \/
   (0 < un/\p8 bop uop true s0 z sm/\q4 bop uop (un - 1) zs sm s)
lemma Uv {u1 u2:ℕ} {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:q4 bop uop u1 p s0 s1) (h2:q4 bop uop u2 q s1 s2) :
  q4 bop uop (u1+u2) (p++q) s0 s2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Vm {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:q4 bop uop un p s0 s1) (h2:p8 bop uop isU s1 z s2) :
  q4 bop uop (un+isU.toNat) (p++[z]) s0 s2:=by
 apply Uv h1
 cases isU with
 | false=>exact ⟨s2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨s2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Tu {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:q4 bop uop u1 p s0 s1) (h2:i6 bop uop goal u2 q s1) :
  i6 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Uf {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:q4 bop uop un p s0 s) :
  m7 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 s2:ad ℕ),
   m7 bop uop u un0 e s1->q4 bop uop un1 p s1 s2 ->
   m7 bop uop (u+p.length) (un0+un1) e s2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Db hr i;have d:=ih (u+1) un0 un1 sm s2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Db hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm s2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Tx:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  q4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\q4 bop uop d L f e/\p8 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Ut {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i6 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i6 bop uop goal m ys s')->¬ E5 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   q4 bop uop h l s0 s ->
   i6 bop uop goal f k s ->
   n2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    p8 bop uop n s z2 d ->
    i6 bop uop goal i k d ->
    H0 bop uop n (l.getLastD 0) s z2 d /\
    n2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:H0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Tx prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Vl zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:m7 bop uop prev_rev.reverse.length zf ze s' :=
        U1 (Uf hs0 u) hs'sub
       have w:i6 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:j9 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Cx w
       have zi:j9 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B5 (Ds zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Dq zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i6 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i6 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i6 bop uop goal m ys s0 :=
        Dc (Tu u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E5 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Ui prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':q4 bop uop (h+n.toNat) (l++[z2]) s0 d:=Vm x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Vp {k nu:ℕ} {g:ad ℕ} (h:j9 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Dq h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i6 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i6 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i6 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Vx t (fun xs=>∃ s ⊆ g,i6 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Ut hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Xg {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Xq {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Tr {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Xg L f c h1 h2
lemma w6 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Xq L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Xi {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma M7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Em {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma g8 (a b:ℕ):land a b=a&&&b:=rfl
lemma i4 (a b:ℕ):lor a b=a|||b:=rfl
lemma q5 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g1 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma O6 (x l:ℕ):c0 x l=(x/64^l) % 64:=by
 unfold c0;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o7 (x:ℕ):c0 x 0=x % 64:=by rw[O6];simp
lemma o6 (x l:ℕ):c0 x (l+1)=c0 (x/64) l:=by
 rw[O6,O6,Nat.div_div_eq_div_mul,cn,co]
lemma s8 (x y l:ℕ):c0 (x&&&y) l=c0 x l&&&c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o8 (x y l:ℕ):c0 (x|||y) l=c0 x l|||c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma U4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l+c0 y l < 64) ->
  x+y < 64^L/\∀ l < L,c0 (x+y) l=c0 x l+c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o7] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c0 (x/64) l+c0 (y/64) l < 64:=fun l hl=>by
   simpa[o6] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o7,o7,o7,g]
    | succ l=>rw[o6,o6,o6,h];exact f l (dc hl)
lemma l6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 y l<=c0 x l) ->
  x - y < 64^L/\∀ l < L,c0 (x - y) l=c0 x l - c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o7] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c0 (y/64) l<=c0 (x/64) l:=fun l hl=>by
   simpa[o6] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c0 b l<=c0 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o7,o7,o7,f]
  | succ l=>rw[o6,o6,o6,i];exact e l (dc hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def k6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k6 K rest
lemma s3:∀ (L x:ℕ),x < 64^L ->
  (x&&&f6 L=f6 L<->∀ l < L,32<=c0 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f6]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f6;have hm:(32+64*f6 L) % 64=32:=by omega
  have hd:(32+64*f6 L)/64=f6 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o7];exact h0
    | succ l=>rw[o6];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma M9 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  k6 K d < 64^d.length /\
  ∀ l < d.length,c0 (k6 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k6;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o7];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o6];have g:((32+K - p.2)+64*k6 K e)/64=k6 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma r9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma X5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma P0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Wd {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Vc {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Vo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma We {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Wj {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma q7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n3:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n3 n
lemma V4 (L:ℕ):n3 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n3;rw[cn,co];omega
lemma G3 (L l:ℕ) (hl:l < L):c0 (n3 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n3
  cases l with
  | zero=>rw[o7];omega
  | succ l =>
   rw[o6];have d:(1+64*n3 L)/64=n3 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Tw (L:ℕ):f6 L=32*n3 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f6 n3;rw[ih];omega
lemma Vg (L:ℕ):shiftRight (f6 L) 5=n3 L:=by
 change (f6 L)>>>5=n3 L;rw[Nat.shiftRight_eq_div_pow,Tw];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H7 (x y l:ℕ):c0 (x^^^y) l=c0 x l^^^c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Dz {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dm:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l=c0 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o7] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o6] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Wk {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Wr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V7 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma V3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V7 (a&&&b) a
lemma Dn (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact V3 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g0 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j3 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ej (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma q3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Di {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j3 M' av (a&&&M')) (hb:j3 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j3 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r0] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y5 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y5 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Dj {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j3 M' av (a&&&M')) (hz:z ∈ g0 M a) :
  j3 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g0 M' a'):=by
 simp only[g0,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[H1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def f9 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma s7 (M' w:ℕ):f9 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f9;simp
lemma Cv {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i6 (e7 M) (g0 M) f nu zs s ->
   (∀ w ∈ s,j3 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f9 M' w=true)).card<=zs.length /\
    j9 (e7 M') (g0 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:f9 M' f=false:=by
   cases h:f9 M' f
   . rfl
   . rcases (s7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>f9 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j3 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>f9 M' w=true)).card <=
      (d.filter (fun w=>f9 M' w=true)).card +
      (if f9 M' a=true then 1 else 0)+(if f9 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>f9 M' w=true))
      (d.filter (fun w=>f9 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>f9 M' w=true)).card <=
       (if f9 M' a=true then 1 else 0)+(if f9 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>f9 M' w=true)).card =
      (d.filter (fun w=>f9 M' w=true)).card+(if f9 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:f9 M' a=true->f9 M' b=true->f9 M' z=true:=by
     intro j l;rw[s7] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:f9 M' a=true\/f9 M' b=true\/f9 M' z=true
    . have i:j3 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (s7 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q3,h0];left;simp
           . rw[r0,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q3,h1,bo,bn,cm];exact p
           . rw[r0,h1,bl,y5 (by rw[bn,cm])];right;left;rfl
       . rcases (s7 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q3,h0];left;simp
           . rw[r0,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q3,h1,bn,cm];exact k
           . rw[r0,h1,y5 (by rw[bn,cm])];right;left;rfl
       . rcases (s7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j3 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:f9 M' a<;>cases l:f9 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':f9 M' a=false:=df.mpr j;have hfb':f9 M' b=false:=df.mpr l;have hfz':f9 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Di av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j3 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j3 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:f9 M' z=f9 M' a:=by
     rw[zb,Bool.eq_iff_iff,s7,s7,H1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>f9 M' w=true)).card <=
      (d.filter (fun w=>f9 M' w=true)).card+(if f9 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if f9 M' a=true then {a} else ∅)
      (d.filter (fun w=>f9 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>f9 M' w=true)).card =
      (d.filter (fun w=>f9 M' w=true)).card+(if f9 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:f9 M' a=true
    . have i:j3 M' av (z&&&M'):=by
       rcases (s7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j3 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B5 hb' (by omega)⟩
    . rcases Dj z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j3 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j3 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def v5:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*v5 l
lemma W8 (l:W ac) (i:ℕ):(v5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[v5]
 | cons b l ih =>
  cases i with
  | zero=>simp only[v5,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[v5];cases b
   . simp
   . simp;omega
lemma P6 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q2 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q1 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma iS (d:W (ℕ×ℕ)) (w:ℕ):q2 d w=v5 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q2 tl w))) (Nat.mul 2 (q2 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[P6,ih,bL,v5];cases w.testBit pq.1<;>simp
lemma iR (d:W (ℕ×ℕ)) (w:ℕ):q1 d w=v5 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q1 tl w))) (Nat.mul 2 (q1 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[P6,ih,bL,v5];cases w.testBit pq.2<;>simp
lemma Dx {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma q9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q2 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[iS,W8,Dx]
lemma q8 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q1 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[iR,W8,Dx]
lemma Ya (d:W (ℕ×ℕ)) (a b:ℕ):q2 d (a&&&b)=q2 d a&&&q2 d b:=by
 apply aw;intro r;rw[ar,q9,q9,q9];split_ifs<;>simp
lemma Yr (d:W (ℕ×ℕ)) (a b:ℕ):q2 d (a|||b)=q2 d a|||q2 d b:=by
 apply aw;intro r;rw[au,q9,q9,q9];split_ifs<;>simp
lemma Xw (d:W (ℕ×ℕ)) (a b:ℕ):q1 d (a&&&b)=q1 d a&&&q1 d b:=by
 apply aw;intro r;rw[ar,q8,q8,q8];split_ifs<;>simp
lemma Yg (d:W (ℕ×ℕ)) (a b:ℕ):q1 d (a|||b)=q1 d a|||q1 d b:=by
 apply aw;intro r;rw[au,q8,q8,q8];split_ifs<;>simp
lemma Yb {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q2 d (M^^^a)=(2^d.length - 1)^^^q2 d a:=by
 apply aw;intro r;rw[ay,ax,q9,q9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Xx {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q1 d (M^^^a)=(2^d.length - 1)^^^q1 d a:=by
 apply aw;intro r;rw[ay,ax,q8,q8]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def X1 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>X1 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!X1 (p,q)).map fun q=>(p,q))
lemma V2 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ r5 M d cells<->pq ∈ H9 M d cells:=by
 simp only[r5,H9,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:X1 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma W3 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ r5 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[V2] at e;simp only[H9,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure H where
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
structure g2 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive n5 where
 | nil:n5
 | cons:H->ℕ->n5->n5
inductive e5 where
 | nil:e5
 | cons:H->ℕ->ℕ->e5->e5
inductive d5 where
 | nil:d5
 | cons:H->ac->ℕ->d5->d5
section FastEval
def g7 (n:ℕ) (f:ℕ->ac):ac:=f n
def M0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f1 (n:ℕ) (f:ℕ->ac):g7 n f=f n:=rfl
lemma Y5 {α:Type} (n:ℕ) (f:ℕ->α):M0 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma z6 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f7 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f8 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def h7 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def z8 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Yc (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only[g1];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Xl (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z8 ls a s=true:=by
 unfold z8;simp only[g1];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o3 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only[g1]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e6 (d:ac) (w:H):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c6 (d:ac) (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z3 (d:ac):c6 d []=0:=rfl
lemma n7 (d:ac) (w:H) (ws:W H):c6 d (w::ws)=(e6 d w)|||c6 d ws:=rfl
lemma y6 (d:ac) (l1 l2:W H):c6 d (l1++l2)=c6 d l1|||c6 d l2:=by
 induction l1 with
 | nil=>simp[z3]
 | cons x xs ih=>simp[n7,ih,bk]
lemma W0 (d:ac) (l:W H):c6 d l.reverse=c6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,y6,ih,n7,n7,z3,cs,bl]
lemma l7 (d:ac) (ws:W H) (r:ℕ) :
  (c6 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[z3]
 | cons w ws ih=>simp[n7,ih]
def a8 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b4 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E7 (d:ac):W H->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E7 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,s2::_=>lor (e6 d w2) s2::e
  | _,[]=>[0]
lemma Wv (d:ac):∀ ws:W H,
  E7 d ws=match ws with | []=>[] | _::tl=>c6 d tl::E7 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E7
   simp only[ih];rfl
lemma m1 (ws:W H):a8 ws=c6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a8 ws)=lor w.s0 (c6 false ws);rw[ih]
lemma j2 (ws:W H):b4 ws=c6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b4 ws)=lor w.s1 (c6 true ws);rw[ih]
def q0:W H->n5
 | []=>.nil
 | w::tl=>.cons w (a8 tl) (q0 tl)
def f3:W H->e5
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (a8 tl) (f3 tl)
def E4 (l:n5):W H:=n5.rec (motive:=fun _=>W H) [] (fun w _ _ ih=>w::ih) l
def k9 (l:e5):W H:=e5.rec (motive:=fun _=>W H) [] (fun w _ _ _ ih=>w::ih) l
lemma V1 (ws:W H):E4 (q0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E4 (q0 tl)=w::tl;rw[ih]
lemma i9 (ws:W H):k9 (f3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f3 tl)=w::tl;rw[ih]
def Y4 (ws:W H) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma P2 (ws:W H) (k:ℕ->e5->ac) :
  Y4 ws k=k (a8 ws) (f3 ws):=by
 have go:∀ (l:W H) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a8 l) (b4 l) (f3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f4 (ck:H->ac):W H->d5
 | []=>.nil
 | w::tl=>.cons w (ck w) (b4 tl) (f4 ck tl)
def k5 (l:d5):W H:=d5.rec (motive:=fun _=>W H) [] (fun w _ _ _ ih=>w::ih) l
lemma m2 (ck:H->ac) (ws:W H):k5 (f4 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k5 (f4 ck tl)=w::tl;rw[ih]
def Y1 (pz h:ℕ) (ws:W H) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma O7 (pz d:ℕ) (ws:W H) (k:ℕ->d5->ac) :
  Y1 pz d ws k=k (a8 ws) (f4 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W H) (k2:ℕ->ℕ->d5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (a8 l) (b4 l) (f4 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f4]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def X0 (ws:W H) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Ea (ws:W H) (k:ℕ->d5->ac) :
  X0 ws k=k (a8 ws) (f4 (fun _=>false) ws):=by
 have go:∀ (l:W H) (k2:ℕ->ℕ->d5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (a8 l) (b4 l) (f4 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def P5 (ws:W H) (k:ℕ->n5->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n5->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P1 (ws:W H):∀ k,P5 ws k=k (a8 ws) (q0 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change P5 tl _=_;rw[ih];rfl
def f5:W H->ℕ
 | []=>0
 | w::tl=>w.s1|||f5 tl
def e0:W H->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f5 tl)|||e0 tl
lemma H6 (l1 l2:W H):f5 (l1++l2)=f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih,bk]
lemma O3 (l1 l2:W H):e0 (l1++l2)=(f5 l1&&&f5 l2)|||e0 l1|||e0 l2:=by
 induction l1 with
 | nil=>simp[f5,e0]
 | cons w tl ih =>
  simp only[ci,e0,f5,H6,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f5 tl).testBit r<;>cases (f5 l2).testBit r<;>cases (e0 tl).testBit r<;>cases (e0 l2).testBit r<;>rfl
lemma N9 (l:W H):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H6,ih];simp[f5,bl]
lemma W5 (l:W H):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,O3,N9,ih];simp only[f5,e0,cs,Nat.and_zero];rw[bo,bl]
lemma W6 (ws:W H) (r:ℕ) :
  (f5 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih]
lemma G4 (ws:W H) (r:ℕ) :
  (e0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e0,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[W6,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[W6,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r3 (ws:W H) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma s9 (ws:W H):∀ s d k,
  r3 ws s d k=k (s|||f5 ws) (d|||(s&&&f5 ws)|||e0 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r3,f5,e0]
 | cons w tl ih =>
  intro s d k;change r3 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f5,i4,bk]
  . simp only[f5,e0,i4,g8];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f5 tl).testBit r<;>cases (e0 tl).testBit r<;>rfl
def Ek (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Wm (ws:e5):∀ s d k,Ek ws s d k=r3 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m3 (d:ℕ) (w:H):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def v6 (d:ℕ) (w:H):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n4 (d:ℕ):W H->ℕ
 | []=>0
 | w::tl=>v6 d w|||n4 d tl
lemma N6 (d:ℕ) (l1 l2:W H) :
  n4 d (l1++l2)=n4 d l1|||n4 d l2:=by
 induction l1 with
 | nil=>simp[n4]
 | cons w tl ih=>simp[n4,ih,bk]
lemma V0 (d:ℕ) (l:W H):n4 d l.reverse=n4 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,N6,ih];simp[n4,bl]
lemma Vs (d:ℕ) (ws:W H) (r:ℕ) :
  (n4 d ws).testBit r=ws.any (fun w=>(v6 d w).testBit r):=by
 induction ws with
 | nil=>simp[n4]
 | cons w tl ih=>simp[n4,ih]
def n8 (d:ℕ) (ws:W H) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma O2 (d:ℕ) (ws:W H):∀ e k,
  n8 d ws e k=(ws.all (m3 d)&&k (e|||n4 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n8,n4]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (n8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (n8 d tl (lor e w.a0) k) (n8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g1,ih,all_cons,m3,v6,n4,i4,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def I2 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Wl (d:ℕ) (ws:e5):∀ e k,I2 d ws e k=n8 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (I2 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (I2 d tl (lor e w.a0) k) (I2 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def k7 (f:ℕ) (ws:W H):ac:=r3 ws 0 0 fun _ d=>let e:=xor f d;n8 e ws 0 fun g=>beq g f
lemma H5 (d:ℕ) (ws:W H) :
  k7 d ws=(ws.all (m3 (d^^^e0 ws))&&beq (n4 (d^^^e0 ws) ws) d):=by
 unfold k7;rw[s9,O2];simp
def V5 (k h g f:ℕ) (i j:W H) (e:e5):ac :=
 r3 i g 0 fun s1 d1 =>
 r3 j s1 d1 fun s2 d2 =>
 Ek e s2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n8 d i l fun c1 =>
    n8 d j c1 fun c2 =>
    I2 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def z9 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W H):W H:=e.reverse++(f.reverse++d)
lemma M8 (g:ℕ) (nw:H) (e f:W H) (d:e5) :
  V5 g nw.s0 nw.s1 nw.a0 e f d =
   k7 g (nw::e4 e f (k9 d)):=by
 unfold V5;rw[s9,s9,Wm,s9,H5]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e0 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e0 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (k9 d))|||e0 (k9 d))) =
   e0 (nw::e4 e f (k9 d)):=by
  simp only[e4,e0,O3,H6,W5,N9];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f5 (k9 d)).testBit r<;>cases (e0 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e4 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e4 e f (k9 d))
 simp only[g1,Wl,O2,e4,all_cons,all_append,all_reverse,
  m3,v6,n4,N6,V0,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def W9 (ws:d5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Dw (ws:d5):∀ s d k,W9 ws s d k=r3 (k5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def y9 (d:ℕ) (ws:d5) (e:ℕ) (k:ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Dv (d:ℕ) (ws:d5):∀ e k,y9 d ws e k=n8 d (k5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (y9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (y9 d tl (lor e w.a0) k) (y9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def M4 (j m k l:ℕ) (e:H) (h i:W H) (f:d5):ac :=
 r3 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r3 i s1 d1 fun s2 d2 =>
 W9 f s2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (n8 d h (lor g e.s0) fun c1 =>
      n8 d i c1 fun c2 =>
      y9 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (n8 d h (lor g e.a0) fun c1 =>
      n8 d i c1 fun c2 =>
      y9 d f c2 fun c3=>beq c3 j)
     (n8 d h (lor g e.s1) fun c1 =>
      n8 d i c1 fun c2 =>
      y9 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y3 (i:ℕ) (nw d:H) (f g:W H) (e:d5) :
  M4 i nw.s0 nw.s1 nw.a0 d f g e =
   k7 i (nw::d::e4 f g (k5 e)):=by
 unfold M4;rw[s9,s9,Dw,s9,H5]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f5 f)|||e0 f) |||
    ((lor nw.s1 d.s1|||f5 f)&&&f5 g)|||e0 g) |||
    (((lor nw.s1 d.s1|||f5 f)|||f5 g)&&&f5 (k5 e))|||e0 (k5 e))) =
   e0 (nw::d::e4 f g (k5 e)):=by
  simp only[e4,e0,f5,O3,H6,W5,N9,g8,i4];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f5 f).testBit r <;>
  cases (e0 f).testBit r<;>cases (f5 g).testBit r<;>cases (e0 g).testBit r <;>
  cases (f5 (k5 e)).testBit r<;>cases (e0 (k5 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (nw::d::e4 f g (k5 e)) from congrArg (i^^^·) j]
 set h:=i^^^e0 (nw::d::e4 f g (k5 e))
 simp only[g1,Dv,O2,e4,all_cons,all_append,all_reverse,
  m3,v6,n4,N6,V0,i4,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def M3 (k h g f:ℕ) (i j:W H) (e:d5):ac :=
 r3 i g 0 fun s1 d1 =>
 r3 j s1 d1 fun s2 d2 =>
 W9 e s2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n8 d i l fun c1 =>
   n8 d j c1 fun c2 =>
   y9 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma M1 (g:ℕ) (nw:H) (e f:W H) (d:d5) :
  M3 g nw.s0 nw.s1 nw.a0 e f d =
   k7 g (nw::e4 e f (k5 d)):=by
 unfold M3;rw[s9,s9,Dw,s9,H5]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e0 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e0 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (k5 d))|||e0 (k5 d))) =
   e0 (nw::e4 e f (k5 d)):=by
  simp only[e4,e0,O3,H6,W5,N9];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f5 (k5 d)).testBit r<;>cases (e0 (k5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e4 e f (k5 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e4 e f (k5 d))
 simp only[g1,Dv,O2,e4,all_cons,all_append,all_reverse,
  m3,v6,n4,N6,V0,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def X6 (d:ℕ) (ws:W H)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 List.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   Bool.rec
    (Bool.rec
     (Bool.rec
      (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Eb (d:ℕ) (ws:W H) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  X6 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m3 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W H) (f:W H) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m3 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m3 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g1,↓reduceIte] using this
       . simp only[ci,Nat.beq,g1];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold X6;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B9 (z:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Ys (z:ℕ) (ws:W H):B9 z ws=(ws.map H.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (B9 z xs) true (beq z x.tt)=_;rw[g1,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def r4 (d z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec (Bool.rec true false (B9 z ws)) false (beq z d)) false (beq z 0)
def n0 (z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec true false (B9 z ws)) false (beq z 0)
def n1 (d z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec true false (B9 z ws)) false (beq z d)
lemma Dy {d z:ℕ} {ws:W H} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map H.tt) :
  r4 d z ws=true:=by
 unfold r4;simp only[g1,Ys]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map H.tt).contains z=false:=by
  cases h:(ws.map H.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Ug {d z:ℕ} {ws:W H} (h:r4 d z ws=true) :
  n0 z ws=true:=by
 unfold r4 at h;unfold n0;simp only[g1] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B9 z ws<;>simp_all
lemma Up {d z:ℕ} {ws:W H} (h:r4 d z ws=true) :
  n1 d z ws=true:=by
 unfold r4 at h;unfold n1;simp only[g1] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B9 z ws<;>simp_all
def i1 (xs d:W H) (k:W H->ac):ac:=List.rec (motive:=fun _=>W H->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma j8 (xs:W H):∀ d k,i1 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i1 xs (x::d) k=_;rw[ih];simp
def t1 (d:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Eh (d:ℕ) (ws:W H):t1 d ws=(ws.map H.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[t1];rfl
  | cons _ _=>simp[t1]
def t5 (nb:ac) (d e:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x3 (nb:ac) (f d e:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g5 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma v4 (ws:W H):g5 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g5 _+1=_+1;rw[ih]
def i7 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def i8 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def X7 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (l j:W H):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a8 l) (a8 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i1 l j fun r =>
        let nw:H:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let h:=sub f a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (r4 k tt ws))
    (beq (land f d) d))
  (z8 ls a.tt tt)
def B8 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W H->ac) (ws:W H):W H->W H->ac:=fun l f=>List.rec (motive:=fun _=>W H->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (X7 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G9 (t e d pz:ℕ) (n:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (q k:ℕ) (p s:W H) (l:n5) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i7 d tt i j h g o a b fun nw=>i1 s (E4 l) fun m=>i1 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n0 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H2 (o u e d pz:ℕ) (n:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (s k:ℕ) (q t:W H) (l:n5) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;i8 d tt i j h g p a b fun nw=>i1 t (E4 l) fun m=>i1 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H)
  (p:n5) (f:W H) (e:ℕ):ac :=
 n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H2 o n g d pz j ws a b k h f l i tt) (h7 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G9 n g d pz j ws a b k h f l i tt) (h7 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E2 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (u:ac) (a b:H) (z2 y:ℕ) (z z0:W H) (t:n5) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:H->W H->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i7 e tt o v n l x a b fun nw =>
       i1 z0 (E4 t) fun m=>i1 z m fun r=>k nw r)
      (i8 e tt o v n l x a b fun nw =>
       i1 z0 (E4 t) fun m=>i1 z m fun r=>k nw r)
      u)
    (Bool.rec (n0 tt ws) (n1 z1 tt ws) u)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let g:=sub (sub i a.c) b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (Bool.rec false
    (let p:=sub i b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (Bool.rec false
    (let q:=sub i a.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def O4 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (t:n5) (i:W H) (g:ℕ):ac:=n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E2 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (h7 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E2 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (h7 ls a.tt b.tt tt))) r [] g)) t i g
def z4 (ls:ℕ)
  (n o:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (l2:e5):ac :=
 let q (a:H) (f:W H) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:H) (f:W H) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:H) (f:W H) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:H) (f:W H) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:H) (f:W H) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e5.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def u9 (ls:ℕ)
  (k l:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac)
  (l1:d5):ac :=
 let n (a:H) (ka:ac) (e:W H) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:H) (ka:ac) (e:W H) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:H) (ka:ac) (e:W H) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:H) (ka:ac) (e:W H) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:H) (ka:ac) (e:W H) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d5.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H8 (d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (n o:W H) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i7 d tt f i h e l a b fun nw=>i1 o (k5 j) fun m=>i1 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n0 tt ws)
def I1 (l d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (o p:W H) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;i8 d tt f i h e n a b fun nw=>i1 p (k5 j) fun m=>i1 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 l tt ws)
def B6 (s f e:ℕ) (p:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (o q:W H) (k:d5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i7 e tt n t h g l a b fun nw=>i1 q (k5 k) fun m=>i1 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n0 tt ws)) (M4 s h g l d o q k)) (z9 s j h l d.s0 d.a0)) (beq (land i f) f)
def B7 (t s f e:ℕ) (p:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (o q:W H) (k:d5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i8 e tt n u h g l a b fun nw=>i1 q (k5 k) fun m=>i1 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 t tt ws)) (M4 s h g l d o q k)) (z9 s j h l d.s0 d.a0)) (beq (land i f) f)
def W4 (l f e:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (q s:W H) (j:d5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i7 e tt i n h g o a b fun nw=>i1 s (k5 j) fun m=>i1 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n0 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def W7 (n l f e:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (s t:W H) (j:d5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;i8 e tt i o h g p a b fun nw=>i1 t (k5 j) fun m=>i1 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D3 (m e d pz:ℕ) (i:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (k f:ℕ) (j l:W H) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H8 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D6 (j n e d pz:ℕ) (i:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (l f:ℕ) (k m:W H) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (I1 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def N3 (l e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (s p:ℕ) (q r:W H) (i:d5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B6 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H8 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def N4 (k m e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (t q:ℕ) (r s:W H) (i:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (B7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (I1 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o4 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (s r:ℕ) (p q:W H) (h:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (W4 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B6 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B6 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H8 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o5 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (t s:ℕ) (q r:W H) (h:d5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (W7 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (B7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (B7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (I1 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def X9 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D3 l e d pz h ws a b j f i k g tt)
       (N3 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (N3 l e d pz h ws a b a j f i k g tt)
       (o4 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Y3 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D6 i m e d pz h ws a b k f j l g tt)
       (N4 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (N4 i m e d pz h ws a b a k f j l g tt)
       (o5 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def V8 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W H->ac) (ws:W H) (l1:d5):ac :=
 let dA:=D3 s o k pz r ws
 let dO:=D6 v s o k pz r ws
 let m (a:H) (e:W H) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:H) (e:W H) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:H) (e:W H) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:H) (e:W H) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:H) (e:W H) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d5.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E8 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (l1d:d5):ac :=
 Bool.rec
  (let ck (w:H):=beq (land (sub pz w.c) h) h
   let drA:=D3 m h e pz l ws
   let drO:=D6 n m h e pz l ws
   let doA:=X9 m h e pz l ws
   let doO:=Y3 n m h e pz l ws
   r3 ws 0 0 fun _ d =>
   X6 (xor m d) ws
    (Y1 pz h ws fun _ p=>u9 ls doA doO p)
    (fun v1 =>
     u9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     u9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (V8 n m h e ls pz l ws l1d))
  (Y1 pz h ws fun _ p =>
   u9 ls (o4 m h e pz true l ws) (o5 n m h e pz true l ws) p)
  (beq o m)
def G6 (j g e pz:ℕ) (s:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (u p:ℕ) (q t:W H) (k:d5) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 Bool.rec false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (i7 e tt l o h f n a b fun nw =>
        i1 t (k5 k) fun m=>i1 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n0 tt ws))
      (M3 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G8 (u j g e pz:ℕ) (s:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (v p:ℕ) (q t:W H) (k:d5) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 Bool.rec false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (i8 e tt l o h f n a b fun nw =>
        i1 t (k5 k) fun m=>i1 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 u tt ws))
      (M3 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def X4 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W H->ac) (ws:W H) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:H->W H->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i7 g tt x z1 j i q a b fun nw=>i1 p (k9 f) fun m=>i1 o m fun r=>k nw r)
     (i8 g tt x z1 j i q a b fun nw=>i1 p (k9 f) fun m=>i1 o m fun r=>k nw r)
     z0)
    (Bool.rec (n0 tt ws) (n1 zc tt ws) z0)
  Bool.rec
   (Bool.rec
    (Bool.rec false
     (let y:=sub e b.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (Bool.rec false
     (let z:=sub e a.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    Bool.rec false
     (let q:=xor i j
     Bool.rec false
      (Bool.rec false
       (z2 q fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (V5 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z4 ls za zb l2
def I6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (j:d5):ac :=
 Bool.rec
  (u9 ls (fun a _ b _=>G6 h e d pz f ws a b)
          (fun a _ b _=>G8 i h e d pz f ws a b) j)
  (Y4 ws fun _ l2=>X4 i h e d ls pz f ws l2)
  (beq g h)
def I7 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W H->ac) (ws:W H) (l2:e5):ac :=
 let bOneG (w:ac) (a b:H) (t i:ℕ) (o p:W H) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:H->W H->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i7 g tt h l x q z0 a b fun nw =>
         i1 p (k9 f) fun m=>i1 o m fun r=>k nw r)
        (i8 g tt h l x q z0 a b fun nw =>
         i1 p (k9 f) fun m=>i1 o m fun r=>k nw r)
        w)
     (Bool.rec (n0 tt ws) (n1 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (k7 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:H) (t i _ _:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:H) (t i _ _:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z4 ls y za l2
def O8 (j i k g e nk:ℕ) (f:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=g5 ws;let d:=succ nk;Bool.rec (Bool.rec false (P5 ws fun h l0=>Bool.rec false (Bool.rec (O4 j k g e d sz ls pz f ws l0 [] 0) (H3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (t1 i ws)
def P3 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=g5 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Y4 ws fun d l2=>Bool.rec (B8 h j g d ls pz true i ws ws []) true (I7 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (X0 ws fun d l1d=>Bool.rec (B8 h j g d ls pz true i ws ws []) true (E8 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (X0 ws fun d m=>Bool.rec (B8 h j g d ls pz false i ws ws []) true (I6 h j g f d ls pz k ws m)) (beq sz e)) (P5 ws fun d l0=>Bool.rec false (H3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (t1 l ws)
def u8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>t1 d ws,fun _ _ ws=>t1 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>t5 false d f ws,fun _ _ ws=>t5 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>x3 false h d f ws,fun _ _ ws=>x3 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun ih0 ih1=>(O8 h d i g e (succ (succ k2)) ih0,P3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j5 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W H):ac:=if nb then (u8 g d e h f k).2 ls pz ws else (u8 g d e h f k).1 ls pz ws
lemma N1 (f e g h d k:ℕ) :
  u8 f e g h d (k+3) =
   (O8 f e h d (shiftRight d 5) (k+2)
    (u8 f e g h d (k+2)).1,
    P3 f e h d (shiftRight d 5) (k+2)
    (u8 f e g h d (k+2)).1
    (u8 f e g h d (k+2)).2):=by
 rfl
def z7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H):W g2:=if chkT then (if beq (c6 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k7 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H)
  (a b:H) (sa sb pmCut:ℕ) (r u:W H) (h:ac):W g2 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n1 v tt ws else n0 tt ws) then [] else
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
 let nw:H:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then z7 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n a.s0 a.a0)
  then z7 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z9 g other j n b.s0 b.a0)
  then z7 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then z7 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j6 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H) (a:H) (sa:ℕ) (j:W H) :
  W H->W H->ℕ->W g2
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  j4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j6 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def h9 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W g2
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  j6 g i f d e sz ls pz ws a sa h rest [] preCut ++
  h9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E1 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W H) (a:H) (f:ℕ) (r k:W H):W g2 :=
 let tt:=xor h a.tt
 if !z8 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !r4 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:H:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c6 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def t6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W g2
 | [],_,_=>[]
 | a::post,h,d =>
  E1 g i f e sz ls pz ws a d (h.reverse++post) post ++
  t6 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t4 (f g e nk:ℕ) (p:ac×g2):W (ac×g2) :=
 let sz:=g5 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c6 false p.2.ws) g then
   (h9 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (h9 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma l8 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma l9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H) (f:g2->ac) :
  (z7 d chkT chkS ls pz c).any f =
   if chkT then (beq (c6 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (k7 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z7;cases chkT<;>cases chkS<;>cases beq (c6 false c) d<;>cases k7 d c<;>simp
lemma M5 (nw a b:H) (e f d:W H) :
  c6 false (nw::a::b::e4 e f d) =
   lor (a8 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m1,n7,y6,W0,e6,i4];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 false e).testBit r<;>cases (c6 false f).testBit r<;>cases (c6 false d).testBit r<;>rfl
lemma y4 (nw a:H) (e f d:W H) :
  c6 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (a8 e) (a8 f)) (a8 d)) nw.s0) a.s0:=by
 simp only[e4,m1,n7,y6,W0,e6,i4];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 false e).testBit r<;>cases (c6 false f).testBit r<;>cases (c6 false d).testBit r<;>rfl
lemma Vn (o l e d ls pz:ℕ) (j:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (k:ℕ) (m n f:W H) :
  (Bool.rec false
   (G9 l e (shiftRight e 5) pz j ws a b k (a8 f) m n (q0 f) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G9 i7 j4 e4;simp only[g1,j8,V1,m1,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c6 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n0 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n0 (land a.tt b.tt) ws<;>simp[i,g,l9]
lemma Vu (g m e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (l:ℕ) (n o f:W H) :
  (Bool.rec false
   (H2 g m e (shiftRight e 5) pz k ws a b l (a8 f) n o (q0 f) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H2 i8 j4 e4;simp only[g1,j8,V1,m1,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c6 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n1 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 g (lor a.tt b.tt) ws<;>simp[j,i,l9]
lemma N5 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) :
  ∀ m g n,
   H3 i l d (shiftRight d 5) ls pz f ws (q0 m) g n =
    (h9 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g7 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (h7 ls a.tt b.tt tt))) true (g7 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 5) pz f ws a b j p g k h tt) (h7 ls a.tt b.tt tt)))
    (q0 m) k j =
   (j6 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g7 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 5) pz f ws a b j (a8 h) g k (q0 h) tt) (h7 ls a.tt b.tt tt))) true (g7 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 5) pz f ws a b j (a8 h) g k (q0 h) tt) (h7 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[j6,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f1];simpa only[e4,bd] using Vn i l d e ls pz f ws a b j g k h
   . congr 1;rw[f1];simpa only[e4,bd] using Vu i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold H3
  change Bool.rec (motive:=fun _=>ac) (H3 i l d (shiftRight d 5) ls pz f ws (q0 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[h9,e6,aq];congr 1;exact o a g q [] n
lemma Du (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (y:sz<=e) :
  ∀ r i n,
   O4 h o d (shiftRight d 5) e sz ls pz l ws (q0 r) i n =
    (h9 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:H) (j:ℕ) (i k f:W H),
   (Bool.rec false
    (g7 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g7 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g7 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E2 h o d (shiftRight d 5) e sz pz l ws g a b j (a8 f) i k (q0 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (h7 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E2 i7 i8 j4 e4
  simp only[f1,g1,z6,j8,V1,m1,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n0 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l8,l9,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l8,l9,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold O4
  change Bool.rec (motive:=fun _=>ac) (O4 h o d (shiftRight d 5) e sz ls pz l ws (q0 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[h9,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g7 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g7 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g7 (lor a.lo b.lo) fun p=>g7 (lor a.hi b.hi) fun q =>
            E2 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (h7 ls a.tt b.tt tt))) true (g7 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g7 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g7 (land a.lo b.lo) fun p=>g7 (land a.hi b.hi) fun q =>
            E2 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (h7 ls a.tt b.tt tt)))
     (q0 rem2) k j =
    (j6 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g7 (lor a.tt b.tt) _)) true (g7 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[j6,e6,aq,bd];congr 1
    . rw[f1];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f1];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma W2 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W H->ac) (ws:W H)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   B8 i l e j ls pz d k ws o g=true ->
    (t6 i l e f sz ls pz ws o g (a8 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (B8 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[t6,aq,af];rcases h with h1 | h2
  . left;unfold E1;simp only[X7,g1,j8,m1] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:z8 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:r4 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,z6,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             l8,List.any_cons,bc,bq,p,ak,
             <- u,m1,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c6 false g) (c6 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c6 false g) (c6 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a8 (a::g)=lor (a8 g) a.s0:=by
     change a.s0|||a8 g=a8 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev G0 (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev L7 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev L6 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I9 (ls:ℕ) (doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I8 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev P7 (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (G0 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev P8 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (L6 ls doAnd doOr a pre rest [] pre1 pre0) (L7 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (G0 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev P9 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I8 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I9 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma N8 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W H->ac) (ws:W H)
  (p u:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) (land a.tt b.tt)=true ->
   (j4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) (lor a.tt b.tt)=true ->
   (j4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  z4 ls p u (f3 ws)=true ->
   (h9 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:H) (xs:W H),lor (b4 xs) x.s1=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s1=x.s1|||b4 xs;exact bl _ _
 have t:∀ (x:H) (xs:W H),lor (a8 xs) x.s0=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s0=x.s0|||a8 xs;exact bl _ _
 have j:∀ (d e:W H) (b:H),lor (lor (b4 d) (b4 e)) b.s1=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s1=b4 d|||(b.s1|||b4 e);rw[bk,bl (b4 e) b.s1]
 have q:∀ (d e:W H) (b:H),lor (lor (a8 d) (a8 e)) b.s0=lor (a8 d) (a8 (b::e)):=fun d e b=>by
  change (a8 d|||a8 e)|||b.s0=a8 d|||(b.s0|||a8 e);rw[bk,bl (a8 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z4;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   G0 p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true ->
   (j6 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g7 (lor a.tt b.tt) fun tt=>u a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) tt)) true (g7 (land a.tt b.tt) fun tt=>p a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) tt)=true at h;rw[e8,e8,f1,f1,af,af] at h;simp only[j6,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o3 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o3 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L7 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true ->
   (j6 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j6,e6,aq,af];rcases h with h1 | h2
   . simp only[f1,g1,z6] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L6 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true ->
   (j6 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j6,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f1,g1] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f1] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (V7 a.tt b.tt);exact zf a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I9 ls u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true ->
   (j6 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j6,e6,aq,af];rcases h with h1 | h2
   . simp only[f1,g1] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I8 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true ->
   (j6 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j6,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f1,g1] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f1] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (V7 a.tt b.tt);exact zf a b d e f l (o3 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   P7 p u (f3 g) d (b4 d) (a8 d)=true ->
   (h9 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[h9,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   P8 ls p u (f3 g) d (b4 d) (a8 d)=true ->
   (h9 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[h9,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g1] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g1] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   P9 ls p u (f3 g) d (b4 d) (a8 d)=true ->
   (h9 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[h9,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g1] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g1] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g1] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[h9,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma N0 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W H->ac) (ws:W H)
  (zy:(ws.map H.tt).Nodup)
  (q w:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) (lor a.tt b.tt)=true) :
  (h9 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   z4 ls q w (f3 ws)=true:=by
 have n:∀ (x:H) (xs:W H),lor (b4 xs) x.s1=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s1=x.s1|||b4 xs;exact bl _ _
 have v:∀ (x:H) (xs:W H),lor (a8 xs) x.s0=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s0=x.s0|||a8 xs;exact bl _ _
 have j:∀ (d e:W H) (b:H),lor (lor (b4 d) (b4 e)) b.s1=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s1=b4 d|||(b.s1|||b4 e);rw[bk,bl (b4 e) b.s1]
 have r:∀ (d e:W H) (b:H),lor (lor (a8 d) (a8 e)) b.s0=lor (a8 d) (a8 (b::e)):=fun d e b=>by
  change (a8 d|||a8 e)|||b.s0=a8 d|||(b.s0|||a8 e);rw[bk,bl (a8 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z4;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   G0 q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j6,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g7 (lor a.tt b.tt) fun tt=>w a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) tt)) true (g7 (land a.tt b.tt) fun tt=>q a b (lor (b4 d) (b4 e)) (b4 f) (lor (a8 d) (a8 e)) (a8 f) d e (f3 f) tt)=true;rw[e8,e8,f1,f1,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L7 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j6,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g1,z6];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o3 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (V3 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f1,g1,z6];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o3 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L6 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j6,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g1];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o3 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dn a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I9 ls w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j6,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o3 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (V3 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f1,g1];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o3 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I8 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a8 d) (a8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j6,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g1];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o3 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dn a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (h9 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P7 q w (f3 g) d (b4 d) (a8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[h9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (h9 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P8 ls q w (f3 g) d (b4 d) (a8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[h9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g1]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact qb a d t [] (by simpa using m) k o h1
       .
        exact qa a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (h9 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P9 ls q w (f3 g) d (b4 d) (a8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[h9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g1]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g1]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[h9,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:b4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:a8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map H.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma N2 (ck:H->ac) (ls:ℕ)
  (n o:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac)
  (fAnd fOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b4 h) d e (f4 ck h) tt =
   fAnd a b f (b4 h) (lor (a8 d) (a8 e)) (a8 h) d e (f3 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b4 h) d e (f4 ck h) tt =
   fOr a b f (b4 h) (lor (a8 d) (a8 e)) (a8 h) d e (f3 h) tt)
  (ws:W H) :
  u9 ls n o (f4 ck ws)=z4 ls fAnd fOr (f3 ws):=by
 have m:∀ (x:H) (xs:W H),lor (a8 xs) x.s0=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s0=x.s0|||a8 xs;exact bl _ _
 have k:∀ (d e:W H) (b:H),lor (lor (a8 d) (a8 e)) b.s0=lor (a8 d) (a8 (b::e)):=fun d e b=>by
  change (a8 d|||a8 e)|||b.s0=a8 d|||(b.s0|||a8 e);rw[bk,bl (a8 e) b.s0]
 have w:∀ d:W H,a8 d=lor (a8 d) (a8 []):=fun d=>by change a8 d=a8 d|||0;simp
 have z0:∀ a:H,a.s0=a8 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:H) (ka:ac) (d:W H) (g:d5):=d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:H) (ka:ac) (d:W H) (g:d5):=d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:H) (ka:ac) (d:W H) (g:d5):=d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:H) (ka:ac) (d:W H) (g:d5):=d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:H) (ka:ac) (d:W H) (g:d5):=d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f4 ck g) e f=G0 fAnd fOr a d (f3 g) e f (lor (a8 d) (a8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f4,f3,G0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f4 ck g) e f=L7 ls fAnd fOr a d (f3 g) e f (lor (a8 d) (a8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f4,f3,L7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f4 ck g) e f=L6 ls fAnd fOr a d (f3 g) e f (lor (a8 d) (a8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f4,f3,L6] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f4 ck g) e f=I9 ls fOr a d (f3 g) e f (lor (a8 d) (a8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f4,f3,I9] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f4 ck g) e f=I8 ls fAnd fOr a d (f3 g) e f (lor (a8 d) (a8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f4,f3,I8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f4 ck g) d i=P7 fAnd fOr (f3 g) d i (a8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,P7];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f4 ck g) d i=P8 ls fAnd fOr (f3 g) d i (a8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,P8];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f4 ck g) d i=P9 ls fAnd fOr (f3 g) d i (a8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f4,f3,P9];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold u9 z4;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B2 (j e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (i f:ℕ) (k l:W H) (g:d5) (tt:ℕ) :
  D3 j e d pz h ws a b i f k l g tt =
  o4 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D3 o4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g1]
lemma B3 (i k e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (j f:ℕ) (l m:W H) (g:d5) (tt:ℕ) :
  D6 i k e d pz h ws a b j f l m g tt =
  o5 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D6 o5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g1]
lemma D8 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d5) (tt:ℕ) :
  X9 l e d pz h ws a ka b kb j f i k g tt =
  o4 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold X9
 cases ka<;>cases kb
 . exact B2 ..
 . simp[N3,o4,g1]
 . simp[N3,o4,g1]
 . rfl
lemma E0 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d5) (tt:ℕ) :
  Y3 i m e d pz h ws a ka b kb k f j l g tt =
  o5 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Y3
 cases ka<;>cases kb
 . exact B3 ..
 . simp[N4,o5,g1]
 . simp[N4,o5,g1]
 . rfl
lemma Dk (g h e d ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (l1:d5) :
  V8 g h e d ls pz f ws l1 =
  u9 ls (fun a _ b _=>D3 h e d pz f ws a b)
         (fun a _ b _=>D6 g h e d pz f ws a b) l1:=by
 unfold V8 u9;rfl
lemma U2 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {k f:ℕ} {j l:W H} {g:d5} {tt:ℕ} :
  o4 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o4 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g1]<;>tauto
lemma U3 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {l f:ℕ} {k m:W H} {g:d5} {tt:ℕ} :
  o5 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o5 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g1]<;>tauto
abbrev d9 (guard:ℕ) (isOr:ac) (a b:H):H :=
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
abbrev y8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W H->ac) (ws:W H) (isOr:ac) (a b:H) (pre mid post:W H):ac :=
 g7 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g7 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g7 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g7 (xor zlo zhi) fun zs1 =>
    g7 (lor (lor (lor (b4 pre) (b4 mid)) (b4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:H->W H->ac):ac :=
      Bool.rec false (g7 (land zlo zs1) fun zs0=>g7 (xor zs1 zs0) fun za0=>Bool.rec (i7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 mid (k9 (f3 post)) fun m=>i1 pre m fun r=>k nw r) (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i1 mid (k9 (f3 post)) fun m=>i1 pre m fun r=>k nw r) isOr) (Bool.rec (n0 tt ws) (n1 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g7 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (k7 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g7 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g7 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Xn (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (zk:succ sz=e) :
  E8 m j d (shiftRight d 5) (a8 ws) ls pz l ws (f4 (fun _=>false) ws)=true ->
   (h9 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':H->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   h7 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o5 m j d (shiftRight d 5) pz (beq (a8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b4 g) (b4 i)) (b4 f) g i (f4 ck' f) (lor a.tt b.tt)
    else o4 j d (shiftRight d 5) pz (beq (a8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b4 g) (b4 i)) (b4 f) g i (f4 ck' f) (land a.tt b.tt))=true ->
   (j4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b4 g) (b4 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o4,o5,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f7 h;rw[e8,e8,e8,af,af,af] at h;unfold j4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j2]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1
     first | unfold H8 at h1 | unfold I1 at h1
     obtain ⟨hf,h1⟩:=f7 h1;simp only[j2] at hb
     (first | unfold i7 at h1 | unfold i8 at h1)
     simp only[j8,m2] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f7 h2;obtain ⟨hb,h2⟩:=f7 h2;simp only[j2] at hb
     first | unfold B6 at h2 | unfold B7 at h2
     obtain ⟨zh,h2⟩:=f7 h2;obtain ⟨u,h2⟩:=f7 h2;simp only[j2] at u;obtain ⟨r,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold i7 at h2 | unfold i8 at h2);simp only[j8,m2] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af]
     first
     | (have hd:=y3 j (d9 d false a b) a g i (f4 ck' f);simp only[d9,ae,↓reduceIte,m2] at hd;rw[hd] at r)
     | (have hd:=y3 j (d9 d true a b) a g i (f4 ck' f);simp only[d9,↓reduceIte,m2] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f7 h3;obtain ⟨hb,h3⟩:=f7 h3;simp only[j2] at hb
     first | unfold B6 at h3 | unfold B7 at h3
     obtain ⟨zg,h3⟩:=f7 h3;obtain ⟨u,h3⟩:=f7 h3;simp only[j2] at u;obtain ⟨r,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold i7 at h3 | unfold i8 at h3);simp only[j8,m2] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af]
     first
     | (have hd:=y3 j (d9 d false a b) b g i (f4 ck' f);simp only[d9,ae,↓reduceIte,m2] at hd;rw[hd] at r)
     | (have hd:=y3 j (d9 d true a b) b g i (f4 ck' f);simp only[d9,↓reduceIte,m2] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f7 h4;have z1:a8 ws=j:=beq_eq.mp zf
     first | unfold W4 at h4 | unfold W7 at h4
     obtain ⟨z0,h4⟩:=f7 h4;obtain ⟨y,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i7 at h4 | unfold i8 at h4);simp only[j8,m2] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af]
     first
     | (have hc:=(M5 (d9 d false a b) a b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(M5 (d9 d true a b) a b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:H):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':H->ac) (fA fO:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o4 j d (shiftRight d 5) pz (beq (a8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o5 m j d (shiftRight d 5) pz (beq (a8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   u9 ls fA fO (f4 ck' ws)=true ->
    (h9 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[N2 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f4 ck' (k9 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f4 ck' (k9 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[i9])
   (fun _ _ _ _ _ _ _=>by simp only[i9]) ws] at z
  exact N8 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[i9,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[i9,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E8
 cases n:beq (a8 ws) j
 . rw[s9];dsimp only;rw[Eb]
   cases ws.filter (fun w=>!m3 (xor j (0|||(0&&&f5 ws)|||e0 ws)) w) with
   | nil =>
    rw[O7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E0];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[B2] at h;exact U2 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E0] at h;exact h) | (rw[B3] at h;exact U3 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[B2] at h;exact U2 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E0] at h;exact h) | (rw[B3] at h;exact U3 h))
     | cons u3 tl3 =>
      rw[Dk];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B2] at h;exact U2 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B3] at h;exact U3 h)
 . rw[O7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Xm (l j e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) :
  I6 l j e (shiftRight e 5) (a8 ws) ls pz k ws (f4 (fun _=>false) ws)=true ->
   (h9 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I6
 cases beq (a8 ws) j
 . intro x
   rw[N2 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G6 j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (k9 f)) tt)
    (fun a b y p _ _ g i f tt=>G8 l j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (k9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[i9])
    (fun _ _ _ _ _ _ _=>by simp only[i9]) ws] at x
   refine N8 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G6,G8] at h;simp only[i9] at h;obtain ⟨hb,h⟩:=f7 h;obtain ⟨z,h⟩:=f7 h;obtain ⟨m,h⟩:=f7 h;obtain ⟨n,h⟩:=f7 h;obtain ⟨hf,h⟩:=f7 h;simp only[j2] at hb m;rw[e8] at m
    (first | unfold i7 at h | unfold i8 at h);simp only[j8,m2] at h
    unfold j4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j2,aq,bc,l8,l9,af,bq]
    first
    | (have hd:=M1 j (d9 e false a b) g i (f4 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m2] at hd;rw[hd] at n)
    | (have hd:=M1 j (d9 e true a b) g i (f4 (fun _=>false) f);simp only[d9,↓reduceIte,m2] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[P2];unfold X4;refine N8 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f7 h;rw[e8,af] at h;unfold j4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j2]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f7 h1;simp only[j2] at hb;obtain ⟨m,h1⟩:=f7 h1;simp only[j2] at m;obtain ⟨n,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
      (first | unfold i7 at h1 | unfold i8 at h1);simp only[j8,i9] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq]
      first
      | (have hd:=M8 j (d9 e false a b) g i (f3 f);simp only[d9,ae,↓reduceIte,i9] at hd;rw[hd] at n)
      | (have hd:=M8 j (d9 e true a b) g i (f3 f);simp only[d9,↓reduceIte,i9] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f7 h2;obtain ⟨z1,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
        (first | unfold i7 at h2 | unfold i8 at h2);simp only[j8,i9] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq]
        first
        | (have hc:=(y4 (d9 e false a b) a g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y4 (d9 e true a b) a g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f7 h3;obtain ⟨z0,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
        (first | unfold i7 at h3 | unfold i8 at h3);simp only[j8,i9] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq]
        first
        | (have hc:=(y4 (d9 e false a b) b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y4 (d9 e true a b) b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Xo (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H)
  (hsz:succ sz < d) :
  I7 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f3 ws)=true ->
   (h9 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   h7 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   y8 m n f d sz pz k ws l a b i j e=true ->
   (j4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b4 i) (b4 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[y8,ae,↓reduceIte] at g h;rw[f1] at h;obtain ⟨z,h⟩:=f7 h;rw[f1,f1,f1,f1,e8,e8,e8,af,af,af] at h;unfold j4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j2]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1;simp only[j2] at hb;rw[f1,f1] at h1;(first | unfold i7 at h1 | unfold i8 at h1);simp only[j8,i9] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only[j2] at hb;rw[f1] at h2;obtain ⟨y,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw[f1,f1] at h2;(first | unfold i7 at h2 | unfold i8 at h2);simp only[j8,i9] at h2;simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only[j2] at hb;rw[f1] at h3;obtain ⟨x,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw[f1,f1] at h3;(first | unfold i7 at h3 | unfold i8 at h3);simp only[j8,i9] at h3;simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f1] at h4;obtain ⟨q,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw[f1,f1] at h4;(first | unfold i7 at h4 | unfold i8 at h4);simp only[j8,i9] at h4;simp only[hf,ai,ae,↓reduceIte,aq,l8,l9,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f7 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I7
 exact N8 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[y8,f1,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[y8,f1,↓reduceIte] using h))
lemma Xc (f i m g e k2:ℕ) (p:ac×g2) :
  j5 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (t1 i p.2.ws||(t4 f g e (succ (succ k2)) p).any
    (fun q=>j5 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j5 t4;simp only[s,ae,↓reduceIte,aj,an,N1];unfold O8;simp only[e8,P1,m1,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f7 d;obtain ⟨o,d⟩:=f7 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g5 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g5 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g5 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Du f g e (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[N5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j5 t4;simp only[s,↓reduceIte,ai,ao,N1];unfold P3;simp only[e8,P1,P2,Ea,m1,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f7 d;have hle_all:g5 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g5 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g5 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g5 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g5 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g5 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g5 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g5 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact Xo f g e (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact W2 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g5 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Xn f g e (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m1] using hb)
           . right;exact W2 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g5 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Xm f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m1] using hb)
         . right
           have y:false=ble (succ (g5 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g5 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact W2 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g5 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f7 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[N5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Uk (f d g i e k2:ℕ) (ps:W (ac×g2))
  (k:ps.all (fun p=>!t1 d p.2.ws)=true)
  (j:(ps.flatMap (t4 f i e (succ (succ k2)))).all
   (fun q=>!j5 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:t1 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Xc f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (t4 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Dd (g d f h e k2:ℕ) (rs:W g2)
  (j:rs.all (fun s=>!t1 d s.ws)=true)
  (i:(rs.flatMap (fun s=>t4 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j5 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j5 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Uk g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f2 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def v7 (f d e k:ℕ) (l:W H):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f2 l)) d) d&&beq (c6 (!beq l.length (k+1)) l) f&&(if beq l.length k then k7 f l else true)
end FastEval
section Soundness
def I3 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c0 x l<=1/\(c0 x l=1->P l)
structure d7 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q2 pairs w.tt
 hhi:w.hi=q1 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n3 lanes.length^^^w.c
lemma m9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (hw:d7 M e d w) :
  I3 w.c d.length (fun l=>f9 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=X5 i g;refine ⟨h1,fun he=>(s7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d7 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,q9,q8];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d7 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,q9,q8];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma u6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d7 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,q9,q8];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Wi {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d7 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Ye {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d7 M e d a) (hb:d7 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d7 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Ya]
 . rw[ha.hhi,hb.hhi,Xw]
 . refine ⟨q7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=X5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨r9 ha.hb.1,fun l hl=>?_⟩;rw[s8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q3,uP (h2 he).1,vP (h2 he).2,cm]
lemma Yt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d7 M e d a) (hb:d7 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d7 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r0,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Yr]
 . rw[ha.hhi,hb.hhi,Yg]
 . refine ⟨r9 ha.ha.1,fun l hl=>?_⟩;rw[s8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r0,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=X5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r0];rcases h2 he with h | h
   . rw[uP h,bl,y5 (by rw[bn,cm])]
   . rw[vP h,y5 (by rw[bn,cm])]
lemma Yf {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:H}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d7 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d7 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Yb (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Xx (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,q9,q8]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Wt {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:H} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d7 M o e a) (hb:d7 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c0 pz l)
  (v:∀ l < e.length,c0 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:H),d7 M o e w->∀ l < e.length,¬(c0 w.a l=1/\c0 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Dz (V4 _) (m9 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Dz (V4 _) (m9 hb).1;have x:a.c < 64^e.length:=(m9 ha).1;have hbc_lt:b.c < 64^e.length:=(m9 hb).1
 have j:=U4 e.length pz (a.c&&&b.c) m (r9 x) (fun l hl=>by
  rw[s8];have:=v l hl;have:=((m9 ha).2 l hl).1;have:=((m9 hb).2 l hl).1;have:=(P0 (by omega:c0 a.c l<=1) (by omega:c0 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,g8,i4]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=q7 (r9 ha.ha.1) (r9 hb.ha.1);have k:zc < 64^e.length:=q7 (q7 ha.ha.1 hb.ha.1) (r9 ha.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Wk h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,H7,G3 _ _ hl,o8]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,H7,G3 _ _ hl,o8]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,o8]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,o8]
    simpa[d,zc,o8,s8,t,s,z,y] using u
   have i:=l6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dm e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=q7 (r9 ha.hb.1) (r9 hb.hb.1);have k:zc < 64^e.length:=q7 (r9 ha.ha.1) (q7 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Wr h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,H7,G3 _ _ hl,o8]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,H7,G3 _ _ hl,o8]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,o8]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,o8]
    simpa[d,zc,o8,s8,t,s,z,y] using u
   have i:=l6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dm e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Un {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d7 M e d a) (hb:d7 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c0 (a.c&&&b.c) l<=c0 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,s8,o8]
 . exact Vc h1 h2 h3 h4
 . exact Vo h1 h2 h3 h4
lemma Xs (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yd (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g0 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g0,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E3 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Xj (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D2 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W H} (k:∀ w ∈ ws,d7 M e i w)
  (h:i6 (e7 M) (g0 M) f nu zs (ws.map H.tt).toFinset) :
  c6 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Uc (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Xs M e[r].1 e[r].2) (Yd M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m5 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m5 (k w hw)] at j;simp[hr] at j
lemma U8 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W H} (i:∀ w ∈ ws,d7 M d f w)
  (h:i6 (e7 M) (g0 M) e 0 zs (ws.map H.tt).toFinset) :
  c6 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ud (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E3 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m8 (i w hw)] at g;simp[hr] at g
lemma B4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (n:(ws.map H.tt).Nodup)
  (l:∀ w ∈ ws,d7 M d g w)
  (h:i6 (e7 M) (g0 M) e nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c6 false ws=2^d.length - 1:=by
 have f:=o2 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=U7 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E3 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m8 (l w hw)] at i;simp[hr] at i
lemma T9 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i6 (e7 M) (g0 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o2 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=U7 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E3 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E3 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=cz.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases E3 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Xj M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o2 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=U7 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E3 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Df {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W H) (h:∀ w ∈ ws,d7 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map H.tt).toFinset) (hS:S ⊆ (ws.map H.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  k7 (2^e.length - 1) ws=true:=by
 rw[H5,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e0 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[g8,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m8 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,l.1,l.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[g8,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[u6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,m.1,m.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m3;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Vs,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold v6;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold v6;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[u6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(v6 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold v6 at n;split_ifs at n
       . rw[m5 (h w hw)] at n;simp[hr] at n
       . rw[u6 (h w hw)] at n;simp[hr] at n
       . rw[m8 (h w hw)] at n;simp[hr] at n
lemma U5 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (m:(ws.map H.tt).Nodup)
  (j:∀ w ∈ ws,d7 M f l w)
  (h:i6 (e7 M) (g0 M) d nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  k7 (2^f.length - 1) ws=true:=by
 have g:=o2 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B4 hp m j h (Nat.le_refl _) (by omega);refine Df ws j (ws.map H.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l7,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m8 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    T9 hp zs nu (ws.map H.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Df ws j R S hR hS n q
lemma Vt {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:H} {r:W H} (z0:((nw::r).map H.tt).Nodup)
  (s:∀ w ∈ nw::r,d7 M d p w)
  (h:i6 (e7 M) (g0 M) j nu zs ((nw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c6 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c6 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o2 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map H.tt).toFinset/\S ⊆ ((nw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B4 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map H.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l7,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m8 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact T9 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d7 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[l7];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i4,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m8 e];simp[hi,m,l]
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m8 e];simp[hi]
 . right;apply aw;intro i;rw[i4,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[u6 e];simp[hi,m,l]
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[u6 e];simp[hi]
lemma Dt {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:H} {r:W H} (z2:((nw::kw::r).map H.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d7 M d s w)
  (h:i6 (e7 M) (g0 M) j nu zs ((nw::kw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  z9 (2^d.length - 1) (c6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o2 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map H.tt).toFinset/\S ⊆ ((nw::kw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B4 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map H.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l7,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m8 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact T9 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d7 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[l7];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i4,i4,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m8 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m8 f];simp[hi,p,o]
        . left;left;rw[l7,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m5 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[u6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[u6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l7,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m5 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[u6 e,u6 f];simp[hi]
    . rw[u6 e,m8 f];simp[hi]
    . rw[m8 e,u6 f];simp[hi]
    . rw[m8 e,m8 f];simp[hi]
 unfold z9;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma U9 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (j:(ws.map H.tt).Nodup)
  (h:i6 (e7 M) (g0 M) d nb.toNat zs (ws.map H.tt).toFinset) (s:zs.length<=1) :
  t5 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=M7 j h;simp[t5,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map H.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb H.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e7,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[t5,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[t5,e8,af,beq_eq,g8];left;rw[h1,h2,bo,<- he]
       . simp only[t5,e8,af,beq_eq,i4];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map H.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=M7 j hs';simp only[g0,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[t5,e8,hx,t]
lemma Do {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (qf:(ws.map H.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i6 (e7 M) (g0 M) e nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length<=2) :
  x3 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=U9 qf h h1
   cases ws with
   | nil=>simp[t5] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x3,t5] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[t5,e8,af,beq_eq] at zw;simp only[x3,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[t5] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o2 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 s2,
      za.toNat+o.toNat<=nb.toNat /\
      p8 (e7 M) (g0 M) za (ws.map H.tt).toFinset z1 s1 /\
      p8 (e7 M) (g0 M) o s1 z2 s2/\s2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨s2,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨s2,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,s2,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,s2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,s2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,s2,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,s2,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
    have qv:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv qt,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qv;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>qm (hs0 ▸ bw _ hm)
    have qb:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,qb with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,qa,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact qa (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have qu:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[qu] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (qu ▸ zu x (by simp));simp only[e7,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qd (h.trans (f ▸ zb.1))
         . exact qc (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact qd (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact qc (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp qf).1
     have qj:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- qj] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,qa,rfl,zc⟩
      have qh:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl qa | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e7,bi,bh,bj] at zc;rcases qh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x3,e8,af,beq_eq,g8,i4];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true =>
       cases nb with
       | false=>simp at zh
       | true =>
        rcases s with ⟨u,rfl,l⟩;have qk:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- qk] at h1;have:=congrArg (M^^^·) h1;simpa[<- Nat.xor_assoc] using this.symm
        simp only[x3,e8,af,beq_eq,g8,i4,q5];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have qr:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x3,e8,af,beq_eq,g8,i4,q5];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact qd (h.trans (f ▸ zb.1))
          . exact qc (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact qd (h.trans (f ▸ zb.1))
          . exact qc (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp qf;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have qi:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- qi,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have qo:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at qo;omega
       . rcases s with ⟨u,rfl,_⟩;have qp:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at qp;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,qa,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have qp:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at qp;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have qo:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at qo;omega
       obtain ⟨c,qn⟩:=Finset.card_eq_one.mp zp;subst qn
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[qi];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have qs:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have qq:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have qe:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl qa
         | exact absurd rfl qs
         | exact absurd rfl qq
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e7,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x3,e8,af,beq_eq,g8,i4]
       have qg:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases qe with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(qg x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(qg x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(qg x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(qg x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g6 (ws:W H) (l:ℕ):ℕ:=(ws.map fun w=>c0 w.c l).sum
lemma Uu {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (k:(ws.map H.tt).Nodup) (i:∀ w ∈ ws,d7 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g6 ws l<=((ws.map H.tt).toFinset.filter (fun t=>f9 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g6]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d7 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m9 g).2 l hl;simp only[g6,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map H.tt).toFinset.filter (fun t=>f9 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:f9 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g6 at iht;omega
  . have n:c0 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def p9 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W H):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c0 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m7 (e7 e) (g0 e) u un (f e) av /\
   (∀ w ∈ ws,j3 e av (w.tt&&&e)) /\
   c0 pz l+lb_l+g6 ws l=32+u+k
lemma Vf {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W H}
  (h:p9 d e k nu2 pz ws) (hle:f<=nu2) :
  p9 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D4 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W H}
  (z2:(ws.map H.tt).Nodup) (y:∀ w ∈ ws,d7 M n d w)
  (j:p9 avM_fn d k nu pz ws)
  (z0:i6 (e7 M) (g0 M) e nu zs (ws.map H.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 d.length=f6 d.length:=by
 rw[s3 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map H.tt).toFinset,j3 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Cv f q o zs nu (ws.map H.tt).toFinset av z0 i;have g:=Ds r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (H4 g (by omega) z)
 have hfc:=Uu z2 y hl;omega
lemma Uq {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W H} {a b:H} :
  ∀ (l1 j:W H) (e:ℕ) (f:W H) (c:g2),
   (c ∈ j4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c6 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ j4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c6 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ j6 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j6,bp,List.reverse_nil,z3,i4,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j6,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,n7,i4,bk] using hc
lemma Ur {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W H} {a b:H} :
  ∀ (l0 i:W H) (e:ℕ) (l1 f:W H) (c:g2),
   (c ∈ j4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c6 d l0)) (c6 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c6 d l0)) (c6 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ h9 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,h9,bp,List.reverse_nil,z3,i4,cs] at hc ⊢;left;exact Uq l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,h9,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,n7,i4,bk] using hc
lemma Vy {i j g:ℕ} {f sz ls pz:ℕ} {ws:W H} {a:H} :
  ∀ (l0 h:W H) (d:ℕ) (e:W H) (c:g2),
   c ∈ E1 i j g f sz ls pz ws a (lor d (c6 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ t6 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,t6,bp,List.reverse_nil,z3,i4,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,t6,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n7,e6,i4,bk] using hc
lemma Ec {l1 l2:W H} (hp:l1.Perm l2) (l:ℕ):g6 l1 l=g6 l2 l :=
 (hp.map _).sum_eq
lemma Ub {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W H} {a b nw:H} (m:ac)
  (j:d7 M zh e a) (n:d7 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:p9 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c0 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let qd:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  p9 y e k nu pz' qd /\
  (z0 < 64^e.length/\∀ l < e.length,c0 z0 l<=62 /\
   c0 z0 l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l):=by
 have g:=m9 j;have h:=m9 n;have zn:a.c&&&b.c < 64^e.length:=r9 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact q7 (q7 j.ha.1 n.ha.1) (r9 j.hb.1)
  . exact q7 (r9 j.ha.1) (q7 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c0 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,s8,o8]
  . exact We h1 h2 h3 h4
  . exact Wj h1 h2 h3 h4
 have zg:∀ l < e.length,c0 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[s8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (P0 h1 h2).1
 have zm:=U4 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l6 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Un j n m
 have d:∀ l < e.length,c0 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c0 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c0 ((pz+(a.c&&&b.c)) - nw.c) l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c0 (a.c&&&b.c) l<=c0 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m7 (e7 zo) (g0 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j3 zo av' (w.tt&&&zo)) /\
    c0 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g6 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g6 ws l=c0 a.c l+c0 b.c l+g6 r l:=by
   rw[Ec v l];simp only[g6,bL,da];omega
  have hsum_nwr:g6 (nw::r) l=c0 nw.c l+g6 r l:=by
   simp only[g6,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c0 a.c l=0/\c0 b.c l=0
  . rcases Di av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,De zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:c0 (a.c&&&b.c) l=0:=by rw[s8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Dg zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have qa:c0 (a.c&&&b.c) l=0:=by rw[s8,t.1,t.2];rfl
        omega
  . have zs:c0 a.c l=1\/c0 b.c l=1:=by omega
    have za:j3 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (s7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q3,h0];left;simp
         . rw[r0,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q3,h1,bo,bn,cm];exact f b p
         . rw[r0,h1,bl,y5 (by rw[bn,cm])];right;left;rfl
     . rcases (s7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q3,h0];left;simp
         . rw[r0,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q3,h1,bn,cm];exact f a q
         . rw[r0,h1,y5 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Wd zz zy).2 zs;rw[s8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g6 (nw::b::r) l=c0 b.c l+g6 (nw::r) l:=by
    simp only[g6,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g6 (nw::a::r) l=c0 a.c l+g6 (nw::r) l:=by
    simp only[g6,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l6 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g6 (nw::a::b::r) l=c0 a.c l+c0 b.c l+g6 (nw::r) l:=by
    simp only[g6,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Uh {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W H} {a nw:H}
  (zd:d7 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g0 M a.tt)
  (v:ws.Perm (a::r))
  (n:p9 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c0 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  p9 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c0 z l<=62/\c0 z l=c0 pz l - c0 a.c l):=by
 have g:=m9 zd
 have e:=l6 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m7 (e7 z1) (g0 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j3 z1 av' (w.tt&&&z1)) /\
    c0 (pz - a.c) l+lb_l+g6 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g6 ws l=c0 a.c l+g6 r l:=by
   rw[Ec v l];simp only[g6,bL,da]
  have hsum_nwr:g6 (nw::r) l=c0 a.c l+g6 r l:=by
   simp only[g6,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c0 a.c l=0
  . rcases Dj (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,De t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Dh t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c0 a.c l=1:=by omega
    have q:j3 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,H1 (y _ zb)];rcases (s7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=l6 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g6 (nw::a::r) l=c0 a.c l+g6 (nw::r) l:=by
    simp only[g6,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma U6 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z1:∀ w ∈ ws,d7 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (t6 M (2^d.length - 1) i g sz ls pz ws n f (a8 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B8 M (2^d.length - 1) i (a8 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[t6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (B8 M (2^d.length - 1) i (a8 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold E1 at h1
    cases hp':z8 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':r4 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,l8,List.any_cons,bc,bq,z,ak,<- ze,m1,af] at h1;simp only[X7,g1,z6,j8,m1]
    have p:beq (lor (c6 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l7,m5 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c6 false f) (c6 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c6 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i4,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i4,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c6 false ws|||a.s1=((c6 false f|||c6 false m)|||a.a0)|||a.s0:=by
         rw[y,y6,W0,n7,<- Wi o];apply aw;intro j;simp only[au,e6]
         cases (c6 false f).testBit j<;>cases (c6 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a8 (a::f)=lor (a8 f) a.s0:=by
     change a.s0|||a8 f=a8 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma M2 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c0 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c0 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c0 c l<=1)
  (h1:beq (land (sub pz δ) (f6 L)) (f6 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f6 L)) (f6 L)=true) :
  beq (land (sub pz c) (f6 L)) (f6 L)=true:=by
 have d:=l6 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c0 (pz - δ) l :=
  (s3 L (pz - δ) d.1).mp (by simpa[g8,beq_eq] using h1)
 have f:=l6 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c0 (pz - δ - c) l :=
  (s3 L (pz - δ - c) f.1).mp (by simpa[g8,beq_eq] using h2)
 have e:=l6 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((s3 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dl {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c0 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c0 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c0 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c0 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c0 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i4,g8,o8,s8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma O9 {M:ℕ} {e d:W (ℕ×ℕ)} {w:H} (hw:d7 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c0 w.nc l<=1:=by
 have hc:=m9 hw;have h1:n3 d.length < 64^d.length:=V4 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H7,G3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c0 w.c l<;>decide
lemma Da {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W H} {a b:H} (f:ac)
  (k:∀ w ∈ ws,d7 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a8 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a8 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i4,g8,q5,au,ar,ay] at g;rw[<- g]
 cases d:(a8 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a8 ws).testBit r=true:=by
     rw[m1,l7,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a8 ws).testBit r=true:=by
     rw[m1,l7,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,g8,i4,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Wb {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:d7 M d e a) (hb:d7 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   g8,i4,q5,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Wc {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:d7 M d e a) (hb:d7 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   g8,i4,q5,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma N7 {ws e f d:W H} {a b w:H}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma M6 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W H} {a b k:H} {isOr:ac}
  (l:∀ w ∈ ws,d7 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c6 false (d9 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  a8 ws=2^d.length - 1:=by
 rw[m1];have ha:d7 M d f a:=l a (g ▸ by simp)
 have hb:d7 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l7]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c6 false (d9 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l7,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Wb ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,N7 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr]
lemma Tv (ws:W H) (r:ℕ) :
  (e0 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e0,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e0,au,ar,af,ah,W6,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D1 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W H} {a b i w:H} {p:ac}
  (zt:(ws.map H.tt).Nodup) (zh:∀ u ∈ ws,d7 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m3 ((2^e.length - 1)^^^e0 ws) w=false) :
  k7 (2^e.length - 1) (d9 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d7 M e q a:=zh a (z ▸ by simp)
 have hb:d7 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=N7 z t;have s:d7 M e q w:=zh w zc
 have j:(a::b::e4 k l d).map H.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e4 k l d) ws:=by
   rw[z];unfold e4;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map H.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e4 k l d).map H.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d9 n p a b::i::e4 k l d
 have za:∀ r,w.s1.testBit r=true->(e0 ws).testBit r=false->(e0 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e0 g).testBit r=true:=by cases h:(e0 g).testBit r<;>simp_all
  rw[Tv] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d9 n p a b).s1.testBit r=false:=by
   cases h:(d9 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Wc ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d9 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (N7 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (N7 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m3 (o^^^e0 g) w=false:=by
  unfold m3 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e0 ws) f) 0=false->beq (land (o^^^e0 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e0 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e0 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e0 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,g8,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m5 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e0 g)&&&f).testBit r=false:=by rw[<- g8,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e0 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H5]
 have zf:g.all (m3 (o^^^e0 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D5 {ws e f d:W H} {a b w:H}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e4 e f d:=by
 rw[g] at hw;unfold e4;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Cw {ws:W H} (d:(ws.map H.tt).Nodup)
  {x y:H} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Ve {ws l n j:W H} {a b u1 u2:H}
  (g:(ws.map H.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:H->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e4 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D5 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D5 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map H.tt).Nodup:=g.sublist (List.filter_sublist.map H.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Cw g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Cw g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Vd {ws k l i:W H} {a b u1 u2 u3:H} {us:W H}
  (m:(ws.map H.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:H->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e4 k l i,P w=true:=by
 have d:((ws.filter P).map H.tt).Nodup:=m.sublist (List.filter_sublist.map H.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D5 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D5 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D5 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Wg {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W H->ac) (ws:W H)
  (ze:(ws.map H.tt).Nodup) (za:∀ w ∈ ws,d7 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c0 pz l)
  (qm:succ sz=j) :
  (h9 M (2^zd.length - 1) (f6 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E8 M (2^zd.length - 1) (f6 n.length) (shiftRight (f6 n.length) 5) (a8 ws) ls pz t ws (f4 (fun _=>false) ws)=true:=by
 let e:=f6 n.length;let k:=2^zd.length - 1;let ck (w:H):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':H->ac) (m:ac) (f:H->H->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((k7 k (d9 e m a b::a::e4 g i d)=true \/
    k7 k (d9 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (j4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b4 g) (b4 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o5 M k e (shiftRight e 5) pz (beq (a8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b4 g) (b4 i)) (b4 d) g i (f4 ck' d) (lor a.tt b.tt)
    else o4 k e (shiftRight e 5) pz (beq (a8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b4 g) (b4 i)) (b4 d) g i (f4 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c0 a.c l<=1:=⟨(m9 q).1,fun l hl=>((m9 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c0 b.c l<=1:=⟨(m9 p).1,fun l hl=>((m9 p).2 l hl).1⟩;have hδ_and:=Dl ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (O9 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (O9 q);have hδ_or:=Dl ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (O9 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (O9 q)
  cases m<;>(
   unfold j4 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j2] at h
   first
   | (
    cases u:h7 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n0 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l8,l9,af] at h)
   | (
    cases u:h7 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l8,l9,af] at h)
   refine ⟨u,?_⟩;simp only[o4,o5,ae,↓reduceIte];apply f8 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j2] at hb;apply f8 hb
     first | unfold H8 | unfold I1
     apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,m2];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[d9] using zg))
     have qo:ck a=true:=by
      first
      | exact M2 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact M2 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f8 (by simp[qi,qo]);simp only[<- j2] at hb;apply f8 hb
     first | unfold B6 | unfold B7
     apply f8 zx;simp only[<- j2] at zq;apply f8 zq
     first
     | (have hd:=y3 k (d9 e false a b) a g i (f4 ck' d);simp only[d9,ae,↓reduceIte,m2] at hd;rw[<- hd] at zg)
     | (have hd:=y3 k (d9 e true a b) a g i (f4 ck' d);simp only[d9,↓reduceIte,m2] at hd;rw[<- hd] at zg)
     apply f8 zg;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,m2];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[d9] using zg))
     have qn:ck b=true:=by
      first
      | exact M2 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact M2 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f8 (by simp[qi,qn]);simp only[<- j2] at hb;apply f8 hb
     first | unfold B6 | unfold B7
     apply f8 zv;simp only[<- j2] at zq;apply f8 zq
     first
     | (have hd:=y3 k (d9 e false a b) b g i (f4 ck' d);simp only[d9,ae,↓reduceIte,m2] at hd;rw[<- hd] at zg)
     | (have hd:=y3 k (d9 e true a b) b g i (f4 ck' d);simp only[d9,↓reduceIte,m2] at hd;rw[<- hd] at zg)
     apply f8 zg;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,m2];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(M5 (d9 e false a b) a b g i d).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Da false za zn zm (beq_eq.mp zl);have zo:beq (a8 ws) k=true:=beq_eq.mpr y;apply f8 zo;unfold W4;apply f8 zw;rw[y] at zl;apply f8 zl)
     | (have hc:=(M5 (d9 e true a b) a b g i d).symm;simp only[d9,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Da true za zn zm (beq_eq.mp zl);have zo:beq (a8 ws) k=true:=beq_eq.mpr y;apply f8 zo;unfold W7;apply f8 zw;rw[y] at zl;apply f8 zl)
     apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,m2];exact hn)
 have r:∀ (ck':H->ac) (f:H->H->ac)
   (fA fO:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (k7 k (d9 e m a b::a::e4 g i d)=true \/
     k7 k (d9 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o4 k e (shiftRight e 5) pz (beq (a8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o5 M k e (shiftRight e 5) pz (beq (a8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (h9 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   u9 ls fA fO (f4 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[N2 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f4 ck' (k9 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f4 ck' (k9 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[i9])
   (fun _ _ _ _ _ _ _=>by simp only[i9]) ws]
  exact N0 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[i9,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[i9,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E8 M k e (shiftRight e 5) (a8 ws) ls pz t ws (f4 (fun _=>false) ws)=true;unfold E8
 cases zb:beq (a8 ws) k
 . rw[s9];simp only[Nat.zero_or,Nat.zero_and,q5];rw[Eb]
   cases hf:ws.filter (fun w=>!m3 (k^^^e0 ws) w) with
   | nil =>
    rw[O7];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E0];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (k7 k (d9 e m a b::a::e4 g i d)=true \/
        k7 k (d9 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m3 (k^^^e0 ws) w):=by rw[hf];simp
      have zs:=D5 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m3 (k^^^e0 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D1 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D1 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D8,B2];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E0,B3];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k7 k (d9 e m a b::a::e4 g i d)=true \/
         k7 k (d9 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Ve ze o (fun w=>!m3 (k^^^e0 ws) w) hf qj;have zh:m3 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D1 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D1 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D8,B2];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E0,B3];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k7 k (d9 e m a b::a::e4 g i d)=true \/
         k7 k (d9 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Vd ze o (fun w=>!m3 (k^^^e0 ws) w) hf;have zh:m3 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D1 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D1 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Dk];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B3];exact id) v
 . rw[O7];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Wf {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W H->ac) (ws:W H)
  (ze:(ws.map H.tt).Nodup) (z0:∀ w ∈ ws,d7 M n za w) :
  (h9 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I6 M (2^n.length - 1) guard (shiftRight guard 5) (a8 ws) ls pz m ws (f4 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I6
 cases z1:beq (a8 ws) l
 . rw[N2 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G6 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (k9 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G8 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (k9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[i9])
    (fun _ _ _ _ _ _ _=>by simp only[i9]) ws]
   refine N0 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j2] at h
    first
    | (
     cases e:h7 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq] at h)
    | (
     cases e:h7 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G6 | unfold G8
    simp only[i9];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j2] at hb;apply f8 hb;apply f8 g;simp only[<- j2] at o;rw[<- e8] at o;apply f8 o
      first
      | (have hd:=M1 l (d9 guard false a b) i j (f4 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m2] at hd;rw[<- hd] at p)
      | (have hd:=M1 l (d9 guard true a b) i j (f4 (fun _=>false) f);simp only[d9,↓reduceIte,m2] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,m2];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a8 ws=l:=by
       first
       | exact M6 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact M6 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a8 ws=l:=by
       first
       | exact M6 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact M6 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[P2];unfold X4;refine N0 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j2] at h
    first
    | (
     cases e:h7 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq] at h)
    | (
     cases e:h7 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l8,l9,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f8 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j2] at hb;apply f8 hb;simp only[<- j2] at o;rw[<- e8] at o;apply f8 o
      first
      | (have hd:=M8 l (d9 guard false a b) i j (f3 f);simp only[d9,ae,↓reduceIte,i9] at hd;rw[<- hd] at p)
      | (have hd:=M8 l (d9 guard true a b) i j (f3 f);simp only[d9,↓reduceIte,i9] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,i9];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y4 (d9 guard false a b) a i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y4 (d9 guard true a b) a i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zd;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,i9];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y4 (d9 guard false a b) b i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y4 (d9 guard true a b) b i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zc;apply f8 hf;(first | unfold i7 | unfold i8);simp only[j8,i9];exact hn)
lemma Wh (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z0:(ws.map H.tt).Nodup) (hsz:succ sz < d) :
  (h9 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I7 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f3 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b4 j) (b4 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   y8 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j2] at h
   first
   | (
    cases f:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n0 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l8,l9,af] at h)
   | (
    cases f:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l8,l9,af] at h)
   refine ⟨f,?_⟩;simp only[y8,ae,↓reduceIte];rw[f1];apply f8 n;rw[f1,f1,f1,f1,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j2] at hb;apply f8 hb;apply f8 hf;rw[f1,f1]
     (first | unfold i7 | unfold i8);simp only[j8,i9];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j2] at hb;apply f8 hb;rw[f1];apply f8 z;apply f8 hf;rw[f1,f1]
     (first | unfold i7 | unfold i8);simp only[j8,i9];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j2] at hb;apply f8 hb;rw[f1];apply f8 y;apply f8 hf;rw[f1,f1]
     (first | unfold i7 | unfold i8);simp only[j8,i9];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f1];apply f8 r;apply f8 hf;rw[f1,f1]
     (first | unfold i7 | unfold i8);simp only[j8,i9]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f8 z1 hn)
 unfold I7
 exact N0 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[y8,f1,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[y8,f1,↓reduceIte] using hd⟩)
lemma Wa {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g2)
  (p:(st0.ws.map H.tt).Nodup) (g:∀ w ∈ st0.ws,d7 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c0 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (t1 target st0.ws||(t4 M (2^pairs.length - 1) (f6 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j5 M target f (2^pairs.length - 1) (f6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j5 M target f (2^pairs.length - 1) (f6 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g5 st0.ws) (succ (succ (k+2)))=true:=by
  rw[v4];exact ble_eq.mpr t
 cases nb
 . unfold j5 t4;simp only[ae,↓reduceIte,aj,an,N1];unfold O8;simp only[g1,z6,P1,m1,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c6 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g5 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g5 st0.ws<=succ (k+2):=by
          rw[v4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Du M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[N5 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j5 t4;simp only[↓reduceIte,ai,ao,N1];unfold P3;simp only[g1,z6,P1,P2,Ea,m1,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g5 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g5 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[v4] at s
       cases j:beq (g5 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[v4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g5 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[v4,beq_eq.mpr he] at i;cases i
           have x:succ (g5 st0.ws) < succ (k+2):=by rw[v4];omega
           rcases d with hb | hu
           . left;exact Wh M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m1];exact U6 (f6 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v4];omega) (ble_eq.mpr (by rw[v4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g5 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m1];exact Wg (succ (k+2)) (g5 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m1];exact U6 (f6 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v4];omega) (ble_eq.mpr (by rw[v4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g5 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m1];exact Wf (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g5 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g5 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m1];exact U6 (f6 lanes.length) (succ (k+2)) (g5 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c6 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[N5 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Ww {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (xh:(ws.map H.tt).Nodup) (xd:∀ w ∈ ws,d7 M n f w)
  (qz:p9 qj f (k+3) nb.toNat pz ws)
  (yh:n2 (e7 M) (g0 M) y nb.toNat ls zs (ws.map H.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map H.tt≠[y]) :
  ∃ (c:g2) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c6 false ws=2^n.length - 1/\nb'=false /\
     c ∈ h9 M (2^n.length - 1) (f6 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ h9 M (2^n.length - 1) (f6 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t6 M (2^n.length - 1) (f6 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,d7 M n f w) /\
    p9 qj f (k+2) nb'.toNat c.pz c.ws /\
    n2 (e7 M) (g0 M) y nb'.toNat c.ls zs' (c.ws.map H.tt).toFinset:=by
 have u3:=n6 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=M7 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f6 f.length
  have qx:∀ l < f.length,32<=c0 pz l :=
   (s3 f.length pz qz.1).mp (D4 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i6 (e7 M) (g0 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W H),
    (m.map H.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
    (m.map H.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ z7 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold z7;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U5 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=n6 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o2 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg H.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:H} {l0 l1 t:W H},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map H.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n2 (e7 M) (g0 M) y nu_out z zs' (insert z g) ->
      (∀ m:W H,(m.map H.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
       (m.map H.tt).toFinset=insert z g->c6 d m=z0) ->
      ∃ c ∈ h9 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,d7 M n f w) /\
        p9 qj f (k+2) nu_out c.pz c.ws /\
        n2 (e7 M) (g0 M) y nu_out c.ls zs' (c.ws.map H.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=n6 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map H.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map H.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map H.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d7 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d7 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d7 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:r4 M z ws=true :=
      Dy z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:h7 ls a.tt b.tt z=true:=Yc ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n3 f.length^^^zc;let nw:H:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d7 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Ye zg qe
      . subst zw;exact Yt zg qe
     have zy:∀ v,v ∈ r.map H.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xm:(ws.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by
       ext x;simp[(ze.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- xm,<- yd]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qo (h ▸ hv);have h2:v≠b.tt:=fun h=>xn (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=Ub (nw:=nw) e zg qe zw rfl hz' ze (Vf qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map H.tt).Nodup/\(∀ w ∈ m,d7 M n f w) /\
       (m.map H.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map H.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yd ▸ by simp[he])
      have ya:z≠b.tt:=fun he=>qq (yd ▸ by simp[he])
      cases qa:o<;>cases xw:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::r).map H.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::b::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,ya,qc],bf.mpr ⟨xn,qf⟩⟩
        have zp:((nw::b::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::a::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::a::b::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,ya,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xn,qf⟩⟩⟩
        have zp:((nw::a::b::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':p9 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D4 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[s3 f.length zd zn];intro l hl;have xs:=(s3 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c0 zi l<=c0 zd l:=by
       rw[zq];have zt:=m9 zg;have qs:=m9 qe
       have yx:∀ j < f.length,31<=c0 zd j:=by
        intro j hj;have hq:c0 zd j+c0 nw.c j=c0 pz j+c0 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(m9 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l6 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yx j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(l6 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ye:=l6 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)
         have ui:=l6 f.length (zd - a.c) b.c ye.1 qs.1 (fun j hj=>by
          rw[ye.2 j hj];have:=yx j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ui.2 l hl,ye.2 l hl];omega
      omega
     have yk:c6 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d t)=c6 d r:=by
      simp[r,y6,bk]
     have yz:⟨z,zi,m⟩ ∈ j4 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c6 d l0)) (c6 d l1)) r t e:=by
      unfold j4
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[g8,i4,<- zw] using yq
      have hfr':(if e then n1 M z ws else n0 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ug yt
       . exact Up yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Wt ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d t)) (if d then xg else xt) =
        e6 d nw|||c6 d r:=by
       rw[zz,i4,bl];cases d<;>rfl
      have xb:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by
       have uh:gd>>>5=n3 f.length:=Vg f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xu,xz,xg,xt,uf,za,zb,zc,znc,uh]
      have u2:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have y1:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have y2:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xy:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c6 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,g8,i4,q5] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c6 d r) z0=true:=by simpa[beq_eq,n7] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (c6 d r) nw.s0) z0||beq (lor (c6 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Vt hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c6 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i4,<- yk,n7,n7];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||z9 z0 (c6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Dt hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c6 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i4,<- yk,n7,n7];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||z9 z0 (c6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Dt hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,qg,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xv:⟨z,zi,m⟩ ∈ h9 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ h9 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Ur l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
       rw[uj]
       cases e
       . exact inl yz
       . exact inr yz
      rwa [<- qk] at yc
     exact ⟨⟨z,zi,m⟩,xv,zs',hle',hnc,u,hstep_inv',zh ▸ qh⟩
    have qw:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xa with h0 | hm | ua
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr ua))
    by_cases qm:(!nb||beq ws.length (k+4))=true
    . have xf:c6 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact U8 hp xd u3
         | true=>simp at hnb0
       . exact B4 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n2 (e7 M) (g0 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb H.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Uj zl ud
      have qr:∀ (m:W H),(m.map H.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
        (m.map H.tt).toFinset=insert z g->c6 false m=z0:=fun m _ u zh =>
       U8 hp u (zh ▸ n6 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=Em xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Ej M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
    . have ul:nb=true:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst ul
      have xe:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=Em xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>D2 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Ej M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D2 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n2 (e7 M) (g0 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=n6 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o2 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb H.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:r4 M z ws=true :=
      Dy z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:z8 ls a.tt z=true:=Xl ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map H.tt:=(bf.mp xr).1;have qf:(r.map H.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d7 M n f a:=xd a ym;have qd:∀ w ∈ r,d7 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d7 M n f nw:=by
      subst qy;exact Yf (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map H.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xm:(ws.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by
       ext x;simp[(ze.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xm,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have ys:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact ⟨hr,ys⟩
      . rintro ⟨hv,ys⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xi:=Uh (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map H.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map H.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d7 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map H.tt).toFinset=insert z g:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb H.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=D4 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[s3 f.length (pz - a.c) zn];intro l hl;have xs:=(s3 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=m9 zg
        have ye:=l6 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:c6 false m=z0:=U8 hp u (zh ▸ qu)
     have zz:lor (lor 0 (c6 false l0)) (c6 false t)=c6 false r:=by
      simp[r,y6]
     have um:⟨z,zi,m⟩ ∈ E1 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c6 false l0)) r t:=by
      unfold E1;have hpor':z8 ls a.tt (xor M a.tt)=true:=by simpa[q5,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':r4 M (xor M a.tt) ws=true:=by simpa[q5,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (c6 false l0)) (c6 false t)) a.a0 =
        e6 false nw|||c6 false r:=by
       rw[zz,i4,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e6 false nw|||c6 false r) z0=true:=by simpa[beq_eq,n7] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c6 false r) a.s0) z0=true:=by
         rw[beq_eq,i4,<- xk,n7,n7];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c6 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c6 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c6 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ t6 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ t6 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Vy l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
      rwa [<- qk] at yc
     have yi:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[yi,yj,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Dr {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W H),
   (ws.map H.tt).Nodup->(∀ w ∈ ws,d7 M pairs lanes w) ->
   p9 avM_fn lanes k nb.toNat pz ws ->
   n2 (e7 M) (g0 M) target nb.toNat ls zs (ws.map H.tt).toFinset ->
   zs.length<=k ->
   j5 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=M7 e d
  cases nb<;>simp[j5,u8,Eh,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j5 u8;simp only[ae,↓reduceIte];exact U9 e (n6 d) f
   . unfold j5 u8;simp only[↓reduceIte];exact U9 e (n6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j5 u8;simp only[ae,↓reduceIte];exact Do e (fun w hw=>(m w hw).sub) z y (n6 d) f
    . unfold j5 u8;simp only[↓reduceIte];exact Do e (fun w hw=>(m w hw).sub) z y (n6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o2 (n6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c0 pz l :=
     (s3 lanes.length pz j.1).mp (D4 t e m j (n6 d) f)
    apply Wa (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map H.tt=[target]
    . left;simp[Eh,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Ww hp t e m j d f hg;unfold t4;simp only[v4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c6 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def w8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*w8 tt rest
def w9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w9 tt rest
lemma Ux (tt:ℕ) (d:W (ℕ×ℕ)) :
  I3 (w8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[w8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w8;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o7];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,g8] using he
    | succ l =>
     rw[o6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e)/64 =
       w8 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Uy (tt:ℕ) (d:W (ℕ×ℕ)) :
  I3 (w9 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[w9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w9;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o7];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,g8] using he
    | succ l =>
     rw[o6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e)/64 =
       w9 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma I0 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (o:∀ w ∈ ws,d7 M h d w) (i:ws.length<=63) :
  f2 ws < 64^d.length /\
  ∀ l < d.length,c0 (f2 ws) l=g6 ws l/\g6 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f2,g6,O6],by simp[g6]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d7 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=m9 k
  have j:=U4 d.length w.c (f2 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c0 (w.c+f2 e) l=c0 w.c l+g6 e l /\
   c0 w.c l+g6 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i5:ℕ:=36
def b9:ℕ:=68719476735
def g3:ℕ:=17816494766
lemma Xk:b9=2^i5 - 1:=by decide +kernel
lemma y7 (r:ℕ):b9.testBit r=decide (r < i5):=by
 rw[Xk,ax]
def En:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Za (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x4:W (W ac):=En.map Za
def X:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ch (M:ℕ):ad ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ j9 (e7 M) (g0 M) (g3&&&M) k 1 (Ch M)
def E6 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q2 e w.tt)&&beq w.hi (q1 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (w8 w.tt d)&&beq w.b (w9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n3 d.length) w.c)
def F8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=q2 e w
 let hi:=q1 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w8 w d
 let b:=w9 w d
 let c:=lor a b
 let nc:=xor (n3 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then t0 xs d else t0 xs (x::d)
lemma O5 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (h:E6 M e d w=true):d7 M e d w:=by
 unfold E6 at h;simp only[ah,cj,beq_eq,g8,i4,q5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Ux w.tt d
 . rw[hb];exact Uy w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g4 (H:W (W ac)) (i:ℕ):ℕ:=v5 (H.map fun w=>w.getD i false)
lemma Wn (H:W (W ac)) (i r:ℕ) :
  (H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases H[r]?<;>simp
lemma u7 (H:W (W ac)) (i r:ℕ) :
  (g4 H i).testBit r=(H.getD r []).getD i false:=by
 rw[g4,W8,Wn]
lemma X3 {H:W (W ac)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma X2 {H:W (W ac)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Wp {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Wo {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Ef (H:W (W ac)) (g:Gate) (r:ℕ) :
  (H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma X8 {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g4 (H.map (fun w=>step w g)) i=g4 H i:=by
 apply aw;intro r;rw[u7,u7,Ef]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[Wp (by rw[hl _ (X3 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[X2 (cy h)]
lemma Wy {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) {i:ℕ}
  (hi:L<=i):g4 H i=0:=by
 apply aw;intro r;rw[u7,cp]
 by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (X3 h)];exact hi)
 . rw[X2 (cy h)];rfl
lemma Xr {H:W (W ac)} (hN:H.length=i5) (i r:ℕ) (hr:i5<=r) :
  (g4 H i).testBit r=false:=by
 rw[u7,X2 (by omega)];rfl
lemma El {x:ℕ} (hx:∀ r,i5<=r->x.testBit r=false):x&&&b9=x:=by
 apply aw;intro r;rw[ar,y7]
 by_cases h:r < i5<;>simp[h];exact hx r (cy h)
lemma Eo {x:ℕ} (hx:∀ r,i5<=r->x.testBit r=false):x|||b9=b9:=by
 apply aw;intro r;rw[au,y7]
 by_cases h:r < i5<;>simp[h];exact hx r (cy h)
def Y0 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x0 {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=i5) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i5->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false)) /\
   (i5<=r->z.testBit r=false)) :
  g4 (H.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[u7,Ef]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=Wo (w:=H.getD r []) (g:=g);rw[hl _ (X3 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Eq:GateOp->ac
 | GateOp.not=>true
 | _=>false
def v0 (gs:W Gate):ℕ:=(gs.filter fun g=>Eq g.op).length
lemma Ty (C:Circuit):v0 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v0 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Xa {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=i5) (av:ad ℕ) (d:∀ i,j3 b9 av (g4 H i))
  (g:Gate) (hg:Y0 g) :
  ∃ z,(j3 b9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 b9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g0 b9 a)) /\
   g4 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Xr hN;have m:∀ r,i5<=r->b9.testBit r=false:=fun r hr=>by rw[y7];simp;omega
 have hmk':∀ r,r < i5->b9.testBit r=true:=fun r hr=>by rw[y7];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b9,inl (inr (inl rfl)),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b9,inl (inr (inl rfl)),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 H i,inl (d i),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u7,GateOp.eval],hi i r⟩
  . refine ⟨g4 H i,inl (d i),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u7,GateOp.eval],hi i r⟩
  . refine ⟨b9^^^g4 H i,?_,x0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b9^^^g4 H i=0
        . exact inl (inl f)
        . by_cases e:b9^^^g4 H i=b9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 H i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 H i&&&g4 H j,?_,x0 hl hN _ _ ?_⟩
    . by_cases f:g4 H i&&&g4 H j=0
      . exact inl (inl f)
      . by_cases e:g4 H i&&&g4 H j=b9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,El (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,El (hi i)];exact d i
            . by_cases he:g4 H i=g4 H j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g4 H i|||g4 H j,?_,x0 hl hN _ _ ?_⟩
    . by_cases f:g4 H i|||g4 H j=0
      . exact inl (inl f)
      . by_cases e:g4 H i|||g4 H j=b9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Eo (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Eo (hi i)] at e;exact absurd rfl e
            . by_cases he:g4 H i=g4 H j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b9^^^g4 H i,?_,x0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b9^^^g4 H i=0
        . exact inl (inl f)
        . by_cases e:b9^^^g4 H i=b9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 H i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I4 (gs:W Gate) (H:W (W ac)):W (W ac):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma Xd (gs:W Gate) :
  ∀ H,I4 gs H=H.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro H;simp[I4]
 | cons g gs ih=>intro H;show I4 gs (H.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Xe (gs:W Gate) (hg:∀ g ∈ gs,Y0 g)
  (m:g3≠0) (l:g3≠b9) :
  ∀ (L:ℕ) (H:W (W ac)) (av:ad ℕ),(∀ w ∈ H,w.length=L)->H.length=i5 ->
   (∀ i,j3 b9 av (g4 H i))->∀ o,g4 (I4 gs H) o=g3 ->
   j9 (e7 b9) (g0 b9) g3 gs.length (v0 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=Xa hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=i5:=by simp[hN]
  have e:v0 gs<=v0 (g::gs):=by
   unfold v0;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j3 b9 av (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[X8 hl g hi];exact d i
    exact inl (B5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j3 b9 (insert z av) (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[X8 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j3 b9 (insert z av) (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[X8 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:v0 (g::gs)=v0 gs+1:=by
     unfold v0;rw[List.filter_cons,ite_eq_left (by simp[Eq,j])];simp
    have h:v0 (g::gs) - 1=v0 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Yv:x4.length=i5:=by decide +kernel
lemma Ep:∀ w ∈ x4,w.length=12:=by decide +kernel
lemma G7:g3≠0/\g3≠b9/\g3&&&b9=g3:=by decide +kernel
lemma Xv:(List.range 12).all (fun i =>
 let x:=g4 x4 i
 beq x 0||beq x b9||(X.map (fun u=>land u b9)).contains x)=true:=by decide +kernel
lemma Xu:v5 (En.map (fun p=>(17816494766:ℕ).testBit (6*p.1.val+p.2.val)))=g3:=by decide +kernel
def O1 (i j w:Nat):Nat:=M0 (Nat.pow 2 i) fun pi=>M0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma wP (i j w:Nat):O1 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold O1;rw[Y5,Y5,P6,P6];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Vk (i j w k:Nat) :
  (O1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[wP]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>O1 i j (m6 xs w)
def W1:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (W1 xs)
lemma G5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m6 xs w).testBit k=w.testBit (W1 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Vk i j _ k).trans (ih _)
lemma Vi (xs:W (Nat×Nat)):Function.Injective (m6 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(W1 xs).surjective k;simpa only[G5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Vh (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a&&&b)=m6 xs a&&&m6 xs b:=by
 apply aw;intro j;simp only[G5,ar]
lemma Vq (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a|||b)=m6 xs a|||m6 xs b:=by
 apply aw;intro j;simp only[G5,au]
lemma Vj (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a^^^b)=m6 xs a^^^m6 xs b:=by
 apply aw;intro j;simp only[G5,ay]
lemma Uz (xs:W (Nat×Nat)):m6 xs 0=0:=by
 apply aw;intro j;simp[G5]
lemma Ul (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  j9 (e7 m) (g0 m) g k nu s ->
  j9 (e7 (m6 xs m)) (g0 (m6 xs m))
   (m6 xs g) k nu (s.image (m6 xs)):=by
 let f:=m6 xs;have fi:Function.Injective f:=Vi xs;have z0:f 0=0:=Uz xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Vh xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Vq xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Vj xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def k8 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ j9 (e7 M) (g0 M) (g3&&&M) k 1 (k8 M A)
def z5:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z5 xs (am/2) else z5 xs (am/2)
def B (am:ℕ):W ℕ:=z5 X am
lemma Vb {M k:ℕ} (h:d0 M k):V M X k:=h
lemma Dp {M k:ℕ} (h:V M X k):d0 M k:=h
lemma Xh {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):k8 M A ⊆ k8 M A':=by
 intro x hx;simp only[k8,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Cz {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (D7 hb (Xh h))
lemma Us {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Cz (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma O0 (L:W ℕ):∀ (am a:ℕ),a ∈ z5 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z5] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z5] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Ua (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k :=
 Cz (fun a ha=>O0 X am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ k8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n2 (e7 M) (g0 M) (g3&&&M) 1 0 zs S
lemma T8 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Vp hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Vz (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[k8,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I5 (M:ℕ) (d:W ℕ) (l:W H):ac:=d.all (fun r=>(l.map H.tt).contains (land r M))
def j7 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=r5 M d (List.range i5)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t0 raw []).map (F8 e f)
def w7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):ac :=
 let g:=r5 M d (List.range i5)
 beq (land M b9) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f6 e.length) &&
 beq j (k6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (E6 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d4 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=r5 M d (List.range i5)
 beq (land M b9) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f6 e.length) &&
 beq i (k6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def l4 (M d f g:ℕ):ac :=
 let e:=r5 M d (List.range i5)
 beq (land M b9) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f6 d.length) &&
 beq f (k6 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:l4 M d e i=true)
  (hl:b5 M g h K f=true) :
  d4 M d e i g h K f=true:=by
 unfold d4;unfold l4 at hb;unfold b5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Vv (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W H)
  (A:W ℕ) :
  w7 M d g j h i K f e A =
   (d4 M d g j h i K f &&
   decide (e.map H.tt).Nodup &&
   e.all (E6 M (r5 M d (List.range i5)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map H.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ee:∀ (xs d:W ℕ) (y:ℕ),y ∈ t0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[t0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[t0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[t0,ite_eq_right hc,ih,aN,aN];tauto
lemma Vw:∀ (xs d:W ℕ),d.Nodup->(t0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[t0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[t0,ite_eq_left hc];exact ih d h
  . rw[t0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Yy (d e:W (ℕ×ℕ)) (w:ℕ):(F8 d e w).tt=w:=rfl
lemma Xb (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (F8 d e)).map H.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Yy]
lemma Ei (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j7 M d e A).map H.tt =
   t0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xb _ _ _
lemma Wz {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E6 M d e (F8 d e y)=true:=by
 unfold E6 F8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Eg {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:H}
  (hw:w ∈ j7 M d e A) :
  ∃ x ∈ A,w=F8 (r5 M d (List.range i5)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j7,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ee _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma V9 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d4 M d f j g i K e=true) :
  w7 M d f j g i K e (j7 M d e A) A=true:=by
 rw[Vv,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ei];exact Vw _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Eg hw;exact Wz (by rw[g8,g8,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j7 M d e A).map H.tt).contains (land x M))=true
   rw[Ei]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ee _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Eg hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Xi ha hl
lemma Ue {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (H4 hb d (le_refl 1))
lemma Va {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Tt {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (D7 (H4 (Cx (n6 d)) f (le_refl 1)) hS)
lemma Ed {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W H}
  {A zu:W ℕ}
  (zr:w7 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>I5 M zu l&&v7 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n2 (e7 M) (g0 M) d 1 0 zs (l.map H.tt).toFinset) :
  U M A K zu:=by
 unfold w7 at zr
 simp only[ah,cj,beq_eq,ble_eq,g8,q5,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=r5 M d (List.range i5)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=W3 M d (List.range i5)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (d&&&p.1) (p.2 - 1) 1 (k8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g3&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map H.tt).Nodup:=by
  have ql:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d7 M i e w:=fun w hw =>
  O5 (zj w (ca.mp hw).1)
 have zq:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[k8,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n2 (e7 M) (g0 M) d 1 0 zs (l.map H.tt).toFinset:=zq ▸ qe;have htr':=n6 hpor'
 have zt:l.length<=K+1:=by
  have:=o2 htr';rw[bR za,cb] at this;omega
 have qp:=M9 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=I0 j (by omega)
 have zb:=l6 e.length (k6 K e) (f2 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:p9 (fun M'=>k8 M' A) e K 1 (o - f2 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,k8 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f2 l)&&&m=m:=by
  rw[qa];exact D4 (avM_fn:=fun M'=>k8 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D2 v j htr';rw[hl,z3] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i5,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i5
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y7] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have qw:∃ b < i5,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply xb;apply aw;intro b
      by_cases hb':b < i5
      . by_cases z0:M.testBit b=true
        . have xa:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xa,z0]
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y7] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,V2,H9,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:v7 zv m o K l=true:=by
  unfold v7;simp only[xj,aj,ak,ah,ble_eq,beq_eq,g8];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact D2 v j htr'
    . simp only[ai];exact B4 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact U5 v za j htr' t h
    . rfl
 have zw:I5 M zu l=true:=by
  simp only[I5,bt,g8,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>I5 M zu l&&v7 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Um {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W H}
  {A:W ℕ}
  (zt:w7 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:v7 zn o j K f=true ->
   !j5 M d ze zn o K true 0 (sub j (f2 f)) f=true) :
  U M A K A:=by
 unfold w7 at zt
 simp only[ah,cj,beq_eq,ble_eq,g8,q5,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=r5 M d (List.range i5)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=W3 M d (List.range i5)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (d&&&p.1) (p.2 - 1) 1 (k8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g3&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,qe,?_⟩
  . rw[zb];intro he;simp[he] at qm
  . rw[zb];intro he;simp[he] at ql
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz qq qa;rw[<- t] at qa;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have qh:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have qp:=qq u z1;rw[zf] at qp;exact decide_eq_true qp
 have m:∀ w ∈ f,d7 M s e w:=fun w hw=>O5 (zm w hw)
 have qg:(f.map H.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[k8,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n2 (e7 M) (g0 M) d 1 0 zs (f.map H.tt).toFinset:=qg ▸ qa;have htr':=n6 hpor'
 have zu:f.length<=K+1:=by
  have:=o2 htr';rw[bR g,cb] at this;omega
 have qj:=M9 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=I0 m (by omega)
 have zc:=l6 e.length (k6 K e) (f2 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:p9 (fun M'=>k8 M' A) e K 1 (j - f2 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have xe:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,k8 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xe.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f2 f)&&&o=o:=by
  rw[zj];exact D4 (avM_fn:=fun M'=>k8 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D2 r m htr';rw[hl,z3] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i5,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i5
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y7] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have qs:∃ b < i5,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply qn;apply aw;intro b
      by_cases hb':b < i5
      . by_cases za:M.testBit b=true
        . have qy:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[qy,za]
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y7] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,V2,H9,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:v7 zn o j K f=true:=by
  unfold v7;simp only[xd,aj,ak,ah,ble_eq,beq_eq,g8];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact D2 r m htr'
    . simp only[ai];exact B4 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact U5 r g m htr' z h
    . rfl
 have h1:=Dr (avM_fn:=fun M'=>k8 M' A) qo qn r v K true 0
  (j - f2 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j5 M d ze zn o K true 0 (j - f2 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma u5 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d4 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f2 (j7 M d e A)),j7 M d e A⟩]:W g2).all
   (fun s=>!j5 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Um (V9 k) hL (fun _=>by simpa using i)
lemma Uo {K m:ℕ}
  (d:X.all (fun x=>(land x b9==x)&&(x != 0)&&(x != b9))=true)
  (h:U b9 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n2 (e7 b9) (g0 b9) g3 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b9=x/\x≠0/\x≠b9:=by
  have hp:=bt.mp d x (O0 X m x hx);simpa[ah,g8,and_assoc] using hp
 have ht:g3&&&b9=g3:=G7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma c5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Us h h'
lemma a7 (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k:=Ua am h
lemma xK {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Ue d h
lemma b3 {M k:ℕ} (h:d0 M k):V M X k:=h
lemma d6 {M k:ℕ} (h:V M X k):d0 M k:=h
lemma c9 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Vz w hA h1 h2
lemma c8 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Va e h
lemma n9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Tt d h
lemma l5 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=T8 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma J {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def P4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cu {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ P4 M A<->x ∈ k8 M A:=by
 simp only[P4,k8,ca,az,bi,aF,
  ah,cj,g8]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def Y (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m6 xs M) M'&&beq (m6 xs (land g3 M)) (land g3 M')&&(P4 M A).all (fun x=>(P4 M' A').contains (m6 xs x))
lemma a3 {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:Y xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold Y at d;simp only[ah,beq_eq,g8,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Ul xs M (g3&&&M) k 1 (k8 M A) hb;rw[hM,hT] at hb';apply h;apply D7 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cu.mp (e x (Cu.mpr hx))
lemma V6:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z5 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z5
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (O0 xs (m/2) x e),V6 xs (m/2) d.2⟩
  . exact V6 xs (m/2) d.2
def g9 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b9) M_sub&&!beq (land g3 M_sub) 0&&!beq (land g3 M_sub) M_sub&&ble K ((A.filter (fun u=>f9 M_sub u)).length+K_sub)
lemma i2 {M_sub K_sub K m:ℕ}
  (p:X.all (fun x=>(land x b9==x)&&(x != 0)&&(x != b9))=true)
  (z1:X.Nodup)
  (d:g9 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U b9 (B m) K (B m):=by
 unfold g9 at d;simp only[ah,cj,beq_eq,ble_eq,g8] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g3&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g3&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g3&&&b9=g3:=G7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b9=x/\x≠0/\x≠b9:=by
  have hp:=bt.mp p x (O0 X m x hx);simpa[ah,g8,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[k8,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n6 k
 have g:∀ t ∈ (B m).toFinset,j3 M_sub (k8 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Cv j z0 z zs 1 (B m).toFinset (k8 M_sub (B m)) y g;have q:(B m).Nodup:=V6 X m z1
 have f:((B m).toFinset.filter (fun w=>f9 M_sub w=true)) =
   ((B m).filter (fun w=>f9 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f9 M_sub w=true)).card =
   ((B m).filter (fun w=>f9 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (H4 z2 e (le_refl 1))
def D9 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W g2
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W g2) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W g2) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (k7 e l) (beq len K))
       (beq (c6 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W g2) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W g2)
       (Bool.rec (motive:=fun _=>W g2) []
        (D9 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W g2) []
       (M0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W g2) []
         (M0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W g2) []
           (D9 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def v3 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W g2:=D9 h e K g M d (E7 true d) 0 f 0 []
lemma Wx (l1 l2:W H):f2 (l1++l2)=f2 l1+f2 l2:=by
 induction l1 with
 | nil=>simp[f2]
 | cons w ws ih=>change w.c+f2 (ws++l2)=(w.c+f2 ws)+f2 l2;omega
lemma Xf {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d7 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,q9,q8];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma U0 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W H} (g:∀ w ∈ ws,d7 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c6 d ws).testBit r=false:=by
 rw[l7];simp only[List.any_eq_false];intro w hw;have h1:=Xf (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Cy {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W H} (g:∀ w ∈ ws,d7 M d f w) (h:c6 false ws=2^d.length - 1) :
  c6 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l7,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l7,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[U0 g r i,ax];simp[hr]
lemma Cs {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W H} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d7 M d e w) (g:∀ w ∈ ws,d7 M d e w)
  (f:c6 true (l1++l2)=2^d.length - 1) :
  lor (c6 true l1) (c6 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c6 true l1)|||(c6 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,y6,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l7,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c6 true ws).testBit r=true:=by
      rw[l7,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[U0 h r j,U0 g r j,ax];simp[hr]
lemma Uw {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W H} (m:∀ w ∈ p,d7 M l d w) (o:∀ w ∈ q,d7 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k6 K d - f2 (p++q))&&&f6 d.length=f6 d.length) :
  (k6 K d - f2 p)&&&f6 d.length=f6 d.length:=by
 have u:=M9 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d7 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=I0 n (by omega);have j:=I0 m (by simp at t;omega)
 have i:=l6 d.length (k6 K d) (f2 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l6 d.length (k6 K d) (f2 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[s3 d.length _ i.1] at hg;rw[s3 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g6 p f<=g6 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g6]
  | cons w ws ih=>simp only[ci,g6];exact Nat.add_le_add_left ih _
 omega
lemma Ct {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W H),
   l2.Sublist ws ->
   ((d.reverse++ws).map H.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d7 M e lanes w) ->
   I5 M zb (d.reverse++l2)=true ->
   v7 (2^e.length - 1) (f6 lanes.length) (k6 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k6 K lanes - f2 (d.reverse++l2),d.reverse++l2⟩:g2) ∈
    D9 (2^e.length - 1) (f6 lanes.length) K zb M ws (E7 true ws)
     d.length (k6 K lanes - f2 d.reverse) (c6 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold v7 at q;simp only[ah,cj,ble_eq,beq_eq,g8] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c6 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cy o hnc
  unfold D9
  have zi:(!d.isEmpty&&beq (c6 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (k7 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c6 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g1]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k6 K lanes - f2 d.reverse,d.reverse⟩:g2) ∈
   Bool.rec (motive:=fun _=>W g2) [] [⟨0,k6 K lanes - f2 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (k7 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c6 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d7 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d7 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d7 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d7 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold v7 at i;simp only[ah,cj,ble_eq,beq_eq,g8] at i
  have l:c6 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cy zm hnc
  rw[Wv true (w::ws)];unfold D9;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map H.tt hsub').subset za)
   have k:lor (c6 true d.reverse) (c6 true ws)=2^e.length - 1 :=
    Cs hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map H.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map H.tt)
   have hwf':∀ x ∈ d.reverse++ws,d7 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f2 (w::d).reverse=f2 d.reverse+w.c:=by
    rw[be,Wx];change f2 d.reverse+(w.c+0)=_;omega
   have zf:sub (k6 K lanes - f2 d.reverse) w.c =
     k6 K lanes - f2 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d7 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d7 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k6 K lanes - f2 (w::d).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Uw zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c6 true d.reverse) w.s1=c6 true (w::d).reverse:=by
    rw[be,y6];change (c6 true d.reverse)|||w.s1=(c6 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c6 true (w::d).reverse) (c6 true ws)=2^e.length - 1:=by
    apply Cs hsub' m j;rw[n];exact l
   simp only[s,g1,↓reduceIte,Y5,zf,g8,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map H.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d7 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Vr {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W H}
  {A zr:W ℕ}
  (zc:w7 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(v3 zf k g K zr M m).all
   (fun s=>!j5 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold w7 at zc
 simp only[ah,cj,beq_eq,ble_eq,g8,q5,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=r5 M e (List.range i5)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=W3 M e (List.range i5)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g0 p.1) (e&&&p.1) (p.2 - 1) 1 (k8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=g3&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d7 M z0 d w:=fun w hw=>O5 (zd w hw);apply Ed zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f2 l,l⟩:g2) ∈ v3 zf k g K zr M m:=by
  unfold v3;rw[zi,r,t]
  have h1:=Ct qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f2,c6] using h1
 have zg:∀ w ∈ l,d7 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map H.tt).Nodup:=n.sublist (j.map H.tt);have htr':=n6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o2 htr';rw[bR zj,cb] at this;omega
 have qa:=M9 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=I0 zg (by omega)
 have y:=l6 d.length (k6 K d) (f2 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:p9 (fun M'=>k8 M' A) d K 1 (g - f2 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,k8 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Dr (avM_fn:=fun M'=>k8 M' A) qg qf zn o K true 0
  (g - f2 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f2 l,l⟩ ze;change !j5 M e z1 zf k K true 0 (g - f2 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d4 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(v3 j f h K k M (j7 M d e A)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Vr (V9 l) hL i
lemma d8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d4 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(v3 j f h K [] M (j7 M d e A)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 T8 (c4 k hL i)
lemma m0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d4 M d g j f h K e=true)
  (hL:∀ p ∈ e,d0 p.1 (p.2 - 1))
  (i:(v3 j f h K [] M (j7 M d e X)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  d0 M K :=
 Dp (d8 k (fun p hp=>Vb (hL p hp)) i)
lemma Tz {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W H}
  (hI:g=j7 M d e A)
  (l:d4 M d f k h i K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f2 g),g⟩]:W g2).all
   (fun s=>!j5 M d f k h K true s.ls s.pz s.ws)=true) :
  U M A K A:=by
 subst hI;exact u5 l hL j
abbrev t7 (cell target ngoal m60 guard k:ℕ) (s:g2):ac :=
 !j5 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Er (cell target ngoal m60 guard k:ℕ) (q:ac×g2):ac :=
 !j5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (v3 M60 GD BI K req M (j7 M T L A)).all (t7 M T NG M60 GD K)
lemma Ws {K u t:ℕ} {masks:W ℕ}
  (z1:d4 b9 g3 t u 0 0 K []=true)
  (v:X.all (fun x=>(land x b9==x)&&(x != 0)&&(x != b9))=true)
  (z0:(v3 u 0 0 K [] b9 (j7 b9 g3 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map H.tt==B m))=true)
  (every:∀ m ∈ masks,U b9 (B m) K (B m)) :
  d0 b9 K:=by
 have d:=V9 (A:=X) z1;have z:=d;unfold w7 at d
 simp only[ah,cj,beq_eq,ble_eq,g8,q5,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=r5 b9 g3 (List.range i5)
 have k:∀ w ∈ j7 b9 g3 [] X,d7 b9 r [] w :=
  fun w hw=>O5 (g w hw)
 apply Dp;apply T8;apply Ed z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (j7 b9 g3 [] X):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f2 l,l⟩:g2) ∈
   v3 u 0 0 K [] b9 (j7 b9 g3 [] X):=by
  unfold v3
  have h1:=Ct (lanes:=[]) z2 (fun _ h=>by cases h)
   (j7 b9 g3 [] X) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f6,k6] using y)
  rw[q];simpa[f2,c6,f6,k6] using h1
 have h:=bt.mp z0 ⟨0,0 - f2 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Uo v (every m hm) zs hz hp
abbrev dg:=[(27924211328,9)]
abbrev dh:=[(23628088726,9)]
abbrev di:=[(187478720,9)]
abbrev dj:=[(784001920,10)]
abbrev dk:=[(596379840,6),(851971200,6)]
abbrev dl:=[(255651840,9)]
abbrev dm:=[(238609280,9)]
abbrev dn:=B 3583
abbrev dp:=B 2047
abbrev dq:=B 3967
abbrev dr:=B 3839
abbrev ds:=B 4031
abbrev dt:=B 4094
abbrev du:=B 3071
abbrev dv:=B 4093
abbrev dw:=B 4087
abbrev dx:=B 2045
abbrev dy:=B 4079
abbrev dz:=B 4063
abbrev ea:=B 4091
abbrev eb:=B 3579
abbrev ec:=B 2046
abbrev ed:=B 3581
abbrev ee:=B 3575
abbrev ef:=B 2039
abbrev eg:=B 3582
abbrev eh:=B 3837
abbrev ei:=B 3831
abbrev ej:=B 3567
abbrev ek:=B 3838
abbrev el:=B 3551
abbrev em:=B 3055
abbrev en:=B 3966
abbrev eo:=B 3835
abbrev ep:=B 3807
abbrev er:=B 3823
abbrev es:=B 3063
abbrev et:=B 4027
abbrev eu:=B 4029
abbrev ev:=B 2031
abbrev ew:=B 3935
abbrev ex:=B 4023
abbrev ey:=B 4015
abbrev ez:=B 3963
abbrev fa:=B 3959
abbrev fb:=B 3069
abbrev fc:=B 3039
abbrev fd:=B 2015
abbrev fe:=B 3999
abbrev ff:=B 2043
abbrev fg:=17452565520
abbrev fh:=16515072
abbrev fj:=1056964608
abbrev fk:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fl:=4363141380
abbrev fm:=8726282760
abbrev fo:=2181570690
abbrev fp:=0xfffffffffffffffffffffffff
abbrev fq:=1090785345
abbrev fr:=67645734912
abbrev fs:=258048
abbrev ft:=34905131040
abbrev fu:=0x7fffffffffffffff
abbrev fv:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fw:=32220243870
abbrev fx:=0xffffffffffffffff
abbrev fy:=0x7ffffffffffffffffffffffff
abbrev fz:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ga:=66537906045
abbrev gb:=64356331579
abbrev gc:=732871360
abbrev gf:=1056698240
abbrev gg:=784001920
abbrev gh:=255652800
abbrev gi:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gj:=62159588985
abbrev gk:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gl:=62292467770
abbrev gm:=255652815
abbrev gn:=62292471424
abbrev gp:=869010675
abbrev gq:=0xffffffffffffffffffffffff
abbrev gr:=0x7ffffffff
abbrev gu:=53700201650
abbrev gv:=29451204288
abbrev gw:=17816494766
abbrev gx:=0x20820820
abbrev gy:=68702961663
abbrev gz:=0xfffffffffffffff
abbrev ia:=62159822400
abbrev ib:=721599211
abbrev ic:=0x820820
abbrev ie:=0x20820820820
abbrev ig:=62292471482
abbrev ii:=0x820820820820
abbrev ij:=801045440
abbrev ik:=0x820820820
abbrev il:=0x20b08582351739169d
abbrev im:=0x3fffffffffffffffffffffffffffffffffffff
abbrev io:=732695275
abbrev ip:=0x7ffffffffffffffffffffff
abbrev iq:=687868521
abbrev ir:=0x20820820820820
abbrev it:=755161965
abbrev iu:=738380544
abbrev iv:=187478720
abbrev iw:=0x20820
abbrev ix:=0x20820820820820820820820820820820820820820
abbrev iy:=17187218062
abbrev iz:=15033025808
abbrev ja:=715655808
abbrev jb:=688036416
abbrev jc:=62174531136
abbrev jd:=50902981969
abbrev je:=119275968
abbrev jf:=60129771576
abbrev jg:=234939264
abbrev jh:=204473088
abbrev ji:=0x820820820820820820820820820820820
abbrev jj:=62174764608
abbrev jk:=60129545784
abbrev jl:=46903590955
abbrev jm:=32220120990
abbrev jn:=27924209690
abbrev jo:=184595136
abbrev jp:=0x60968376165570f48b5055e34d759165d00852005410e49e1d228c4df88d5a2
abbrev jq:=55616474355
abbrev jr:=48721419601
abbrev js:=27924211328
abbrev jt:=23628088726
abbrev ju:=17816486444
abbrev jv:=0xfffffffff
abbrev jw:=0x7fffffffffffff
abbrev jx:=55630049280
abbrev jy:=0x5435615c55e350252048049e4c14df5845a2
abbrev jz:=766958400
abbrev kc:=715827840
abbrev kd:=255591375
abbrev ke:=184594443
abbrev kf:=0x20820820820820820820
abbrev kg:=65514495869
abbrev kh:=46607994897
abbrev kk:=31632656192
abbrev kl:=27924209664
abbrev km:=17748336682
abbrev kn:=511305630
abbrev ko:=255651840
abbrev kp:=10652160
abbrev kq:=0xfffff
abbrev kr:=460064448
abbrev ks:=187478027
abbrev kt:=61218463296
abbrev ku:=60144455168
abbrev kv:=55834787892
abbrev kx:=12249984
abbrev ky:=0x84c24d0ce5516d089829911a59d8d22d315419f020048
abbrev kz:=0x4491438e15d52cf75b38830634740a
abbrev la:=0x34930342145539b4cb4855a351d64860272004611e29f
abbrev lc:=0x1c90437e13554cf65b457394312416
abbrev ld:=7989150
abbrev lf:=732695232
abbrev lg:=698616384
abbrev lh:=15445632
abbrev li:=117440967
abbrev lj:=64356331520
abbrev lk:=61069069880
abbrev ll:=30064772892
abbrev lm:=27917393946
abbrev ln:=23628177430
abbrev lp:=988524160
abbrev lq:=619848320
abbrev lr:=436849920
abbrev lu:=238609280
abbrev lv:=238608398
abbrev lw:=238551936
abbrev lx:=117469191
abbrev ly:=0x820820820820820
abbrev lz:=60129775104
abbrev ma:=32715696000
abbrev mb:=32212379550
abbrev md:=25082032151
abbrev me:=21480079380
abbrev mf:=1039654781
abbrev mg:=0x820820820820820820820820
abbrev mh:=251720655
abbrev mi:=168612161
abbrev mj:=0x20820820820820820820820
abbrev ml:=1073741823
abbrev mm:=771943296
abbrev mo:=738380588
abbrev mq:=732692523
abbrev mr:=721599168
abbrev ms:=63250345658
abbrev mt:=596379840
abbrev mu:=494143325
abbrev mv:=494141469
abbrev mw:=44426071121
abbrev mx:=425985600
abbrev my:=391999511
abbrev mz:=31625054045
abbrev nd:=27917395584
abbrev nf:=25088061440
abbrev ng:=25081939415
abbrev nh:=221512512
abbrev ni:=218104653
abbrev nj:=187432971
abbrev nl:=17733517864
abbrev nm:=168612160
abbrev nn:=0x820820820820820820820
abbrev np:=87040654
abbrev nq:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev nr:=937393655
abbrev nt:=920350080
abbrev nv:=903306613
abbrev nx:=681576960
abbrev ny:=664697280
abbrev nz:=654473703
abbrev oa:=221511680
abbrev ob:=166440
abbrev oc:=87040640
abbrev od:=62277267072
abbrev oe:=55629840435
abbrev og:=55616471091
abbrev oh:=50902195537
abbrev oi:=45097782272
abbrev oj:=32723437440
abbrev ol:=27269529600
abbrev oo:=23997276182
abbrev oq:=17800766126
abbrev os:=17202946688
abbrev ot:=17194689152
abbrev ou:=17194688554
abbrev ov:=12248257600
abbrev ow:=11184768
abbrev ox:=0x3063473883c940a44b
abbrev oy:=0x1c90437e14d534f65b20b08582351739169d1c80427e04d434e65a
abbrev oz:=6922266
abbrev pa:=2662410
abbrev pb:=971480640
abbrev pc:=851971200
abbrev pd:=721596459
abbrev pe:=615654016
abbrev pf:=566231202
abbrev pg:=503441310
abbrev ph:=494260253
abbrev pk:=391906775
abbrev pl:=302779473
abbrev pm:=168347904
abbrev pn:=0x84954380b50522309739169d78648088758129f11340d719
abbrev po:=0x54356120b5050a381739169d80252048049e4c14df5845a2
abbrev pp:=0x5433e120b5053a309781169d48031e28758141f11388d719
abbrev pt:=0x4492c38e15d514f75b14b44538838230630034734140a404
abbrev pu:=8915106
abbrev pv:=66537902141
abbrev pw:=66521915261
abbrev px:=64424759100
abbrev py:=64340865083
abbrev qa:=59978772535
abbrev qb:=56720834560
abbrev qc:=55616679936
abbrev qd:=54525955200
abbrev qe:=53687299200
abbrev qf:=53448278065
abbrev qg:=46903767040
abbrev qh:=45097782288
abbrev qi:=44711283305
abbrev qj:=30534534912
abbrev qk:=27262977600
abbrev ql:=25776096768
abbrev qm:=22906490880
abbrev qn:=17194689194
abbrev qo:=0x5095c35a148f4db08b12301105d2a018e1da41e35871f
abbrev qp:=0x34938332145541b4cb5054a359d04802011a7c6898299
abbrev qq:=973319808
abbrev qr:=620888620
abbrev qs:=570566784
abbrev qt:=570427554
abbrev qu:=374956032
abbrev qv:=218157901
abbrev qw:=187478016
abbrev qx:=16244605
abbrev qy:=0xffffffffffffff
abbrev qz:=0x7d065c0563624c41ca78c01284f0d580e0948d1157
abbrev ra:=0x218628e38e48e49659659659659659659a69a69a6
abbrev rb:=1039654720
abbrev rc:=1006882620
abbrev rd:=0x1000000000001000040000040001000000000000
abbrev re:=0x40000000000000000041040001041001040000
abbrev rf:=0x1000001041040041041040040000040041000
abbrev rg:=0x1000000000001000000001000000000001040
abbrev rh:=66572251070
abbrev ri:=65498505085
abbrev rj:=65431392060
abbrev rk:=62292233914
abbrev rl:=61069069824
abbrev rm:=58888252800
abbrev rn:=58888249344
abbrev ro:=57811619840
abbrev rp:=56922427445
abbrev rq:=54539062450
abbrev rr:=54539062400
abbrev rt:=53700198450
abbrev ru:=52357496832
abbrev rv:=51552387072
abbrev rx:=45097779216
abbrev ry:=44426173504
abbrev rz:=33806217247
abbrev sc:=31625170973
abbrev sd:=30541873180
abbrev se:=23997187478
abbrev sf:=23622410262
abbrev sg:=22906404864
abbrev sh:=17733648896
abbrev si:=0xffffffffffffffffffffffffffffffffffff
abbrev sj:=988282938
abbrev sk:=869010624
abbrev sl:=632431232
abbrev sn:=620896422
abbrev so:=564273792
abbrev sp:=564134570
abbrev sq:=564133930
abbrev sr:=460062747
abbrev ss:=3728270
abbrev su:=255590415
abbrev sv:=238608384
abbrev sw:=187432960
abbrev sx:=168614208
abbrev sy:=168597568
abbrev s4:=168560705
abbrev s5:=168331264
abbrev s6:=134269184
abbrev ta:=0xfffffffffffffffffffffffffffffffffff
abbrev tb:=0x41001000040000000000000001041040000
abbrev tc:=0x40040040000001000000000000001001041
abbrev td:=0x40001001000041001001040000041040000
abbrev te:=0x1001000000000000000000001041040000
abbrev tf:=0x1000000001000000001041041000001041
abbrev tg:=0xa699659659249249a69a39248679a5965
abbrev th:=7633661959
abbrev ti:=7633633735
abbrev tj:=170601
abbrev tk:=0x40040000000000000000000000001041
abbrev tm:=0x40000041000041001000040000000041
abbrev tn:=5767190
abbrev tp:=1573254
abbrev tq:=10625664
abbrev tr:=0x3c938b08582351721169d30634740a
abbrev ts:=788724719
abbrev tu:=704817792
abbrev tv:=687865897
abbrev tw:=553788074
abbrev tx:=511303710
abbrev ty:=511180830
abbrev tz:=201327372
abbrev ua:=187433664
abbrev ub:=183040
abbrev uc:=167811137
abbrev ud:=134273345
abbrev ue:=67612438462
abbrev uf:=67612438400
abbrev ug:=67612434494
abbrev uh:=66537905984
abbrev ui:=65431392000
abbrev uj:=63366475835
abbrev uk:=63265308730
abbrev ul:=62174764665
abbrev um:=62159822457
abbrev uo:=62159585337
abbrev uq:=60129545728
abbrev ur:=58888252854
abbrev ut:=57996438966
abbrev uu:=57996435510
abbrev uv:=55616683200
abbrev uw:=53448278016
abbrev ux:=50176122880
abbrev uy:=49073544045
abbrev uz:=48318766417
abbrev va:=46339457025
abbrev vb:=44426435648
abbrev vc:=42530404839
abbrev vd:=36507749392
abbrev ve:=32715694110
abbrev vf:=30072112924
abbrev vg:=29451093696
abbrev vh:=29451091995
abbrev vi:=29444126400
abbrev vj:=27924103194
abbrev vk:=27269529625
abbrev vl:=25087967255
abbrev vm:=23628087318
abbrev vn:=21815623680
abbrev vo:=17748328960
abbrev vp:=17195729452
abbrev vq:=17194680832
abbrev vr:=17192452258
abbrev vs:=17180000812
abbrev vt:=16361779200
abbrev vu:=0x9e18618649a69a68e38e29a3925
abbrev vv:=0x820820820820820820820820820
abbrev vw:=0x41041040040041040040000001
abbrev vx:=0x228a19a49249218619659a69a5
abbrev vy:=0x20820820820820820820820820
abbrev vz:=6815770
abbrev wc:=3728256
abbrev wd:=0x3ffff
abbrev we:=11983725
abbrev wf:=10119552
abbrev wg:=0xffffffff
abbrev wh:=0x9a59658e38e59248e38e59a6
abbrev wi:=0x8e19a49249218619659a69a5
abbrev wj:=0x219248e3
abbrev wk:=0x219a49249218619659a69a5
abbrev wl:=0x209a49249218619659a69a5
abbrev wm:=971243577
abbrev wn:=903306560
abbrev wo:=851971250
abbrev wp:=755159085
abbrev wq:=715827882
abbrev wr:=715655850
abbrev wt:=636617260
abbrev wu:=634527910
abbrev wv:=604111404
abbrev ww:=587348160
abbrev wx:=568459776
abbrev wy:=553648680
abbrev wz:=551690880
abbrev xd:=547496576
abbrev xe:=528347167
abbrev xf:=528222144
abbrev xg:=494262109
abbrev xh:=460173339
abbrev xi:=436995136
abbrev xj:=436847888
abbrev xk:=436833280
abbrev xl:=403037521
abbrev xm:=403020864
abbrev xn:=391999488
abbrev xo:=302865745
abbrev xp:=255651855
abbrev xq:=234938368
abbrev xr:=218103821
abbrev xt:=168595520
abbrev xu:=168298496
abbrev xv:=134219841
abbrev xw:=119304192
abbrev xx:=100687878
abbrev xy:=0xfffffffffffffffffffff
abbrev xz:=0x9638a59649259658638e3
abbrev xL:=0x8a28e38e38e39a69a6926
abbrev xM:=5058560
abbrev xN:=1597446
abbrev xO:=0x279e48e38e19668e58e5
abbrev xP:=0x259618618618669a3963
abbrev xQ:=0x218628e49249279249a6
lemma h8:X.all (fun x=>(Nat.land x b9==x)&&(x != 0)&&(x != b9))=true:=by decide +kernel
lemma i3:X.Nodup:=by decide +kernel
abbrev Tq:List (ℕ×ℕ):=[]
abbrev Ss:List (ℕ×ℕ):=[]
abbrev Su:List (ℕ×ℕ):=[]
abbrev Sv:=[(ua,7),(mx,7)]
abbrev Sw:List (ℕ×ℕ):=[]
abbrev Sx:List (ℕ×ℕ):=[]
abbrev Sy:List (ℕ×ℕ):=[]
abbrev Sz:=[(ua,7),(jo,7)]
abbrev Jo:List (ℕ×ℕ):=[]
abbrev Ta:=[(lm,7),(nd,7),(ll,7),(sf,6)]
abbrev Tb:=[(od,9),(lm,7),(54525955250,9),(60129775160,9),(lk,9),(63250341946,10)]
abbrev Tc:List (ℕ×ℕ):=[]
abbrev Td:List (ℕ×ℕ):=[]
abbrev Te:List (ℕ×ℕ):=[]
abbrev Tf:=[(uw,7)]
abbrev Jk:List (ℕ×ℕ):=[]
abbrev Jl:=[(oa,5),(jh,5),(kp,5),(nh,7),(698784320,9),(749914880,9),(lg,7)]
abbrev Jm:=[(kp,5)]
abbrev Jn:=[(ow,8),(nx,5),(kp,5),(ja,7)]
abbrev Jp:=[(pu,5)]
abbrev Jq:=[(pu,5),(qt,5)]
abbrev Jr:=[(qt,5),(gu,9),(qd,8),(wo,9)]
abbrev Js:List (ℕ×ℕ):=[]
abbrev Jt:List (ℕ×ℕ):=[]
abbrev Ju:=[(nx,5)]
abbrev Jv:=[(pu,5),(rt,7)]
abbrev Jw:=[(sw,5)]
abbrev Jx:=[(iq,7),(lk,8),(uo,8)]
abbrev Jy:=[(nx,5),(kp,5),(ja,7),(tu,7)]
abbrev Jz:=[(kc,9),(ob,5),(qt,5),(pu,5)]
abbrev Ka:List (ℕ×ℕ):=[]
abbrev Kb:=[(rt,7),(sj,8)]
abbrev Lv:=[(mq,8)]
abbrev Kc:=[(mq,8),(gu,9),(jq,10),(gj,10),(wq,10),(uk,10),(ux,9)]
abbrev Kd:=[(vj,7),(53687094450,7),(jk,7)]
abbrev Ke:=[(od,9),(rk,10)]
abbrev Kf:=[(wf,7)]
abbrev Kg:=[(pa,5),(oz,7),(13110450,7),(lh,9)]
abbrev Kh:=[(lh,9),(kl,7)]
abbrev Ki:=[(15445690,10),(gn,10)]
abbrev Kj:List (ℕ×ℕ):=[]
abbrev Kk:=[(ja,6),(mt,6)]
abbrev Kl:=[(iu,6)]
abbrev Km:=[(wc,6)]
abbrev Kn:=[(nj,6),(lf,8),(iq,6)]
abbrev Ko:=[(wc,6)]
abbrev Kp:List (ℕ×ℕ):=[]
abbrev Kq:List (ℕ×ℕ):=[]
abbrev Kr:=[(lh,9)]
abbrev Ks:=[(lz,8)]
abbrev Kt:=[(ku,9)]
abbrev Ku:=[(ku,9)]
abbrev Kv:=[(ow,8)]
abbrev Kw:=[(45108341376,9)]
abbrev Kx:=[(ql,5),(kp,5),(js,8)]
abbrev La:=di
abbrev Lb:=[(jo,6),(kp,5),(mr,8),(lg,7)]
abbrev Lc:=di
abbrev Ld:=[(kc,9)]
abbrev Le:=[(mr,8),(ow,6),(ja,6),(mt,6),(jo,6),(lf,8),(jb,6)]
abbrev Ky:=[(jk,6),(ob,5),(pu,5),(gl,9),(gu,8),(jf,6),(gn,10)]
abbrev Kz:=[(jk,6),(jf,6),(jn,8),(pa,5),(ob,5),(gn,10)]
abbrev Lf:=[(jk,6),(jn,8),(gu,8),(gl,9),(233016,5),(jf,6),(gn,10)]
abbrev Lg:=[(jk,6)]
abbrev Lh:=[(iq,6),(lk,8)]
abbrev Li:=[(iq,6),(jk,6)]
abbrev Lj:List (ℕ×ℕ):=[]
abbrev Lk:List (ℕ×ℕ):=[]
abbrev Ll:List (ℕ×ℕ):=[]
abbrev Lm:=[(jk,6),(iq,6),(qi,7)]
abbrev Ln:=[(lf,9)]
abbrev Lo:=[(iq,7),(mq,8),(pu,5)]
abbrev Lp:=[(nx,5)]
abbrev Lq:=[(ja,8)]
abbrev Lr:=[(wr,9)]
abbrev Ls:=[(ja,7),(iq,6),(mt,6),(pu,5),(mq,8),(qt,5),(nx,5)]
abbrev Lt:=[(mt,6),(pc,6),(pu,5),(qt,5),(sk,8)]
abbrev Lu:=[(li,6)]
abbrev Lw:=[(nx,5),(kp,5),(jb,6)]
abbrev Lx:=[(903303168,8)]
abbrev Ly:=[(iu,6),(jb,6),(pb,9),(kp,5),(nx,5),(766955520,8),(wn,9)]
abbrev Oo:=dk
abbrev Op:List (ℕ×ℕ):=[]
abbrev Oq:List (ℕ×ℕ):=[]
abbrev Os:List (ℕ×ℕ):=[]
abbrev Ot:List (ℕ×ℕ):=[]
abbrev Ou:=dk
abbrev Lz:=[(ig,11),(rm,9),(kc,9),(mq,8),(og,8),(783998976,8),(ib,10),(gp,10),(jx,10),(rb,11),(jc,9)]
abbrev Ma:=[(nd,7),(23991508992,8),(qj,8),(jg,6)]
abbrev Mb:=[(ja,6),(lw,6),(kx,9),(qs,5),(sv,7)]
abbrev Mc:=[(mm,9)]
abbrev Md:=dm
abbrev Me:=[(iu,7),(tz,5),(ob,5)]
abbrev Mf:=[(lu,8),(jg,6),(ja,6),(mm,8),(kp,5)]
abbrev Mg:=dl
abbrev Mh:=dm
abbrev Mi:=[(qw,8)]
abbrev Mj:=dm
abbrev Mk:=[(lu,8),(jo,6),(lw,6),(sw,5),(oa,5),(nh,7)]
abbrev Ml:=[(tv,5),(ob,5),(ub,5),(mo,8),(jb,7),(iq,7)]
abbrev Hd:=[(ja,6),(jh,5),(ub,5),(kp,5),(jo,6),(jg,6),(gc,10),(gg,10),(gh,10),(jb,7),(nh,7),(lg,7),(iu,7),(oa,5),(jz,11)]
abbrev Hk:=[(ja,6),(jh,5),(ub,5),(kp,5),(jo,6),(jg,6),(gc,10),(gg,10),(gh,10),(jb,7),(nh,7),(lg,7),(iu,7),(oa,5),(jz,10),(mm,9),(ko,9)]
abbrev Ho:=[(ja,6),(jh,5),(ub,5),(kp,5),(jo,6),(jg,6),(gc,10),(gg,10),(gh,10),(jb,7),(nh,7),(lg,7),(iu,7),(oa,5),(jz,10),(qw,8)]
abbrev Hp:=[(ja,6),(jh,5),(ub,5),(kp,5),(jo,6),(jg,6),(gc,10),(gg,10),(gh,10),(jb,7),(nh,7),(lg,7),(iu,7),(oa,5),(jz,10)]
abbrev Mm:=[(it,11)]
abbrev Mn:=[(pa,5),(oz,7),(374956054,9),(lv,9),(vz,5)]
abbrev Mo:=[(mr,9)]
abbrev Mp:=[(688036457,9)]
abbrev Mq:List (ℕ×ℕ):=[]
abbrev Mr:=[(jb,8)]
abbrev Ms:=[(iq,7),(jo,6),(ob,5),(tv,5),(jb,7)]
abbrev Mt:=[(ko,9),(kd,10)]
abbrev Mu:=[(iv,9),(ks,9)]
abbrev Mv:=dl
abbrev Mw:=[(255591360,9)]
abbrev Mx:=[(lw,8)]
abbrev My:=[(je,6),(xq,5),(jh,5),(jg,7),(ko,8),(lw,6)]
abbrev Mz:=[(kd,10),(gh,10)]
abbrev Na:=[(ke,6),(nj,6),(pa,5),(tz,5),(ni,7),(gh,10)]
abbrev Nb:=dl
abbrev Nc:=[(gh,10)]
abbrev Nd:=[(ss,7),(lx,6),(ke,6),(xr,5),(lv,8),(234939278,8),(ks,8),(kd,9)]
abbrev Nf:=[(gh,10)]
abbrev Ng:=di
abbrev Nh:=[(jo,6),(li,6),(lx,6),(ke,6),(jg,6),(ni,6),(qv,7)]
abbrev Ni:=[(nj,6),(ss,7),(lw,6),(lu,8),(kd,9),(mh,9),(ni,6),(je,6),(lx,6)]
abbrev Nj:=[(li,7),(ww,7),(lx,6)]
abbrev Nk:=[(iq,7),(wp,8),(ob,5),(mo,7)]
abbrev Nl:=[(mu,10)]
abbrev Nm:=[(uu,10),(gm,11),(ld,10),(jt,9),(nf,10),(xg,11)]
abbrev Nn:=[(lw,8),(qj,8),(23991420288,8)]
abbrev No:=[(og,8),(jf,6),(uo,8),(qc,8),(pd,8)]
abbrev Np:=[(jm,10),(mb,10)]
abbrev Nq:=[(ln,9)]
abbrev Nr:=dh
abbrev Ns:=dh
abbrev Nt:=dh
abbrev Nu:=dh
abbrev Nv:=[(jt,8),(ln,8),(me,5),(xN,5)]
abbrev Nw:=dg
abbrev Nx:=dg
abbrev Ny:=[(jn,9)]
abbrev Nz:=dg
abbrev Oa:=[(js,8),(jn,8),(ql,5),(jm,9),(ld,9)]
abbrev Ob:=[(ld,10)]
abbrev Oc:=[(ld,10)]
abbrev Od:=[(mb,10)]
abbrev Oe:=[(jm,10)]
abbrev Of:=[(vm,7),(me,5),(ld,9),(jn,8)]
abbrev Og:=[(jn,8),(wc,6),(ln,8),(jt,8),(ll,6),(js,8),(vf,7),(15036113792,7)]
abbrev He:=[(pg,9),(ld,9),(tn,5),(lv,8),(ss,7),(vz,5),(pa,5),(tz,5)]
abbrev Hm:=[(pg,9),(ld,9),(tn,5),(lv,8),(ss,7),(vz,5),(ty,8),(xx,5)]
abbrev Hn:=[(pg,9),(ld,9),(tn,5),(lv,8),(ss,7),(vz,5)]
abbrev Oh:=[(kr,8),(jh,5),(oa,5),(nh,7)]
abbrev Oi:=[(lv,8),(xr,5),(xN,5),(su,8),(lx,6)]
abbrev Oj:=[(rj,11),(fw,11),(kn,11),(kd,10),(oo,10),(se,10),(ng,10),(xp,10)]
abbrev Ok:List (ℕ×ℕ):=[]
abbrev Ol:=[(nj,6)]
abbrev Om:=[(tj,5)]
abbrev On:=[(tj,5),(233016,5),(we,7)]
abbrev Ov:=[(ol,6),(kl,6),(jx,9),(qg,8)]
abbrev Ow:=[(xh,9),(my,9)]
abbrev Ox:=[(jc,9),(62174531193,10),(jj,10)]
abbrev Oy:=[(jf,6),(tj,5),(ll,6),(kv,6),(jk,6)]
abbrev Oz:=[(qv,7),(gj,9),(mz,9),(jf,6),(jb,6),(kv,6),(rc,8),(ri,9)]
abbrev Pa:=[(kk,9),(qm,7),(qb,7),(iu,6),(jj,10)]
abbrev Pb:=[(ph,8),(rc,8),(qv,7),(mv,7),(wm,7),(ni,6),(nv,9),(iu,6),(qx,9),(mx,6)]
abbrev Pc:=[(ph,8),(rp,8),(ol,6),(kv,6),(jf,6),(qm,7),(sd,7),(qb,7),(wm,7)]
abbrev Fu:List (ℕ×ℕ):=[]
abbrev Hf:=[(qx,9),(kv,6),(kt,9)]
abbrev Hg:=[(we,7),(qx,9),(ri,9),(31146116957,8),(jf,6),(kv,6),(ll,6),(vf,7),(kt,8),(rp,8)]
abbrev Pl:=[(jk,6),(ub,5),(jf,6),(ob,5)]
abbrev Gi:=[(ko,8)]
abbrev Gj:=[(th,7),(sf,6),(ve,9),(xq,5),(md,9),(xx,5),(25081937943,8),(sc,9)]
abbrev Hb:=[(rj,11),(um,11)]
abbrev Ph:=[(lz,8)]
abbrev Pi:=[(jb,8)]
abbrev Pj:=[(qk,8)]
abbrev Pk:=[(jb,6)]
abbrev Gm:=[(ia,10)]
abbrev Hj:=[(jj,11),(ui,10)]
abbrev Pm:=[(iu,6),(qv,7)]
abbrev Hr:=[(kg,11),(ro,9),(sc,9),(me,5),(lk,9)]
abbrev Hs:=[(qb,7),(nv,9),(qm,7),(kk,9),(kv,6),(mo,7),(kg,11),(it,9),(ro,9),(sc,9),(mv,8),(jh,5),(me,5)]
abbrev Hx:=[(lk,9)]
abbrev Hy:=[(rb,11)]
abbrev Pq:=[(tj,5),(qv,7),(iq,6),(jb,6)]
abbrev Fa:=[(nj,7)]
abbrev Fb:=[(mx,7),(jb,6)]
abbrev Fc:=[(nv,9),(it,9),(mx,7),(425984025,7),(jz,9),(ph,9),(pb,9),(qx,9)]
abbrev Hu:=[(mf,12),(vk,9)]
abbrev Pg:=[(ol,6),(lg,7),(uq,5),(ql,5),(mx,6)]
abbrev Hz:=[(jz,10),(jc,10)]
abbrev Ia:=[(kk,10)]
abbrev Ib:=[(nv,9),(qm,7),(mz,9),(ol,6),(kv,6),(ul,11),(pw,11),(uh,11),(mf,11),(pv,11),(kg,11),(ll,7),(uw,7)]
abbrev Ic:=[(mu,10)]
abbrev Id:=[(lk,9)]
abbrev Ie:=[(qb,7),(rp,8),(nv,9),(jf,6),(jj,10),(mz,9),(kk,9),(gj,9),(ni,6),(jb,6),(iu,6),(kv,6),(rc,8),(pw,11),(mf,11),(pv,11),(kg,11),(tj,5)]
abbrev Pd:=[(jg,8)]
abbrev Pe:=[(kx,9)]
abbrev Pf:=[(jg,7),(jh,5),(kx,8),(lw,6)]
abbrev Pn:=[(rm,9),(md,9),(nf,9),(ko,8),(jg,7),(ga,13),(kd,10),(gg,10),(fw,11),(ty,8),(mv,8),(su,8),(my,10),(pk,10),(oj,10),(ma,10),(32723558400,9),(ve,9),(it,9),(ro,9),(xN,5),(jh,5)]
abbrev Po:=[(xw,7),(wf,7),(je,7),(ww,7),(mt,6)]
abbrev Pp:=[(kx,9),(ko,9),(wf,7),(mm,8),(gg,10),(gc,10),(je,7),(xw,7),(ny,10)]
abbrev Ey:=[(th,7),(ti,7),(38168168675,7),(41439881600,7)]
abbrev Ez:=[(jo,7),(ke,7),(lx,6),(li,6),(it,9)]
abbrev Hh:=[(lx,6),(mt,6),(li,6),(nv,9),(gp,9),(14646775,10),(my,9),(pk,9),(ny,9),(xn,9)]
abbrev Hi:=[(lx,6),(mt,6),(li,6),(nv,9),(gp,9),(14646775,10),(my,9),(pk,9),(ny,9)]
abbrev Fd:=[(nj,7),(ua,7),(gp,9),(it,9),(mt,6),(kr,9),(ks,9),(iv,9),(sr,9),(8255455,10),(ts,11),(mf,12),(nr,12)]
abbrev Fe:=[(ib,10),(gg,10),(iv,9),(ks,9),(io,10),(mh,10),(gp,10),(mu,10),(iq,6)]
abbrev Ff:=[(lh,9),(gh,10),(jm,10),(kk,10),(869219520,10),(uu,10),(971480697,11)]
abbrev Fg:=[(qu,7),(gg,10),(qq,7)]
abbrev Fh:=[(kx,9),(lh,9)]
abbrev Fi:=[(lh,9),(qs,5),(ja,6),(pc,6)]
abbrev Fj:=[(gg,10),(lp,10)]
abbrev Fk:=[(pc,6),(qu,6)]
abbrev Fl:=[(nt,10)]
abbrev Fm:=[(pc,6),(qq,7),(lh,8)]
abbrev Fn:=[(iu,6),(qu,6),(pc,6),(lh,8),(lp,9),(nt,9)]
abbrev Fo:=dj
abbrev Fp:=dj
abbrev Fq:=[(kc,9)]
abbrev Fr:=dj
abbrev Fs:=[(kx,9)]
abbrev Ft:=[(lu,8),(iu,6),(ow,6),(ja,6),(mm,8),(nt,9),(pc,6),(sv,6)]
abbrev Fv:=di
abbrev Fw:=dg
abbrev Fx:=dg
abbrev Fy:=[(qw,8)]
abbrev Fz:=[(qk,8)]
abbrev Ga:=[(kr,8),(js,8),(jo,6),(mx,6),(ol,6),(ql,5)]
abbrev Gb:=[(uf,11)]
abbrev Gc:=[(gf,11),(ut,11),(fw,11),(ga,13),(mh,9),(ko,9),(md,9),(gc,10),(gl,10),(xn,9),(kt,9),(ue,12),(pv,11),(kk,9)]
abbrev Gd:=[(oz,7)]
abbrev Ge:=[(oz,7),(rt,7),(pa,5)]
abbrev Gf:=[(kl,7),(lm,7)]
abbrev Gg:=[(kl,7),(pa,5),(oz,7)]
abbrev Gh:=[(lp,10),(gc,10),(rr,9),(ui,10),(kd,10),(uv,9),(ng,9),(kk,9),(gn,10)]
abbrev Gk:=[(ks,8),(lv,8),(mz,9),(fw,11),(ig,11),(gm,11),(se,10),(oo,10),(io,9),(32715696030,11),(um,11),(kn,11),(jq,9),(nz,9),(md,9),(jl,8)]
abbrev Gl:=[(gl,10)]
abbrev Gn:=[(uj,11),(lj,11)]
abbrev Go:=[(ks,9),(vk,9)]
abbrev Gp:=[(gl,10),(og,9)]
abbrev Gq:=[(29451202587,11)]
abbrev Gr:=[(jc,10)]
abbrev Gs:=[(lj,11),(py,11)]
abbrev Gt:=[(ks,9)]
abbrev Gu:=[(oe,10)]
abbrev Gv:=[(jx,10)]
abbrev Gw:=[(gl,10)]
abbrev Gx:=[(qc,9)]
abbrev Gy:=[(jf,6),(oe,9),(jx,9),(qg,8),(vh,9),(ke,6),(jn,8),(oz,6),(xh,9)]
abbrev Gz:=[(jk,6),(233016,5),(jf,6),(sf,6),(ll,6),(kv,6),(qe,6)]
abbrev Hc:=[(jq,9),(md,9),(pw,11),(ts,11),(ke,7)]
abbrev Hl:=[(rz,11),(ma,10)]
abbrev Hq:=[(mz,9),(gj,9),(ug,10),(ib,10),(px,9),(uq,5)]
abbrev Ht:=[(py,11),(ib,10)]
abbrev Hv:=[(uf,11)]
abbrev Hw:=[(ni,6),(mr,8),(jk,6),(jf,6),(jo,6),(lx,6),(gj,9),(mh,9),(ng,9),(jq,9),(rm,9),(md,9),(ug,10),(rh,10)]
abbrev Ha:=[(jt,8),(ln,8),(jn,8),(mr,8),(mm,8),(lf,8),(mh,9),(ng,9),(mz,9),(vg,9),(nf,9),(gj,9),(uv,9),(jq,9),(63265312384,9),(jc,9),(vl,9),(gp,9),(jj,10),(ig,11),(gc,10),(ut,11),(gm,11),(gf,11),(gb,12),(gy,13),(ga,13)]
lemma a9:(((((((((((Y (Z 0x6d03dc5568620c424a60d31949379f00118768e751) sw xM dn du)&&(Y (Z 0x5493db3c33e14c81d435a6420607ce7d93415c62d245874015e8cc8dd44558a41c404422) ub sw dn dn))&&((Y (Z 0x6090037a131548f19b18b0057a349731161d6480427e03544ce1da60631270a416) ua iu ds dn)&&(Y (Z 0x38068120350480530660738830948a78b40c70d50e48f5908916d359585771871b7dd89e8a1) ke je ds dv)))&&((Y (Z 0x5c52d148018c65c4c41d005634a7e26d954124d0d33c785f50220e54324f) mx ke ds ds)&&(Y (Z 0x2c32211d528f19b0a305711101d7d488e79a65270c58d) iv kr dy ds)))&&((ey.all (fun a=>dy.contains a))&&(Y (Z 0x1c94d565b0437e134f1c84d465a0427e034e) qd rl dx dx)))&&(((((Y (Z 0x3d935b45d31839a41c2470c155385f) lz qd dx dx)&&(Y (Z 0x6090037a149530f19b64b0457e34d73511dd1880027a049430e61a1c60407de4d234c65864770a) jo iu ds dn))&&((ds.all (fun a=>a==fh||ex.contains a))&&([fs,fh,fj].all (fun r=>(fh::[fs,fj]).contains r))))&&((ds.all (fun a=>a==fs||et.contains a))&&([fs,fj].all (fun r=>(fs::[fj]).contains r))))&&((ds.all (fun a=>a==fj||ey.contains a))&&([fj].all (fun r=>(fj::[]).contains r)))))&&(((((Y (Z 0x1c92031a11d52cf29b04b08502321709111d4c85024a01d44ce59a7c64807d27cc8983474c141940a584416) od iv dz ds)&&(Y (Z 0x10028640c59289871e7d910228840e59471a8a085b89c8dd) lm ke du ds))&&((Y (Z 0x85079c8167c48ca0cd0190931476cc6927463954495c8) lm lm dz du)&&(Y (Z 0xc914b08800604710a) sr kr ds ds)))&&((Y (Z 0x45d44535864004c4d21c67de3dc6c40d055624a8620593410da3c26ce554248860) ko sr dq ds)&&(Y (Z 0x6c975571b68362164f7485d459a5c24a04ce7072d329974119f70d6068d28988c088c58b15711d11111641c) rr ko dv dq)))&&((Y (Z 0x8cb8497ca7868878083505c55434c448058150265c) 54525955250 rr dz dv)&&(Y (Z 0x28010658c41289871e2410c754d3d38596df10228840e59471a8a02c414a5d04568dc762) od sr du ds))))&&(((((Y (Z 0x4233cb34539731d84a7c481679c0c709301921519b49a) 60129775160 od dz du)&&(Y (Z 0x8cb78984a7c68878087e17a230f31034c5c54835444c058150261b61c6584d5496) lk rr dz dv))&&((Y (Z 0x2841c11802432022c5) nd lm du du)&&(Y (Z 0x88959511b70342128f80809a3a07c705935f78601831e40b59771d1052a389111c) ll iu du dn)))&&((Y (Z 0xc03c624c8525586de3477d37d910240828e89459a7206d585b71689c44b8d78dd) kl je X X)&&(Y (Z 0x7d065c0563624c41ca78c01280f69b0953a15032098d1157) sf kl X X)))&&((Y (Z 0x1c32a12d520f19b4c55a351149d34242031a64071e11f) mb mb dz du)&&(Y (Z 0x60c64f74d6ce6917104984db5d955a51d59c1921d52d32542172967e18df8e0043141142) 63250341946 mb dz dz))))&&((((((((g9 ms 11 14 fd)&&(fd.all (fun a=>dz.contains a)))&&((Y (Z 0x9a0db05911c01815d) me vn dt dy)&&(Y (Z 0x6006817426c36447056067477086c968a64b48c50d5ce54f4d05915d35947988198da85b7dc89d) qs me dy dt)))&&((Y (Z 0x6d93db0dd25855a85c0cd44f1512cc5ce8d02472c900b48878a1414c27c45535d581685f8e1) tv qs dn dy)&&(Y (Z po) oa tv dn dn)))&&((Y (Z 0x3cb84a6c60c754842371e11f5a074c14d5ce7456c37046006014826584da4d2) ob 174720 dn dv)&&(Y (Z 0x5435616cf20b5050a381769139d80252048049e60c4c14df64d5845a2710) jh ob dn dn)))&&(((((Y (Z jy) kp ob dn dn)&&(Y (Z po) nh iq dn dn))&&((Y (Z 0x4495d58db2c376114f40859489a28272010e1475d37594418df2cd10659271840089e28c8dd89c) rv jh dp dn)&&(Y (Z 0x75174b74571070a70464d6476416cf6c96c368e68868260c606600) ru rv dp dp)))&&((Y (Z 0x8895832a111540f71b8cb5c52881028a059440e71a78648088758129f11340d719) uw iq du dn)&&(es.all (fun a=>du.contains a))))&&((Y (Z 0x4458cb3007866dc3c40d055684a2626d90c13cd55324785f6da3c20ce554848260) 698784320 qf ee es)&&(Y (Z 0x4909511b02114f4c859a4a05ce29919f2cd28659271810071e74c28b59789d10572371141c) tn jh dt dn))))&&(((((Y (Z 0x2c07411424438c45c56072c830978a48b48c68d5ce5cf8105116126537546957d66576d975a85c85f8e08e1) 749914880 pd ee ev)&&(Y (Z jy) lg iq dn dn))&&((ee.all (fun a=>dn.contains a))&&(Y (Z 0x1c03413426437c44c530730860978a48b78c40d7ce70f8905915935947558d671971a85c8a0) 971247225 jz ev ee)))&&((g9 971247225 10 14 ev)&&(Y (Z 0x2e33d026284a0c45566dc3cd85f2470c15536d926122019e) kp rv dp dp)))&&((ef.all (fun a=>dp.contains a))&&(Y (Z 0x8cb7866dc0c43d055684a2626d90c13cd55324785f6da0c23ce554848260) nx ru dp dp))))&&(((((Y (Z 0x1c905565b4c37e134f094012157116) li nh dq dn)&&(Y (Z 0x3c06c60cc55225885e44174714d5d32d98df1422c844e5d475a8e044474a1505d62dc8e2) tu li dp dq))&&((Y (Z 0x5d148c5906d90c154d3d324785f50e) ja tu dp dp)&&(g9 kc 9 14 ef)))&&((Y (Z 0x65b7e10433943553d34163124571c9) kc kc ff ef)&&(g9 kc 9 14 ff)))&&((Y (Z 0x4455d18cb30048c78665c3444d00567ca1e24c14cd38250e8083c354f849) qt ru dp dp)&&(Y (Z 0x5dd5c58cb4984807864dc6443500567ca1e20594c151a50280855b543849) pu ru dp dp)))))&&((((((((Y (Z 0xc00816c668764860970a74b54c50d4ce48f5905d185e81f) jg je X X)&&(Y (Z 0x4495d58db7431612cf40859489a70212028e3477d97c12c65d21588c075e44c28b59711d88572341140a11c884) qe jg X X))&&((dx.all (fun a=>dp.contains a))&&(g9 rq 10 14 dx)))&&((Y (Z 0x9a0db01911c05815d79f49330d187) vm sg dt dy)&&(Y (Z 0x1421432c82c944e44f5d45d575a75b8e08e1) rt vm dt dt)))&&((Y (Z 0xd5094053012157116) iq lg ec ef)&&(ec.all (fun a=>dp.contains a))))&&(((((ec.all (fun a=>dt.contains a))&&(Y (Z 0xd18633cb2455576dd11010a24d85f0c73c15536d908e08800c006) jf qe X X))&&((Y (Z 0xc908302115504f11b14b5054a34d159d0483823204d434e41a0063007cc89834729910a404) lk kr dt dn)&&(Y (Z 0x400c11031c624728934c3cd40f6526d36947156167576d87197de85f8a1) xr tn dt dt)))&&((Y (Z 0x5c91438e175544f2db74b7575086944c60407de65234c1d858710189f71340d299) sk kr dp dn)&&(Y (Z 0x5d18cb69808050c39280621e65c0444d03567ca1e254f849) rn sk dp dp)))&&((Y (Z 0x15114b11010a0cd85f3c72415536d924f0c900e7a030818249461a18c006) uo rn dp dp)&&(Y (Z 0x1c97e134f04365b4d5) jq gj ec ec))))&&(((((Y (Z kz) ob ob dp dn)&&(Y (Z 0x20950382169508f39b5c57577511884827a061400e31a1c64c07de65204c358584716710) ux jl dp dp))&&((Y (Z 0x59a71b41911c89829d4e042135f06235e1e35025833815044c02055543d341225740e40f30d191248289187) vj sg du dy)&&(Y (Z 0x88958342171528f11b7cb4c53636571d105d3486421e00547ce4da40670029e11288c598) 53687094450 iu du dn)))&&((Y (Z 0x88958342171528f11b40b7052a311789159d2881028a059440e71a88658041e71228c11840770129f11388d599) jk iu du dn)&&(Y (Z 0x1c90554db6437e134f09409a65305901201815715d11611c) tp jh dq dn)))&&((Y (Z 0x3063470c23c824e5546da86040a44b) pa tp dq dq)&&(Y (Z 0x6507dc0563624c41ca7cd7d960c7980126cf85b0d568e81a0947518dd157) oz vj dq du))))&&(((((Y (Z 0x1c90437e135564f4db4577511c80427e06544ce35a28610089e41270c598716710) 13110450 iq dq dn)&&(Y (Z 0x3517e34cb0456571dd58a71664765338f82150908369521b688694486612) wf tu dq dp))&&((Y (Z 0x10228840e59471a8a0) lh kx dq dq)&&(Y (Z qz) kl lm dq du)))&&((Y (Z 0x1511100cd85f2473c15536d908e00c) jk qe X X)&&(Y (Z 0x1c01812422032842c56466076c868970a74b34c3ce4d25546586da7de860) nj je X X)))&&((Y (Z oy) li iq X X)&&(Y (Z ox) lx li X X)))))&&((((((((Y (Z 0x308408030f39038c7a182281e5dd4d949b51c59855a59551218920a206) oz lx X X)&&(Y (Z 0x39069c51682220408a1c138c69851281e0802062432022c5) wc oz X X))&&((Y (Z 0x814865074c854958a5cb60c68d64e6cf71075181f) lw wc X X)&&(Y (Z 0x2c85d475a1428e044e2c65d27581408de44c) ja lw X X)))&&((Y (Z 0x1421431442c82c92ca44e44f4505d45d55d675a75b75c8e08e18e2) mt je X X)&&(Y (Z 0x18849461a0027a030e) jo jg X X)))&&((Y (Z 0x2d921b1dd25819a29c44d38f38c1892061410830805d35155128df82181e) iu jo X X)&&(Y (Z jp) mv mo X X)))&&(((((Y (Z 0x491430a115500f11b4cb5c552349159d1c84c21e005418e29a7c60401de4d21cc8983474c141940a584422) gl io X X)&&(Y (Z 0x4916109500f11b4cb0855e351749159d1c80424e01d418e29a7c60401de4d21cc8983474df41940a5a2416) ln lf X X))&&((Y (Z 0x6da8600c25543ce248) jn ln X X)&&(Y (Z 0xc52511cd2cf29018c20e8632dd1d925b29c19821a55724b) gu jn X X)))&&((Y (Z 0x10228840e59471a8a0) lh kx du dr)&&(Y (Z 0x48648c0c154724d3d36d985f0c23c854e2546da86058a5905cb5d1) pa tp dn dq)))&&((Y (Z 0x28610089e59240c71828710189f59340d719) 233016 tj X X)&&(Y (Z 0x460cc15211809e24d2d329921f1022886ce75471a72045541b4218d689c8dd) lh kc dw dp))))&&(((((ee.all (fun a=>dw.contains a))&&(Y (Z 0x78678c7c77cd80880e10388928f59571b4211448ca2d05d675c462) ku ku el dx))&&((Y (Z 0x3063473881434492cf5d575b8e140a) ku ku eb dx)&&(Y (Z 0x6506d662268474a3d331f3814478528008c65035c9148) 45108341376 11451072 ed ef)))&&((Y (Z 0x2518633cb0c55576dd2903cd85f2470c15536d924f20e18c) ql rv dn dp)&&(Y (Z 0x2841c11802432022c5) js jn X X)))&&((dn.all (fun a=>a==4032||ed.contains a))&&([4032,fs,fh,fr].all (fun r=>(4032::[fs,fh,fr]).contains r)))))&&(((((dn.all (fun a=>a==fs||eb.contains a))&&([fs,fh,fr].all (fun r=>(fs::[fh,fr]).contains r)))&&((dn.all (fun a=>a==fr||el.contains a))&&([fh,fr].all (fun r=>(fr::[fh]).contains r))))&&((dn.all (fun a=>a==fh||ee.contains a))&&([fh].all (fun r=>(fh::[]).contains r))))&&((Y (Z qp) gc gn ea dn)&&(Y (Z 0xc124748c54d50e4cf5905d16d985f) gc gc dw ea)))))=true:=by decide +kernel
lemma a6:(((((((((((Y (Z 0x6d075662268464a24d2d319f20184c8d2800455383154) gc gn dv dq)&&(eb.all (fun a=>ea.contains a)))&&((Y (Z lc) mr lf X X)&&([fs,fh].all (fun r=>(fh::[fs]).contains r))))&&(([fs].all (fun r=>(fs::[]).contains r))&&(Y (Z lc) gc gc dq dn)))&&((Y (Z 0x1880027a049430e61a) jb iu X X)&&(X.all (fun a=>a==ft||dp.contains a))))&&((((([4032,fs,fh,fj,fq,fo,ft].all (fun r=>(ft::[4032,fs,fh,fj,fq,fo]).contains r))&&(X.all (fun a=>a==fq||ds.contains a)))&&(([4032,fs,fh,fj,fq,fo].all (fun r=>(fq::[4032,fs,fh,fj,fo]).contains r))&&(X.all (fun a=>a==fo||dq.contains a))))&&(([4032,fs,fh,fj,fo].all (fun r=>(fo::[4032,fs,fh,fj]).contains r))&&(X.all (fun a=>a==4032||dv.contains a))))&&(([4032,fs,fh,fj].all (fun r=>(4032::[fs,fh,fj]).contains r))&&(X.all (fun a=>a==fh||dw.contains a)))))&&(((((X.all (fun a=>a==fs||ea.contains a))&&(X.all (fun a=>a==fj||dy.contains a)))&&((Y (Z 0x7801817823036044857c67c834964a4cb84c84e6d05518d28d475689889a81e) gn gc X X)&&(X.all (fun a=>a==fm||dn.contains a))))&&(([fo,fm,fg,ft].all (fun r=>(fm::[fo,fg,ft]).contains r))&&([fo,fg,ft].all (fun r=>(ft::[fo,fg]).contains r))))&&(([fo,fg].all (fun r=>(fo::[fg]).contains r))&&(X.all (fun a=>a==fg||du.contains a)))))&&((((([fg].all (fun r=>(fg::[]).contains r))&&(Y (Z 0x1919b61d31849a79c14d2cf3115ce8d00c718b54884a0054c27c44978167a3) qi qq X X))&&(([63,4032,fj,fr,fg].all (fun r=>(fj::[63,4032,fr,fg]).contains r))&&([63,4032,fr,fg].all (fun r=>(fg::[63,4032,fr]).contains r))))&&(([63,4032,fr].all (fun r=>(4032::[63,fr]).contains r))&&(X.all (fun a=>a==63||dt.contains a))))&&(([63,fr].all (fun r=>(63::[fr]).contains r))&&(X.all (fun a=>a==fr||dz.contains a)))))&&(((((((([fr].all (fun r=>(fr::[]).contains r))&&(Y (Z 0x1c97e134f04365b4d5) jq gj X X))&&((Y (Z 0x44569838008c51220681e4043413c3) rm jq X X)&&(Y (Z 0x15114b11010a04d0470cf0c900e7a030818249461a18c006) og rn dp dp)))&&((Y (Z il) su mq dr dp)&&(Y (Z 0x48058128740d11371989f5025435c5) mv su dr dr)))&&((Y (Z 0x89089c12278d31949301f60118700c79880f39b5150a16832098ce45a5d41607422c875115d163) 920346624 mv dp dr)&&(Y (Z 0x3d086224a0c45566dc) 783998976 920346624 dp dp)))&&(((((Y (Z 0x914306115508f11b48b5c54e351159d7884c27e00547ce89a30604035e4d27cc41840758165f11388d71970a422) lf gu ef ec)&&(dp.all (fun a=>a==4032||dx.contains a)))&&(([63,4032,fh].all (fun r=>(4032::[63,fh]).contains r))&&(dp.all (fun a=>a==63||ec.contains a))))&&(([63,fh].all (fun r=>(63::[fh]).contains r))&&(dp.all (fun a=>a==fh||ef.contains a))))&&((Y (Z lc) ib io dp dp)&&(Y (Z 0x1001421031442862c82892ca40c44e40f4507126537546156966d76986da71b75c89e8e08a18e2) pc je X X))))&&(((((Y (Z 0x5c55d18cb48048c78665c4c40503567ca1e23414cd50250e80854354f849) jx gp dp dp)&&(Y (Z 0x8d12e35cb7577901a248a00461631c84d25f5470c16d33d980f22150908369539b18e4a060800231479a) wp sj dp dp))&&((Y (Z jy) 766955520 wp dp dp)&&(Y (Z 0x39182320b08551769d) ty sj dr dp)))&&((Y (Z 0x4c00461cc6523587de58110728d71341989f5c21482ce75445a8e07435c914f4552db8e140470a59071644574b5d1757) 903303168 ty dp dr)&&([63,4032,fh,fj,fo].all (fun r=>(fj::[63,4032,fh,fo]).contains r))))&&(([63,4032,fh,fo].all (fun r=>(fo::[63,4032,fh]).contains r))&&([63,4032,fh].all (fun r=>(fh::[63,4032]).contains r)))))&&((((([63,4032].all (fun r=>(63::[4032]).contains r))&&([4032].all (fun r=>(4032::[]).contains r)))&&((Y (Z il) pk gp X X)&&(Y (Z ox) my pk X X)))&&((Y (Z qz) vl my X X)&&(Y (Z 0x75a75b8e08e11421435d45d544e44f2c82c9) oe vl X X)))&&((Y (Z 0x4453413c3404300382) jx oe X X)&&(Y (Z ky) jc jx X X)))))&&((((((((Y (Z 0x38f44d19821b2d925a1dd29c5155d38218df083141) ur ms dz dz)&&(Y (Z 0x2c07414425c38c460730848978a68d50f8106d38567dc) qa ur du dz))&&((g9 qa 11 14 fc)&&(fc.all (fun a=>du.contains a))))&&((Y (Z 0x6892033a109580f51b70b28542311789159d50868258670089e29240c11810758141f71388d299) 23991508992 lz em dx)&&(Y (Z 0x68908322151580f39b70b1052a359789141d40810272059428e89a60661e60c64765f64d) qj lz em dx)))&&((em.all (fun a=>du.contains a))&&(g9 ma 10 14 em)))&&(((((Y (Z 0x9d38569151780b22305834064c4d27c61de39c68409051620a8223593410da3c26ce5548482600db3c3) 32723435550 jz es ee)&&(g9 32723435550 10 14 es))&&((g9 qa 11 14 (B 3067))&&((B 3067).all (fun a=>du.contains a))))&&((Y (Z 0x6e176328810272059440e89a28610089e59240c71865f722) vi ma fe em)&&(Y (Z 0x8d979b7dd89881a85c44d30f40c7c78898cb84680878a1410031005d34955928df) ia vi fb fe)))&&((g9 ia 10 14 fb)&&(g9 qa 11 14 (B 3070)))))&&((((((B 3070).all (fun a=>du.contains a))&&(g9 qa 11 14 du))&&((g9 ms 11 14 el)&&(el.all (fun a=>dz.contains a))))&&((Y (Z oy) ti qi X X)&&(Y (Z ox) th ti X X)))&&((Y (Z 0x5c55814c35444805028d188d7cf85078c80e85f8a171971b553595287289) qm th X X)&&(Y (Z 0x3006123416534422c814e7545da8e01432c944f5d575b8e14442ca1507565dc8e2) qs tp dq dq))))&&(((((Y (Z 0x4c004664c1d23587de50108768d21339981f68e5435496cf58458a7105c55cb751) sv ke dq ds)&&(Y (Z la) gg gg dv dq))&&((ed.all (fun a=>dv.contains a))&&(Y (Z 0xc90430a115500f11b00b3453a345731141d0887c239478e89a3464c031259804729910a416) mm gu eb dx)))&&((Y (Z 0x4805015825c34c454560668770874964a6cb48c58d4ce54f5105d16127136546d569675779881989a8db7dc85d) lu gu ej dx)&&(Y (Z 0x39081c5166a220408a7d91c138c69851281e08020685b24381a2028dd2c5) lu jn X X)))&&((Y (Z 0x20681e38c080698512) mm mr X X)&&(Y (Z 0xd5094053012157116) tz jh dn dn)))))&&((((((((dn.all (fun a=>a==fj||ej.contains a))&&([4032,fs,fj].all (fun r=>(fj::[4032,fs]).contains r)))&&(([4032,fs].all (fun r=>(fs::[4032]).contains r))&&(Y (Z 0x5095c35a148f4db20b2052a35171911dd08812000e05a00641e35804771f10a) ko iv ea ds)))&&((Y (Z 0x89a79b8197dc8d885d42032139f36245e3e35824835014c45c05452941952131d62d225720e24f1cd29018c2d1) lu gu ee ec)&&(Y (Z 0x8068650c21281839e10170758d29389941f1427485ce2d48da46014344974f8d55db2e188a89071689c5cb8d18d78dd) qw lz ej dx)))&&((Y (Z 0x48f60d78e1910104db7da1dd05c8542570d619e2611df8e02e31622c808a142) lu lf ed ef)&&([fs,fh,fj].all (fun r=>(fj::[fs,fh]).contains r))))&&(((((Y (Z 0x1880027a049430e61a) jb iu dn dn)&&(Y (Z jy) jz it dn dn))&&((eb.all (fun a=>dn.contains a))&&(ej.all (fun a=>dn.contains a))))&&(([fs,fh].all (fun r=>(fs::[fh]).contains r))&&(g9 ij 11 14 ej)))&&((g9 ij 11 14 ee)&&(g9 ij 11 14 eb))))&&(((((g9 ij 11 14 ed)&&(ed.all (fun a=>dn.contains a)))&&((Y (Z 0x4804c15025435845c5) it jz eg ee)&&(g9 uy 11 14 eg)))&&((g9 ij 11 14 dn)&&(g9 ur 11 14 ep)))&&((ep.all (fun a=>dz.contains a))&&(Y (Z 0x6c33e16d520b6853a309781151d50269428670041e11288c59828758189f71340d119422) 374956054 qf en es))))&&(((((Y (Z 0xd116310b08501705d8500a208a8047967dc54d01f7875014934996cf52100968361549b00e08819479a48c) lv pd en ev)&&(Y (Z 0xc22483ce5546da860) vz tn dt dt))&&((en.all (fun a=>dq.contains a))&&(en.all (fun a=>dt.contains a))))&&((Y (Z 0x31132334b3853d741d1903621ca2042561dc60d19f6476816d300f3a168908309521b48e02050278c) mu tx er en)&&(g9 mu 10 14 er)))&&((Y (Z 0x59d5455114cb4a389884080c7c66c469064a6d90c108d5530c785f3c23c8243) jm ib dw dp)&&(Y (Z 0xc21433063473c844940a38b44e44f5545d56da75b8608e1) gl jm dw dw)))))=true:=by decide +kernel
lemma b8:(((((((((((Y (Z 0x69b69838f38c20920608308051551282181e) uu gl dw dw)&&(Y (Z il) jm rk du du))&&((Y (Z 0xc915509b04302110f10845439a34232040e0472d311919f28d1465d24582c05de58c8d759d89141c) ib jm dy du)&&(ej.all (fun a=>dy.contains a))))&&((Y (Z 0xc904302115508f11b08b34532345739141d0087c27a031478e89a3464c049e59804735f35329910a5a2416) mr gu eb dx)&&(Y (Z 0x80938322109550f69b8cb4454577c83421e00544ce65a78630031288740129f11358d719404416) 688036457 qf eg es)))&&((Y (Z 0x10228840e5947987d989a85b81c8dd) jg nd er fc)&&(Y (Z 0x70b60964a6867476c88a37a17e281e41130f35038c10500304408065d69b65c6985974954d6512) jb jg ed er)))&&((((([63,4032,fs,fj].all (fun r=>(4032::[63,fs,fj]).contains r))&&(dn.all (fun a=>a==63||eg.contains a)))&&(([63,fs,fj].all (fun r=>(63::[fs,fj]).contains r))&&(Y (Z 0x1c90437e13554cf65b20b08582339751169d312416) kd ib dq dn)))&&((Y (Z 0xc914b08800604710a) ks iv ds ds)&&(Y (Z il) kd io dr dp)))&&((eo.all (fun a=>ea.contains a))&&(Y (Z 0x2c85d475a1428e044e) 255591360 lf ei ef))))&&(((((Y (Z il) lw ja eh dx)&&(Y (Z 0x39051c69682208420a4d93cc5586d285e0c024638f69b5158210832095dd) xq xM dr du))&&((Y (Z 0x68951521b08382138f64760674b70a) jh jh dr dn)&&(Y (Z 0x20008638c51269881e1c12432842c5) jg ke dr ds)))&&((Y (Z 0x69d08521151738b82318c6dc0c42505563ca8621cd) ko sk dr dp)&&(dr.all (fun a=>a==4032||eh.contains a))))&&(([4032,fs,fh].all (fun r=>(4032::[fs,fh]).contains r))&&(dr.all (fun a=>a==fh||ei.contains a)))))&&(((((dr.all (fun a=>a==fs||eo.contains a))&&(Y (Z 0x470c914b00608810a) ke jo X X))&&((Y (Z il) ni iq dn dn)&&(Y (Z qo) gh gh dw dn)))&&((Y (Z 0x38030640c3d235845e68134770d6d375f38810e0d41603c958f5e140a2e244b) lv su dt dr)&&(Y (Z 0x8175168d6cf71060c64e81f2d72132552961921d4) 234939278 lv dt dt)))&&((Y (Z 0xc91430a105510f01b14b2231d729119d0887d488e79a00665270c04758d10a) ks kr dt dn)&&(Y (Z il) kd io X X))))&&((((((((Y (Z qo) gh gh dv dr)&&(Y (Z il) ni iq X X))&&((Y (Z 0x3e13d520b0853a381751169d52039431e31235f353422416) qv qi X X)&&([63,4032,fs,fh,fj,fq,fo,fl,fm].all (fun r=>(fj::[63,4032,fs,fh,fq,fo,fl,fm]).contains r))))&&(([63,4032,fs,fh,fq,fo,fl,fm].all (fun r=>(4032::[63,fs,fh,fq,fo,fl,fm]).contains r))&&([63,fs,fh,fq,fo,fl,fm].all (fun r=>(63::[fs,fh,fq,fo,fl,fm]).contains r))))&&(([fs,fh,fq,fo,fl,fm].all (fun r=>(fh::[fs,fq,fo,fl,fm]).contains r))&&([fs,fq,fo,fl,fm].all (fun r=>(fs::[fq,fo,fl,fm]).contains r))))&&((((([fq,fo,fl,fm].all (fun r=>(fm::[fq,fo,fl]).contains r))&&(X.all (fun a=>a==fl||dr.contains a)))&&(([fq,fo,fl].all (fun r=>(fl::[fq,fo]).contains r))&&([fq,fo].all (fun r=>(fq::[fo]).contains r))))&&(([fo].all (fun r=>(fo::[]).contains r))&&(Y (Z 0x3003414422c814e5d475a8e01432c944f5d575b8e14442ca1505d675c8e2) ww li dq dq)))&&((Y (Z 0x4491438e17552cf5db38869440610089e71228c598347653) ld nz dq dq)&&(Y (Z 0x6c068670c65275e54150758d5df24228e2e010f161462) ld ld dw dq))))&&(((((Y (Z pn) jt gu ei ec)&&(Y (Z 0x88958342129510f71b80b5053a321709169d40828212089458e71a78648031e31258740129f11388d719) nf gj ei ec))&&((Y (Z jp) mu it ei ec)&&(ei.all (fun a=>dw.contains a))))&&((Y (Z tr) oo rq eo dx)&&(g9 oo 10 14 eo)))&&((Y (Z 0x60c61264d6531422c874e4545da8e06cf6d57107165d1757) qj lz eh dx)&&(Y (Z 0x8508308039138f38c82382181e69d69b69851751551220b209206) 23991420288 qd eh dx))))&&(((((g9 oj 10 14 eh)&&(Y (Z 0x30e7a018800249461a) qc rn dp dp))&&((Y (Z lc) pd mq dp dp)&&(Y (Z 0x30944342135538f39b00b12305709109d4880425a04d44ce35a29e1d21cc1d871f653716710) rj py dt dp)))&&((Y (Z tr) ln gu eo dx)&&(Y (Z pn) jt gu ep dx)))&&((Y (Z il) jt gu ek ec)&&(Y (Z il) jt gu eh dx)))))&&((((((((Y (Z 0x20e24f1cd29018c2d1) jt ln X X)&&(Y (Z 0x8951581b2036a138f10859489a28272040e10759389928171f40d28659271810089e40c10b59789d285723411) me jh dr dn))&&((Y (Z 0x48648c08150720d39369981f38850e54954f58a5905cb5d1) xN tp dr dq)&&(Y (Z 0x20038608c69251881e1c13476532423c80ce6d455a8606d528440a7162c544b757) 15036113792 ti X X)))&&(([63,4032,fs,fh,fr,fg].all (fun r=>(4032::[63,fs,fh,fr,fg]).contains r))&&(dr.all (fun a=>a==63||ek.contains a))))&&(([63,fs,fh,fr,fg].all (fun r=>(63::[fs,fh,fr,fg]).contains r))&&([fs,fh,fr,fg].all (fun r=>(fh::[fs,fr,fg]).contains r))))&&(((((dr.all (fun a=>a==fr||ep.contains a))&&([fs,fr,fg].all (fun r=>(fr::[fs,fg]).contains r)))&&(([fs,fg].all (fun r=>(fs::[fg]).contains r))&&(Y (Z pt) js gu eb dx)))&&((Y (Z 0x8c95c34612d514f75b44b4454634578085023a039478648031e31288758141f29310d71940a404422416) js gu el dx)&&(Y (Z kz) jn gu eg ec)))&&((Y (Z pt) js gu ed ec)&&(Y (Z 0x4909511b02114f4c859a4a05ce29919f2cd8988cc28b59771d1058a371141c) jm kd X X))))&&(((((Y (Z 0x4d94db05d3581da7dc50d1cf09138c20e8105877c910b80628888a5414c34c55807c28445d37d28548d689e) ld nz dn dt)&&([63,4032,fs,fr,fl,fg].all (fun r=>(4032::[63,fs,fr,fl,fg]).contains r)))&&(([63,fs,fr,fl,fg].all (fun r=>(63::[fs,fr,fl,fg]).contains r))&&([fs,fr,fl,fg].all (fun r=>(fr::[fs,fl,fg]).contains r))))&&(([fs,fl,fg].all (fun r=>(fs::[fl,fg]).contains r))&&(Y (Z 0x34939541b4433211c81d429a2c21a034e0472d311914101f44d0060128988c015759d10a116) gl ib ea dn)))&&((Y (Z 0x69b69d6981cd20f2512cc18e29018920b08308508051551751282182381e) jm gl dv ea)&&(Y (Z 0x8916105510f01b80b7d789179d1d428e19a65270c58d) ld ld dt dn))))&&(((((Y (Z 0x20b20920782382181f09114f11000c0cd04e04508369d69b699517515513) ll qe X X)&&(Y (Z 0x6506966226c474a39331f3c14478128408c60951495c8) sd mv X X))&&((Y (Z 0x25a21b1d929c1982dd8600c255420e24f1cd29018c2d1248) vf sd X X)&&([63,4032,fh,fr,fo,fl,fm,fg].all (fun r=>(63::[4032,fh,fr,fo,fl,fm,fg]).contains r))))&&(([4032,fh,fr,fo,fl,fm,fg].all (fun r=>(4032::[fh,fr,fo,fl,fm,fg]).contains r))&&([fh,fr,fo,fl,fm,fg].all (fun r=>(fr::[fh,fo,fl,fm,fg]).contains r))))&&(([fh,fo,fl,fm,fg].all (fun r=>(fh::[fo,fl,fm,fg]).contains r))&&([fo,fl,fm,fg].all (fun r=>(fo::[fl,fm,fg]).contains r))))))&&(((((((([fl,fm,fg].all (fun r=>(fm::[fl,fg]).contains r))&&([fl,fg].all (fun r=>(fl::[fg]).contains r)))&&((Y (Z 0x9112314b0050570dd81010a7847d685c68d85f0c76016536d938f82108930369539b20e7a000818231419a606480) pg ux dt dp)&&(eg.all (fun a=>dt.contains a))))&&((eg.all (fun a=>dn.contains a))&&(Y (Z 0x60660c61208168720d39351981f50868e6c96cf6d570a71071674b751757) xx tp dr dq)))&&((ek.all (fun a=>dt.contains a))&&(ek.all (fun a=>dr.contains a))))&&(((((dt.all (fun a=>a==fl||ek.contains a))&&([fl,fm].all (fun r=>(fl::[fm]).contains r)))&&((dt.all (fun a=>a==fm||eg.contains a))&&([fm].all (fun r=>(fm::[]).contains r))))&&((Y (Z 0x6106966e274464a18d21325f2c178c6d881285e8c02468cf75b0950e11432c980e0a05c2151) se xf dt dn)&&(Y (Z ox) oo se dt dt)))&&((Y (Z 0x69d39120b085517823) ng jq ek ec)&&(Y (Z 0x69d08551121738b82348c1925902964cd1d320e21454f255) md jq X X))))&&(((((Y (Z 0x5c55815434c44805028d188d84f7d078c80e719287) nf md X X)&&(Y (Z 0x45a3db39941c35831d8e08df8de1421411405d45d35d230e44d2c82c72c6) 60144451640 sd X X))&&((Y (Z 0x74570464138f82120968351509b600) qb 60144451640 X X)&&(Y (Z 0x3401c11c27c36444c538620780968a50b3cc80d7ce84f6d05516d26936548957167178988db75c85e) kt qg X X)))&&((Y (Z pp) ph jl X X)&&(Y (Z 0x6c05410c22433c48456064876c860930a78b70c58d3ce70f8916525546557d769881d81e860) pg ph X X)))&&((Y (Z 0x2d921b1dd19825a29c44d38f1410835d35158df821) rc pg X X)&&(Y (Z 0x2e35c57573101a278a48461601c1df4c165330f7a118960301549b22050269419e) rp rc X X))))&&(((((Y (Z 0x44e75a5d48e01422c8) wm mv X X)&&(Y (Z 0x8308038f38c82181e69b698515512209206) kv jf X X))&&((Y (Z 0x5914e348b50555d36230a3843dc787801859609683008) nv qx X X)&&(Y (Z 0x71060d31949379f0011876cf68e751) ol kl X X)))&&((Y (Z ky) jj lj X X)&&(Y (Z il) mz gj X X)))&&((Y (Z 0x20b20782381f39138d08508169d699517513) kk jc X X)&&(Y (Z 0x6d03dc5562628440ca60d31949319f78100701e1800e124368e2202027512e32c5) mx kl X X)))))=true:=by decide +kernel
lemma c7:(((((((((((Y (Z 0x14902109504f11b5cb0854a35174d159d4c804232039434e41a4863127cc89834729958a416) 31146116957 jl X X)&&(Y (Z 0x64c68f60d6ce7517101d821b19925a2dd29c4d25157de8211c6209040083) vg nf X X))&&((Y (Z 0xc908804700614b10a) vh vg X X)&&(Y (Z 0x7193a03e141f36231e4635025435814c44805c5287) xh vh X X)))&&((Y (Z 0x8c07415c21432c44457c66474c874964a34b78c60d48e8cf7d07918526d35547957568d789871975a89b7dd81e8e1) 62174531193 xe X X)&&(Y (Z 0x75c3a03e135f46231e4231445d62ca) kt kt ea dz)))&&((Y (Z 0x68908382121538f51b64b0457e31d73514dd5086944c60407de65234c1d870a716) ve px dr dn)&&(Y (Z 0x69d38551109780b22330048c78665c3444d00567ca1e24c14cd50250e3c354f849) 25081937943 sk dr dp)))&&(((((Y (Z 0x5433e15c54635023a048031e28758141f11388d719) sc vt dr dr)&&(Y (Z 0x2c01c61cc21225829e74164724d6936d971f1427482ce1540da1204436cf2d54218c470a7108d65c544b751) um rz dt dr))&&((Y (Z 0x18b7a36116cf71074c64d68e7456c370460064168261d497) qk lz eu dx)&&(dv.all (fun a=>a==fq||eu.contains a))))&&(([fq,fm,fg,ft].all (fun r=>(fq::[fm,fg,ft]).contains r))&&(dv.all (fun a=>a==fm||ed.contains a))))&&(([fm,fg,ft].all (fun r=>(fm::[fg,ft]).contains r))&&(dv.all (fun a=>a==ft||dx.contains a)))))&&((((([fg,ft].all (fun r=>(ft::[fg]).contains r))&&(dv.all (fun a=>a==fg||fb.contains a)))&&((Y (Z 0x8008120620738c38d51251369869981e81f) ui ia dv dv)&&(Y (Z 0x4807864c17c750280858388940f11571b2a15c58cb) ro it dr dr)))&&((ep.all (fun a=>dr.contains a))&&([63,4032,fr].all (fun r=>(fr::[63,4032]).contains r))))&&((dp.all (fun a=>a==fr||fd.contains a))&&([63,4032,fr,fl].all (fun r=>(fr::[63,4032,fl]).contains r)))))&&(((((Y (Z 0x5c55d148048c65c4c40503561ca7e26d95410cd3d324785f50250e) 425984025 ke ds ds)&&(Y (Z 0x4804c15025435845c5) jz it ds ds))&&((Y (Z 0x48c0c124754d3d36d985f50e5905d1) nj ke ds ds)&&(Y (Z pp) ph jl ds ds)))&&((Y (Z 0x4457418c32c44405c231160d78f19048e62365f6611e275e4e06d925c55a1972531d52962d229420a) vk ko ds ea)&&(Y (Z 0x54985b84350881a8025c72d38d974115f44d58629289870011e40c15d8c511c884) uq sw dn dn)))&&((Y (Z 0x3c93e138b08522351781169d8083a030631e34735f40a422) my gp dr dp)&&(Y (Z 0x79085c8967e28048ca60d6d98536df68174718c2588d275e2002c62cf2db7552613834498ce75a2d44602c25c85d18dd2c5) kk my dw dr))))&&((((((((Y (Z jp) mu it dy dn)&&([63,4032,fh,fj,fr,fq,fl,fm,fg,ft].all (fun r=>(fr::[63,4032,fh,fj,fq,fl,fm,fg,ft]).contains r)))&&(([63,4032,fh,fj,fq,fl,fm,fg,ft].all (fun r=>(fj::[63,4032,fh,fq,fl,fm,fg,ft]).contains r))&&([63,4032,fh,fq,fl,fm,fg,ft].all (fun r=>(fg::[63,4032,fh,fq,fl,fm,ft]).contains r))))&&(([63,4032,fh,fq,fl,fm,ft].all (fun r=>(fh::[63,4032,fq,fl,fm,ft]).contains r))&&([63,4032,fq,fl,fm,ft].all (fun r=>(fm::[63,4032,fq,fl,ft]).contains r))))&&(([63,4032,fq,fl,ft].all (fun r=>(fq::[63,4032,fl,ft]).contains r))&&([63,4032,fl,ft].all (fun r=>(ft::[63,4032,fl]).contains r))))&&((((([63,4032,fl].all (fun r=>(fl::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r)))&&(([63].all (fun r=>(63::[]).contains r))&&(Y (Z 0x20a20682281e39038c08408069c698516512) kx lh dw dw)))&&((eh.all (fun a=>dv.contains a))&&(Y (Z la) gg gg ea dn)))&&(([4032,fs,fh,fj].all (fun r=>(fs::[4032,fh,fj]).contains r))&&([4032,fh,fj].all (fun r=>(4032::[fh,fj]).contains r)))))&&((((([fh,fj].all (fun r=>(fh::[fj]).contains r))&&(dr.all (fun a=>a==fj||er.contains a)))&&((Y (Z il) pk gp dr dp)&&(Y (Z 0x68908382151538f21b20b08582351739169d6886460407de4d234c1d870a) oj jc dr dn)))&&((Y (Z 0x30030148260378418538648750868980a50b3cc60d54e6cf8506916925535d47558d66d975a7dc85e85f8e0) ma ia dr dv)&&(Y (Z 0x6895033a121580f09b70b58542329789111d08869410628089e71240c59858770141f11388d299) 32723558400 px dr dn)))&&((g9 ms 11 14 ew)&&(ew.all (fun a=>dz.contains a)))))&&(((((Y (Z 0x1c90437e13554cf65b20b08582339751169d1880027a031448e61a1c60407de4d234c658353416) je iu dq dn)&&(Y (Z 0x5403c16c22448454c63476483c934a7cb58c40d70e89159361479771981d89f) xw je dq dv))&&((g9 ij 11 14 (B 3951))&&((B 3951).all (fun a=>dq.contains a))))&&((g9 ij 11 14 fa)&&(fa.all (fun a=>dq.contains a))))&&((g9 ij 11 14 ez)&&(ez.all (fun a=>dq.contains a))))))&&((((((((g9 ij 11 14 (B 3965))&&((B 3965).all (fun a=>dq.contains a)))&&((g9 tx 10 14 en)&&(g9 ij 11 14 dq)))&&((g9 vi 10 14 fe)&&(Y (Z 0x1c90437e14d534f65b1c80427e04d434e65a) 38168168675 qi X X)))&&((Y (Z 0x39921b69d09851a81c44d2cf51114c5ce8d05075095cb0464c87ca5c15034c55005428445d55127968df8e182381e) 41439881600 qq X X)&&(Y (Z 0x3c05412426c38446c540658728870988a84b38c50d88e68f8107117125d38547558d66d78586d98da7dc89e) 8255455 vc ds dz)))&&(((((Y (Z kz) 14646775 8255455 ds ds)&&(Y (Z 0x4d94db05d1d835a7dc58d7cf11128c40e89050758908b20688880a5c15c30801028c45535927d485685f89e) nt mh X X))&&((Y (Z 0x43107a25dd4d955b49c59851a18a) ny nt X X)&&(Y (Z 0x5095435e159548f4db20b5052232971911dd08858252011400e05a00648049e4123580474c14df71310a5a2) xn iv ea ds)))&&((et.all (fun a=>ds.contains a))&&(et.all (fun a=>ea.contains a))))&&((g9 ml 13 14 ey)&&(ey.all (fun a=>ds.contains a)))))&&(((((g9 ml 13 14 ex)&&(ex.all (fun a=>ds.contains a)))&&((g9 ml 13 14 et)&&(g9 ml 13 14 eu)))&&((eu.all (fun a=>ds.contains a))&&(g9 ml 13 14 (B 4030))))&&(((B 4030).all (fun a=>ds.contains a))&&(g9 ml 13 14 ds))))&&(((((g9 ms 11 14 dz)&&(Y (Z la) gg gg dy dr))&&((Y (Z 0x470c914b00608810a) ks iv dy dy)&&(Y (Z 0x6d954d4cf5d148c50e5902470c185f) io ib dy dy)))&&((Y (Z 0x4894db5c35a150f1884941da2c22a018e60774171f60d30644041e44b12340a) mh ny dy dq)&&(Y (Z 0x6096c372175568f65b00b64512365709105d7887028a011488e7da60029e61228c1d82877c141f71388d8994045a2) gp jc dy dn)))&&((Y (Z 0x3493c332145538f41b4cb4454a351159d1c83421a04d41ce29a7c63007cc89804711910a404) jx jc ea dn)&&(Y (Z 0x8cb8497ca7868878085d154f4d048c58d50e04465c) 869219520 jx dw ea)))))&&((((((((Y (Z 0x1c028c2d225821e7c120788d8d385981f80210e1540da84370f7558844568c5) 971480697 rb dw dp)&&(Y (Z 0x1001034063473883093ca44b3cc40f7126536946156d67576d871b89e8a1) qu je ea dv))&&((Y (Z qp) lp lp dv dq)&&(Y (Z 0x39081c5166a208420a7d979838f69b51582108320981a8dd) qu kl X X)))&&((du.all (fun a=>a==fj||em.contains a))&&([4032,fs,fh,fj].all (fun r=>(fj::[4032,fs,fh]).contains r))))&&((Y (Z 0xc03c634738830940a44b6d265369461571675785e) sv je X X)&&([4032,fs,fh,fj,fo,fl,fm,fg,ft].all (fun r=>(fo::[4032,fs,fh,fj,fl,fm,fg,ft]).contains r))))&&((((([4032,fs,fh,fj,fl,fm,fg,ft].all (fun r=>(fm::[4032,fs,fh,fj,fl,fg,ft]).contains r))&&([4032,fs,fh,fj,fl,fg,ft].all (fun r=>(ft::[4032,fs,fh,fj,fl,fg]).contains r)))&&(([4032,fs,fh,fj,fl,fg].all (fun r=>(fl::[4032,fs,fh,fj,fg]).contains r))&&([4032,fs,fh,fj,fg].all (fun r=>(fj::[4032,fs,fh,fg]).contains r))))&&(([4032,fs,fh,fg].all (fun r=>(fg::[4032,fs,fh]).contains r))&&(Y (Z kz) ut fw X X)))&&((Y (Z 0xd13e384b5452576dd0503627ca4c41d665c4cd05f4c74c154f0e154954308e0a008850200c01e006480) js gu ee ec)&&(Y (Z 0xc50048517cd8cf79088c80e6e365f76162271e6a055d4d95db49c59851a2571d32d519629221424b18a) qw qd eb dx))))&&(((((Y (Z 0x88959529b10372140f80881a7c77d98c65d22d814075e44c70b59789d1052a341188a89c) qk rl el dx)&&([4032,fs,fh,fj,fr].all (fun r=>(fr::[4032,fs,fh,fj]).contains r)))&&((Y (Z 0x3493033a145541b04b0050a301731111d4c848252001430e59a7c67808987c14df2998845a2) uf gv ea dn)&&(ew.all (fun a=>dq.contains a))))&&((ez.all (fun a=>ea.contains a))&&(dq.all (fun a=>a==fs||ez.contains a))))&&(([63,fs,fh,fr].all (fun r=>(fs::[63,fh,fr]).contains r))&&(dq.all (fun a=>a==fr||ew.contains a)))))&&((((([63,fh,fr].all (fun r=>(fr::[63,fh]).contains r))&&(dq.all (fun a=>a==63||en.contains a)))&&((dq.all (fun a=>a==fh||fa.contains a))&&(Y (Z 0x5102314b0c509711d65062210a6c46961cd19f0c72412136d920f4a108954351569b50e32008818c006480) kd gl dv dq)))&&((Y (Z 0x4453004043413823c3) uv jq X X)&&(Y (Z 0x69d08539151720b823) ng jq X X)))&&((Y (Z 0x4508335138f7e38211dd2d921b29c19825a4d7515) 32715696030 rj dt dt)&&(Y (Z 0x6cb74970a6466076888637de3d134c0c50405574d2) 63265312384 jc X X)))))=true:=by decide +kernel
lemma m4:(((((((Y (Z 0x4cb34964a7c60484a33216220205516d00ce50568459d) lj jj dq dv)&&(Y (Z 0x3063470c23c824e5546da8601434492cf5d575b8e140a44b) gl jm du du))&&(Y (Z 0x10028640c71289859e6537d969481a1432c944f7558db5e189689c8d78dd) og sr du ds))&&((Y (Z 0x14b10a0470c9088006) 29451202587 gv dn dn)&&(Y (Z 0x44e75a5d48e02c8142) jc kk dw dw)))&&((((Y (Z ky) lj jj dp dw)&&((Y (Z 0x1510cf11000c04d08e) oe jx dt ea)&&(Y (Z 0x11d01105708b0e38980c078c7d280685e59c0447d04d650a5624d954d6876df51a80e26084f) qc ks dz ds)))&&([63,fs,fh,fj,fr,fq,fo,fm,fg,ft].all (fun r=>(fr::[63,fs,fh,fj,fq,fo,fm,fg,ft]).contains r)))&&(([63,fs,fh,fj,fq,fo,fm,fg,ft].all (fun r=>(fh::[63,fs,fj,fq,fo,fm,fg,ft]).contains r))&&([63,fs,fj,fq,fo,fm,fg,ft].all (fun r=>(fs::[63,fj,fq,fo,fm,fg,ft]).contains r)))))&&(((([63,fj,fq,fo,fm,fg,ft].all (fun r=>(63::[fj,fq,fo,fm,fg,ft]).contains r))&&([fj,fq,fo,fm,fg,ft].all (fun r=>(fj::[fq,fo,fm,fg,ft]).contains r)))&&([fq,fo,fm,fg,ft].all (fun r=>(ft::[fq,fo,fm,fg]).contains r)))&&(([fq,fo,fm,fg].all (fun r=>(fm::[fq,fo,fg]).contains r))&&([fq,fo,fg].all (fun r=>(fg::[fq,fo]).contains r)))))&&((((Y (Z 0x64b68970a6067476c87e382135138f0450834d7515) ug rh X X)&&(([fs,fq,fl,fm,ft].all (fun r=>(fs::[fq,fl,fm,ft]).contains r))&&([fq,fl,fm,ft].all (fun r=>(ft::[fq,fl,fm]).contains r))))&&([fq,fl,fm].all (fun r=>(fm::[fq,fl]).contains r)))&&(([fq,fl].all (fun r=>(fl::[fq]).contains r))&&([fq].all (fun r=>(fq::[]).contains r)))))=true:=by decide +kernel
lemma j0:((((((((d4 xM 4202496 856064 255 0 0 4 Tq)&&(d4 iu 604111360 s6 kq 0 0 6 Ss))&&((d4 je 84934784 34341184 kq 0 0 6 Su)&&(d4 kr 23069312 xi gr 2080 2145 8 Sv)))&&((d4 rl 17716740608 43352329216 wd 0 0 7 Sw)&&(d4 je 84934784 34341184 kq 0 0 5 Jo)))&&((d4 mb 17179878030 15032501520 fu ic 0x8e28a2 9 Ta)&&(d4 ms 17716880042 45533465616 fy ik 0x8628a2922 11 Tb)))&&(((((d4 vn 17252220928 4563402752 255 0 0 4 Tc)&&(d4 174720 139904 34816 255 0 0 4 Td))&&((d4 iq wy xv kq 0 0 6 Te)&&(d4 qf 17746100256 35702177809 jv 32 33 8 Tf)))&&((d4 pd 553787434 167809025 gr 0 0 8 Jk)&&(d4 jz 632422912 134535488 fx ie 0x238618e5965 10 Jl)))&&((d4 ow tq 559104 wd 32 34 7 Jm)&&(d4 kc xd s5 gr ic 0x8a4921 9 Jn))))&&(((((d4 gu vr vd jv 32 35 8 Jp)&&(d4 wo 549453986 302517264 jv 2080 2275 8 Jq))&&((d4 rq 17729323170 36809739280 qy ic 0x862865 10 Jr)&&(d4 mq sq 168558593 gr 0 0 7 Js)))&&((d4 sg 17268998144 5637406720 kq 0 0 6 Jt)&&(d4 lg 564134400 134481984 kq 32 33 6 Ju)))&&((d4 gu vr vd jv 2080 2147 8 Jv)&&(d4 kr 23069312 xi gr 32 34 7 Jw))))&&(((((d4 kc xd s5 gr ic 0x8618e3 8 Jy)&&(d4 wq 547496618 s5 0x3ffffffffffff ic 0x924920 9 Jz))&&((d4 sj 551551018 436731920 gr 0 0 7 Ka)&&(d4 uk 17731420202 45533888528 fx 2080 2146 9 Kb)))&&((d4 rk 17194549930 45097683984 fu iw 0x228a2 9 Kd)&&(d4 kx 11674240 575744 gr 32 33 8 Kf)))&&((d4 15445690 14820010 625680 gz ic 0x8228a4 9 Kg)&&(d4 iq wy xv kq 0 0 5 Kj))))=true:=by decide +kernel
lemma j1:((((((((d4 lf 564134528 168560704 jv 2080 2145 7 Kk)&&(d4 mo wv s6 gr 32 32 6 Kl))&&((d4 ss 3154574 573696 wg 32 32 6 Km)&&(d4 kx 11674240 575744 gr 32 33 7 Ko)))&&((d4 tj 131624 38977 kq 0 0 4 Kp)&&(d4 ow tq 559104 wd 0 0 5 Kq)))&&((d4 ku vq 42949774336 jv 32 32 8 Ks)&&(d4 11451072 tq 825408 jv 32 32 8 Kv)))&&(((((d4 qq 537010816 436308992 gr 0 0 6 Ll)&&(d4 ja 547357312 xu kq 32 34 7 Lp))&&((d4 wr 547357354 xu wg 32 32 8 Lq)&&(d4 nz sn 33577281 fu 32 34 8 Lu)))&&((d4 pb wx xm fu iw 0x228e3 8 Lw)&&(d4 wn 634519552 268787008 fu 32 32 8 Lx)))&&((d4 rb 636617216 403037504 fy ie 0x218a5961924 10 Ly)&&(d4 ma 17246986880 15468709120 jw ic 0x9228a3 10 Ma))))&&(((((d4 mo wv s6 gr iw 0x228a0 7 Me)&&(d4 uy qr 48452655425 gq 32 32 11 Mm))&&((d4 tx 74457102 436846608 fx gx 0x258618e5 10 Mn)&&(d4 nd 17179878016 10737517568 kq 0 0 7 Mq)))&&((d4 mh 83894926 167825729 fx ie 0x218a28a28a2 8 Nh)&&(d4 nz sn 33577281 fu iw 0x238a2 9 Nj)))&&((d4 xg 91226636 403035473 gq 32 32 10 Nl)&&(d4 oj 17254318720 15469118720 fu iw 0x228a2 10 Nn))))&&(((((d4 py 17733656618 46607208465 gq gx 0x228a2922 10 No)&&(d4 xf 91226752 436995392 qy ic 0x8a4921 9 Oh))&&((d4 xp 87040014 168611841 fx gx 0x23864921 9 Oi)&&(d4 qg 564273152 46339493888 gz 0 0 7 Ok)))&&((d4 we 11665964 317761 fx 32 33 6 Om)&&(d4 qx 15860268 384337 fy iw 0x218e3 8 On)))&&((d4 lj 17748336640 46607994880 gq ic 0x8608e3 9 Ov)&&(d4 xe 91234318 437112849 fy 2080 2080 9 Ow))))=true:=by decide +kernel
lemma k4:(((((((d4 ul 17748329000 44426435665 ta iw 0x20821 10 Ox)&&((d4 ri vs 48318504273 xy gx 0x228a28e2 8 Oy)&&(d4 pw 17800757804 48721157457 si ii 0x862924921863 10 Oz)))&&((d4 uh 17816486400 48721419584 im gx 0x209238e1 10 Pa)&&(d4 mf wt xl gi ly 0x9219219238e38a2 10 Pb)))&&((d4 pv 17816485932 48721416209 gi ir 0x238e38e49248a2 10 Pc)&&(d4 kt vq 44023782464 gz 0 0 8 Fu)))&&((((d4 kg vp uz im iw 0x21921 10 Hf)&&((d4 kg vp uz im ly 0x8a28e49248a1863 10 Hg)&&(d4 px vs 47244758288 gz ic 0x8e28e2 8 Pl)))&&((d4 vt 87040000 16274739200 jw 32 32 8 Gi)&&(d4 rz 17263763470 16542453777 ip ii 0x862961961923 10 Gj)))&&((d4 jj vo vb gq 32 32 10 Gm)&&(d4 pb wx xm fu 2080 2209 8 Fb))))&&((((d4 mf wt xl gi ii 0x8a28a29248a2 11 Fc)&&((d4 jc 17748197888 44426333248 fu gx 0x239248a3 9 Pg)&&(d4 ny 630333568 34363712 fx gx 0x238a28a2 9 Po)))&&((d4 vc sn 41909508417 fy ic 0x8a28a2 9 Ey)&&(d4 ts 620896942 167827777 fy gx wj 10 Ez)))&&((d4 nr wu xo gi ly 0x8a28a28628a5965 11 Hh)&&(d4 nr wu xo gi ir 0x228a28628a5965 11 Hi))))&&(((((d4 ml 636625582 437116241 nq kf xQ 13 Fd)&&(d4 lp wz xk fx ic 0x8e3920 9 Fi))&&((d4 nt 617750656 302599424 fx 2080 2275 9 Fk)&&(d4 lp wz xk fx iw 0x20862 8 Fm)))&&((d4 ue 17783988910 49828449552 fz 32 32 11 Gb)&&(d4 uj ou 46171787281 fy 32 32 10 Gl)))&&((d4 jj vo vb gq 32 32 10 Gr)&&(d4 rh 17180009134 49392241936 fy ie 0x238e38e3923 9 Gz))))=true:=by decide +kernel
lemma b6:(((((((l4 iv 18883200 xt gr)&&((l4 gj nl mw gz)&&(l4 jl sq va fu)))&&(l4 b9 gw jd fk))&&((l4 ig qn qh fy)&&(l4 gn ot oi fx)))&&((((l4 io sp s4 fu)&&((l4 gc so sy fx)&&(l4 gp pf pl fu)))&&(l4 gg pe pm fu))&&((l4 gh oc nm fu)&&(l4 it qr ud fx))))&&((((l4 ij sl sx fp)&&((l4 ib tw uc fu)&&(l4 gm np mi fp)))&&(l4 fw iy iz fp))&&((l4 kn 74457742 xj fp)&&(l4 ga ju jr fv))))&&((((l4 ia sh ry jw)&&((l4 gf lq lr fp)&&(l4 gv os ov ip)))&&(l4 gl ou rx fu))&&((l4 gb km kh fz)&&(l4 gy oq oh gk))))=true:=by decide +kernel
lemma e9:((((((((((b5 iv 0 0 8 Sx)&&(b5 iv 0 0 8 Sy))&&(b5 iv 2080 2145 8 Sz))&&(b5 gj iw 0x21862 9 Jx))&&((((b5 jl 32 32 8 Lv)&&(b5 b9 ie 0x25924924966 14 Kc))&&(b5 ig 2080 2081 10 Ke))&&(b5 gn 2080 2208 9 Kh)))&&((((b5 ig 2080 2080 10 Ki)&&(b5 io iw 0x22822 8 Kn))&&(b5 gn 32 32 9 Kr))&&(b5 gn 32 32 9 Kt)))&&((((b5 gn 32 32 9 Ku)&&(b5 gn 32 32 9 Kw))&&(b5 gn iw 0x21924 9 Kx))&&(b5 gc 32 32 9 La)))&&(((((((b5 gc ic 0x8a1923 9 Lb)&&(b5 gc 32 32 9 Lc))&&(b5 gc 32 32 9 Ld))&&(b5 gc ie 0x238638e38e1 9 Le))&&((((b5 ig ie 0x20922865964 10 Ky)&&(b5 ig ik 0x825962924 10 Kz))&&(b5 ig ie 0x209258628a4 10 Lf))&&(b5 gj 32 34 8 Lg)))&&((((b5 gj 2080 2082 8 Lh)&&(b5 gj 2080 2210 8 Li))&&(b5 gj 0 0 8 Lj))&&(b5 gj 0 0 8 Lk)))&&((((b5 gj iw 0x218a2 8 Lm)&&(b5 io 32 32 9 Ln))&&(b5 io iw 0x24862 9 Lo))&&(b5 io 32 32 9 Lr))))&&(((((((b5 io ie 0x249219238e2 9 Ls)&&(b5 gp gx wj 9 Lt))&&(b5 gp 2080 2210 8 Oo))&&(b5 gp 0 0 8 Op))&&((((b5 gp 0 0 8 Oq)&&(b5 gp 0 0 8 Os))&&(b5 gp 0 0 8 Ot))&&(b5 gp 2080 2210 8 Ou)))&&((((b5 b9 0x20820820820820820 0x258e49249a69a5963 14 Lz)&&(b5 gg gx 0x229208e3 9 Mb))&&(b5 gg 32 32 9 Mc))&&(b5 gg 32 32 9 Md)))&&((((b5 gg gx 0x248638e1 9 Mf)&&(b5 gh 32 32 9 Mg))&&(b5 gh 32 32 9 Mh))&&(b5 gh 32 33 9 Mi))))&&(((((((b5 gh 32 32 9 Mj)&&(b5 gh ik 0x8a49238e1 9 Mk))&&(b5 it ik 0x8a2864924 9 Ml))&&(b5 ij mj wl 11 Hd))&&((((b5 ij vy vx 11 Hk)&&(b5 ij mg wi 11 Ho))&&(b5 ij mj wk 11 Hp))&&(b5 ib 32 32 9 Mo)))&&((((b5 ib 32 32 9 Mp)&&(b5 ib 32 33 9 Mr))&&(b5 ib gx 0x229248e2 9 Ms))&&(b5 gm 2080 2081 10 Mt)))&&((((b5 gm 2080 2145 10 Mu)&&(b5 gh 32 32 9 Mv))&&(b5 gh 32 32 9 Mw))&&(b5 gh 32 33 9 Mx))))=true:=by decide +kernel
lemma f0:((((((((((b5 gh ik 0x8e18a4923 9 My)&&(b5 gm 2080 2080 10 Mz))&&(b5 gm ik 0x823965924 10 Na))&&(b5 gm 32 33 10 Nb))&&((((b5 gm 32 32 10 Nc)&&(b5 gm ii 0x8628a2964923 10 Nd))&&(b5 gm 32 32 10 Nf))&&(b5 gm 32 33 10 Ng)))&&((((b5 gm ir 0x249248618a48e4 10 Ni)&&(b5 it ic 0x8a4862 9 Nk))&&(b5 b9 ik 0x8e49648e4 14 Nm))&&(b5 fw 2080 2080 10 Np)))&&((((b5 fw 32 33 10 Nq)&&(b5 fw 32 33 10 Nr))&&(b5 fw 32 33 10 Ns))&&(b5 fw 32 33 10 Nt)))&&(((((((b5 fw 32 33 10 Nu)&&(b5 fw ic 0x9658a2 10 Nv))&&(b5 fw 32 33 10 Nw))&&(b5 fw 32 33 10 Nx))&&((((b5 fw 32 33 10 Ny)&&(b5 fw 32 33 10 Nz))&&(b5 fw gx 0x218658a2 10 Oa))&&(b5 fw 32 32 10 Ob)))&&((((b5 fw 32 32 10 Oc)&&(b5 fw 32 32 10 Od))&&(b5 fw 32 32 10 Oe))&&(b5 fw ic 0x8a1963 10 Of)))&&((((b5 fw ii 0x8e38a48a2922 10 Og)&&(b5 kn ii 0x9659638a5861 10 He))&&(b5 kn ii 0x9629638a5861 10 Hm))&&(b5 kn ik 0x9638a5861 10 Hn))))&&(((((((b5 b9 ii 0x9249249238e3 14 Oj)&&(b5 jl 32 33 7 Ol))&&(b5 ga 2080 2145 12 Hb))&&(b5 ia 32 33 9 Ph))&&((((b5 ia 32 33 9 Pi)&&(b5 ia 32 33 9 Pj))&&(b5 ia 32 35 9 Pk))&&(b5 ga 2080 2209 12 Hj)))&&((((b5 it 2080 2146 8 Pm)&&(b5 ga gx 0x239e38e1 12 Hr))&&(b5 ga kf xO 12 Hs))&&(b5 ga 32 35 12 Hx)))&&((((b5 ga 32 33 12 Hy)&&(b5 it ic 0x8a2863 8 Pq))&&(b5 jl 32 33 8 Fa))&&(b5 ga 2080 2272 12 Hu))))&&(((((((b5 ga 2080 2210 12 Hz)&&(b5 ga 32 34 12 Ia))&&(b5 ga kf xP 12 Ib))&&(b5 ga 32 34 12 Ic))&&((((b5 ga 32 35 12 Id)&&(b5 ga vv vu 12 Ie))&&(b5 gg 32 33 9 Pd))&&(b5 gg 32 32 9 Pe)))&&((((b5 gg ic 0x8e1922 9 Pf)&&(b5 b9 ji tg 14 Pn))&&(b5 ij ir 0x219248618e48a2 11 Pp))&&(b5 b9 ir 0x28924924965924 14 Fe)))&&((((b5 b9 ie 0x23924924925 14 Ff)&&(b5 gf iw 0x23823 10 Fg))&&(b5 gf 2080 2145 10 Fh))&&(b5 gf 2080 2080 10 Fj))))=true:=by decide +kernel
lemma i0:((((((((b5 gf 32 32 10 Fl)&&(b5 gf ik 0x8618a4924 10 Fn))&&((b5 gf 32 32 10 Fo)&&(b5 gf 32 32 10 Fp)))&&((b5 gf 32 33 10 Fq)&&(b5 gf 32 32 10 Fr)))&&((b5 gf 32 33 10 Fs)&&((b5 gf ii 0x924862924922 10 Ft)&&(b5 gv 32 33 10 Fv))))&&(((((b5 gv 32 33 10 Fw)&&(b5 gv 32 33 10 Fx))&&((b5 gv 32 34 10 Fy)&&((b5 gv 32 34 10 Fz)&&(b5 gv ik 0x9649248a2 10 Ga))))&&((b5 b9 nn xz 14 Gc)&&(b5 gl 32 34 9 Gd)))&&((b5 gl iw 0x248a2 9 Ge)&&((b5 gl 2080 2210 9 Gf)&&(b5 gl iw 0x22922 9 Gg)))))&&(((((b5 b9 ir 0x24965964925924 14 Gh)&&(b5 b9 mg wh 14 Gk))&&((b5 gb 2080 2080 11 Gn)&&((b5 gb 2080 2210 11 Go)&&(b5 gb 2080 2209 11 Gp))))&&((b5 gb 32 32 11 Gq)&&(b5 gb 2080 2080 11 Gs)))&&((b5 gb 32 34 11 Gt)&&((b5 gb 32 33 11 Gu)&&(b5 gb 32 33 11 Gv)))))&&(((((b5 gb 32 33 11 Gw)&&(b5 gb 32 34 11 Gx))&&((b5 gb ir 0x229639628e28a5 11 Gy)&&((b5 gy gx 0x258618e3 12 Hc)&&(b5 gy 2080 2209 12 Hl))))&&((b5 gy ik 0x9e38a28e3 12 Hq)&&(b5 gy 2080 2209 12 Ht)))&&((b5 gy 32 33 12 Hv)&&((b5 gy nn xL 12 Hw)&&(b5 b9 ix ra 14 Ha)))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t8:(((((a5 xM 4202496 856064 255 0 0 4 [] Tq du)&&((a5 iu 604111360 s6 kq 0 0 6 [] Ss dn)&&(a5 je 84934784 34341184 kq 0 0 6 [] Su dv)))&&((a5 rl 17716740608 43352329216 wd 0 0 7 [] Sw dx)&&((a5 iv 18883200 xt gr 0 0 8 [fj] Sx et)&&(a5 iv 18883200 xt gr 0 0 8 [fs,fj] Sy ex))))&&((a5 iv 18883200 xt gr 2080 2145 8 [fs,fh,fj] Sz ds)&&((a5 je 84934784 34341184 kq 0 0 5 [] Jo X)&&(a5 vn 17252220928 4563402752 255 0 0 4 [] Tc dy))))&&((a5 174720 139904 34816 255 0 0 4 [] Td dv)&&((a5 iq wy xv kq 0 0 6 [] Te dn)&&(a5 ow tq 559104 wd 32 34 7 [] Jm ef))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma F9:((((a5 gu vr vd jv 32 35 8 [] Jp dx)&&((a5 wo 549453986 302517264 jv 2080 2275 8 [] Jq dx)&&(a5 rq 17729323170 36809739280 qy ic 0x862865 10 [] Jr dx)))&&(a5 sg 17268998144 5637406720 kq 0 0 6 [] Jt dy))&&((a5 lg 564134400 134481984 kq 32 33 6 [] Ju ef)&&(a5 gu vr vd jv 2080 2147 8 [] Jv ec)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L3:((((a5 kr 23069312 xi gr 32 34 7 [] Jw dn)&&(a5 gj nl mw gz iw 0x21862 9 [] Jx ec))&&(a5 uk 17731420202 45533888528 fx 2080 2146 9 [] Kb ec))&&((a5 ig qn qh fy 2080 2081 10 [] Ke du)&&(a5 15445690 14820010 625680 gz ic 0x8228a4 9 [] Kg dq)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 gn ot oi fx 2080 2208 9 [] Kh dq)&&(a5 ig qn qh fy 2080 2080 10 [fg] Ki dq))&&(a5 iq wy xv kq 0 0 5 [] Kj X))&&(a5 mo wv s6 gr 32 32 6 [] Kl X))&&((((a5 ss 3154574 573696 wg 32 32 6 [] Km X)&&(a5 io sp s4 fu iw 0x22822 8 [] Kn X))&&(a5 kx 11674240 575744 gr 32 33 7 [] Ko dr))&&(a5 tj 131624 38977 kq 0 0 4 [] Kp X)))&&((((a5 ow tq 559104 wd 0 0 5 [] Kq X)&&(a5 gn ot oi fx 32 32 9 [] Kr dw))&&(a5 ku vq 42949774336 jv 32 32 8 [] Ks dx))&&(a5 gn ot oi fx 32 32 9 [fh] Kt el)))&&((((a5 gn ot oi fx 32 32 9 [fh,fr] Ku eb)&&(a5 11451072 tq 825408 jv 32 32 8 [] Kv ef))&&(a5 gn ot oi fx 32 32 9 [fs,fh,fr] Kw ed))&&(a5 gc so sy fx 32 32 9 [] Lc ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t9:(((((a5 gc so sy fx 32 32 9 [] Ld dp)&&((a5 gj nl mw gz 32 34 8 [] Lg dz)&&(a5 gj nl mw gz 2080 2082 8 [fr] Lh dt)))&&((a5 gj nl mw gz 2080 2210 8 [63,fr] Li dv)&&((a5 gj nl mw gz 0 0 8 [63,4032,fr] Lj du)&&(a5 qq 537010816 436308992 gr 0 0 6 [] Ll X))))&&((a5 io sp s4 fu 32 32 9 [] Ln ef)&&((a5 io sp s4 fu iw 0x24862 9 [fh] Lo ec)&&(a5 ja 547357312 xu kq 32 34 7 [] Lp dx))))&&((a5 wr 547357354 xu wg 32 32 8 [] Lq dx)&&((a5 io sp s4 fu 32 32 9 [63,fh] Lr dx)&&(a5 pb wx xm fu iw 0x228e3 8 [] Lw dp))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma L5:((((a5 gp pf pl fu 2080 2210 8 [] Oo dv)&&(a5 gp pf pl fu 0 0 8 [63,4032] Oq dw))&&(a5 gp pf pl fu 0 0 8 [63,4032,fh] Os dq))&&((a5 gp pf pl fu 0 0 8 [63,4032,fh,fo] Ot dy)&&(a5 gp pf pl fu 2080 2210 8 [63,4032,fh,fj,fo] Ou X)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 gg pe pm fu gx 0x229208e3 9 [] Mb dq)&&(a5 gg pe pm fu 32 32 9 [4032] Mc eb))&&(a5 gg pe pm fu 32 32 9 [4032,fs] Md ej))&&(a5 mo wv s6 gr iw 0x228a0 7 [] Me dn))&&((((a5 gh oc nm fu 32 32 9 [] Mg eb)&&(a5 gh oc nm fu 32 32 9 [fs] Mh ee))&&(a5 gh oc nm fu 32 33 9 [fs,fh] Mi ej))&&(a5 gh oc nm fu 32 32 9 [fs,fh,fj] Mj ed)))&&((((a5 gh oc nm fu ik 0x8a49238e1 9 [4032,fs,fh,fj] Mk dn)&&(a5 ij sl sx fp mj wl 11 [] Hd ee))&&(a5 ij sl sx fp vy vx 11 [fh] Hk eb))&&(a5 ij sl sx fp mg wi 11 [fs,fh] Ho ej)))&&((((a5 uy qr 48452655425 gq 32 32 11 [] Mm eg)&&(a5 ib tw uc fu 32 32 9 [fj] Mo eb))&&(a5 ib tw uc fu 32 32 9 [fs,fj] Mp eg))&&(a5 nd 17179878016 10737517568 kq 0 0 7 [] Mq fc)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 ib tw uc fu 32 33 9 [63,fs,fj] Mr ed)&&(a5 gm np mi fp 2080 2081 10 [] Mt dq))&&(a5 gm np mi fp 2080 2145 10 [fo] Mu ds))&&(a5 gh oc nm fu 32 32 9 [] Mv eo))&&((((a5 gh oc nm fu 32 32 9 [fs] Mw ei)&&(a5 gh oc nm fu 32 33 9 [fs,fh] Mx eh))&&(a5 gm np mi fp 2080 2080 10 [fq,fo] Mz dr))&&(a5 gm np mi fp 32 33 10 [fq,fo,fl,fm] Nb ea)))&&((((a5 gm np mi fp 32 32 10 [fs,fq,fo,fl,fm] Nc dw)&&(a5 gm np mi fp 32 32 10 [63,fs,fh,fq,fo,fl,fm] Nf dv))&&(a5 gm np mi fp 32 33 10 [63,4032,fs,fh,fq,fo,fl,fm] Ng dy))&&(a5 xg 91226636 403035473 gq 32 32 10 [] Nl ei)))&&((((a5 oj 17254318720 15469118720 fu iw 0x228a2 10 [] Nn eh)&&(a5 fw iy iz fp 2080 2080 10 [] Np du))&&(a5 fw iy iz fp 32 33 10 [fg] Nq eo))&&(a5 fw iy iz fp 32 33 10 [fs,fg] Nr ep)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 fw iy iz fp 32 33 10 [fs,fr,fg] Ns ei)&&(a5 fw iy iz fp 32 33 10 [fs,fh,fr,fg] Nt ek))&&(a5 fw iy iz fp 32 33 10 [63,fs,fh,fr,fg] Nu eh))&&(a5 fw iy iz fp 32 33 10 [fl,fg] Nw eb))&&((((a5 fw iy iz fp 32 33 10 [fs,fl,fg] Nx el)&&(a5 fw iy iz fp 32 33 10 [fs,fr,fl,fg] Ny eg))&&(a5 fw iy iz fp 32 33 10 [63,fs,fr,fl,fg] Nz ed))&&(a5 fw iy iz fp 32 32 10 [fo,fl,fm,fg] Oc dw)))&&((((a5 fw iy iz fp 32 32 10 [fh,fo,fl,fm,fg] Od dz)&&(a5 fw iy iz fp 32 32 10 [fh,fr,fo,fl,fm,fg] Oe dv))&&(a5 qg 564273152 46339493888 gz 0 0 7 [] Ok X))&&(a5 jl sq va fu 32 33 7 [] Ol X)))&&((((a5 we 11665964 317761 fx 32 33 6 [] Om X)&&(a5 xe 91234318 437112849 fy 2080 2080 9 [] Ow X))&&(a5 ul 17748329000 44426435665 ta iw 0x20821 10 [] Ox X))&&(a5 ri vs 48318504273 xy gx 0x228a28e2 8 [] Oy X)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 uh 17816486400 48721419584 im gx 0x209238e1 10 [] Pa X)&&(a5 kg vp uz im iw 0x21921 10 [] Hf ea))&&(a5 px vs 47244758288 gz ic 0x8e28e2 8 [] Pl dn))&&(a5 vt 87040000 16274739200 jw 32 32 8 [] Gi dr))&&((((a5 ga ju jr fv 2080 2145 12 [] Hb dt)&&(a5 ia sh ry jw 32 33 9 [fg] Ph dx))&&(a5 ia sh ry jw 32 33 9 [fg,ft] Pi ed))&&(a5 ia sh ry jw 32 33 9 [fm,fg,ft] Pj eu)))&&((((a5 jj vo vb gq 32 32 10 [] Gm dv)&&(a5 ga ju jr fv 2080 2209 12 [63] Hj dv))&&(a5 ga ju jr fv 32 35 12 [63,4032,fl] Hx fd))&&(a5 ga ju jr fv 32 33 12 [63,4032,fr,fl] Hy dp)))&&((((a5 it qr ud fx ic 0x8a2863 8 [] Pq ds)&&(a5 jl sq va fu 32 33 8 [] Fa ds))&&(a5 pb wx xm fu 2080 2209 8 [] Fb ds))&&(a5 ga ju jr fv 2080 2272 12 [63,4032,fl,ft] Hu ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o9:(((((((a5 ga ju jr fv 2080 2210 12 [63,4032,fq,fl,ft] Hz dn)&&(a5 ga ju jr fv 32 34 12 [63,4032,fq,fl,fm,ft] Ia dw))&&(a5 ga ju jr fv 32 34 12 [63,4032,fh,fq,fl,fm,fg,ft] Ic dy))&&(a5 ga ju jr fv 32 35 12 [63,4032,fh,fj,fq,fl,fm,fg,ft] Id dz))&&((((a5 gg pe pm fu 32 33 9 [] Pd er)&&(a5 gg pe pm fu 32 32 9 [] Pe dw))&&(a5 ny 630333568 34363712 fx gx 0x238a28a2 9 [] Po dq))&&(a5 nr wu xo gi ly 0x8a28a28628a5965 11 [] Hh et)))&&((((a5 gf lq lr fp 2080 2145 10 [fs] Fh dw)&&(a5 gf lq lr fp 2080 2080 10 [fs,fh] Fj dv))&&(a5 gf lq lr fp 32 32 10 [4032,fs,fh] Fl em))&&(a5 lp wz xk fx iw 0x20862 8 [] Fm du)))&&((((a5 gf lq lr fp 32 32 10 [4032,fs,fh,fg] Fo dy)&&(a5 gf lq lr fp 32 32 10 [4032,fs,fh,fj,fg] Fp dr))&&(a5 gf lq lr fp 32 33 10 [4032,fs,fh,fj,fl,fg] Fq dp))&&(a5 gf lq lr fp 32 32 10 [4032,fs,fh,fj,fl,fg,ft] Fr dn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a5 gf lq lr fp 32 33 10 [4032,fs,fh,fj,fl,fm,fg,ft] Fs dq)&&(a5 gv os ov ip 32 33 10 [] Fv ej))&&(a5 gv os ov ip 32 33 10 [fj] Fw ee))&&(a5 gv os ov ip 32 33 10 [fh,fj] Fx ed))&&((((a5 gv os ov ip 32 34 10 [4032,fh,fj] Fy eb)&&(a5 gv os ov ip 32 34 10 [4032,fs,fh,fj] Fz el))&&(a5 ue 17783988910 49828449552 fz 32 32 11 [] Gb ea))&&(a5 gl ou rx fu iw 0x248a2 9 [fh] Ge en)))&&((((a5 gl ou rx fu 2080 2210 9 [63,fh] Gf ew)&&(a5 uj ou 46171787281 fy 32 32 10 [] Gl dq))&&(a5 gb km kh fz 2080 2080 11 [] Gn dq))&&(a5 gb km kh fz 2080 2210 11 [fo] Go ds)))&&((((a5 gb km kh fz 2080 2209 11 [fq,fo] Gp du)&&(a5 gb km kh fz 32 32 11 [fq,fo,fg] Gq dn))&&(a5 jj vo vb gq 32 32 10 [] Gr dw))&&(a5 gb km kh fz 2080 2080 11 [fq,fo,fm,fg] Gs dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma x5:(((((a5 gb km kh fz 32 34 11 [fq,fo,fm,fg,ft] Gt dy)&&(a5 gb km kh fz 32 33 11 [fj,fq,fo,fm,fg,ft] Gu dt))&&((a5 gb km kh fz 32 33 11 [63,fj,fq,fo,fm,fg,ft] Gv ea)&&(a5 gb km kh fz 32 33 11 [63,fs,fj,fq,fo,fm,fg,ft] Gw dw)))&&((a5 gb km kh fz 32 34 11 [63,fs,fh,fj,fq,fo,fm,fg,ft] Gx dz)&&(a5 gy oq oh gk 2080 2209 12 [fq] Hl dr)))&&((a5 gy oq oh gk ik 0x9e38a28e3 12 [fq,fl] Hq dn)&&((a5 gy oq oh gk 2080 2209 12 [fq,fl,fm] Ht dp)&&(a5 gy oq oh gk 32 33 12 [fq,fl,fm,ft] Hv ea))))=true:=by decide +kernel
lemma Ts:V xM du 4:=d8 (O (I (I j0))) a4 (O (I t8))
lemma T7:V sw dn 4:=a3 (O (I (I (I a9)))) Ts
lemma G2:V ub dn 4:=a3 (N (I (I (I a9)))) T7
lemma u0:V iu dn 6:=d8 (N (I (I j0))) a4 (O (N (I t8)))
lemma Ci:V ua ds 6:=a3 (O (G (I (I a9)))) u0
lemma Cj:V je dv 6:=d8 (O (G (I j0))) a4 (N (N (I t8)))
lemma A8:V ke ds 6:=a3 (N (G (I (I a9)))) Cj
lemma Ck:V mx ds 6:=a3 (O (J (I (I a9)))) A8
set_option maxHeartbeats 0 in
lemma wQ:a5 kr 23069312 xi gr 2080 2145 8 [] Sv ds=true:=by decide +kernel
lemma Cl:V kr ds 8:=d8 (N (G (I j0))) (E Ci (E Ck a4)) wQ
lemma G1:V iv dy 8:=a3 (N (J (I (I a9)))) Cl
lemma wU:U iv ey 8 []:=n9 [] (c5 (O (F (I (I a9)))) G1)
lemma Tg:V rl dx 7:=d8 (O (J (I j0))) a4 (O (G t8))
lemma T3:V qd dx 7:=a3 (N (F (I (I a9)))) Tg
lemma wV:U iv et 8 [fj]:=c4 (b7 (I (I b6)) (I (I (I e9)))) a4 (O (N (G t8)))
lemma C7:V lz dx 7:=a3 (O (I (G (I a9)))) T3
lemma wW:U iv ex 8 [fs,fj]:=c4 (b7 (I (I b6)) (G (I (I e9)))) a4 (N (N (G t8)))
lemma Th:V jo ds 6:=a3 (N (I (G (I a9)))) u0
lemma wX:U iv ds 8 [fs,fh,fj]:=c4 (b7 (I (I b6)) (J (I (I e9)))) (E Ci (E Th a4)) (O (J t8))
lemma wY:U iv ds 8 [fs,fj]:=c9 fh (O (G (G (I a9)))) wW (c8 (N (G (G (I a9)))) wX)
lemma wZ:U iv ds 8 [fj]:=c9 fs (O (J (G (I a9)))) wV (c8 (N (J (G (I a9)))) wY)
lemma xA:U iv ds 8 []:=c9 fj (O (F (G (I a9)))) wU (c8 (N (F (G (I a9)))) wZ)
lemma C8:V iv ds 8:=l5 xA
lemma xB:V od dz 8:=a3 (O (I (J (I a9)))) C8
lemma T4:V lm du 6:=a3 (N (I (J (I a9)))) A8
lemma Ti:V lm dz 6:=a3 (O (G (J (I a9)))) T4
lemma T5:V sr ds 8:=a3 (N (G (J (I a9)))) Cl
lemma Cm:V ko dq 8:=a3 (O (J (J (I a9)))) T5
lemma Cn:V rr dv 8:=a3 (N (J (J (I a9)))) Cm
lemma xC:V 54525955250 dz 8:=a3 (O (F (J (I a9)))) Cn
lemma Tj:V od du 8:=a3 (N (F (J (I a9)))) T5
lemma xD:V 60129775160 dz 8:=a3 (O (I (F (I a9)))) Tj
lemma T6:V lk dz 8:=a3 (N (I (F (I a9)))) Cn
lemma Tk:V nd du 6:=a3 (O (G (F (I a9)))) T4
lemma Tl:V ll du 6:=a3 (N (G (F (I a9)))) u0
lemma A3:d0 je 5:=m0 (N (J (I j0))) a4 (O (N (J t8)))
lemma K7:d0 kl 5:=d6 (a3 (O (J (F (I a9)))) (b3 A3))
lemma By:d0 sf 5:=d6 (a3 (N (J (F (I a9)))) (b3 K7))
set_option maxHeartbeats 0 in
lemma wR:a5 mb 17179878030 15032501520 fu ic 0x8e28a2 9 [] Ta du=true:=by decide +kernel
lemma Tm:V mb du 9:=d8 (O (F (I j0))) (E T4 (E Tk (E Tl (E (a7 3071 By) a4)))) wR
lemma Tn:V mb dz 9:=a3 (O (F (F (I a9)))) Tm
lemma xE:V 63250341946 dz 9:=a3 (N (F (F (I a9)))) Tn
set_option maxHeartbeats 0 in
lemma wS:a5 ms 17716880042 45533465616 fy ik 0x8628a2922 11 [] Tb dz=true:=by decide +kernel
lemma L8:V ms dz 11:=d8 (N (F (I j0))) (E xB (E Ti (E xC (E xD (E T6 (E xE a4)))))) wS
lemma xF:U b9 fd 14 fd:=i2 h8 i3 (O (I (I (G a9)))) (c5 (N (I (I (G a9)))) L8)
lemma xG:V vn dy 4:=d8 (O (I (G j0))) a4 (N (N (J t8)))
lemma To:V me dt 4:=a3 (O (G (I (G a9)))) xG
lemma xH:V qs dy 4:=a3 (N (G (I (G a9)))) To
lemma Co:V tv dn 4:=a3 (O (J (I (G a9)))) xH
lemma C9:V oa dn 4:=a3 (N (J (I (G a9)))) Co
lemma xI:V 174720 dv 4:=d8 (N (I (G j0))) a4 (O (F t8))
lemma A9:V ob dn 4:=a3 (O (F (I (G a9)))) xI
lemma u4:V jh dn 4:=a3 (N (F (I (G a9)))) A9
lemma B0:V kp dn 4:=a3 (O (I (G (G a9)))) A9
lemma D0:V iq dn 6:=d8 (O (G (G j0))) a4 (O (N (F t8)))
lemma B1:V nh dn 6:=a3 (N (I (G (G a9)))) D0
lemma Cp:V rv dp 4:=a3 (O (G (G (G a9)))) u4
lemma Cq:V ru dp 4:=a3 (N (G (G (G a9)))) Cp
lemma Tp:V uw du 6:=a3 (O (J (G (G a9)))) D0
set_option maxHeartbeats 0 in
lemma wT:a5 qf 17746100256 35702177809 jv 32 33 8 [] Tf es=true:=by decide +kernel
lemma Cr:V qf es 8:=d8 (N (G (G j0))) (E (c5 (N (J (G (G a9)))) Tp) a4) wT
lemma xJ:V 698784320 ee 8:=a3 (O (F (G (G a9)))) Cr
lemma L9:V tn dt 4:=a3 (N (F (G (G a9)))) u4
set_option maxHeartbeats 0 in
lemma iT:a5 pd 553787434 167809025 gr 0 0 8 [] Jk ev=true:=by decide +kernel
lemma Pr:V pd ev 8:=d8 (O (J (G j0))) a4 iT
lemma lG:V 749914880 ee 8:=a3 (O (I (J (G a9)))) Pr
lemma C2:V lg dn 6:=a3 (N (I (J (G a9)))) D0
set_option maxHeartbeats 0 in
lemma iU:a5 jz 632422912 134535488 fx ie 0x238618e5965 10 [] Jl ee=true:=by decide +kernel
lemma Q0:V jz ee 10:=d8 (N (J (G j0))) (E (c5 (O (G (J (G a9)))) C9) (E (c5 (O (G (J (G a9)))) u4) (E (c5 (O (G (J (G a9)))) B0) (E (c5 (O (G (J (G a9)))) B1) (E xJ (E lG (E (c5 (O (G (J (G a9)))) C2) a4))))))) iU
lemma lH:V 971247225 ev 10:=a3 (N (G (J (G a9)))) Q0
lemma lI:U b9 ev 14 ev:=i2 h8 i3 (O (J (J (G a9)))) lH
lemma J0:V kp dp 4:=a3 (N (J (J (G a9)))) Cp
lemma Ps:V ow ef 7:=d8 (O (F (G j0))) (E (c5 (O (F (J (G a9)))) J0) a4) (N (N (F t8)))
lemma C0:V nx dp 4:=a3 (N (F (J (G a9)))) Cq
lemma Z6:V li dq 6:=a3 (O (I (F (G a9)))) B1
lemma Z7:V tu dp 6:=a3 (N (I (F (G a9)))) Z6
lemma Z8:V ja dp 6:=a3 (O (G (F (G a9)))) Z7
set_option maxHeartbeats 0 in
lemma iV:a5 kc xd s5 gr ic 0x8a4921 9 [] Jn ef=true:=by decide +kernel
lemma Pt:V kc ef 9:=d8 (N (F (G j0))) (E Ps (E (c5 (O (F (J (G a9)))) C0) (E (c5 (O (F (J (G a9)))) J0) (E (c5 (O (F (J (G a9)))) Z8) a4)))) iV
lemma lJ:U b9 ef 14 ef:=i2 h8 i3 (N (G (F (G a9)))) Pt
lemma lK:V kc ff 9:=a3 (O (J (F (G a9)))) Pt
lemma lL:U b9 ff 14 ff:=i2 h8 i3 (N (J (F (G a9)))) lK
lemma J1:V qt dp 4:=a3 (O (F (F (G a9)))) Cq
lemma A0:V pu dp 4:=a3 (N (F (F (G a9)))) Cq
lemma x6:d0 jg 5:=d6 (a3 (O (I (I (J a9)))) (b3 A3))
lemma Q1:d0 qe 5:=d6 (a3 (N (I (I (J a9)))) (b3 x6))
lemma x7:V gu dx 8:=d8 (O (I (J j0))) (E (c5 (O (G (I (J a9)))) A0) a4) (I F9)
lemma lM:V wo dx 8:=d8 (N (I (J j0))) (E (c5 (O (G (I (J a9)))) A0) (E (c5 (O (G (I (J a9)))) J1) a4)) (O (G F9))
lemma Pu:V rq dx 10:=d8 (O (G (J j0))) (E (c5 (O (G (I (J a9)))) J1) (E x7 (E T3 (E lM a4)))) (N (G F9))
lemma lN:U b9 dx 14 dx:=i2 h8 i3 (N (G (I (J a9)))) Pu
set_option maxHeartbeats 0 in
lemma iW:a5 mq sq 168558593 gr 0 0 7 [] Js dp=true:=by decide +kernel
lemma C1:V mq dp 7:=d8 (N (G (J j0))) a4 iW
lemma Pv:V sg dy 6:=d8 (O (J (J j0))) a4 (J F9)
lemma Pw:V vm dt 6:=a3 (O (J (I (J a9)))) Pv
lemma Z9:V rt dt 6:=a3 (N (J (I (J a9)))) Pw
lemma lO:V lg ef 6:=d8 (N (J (J j0))) (E (c5 (O (F (J (G a9)))) C0) a4) (O (F F9))
lemma Aa:V iq ec 6:=a3 (O (F (I (J a9)))) lO
lemma A4:V gu ec 8:=d8 (O (F (J j0))) (E (c5 (N (F (I (J a9)))) A0) (E (c5 (O (I (G (J a9)))) Z9) a4)) (N (F F9))
lemma q6:d0 jf 5:=d6 (a3 (N (I (G (J a9)))) (b3 Q1))
lemma J2:V kr dn 7:=d8 (N (F (J j0))) (E T7 a4) (I L3)
lemma Px:V lk dt 7:=a3 (O (G (G (J a9)))) J2
lemma Py:V xr dt 4:=a3 (N (G (G (J a9)))) L9
lemma Q4:V sk dp 7:=a3 (O (J (G (J a9)))) J2
lemma Ah:V rn dp 7:=a3 (N (J (G (J a9)))) Q4
lemma Rt:V uo dp 7:=a3 (O (F (G (J a9)))) Ah
lemma Ab:V gj ec 9:=d8 (b7 (O (G (I b6))) (F (I (I e9)))) (E Aa (E (c5 (O (I (G (J a9)))) Px) (E (c5 (N (F (I (J a9)))) Rt) a4))) (G L3)
lemma Pz:V jq ec 9:=a3 (N (F (G (J a9)))) Ab
set_option maxHeartbeats 0 in
lemma iX:a5 kc xd s5 gr ic 0x8618e3 8 [] Jy dp=true:=by decide +kernel
lemma J3:V kc dp 8:=d8 (O (I (F j0))) (E C0 (E J0 (E Z8 (E Z7 a4)))) iX
lemma Ac:V ob dp 4:=a3 (O (I (J (J a9)))) A9
set_option maxHeartbeats 0 in
lemma iY:a5 wq 547496618 s5 0x3ffffffffffff ic 0x924920 9 [] Jz dp=true:=by decide +kernel
lemma lP:V wq dp 9:=d8 (N (I (F j0))) (E J3 (E Ac (E J1 (E A0 a4)))) iY
set_option maxHeartbeats 0 in
lemma iZ:a5 sj 551551018 436731920 gr 0 0 7 [] Ka dp=true:=by decide +kernel
lemma Ad:V sj dp 7:=d8 (O (G (F j0))) a4 iZ
lemma lQ:V uk ec 9:=d8 (N (G (F j0))) (E (c5 (O (I (G (J a9)))) Z9) (E (c5 (N (F (I (J a9)))) Ad) a4)) (J L3)
lemma jQ:a5 jl sq va fu 32 32 8 [] Lv dp=true:=by decide +kernel
lemma oM:V jl dp 8:=d8 (b7 (N (G (I b6))) (I (G (I e9)))) (E C1 a4) jQ
lemma Qt:V ux dp 8:=a3 (N (I (J (J a9)))) oM
abbrev Jf:=j7 b9 gw Kc ec
abbrev iM:=t7 b9 gw jd fk ie
abbrev lC:List g2:=[⟨0,Nat.sub 0x25924924966 (f2 Jf),Jf⟩]
lemma jA:lC.all (iM 14)=true:=by decide +kernel
lemma lR:U b9 ec 14 ec:=u5 (b7 (J (I b6)) (G (G (I e9)))) (E (c5 (N (F (I (J a9)))) C1) (E A4 (E Pz (E Ab (E (c5 (N (F (I (J a9)))) lP) (E lQ (E (c5 (N (F (I (J a9)))) Qt) a4))))))) jA
lemma Qa:V vj du 6:=a3 (O (G (J (J a9)))) Pv
lemma lS:V 53687094450 du 6:=a3 (N (G (J (J a9)))) u0
lemma lT:V jk du 6:=a3 (O (J (J (J a9)))) u0
set_option maxHeartbeats 0 in
lemma jB:a5 rk 17194549930 45097683984 fu iw 0x228a2 9 [] Kd du=true:=by decide +kernel
lemma Qb:V rk du 9:=d8 (O (J (F j0))) (E Qa (E lS (E lT a4))) jB
lemma lU:U ig du 10 []:=c4 (b7 (O (F (I b6))) (J (G (I e9)))) (E Tj (E Qb a4)) (O (F L3))
lemma J4:V tp dq 4:=a3 (N (J (J (J a9)))) u4
lemma Q2:V pa dq 4:=a3 (O (F (J (J a9)))) J4
lemma J5:V oz dq 6:=a3 (N (F (J (J a9)))) Qa
lemma lV:V 13110450 dq 6:=a3 (O (I (F (J a9)))) D0
lemma Ae:V wf dq 6:=a3 (N (I (F (J a9)))) Z7
set_option maxHeartbeats 0 in
lemma jC:a5 kx 11674240 575744 gr 32 33 8 [] Kf dq=true:=by decide +kernel
lemma Q3:V kx dq 8:=d8 (N (J (F j0))) (E Ae a4) jC
lemma Af:V lh dq 8:=a3 (O (G (F (J a9)))) Q3
lemma lW:V 15445690 dq 9:=d8 (O (F (F j0))) (E Q2 (E J5 (E lV (E Af a4)))) (N (F L3))
lemma Ag:V kl dq 6:=a3 (N (G (F (J a9)))) T4
lemma Qc:V gn dq 9:=d8 (b7 (N (F (I b6))) (F (G (I e9)))) (E Af (E Ag a4)) (I (I p3))
lemma lX:U ig dq 10 [fg]:=c4 (b7 (O (F (I b6))) (I (J (I e9)))) (E lW (E Qc a4)) (G (I p3))
lemma v8:d0 jk 5:=d6 (a3 (O (J (F (J a9)))) (b3 Q1))
lemma Q5:d0 nj 5:=d6 (a3 (N (J (F (J a9)))) (b3 A3))
lemma x8:d0 iq 5:=m0 (N (F (F j0))) a4 (J (I p3))
lemma F0:d0 li 5:=d6 (a3 (O (F (F (J a9)))) (b3 x8))
lemma v9:d0 lx 5:=d6 (a3 (N (F (F (J a9)))) (b3 F0))
lemma Qd:d0 oz 5:=d6 (a3 (O (I (I (F a9)))) (b3 v9))
lemma Q6:d0 wc 5:=d6 (a3 (N (I (I (F a9)))) (b3 Qd))
lemma F1:d0 lw 5:=d6 (a3 (O (G (I (F a9)))) (b3 Q6))
lemma w3:d0 ja 5:=d6 (a3 (N (G (I (F a9)))) (b3 F1))
lemma w4:d0 mt 5:=d6 (a3 (O (J (I (F a9)))) (b3 A3))
set_option maxHeartbeats 0 in
lemma jD:a5 lf 564134528 168560704 jv 2080 2145 7 [] Kk X=true:=by decide +kernel
lemma J6:d0 lf 7:=m0 (O (I (I j1))) (E w3 (E w4 a4)) jD
lemma r8:d0 jo 5:=d6 (a3 (N (J (I (F a9)))) (b3 x6))
lemma x9:d0 iu 5:=d6 (a3 (O (F (I (F a9)))) (b3 r8))
lemma Ai:d0 mo 6:=m0 (N (I (I j1))) (E x9 a4) (F (I p3))
lemma Aj:d0 mv 6:=d6 (a3 (N (F (I (F a9)))) (b3 Ai))
lemma J7:d0 ss 6:=m0 (O (G (I j1))) (E Q6 a4) (I (G p3))
lemma Ak:d0 io 8:=m0 (b7 (I (G b6)) (G (J (I e9)))) (E Q5 (E J6 (E x8 a4))) (G (G p3))
lemma Qe:d0 gl 8:=d6 (a3 (O (I (G (F a9)))) (b3 Ak))
lemma J8:d0 ln 7:=d6 (a3 (N (I (G (F a9)))) (b3 J6))
lemma w5:d0 jn 7:=d6 (a3 (O (G (G (F a9)))) (b3 J8))
lemma Qf:d0 gu 7:=d6 (a3 (N (G (G (F a9)))) (b3 w5))
lemma Qg:V kx dr 7:=d8 (N (G (I j1))) (E (a7 3839 Q6) a4) (J (G p3))
lemma Qh:V lh du 7:=a3 (O (J (G (F a9)))) Qg
lemma Al:V pa dn 4:=a3 (N (J (G (F a9)))) J4
lemma F2:d0 tj 4:=m0 (O (J (I j1))) a4 (F (G p3))
lemma Am:d0 233016 4:=d6 (a3 (O (F (G (F a9)))) (b3 F2))
lemma Qi:d0 ow 5:=m0 (N (J (I j1))) a4 (I (J p3))
lemma Q7:V lh dw 8:=a3 (N (F (G (F a9)))) J3
lemma lY:V gn dw 9:=d8 (b7 (N (F (I b6))) (J (J (I e9)))) (E Q7 a4) (G (J p3))
lemma lZ:U gn ee 9 []:=n9 [] (c5 (O (I (J (F a9)))) lY)
lemma Qj:V ku dx 8:=d8 (O (F (I j1))) (E C7 a4) (J (J p3))
lemma mA:V ku el 8:=a3 (N (I (J (F a9)))) Qj
lemma mB:U gn el 9 [fh]:=c4 (b7 (N (F (I b6))) (F (J (I e9)))) (E mA a4) (F (J p3))
lemma mC:V ku eb 8:=a3 (O (G (J (F a9)))) Qj
lemma mD:U gn eb 9 [fh,fr]:=c4 (b7 (N (F (I b6))) (I (F (I e9)))) (E mC a4) (I (F p3))
lemma mE:V 11451072 ef 8:=d8 (N (F (I j1))) (E Ps a4) (G (F p3))
lemma mF:V 45108341376 ed 8:=a3 (N (G (J (F a9)))) mE
lemma mG:U gn ed 9 [fs,fh,fr]:=c4 (b7 (N (F (I b6))) (G (F (I e9)))) (E mF a4) (J (F p3))
lemma Q8:V ql dn 4:=a3 (O (J (J (F a9)))) Cp
lemma Q9:d0 js 7:=d6 (a3 (N (J (J (F a9)))) (b3 w5))
set_option maxHeartbeats 0 in
lemma jE:a5 gn ot oi fx iw 0x21924 9 [4032,fs,fh,fr] Kx dn=true:=by decide +kernel
lemma mH:U gn dn 9 [4032,fs,fh,fr]:=c4 (b7 (N (F (I b6))) (J (F (I e9)))) (E Q8 (E B0 (E (a7 3583 Q9) a4))) jE
lemma mI:U gn dn 9 [fs,fh,fr]:=c9 4032 (O (F (J (F a9)))) mG (c8 (N (F (J (F a9)))) mH)
lemma mJ:U gn dn 9 [fh,fr]:=c9 fs (O (I (F (F a9)))) mD (c8 (N (I (F (F a9)))) mI)
lemma mK:U gn dn 9 [fh]:=c9 fr (O (G (F (F a9)))) mB (c8 (N (G (F (F a9)))) mJ)
lemma mL:U gn dn 9 []:=c9 fh (O (J (F (F a9)))) lZ (c8 (N (J (F (F a9)))) mK)
lemma Qk:V gn dn 9:=l5 mL
set_option maxHeartbeats 0 in
lemma jH:a5 gc so sy fx 32 32 9 [] La dy=true:=by decide +kernel
lemma mO:V gc dy 9:=d8 (b7 (O (G (G b6))) (F (F (I e9)))) (E G1 a4) jH
lemma mP:U gc dy 9 []:=n9 [] mO
lemma R0:V gc ea 9:=a3 (O (F (F (F a9)))) Qk
lemma mQ:U gc ea 9 [fj]:=n9 [fj] R0
lemma Ql:V gc dw 9:=a3 (N (F (F (F a9)))) R0
lemma mR:U gc dw 9 [fs,fj]:=n9 [fs,fj] Ql
lemma Qm:V gc dv 9:=a3 (O (I (I (I a6)))) Qc
lemma mS:U gc dv 9 [fs,fh,fj]:=n9 [fs,fh,fj] Qm
lemma mT:U gc eb 9 []:=n9 [] (c5 (N (I (I (I a6)))) R0)
lemma mU:U gc ee 9 [fs]:=n9 [fs] (c5 (O (I (J (F a9)))) Ql)
lemma J9:d0 mr 7:=d6 (a3 (O (G (I (I a6)))) (b3 J6))
set_option maxHeartbeats 0 in
lemma jI:a5 gc so sy fx ic 0x8a1923 9 [fs,fh] Lb dn=true:=by decide +kernel
lemma mV:U gc dn 9 [fs,fh]:=c4 (b7 (O (G (G b6))) (I (I (G e9)))) (E (a7 3583 r8) (E B0 (E (a7 3583 J9) (E C2 a4)))) jI
lemma mW:U gc dn 9 [fs]:=c9 fh (O (J (F (F a9)))) mU (c8 (N (G (I (I a6)))) mV)
lemma mX:U gc dn 9 []:=c9 fs (O (I (F (F a9)))) mT (c8 (O (J (I (I a6)))) mW)
lemma K0:V gc dn 9:=l5 mX
lemma Qn:V gc dq 9:=a3 (N (J (I (I a6)))) K0
lemma mY:U gc dq 9 [4032,fs,fh,fj]:=n9 [4032,fs,fh,fj] Qn
lemma mZ:V gc ds 9:=d8 (b7 (O (G (G b6))) (G (I (G e9)))) (E C8 a4) (F (F p3))
lemma nA:U gc ds 9 [4032,fs,fh,fj,fo]:=n9 [4032,fs,fh,fj,fo] mZ
lemma nB:V gc dp 9:=d8 (b7 (O (G (G b6))) (J (I (G e9)))) (E J3 a4) (O (I t9))
lemma nC:U gc dp 9 [4032,fs,fh,fj,fq,fo]:=n9 [4032,fs,fh,fj,fq,fo] nB
lemma A5:d0 jb 5:=d6 (a3 (O (F (I (I a6)))) (b3 x9))
set_option maxHeartbeats 0 in
lemma jJ:a5 gc so sy fx ie 0x238638e38e1 9 [4032,fs,fh,fj,fq,fo,ft] Le X=true:=by decide +kernel
lemma nD:U gc X 9 [4032,fs,fh,fj,fq,fo,ft]:=c4 (b7 (O (G (G b6))) (F (I (G e9)))) (E (b3 J9) (E (b3 Qi) (E (b3 w3) (E (b3 w4) (E (b3 r8) (E (b3 J6) (E (b3 A5) a4))))))) jJ
lemma nE:U gc X 9 [4032,fs,fh,fj,fq,fo]:=c9 ft (N (F (I (I a6)))) nC (c8 (O (I (G (I a6)))) nD)
lemma nF:U gc X 9 [4032,fs,fh,fj,fo]:=c9 fq (N (I (G (I a6)))) nA (c8 (O (G (G (I a6)))) nE)
lemma nG:U gc X 9 [4032,fs,fh,fj]:=c9 fo (N (G (G (I a6)))) mY (c8 (O (J (G (I a6)))) nF)
lemma nH:U gc X 9 [fs,fh,fj]:=c9 4032 (N (J (G (I a6)))) mS (c8 (O (F (G (I a6)))) nG)
lemma nI:U gc X 9 [fs,fj]:=c9 fh (N (F (G (I a6)))) mR (c8 (N (G (G (I a9)))) nH)
lemma nJ:U gc X 9 [fj]:=c9 fs (O (I (J (I a6)))) mQ (c8 (N (J (G (I a9)))) nI)
lemma nK:U gc X 9 []:=c9 fj (N (I (J (I a6)))) mP (c8 (N (F (G (I a9)))) nJ)
lemma Qo:d0 gc 9:=d6 (l5 nK)
lemma An:d0 gn 9:=d6 (a3 (O (G (J (I a6)))) (b3 Qo))
set_option maxHeartbeats 0 in
lemma jF:a5 ig qn qh fy ie 0x20922865964 10 [fo,fg] Ky dp=true:=by decide +kernel
lemma mM:U ig dp 10 [fo,fg]:=c4 (b7 (O (F (I b6))) (I (G (G e9)))) (E (a7 2047 v8) (E Ac (E A0 (E (a7 2047 Qe) (E (a7 2047 Qf) (E (a7 2047 q6) (E (a7 2047 An) a4))))))) jF
set_option maxHeartbeats 0 in
lemma jG:a5 ig qn qh fy ik 0x825962924 10 [fo,fg,ft] Kz dn=true:=by decide +kernel
lemma mN:U ig dn 10 [fo,fg,ft]:=c4 (b7 (O (F (I b6))) (G (G (G e9)))) (E (a7 3583 v8) (E (a7 3583 q6) (E (a7 3583 w5) (E Al (E A9 (E Qk a4)))))) jG
set_option maxHeartbeats 0 in
lemma jK:a5 ig qn qh fy ie 0x209258628a4 10 [fo,fm,fg,ft] Lf X=true:=by decide +kernel
lemma nL:U ig X 10 [fo,fm,fg,ft]:=c4 (b7 (O (F (I b6))) (J (G (G e9)))) (E (b3 v8) (E (b3 w5) (E (b3 Qf) (E (b3 Qe) (E (b3 Am) (E (b3 q6) (E (b3 An) a4))))))) jK
lemma nM:U ig X 10 [fo,fg,ft]:=c9 fm (N (G (J (I a6)))) mN (c8 (O (J (J (I a6)))) nL)
lemma nN:U ig X 10 [fo,fg]:=c9 ft (N (F (I (I a6)))) mM (c8 (N (J (J (I a6)))) nM)
lemma nO:U ig X 10 [fg]:=c9 fo (N (G (G (I a6)))) lX (c8 (O (F (J (I a6)))) nN)
lemma nP:U ig X 10 []:=c9 fg (N (F (J (I a6)))) lU (c8 (O (I (F (I a6)))) nO)
lemma Ao:d0 ig 10:=d6 (l5 nP)
lemma nQ:U gj dz 8 []:=c4 (b7 (O (G (I b6))) (F (G (G e9)))) (E (a7 4063 v8) a4) (O (N (I t9)))
lemma nR:U gj dt 8 [fr]:=c4 (b7 (O (G (I b6))) (I (J (G e9)))) (E (a7 4094 x8) (E Px a4)) (N (N (I t9)))
lemma nS:U gj dv 8 [63,fr]:=c4 (b7 (O (G (I b6))) (G (J (G e9)))) (E (a7 4093 x8) (E (a7 4093 v8) a4)) (O (G t9))
lemma nT:U gj du 8 [63,4032,fr]:=c4 (b7 (O (G (I b6))) (J (J (G e9)))) a4 (O (N (G t9)))
lemma jL:a5 gj nl mw gz 0 0 8 [63,4032,fr,fg] Lk dy=true:=by decide +kernel
lemma nU:U gj dy 8 [63,4032,fr,fg]:=c4 (b7 (O (G (I b6))) (F (J (G e9)))) a4 jL
lemma R1:d0 qq 6:=m0 (O (I (G j1))) a4 (N (N (G t9)))
lemma R2:d0 qi 6:=d6 (a3 (N (I (F (I a6)))) (b3 R1))
lemma jM:a5 gj nl mw gz iw 0x218a2 8 [63,4032,fj,fr,fg] Lm X=true:=by decide +kernel
lemma nV:U gj X 8 [63,4032,fj,fr,fg]:=c4 (b7 (O (G (I b6))) (I (F (G e9)))) (E (b3 v8) (E (b3 x8) (E (b3 R2) a4))) jM
lemma nW:U gj X 8 [63,4032,fr,fg]:=c9 fj (N (I (J (I a6)))) nU (c8 (O (G (F (I a6)))) nV)
lemma nX:U gj X 8 [63,4032,fr]:=c9 fg (N (F (J (I a6)))) nT (c8 (N (G (F (I a6)))) nW)
lemma nY:U gj X 8 [63,fr]:=c9 4032 (N (J (G (I a6)))) nS (c8 (O (J (F (I a6)))) nX)
lemma nZ:U gj X 8 [fr]:=c9 63 (N (J (F (I a6)))) nR (c8 (O (F (F (I a6)))) nY)
lemma oA:U gj X 8 []:=c9 fr (N (F (F (I a6)))) nQ (c8 (O (I (I (G a6)))) nZ)
lemma C3:d0 gj 8:=d6 (l5 oA)
lemma A6:d0 jq 8:=d6 (a3 (N (I (I (G a6)))) (b3 C3))
lemma Ap:d0 rm 8:=d6 (a3 (O (G (I (G a6)))) (b3 A6))
lemma Qp:V og dp 7:=a3 (N (G (I (G a6)))) Ah
lemma R3:V su dr 7:=a3 (O (J (I (G a6)))) C1
lemma Aq:V mv dr 7:=a3 (N (J (I (G a6)))) R3
lemma oB:V 920346624 dp 7:=a3 (O (F (I (G a6)))) Aq
lemma oC:V 783998976 dp 7:=a3 (N (F (I (G a6)))) oB
lemma Ar:V lf ef 8:=a3 (O (I (G (G a6)))) A4
lemma oD:U io ef 9 []:=c4 (b7 (I (G b6)) (G (F (G e9)))) (E Ar a4) (O (J t9))
lemma oE:U io ec 9 [fh]:=c4 (b7 (I (G b6)) (J (F (G e9)))) (E Aa (E (c5 (N (F (I (J a9)))) C1) (E (c5 (N (F (I (J a9)))) A0) a4))) (O (N (J t9)))
lemma Qq:V ja dx 7:=d8 (N (I (G j1))) (E (c5 (O (G (I (J a9)))) C0) a4) (N (N (J t9)))
lemma oF:V wr dx 8:=d8 (O (G (G j1))) (E Qq a4) (O (F t9))
lemma oG:U io dx 9 [63,fh]:=c4 (b7 (I (G b6)) (F (F (G e9)))) (E oF a4) (O (N (F t9)))
set_option maxHeartbeats 0 in
lemma jN:a5 io sp s4 fu ie 0x249219238e2 9 [63,4032,fh] Ls dp=true:=by decide +kernel
lemma oH:U io dp 9 [63,4032,fh]:=c4 (b7 (I (G b6)) (I (I (J e9)))) (E Z8 (E (a7 2047 x8) (E (a7 2047 w4) (E A0 (E C1 (E J1 (E C0 a4))))))) jN
lemma oI:U io dp 9 [63,fh]:=c9 4032 (N (I (G (G a6)))) oG (c8 (O (G (G (G a6)))) oH)
lemma oJ:U io dp 9 [fh]:=c9 63 (N (G (G (G a6)))) oE (c8 (O (J (G (G a6)))) oI)
lemma oK:U io dp 9 []:=c9 fh (N (J (G (G a6)))) oD (c8 (N (J (F (F a9)))) oJ)
lemma Qr:V io dp 9:=l5 oK
lemma As:V ib dp 9:=a3 (O (F (G (G a6)))) Qr
lemma A7:d0 pc 5:=d6 (a3 (N (F (G (G a6)))) (b3 A3))
set_option maxHeartbeats 0 in
lemma jO:a5 gp pf pl fu gx wj 9 [] Lt dp=true:=by decide +kernel
lemma R4:V gp dp 9:=d8 (b7 (N (G (G b6))) (G (I (J e9)))) (E (a7 2047 w4) (E (a7 2047 A7) (E A0 (E J1 (E Q4 a4))))) jO
lemma oL:V jx dp 9:=a3 (O (I (J (G a6)))) R4
set_option maxHeartbeats 0 in
lemma jP:a5 nz sn 33577281 fu 32 34 8 [] Lu dt=true:=by decide +kernel
lemma Qs:V nz dt 8:=d8 (N (G (G j1))) (E (a7 4094 F0) a4) jP
lemma oN:V pb dp 8:=d8 (O (J (G j1))) (E C0 (E J0 (E (a7 2047 A5) a4))) (N (N (F t9)))
lemma Qu:V wp dp 7:=a3 (N (I (J (G a6)))) Ad
lemma oO:V 766955520 dp 7:=a3 (O (G (J (G a6)))) Qu
lemma At:V ty dr 7:=a3 (N (G (J (G a6)))) Ad
lemma oP:V 903303168 dp 7:=a3 (O (J (J (G a6)))) At
set_option maxHeartbeats 0 in
lemma jR:a5 wn 634519552 268787008 fu 32 32 8 [] Lx dp=true:=by decide +kernel
lemma oQ:V wn dp 8:=d8 (N (J (G j1))) (E oP a4) jR
set_option maxHeartbeats 0 in
lemma jS:a5 rb 636617216 403037504 fy ie 0x218a5961924 10 [] Ly dp=true:=by decide +kernel
lemma Au:V rb dp 10:=d8 (O (F (G j1))) (E (a7 2047 x9) (E (a7 2047 A5) (E oN (E J0 (E C0 (E oO (E oQ a4))))))) jS
lemma uR:U gp dv 8 []:=c4 (b7 (N (G (G b6))) (J (I (J e9)))) (E (a7 4093 w4) (E (a7 4093 A7) a4)) (I L5)
lemma kR:a5 gp pf pl fu 0 0 8 [4032] Op dt=true:=by decide +kernel
lemma uS:U gp dt 8 [4032]:=c4 (b7 (N (G (G b6))) (F (I (J e9)))) a4 kR
lemma uT:U gp dw 8 [63,4032]:=c4 (b7 (N (G (G b6))) (I (G (J e9)))) a4 (G L5)
lemma uU:U gp dq 8 [63,4032,fh]:=c4 (b7 (N (G (G b6))) (G (G (J e9)))) a4 (J L5)
lemma uV:U gp dy 8 [63,4032,fh,fo]:=c4 (b7 (N (G (G b6))) (J (G (J e9)))) a4 (O (F L5))
lemma uW:U gp X 8 [63,4032,fh,fj,fo]:=c4 (b7 (N (G (G b6))) (F (G (J e9)))) (E (b3 w4) (E (b3 A7) a4)) (N (F L5))
lemma uX:U gp X 8 [63,4032,fh,fo]:=c9 fj (N (I (J (I a6)))) uV (c8 (N (J (J (G a6)))) uW)
lemma uY:U gp X 8 [63,4032,fh]:=c9 fo (N (G (G (I a6)))) uU (c8 (O (F (J (G a6)))) uX)
lemma uZ:U gp X 8 [63,4032]:=c9 fh (N (F (G (I a6)))) uT (c8 (N (F (J (G a6)))) uY)
lemma vA:U gp X 8 [4032]:=c9 63 (N (J (F (I a6)))) uS (c8 (O (I (F (G a6)))) uZ)
lemma vB:U gp X 8 []:=c9 4032 (N (J (G (I a6)))) uR (c8 (N (I (F (G a6)))) vA)
lemma K9:d0 gp 8:=d6 (l5 vB)
lemma Bv:d0 pk 8:=d6 (a3 (O (G (F (G a6)))) (b3 K9))
lemma S8:d0 my 8:=d6 (a3 (N (G (F (G a6)))) (b3 Bv))
lemma Sb:d0 vl 8:=d6 (a3 (O (J (F (G a6)))) (b3 S8))
lemma Sc:d0 oe 8:=d6 (a3 (N (J (F (G a6)))) (b3 Sb))
lemma Bw:d0 jx 8:=d6 (a3 (O (F (F (G a6)))) (b3 Sc))
lemma L0:d0 jc 8:=d6 (a3 (N (F (F (G a6)))) (b3 Bw))
abbrev Jg:=j7 b9 gw Lz dp
abbrev iN:=t7 b9 gw jd fk 0x20820820820820820
abbrev lD:List g2:=[⟨0,Nat.sub 0x258e49249a69a5963 (f2 Jg),Jg⟩]
set_option maxHeartbeats 0 in
lemma jT:lD.all (iN 14)=true:=by decide +kernel
lemma oR:U b9 dp 14 dp:=u5 (b7 (J (I b6)) (I (J (J e9)))) (E (a7 2047 Ao) (E (a7 2047 Ap) (E J3 (E C1 (E Qp (E oC (E As (E R4 (E oL (E Au (E (a7 2047 L0) a4))))))))))) jT
lemma Qv:V ur dz 11:=a3 (O (I (I (J a6)))) L8
lemma R5:V qa du 11:=a3 (N (I (I (J a6)))) Qv
lemma oS:U b9 fc 14 fc:=i2 h8 i3 (O (G (I (J a6)))) (c5 (N (G (I (J a6)))) R5)
lemma oT:V 23991508992 em 7:=a3 (O (J (I (J a6)))) C7
lemma oU:V qj em 7:=a3 (N (J (I (J a6)))) C7
set_option maxHeartbeats 0 in
lemma jU:a5 ma 17246986880 15468709120 jw ic 0x9228a3 10 [] Ma em=true:=by decide +kernel
lemma Qw:V ma em 10:=d8 (N (F (G j1))) (E (c5 (O (F (I (J a6)))) Tk) (E oT (E oU (E (a7 3055 x6) a4)))) jU
lemma oV:U b9 em 14 em:=i2 h8 i3 (N (F (I (J a6)))) Qw
lemma oW:V 32723435550 es 10:=a3 (O (I (G (J a6)))) Q0
lemma oX:U b9 es 14 es:=i2 h8 i3 (N (I (G (J a6)))) oW
lemma oY:U b9 (B 3067) 14 (B 3067):=i2 h8 i3 (O (G (G (J a6)))) (c5 (N (G (G (J a6)))) R5)
lemma Qx:V vi fe 10:=a3 (O (J (G (J a6)))) Qw
lemma Qy:V ia fb 10:=a3 (N (J (G (J a6)))) Qx
lemma oZ:U b9 fb 14 fb:=i2 h8 i3 (O (F (G (J a6)))) Qy
lemma pA:U b9 (B 3070) 14 (B 3070):=i2 h8 i3 (N (F (G (J a6)))) (c5 (O (I (J (J a6)))) R5)
lemma pB:U b9 du 14 du:=i2 h8 i3 (N (I (J (J a6)))) R5
lemma pC:U b9 el 14 el:=i2 h8 i3 (O (G (J (J a6)))) (c5 (N (G (J (J a6)))) L8)
lemma Av:d0 ti 6:=d6 (a3 (O (J (J (J a6)))) (b3 R2))
lemma Aw:d0 th 6:=d6 (a3 (N (J (J (J a6)))) (b3 Av))
lemma R6:d0 qm 6:=d6 (a3 (O (F (J (J a6)))) (b3 Aw))
lemma Qz:V qs dq 4:=a3 (N (F (J (J a6)))) J4
lemma pD:V sv dq 6:=a3 (O (I (F (J a6)))) A8
lemma Ra:V gg dq 9:=d8 (b7 (J (G b6)) (G (J (J e9)))) (E (a7 3967 w3) (E (a7 3967 F1) (E Q3 (E Qz (E pD a4))))) (I (I p4))
lemma Ax:V gg dv 9:=a3 (N (I (F (J a6)))) Ra
lemma pE:U gg ed 9 []:=n9 [] (c5 (O (G (F (J a6)))) Ax)
lemma Rb:V mm eb 8:=a3 (N (G (F (J a6)))) x7
lemma pF:U gg eb 9 [4032]:=c4 (b7 (J (G b6)) (J (J (J e9)))) (E Rb a4) (G (I p4))
lemma pG:V lu ej 8:=a3 (O (J (F (J a6)))) x7
lemma pH:U gg ej 9 [4032,fs]:=c4 (b7 (J (G b6)) (F (J (J e9)))) (E pG a4) (J (I p4))
lemma R7:d0 lu 7:=d6 (a3 (N (J (F (J a6)))) (b3 w5))
lemma R8:d0 mm 7:=d6 (a3 (O (F (F (J a6)))) (b3 J9))
lemma Ay:V tz dn 4:=a3 (N (F (F (J a6)))) u4
lemma pI:V mo dn 7:=d8 (O (I (J j1))) (E u0 (E Ay (E A9 a4))) (F (I p4))
set_option maxHeartbeats 0 in
lemma jV:a5 gg pe pm fu gx 0x248638e1 9 [4032,fs,fj] Mf dn=true:=by decide +kernel
lemma pJ:U gg dn 9 [4032,fs,fj]:=c4 (b7 (J (G b6)) (I (F (J e9)))) (E (a7 3583 R7) (E (a7 3583 x6) (E (a7 3583 w3) (E (a7 3583 R8) (E B0 a4))))) jV
lemma pK:U gg dn 9 [4032,fs]:=c9 fj (O (I (I (F a6)))) pH (c8 (N (I (I (F a6)))) pJ)
lemma pL:U gg dn 9 [4032]:=c9 fs (O (I (F (F a9)))) pF (c8 (O (G (I (F a6)))) pK)
lemma pM:U gg dn 9 []:=c9 4032 (O (F (J (F a9)))) pE (c8 (N (I (F (G a6)))) pL)
lemma F3:V gg dn 9:=l5 pM
lemma F4:V ko ea 8:=a3 (N (G (I (F a6)))) C8
lemma pN:U gh eb 9 []:=c4 (b7 (O (F (G b6))) (G (F (J e9)))) (E (c5 (N (I (I (I a6)))) F4) a4) (I (G p4))
lemma pO:V lu ee 8:=a3 (O (J (I (F a6)))) A4
lemma pP:U gh ee 9 [fs]:=c4 (b7 (O (F (G b6))) (J (F (J e9)))) (E pO a4) (G (G p4))
lemma Rc:V qw ej 7:=a3 (N (J (I (F a6)))) C7
lemma pQ:U gh ej 9 [fs,fh]:=c4 (b7 (O (F (G b6))) (F (F (J e9)))) (E Rc a4) (J (G p4))
lemma pR:V lu ed 8:=a3 (O (F (I (F a6)))) Ar
lemma pS:U gh ed 9 [fs,fh,fj]:=c4 (b7 (O (F (G b6))) (I (I (F e9)))) (E pR a4) (F (G p4))
lemma pT:U gh dn 9 [4032,fs,fh,fj]:=c4 (b7 (O (F (G b6))) (G (I (F e9)))) (E (a7 3583 R7) (E (a7 3583 r8) (E (a7 3583 F1) (E T7 (E C9 (E B1 a4)))))) (I (J p4))
lemma pU:U gh dn 9 [fs,fh,fj]:=c9 4032 (O (F (J (F a9)))) pS (c8 (O (F (G (I a6)))) pT)
lemma pV:U gh dn 9 [fs,fh]:=c9 fj (O (I (I (F a6)))) pQ (c8 (N (F (I (F a6)))) pU)
lemma pW:U gh dn 9 [fs]:=c9 fh (O (J (F (F a9)))) pP (c8 (N (G (I (I a6)))) pV)
lemma pX:U gh dn 9 []:=c9 fs (O (I (F (F a9)))) pN (c8 (O (J (I (I a6)))) pW)
lemma F5:V gh dn 9:=l5 pX
lemma F6:V jb dn 6:=a3 (O (I (G (F a6)))) u0
set_option maxHeartbeats 0 in
lemma jW:a5 it qr ud fx ik 0x8a2864924 9 [] Ml dn=true:=by decide +kernel
lemma Rd:V it dn 9:=d8 (b7 (N (F (G b6))) (J (I (F e9)))) (E Co (E A9 (E G2 (E pI (E F6 (E D0 a4)))))) jW
lemma R9:V jz dn 9:=a3 (N (I (G (F a6)))) Rd
lemma fX:U ij ee 11 []:=c4 (b7 (I (J b6)) (F (I (F e9)))) (E (a7 3575 w3) (E (c5 (O (G (J (G a9)))) u4) (E (c5 (O (G (J (G a9)))) G2) (E (c5 (O (G (J (G a9)))) B0) (E (a7 3575 r8) (E (a7 3575 x6) (E (c5 (O (G (J (G a9)))) K0) (E (c5 (O (G (J (G a9)))) F3) (E (c5 (O (G (J (G a9)))) F5) (E (c5 (O (G (J (G a9)))) F6) (E (c5 (O (G (J (G a9)))) B1) (E (c5 (O (G (J (G a9)))) C2) (E (c5 (O (G (J (G a9)))) u0) (E (c5 (O (G (J (G a9)))) C9) (E Q0 a4))))))))))))))) (G (J p4))
lemma gL:U ij eb 11 [fh]:=c4 (b7 (I (J b6)) (I (G (F e9)))) (E (a7 3579 w3) (E (c5 (O (G (G (F a6)))) u4) (E (c5 (O (G (G (F a6)))) G2) (E (c5 (O (G (G (F a6)))) B0) (E (a7 3579 r8) (E (a7 3579 x6) (E (c5 (O (G (G (F a6)))) K0) (E (c5 (O (G (G (F a6)))) F3) (E (c5 (O (G (G (F a6)))) F5) (E (c5 (O (G (G (F a6)))) F6) (E (c5 (O (G (G (F a6)))) B1) (E (c5 (O (G (G (F a6)))) C2) (E (c5 (O (G (G (F a6)))) u0) (E (c5 (O (G (G (F a6)))) C9) (E (c5 (O (G (G (F a6)))) R9) (E Rb (E (c5 (N (I (I (I a6)))) F4) a4))))))))))))))))) (J (J p4))
lemma gT:U ij ej 11 [fs,fh]:=c4 (b7 (I (J b6)) (G (G (F e9)))) (E (a7 3567 w3) (E (c5 (N (G (G (F a6)))) u4) (E (c5 (N (G (G (F a6)))) G2) (E (c5 (N (G (G (F a6)))) B0) (E (a7 3567 r8) (E (a7 3567 x6) (E (c5 (N (G (G (F a6)))) K0) (E (c5 (N (G (G (F a6)))) F3) (E (c5 (N (G (G (F a6)))) F5) (E (c5 (N (G (G (F a6)))) F6) (E (c5 (N (G (G (F a6)))) B1) (E (c5 (N (G (G (F a6)))) C2) (E (c5 (N (G (G (F a6)))) u0) (E (c5 (N (G (G (F a6)))) C9) (E (c5 (N (G (G (F a6)))) R9) (E Rc a4)))))))))))))))) (F (J p4))
set_option maxHeartbeats 0 in
lemma aM:a5 ij sl sx fp mj wk 11 [fs,fh,fj] Hp dn=true:=by decide +kernel
lemma gU:U ij dn 11 [fs,fh,fj]:=c4 (b7 (I (J b6)) (J (G (F e9)))) (E (a7 3583 w3) (E u4 (E G2 (E B0 (E (a7 3583 r8) (E (a7 3583 x6) (E K0 (E F3 (E F5 (E F6 (E B1 (E C2 (E u0 (E C9 (E R9 a4))))))))))))))) aM
lemma gM:U ij dn 11 [fs,fh]:=c9 fj (O (I (I (F a6)))) gT (c8 (N (F (I (F a6)))) gU)
lemma fY:U ij dn 11 [fh]:=c9 fs (O (I (F (F a9)))) gL (c8 (O (J (G (F a6)))) gM)
lemma fZ:U ij dn 11 []:=c9 fh (O (J (F (F a9)))) fX (c8 (N (J (F (F a9)))) fY)
lemma K1:V ij dn 11:=l5 fZ
lemma pY:U b9 ej 14 ej:=i2 h8 i3 (N (J (G (F a6)))) (c5 (N (G (G (F a6)))) K1)
lemma pZ:U b9 ee 14 ee:=i2 h8 i3 (O (F (G (F a6)))) (c5 (O (G (J (G a9)))) K1)
lemma qA:U b9 eb 14 eb:=i2 h8 i3 (N (F (G (F a6)))) (c5 (O (G (G (F a6)))) K1)
lemma qB:U b9 ed 14 ed:=i2 h8 i3 (O (I (J (F a6)))) (c5 (N (I (J (F a6)))) K1)
lemma qC:V it eg 10:=a3 (O (G (J (F a6)))) Q0
lemma qD:V uy eg 11:=d8 (N (I (J j1))) (E qC a4) (I (F p4))
lemma qE:U b9 eg 14 eg:=i2 h8 i3 (N (G (J (F a6)))) qD
lemma qF:U b9 dn 14 dn:=i2 h8 i3 (O (J (J (F a6)))) K1
lemma qG:U b9 ep 14 ep:=i2 h8 i3 (N (J (J (F a6)))) (c5 (O (F (J (F a6)))) Qv)
lemma qH:V 374956054 en 8:=a3 (N (F (J (F a6)))) Cr
lemma qI:V lv en 8:=a3 (O (I (F (F a6)))) Pr
lemma S5:V vz dt 4:=a3 (N (I (F (F a6)))) L9
set_option maxHeartbeats 0 in
lemma jX:a5 tx 74457102 436846608 fx gx 0x258618e5 10 [] Mn en=true:=by decide +kernel
lemma Re:V tx en 10:=d8 (O (G (J j1))) (E (c5 (O (G (F (F a6)))) Q2) (E (c5 (O (G (F (F a6)))) J5) (E qH (E qI (E (c5 (N (G (F (F a6)))) S5) a4))))) jX
lemma qJ:V mu er 10:=a3 (O (J (F (F a6)))) Re
lemma qK:U b9 er 14 er:=i2 h8 i3 (N (J (F (F a6)))) qJ
lemma Rf:V jm dw 9:=a3 (O (F (F (F a6)))) As
lemma Rg:V gl dw 9:=a3 (N (F (F (F a6)))) Rf
lemma Rh:V uu dw 9:=a3 (O (I (I (I b8)))) Rg
lemma Az:V jm du 9:=a3 (N (I (I (I b8)))) Qb
lemma Ba:V ib dy 9:=a3 (O (G (I (I b8)))) Az
lemma qL:U ib ej 9 []:=n9 [] (c5 (N (G (I (I b8)))) Ba)
lemma qM:V mr eb 8:=a3 (O (J (I (I b8)))) x7
lemma qN:U ib eb 9 [fj]:=c4 (b7 (O (G (J b6))) (F (G (F e9)))) (E qM a4) (G (F p4))
lemma qO:V 688036457 eg 8:=a3 (N (J (I (I b8)))) Cr
lemma qP:U ib eg 9 [fs,fj]:=c4 (b7 (O (G (J b6))) (I (J (F e9)))) (E qO a4) (J (F p4))
lemma qQ:V nd fc 7:=d8 (N (G (J j1))) a4 (F (F p4))
lemma Ri:V jg er 7:=a3 (O (F (I (I b8)))) qQ
lemma Rj:V jb ed 7:=a3 (N (F (I (I b8)))) Ri
lemma qR:U ib ed 9 [63,fs,fj]:=c4 (b7 (O (G (J b6))) (G (J (F e9)))) (E Rj a4) (I (I p5))
lemma jY:a5 ib tw uc fu gx 0x229248e2 9 [63,4032,fs,fj] Ms dn=true:=by decide +kernel
lemma qS:U ib dn 9 [63,4032,fs,fj]:=c4 (b7 (O (G (J b6))) (J (J (F e9)))) (E D0 (E (a7 3583 r8) (E A9 (E Co (E F6 a4))))) jY
lemma qT:U ib dn 9 [63,fs,fj]:=c9 4032 (O (F (J (F a9)))) qR (c8 (O (I (G (I b8)))) qS)
lemma qU:U ib dn 9 [fs,fj]:=c9 63 (N (I (G (I b8)))) qP (c8 (O (G (G (I b8)))) qT)
lemma qV:U ib dn 9 [fj]:=c9 fs (O (I (F (F a9)))) qN (c8 (N (J (G (I a9)))) qU)
lemma qW:U ib dn 9 []:=c9 fj (O (I (I (F a6)))) qL (c8 (N (F (G (I a9)))) qV)
lemma Bb:V ib dn 9:=l5 qW
lemma qX:V kd dq 9:=a3 (N (G (G (I b8)))) Bb
lemma qY:U gm dq 10 []:=c4 (b7 (N (G (J b6))) (F (J (F e9)))) (E Cm (E qX a4)) (G (I p5))
lemma S0:V ks ds 8:=a3 (O (J (G (I b8)))) C8
lemma qZ:U gm ds 10 [fo]:=c4 (b7 (N (G (J b6))) (I (F (F e9)))) (E C8 (E S0 a4)) (J (I p5))
lemma Bc:V kd dr 9:=a3 (N (J (G (I b8)))) Qr
lemma rA:U gh eo 9 []:=c4 (b7 (O (F (G b6))) (G (F (F e9)))) (E (c5 (O (F (G (I b8)))) F4) a4) (F (I p5))
lemma rB:V 255591360 ei 8:=a3 (N (F (G (I b8)))) Ar
lemma rC:U gh ei 9 [fs]:=c4 (b7 (O (F (G b6))) (J (F (F e9)))) (E rB a4) (I (G p5))
lemma Rk:V lw eh 7:=a3 (O (I (J (I b8)))) Qq
lemma rD:U gh eh 9 [fs,fh]:=c4 (b7 (O (F (G b6))) (F (F (F e9)))) (E Rk a4) (G (G p5))
lemma Rl:V xq dr 4:=a3 (N (I (J (I b8)))) Ts
lemma S1:V jh dr 4:=a3 (O (G (J (I b8)))) u4
lemma Bd:V jg dr 6:=a3 (N (G (J (I b8)))) A8
lemma Be:V ko dr 7:=a3 (O (J (J (I b8)))) Q4
set_option maxHeartbeats 0 in
lemma jZ:a5 gh oc nm fu ik 0x8e18a4923 9 [4032,fs,fh] My dr=true:=by decide +kernel
lemma rE:U gh dr 9 [4032,fs,fh]:=c4 (b7 (O (F (G b6))) (I (I (I f0)))) (E (a7 3839 A3) (E Rl (E S1 (E Bd (E Be (E (a7 3839 F1) a4)))))) jZ
lemma rF:U gh dr 9 [fs,fh]:=c9 4032 (N (J (J (I b8)))) rD (c8 (O (F (J (I b8)))) rE)
lemma rG:U gh dr 9 [fs]:=c9 fh (N (F (J (I b8)))) rC (c8 (N (G (I (I a6)))) rF)
lemma rH:U gh dr 9 []:=c9 fs (O (I (F (I b8)))) rA (c8 (O (J (I (I a6)))) rG)
lemma Rm:V gh dr 9:=l5 rH
lemma rI:U gm dr 10 [fq,fo]:=c4 (b7 (N (G (J b6))) (G (I (I f0)))) (E Bc (E Rm a4)) (J (G p5))
lemma S2:d0 ke 5:=d6 (a3 (N (I (F (I b8)))) (b3 r8))
lemma rJ:V ni dn 6:=a3 (O (G (F (I b8)))) D0
set_option maxHeartbeats 0 in
lemma kA:a5 gm np mi fp ik 0x823965924 10 [fq,fo,fl] Na dn=true:=by decide +kernel
lemma rK:U gm dn 10 [fq,fo,fl]:=c4 (b7 (N (G (J b6))) (J (I (I f0)))) (E (a7 3583 S2) (E (a7 3583 Q5) (E Al (E Ay (E rJ (E F5 a4)))))) kA
lemma rL:U gm ea 10 [fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (F (I (I f0)))) (E F4 a4) (F (G p5))
lemma Rn:V gh dw 9:=a3 (N (G (F (I b8)))) F5
lemma rM:U gm dw 10 [fs,fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (I (G (I f0)))) (E Rn a4) (I (J p5))
lemma C4:V lv dt 7:=a3 (O (J (F (I b8)))) R3
lemma rN:V 234939278 dt 7:=a3 (N (J (F (I b8)))) C4
lemma Ro:V ks dt 7:=a3 (O (F (F (I b8)))) J2
lemma Bf:d0 kd 8:=d6 (a3 (N (F (F (I b8)))) (b3 Ak))
set_option maxHeartbeats 0 in
lemma kB:a5 gm np mi fp ii 0x8628a2964923 10 [fs,fh,fq,fo,fl,fm] Nd dt=true:=by decide +kernel
lemma rO:U gm dt 10 [fs,fh,fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (G (G (I f0)))) (E (a7 4094 J7) (E (a7 4094 v9) (E (a7 4094 S2) (E Py (E C4 (E rN (E Ro (E (a7 4094 Bf) a4)))))))) kB
lemma rP:V gh dv 9:=a3 (O (I (I (G b8)))) Rm
lemma rQ:U gm dv 10 [63,fs,fh,fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (J (G (I f0)))) (E rP a4) (G (J p5))
lemma rR:U gm dy 10 [63,4032,fs,fh,fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (F (G (I f0)))) (E G1 a4) (J (J p5))
lemma K2:d0 ni 5:=d6 (a3 (N (I (I (G b8)))) (b3 x8))
lemma K3:d0 qv 6:=d6 (a3 (O (G (I (G b8)))) (b3 R2))
set_option maxHeartbeats 0 in
lemma kC:a5 mh 83894926 167825729 fx ie 0x218a28a28a2 8 [] Nh X=true:=by decide +kernel
lemma K4:d0 mh 8:=m0 (O (J (J j1))) (E r8 (E F0 (E v9 (E S2 (E x6 (E K2 (E K3 a4))))))) kC
set_option maxHeartbeats 0 in
lemma kD:a5 gm np mi fp ir 0x249248618a48e4 10 [63,4032,fs,fh,fj,fq,fo,fl,fm] Ni X=true:=by decide +kernel
lemma rS:U gm X 10 [63,4032,fs,fh,fj,fq,fo,fl,fm]:=c4 (b7 (N (G (J b6))) (I (J (I f0)))) (E (b3 Q5) (E (b3 J7) (E (b3 F1) (E (b3 R7) (E (b3 Bf) (E (b3 K4) (E (b3 K2) (E (b3 A3) (E (b3 v9) a4))))))))) kD
lemma rT:U gm X 10 [63,4032,fs,fh,fq,fo,fl,fm]:=c9 fj (N (I (J (I a6)))) rR (c8 (N (G (I (G b8)))) rS)
lemma rU:U gm X 10 [63,fs,fh,fq,fo,fl,fm]:=c9 4032 (N (J (G (I a6)))) rQ (c8 (O (J (I (G b8)))) rT)
lemma rV:U gm X 10 [fs,fh,fq,fo,fl,fm]:=c9 63 (N (J (F (I a6)))) rO (c8 (N (J (I (G b8)))) rU)
lemma rW:U gm X 10 [fs,fq,fo,fl,fm]:=c9 fh (N (F (G (I a6)))) rM (c8 (O (F (I (G b8)))) rV)
lemma rX:U gm X 10 [fq,fo,fl,fm]:=c9 fs (O (I (J (I a6)))) rL (c8 (N (F (I (G b8)))) rW)
lemma rY:U gm X 10 [fq,fo,fl]:=c9 fm (N (G (J (I a6)))) rK (c8 (O (I (G (G b8)))) rX)
lemma rZ:U gm X 10 [fq,fo]:=c9 fl (N (I (G (G b8)))) rI (c8 (O (G (G (G b8)))) rY)
lemma sA:U gm X 10 [fo]:=c9 fq (N (I (G (I a6)))) qZ (c8 (N (G (G (G b8)))) rZ)
lemma sB:U gm X 10 []:=c9 fo (N (G (G (I a6)))) qY (c8 (O (J (G (G b8)))) sA)
lemma Bg:d0 gm 10:=d6 (l5 sB)
lemma Rp:V ww dq 6:=a3 (N (J (G (G b8)))) Z6
set_option maxHeartbeats 0 in
lemma kE:a5 nz sn 33577281 fu iw 0x238a2 9 [] Nj dq=true:=by decide +kernel
lemma sC:V nz dq 9:=d8 (N (J (J j1))) (E Z6 (E Rp (E (a7 3967 v9) a4))) kE
lemma Rq:V ld dq 9:=a3 (O (F (G (G b8)))) sC
lemma Rr:V ld dw 9:=a3 (N (F (G (G b8)))) Rq
lemma Rs:V jt ei 8:=a3 (O (I (J (G b8)))) A4
lemma sD:V nf ei 9:=a3 (N (I (J (G b8)))) Ab
set_option maxHeartbeats 0 in
lemma kF:a5 it qr ud fx ic 0x8a4862 9 [] Nk ec=true:=by decide +kernel
lemma sE:V it ec 9:=d8 (b7 (N (F (G b6))) (G (J (I f0)))) (E Aa (E (c5 (N (F (I (J a9)))) Qu) (E (c5 (N (F (I (J a9)))) Ac) (E (a7 2046 Ai) a4)))) kF
lemma sF:V mu ei 9:=a3 (O (G (J (G b8)))) sE
lemma sG:V xg ei 10:=d8 (O (F (J j1))) (E sF a4) (F (J p5))
abbrev Jh:=j7 b9 gw Nm ei
abbrev iO:=t7 b9 gw jd fk ik
abbrev lE:List g2:=[⟨0,Nat.sub 0x8e49648e4 (f2 Jh),Jh⟩]
lemma kG:lE.all (iO 14)=true:=by decide +kernel
lemma sH:U b9 ei 14 ei:=u5 (b7 (J (I b6)) (J (J (I f0)))) (E (c5 (N (G (J (G b8)))) Rh) (E (a7 3831 Bg) (E (c5 (N (G (J (G b8)))) Rr) (E Rs (E sD (E sG a4)))))) kG
lemma sI:V oo eo 10:=a3 (O (J (J (G b8)))) Pu
lemma sJ:U b9 eo 14 eo:=i2 h8 i3 (N (J (J (G b8)))) sI
lemma sK:V qj eh 7:=a3 (O (F (J (G b8)))) C7
lemma sL:V 23991420288 eh 7:=a3 (N (F (J (G b8)))) T3
lemma sM:V oj eh 10:=d8 (N (F (J j1))) (E Rk (E sK (E sL a4))) (I (F p5))
lemma sN:U b9 eh 14 eh:=i2 h8 i3 (O (I (F (G b8)))) sM
lemma sO:V qc dp 7:=a3 (N (I (F (G b8)))) Ah
lemma sP:V pd dp 7:=a3 (O (G (F (G b8)))) C1
set_option maxHeartbeats 0 in
lemma kH:a5 py 17733656618 46607208465 gq gx 0x228a2922 10 [] No dp=true:=by decide +kernel
lemma Bh:V py dp 10:=d8 (O (I (F j1))) (E Qp (E (a7 2047 q6) (E Rt (E sO (E sP a4))))) kH
lemma Bi:V rj dt 10:=a3 (N (G (F (G b8)))) Bh
lemma sQ:U fw du 10 []:=c4 (b7 (J (J b6)) (F (J (I f0)))) (E Az (E Tm a4)) (G (F p5))
lemma sR:V ln eo 8:=a3 (O (J (F (G b8)))) x7
lemma sS:U fw eo 10 [fg]:=c4 (b7 (J (J b6)) (I (F (I f0)))) (E sR a4) (J (F p5))
lemma sT:V jt ep 8:=a3 (N (J (F (G b8)))) x7
lemma sU:U fw ep 10 [fs,fg]:=c4 (b7 (J (J b6)) (G (F (I f0)))) (E sT a4) (F (F p5))
lemma sV:U fw ei 10 [fs,fr,fg]:=c4 (b7 (J (J b6)) (J (F (I f0)))) (E Rs a4) (I (I p6))
lemma sW:V jt ek 8:=a3 (O (F (F (G b8)))) A4
lemma sX:U fw ek 10 [fs,fh,fr,fg]:=c4 (b7 (J (J b6)) (F (F (I f0)))) (E sW a4) (G (I p6))
lemma sY:V jt eh 8:=a3 (N (F (F (G b8)))) x7
lemma sZ:U fw eh 10 [63,fs,fh,fr,fg]:=c4 (b7 (J (J b6)) (I (I (G f0)))) (E sY a4) (J (I p6))
lemma Bj:d0 jt 7:=d6 (a3 (O (I (I (J b8)))) (b3 J8))
lemma Bk:V me dr 4:=a3 (N (I (I (J b8)))) u4
lemma Bl:V xN dr 4:=a3 (O (G (I (J b8)))) J4
lemma tA:d0 15036113792 6:=d6 (a3 (N (G (I (J b8)))) (b3 Av))
set_option maxHeartbeats 0 in
lemma kI:a5 fw iy iz fp ic 0x9658a2 10 [63,4032,fs,fh,fr,fg] Nv dr=true:=by decide +kernel
lemma tB:U fw dr 10 [63,4032,fs,fh,fr,fg]:=c4 (b7 (J (J b6)) (G (I (G f0)))) (E (a7 3839 Bj) (E (a7 3839 J8) (E Bk (E Bl a4)))) kI
lemma tC:U fw dr 10 [63,fs,fh,fr,fg]:=c9 4032 (N (J (J (I b8)))) sZ (c8 (O (J (I (J b8)))) tB)
lemma tD:U fw dr 10 [fs,fh,fr,fg]:=c9 63 (N (J (I (J b8)))) sX (c8 (O (F (I (J b8)))) tC)
lemma tE:U fw dr 10 [fs,fr,fg]:=c9 fh (N (F (J (I b8)))) sV (c8 (N (F (I (J b8)))) tD)
lemma tF:U fw dr 10 [fs,fg]:=c9 fr (O (I (G (J b8)))) sU (c8 (N (I (G (J b8)))) tE)
lemma tG:U fw dr 10 [fg]:=c9 fs (O (I (F (I b8)))) sS (c8 (O (G (G (J b8)))) tF)
lemma tH:V js eb 8:=a3 (N (G (G (J b8)))) x7
lemma tI:U fw eb 10 [fl,fg]:=c4 (b7 (J (J b6)) (J (I (G f0)))) (E tH a4) (F (I p6))
lemma tJ:V js el 8:=a3 (O (J (G (J b8)))) x7
lemma tK:U fw el 10 [fs,fl,fg]:=c4 (b7 (J (J b6)) (F (I (G f0)))) (E tJ a4) (I (G p6))
lemma tL:V jn eg 8:=a3 (N (J (G (J b8)))) A4
lemma tM:U fw eg 10 [fs,fr,fl,fg]:=c4 (b7 (J (J b6)) (I (G (G f0)))) (E tL a4) (G (G p6))
lemma Ru:V js ed 8:=a3 (O (F (G (J b8)))) A4
lemma tN:U fw ed 10 [63,fs,fr,fl,fg]:=c4 (b7 (J (J b6)) (G (G (G f0)))) (E Ru a4) (J (G p6))
lemma tO:d0 jm 8:=d6 (a3 (N (F (G (J b8)))) (b3 Bf))
lemma Rv:V ld dn 8:=a3 (O (I (J (J b8)))) Qs
set_option maxHeartbeats 0 in
lemma kJ:a5 fw iy iz fp gx 0x218658a2 10 [63,4032,fs,fr,fl,fg] Oa dn=true:=by decide +kernel
lemma tP:U fw dn 10 [63,4032,fs,fr,fl,fg]:=c4 (b7 (J (J b6)) (J (G (G f0)))) (E (a7 3583 Q9) (E (a7 3583 w5) (E Q8 (E (a7 3583 tO) (E Rv a4))))) kJ
lemma tQ:U fw dn 10 [63,fs,fr,fl,fg]:=c9 4032 (O (F (J (F a9)))) tN (c8 (N (I (J (J b8)))) tP)
lemma tR:U fw dn 10 [fs,fr,fl,fg]:=c9 63 (N (I (G (I b8)))) tM (c8 (O (G (J (J b8)))) tQ)
lemma tS:U fw dn 10 [fs,fl,fg]:=c9 fr (O (G (F (F a9)))) tK (c8 (N (G (J (J b8)))) tR)
lemma tT:U fw dn 10 [fl,fg]:=c9 fs (O (I (F (F a9)))) tI (c8 (O (J (J (J b8)))) tS)
set_option maxHeartbeats 0 in
lemma kK:a5 fw iy iz fp 32 32 10 [fl,fm,fg] Ob dq=true:=by decide +kernel
lemma tU:U fw dq 10 [fl,fm,fg]:=c4 (b7 (J (J b6)) (F (G (G f0)))) (E Rq a4) kK
lemma tV:U fw dw 10 [fo,fl,fm,fg]:=c4 (b7 (J (J b6)) (I (J (G f0)))) (E Rr a4) (F (G p6))
lemma tW:U fw dz 10 [fh,fo,fl,fm,fg]:=c4 (b7 (J (J b6)) (G (J (G f0)))) (E Tn a4) (I (J p6))
lemma Bm:V gl ea 9:=a3 (N (J (J (J b8)))) Bb
lemma tX:V jm dv 9:=a3 (O (F (J (J b8)))) Bm
lemma tY:U fw dv 10 [fh,fr,fo,fl,fm,fg]:=c4 (b7 (J (J b6)) (J (J (G f0)))) (E tX a4) (G (J p6))
lemma S3:V ld dt 8:=a3 (N (F (J (J b8)))) Rv
set_option maxHeartbeats 0 in
lemma kL:a5 fw iy iz fp ic 0x8a1963 10 [4032,fh,fr,fo,fl,fm,fg] Of dt=true:=by decide +kernel
lemma tZ:U fw dt 10 [4032,fh,fr,fo,fl,fm,fg]:=c4 (b7 (J (J b6)) (F (J (G f0)))) (E Pw (E To (E S3 (E (a7 4094 w5) a4)))) kL
lemma S4:d0 ll 5:=d6 (a3 (O (I (F (J b8)))) (b3 Q1))
lemma Bn:d0 sd 6:=d6 (a3 (N (I (F (J b8)))) (b3 Aj))
lemma Rw:d0 vf 6:=d6 (a3 (O (G (F (J b8)))) (b3 Bn))
set_option maxHeartbeats 0 in
lemma kM:a5 fw iy iz fp ii 0x8e38a48a2922 10 [63,4032,fh,fr,fo,fl,fm,fg] Og X=true:=by decide +kernel
lemma uA:U fw X 10 [63,4032,fh,fr,fo,fl,fm,fg]:=c4 (b7 (J (J b6)) (I (F (G f0)))) (E (b3 w5) (E (b3 Q6) (E (b3 J8) (E (b3 Bj) (E (b3 S4) (E (b3 Q9) (E (b3 Rw) (E (b3 tA) a4)))))))) kM
lemma uB:U fw X 10 [4032,fh,fr,fo,fl,fm,fg]:=c9 63 (N (J (F (I a6)))) tZ (c8 (N (G (F (J b8)))) uA)
lemma uC:U fw X 10 [fh,fr,fo,fl,fm,fg]:=c9 4032 (N (J (G (I a6)))) tY (c8 (O (J (F (J b8)))) uB)
lemma uD:U fw X 10 [fh,fo,fl,fm,fg]:=c9 fr (N (F (F (I a6)))) tW (c8 (N (J (F (J b8)))) uC)
lemma uE:U fw X 10 [fo,fl,fm,fg]:=c9 fh (N (F (G (I a6)))) tV (c8 (O (F (F (J b8)))) uD)
lemma uF:U fw X 10 [fl,fm,fg]:=c9 fo (N (G (G (I a6)))) tU (c8 (N (F (F (J b8)))) uE)
lemma uG:U fw X 10 [fl,fg]:=c9 fm (N (G (J (I a6)))) tT (c8 (O (I (I (F b8)))) uF)
lemma uH:U fw X 10 [fg]:=c9 fl (N (I (G (G b8)))) tG (c8 (N (I (I (F b8)))) uG)
lemma uI:U fw X 10 []:=c9 fg (N (F (J (I a6)))) sQ (c8 (O (I (F (I a6)))) uH)
lemma K5:d0 fw 10:=d6 (l5 uI)
lemma Bo:V pg dt 8:=a3 (O (G (I (F b8)))) Qt
set_option maxHeartbeats 0 in
lemma aH:a5 kn 74457742 xj fp ii 0x9659638a5861 10 [] He eg=true:=by decide +kernel
lemma gA:U kn eg 10 []:=c4 (b7 (O (F (J b6))) (G (F (G f0)))) (E (c5 (N (G (I (F b8)))) Bo) (E (c5 (N (G (I (F b8)))) S3) (E (c5 (N (G (I (F b8)))) L9) (E (c5 (N (G (I (F b8)))) C4) (E (a7 3582 J7) (E (c5 (N (G (I (F b8)))) S5) (E (c5 (O (J (I (F b8)))) Al) (E (c5 (O (J (I (F b8)))) Ay) a4)))))))) aH
lemma Ix:V xx dr 4:=a3 (N (J (I (F b8)))) J4
set_option maxHeartbeats 0 in
lemma aK:a5 kn 74457742 xj fp ii 0x9629638a5861 10 [fm] Hm ek=true:=by decide +kernel
lemma gP:U kn ek 10 [fm]:=c4 (b7 (O (F (J b6))) (J (F (G f0)))) (E (c5 (O (F (I (F b8)))) Bo) (E (c5 (O (F (I (F b8)))) S3) (E (c5 (O (F (I (F b8)))) L9) (E (c5 (O (F (I (F b8)))) C4) (E (a7 3838 J7) (E (c5 (O (F (I (F b8)))) S5) (E (c5 (N (F (I (F b8)))) At) (E (c5 (N (F (I (F b8)))) Ix) a4)))))))) aK
set_option maxHeartbeats 0 in
lemma aL:a5 kn 74457742 xj fp ik 0x9638a5861 10 [fl,fm] Hn dt=true:=by decide +kernel
lemma gQ:U kn dt 10 [fl,fm]:=c4 (b7 (O (F (J b6))) (F (F (G f0)))) (E Bo (E S3 (E L9 (E C4 (E (a7 4094 J7) (E S5 a4)))))) aL
lemma gB:U kn dt 10 [fm]:=c9 fl (O (I (G (F b8)))) gP (c8 (N (I (G (F b8)))) gQ)
lemma gC:U kn dt 10 []:=c9 fm (O (G (G (F b8)))) gA (c8 (N (G (G (F b8)))) gB)
lemma Rx:V kn dt 10:=l5 gC
set_option maxHeartbeats 0 in
lemma kN:a5 xf 91226752 436995392 qy ic 0x8a4921 9 [] Oh dn=true:=by decide +kernel
lemma uJ:V xf dn 9:=d8 (N (I (F j1))) (E J2 (E u4 (E C9 (E B1 a4)))) kN
lemma Bp:V se dt 9:=a3 (O (J (G (F b8)))) uJ
lemma Ry:V oo dt 9:=a3 (N (J (G (F b8)))) Bp
lemma uK:V ng ek 9:=a3 (O (F (G (F b8)))) Pz
set_option maxHeartbeats 0 in
lemma kO:a5 xp 87040014 168611841 fx gx 0x23864921 9 [] Oi ek=true:=by decide +kernel
lemma uL:V xp ek 9:=d8 (O (G (F j1))) (E (c5 (O (F (I (F b8)))) C4) (E (c5 (O (F (I (F b8)))) Py) (E (c5 (N (F (I (F b8)))) Bl) (E (c5 (N (F (I (F b8)))) R3) (E (a7 3838 v9) a4))))) kO
abbrev Ji:=j7 b9 gw Oj ek
abbrev iP:=t7 b9 gw jd fk ii
abbrev lF:List g2:=[⟨0,Nat.sub 0x9249249238e3 (f2 Ji),Ji⟩]
lemma kP:lF.all (iP 14)=true:=by decide +kernel
lemma uM:U b9 ek 14 ek:=u5 (b7 (J (I b6)) (I (I (J f0)))) (E (c5 (O (F (I (F b8)))) Bi) (E (a7 3838 K5) (E (c5 (O (F (I (F b8)))) Rx) (E (c5 (N (F (I (F b8)))) Bc) (E (c5 (O (F (I (F b8)))) Ry) (E (c5 (O (F (I (F b8)))) Bp) (E uK (E uL a4)))))))) kP
lemma C5:d0 md 8:=d6 (a3 (N (F (G (F b8)))) (b3 A6))
lemma Bq:d0 nf 8:=d6 (a3 (O (I (J (F b8)))) (b3 C5))
lemma uN:d0 60144451640 6:=d6 (a3 (N (I (J (F b8)))) (b3 Bn))
lemma S6:d0 qb 6:=d6 (a3 (O (G (J (F b8)))) (b3 uN))
lemma Br:d0 qg 7:=m0 (N (G (F j1))) a4 (J (J p6))
lemma uO:d0 kt 7:=d6 (a3 (N (G (J (F b8)))) (b3 Br))
lemma Bs:d0 jl 7:=m0 (b7 (N (G (I b6))) (G (I (J f0)))) (E Q5 a4) (F (J p6))
lemma Bt:d0 ph 7:=d6 (a3 (O (J (J (F b8)))) (b3 Bs))
lemma uQ:d0 pg 7:=d6 (a3 (N (J (J (F b8)))) (b3 Bt))
lemma S7:d0 rc 7:=d6 (a3 (O (F (J (F b8)))) (b3 uQ))
lemma Bu:d0 rp 7:=d6 (a3 (N (F (J (F b8)))) (b3 S7))
lemma Rz:d0 wm 6:=d6 (a3 (O (I (F (F b8)))) (b3 Aj))
lemma y0:d0 kv 5:=d6 (a3 (N (I (F (F b8)))) (b3 q6))
lemma Sa:d0 we 6:=m0 (O (J (F j1))) (E F2 a4) (I (F p6))
set_option maxHeartbeats 0 in
lemma kQ:a5 qx 15860268 384337 fy iw 0x218e3 8 [] On X=true:=by decide +kernel
lemma K6:d0 qx 8:=m0 (N (J (F j1))) (E F2 (E Am (E Sa a4))) kQ
lemma C6:d0 nv 8:=d6 (a3 (O (G (F (F b8)))) (b3 K6))
lemma K8:d0 ol 5:=d6 (a3 (N (G (F (F b8)))) (b3 K7))
set_option maxHeartbeats 0 in
lemma kS:a5 lj 17748336640 46607994880 gq ic 0x8608e3 9 [] Ov X=true:=by decide +kernel
lemma vC:d0 lj 9:=m0 (O (F (F j1))) (E K8 (E K7 (E Bw (E Br a4)))) kS
lemma S9:d0 jj 9:=d6 (a3 (O (J (F (F b8)))) (b3 vC))
lemma F7:d0 mz 8:=d6 (a3 (N (J (F (F b8)))) (b3 C3))
lemma L1:d0 kk 8:=d6 (a3 (O (F (F (F b8)))) (b3 L0))
lemma Bx:d0 mx 5:=d6 (a3 (N (F (F (F b8)))) (b3 K7))
lemma vD:d0 31146116957 7:=d6 (a3 (O (I (I (I c7)))) (b3 Bs))
lemma Sd:d0 vg 8:=d6 (a3 (N (I (I (I c7)))) (b3 Bq))
lemma Se:d0 vh 8:=d6 (a3 (O (G (I (I c7)))) (b3 Sd))
lemma Sf:d0 xh 8:=d6 (a3 (N (G (I (I c7)))) (b3 Se))
lemma vE:d0 xe 9:=m0 (N (F (F j1))) (E Sf (E S8 a4)) (G (F p6))
lemma vF:d0 62174531193 9:=d6 (a3 (O (J (I (I c7)))) (b3 vE))
lemma vG:d0 ul 10:=m0 (I (I k4)) (E L0 (E vF (E S9 a4))) (J (F p6))
lemma Sg:d0 ri 8:=m0 (O (G (I k4))) (E q6 (E F2 (E S4 (E y0 (E v8 a4))))) (F (F p6))
set_option maxHeartbeats 0 in
lemma kT:a5 pw 17800757804 48721157457 si ii 0x862924921863 10 [] Oz X=true:=by decide +kernel
lemma Bz:d0 pw 10:=m0 (N (G (I k4))) (E K3 (E C3 (E F7 (E q6 (E A5 (E y0 (E S7 (E Sg a4)))))))) kT
lemma vH:d0 uh 10:=m0 (O (J (I k4))) (E L1 (E R6 (E S6 (E x9 (E S9 a4))))) (I (I p7))
set_option maxHeartbeats 0 in
lemma kU:a5 mf wt xl gi ly 0x9219219238e38a2 10 [] Pb X=true:=by decide +kernel
lemma Sh:d0 mf 10:=m0 (N (J (I k4))) (E Bt (E S7 (E K3 (E Aj (E Rz (E K2 (E C6 (E x9 (E K6 (E Bx a4)))))))))) kU
set_option maxHeartbeats 0 in
lemma kV:a5 pv 17816485932 48721416209 gi ir 0x238e38e49248a2 10 [] Pc X=true:=by decide +kernel
lemma Ca:d0 pv 10:=m0 (O (F (I k4))) (E Bt (E Bu (E K8 (E y0 (E q6 (E R6 (E Bn (E S6 (E Rz a4))))))))) kV
set_option maxHeartbeats 0 in
lemma Zu:a5 kt vq 44023782464 gz 0 0 8 [] Fu dz=true:=by decide +kernel
lemma cX:V kt dz 8:=d8 (N (F (I k4))) a4 Zu
lemma Is:V kt ea 8:=a3 (N (J (I (I c7)))) cX
lemma gD:U kg ea 10 []:=c4 (I (G k4)) (E (a7 4091 K6) (E (a7 4091 y0) (E Is a4))) (G (I p7))
set_option maxHeartbeats 0 in
lemma aI:a5 kg vp uz im ly 0x8a28e49248a1863 10 [fs] Hg X=true:=by decide +kernel
lemma gE:U kg X 10 [fs]:=c4 (O (G (G k4))) (E (b3 Sa) (E (b3 K6) (E (b3 Sg) (E (b3 vD) (E (b3 q6) (E (b3 y0) (E (b3 S4) (E (b3 Rw) (E (b3 uO) (E (b3 Bu) a4)))))))))) aI
lemma gF:U kg X 10 []:=c9 fs (O (I (J (I a6)))) gD (c8 (O (J (I (I a6)))) gE)
lemma T0:d0 kg 10:=d6 (l5 gF)
lemma Ce:V px dn 8:=d8 (N (G (G k4))) (E (a7 3583 v8) (E G2 (E (a7 3583 q6) (E A9 a4)))) (J (I p7))
lemma Sn:V ve dr 8:=a3 (O (F (I (I c7)))) Ce
lemma eC:V 25081937943 dr 7:=a3 (N (F (I (I c7)))) Q4
lemma eD:V vt dr 8:=d8 (O (J (G k4))) (E Be a4) (F (I p7))
lemma Z2:V sc dr 8:=a3 (O (I (G (I c7)))) eD
set_option maxHeartbeats 0 in
lemma aA:a5 rz 17263763470 16542453777 ip ii 0x862961961923 10 [] Gj dr=true:=by decide +kernel
lemma Iy:V rz dr 10:=d8 (N (J (G k4))) (E (a7 3839 Aw) (E (a7 3839 By) (E Sn (E Rl (E (a7 3839 C5) (E Ix (E eC (E Z2 a4)))))))) aA
lemma Iz:V um dt 10:=a3 (N (I (G (I c7)))) Iy
lemma fR:U ga dt 12 []:=c4 (b7 (N (F (J b6))) (J (I (J f0)))) (E Bi (E Iz a4)) (I (G p7))
lemma vV:U ia fb 9 []:=n9 [] (xK (by decide) (Qy))
lemma vW:U ia dx 9 [fg]:=c4 (b7 (I (F b6)) (F (I (J f0)))) (E C7 a4) (G (G p7))
lemma vX:U ia ed 9 [fg,ft]:=c4 (b7 (I (F b6)) (I (G (J f0)))) (E Rj a4) (J (G p7))
lemma vY:V qk eu 7:=a3 (O (G (G (I c7)))) C7
lemma vZ:U ia eu 9 [fm,fg,ft]:=c4 (b7 (I (F b6)) (G (G (J f0)))) (E vY a4) (F (G p7))
set_option maxHeartbeats 0 in
lemma kY:a5 ia sh ry jw 32 35 9 [fq,fm,fg,ft] Pk dv=true:=by decide +kernel
lemma wA:U ia dv 9 [fq,fm,fg,ft]:=c4 (b7 (I (F b6)) (J (G (J f0)))) (E (a7 4093 A5) a4) kY
lemma wB:U ia dv 9 [fm,fg,ft]:=c9 fq (N (G (G (I c7)))) vZ (c8 (O (J (G (I c7)))) wA)
lemma wC:U ia dv 9 [fg,ft]:=c9 fm (N (J (G (I c7)))) vX (c8 (O (F (G (I c7)))) wB)
lemma wD:U ia dv 9 [fg]:=c9 ft (N (F (G (I c7)))) vW (c8 (O (I (J (I c7)))) wC)
lemma wE:U ia dv 9 []:=c9 fg (N (I (J (I c7)))) vV (c8 (O (I (F (I a6)))) wD)
lemma Cd:V ia dv 9:=l5 wE
lemma Jb:V jj dv 10:=d8 (O (F (G k4))) (E Cd a4) (I (J p7))
lemma Iv:V ui dv 9:=a3 (O (G (J (I c7)))) Cd
lemma gJ:U ga dv 12 [63]:=c4 (b7 (N (F (J b6))) (F (G (J f0)))) (E Jb (E Iv a4)) (G (J p7))
set_option maxHeartbeats 0 in
lemma kZ:a5 it qr ud fx 2080 2146 8 [] Pm dr=true:=by decide +kernel
lemma Cf:V it dr 8:=d8 (b7 (N (F (G b6))) (I (J (J f0)))) (E (a7 3839 x9) (E (a7 3839 K3) a4)) kZ
lemma Cg:V ro dr 8:=a3 (N (G (J (I c7)))) Cf
lemma aO:a5 ga ju jr fv gx 0x239e38e1 12 [63,4032] Hr ep=true:=by decide +kernel
lemma gZ:U ga ep 12 [63,4032]:=c4 (b7 (N (F (J b6))) (G (J (J f0)))) (E (a7 3807 T0) (E (c5 (O (J (J (I c7)))) Cg) (E (c5 (O (J (J (I c7)))) Z2) (E (c5 (O (J (J (I c7)))) Bk) (E (c5 (O (F (J (F a6)))) T6) a4))))) aO
set_option maxHeartbeats 0 in
lemma aP:a5 ga ju jr fv kf xO 12 [63,4032,fr] Hs dr=true:=by decide +kernel
lemma hE:U ga dr 12 [63,4032,fr]:=c4 (b7 (N (F (J b6))) (J (J (J f0)))) (E (a7 3839 S6) (E (a7 3839 C6) (E (a7 3839 R6) (E (a7 3839 L1) (E (a7 3839 y0) (E (a7 3839 Ai) (E (a7 3839 T0) (E Cf (E Cg (E Z2 (E Aq (E S1 (E Bk a4))))))))))))) aP
lemma gR:U ga dr 12 [63,4032]:=c9 fr (O (I (G (J b8)))) gZ (c8 (N (J (J (I c7)))) hE)
lemma hX:U ga fd 12 [63,4032,fl]:=c4 (b7 (N (F (J b6))) (F (J (J f0)))) (E (c5 (N (I (I (G a9)))) T6) a4) (J (J p7))
lemma hY:U ga dp 12 [63,4032,fr,fl]:=c4 (b7 (N (F (J b6))) (I (F (J f0)))) (E Au a4) (F (J p7))
lemma gX:U ga dp 12 [63,4032,fl]:=c9 fr (O (F (J (I c7)))) hX (c8 (N (F (J (I c7)))) hY)
lemma T2:V it ds 8:=d8 (b7 (N (F (G b6))) (G (F (J f0)))) (E (a7 4031 F2) (E (a7 4031 K3) (E (a7 4031 x8) (E (a7 4031 A5) a4)))) (I (F p7))
lemma bC:V 425984025 ds 6:=a3 (O (I (F (I c7)))) A8
lemma bD:V jz ds 8:=a3 (N (I (F (I c7)))) T2
lemma Sr:V nj ds 6:=a3 (O (G (F (I c7)))) A8
lemma bE:V jl ds 8:=d8 (b7 (N (G (I b6))) (J (F (J f0)))) (E Sr a4) (G (F p7))
lemma bF:V ph ds 8:=a3 (N (G (F (I c7)))) bE
lemma bG:V pb ds 8:=d8 (N (F (G k4))) (E Ck (E (a7 4031 A5) a4)) (J (F p7))
set_option maxHeartbeats 0 in
lemma Zl:a5 mf wt xl gi ii 0x8a28a29248a2 11 [] Fc ds=true:=by decide +kernel
lemma Ih:V mf ds 11:=d8 (I (J k4)) (E (a7 4031 C6) (E T2 (E Ck (E bC (E bD (E bF (E bG (E (a7 4031 K6) a4)))))))) Zl
lemma Jc:V vk ds 8:=a3 (O (J (F (I c7)))) F4
lemma hQ:U ga ds 12 [63,4032,fl,ft]:=c4 (b7 (N (F (J b6))) (F (F (J f0)))) (E Ih (E Jc a4)) (F (F p7))
lemma Sl:V uq dn 4:=a3 (N (J (F (I c7)))) T7
set_option maxHeartbeats 0 in
lemma kX:a5 jc 17748197888 44426333248 fu gx 0x239248a3 9 [] Pg dn=true:=by decide +kernel
lemma T1:V jc dn 9:=d8 (O (G (J k4))) (E (a7 3583 K8) (E C2 (E Sl (E Q8 (E (a7 3583 Bx) a4))))) kX
lemma hZ:U ga dn 12 [63,4032,fq,fl,ft]:=c4 (b7 (N (F (J b6))) (I (I (F f0)))) (E R9 (E T1 a4)) (I (I o9))
lemma Sk:V my dr 9:=a3 (O (F (F (I c7)))) R4
lemma Z0:V kk dw 9:=a3 (N (F (F (I c7)))) Sk
lemma iB:U ga dw 12 [63,4032,fq,fl,fm,ft]:=c4 (b7 (N (F (J b6))) (G (I (F f0)))) (E Z0 a4) (G (I o9))
set_option maxHeartbeats 0 in
lemma aR:a5 ga ju jr fv kf xP 12 [63,4032,fh,fq,fl,fm,ft] Ib du=true:=by decide +kernel
lemma iD:U ga du 12 [63,4032,fh,fq,fl,fm,ft]:=c4 (b7 (N (F (J b6))) (J (I (F f0)))) (E (a7 3071 C6) (E (a7 3071 R6) (E (a7 3071 F7) (E (a7 3071 K8) (E (a7 3071 y0) (E (a7 3071 vG) (E (a7 3071 Bz) (E (a7 3071 vH) (E (a7 3071 Sh) (E (a7 3071 Ca) (E (a7 3071 T0) (E Tl (E Tp a4))))))))))))) aR
lemma Im:V mu dy 9:=a3 (O (I (I (G c7)))) Rd
lemma iH:U ga dy 12 [63,4032,fh,fq,fl,fm,fg,ft]:=c4 (b7 (N (F (J b6))) (F (I (F f0)))) (E Im a4) (J (I o9))
lemma iJ:U ga dz 12 [63,4032,fh,fj,fq,fl,fm,fg,ft]:=c4 (b7 (N (F (J b6))) (I (G (F f0)))) (E T6 a4) (F (I o9))
set_option maxHeartbeats 0 in
lemma aS:a5 ga ju jr fv vv vu 12 [63,4032,fh,fj,fr,fq,fl,fm,fg,ft] Ie X=true:=by decide +kernel
lemma iK:U ga X 12 [63,4032,fh,fj,fr,fq,fl,fm,fg,ft]:=c4 (b7 (N (F (J b6))) (G (G (F f0)))) (E (b3 S6) (E (b3 Bu) (E (b3 C6) (E (b3 q6) (E (b3 S9) (E (b3 F7) (E (b3 L1) (E (b3 C3) (E (b3 K2) (E (b3 A5) (E (b3 x9) (E (b3 y0) (E (b3 S7) (E (b3 Bz) (E (b3 Sh) (E (b3 Ca) (E (b3 T0) (E (b3 F2) a4)))))))))))))))))) aS
lemma iI:U ga X 12 [63,4032,fh,fj,fq,fl,fm,fg,ft]:=c9 fr (N (F (F (I a6)))) iJ (c8 (N (I (I (G c7)))) iK)
lemma iE:U ga X 12 [63,4032,fh,fq,fl,fm,fg,ft]:=c9 fj (N (I (J (I a6)))) iH (c8 (O (G (I (G c7)))) iI)
lemma iC:U ga X 12 [63,4032,fh,fq,fl,fm,ft]:=c9 fg (N (F (J (I a6)))) iD (c8 (N (G (I (G c7)))) iE)
lemma iA:U ga X 12 [63,4032,fq,fl,fm,ft]:=c9 fh (N (F (G (I a6)))) iB (c8 (O (J (I (G c7)))) iC)
lemma hU:U ga X 12 [63,4032,fq,fl,ft]:=c9 fm (N (G (J (I a6)))) hZ (c8 (N (J (I (G c7)))) iA)
lemma gY:U ga X 12 [63,4032,fl,ft]:=c9 fq (N (I (G (I a6)))) hQ (c8 (O (F (I (G c7)))) hU)
lemma gS:U ga X 12 [63,4032,fl]:=c9 ft (N (F (I (I a6)))) gX (c8 (N (F (I (G c7)))) gY)
lemma gK:U ga X 12 [63,4032]:=c9 fl (N (I (G (G b8)))) gR (c8 (O (I (G (G c7)))) gS)
lemma fS:U ga X 12 [63]:=c9 4032 (N (J (G (I a6)))) gJ (c8 (N (I (G (G c7)))) gK)
lemma fT:U ga X 12 []:=c9 63 (N (J (F (I a6)))) fR (c8 (O (G (G (G c7)))) fS)
lemma Cb:d0 ga 12:=d6 (l5 fT)
lemma vI:U gg er 9 []:=c4 (b7 (J (G b6)) (J (G (F f0)))) (E Ri a4) (I (G o9))
lemma Si:V kx dw 8:=a3 (N (G (G (G c7)))) Q7
lemma vJ:V gg dw 9:=d8 (b7 (J (G b6)) (F (G (F f0)))) (E Si a4) (G (G o9))
lemma vK:U gg ei 9 [fj]:=n9 [fj] (c5 (N (G (J (G b8)))) vJ)
lemma vL:U gg eh 9 [fh,fj]:=n9 [fh,fj] (c5 (O (J (G (G c7)))) Ax)
lemma Sj:V gg ea 9:=a3 (N (J (G (G c7)))) F3
lemma vM:U gg eo 9 [4032,fh,fj]:=n9 [4032,fh,fj] (c5 (O (F (G (I b8)))) Sj)
set_option maxHeartbeats 0 in
lemma kW:a5 gg pe pm fu ic 0x8e1922 9 [4032,fs,fh,fj] Pf dr=true:=by decide +kernel
lemma vN:U gg dr 9 [4032,fs,fh,fj]:=c4 (b7 (J (G b6)) (I (J (F f0)))) (E Bd (E S1 (E Qg (E (a7 3839 F1) a4)))) kW
lemma vO:U gg dr 9 [4032,fh,fj]:=c9 fs (O (I (F (I b8)))) vM (c8 (O (F (G (G c7)))) vN)
lemma vQ:U gg dr 9 [fh,fj]:=c9 4032 (N (J (J (I b8)))) vL (c8 (N (F (G (G c7)))) vO)
lemma vR:U gg dr 9 [fj]:=c9 fh (N (F (J (I b8)))) vK (c8 (O (I (J (G c7)))) vQ)
lemma vS:U gg dr 9 []:=c9 fj (N (I (J (G c7)))) vI (c8 (N (F (G (I a9)))) vR)
lemma Cc:V gg dr 9:=l5 vS
lemma vT:V pk dr 9:=a3 (O (G (J (G c7)))) R4
lemma vU:V oj dr 9:=a3 (N (G (J (G c7)))) T1
lemma Sm:V ma dr 9:=a3 (O (J (J (G c7)))) Cd
lemma wF:V 32723558400 dr 8:=a3 (N (J (J (G c7)))) Ce
abbrev Jj:=j7 b9 gw Pn dr
abbrev iQ:=t7 b9 gw jd fk ji
abbrev Z5:List g2:=[⟨0,Nat.sub tg (f2 Jj),Jj⟩]
abbrev Z4:=Z5.flatMap (fun s=>t4 b9 fk ji 13 (true,s))
abbrev Y7:=Er b9 gw jd fk ji 13
set_option maxHeartbeats 0 in
lemma Yw:(Z4.take 15).all (Y7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yx:(Z4.drop 15).all (Y7)=true:=by decide +kernel
lemma aT:Z4.all (Y7)=true:=Tr Yw Yx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lA:Z5.all (iQ 14)=true:=Dd b9 gw jd fk ji 11 Z5 (by decide +kernel) aT
lemma wG:U b9 dr 14 dr:=u5 (b7 (J (I b6)) (G (J (F f0)))) (E (a7 3839 Ap) (E (a7 3839 C5) (E (a7 3839 Bq) (E Be (E Bd (E (a7 3839 Cb) (E Bc (E Cc (E (a7 3839 K5) (E At (E Aq (E R3 (E Sk (E vT (E vU (E Sm (E wF (E Sn (E Cf (E Cg (E Bl (E S1 a4)))))))))))))))))))))) lA
lemma wH:U b9 ew 14 ew:=i2 h8 i3 (O (F (J (G c7)))) (c5 (N (F (J (G c7)))) L8)
lemma So:V je dq 6:=a3 (O (I (F (G c7)))) u0
lemma Sp:V xw dq 6:=a3 (N (I (F (G c7)))) Cj
lemma Sq:V ny dq 9:=d8 (N (G (J k4))) (E Sp (E Ae (E So (E Rp (E (a7 3967 w4) a4))))) (J (G o9))
set_option maxHeartbeats 0 in
lemma lB:a5 ij sl sx fp ir 0x219248618e48a2 11 [] Pp dq=true:=by decide +kernel
lemma L2:V ij dq 11:=d8 (b7 (I (J b6)) (J (J (F f0)))) (E Q3 (E Cm (E Ae (E (a7 3967 R8) (E Ra (E Qn (E So (E Sp (E Sq a4))))))))) lB
lemma wI:U b9 (B 3951) 14 (B 3951):=i2 h8 i3 (O (G (F (G c7)))) (c5 (N (G (F (G c7)))) L2)
lemma wJ:U b9 fa 14 fa:=i2 h8 i3 (O (J (F (G c7)))) (c5 (N (J (F (G c7)))) L2)
lemma wK:U b9 ez 14 ez:=i2 h8 i3 (O (F (F (G c7)))) (c5 (N (F (F (G c7)))) L2)
lemma wL:U b9 (B 3965) 14 (B 3965):=i2 h8 i3 (O (I (I (J c7)))) (c5 (N (I (I (J c7)))) L2)
lemma wM:U b9 en 14 en:=i2 h8 i3 (O (G (I (J c7)))) Re
lemma wN:U b9 dq 14 dq:=i2 h8 i3 (N (G (I (J c7)))) L2
lemma wO:U b9 fe 14 fe:=i2 h8 i3 (O (J (I (J c7)))) Qx
lemma aZ:d0 38168168675 6:=d6 (a3 (N (J (I (J c7)))) (b3 R2))
lemma bA:d0 41439881600 6:=d6 (a3 (O (F (I (J c7)))) (b3 R1))
set_option maxHeartbeats 0 in
lemma Zj:a5 vc sn 41909508417 fy ic 0x8a28a2 9 [] Ey dz=true:=by decide +kernel
lemma bB:V vc dz 9:=d8 (O (J (J k4))) (E (a7 4063 Aw) (E (a7 4063 Av) (E (a7 4063 aZ) (E (a7 4063 bA) a4)))) Zj
lemma If:V 8255455 ds 9:=a3 (N (F (I (J c7)))) bB
set_option maxHeartbeats 0 in
lemma Zk:a5 ts 620896942 167827777 fy gx wj 10 [] Ez ds=true:=by decide +kernel
lemma Ig:V ts ds 10:=d8 (N (J (J k4))) (E Th (E A8 (E (a7 4031 v9) (E (a7 4031 F0) (E T2 a4))))) Zk
lemma Ii:V 14646775 ds 9:=a3 (O (I (G (J c7)))) If
lemma Y9:d0 nt 8:=d6 (a3 (N (I (G (J c7)))) (b3 K4))
lemma Ij:d0 ny 8:=d6 (a3 (O (G (G (J c7)))) (b3 Y9))
lemma Ir:V xn ea 8:=a3 (N (G (G (J c7)))) C8
lemma gG:U nr et 11 []:=c4 (O (F (J k4))) (E (a7 4027 v9) (E (a7 4027 w4) (E (a7 4027 F0) (E (a7 4027 C6) (E (a7 4027 K9) (E (c5 (O (J (G (J c7)))) Ii) (E (a7 4027 S8) (E (a7 4027 Bv) (E (a7 4027 Ij) (E (c5 (N (J (G (J c7)))) Ir) a4)))))))))) (F (G o9))
set_option maxHeartbeats 0 in
lemma aJ:a5 nr wu xo gi ir 0x228a28628a5965 11 [fs] Hi ds=true:=by decide +kernel
lemma gH:U nr ds 11 [fs]:=c4 (N (F (J k4))) (E (a7 4031 v9) (E (a7 4031 w4) (E (a7 4031 F0) (E (a7 4031 C6) (E (a7 4031 K9) (E Ii (E (a7 4031 S8) (E (a7 4031 Bv) (E (a7 4031 Ij) a4))))))))) aJ
lemma gI:U nr ds 11 []:=c9 fs (O (J (G (I a9)))) gG (c8 (O (J (I (I a6)))) gH)
lemma bH:V nr ds 11:=l5 gI
set_option maxHeartbeats 0 in
lemma Zm:a5 ml 636625582 437116241 nq kf xQ 13 [] Fd ds=true:=by decide +kernel
lemma E9:V ml ds 13:=d8 (O (I (F k4))) (E Sr (E Ci (E (a7 4031 K9) (E T2 (E (a7 4031 w4) (E Cl (E S0 (E C8 (E T5 (E If (E Ig (E Ih (E bH a4))))))))))))) Zm
lemma bI:U b9 ey 14 ey:=i2 h8 i3 (O (F (G (J c7)))) (c5 (N (F (G (J c7)))) E9)
lemma bJ:U b9 ex 14 ex:=i2 h8 i3 (O (I (J (J c7)))) (c5 (N (I (J (J c7)))) E9)
lemma bK:U b9 et 14 et:=i2 h8 i3 (O (G (J (J c7)))) (c5 (O (J (G (J c7)))) E9)
lemma bM:U b9 eu 14 eu:=i2 h8 i3 (N (G (J (J c7)))) (c5 (O (J (J (J c7)))) E9)
lemma bN:U b9 (B 4030) 14 (B 4030):=i2 h8 i3 (N (J (J (J c7)))) (c5 (O (F (J (J c7)))) E9)
lemma bO:U b9 ds 14 ds:=i2 h8 i3 (N (F (J (J c7)))) E9
lemma bP:U b9 dz 14 dz:=i2 h8 i3 (O (I (F (J c7)))) L8
lemma Ik:V gg dy 9:=a3 (N (I (F (J c7)))) Cc
lemma Il:V ks dy 8:=a3 (O (G (F (J c7)))) G1
lemma bQ:V io dy 9:=a3 (N (G (F (J c7)))) Ba
lemma bS:V mh dy 9:=a3 (O (J (F (J c7)))) Sq
lemma bT:V gp dy 9:=a3 (N (J (F (J c7)))) T1
abbrev Et:=j7 b9 gw Fe dy
abbrev Zc:=t7 b9 gw jd fk ir
abbrev aU:List g2:=[⟨0,Nat.sub 0x28924924965924 (f2 Et),Et⟩]
lemma Zn:aU.all (Zc 14)=true:=by decide +kernel
lemma bU:U b9 dy 14 dy:=u5 (b7 (J (I b6)) (F (J (F f0)))) (E Ba (E Ik (E G1 (E Il (E bQ (E bS (E bT (E Im (E (a7 4079 x8) a4))))))))) Zn
lemma Z1:V jx ea 9:=a3 (O (F (F (J c7)))) T1
lemma bV:V 869219520 dw 9:=a3 (N (F (F (J c7)))) Z1
lemma fQ:V 971480697 dw 10:=a3 (O (I (I (F c7)))) Au
abbrev Eu:=j7 b9 gw Ff dw
abbrev Zd:=t7 b9 gw jd fk ie
abbrev aV:List g2:=[⟨0,Nat.sub 0x23924924925 (f2 Eu),Eu⟩]
set_option maxHeartbeats 0 in
lemma Zo:aV.all (Zd 14)=true:=by decide +kernel
lemma bW:U b9 dw 14 dw:=u5 (b7 (J (I b6)) (I (F (F f0)))) (E Q7 (E Rn (E Rf (E Z0 (E bV (E Rh (E fQ a4))))))) Zo
lemma bX:V qu ea 6:=a3 (N (I (I (F c7)))) Cj
set_option maxHeartbeats 0 in
lemma Zp:a5 gf lq lr fp iw 0x23823 10 [] Fg ea=true:=by decide +kernel
lemma bY:U gf ea 10 []:=c4 (b7 (O (G (F b6))) (G (F (F f0)))) (E bX (E Sj (E (a7 4091 R1) a4))) Zp
lemma bZ:U gf dw 10 [fs]:=c4 (b7 (O (G (F b6))) (J (F (F f0)))) (E Si (E Q7 a4)) (I (J o9))
set_option maxHeartbeats 0 in
lemma Zq:a5 lp wz xk fx ic 0x8e3920 9 [] Fi dq=true:=by decide +kernel
lemma cA:V lp dq 9:=d8 (N (I (F k4))) (E Af (E Qz (E (a7 3967 w3) (E (a7 3967 A7) a4)))) Zq
lemma In:V lp dv 9:=a3 (O (G (I (F c7)))) cA
lemma cB:U gf dv 10 [fs,fh]:=c4 (b7 (O (G (F b6))) (F (F (F f0)))) (E Ax (E In a4)) (G (J o9))
lemma Io:d0 qu 5:=d6 (a3 (N (G (I (F c7)))) (b3 K7))
set_option maxHeartbeats 0 in
lemma Zr:a5 nt 617750656 302599424 fx 2080 2275 9 [] Fk em=true:=by decide +kernel
lemma cC:V nt em 9:=d8 (O (G (F k4))) (E (a7 3055 A7) (E (a7 3055 Io) a4)) Zr
lemma cD:U gf em 10 [4032,fs,fh]:=c4 (b7 (O (G (F b6))) (O (I (I i0)))) (E cC a4) (J (J o9))
lemma cE:V lp du 8:=d8 (N (G (F k4))) (E (a7 3071 A7) (E (a7 3071 R1) (E Qh a4))) (F (J o9))
set_option maxHeartbeats 0 in
lemma Zs:a5 gf lq lr fp ik 0x8618a4924 10 [4032,fs,fh,fj] Fn du=true:=by decide +kernel
lemma cF:U gf du 10 [4032,fs,fh,fj]:=c4 (b7 (O (G (F b6))) (N (I (I i0)))) (E (a7 3071 x9) (E (a7 3071 Io) (E (a7 3071 A7) (E Qh (E cE (E (a7 3071 Y9) a4)))))) Zs
lemma cG:U gf du 10 [4032,fs,fh]:=c9 fj (O (J (I (F c7)))) cD (c8 (N (J (I (F c7)))) cF)
lemma cH:U gf dy 10 [4032,fs,fh,fg]:=c4 (b7 (O (G (F b6))) (O (G (I i0)))) (E Ik a4) (I (F o9))
lemma cI:U gf dr 10 [4032,fs,fh,fj,fg]:=c4 (b7 (O (G (F b6))) (N (G (I i0)))) (E Cc a4) (G (F o9))
lemma cJ:U gf dp 10 [4032,fs,fh,fj,fl,fg]:=c4 (b7 (O (G (F b6))) (O (J (I i0)))) (E J3 a4) (J (F o9))
lemma cK:U gf dn 10 [4032,fs,fh,fj,fl,fg,ft]:=c4 (b7 (O (G (F b6))) (N (J (I i0)))) (E F3 a4) (F (F o9))
lemma cL:U gf dq 10 [4032,fs,fh,fj,fl,fm,fg,ft]:=c4 (b7 (O (G (F b6))) (O (F (I i0)))) (E Q3 a4) (I (I p0))
lemma cM:d0 sv 5:=d6 (a3 (O (F (I (F c7)))) (b3 A3))
set_option maxHeartbeats 0 in
lemma Zt:a5 gf lq lr fp ii 0x924862924922 10 [4032,fs,fh,fj,fo,fl,fm,fg,ft] Ft X=true:=by decide +kernel
lemma cN:U gf X 10 [4032,fs,fh,fj,fo,fl,fm,fg,ft]:=c4 (b7 (O (G (F b6))) (O (N (F (I i0))))) (E (b3 R7) (E (b3 x9) (E (b3 Qi) (E (b3 w3) (E (b3 R8) (E (b3 Y9) (E (b3 A7) (E (b3 cM) a4)))))))) Zt
lemma cO:U gf X 10 [4032,fs,fh,fj,fl,fm,fg,ft]:=c9 fo (N (G (G (I a6)))) cL (c8 (N (F (I (F c7)))) cN)
lemma cP:U gf X 10 [4032,fs,fh,fj,fl,fg,ft]:=c9 fm (N (G (J (I a6)))) cK (c8 (O (I (G (F c7)))) cO)
lemma cQ:U gf X 10 [4032,fs,fh,fj,fl,fg]:=c9 ft (N (F (I (I a6)))) cJ (c8 (N (I (G (F c7)))) cP)
lemma cR:U gf X 10 [4032,fs,fh,fj,fg]:=c9 fl (N (I (G (G b8)))) cI (c8 (O (G (G (F c7)))) cQ)
lemma cS:U gf X 10 [4032,fs,fh,fg]:=c9 fj (N (I (J (I a6)))) cH (c8 (N (G (G (F c7)))) cR)
lemma cT:U gf X 10 [4032,fs,fh]:=c9 fg (N (F (J (I a6)))) cG (c8 (O (J (G (F c7)))) cS)
lemma cU:U gf X 10 [fs,fh]:=c9 4032 (N (J (G (I a6)))) cB (c8 (O (F (J (I b8)))) cT)
lemma cV:U gf X 10 [fs]:=c9 fh (N (F (G (I a6)))) bZ (c8 (N (G (I (I a6)))) cU)
lemma cW:U gf X 10 []:=c9 fs (O (I (J (I a6)))) bY (c8 (O (J (I (I a6)))) cV)
lemma Ip:d0 gf 10:=d6 (l5 cW)
lemma Iq:d0 ut 10:=d6 (a3 (N (J (G (F c7)))) (b3 K5))
lemma cY:U gv ej 10 []:=c4 (b7 (N (G (F b6))) (N (N (F (I i0))))) (E (c5 (N (G (I (I b8)))) G1) a4) (G (I p0))
lemma cZ:V js ee 8:=a3 (O (F (G (F c7)))) A4
lemma dB:U gv ee 10 [fj]:=c4 (b7 (N (G (F b6))) (O (I (G i0)))) (E cZ a4) (J (I p0))
lemma dC:U gv ed 10 [fh,fj]:=c4 (b7 (N (G (F b6))) (N (I (G i0)))) (E Ru a4) (F (I p0))
lemma dD:V qw eb 7:=a3 (N (F (G (F c7)))) T3
lemma dE:U gv eb 10 [4032,fh,fj]:=c4 (b7 (N (G (F b6))) (O (G (G i0)))) (E dD a4) (I (G p0))
lemma dF:V qk el 7:=a3 (O (I (J (F c7)))) Tg
lemma dG:U gv el 10 [4032,fs,fh,fj]:=c4 (b7 (N (G (F b6))) (O (N (G (G i0))))) (E dF a4) (G (G p0))
set_option maxHeartbeats 0 in
lemma Zv:a5 gv os ov ip ik 0x9649248a2 10 [4032,fs,fh,fj,fr] Ga dn=true:=by decide +kernel
lemma dH:U gv dn 10 [4032,fs,fh,fj,fr]:=c4 (b7 (N (G (F b6))) (N (N (G (G i0))))) (E J2 (E (a7 3583 Q9) (E (a7 3583 r8) (E (a7 3583 Bx) (E (a7 3583 K8) (E Q8 a4)))))) Zv
lemma dI:U gv dn 10 [4032,fs,fh,fj]:=c9 fr (O (G (F (F a9)))) dG (c8 (N (I (J (F c7)))) dH)
lemma dJ:U gv dn 10 [4032,fh,fj]:=c9 fs (O (I (F (F a9)))) dE (c8 (O (F (G (G c7)))) dI)
lemma dK:U gv dn 10 [fh,fj]:=c9 4032 (O (F (J (F a9)))) dC (c8 (N (F (G (G c7)))) dJ)
lemma dL:U gv dn 10 [fj]:=c9 fh (O (J (F (F a9)))) dB (c8 (O (I (J (G c7)))) dK)
lemma dM:U gv dn 10 []:=c9 fj (O (I (I (F a6)))) cY (c8 (N (F (G (I a9)))) dL)
lemma It:V gv dn 10:=l5 dM
lemma Iu:V uf ea 10:=a3 (O (G (J (F c7)))) It
lemma dN:V ue ea 11:=d8 (O (J (F k4))) (E Iu a4) (J (G p0))
abbrev Ev:=j7 b9 gw Gc ea
abbrev Ze:=t7 b9 gw jd fk nn
abbrev aW:List g2:=[⟨0,Nat.sub xz (f2 Ev),Ev⟩]
set_option maxHeartbeats 0 in
lemma Zw:aW.all (Ze 14)=true:=by decide +kernel
lemma dP:U b9 ea 14 ea:=u5 (b7 (J (I b6)) (O (J (G i0)))) (E (a7 4091 Ip) (E (a7 4091 Iq) (E (a7 4091 K5) (E (a7 4091 Cb) (E (a7 4091 K4) (E F4 (E (a7 4091 C5) (E R0 (E Bm (E Ir (E Is (E dN (E (a7 4091 Ca) (E (a7 4091 L1) a4)))))))))))))) Zw
set_option maxHeartbeats 0 in
lemma Zx:a5 gl ou rx fu 32 34 9 [] Gd fa=true:=by decide +kernel
lemma dQ:U gl fa 9 []:=c4 (b7 (J (F b6)) (N (J (G i0)))) (E (c5 (N (J (F (G c7)))) J5) a4) Zx
lemma dR:U gl en 9 [fh]:=c4 (b7 (J (F b6)) (O (F (G i0)))) (E (c5 (O (G (F (F a6)))) J5) (E (c5 (N (G (F (F a6)))) Z9) (E (c5 (O (G (F (F a6)))) Q2) a4))) (F (G p0))
lemma dS:U gl ew 9 [63,fh]:=c4 (b7 (J (F b6)) (O (N (F (G i0))))) (E (c5 (N (G (J (F c7)))) Ag) (E (c5 (N (F (J (G c7)))) Ti) a4)) (I (J p0))
lemma dT:U gl ez 9 [63,fh,fr]:=n9 [63,fh,fr] (c5 (O (J (J (F c7)))) Bm)
set_option maxHeartbeats 0 in
lemma Zy:a5 gl ou rx fu iw 0x22922 9 [63,fs,fh,fr] Gg dq=true:=by decide +kernel
lemma dU:U gl dq 9 [63,fs,fh,fr]:=c4 (b7 (J (F b6)) (N (N (F (G i0))))) (E Ag (E Q2 (E J5 a4))) Zy
lemma dV:U gl dq 9 [63,fh,fr]:=c9 fs (N (J (J (F c7)))) dT (c8 (O (F (J (F c7)))) dU)
lemma dW:U gl dq 9 [63,fh]:=c9 fr (N (F (J (F c7)))) dS (c8 (O (I (F (F c7)))) dV)
lemma dX:U gl dq 9 [fh]:=c9 63 (N (I (F (F c7)))) dR (c8 (O (J (G (G a6)))) dW)
lemma dY:U gl dq 9 []:=c9 fh (O (G (F (F c7)))) dQ (c8 (N (J (F (F a9)))) dX)
lemma Iw:V gl dq 9:=l5 dY
lemma dZ:V kd dv 9:=a3 (N (G (F (F c7)))) Iw
lemma Ja:d0 uv 8:=d6 (a3 (O (J (F (F c7)))) (b3 A6))
lemma Z3:d0 ng 8:=d6 (a3 (N (J (F (F c7)))) (b3 A6))
abbrev Ew:=j7 b9 gw Gh dv
abbrev Zf:=t7 b9 gw jd fk ir
abbrev aX:List g2:=[⟨0,Nat.sub 0x24965964925924 (f2 Ew),Ew⟩]
set_option maxHeartbeats 0 in
lemma Zz:aX.all (Zf 14)=true:=by decide +kernel
lemma eA:U b9 dv 14 dv:=u5 (b7 (J (I b6)) (O (I (J i0)))) (E In (E Qm (E Cn (E Iv (E dZ (E (a7 4093 Ja) (E (a7 4093 Z3) (E (a7 4093 L1) (E (a7 4093 An) a4))))))))) Zz
lemma eB:V 32715696030 dt 10:=a3 (O (F (F (F c7)))) Bi
abbrev Ex:=j7 b9 gw Gk dt
abbrev Zg:=t7 b9 gw jd fk mg
abbrev aY:List g2:=[⟨0,Nat.sub wh (f2 Ex),Ex⟩]
set_option maxHeartbeats 0 in
lemma aB:aY.all (Zg 14)=true:=by decide +kernel
lemma eE:U b9 dt 14 dt:=u5 (b7 (J (I b6)) (N (I (J i0)))) (E Ro (E C4 (E (a7 4094 F7) (E (a7 4094 K5) (E (a7 4094 Ao) (E (a7 4094 Bg) (E Bp (E Ry (E (a7 4094 Ak) (E eB (E Iz (E Rx (E (a7 4094 A6) (E Qs (E (a7 4094 C5) (E (a7 4094 Bs) a4)))))))))))))))) aB
lemma eF:d0 63265312384 8:=d6 (a3 (N (F (F (F c7)))) (b3 L0))
lemma eG:V uj dq 10:=d8 (N (J (F k4))) (E Iw a4) (G (J p0))
lemma eH:V lj dq 10:=a3 (I (I m4)) Jb
lemma eI:U gb dq 11 []:=c4 (b7 (O (F (F b6))) (O (G (J i0)))) (E eG (E eH a4)) (J (J p0))
lemma eJ:U gb ds 11 [fo]:=c4 (b7 (O (F (F b6))) (O (N (G (J i0))))) (E S0 (E Jc a4)) (F (J p0))
lemma eK:V gl du 9:=a3 (G (I m4)) Az
lemma eL:V og du 8:=a3 (J (I m4)) T5
lemma eM:U gb du 11 [fq,fo]:=c4 (b7 (O (F (F b6))) (N (N (G (J i0))))) (E eK (E eL a4)) (I (F p0))
lemma eN:V 29451202587 dn 10:=a3 (O (F (I m4))) It
lemma eO:U gb dn 11 [fq,fo,fg]:=c4 (b7 (O (F (F b6))) (O (J (J i0)))) (E eN a4) (G (F p0))
lemma eP:V jc dw 9:=a3 (N (F (I m4))) Z0
lemma eQ:V jj dw 10:=d8 (O (F (F k4))) (E eP a4) (J (F p0))
lemma eR:V lj dp 10:=a3 (I (G m4)) eQ
lemma eS:U gb dp 11 [fq,fo,fm,fg]:=c4 (b7 (O (F (F b6))) (N (J (J i0)))) (E eR (E Bh a4)) (F (F p0))
lemma eT:U gb dy 11 [fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (O (F (J i0)))) (E Il a4) (O (I x5))
lemma eU:V oe dt 9:=a3 (O (G (G m4))) Z1
lemma eV:U gb dt 11 [fj,fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (O (N (F (J i0))))) (E eU a4) (N (I x5))
lemma eW:U gb ea 11 [63,fj,fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (N (N (F (J i0))))) (E Z1 a4) (O (G x5))
lemma eX:U gb dw 11 [63,fs,fj,fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (O (I (F i0)))) (E Rg a4) (N (G x5))
lemma eY:V qc dz 8:=a3 (N (G (G m4))) S0
lemma eZ:U gb dz 11 [63,fs,fh,fj,fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (N (I (F i0)))) (E eY a4) (O (J x5))
set_option maxHeartbeats 0 in
lemma aC:a5 gb km kh fz ir 0x229639628e28a5 11 [63,fs,fh,fj,fr,fq,fo,fm,fg,ft] Gy X=true:=by decide +kernel
lemma fB:U gb X 11 [63,fs,fh,fj,fr,fq,fo,fm,fg,ft]:=c4 (b7 (O (F (F b6))) (O (G (F i0)))) (E (b3 q6) (E (b3 Sc) (E (b3 Bw) (E (b3 Br) (E (b3 Se) (E (b3 S2) (E (b3 w5) (E (b3 Qd) (E (b3 Sf) a4))))))))) aC
lemma fC:U gb X 11 [63,fs,fh,fj,fq,fo,fm,fg,ft]:=c9 fr (N (F (F (I a6)))) eZ (c8 (J (G m4)) fB)
lemma fD:U gb X 11 [63,fs,fj,fq,fo,fm,fg,ft]:=c9 fh (N (F (G (I a6)))) eX (c8 (O (F (G m4))) fC)
lemma fE:U gb X 11 [63,fj,fq,fo,fm,fg,ft]:=c9 fs (O (I (J (I a6)))) eW (c8 (N (F (G m4))) fD)
lemma fF:U gb X 11 [fj,fq,fo,fm,fg,ft]:=c9 63 (N (J (F (I a6)))) eV (c8 (I (J m4)) fE)
lemma fG:U gb X 11 [fq,fo,fm,fg,ft]:=c9 fj (N (I (J (I a6)))) eT (c8 (G (J m4)) fF)
lemma fH:U gb X 11 [fq,fo,fm,fg]:=c9 ft (N (F (I (I a6)))) eS (c8 (J (J m4)) fG)
lemma fI:U gb X 11 [fq,fo,fg]:=c9 fm (N (G (J (I a6)))) eO (c8 (O (F (J m4))) fH)
lemma fJ:U gb X 11 [fq,fo]:=c9 fg (N (F (J (I a6)))) eM (c8 (N (F (J m4))) fI)
lemma fK:U gb X 11 [fo]:=c9 fq (N (I (G (I a6)))) eJ (c8 (N (G (G (G b8)))) fJ)
lemma fL:U gb X 11 []:=c9 fo (N (G (G (I a6)))) eI (c8 (O (J (G (G b8)))) fK)
lemma fM:d0 gb 11:=d6 (l5 fL)
set_option maxHeartbeats 0 in
lemma aD:a5 rh 17180009134 49392241936 fy ie 0x238e38e3923 9 [] Gz X=true:=by decide +kernel
lemma Jd:d0 rh 9:=m0 (N (F (F k4))) (E v8 (E Am (E q6 (E By (E S4 (E y0 (E Q1 a4))))))) aD
lemma Je:d0 ug 9:=d6 (a3 (I (F m4)) (b3 Jd))
set_option maxHeartbeats 0 in
lemma aG:a5 gy oq oh gk gx 0x258618e3 12 [] Hc ds=true:=by decide +kernel
lemma fU:U gy ds 12 []:=c4 (b7 (N (F (F b6))) (O (N (G (F i0))))) (E (a7 4031 A6) (E (a7 4031 C5) (E (a7 4031 Bz) (E Ig (E A8 a4))))) aG
lemma gN:U gy dr 12 [fq]:=c4 (b7 (N (F (F b6))) (N (N (G (F i0))))) (E Iy (E Sm a4)) (N (J x5))
lemma gV:U gy dn 12 [fq,fl]:=c4 (b7 (N (F (F b6))) (O (J (F i0)))) (E (a7 3583 F7) (E (a7 3583 C3) (E (a7 3583 Je) (E Bb (E Ce (E Sl a4)))))) (O (F x5))
lemma hH:U gy dp 12 [fq,fl,fm]:=c4 (b7 (N (F (F b6))) (N (J (F i0)))) (E Bh (E As a4)) (O (N (F x5)))
lemma hV:U gy ea 12 [fq,fl,fm,ft]:=c4 (b7 (N (F (F b6))) (O (F (F i0)))) (E Iu a4) (N (N (F x5)))
set_option maxHeartbeats 0 in
lemma aQ:a5 gy oq oh gk nn xL 12 [fs,fq,fl,fm,ft] Hw X=true:=by decide +kernel
lemma hW:U gy X 12 [fs,fq,fl,fm,ft]:=c4 (b7 (N (F (F b6))) (O (N (F (F i0))))) (E (b3 K2) (E (b3 J9) (E (b3 v8) (E (b3 q6) (E (b3 r8) (E (b3 v9) (E (b3 C3) (E (b3 K4) (E (b3 Z3) (E (b3 A6) (E (b3 Ap) (E (b3 C5) (E (b3 Je) (E (b3 Jd) a4)))))))))))))) aQ
lemma hJ:U gy X 12 [fq,fl,fm,ft]:=c9 fs (O (I (J (I a6)))) hV (c8 (O (G (F m4))) hW)
lemma gW:U gy X 12 [fq,fl,fm]:=c9 ft (N (F (I (I a6)))) hH (c8 (N (G (F m4))) hJ)
lemma gO:U gy X 12 [fq,fl]:=c9 fm (N (G (J (I a6)))) gV (c8 (J (F m4)) gW)
lemma fV:U gy X 12 [fq]:=c9 fl (N (I (G (G b8)))) gN (c8 (O (F (F m4))) gO)
lemma fW:U gy X 12 []:=c9 fq (N (I (G (I a6)))) fU (c8 (N (F (F m4))) fV)
lemma fN:d0 gy 12:=d6 (l5 fW)
def Y6:List H:=[⟨63,0x7ffffffffffffffc0000000000000000007ffff,0x2000c003001000300040018003000c006003001800000000000000002000040100000000018c63,0x7ffffffffffffffc0000000000000000006739c,0x2000c003001000300040018003000c006003001fffffffffffffffc0200004010000000006739c,0x2000c003001000300040018003000c006003001800000000000000002000040100000000000000,td,0,td,0x1041001040040041000040040001041000001041⟩,⟨4032,0x1ffffff8000000000000000000000000000001fff80000,0x1c007001c00e001c003801e001c00700780000000003800f000e003c0410408420041003c7a0080,0x1ffffff8000000000000000000000000000001c3800000,0x1c007001c00e001c003801e001c0070079ffffff8003800f000e003c041040842004101c3820080,0x1c007001c00e001c003801e001c00700780000000003800f000e003c04104084200410000020080,rg,0,rg,0x1040041041041040041041040041041041040001⟩,⟨0x3f000,0xffffffe0000000000000000000000000000000003ffe00000000,0xe007800e007001e001c00e000e0000000001c01e003c0070007003c0080081004089e1e40001100,0xffffffe00000000000000000000000000000000021e000000000,0xe007800e007001e001c00e000e0ffffffe01c01e003c0070007003c008008100408a1e040001100,0xe007800e007001e001c00e000e0000000001c01e003c0070007003c008008100408800040001100,vw,0,vw,0x1041041041041000000001001000001001041040⟩,⟨0xfc0000,0xfffffffffffffff000000000000000000000000000000000003ffffc00000000000,0x3001800300080000000000000000018008006002000c001800180040000000219833002000800004,0xfffffffffffffff00000000000000000000000000000000000267ccc00000000000,0x3001800300080fffffffffffffff018008006002000c0018001800400000002267ccc02000800004,0x3001800300080000000000000000018008006002000c001800180040000000200000002000800004,re,0,re,0x1001041041041041041000001040000040001041⟩,⟨0x3f000000,0x1ffffffffff0000000000000000000000000000000000000000000001ffffc0000000000000000,0xc0000000000000e00060030007000e003001800c0070006000e00180010e71c02040004081002008,0x1ffffffffff000000000000000000000000000000000000000000000118e3c0000000000000000,0xc01ffffffffff0e00060030007000e003001800c0070006000e0018001118e3c2040004081002008,0xc0000000000000e00060030007000e003001800c0070006000e00180010000002040004081002008,tk,0,tk,0x1041041001001041041041041041041041040000⟩,⟨0xfc0000000,0xffe000000000000000000000000000000000000000000000000000003fe000000000000000000000,0x1e003c00f00f000f803c007800f003c01e00f0078007800f001e003e1082020084208102044210,0xffe0000000000000000000000000000000000000000000000000000001e000000000000000000000,0xfffe003c00f00f000f803c007800f003c01e00f0078007800f001e0001f082020084208102044210,0x1e003c00f00f000f803c007800f003c01e00f0078007800f001e00001082020084208102044210,tb,0,tb,0x1041000040041001041041041041040000001041⟩,⟨0x41041041,0xfff0000000000000000000000000000000000000000000000003fc0000000000000000,0x12628945250001025084c4228825109448a2251228844889110922444200023c8811020204088421,0xfff0000000000000000000000000000000000000000000000001c00000000000000000,0x1262894525fff1025084c4228825109448a225122884488911092244420001c08811020204088421,0x12628945250001025084c4228825109448a225122884488911092244420000008811020204088421,tc,0,tc,0x1041001001001041040041041041041040040000⟩,⟨0x82082082,0x3ffe000fff800000000001fffc0000000000000fe03f8001f,0x6005000a0018022001200900110023000004c000011801300230000004021041102200e00380001c,0x3ffe000fff800000000001fffc00000000000001e00780003,0x6005000a001802200120090011002303ffe4c0fff918013002301fffc40210411022001e00780003,0x6005000a0018022001200900110023000004c0000118013002300000040210411022000000000000,rd,0,rd,0x41041041040041001041001040041041041041⟩,⟨0x104104104,0x3fff000000000000007fff000000000000000000000fffe0000000fc000007c000000003e0,0x488120000212404820910440000402081080820420092022000040888008c000004c40408100380,0x3fff000000000000007fff000000000000000000000fffe000000070000003000000000060,0x488123fff212404820910447fff402081080820420092022fffe408880070000003040408100060,0x4881200002124048209104400004020810808204200920220000408880000000000040408100000,rf,0,rf,0x1040041040000001000000001001041001000041⟩,⟨0x208208208,0x3fff80000000001fff00000007fff00000000000000000f80001fc007c00,0x881020104042084804500000224084011000004484210000044208901004208000c80809c0007000,0x3fff80000000001fff00000007fff000000000000000003000003c000c00,0x881020104042084804503fffa2408401101fff44842107fff442089010042080003008083c000c00,0x88102010404208480450000022408401100000448421000004420890100420800000080800000000,tm,0,tm,0x1041041001041000041000040041001041041000⟩,⟨0x410410410,0xffe00000000000000fffc000000000000000000000000000000000003fe000003f00000000000000,0x44808a04509120000289048a084822411209104220444084412101e841002700101010210842,0xffe00000000000000fffc000000000000000000000000000000000003e0000001800000000000000,0xffe044808a0450912fffc289048a08482241120910422044408441213e0841001800101010210842,0x44808a04509120000289048a0848224112091042204440844121000841000000101010210842,te,0,te,0x1041040040041041041041041041040000001041⟩,⟨ik,0x1fffc000000ffff00000000000fffc0000000007fff80000000000001f0003c0003f0000078000,0x1000020108080000802201040100002041000800000040088009002201100024000210020460000,0x1fffc000000ffff00000000000fffc0000000007fff80000000000000e000180001e0000018000,0x11fffe010808ffff80220104010fffe0410008007fffc0088009002200e000180001e0020418000,0x1000020108080000802201040100002041000800000040088009002200000000000000020400000,tf,0,tf,0x1041040041041040041041040000000041040000⟩]
set_option maxHeartbeats 0 in
lemma Yu:Y6=j7 b9 gw Ha (B 4095):=by decide +kernel
abbrev Zh:=t7 b9 gw jd fk ix
abbrev Y8:List g2:=[⟨0,Nat.sub ra (f2 Y6),Y6⟩]
abbrev r7:=Y8.flatMap (fun s=>t4 b9 fk ix 13 (true,s))
abbrev r6:=Er b9 gw jd fk ix 13
set_option maxHeartbeats 0 in
lemma Yh:(r7.take 2).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yi:((r7.drop 2).take 5).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yj:((r7.drop 7).take 1).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yk:((r7.drop 8).take 1).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yl:((r7.drop 9).take 3).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ym:((r7.drop 12).take 3).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yn:((r7.drop 15).take 3).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yo:((r7.drop 18).take 4).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yp:((r7.drop 22).take 8).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yq:((r7.drop 30).take 5).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xy:((r7.drop 35).take 3).all (r6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xz:(r7.drop 38).all (r6)=true:=by decide +kernel
lemma Yz:r7.all (r6)=true:=Tr Yh (w6 Yi (w6 Yj (w6 Yk (w6 Yl (w6 Ym (w6 Yn (w6 Yo (w6 Yp (w6 Yq (w6 Xy Xz))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:Y8.all (Zh 14)=true:=Dd b9 gw jd fk ix 11 Y8 (by decide +kernel) Yz
lemma fP:U b9 (B 4095) 14 (B 4095):=Tz Yu (b7 (J (I b6)) (N (N (F (F i0))))) (E (a7 4095 Bj) (E (a7 4095 J8) (E (a7 4095 w5) (E (a7 4095 J9) (E (a7 4095 R8) (E (a7 4095 J6) (E (a7 4095 K4) (E (a7 4095 Z3) (E (a7 4095 F7) (E (a7 4095 Sd) (E (a7 4095 Bq) (E (a7 4095 C3) (E (a7 4095 Ja) (E (a7 4095 A6) (E (a7 4095 eF) (E (a7 4095 L0) (E (a7 4095 Sb) (E (a7 4095 K9) (E (a7 4095 S9) (E (a7 4095 Ao) (E (a7 4095 Qo) (E (a7 4095 Iq) (E (a7 4095 Bg) (E (a7 4095 Ip) (E (a7 4095 fM) (E (a7 4095 fN) (E (a7 4095 Cb) a4))))))))))))))))))))))))))) aE
abbrev Xp:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:d4 b9 g3 jd fk 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wq:(v3 fk 0 0 14 [] b9 (j7 b9 g3 [] X)).all (fun s=>Xp.any (fun m=>s.ws.map H.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:d0 b9 14:=Ws Xt h8 Wq (E xF (E lI (E lJ (E lL (E lN (E lR (E oR (E oS (E oV (E oX (E oY (E oZ (E pA (E pB (E pC (E pY (E pZ (E qA (E qB (E qE (E qF (E qG (E qK (E sH (E sJ (E sN (E uM (E wG (E wH (E wI (E wJ (E wK (E wL (E wM (E wN (E wO (E bI (E bJ (E bK (E bM (E bN (E bO (E bP (E bU (E bW (E dP (E eA (E eE (E fP a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Y0 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(17816494766:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j3 b9 (Ch b9) (g4 x4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Xv i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g4 x4 i=0
      . exact Or.inl hx0
      . by_cases hx1:g4 x4 i=b9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Wy Ep (Nat.le_of_not_lt h))
 have hfin:g4 (I4 C.gates x4) C.output=g3:=by
  rw [← Xu,g4,Xd,List.map_map]
  congr 1;unfold x4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H4 (nu2:=1) (Xe C.gates hF G7.1 G7.2.1 12 x4 (Ch b9) Ep Yv hinv C.output hfin) hs (by rw [Ty];exact hN)
 rw [← G7.2.2] at hb
 exact Wu hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Zi (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (17816494766:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125023__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Y2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[8,9]⟩,⟨.or,[1,7]⟩,⟨.or,[3,11]⟩,⟨.or,[4,10]⟩,⟨.and,[2,12]⟩,⟨.or,[5,6]⟩,⟨.or,[8,14]⟩,⟨.or,[17,18]⟩,⟨.or,[16,17]⟩,⟨.and,[13,18]⟩,⟨.or,[15,20]⟩,⟨.or,[21,22]⟩,⟨.not,[23]⟩,⟨.and,[15,19]⟩,⟨.or,[24,25]⟩],26⟩
theorem Zb:PEqualNP.MetaComplexity.FanInTwo Y2:=by
 intro g hg
 simp only [Y2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125023__k15_aux
open PEqualNP.Outside.V_meta_125023__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125023__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17816494766 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17816494766 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Y2, Zb, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Zi C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
