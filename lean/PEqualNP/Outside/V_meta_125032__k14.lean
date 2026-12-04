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
  Adapted from PEqualNP/Outside/V_meta_124718__k15.lean, Apache-2.0.
-/

namespace PEqualNP.Outside.V_meta_125032__k14_aux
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
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m9:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m9 u (un - 1) (insert z d) av)
def Fv (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q4 bop uop false s z s'/\i8 nu zs s') \/
   (0 < nu/\q4 bop uop true s z s'/\i8 (nu - 1) zs s')
variable {bop uop goal}
lemma B1 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma O9 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B1 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D5 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma W3 {u un:ℕ} {d av1 av2:ad α}
  (h:m9 bop uop u un d av1) (f:av2 ⊆ av1):m9 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ev {u un m mn:ℕ} {d av:ad α}
  (hr:m9 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B1 (D5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Eh {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av) :
 m9 bop uop (u+1) un d av:=inl h
lemma Ej {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m9 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m9 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ee {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m9 bop uop u un h s) (hs:q4 bop uop isU s z s') :
  m9 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using W3 (Ej hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using W3 (Ek hr ha hz) (ce z e)
lemma Ef {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i8 bop uop goal d zs s) (g:d<=nu2) :
  i8 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Et {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i8 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ef i (by omega)⟩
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
lemma Ea {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D5 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D5 hb f⟩)
lemma o4 {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yj (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Yk (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma W9 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def H0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H0 bop uop false ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\H0 bop uop true ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop goal}
lemma n9 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n4 bop uop goal nu ls zs s) :
  i8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yp {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Zr {k j:ac} {s0 s1 h8:ad ℕ} {z1 z2:ℕ}
  (h1:q4 bop uop k s0 z1 s1) (h2:q4 bop uop j s1 z2 h8)
  (v:¬ H0 bop uop j z1 s1 z2 h8) :
  (∃ s' ⊆ s0,q4 bop uop k s' z1 h8) \/
  (z2 < z1/\∃ sm,q4 bop uop j s0 z2 sm/\q4 bop uop k sm z1 h8):=by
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
def E3:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E3 xs ys)
 | _,_=>False
lemma Yo (d:W ℕ) {xs ys:W ℕ} (h:E3 xs ys) :
  E3 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aD:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E3 ys xs:=by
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
def r0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q4 bop uop false s0 z sm/\r0 bop uop un zs sm s) \/
   (0 < un/\q4 bop uop true s0 z sm/\r0 bop uop (un - 1) zs sm s)
lemma Zb {u1 u2:ℕ} {p q:W ℕ} {s0 s1 h8:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:r0 bop uop u2 q s1 h8) :
  r0 bop uop (u1+u2) (p++q) s0 h8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zs {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 h8:ad ℕ} {z:ℕ}
  (h1:r0 bop uop un p s0 s1) (h2:q4 bop uop isU s1 z h8) :
  r0 bop uop (un+isU.toNat) (p++[z]) s0 h8:=by
 apply Zb h1
 cases isU with
 | false=>exact ⟨h8,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h8,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Yc {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:i8 bop uop goal u2 q s1) :
  i8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yl {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r0 bop uop un p s0 s) :
  m9 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 h8:ad ℕ),
   m9 bop uop u un0 e s1->r0 bop uop un1 p s1 h8 ->
   m9 bop uop (u+p.length) (un0+un1) e h8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ee hr i;have d:=ih (u+1) un0 un1 sm h8 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ee hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm h8 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yf:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r0 bop uop d L f e/\q4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Yz {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i8 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i8 bop uop goal m ys s')->¬ E3 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r0 bop uop h l s0 s ->
   i8 bop uop goal f k s ->
   n4 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q4 bop uop n s z2 d ->
    i8 bop uop goal i k d ->
    H0 bop uop n (l.getLastD 0) s z2 d /\
    n4 bop uop goal i z2 k d:=by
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
      Yf prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zr zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m9 bop uop prev_rev.reverse.length zf ze s' :=
        W3 (Yl hs0 u) hs'sub
       have w:i8 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ea w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B1 (Ev zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Et zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i8 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i8 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i8 bop uop goal m ys s0 :=
        Ef (Yc u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E3 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Yo prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r0 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zs x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Zv {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Et h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i8 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  aD t (fun xs=>∃ s ⊆ g,i8 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Yz hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma bP {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma cA {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Xz {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 bP L f c h1 h2
lemma y6 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 cA L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma bS {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma N4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Fp {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i0 (a b:ℕ):land a b=a&&&b:=rfl
lemma i6 (a b:ℕ):lor a b=a|||b:=rfl
lemma r3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c8 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma P4 (x l:ℕ):c8 x l=(x/32^l) % 32:=by
 unfold c8;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o9 (x:ℕ):c8 x 0=x % 32:=by rw[P4];simp
lemma o8 (x l:ℕ):c8 x (l+1)=c8 (x/32) l:=by
 rw[P4,P4,Nat.div_div_eq_div_mul,cn,co]
lemma u4 (x y l:ℕ):c8 (x&&&y) l=c8 x l&&&c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p0 (x y l:ℕ):c8 (x|||y) l=c8 x l|||c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma W6:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 x l+c8 y l < 32) ->
  x+y < 32^L/\∀ l < L,c8 (x+y) l=c8 x l+c8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c8 (x/32) l+c8 (y/32) l < 32:=fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o9,o9,o9,g]
    | succ l=>rw[o8,o8,o8,h];exact f l (dc hl)
lemma l9:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 y l<=c8 x l) ->
  x - y < 32^L/\∀ l < L,c8 (x - y) l=c8 x l - c8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[o9] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c8 (y/32) l<=c8 (x/32) l:=fun l hl=>by
   simpa[o8] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,c8 b l<=c8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[o9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o9,o9,o9,f]
  | succ l=>rw[o8,o8,o8,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*l4 K rest
lemma t9:∀ (L x:ℕ),x < 32^L ->
  (x&&&f8 L=f8 L<->∀ l < L,16<=c8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 32&&&b % 32=b % 32/\(a/32)&&&(b/32)=b/32):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 5
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 5
     . have d:(32:ℕ)=2^5:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(32:ℕ)=2^5:=by decide
       have hr':r=(r - 5)+5:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 5)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(16+32*f8 L) % 32=16:=by omega
  have hd:(16+32*f8 L)/32=f8 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o9];exact h0
    | succ l=>rw[o8];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma N6 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  l4 K d < 32^d.length /\
  ∀ l < d.length,c8 (l4 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o9];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o8];have g:((16+K - p.2)+32*l4 K e)/32=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t8 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Z7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma P8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aK {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n6:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n6 n
lemma X6 (L:ℕ):n6 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n6;rw[cn,co];omega
lemma G3 (L l:ℕ) (hl:l < L):c8 (n6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n6
  cases l with
  | zero=>rw[o9];omega
  | succ l =>
   rw[o8];have d:(1+32*n6 L)/32=n6 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ye (L:ℕ):f8 L=16*n6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n6;rw[ih];omega
lemma Zm (L:ℕ):shiftRight (f8 L) 4=n6 L:=by
 change (f8 L)>>>4=n6 L;rw[Nat.shiftRight_eq_div_pow,Ye];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H6 (x y l:ℕ):c8 (x^^^y) l=c8 x l^^^c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Fc {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ep:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c8 x l=c8 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma aS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma aZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma X9 (a b:ℕ):a<=a|||b:=by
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
lemma X5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact X9 (a&&&b) a
lemma Eq (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact X5 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fm (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma El {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Em {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[H1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u0 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dy {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (e8 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e8 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u0 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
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
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[u0] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u0 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,Nat.zero_or];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bn,cm];exact k
           . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases El av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u0,u0,H1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j9 M' av (z&&&M'):=by
       rcases (u0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
    . rcases Em z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w8 l
lemma Z0 (l:W ac) (i:ℕ):(w8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w8]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w8,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w8];cases b
   . simp
   . simp;omega
lemma Q4 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma eA (d:W (ℕ×ℕ)) (w:ℕ):q8 d w=w8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q8 tl w))) (Nat.mul 2 (q8 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.1<;>simp
lemma dZ (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.2<;>simp
lemma Fa {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q8 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[eA,Z0,Fa]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dZ,Z0,Fa]
lemma cI (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a&&&b)=q8 d a&&&q8 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma cQ (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a|||b)=q8 d a|||q8 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma cG (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma cO (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma cJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q8 d (M^^^a)=(2^d.length - 1)^^^q8 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma cH {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Z3 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t1 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Z3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Z3 (p,q)).map fun q=>(p,q))
lemma X4 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t1 M d cells<->pq ∈ H8 M d cells:=by
 simp only[t1,H8,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Z3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Y5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t1 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[X4] at e;simp only[H8,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n8 where
 | nil:n8
 | cons:J->ℕ->n8->n8
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d8 where
 | nil:d8
 | cons:J->ac->ℕ->d8->d8
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def M7 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Ah {α:Type} (n:ℕ) (f:ℕ->α):M7 n f=f n:=rfl
lemma e9 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A0 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A4 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma cK (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=true:=by
 unfold i3;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma bV (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A4 ls a s=true:=by
 unfold A4;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o5 (ls a b s:ℕ):i3 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[g3]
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
def e7 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma z7 (d:ac):d4 d []=0:=rfl
lemma o2 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e7 d w)|||d4 d ws:=rfl
lemma z3 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[z7]
 | cons x xs ih=>simp[o2,ih,bk]
lemma Y2 (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z3,ih,o2,o2,z7,cs,bl]
lemma m0 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[z7]
 | cons w ws ih=>simp[o2,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E5 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E5 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,h8::_=>lor (e7 d w2) h8::e
  | _,[]=>[0]
lemma bD (d:ac):∀ ws:W J,
  E5 d ws=match ws with | []=>[] | _::tl=>d4 d tl::E5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E5
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (d4 false ws);rw[ih]
lemma j6 (ws:W J):c4 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c4 ws)=lor w.s1 (d4 true ws);rw[ih]
def q6:W J->n8
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q6 tl)
def f4:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (b4 tl) (f4 tl)
def E2 (l:n8):W J:=n8.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l8 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma X3 (ws:W J):E2 (q6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E2 (q6 tl)=w::tl;rw[ih]
lemma j1 (ws:W J):l8 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l8 (f4 tl)=w::tl;rw[ih]
def Ag (ws:W J) (k:ℕ->e6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma Q0 (ws:W J) (k:ℕ->e6->ac) :
  Ag ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c4 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d8
 | []=>.nil
 | w::tl=>.cons w (ck w) (c4 tl) (f5 ck tl)
def k9 (l:d8):W J:=d8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k9 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f5 ck tl)=w::tl;rw[ih]
def Ad (pz h:ℕ) (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma P5 (pz d:ℕ) (ws:W J) (k:ℕ->d8->ac) :
  Ad pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c4 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Z2 (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fd (ws:W J) (k:ℕ->d8->ac) :
  Z2 ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c4 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Q3 (ws:W J) (k:ℕ->n8->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n8->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P9 (ws:W J):∀ k,Q3 ws k=k (b4 ws) (q6 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Q3 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e4 tl
lemma H5 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma P1 (l1 l2:W J):e4 (l1++l2)=(f6 l1&&&f6 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f6,e4]
 | cons w tl ih =>
  simp only[ci,e4,f6,H5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma O6 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H5,ih];simp[f6,bl]
lemma Y7 (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,P1,O6,ih];simp only[f6,e4,cs,Nat.and_zero];rw[bo,bl]
lemma Y8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma G4 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u5 (ws:W J):∀ s d k,
  r9 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f6,e4]
 | cons w tl ih =>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i6,bk]
  . simp only[f6,e4,i6,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Fn (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma aU (ws:e6):∀ s d k,Fn ws s d k=r9 (l8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m6 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n7 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w9 d w|||n7 d tl
lemma O3 (d:ℕ) (l1 l2:W J) :
  n7 d (l1++l2)=n7 d l1|||n7 d l2:=by
 induction l1 with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih,bk]
lemma X2 (d:ℕ) (l:W J):n7 d l.reverse=n7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O3,ih];simp[n7,bl]
lemma Zy (d:ℕ) (ws:W J) (r:ℕ) :
  (n7 d ws).testBit r=ws.any (fun w=>(w9 d w).testBit r):=by
 induction ws with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih]
def o3 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma P0 (d:ℕ) (ws:W J):∀ e k,
  o3 d ws e k=(ws.all (m6 d)&&k (e|||n7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o3,n7]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o3 d tl (lor e w.a0) k) (o3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m6,w9,n7,i6,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def I1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma aT (d:ℕ) (ws:e6):∀ e k,I1 d ws e k=o3 d (l8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (I1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (I1 d tl (lor e w.a0) k) (I1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;o3 e ws 0 fun g=>beq g f
lemma H4 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m6 (d^^^e4 ws))&&beq (n7 (d^^^e4 ws) ws) d):=by
 unfold l5;rw[u5,P0];simp
def X7 (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun h8 d2 =>
 Fn e h8 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o3 d i l fun c1 =>
    o3 d j c1 fun c2 =>
    I1 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma N5 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  X7 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (l8 d)):=by
 unfold X7;rw[u5,u5,aU,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l8 d))|||e4 (l8 d))) =
   e4 (nw::e5 e f (l8 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (l8 d)).testBit r<;>cases (e4 (l8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l8 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l8 d))
 simp only[g3,aT,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Z1 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ez (ws:d8):∀ s d k,Z1 ws s d k=r9 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z6 (d:ℕ) (ws:d8) (e:ℕ) (k:ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ey (d:ℕ) (ws:d8):∀ e k,z6 d ws e k=o3 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z6 d tl (lor e w.a0) k) (z6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def N1 (j m k l:ℕ) (e:J) (h i:W J) (f:d8):ac :=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r9 i s1 d1 fun h8 d2 =>
 Z1 f h8 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o3 d h (lor g e.s0) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o3 d h (lor g e.a0) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (o3 d h (lor g e.s1) fun c1 =>
      o3 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y7 (i:ℕ) (nw d:J) (f g:W J) (e:d8) :
  N1 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e5 f g (k9 e)):=by
 unfold N1;rw[u5,u5,Ez,u5,H4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k9 e))|||e4 (k9 e))) =
   e4 (nw::d::e5 f g (k9 e)):=by
  simp only[e5,e4,f6,P1,H5,Y7,O6,i0,i6];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f6 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f6 (k9 e)).testBit r<;>cases (e4 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k9 e))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,i6,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def N0 (k h g f:ℕ) (i j:W J) (e:d8):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun h8 d2 =>
 Z1 e h8 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o3 d i l fun c1 =>
   o3 d j c1 fun c2 =>
   z6 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma M8 (g:ℕ) (nw:J) (e f:W J) (d:d8) :
  N0 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (k9 d)):=by
 unfold N0;rw[u5,u5,Ez,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k9 d))|||e4 (k9 d))) =
   e4 (nw::e5 e f (k9 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (k9 d)).testBit r<;>cases (e4 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k9 d))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Z8 (d:ℕ) (ws:W J)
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
lemma Fe (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Z8 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m6 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Z8;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma cR (z:ℕ) (ws:W J):B5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (B5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t0 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)) false (beq z 0)
def n2 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z 0)
def n3 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)
lemma Fb {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t0 d z ws=true:=by
 unfold t0;simp only[g3,cR]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Ym {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n2 z ws=true:=by
 unfold t0 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
lemma Yv {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n3 d z ws=true:=by
 unfold t0 at h;unfold n3;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
def i5 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def u8 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fk (d:ℕ) (ws:W J):u8 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u8];rfl
  | cons _ _=>simp[u8]
def v0 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x9 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w6 (ws:W J):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw[ih]
def i9 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Z9 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b4 l) (b4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i5 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (t0 k tt ws))
    (beq (land f d) d))
  (A4 ls a.tt tt)
def B4 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Z9 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G9 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n8) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i9 d tt i j h g o a b fun nw=>i5 s (E2 l) fun m=>i5 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H2 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n8) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j0 d tt i j h g p a b fun nw=>i5 t (E2 l) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n3 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n8) (f:W J) (e:ℕ):ac :=
 n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H2 o n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G9 n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E0 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n8) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i9 e tt o v n l x a b fun nw =>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      (j0 e tt o v n l x a b fun nw =>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      u)
    (Bool.rec (n2 tt ws) (n3 z1 tt ws) u)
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
def P2 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n8) (i:W J) (g:ℕ):ac:=n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E0 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E0 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) r [] g)) t i g
def z8 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e6.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def w4 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (l1:d8):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i9 d tt f i h e l a b fun nw=>i5 o (k9 j) fun m=>i5 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 tt ws)
def I0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j0 d tt f i h e n a b fun nw=>i5 p (k9 j) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 l tt ws)
def B2 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n t h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def B3 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n u h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n3 t tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def Y6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d8) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i9 e tt i n h g o a b fun nw=>i5 s (k9 j) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Y9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d8) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j0 e tt i o h g p a b fun nw=>i5 t (k9 j) fun m=>i5 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n3 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D1 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D4 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (I0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def O0 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d8) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B2 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def O1 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (B3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (I0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o6 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o7 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d8) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (I0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Ab (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D1 l e d pz h ws a b j f i k g tt)
       (O0 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (O0 l e d pz h ws a b a j f i k g tt)
       (o6 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Af (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D4 i m e d pz h ws a b k f j l g tt)
       (O1 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (O1 i m e d pz h ws a b a k f j l g tt)
       (o7 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Y0 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8):ac :=
 let dA:=D1 s o k pz r ws
 let dO:=D4 v s o k pz r ws
 let m (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E6 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d8):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=D1 m h e pz l ws
   let drO:=D4 n m h e pz l ws
   let doA:=Ab m h e pz l ws
   let doO:=Af n m h e pz l ws
   r9 ws 0 0 fun _ d =>
   Z8 (xor m d) ws
    (Ad pz h ws fun _ p=>w4 ls doA doO p)
    (fun v1 =>
     w4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     w4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Y0 n m h e ls pz l ws l1d))
  (Ad pz h ws fun _ p =>
   w4 ls (o6 m h e pz true l ws) (o7 n m h e pz true l ws) p)
  (beq o m)
def G6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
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
       (i9 e tt l o h f n a b fun nw =>
        i5 t (k9 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G8 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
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
       (j0 e tt l o h f n a b fun nw =>
        i5 t (k9 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n3 u tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Z6 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i9 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     (j0 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     z0)
    (Bool.rec (n2 tt ws) (n3 zc tt ws) z0)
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
       (X7 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z8 ls za zb l2
def I5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d8):ac :=
 Bool.rec
  (w4 ls (fun a _ b _=>G6 h e d pz f ws a b)
          (fun a _ b _=>G8 i h e d pz f ws a b) j)
  (Ag ws fun _ l2=>Z6 i h e d ls pz f ws l2)
  (beq g h)
def I6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i9 g tt h l x q z0 a b fun nw =>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        (j0 g tt h l x q z0 a b fun nw =>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (Bool.rec (n2 tt ws) (n3 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z8 ls y za l2
def P6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let d:=succ nk;Bool.rec (Bool.rec false (Q3 ws fun h l0=>Bool.rec false (Bool.rec (P2 j k g e d sz ls pz f ws l0 [] 0) (H3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u8 i ws)
def Q1 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Ag ws fun d l2=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (I6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Z2 ws fun d l1d=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (E6 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Z2 ws fun d m=>Bool.rec (B4 h j g d ls pz false i ws ws []) true (I5 h j g f d ls pz k ws m)) (beq sz e)) (Q3 ws fun d l0=>Bool.rec false (H3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u8 l ws)
def w3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u8 d ws,fun _ _ ws=>u8 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v0 false d f ws,fun _ _ ws=>v0 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x9 false h d f ws,fun _ _ ws=>x9 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(P6 h d i g e (succ (succ k2)) ih0,Q1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w3 g d e h f k).2 ls pz ws else (w3 g d e h f k).1 ls pz ws
lemma N8 (f e g h d k:ℕ) :
  w3 f e g h d (k+3) =
   (P6 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1,
    Q1 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1
    (w3 f e g h d (k+2)).2):=by
 rfl
def A3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (d4 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 v tt ws else n2 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 4
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A3 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A3 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def D9 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7 :=
 let tt:=xor h a.tt
 if !A4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t0 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d4 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v3 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  D9 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v3 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u9 (f g e nk:ℕ) (p:ac×g7):W (ac×g7) :=
 let sz:=g6 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d4 false p.2.ws) g then
   (i4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v3 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m1 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m2 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g7->ac) :
  (A3 d chkT chkS ls pz c).any f =
   if chkT then (beq (d4 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A3;cases chkT<;>cases chkS<;>cases beq (d4 false c) d<;>cases l5 d c<;>simp
lemma N2 (nw a b:J) (e f d:W J) :
  d4 false (nw::a::b::e5 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma y8 (nw a:J) (e f d:W J) :
  d4 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma Zt (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (G9 l e (shiftRight e 4) pz j ws a b k (b4 f) m n (q6 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G9 i9 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d4 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n2 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws<;>simp[i,g,m2]
lemma aA (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (H2 g m e (shiftRight e 4) pz k ws a b l (b4 f) n o (q6 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H2 j0 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d4 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n3 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 g (lor a.tt b.tt) ws<;>simp[j,i,m2]
lemma O2 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   H3 i l d (shiftRight d 4) ls pz f ws (q6 m) g n =
    (i4 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt)))
    (q6 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k5,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Zt i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using aA i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold H3
  change Bool.rec (motive:=fun _=>ac) (H3 i l d (shiftRight d 4) ls pz f ws (q6 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Ex (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 r) i n =
    (i4 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E0 h o d (shiftRight d 4) e sz pz l ws g a b j (b4 f) i k (q6 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i3 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E0 i9 j0 k4 e5
  simp only[f3,g3,A0,k6,X3,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i3 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n3 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold P2
  change Bool.rec (motive:=fun _=>ac) (P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            E0 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            E0 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt)))
     (q6 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k5,e7,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Y4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   B4 i l e j ls pz d k ws o g=true ->
    (v3 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (B4 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[v3,aq,af];rcases h with h1 | h2
  . left;unfold D9;simp only[Z9,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A4 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t0 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A0,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m1,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d4 false g) (d4 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d4 false g) (d4 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b4 (a::g)=lor (b4 g) a.s0:=by
     change a.s0|||b4 g=b4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev F9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev L8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev L7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev Q5 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev Q6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (L7 ls doAnd doOr a pre rest [] pre1 pre0) (L8 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev Q7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma O5 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  z8 ls p u (f4 ws)=true ->
   (i4 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z8;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   F9 p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e9,e9,f3,f3,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L8 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A0] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L7 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X9 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I8 ls u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I7 ls p u a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (X9 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   Q5 p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   Q6 ls p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g3] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   Q7 ls p u (f4 g) d (c4 d) (b4 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g3] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g3] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma N7 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i4 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   z8 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z8;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   F9 q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L8 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I8 ls w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o5 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q5 q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q6 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q7 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g3]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i4,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma N9 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fAnd a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fOr a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  w4 ls n o (f5 ck ws)=z8 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=F9 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,F9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=L8 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,L8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=L7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,L7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=I8 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,I8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=I7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,I7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=Q5 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q5];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=Q6 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q6];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=Q7 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,Q7];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold w4 z8;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma A8 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d8) (tt:ℕ) :
  D1 j e d pz h ws a b i f k l g tt =
  o6 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma A9 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d8) (tt:ℕ) :
  D4 i k e d pz h ws a b j f l m g tt =
  o7 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D4 o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma D6 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ) :
  Ab l e d pz h ws a ka b kb j f i k g tt =
  o6 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Ab
 cases ka<;>cases kb
 . exact A8 ..
 . simp[O0,o6,g3]
 . simp[O0,o6,g3]
 . rfl
lemma D8 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ) :
  Af i m e d pz h ws a ka b kb k f j l g tt =
  o7 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Af
 cases ka<;>cases kb
 . exact A9 ..
 . simp[O1,o7,g3]
 . simp[O1,o7,g3]
 . rfl
lemma En (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8) :
  Y0 g h e d ls pz f ws l1 =
  w4 ls (fun a _ b _=>D1 h e d pz f ws a b)
         (fun a _ b _=>D4 g h e d pz f ws a b) l1:=by
 unfold Y0 w4;rfl
lemma W4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d8} {tt:ℕ} :
  o6 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o6 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma W5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d8} {tt:ℕ} :
  o7 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o7 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 4) zc⟩
abbrev z5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c4 pre) (c4 mid)) (c4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (i9 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) (j0 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (Bool.rec (n2 tt ws) (n3 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma bX (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  E6 m j d (shiftRight d 4) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i3 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o7 m j d (shiftRight d 4) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o6 j d (shiftRight d 4) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o6,o7,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold H7 at h1 | unfold I0 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb
     (first | unfold i9 at h1 | unfold j0 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb
     first | unfold B2 at h2 | unfold B3 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j6] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=y7 j (e0 d false a b) a g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y7 j (e0 d true a b) a g i (f5 ck' f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb
     first | unfold B2 at h3 | unfold B3 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j6] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=y7 j (e0 d false a b) b g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y7 j (e0 d true a b) b g i (f5 ck' f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Y6 at h4 | unfold Y9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i9 at h4 | unfold j0 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hc:=(N2 (e0 d false a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(N2 (e0 d true a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o6 j d (shiftRight d 4) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o7 m j d (shiftRight d 4) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   w4 ls fA fO (f5 ck' ws)=true ->
    (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[N9 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l8 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at z
  exact O5 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j1,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j1,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E6
 cases n:beq (b4 ws) j
 . rw[u5];dsimp only;rw[Fe]
   cases ws.filter (fun w=>!m6 (xor j (0|||(0&&&f6 ws)|||e4 ws)) w) with
   | nil =>
    rw[P5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,D8];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D6] at h;exact h) | (rw[A8] at h;exact W4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[A9] at h;exact W5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D6] at h;exact h) | (rw[A8] at h;exact W4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[A9] at h;exact W5 h))
     | cons u3 tl3 =>
      rw[En];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A8] at h;exact W4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A9] at h;exact W5 h)
 . rw[P5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma bW (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  I5 l j e (shiftRight e 4) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i4 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I5
 cases beq (b4 ws) j
 . intro x
   rw[N9 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G6 j e (shiftRight e 4) pz k ws a b y p g i (f5 (fun _=>false) (l8 f)) tt)
    (fun a b y p _ _ g i f tt=>G8 l j e (shiftRight e 4) pz k ws a b y p g i (f5 (fun _=>false) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at x
   refine O5 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G6,G8] at h;simp only[j1] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j6] at hb m;rw[e9] at m
    (first | unfold i9 at h | unfold j0 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6,aq,bc,m1,m2,af,bq]
    first
    | (have hd:=M8 j (e0 e false a b) g i (f5 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=M8 j (e0 e true a b) g i (f5 (fun _=>false) f);simp only[e0,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[Q0];unfold Z6;refine O5 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e9,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j6] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j6] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold i9 at h1 | unfold j0 at h1);simp only[k6,j1] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
      first
      | (have hd:=N5 j (e0 e false a b) g i (f4 f);simp only[e0,ae,↓reduceIte,j1] at hd;rw[hd] at n)
      | (have hd:=N5 j (e0 e true a b) g i (f4 f);simp only[e0,↓reduceIte,j1] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,j1] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(y8 (e0 e false a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y8 (e0 e true a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,j1] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(y8 (e0 e false a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y8 (e0 e true a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma bY (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  I6 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i4 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z5 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c4 i) (c4 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z5,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb;rw[f3,f3] at h1;(first | unfold i9 at h1 | unfold j0 at h1);simp only[k6,j1] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold i9 at h2 | unfold j0 at h2);simp only[k6,j1] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold i9 at h3 | unfold j0 at h3);simp only[k6,j1] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold i9 at h4 | unfold j0 at h4);simp only[k6,j1] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I6
 exact O5 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z5,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z5,f3,↓reduceIte] using h))
lemma bK (f i m g e k2:ℕ) (p:ac×g7) :
  k8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u8 i p.2.ws||(u9 f g e (succ (succ k2)) p).any
    (fun q=>k8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold k8 u9;simp only[s,ae,↓reduceIte,aj,an,N8];unfold P6;simp only[e9,P9,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ex f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k8 u9;simp only[s,↓reduceIte,ai,ao,N8];unfold Q1;simp only[e9,P9,Q0,Fd,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g6 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g6 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g6 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g6 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g6 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact bY f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g6 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact bX f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g6 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact bW f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g6 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g6 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Y4 f g e (d4 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Yq (f d g i e k2:ℕ) (ps:W (ac×g7))
  (k:ps.all (fun p=>!u8 d p.2.ws)=true)
  (j:(ps.flatMap (u9 f i e (succ (succ k2)))).all
   (fun q=>!k8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u8 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=bK f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u9 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Eg (g d f h e k2:ℕ) (rs:W g7)
  (j:rs.all (fun s=>!u8 d s.ws)=true)
  (i:(rs.flatMap (fun s=>u9 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!k8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!k8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Yq g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x0 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (d4 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def I2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,c8 x l<=1/\(c8 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q8 pairs w.tt
 hhi:w.hi=q7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n6 lanes.length^^^w.c
lemma n1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d9 M e d w) :
  I2 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p0];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 i g;refine ⟨h1,fun he=>(u0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma cM {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cI]
 . rw[ha.hhi,hb.hhi,cG]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t8 ha.hb.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9,uP (h2 he).1,vP (h2 he).2,cm]
lemma cS {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cQ]
 . rw[ha.hhi,hb.hhi,cO]
 . refine ⟨t8 ha.ha.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,y9 (by rw[bn,cm])]
   . rw[vP h,y9 (by rw[bn,cm])]
lemma cN {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,cJ (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,cH (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,r7,r6]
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
lemma bB {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=c8 pz l)
  (v:∀ l < e.length,c8 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d9 M o e w->∀ l < e.length,¬(c8 w.a l=1/\c8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Fc (X6 _) (n1 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Fc (X6 _) (n1 hb).1;have x:a.c < 32^e.length:=(n1 ha).1;have hbc_lt:b.c < 32^e.length:=(n1 hb).1
 have j:=W6 e.length pz (a.c&&&b.c) m (t8 x) (fun l hl=>by
  rw[u4];have:=v l hl;have:=((n1 ha).2 l hl).1;have:=((n1 hb).2 l hl).1;have:=(P8 (by omega:c8 a.c l<=1) (by omega:c8 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i6]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=r5 (t8 ha.ha.1) (t8 hb.ha.1);have k:zc < 32^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (t8 ha.hb.1)
   have f:∀ l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aS h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=r5 (t8 ha.hb.1) (t8 hb.hb.1);have k:zc < 32^e.length:=r5 (t8 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aZ h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Yt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c8 (a.c&&&b.c) l<=c8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u4,p0]
 . exact Zi h1 h2 h3 h4
 . exact Zu h1 h2 h3 h4
lemma cC (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cL (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E1 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bT (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D0 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d9 M e i w)
  (h:i8 (e8 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  d4 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yj (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (cC M e[r].1 e[r].2) (cL M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m7 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m7 (k w hw)] at j;simp[hr] at j
lemma X0 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d9 M d f w)
  (h:i8 (e8 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yk (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E1 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n0 (i w hw)] at g;simp[hr] at g
lemma B0 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 false ws=2^d.length - 1:=by
 have f:=o4 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E1 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n0 (l w hw)] at i;simp[hr] at i
lemma W1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i8 (e8 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E1 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases E1 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases bT M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ei {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[H4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n0 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v8 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Zy,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v8 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w9 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[v8 (h w hw)] at n;simp[hr] at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
lemma W7 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:i8 (e8 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o4 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B0 hp m j h (Nat.le_refl _) (by omega);refine Ei ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m0,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n0 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    W1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ei ws j R S hR hS n q
lemma Zz {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d4 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (d4 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o4 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B0 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m0,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n0 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n0 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n0 e];simp[hi]
 . right;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v8 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v8 e];simp[hi]
lemma Ew {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A5 (2^d.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o4 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B0 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m0,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n0 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i6,i6,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n0 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n0 f];simp[hi,p,o]
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v8 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v8 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v8 e,v8 f];simp[hi]
    . rw[v8 e,n0 f];simp[hi]
    . rw[n0 e,v8 f];simp[hi]
    . rw[n0 e,n0 f];simp[hi]
 unfold A5;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma X1 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i8 (e8 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v0 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=N4 j h;simp[v0,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e8,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v0,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v0,e9,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[v0,e9,af,beq_eq,i6];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=N4 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v0,e9,hx,t]
lemma Er {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i8 (e8 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x9 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=X1 xd h h1
   cases ws with
   | nil=>simp[v0] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x9,v0] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v0,e9,af,beq_eq] at zw;simp only[x9,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v0] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o4 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 h8,
      za.toNat+o.toNat<=nb.toNat /\
      q4 (e8 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q4 (e8 M) (g2 M) o s1 z2 h8/\h8={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,h8,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,h8,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,h8,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e8,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e8,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x9,e9,af,beq_eq,i0,i6];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- Nat.xor_assoc] using this.symm
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x9,e9,af,beq_eq,i0,i6]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c8 w.c l).sum
lemma Za {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n1 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c8 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m9 (e8 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c8 pz l+lb_l+g8 ws l=16+u+k
lemma Zl {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q5 d e k nu2 pz ws) (hle:f<=nu2) :
  q5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q5 avM_fn d k nu pz ws)
  (z0:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[t9 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dy f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ev r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (O9 g (by omega) z)
 have hfc:=Za z2 y hl;omega
lemma Yw {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:g7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o2,i6,bk] using hc
lemma Yx {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:g7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact Yw l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o2,i6,bk] using hc
lemma aE {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:g7),
   c ∈ D9 i j g f sz ls pz ws a (lor d (d4 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v3 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v3,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v3,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o2,e7,i6,bk] using hc
lemma Ff {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Yi {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q5 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=c8 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q5 y e k nu pz' xb /\
  (z0 < 32^e.length/\∀ l < e.length,c8 z0 l<=30 /\
   c8 z0 l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l):=by
 have g:=n1 j;have h:=n1 n;have zn:a.c&&&b.c < 32^e.length:=t8 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (t8 j.hb.1)
  . exact r5 (t8 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c8 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u4,p0]
  . exact aL h1 h2 h3 h4
  . exact aR h1 h2 h3 h4
 have zg:∀ l < e.length,c8 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u4];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (P8 h1 h2).1
 have zm:=W6 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l9 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Yt j n m
 have d:∀ l < e.length,c8 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=c8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c8 ((pz+(a.c&&&b.c)) - nw.c) l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c8 (a.c&&&b.c) l<=c8 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m9 (e8 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+c8 b.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c8 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c8 a.c l=0/\c8 b.c l=0
  . rcases El av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Eh zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ej zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
  . have zs:c8 a.c l=1\/c8 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u0 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
     . rcases (u0 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bn,cm];exact f a q
         . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aK zz zy).2 zs;rw[u4] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l9 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c8 a.c l+c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Yn {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q5 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=c8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q5 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,c8 z l<=30/\c8 z l=c8 pz l - c8 a.c l):=by
 have g:=n1 zd
 have e:=l9 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m9 (e8 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c8 (pz - a.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c8 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c8 a.c l=0
  . rcases Em (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Eh t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Ek t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c8 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,H1 (y _ zb)];rcases (u0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l9 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma W8 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v3 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v3,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold D9 at h1
    cases hp':A4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t0 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m1,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Z9,g3,A0,k6,m3]
    have p:beq (lor (d4 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m0,m7 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d4 false f) (d4 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d4 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i6,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i6,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d4 false ws|||a.s1=((d4 false f|||d4 false m)|||a.a0)|||a.s0:=by
         rw[y,z3,Y2,o2,<- aQ o];apply aw;intro j;simp only[au,e7]
         cases (d4 false f).testBit j<;>cases (d4 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=lor (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma M9 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=c8 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,c8 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,c8 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l9 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=c8 (pz - δ) l :=
  (t9 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=l9 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=c8 (pz - δ - c) l :=
  (t9 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=l9 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t9 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Eo {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,c8 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,c8 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,c8 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,c8 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,c8 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i6,i0,p0,u4];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma P7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d9 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,c8 w.nc l<=1:=by
 have hc:=n1 hw;have h1:n6 d.length < 32^d.length:=X6 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H6,G3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c8 w.c l<;>decide
lemma Ed {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i6,i0,r3,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i6,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aI {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aJ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma O4 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma N3 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 false (e0 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m0]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 false (e0 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m0,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aI ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,O4 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr]
lemma Yd (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,Y8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma C9 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m6 ((2^e.length - 1)^^^e4 ws) w=false) :
  l5 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=O4 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(e4 ws).testBit r=false->(e4 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=true:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Yd] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=false:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aJ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (O4 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (O4 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m6 (o^^^e4 g) w=false:=by
  unfold m6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e4 ws) f) 0=false->beq (land (o^^^e4 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=false:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H4]
 have zf:g.all (m6 (o^^^e4 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D3 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Dz {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zk {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Dz g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Dz g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zj {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma aO {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=c8 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E6 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (e0 e m a b::a::e5 g i d)=true \/
    l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,c8 a.c l<=1:=⟨(n1 q).1,fun l hl=>((n1 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,c8 b.c l<=1:=⟨(n1 p).1,fun l hl=>((n1 p).2 l hl).1⟩;have hδ_and:=Eo ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (P7 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (P7 q);have hδ_or:=Eo ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (P7 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (P7 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i3 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases u:i3 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n3 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨u,?_⟩;simp only[o6,o7,ae,↓reduceIte];apply g0 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb
     first | unfold H7 | unfold I0
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zx;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) a g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y7 k (e0 e true a b) a g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zv;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) b g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y7 k (e0 e true a b) b g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(N2 (e0 e false a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ed false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(N2 (e0 e true a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Ed true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (e0 e m a b::a::e5 g i d)=true \/
     l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i4 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   w4 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[N9 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
  exact N7 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j1,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j1,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E6 M k e (shiftRight e 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold E6
 cases zb:beq (b4 ws) k
 . rw[u5];simp only[Nat.zero_or,Nat.zero_and,r3];rw[Fe]
   cases hf:ws.filter (fun w=>!m6 (k^^^e4 ws) w) with
   | nil =>
    rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D8];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (e0 e m a b::a::e5 g i d)=true \/
        l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m6 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=D3 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m6 (k^^^e4 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[C9 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[C9 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D6,A8];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D8,A9];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Zk ze o (fun w=>!m6 (k^^^e4 ws) w) hf xh;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D6,A8];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D8,A9];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Zj ze o (fun w=>!m6 (k^^^e4 ws) w) hf;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[En];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A9];exact id) v
 . rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma aM {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i4 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I5 M (2^n.length - 1) guard (shiftRight guard 4) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I5
 cases z1:beq (b4 ws) l
 . rw[N9 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G6 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G8 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
   refine N7 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G6 | unfold G8
    simp only[j1];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;apply g0 g;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=M8 l (e0 guard false a b) i j (f5 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=M8 l (e0 guard true a b) i j (f5 (fun _=>false) f);simp only[e0,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[Q0];unfold Z6;refine N7 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=N5 l (e0 guard false a b) i j (f4 f);simp only[e0,ae,↓reduceIte,j1] at hd;rw[<- hd] at p)
      | (have hd:=N5 l (e0 guard true a b) i j (f4 f);simp only[e0,↓reduceIte,j1] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 guard false a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y8 (e0 guard true a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 guard false a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y8 (e0 guard true a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn)
lemma aP (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I6 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c4 j) (c4 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z5 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i3 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases f:i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n3 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨f,?_⟩;simp only[z5,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold I6
 exact N7 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z5,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z5,f3,↓reduceIte] using hd⟩)
lemma aH {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=c8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u8 target st0.ws||(u9 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w6];exact ble_eq.mpr t
 cases nb
 . unfold k8 u9;simp only[ae,↓reduceIte,aj,an,N8];unfold P6;simp only[g3,A0,P9,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[w6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ex M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k8 u9;simp only[↓reduceIte,ai,ao,N8];unfold Q1;simp only[g3,A0,P9,Q0,Fd,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w6] at s
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at i;cases i
           have x:succ (g6 st0.ws) < succ (k+2):=by rw[w6];omega
           rcases d with hb | hu
           . left;exact aP M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact aO (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact aM (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact W8 (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma bE {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d9 M n f w)
  (xx:q5 xh f (k+3) nb.toNat pz ws)
  (ue:n4 (e8 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:g7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d4 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i4 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i4 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v3 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q5 xh f (k+2) nb'.toNat c.pz c.ws /\
    n4 (e8 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n9 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=N4 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,16<=c8 pz l :=
   (t9 f.length pz xx.1).mp (D2 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i8 (e8 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A3 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A3;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=W7 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B0 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n9 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n4 (e8 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q5 xh f (k+2) nu_out c.pz c.ws /\
        n4 (e8 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n9 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t0 M z ws=true :=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i3 ls a.tt b.tt z=true:=cK ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n6 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact cM zg xc
      . subst zw;exact cS zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Yi (nw:=nw) e zg xc zw rfl hz' ze (Zl xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q5 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D2 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[t9 f.length zd zn];intro l hl;have yq:=(t9 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c8 zi l<=c8 zd l:=by
       rw[zq];have zt:=n1 zg;have xq:=n1 xc
       have uu:∀ j < f.length,15<=c8 zd j:=by
        intro j hj;have hq:c8 zd j+c8 nw.c j=c8 pz j+c8 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n1 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l9 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l9 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,z3,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold k4
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i6,<- zw] using un
      have hfr':(if e then n3 M z ws else n2 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ym uq
       . exact Yv uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=bB vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e7 d nw|||d4 d r:=by
       rw[zz,i6,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>4=n6 f.length:=Zm f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i6,r3] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||d4 d r) z0=true:=by simpa[beq_eq,o2] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) z0||beq (lor (d4 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Zz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Yx l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<- xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:d4 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact X0 hp yb uz
         | true=>simp at hnb0
       . exact B0 hp yf yb uz va (beq_eq.mp xz)
      have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Yp zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d4 false m=z0:=fun m _ u zh =>
       X0 hp u (zh ▸ n9 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n9 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t0 M z ws=true :=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A4 ls a.tt z=true:=bV ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact cN (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Yn (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=D2 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[t9 f.length (pz - a.c) zn];intro l hl;have yq:=(t9 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n1 zg
        have ub:=l9 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 false m=z0:=X0 hp u (zh ▸ xs)
     have zz:lor (lor 0 (d4 false l0)) (d4 false t)=d4 false r:=by
      simp[r,z3]
     have vk:⟨z,zi,m⟩ ∈ D9 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r t:=by
      unfold D9;have hpor':A4 ls a.tt (xor M a.tt)=true:=by simpa[r3,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t0 M (xor M a.tt) ws=true:=by simpa[r3,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d4 false l0)) (d4 false t)) a.a0 =
        e7 false nw|||d4 false r:=by
       rw[zz,i6,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||d4 false r) z0=true:=by simpa[beq_eq,o2] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||d4 false r) a.s0) z0=true:=by
         rw[beq_eq,i6,<- yi,o2,o2];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(d4 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(d4 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (d4 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v3 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v3 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aE l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Eu {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   q5 avM_fn lanes k nb.toNat pz ws ->
   n4 (e8 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=N4 e d
  cases nb<;>simp[k8,w3,Fk,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k8 w3;simp only[ae,↓reduceIte];exact X1 e (n9 d) f
   . unfold k8 w3;simp only[↓reduceIte];exact X1 e (n9 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k8 w3;simp only[ae,↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
    . unfold k8 w3;simp only[↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=c8 pz l :=
     (t9 lanes.length pz j.1).mp (D2 t e m j (n9 d) f)
    apply aH (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*x6 tt rest
def x7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*x7 tt rest
lemma Zd (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e)/32 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Ze (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e)/32 =
       x7 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma H9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=31) :
  f7 ws < 32^d.length /\
  ∀ l < d.length,c8 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,P4],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n1 k
  have j:=W6 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c8 (w.c+f7 e) l=c8 w.c l+g8 e l /\
   c8 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i7:ℕ:=36
def c9:ℕ:=68719476735
def g4:ℕ:=9938394685
lemma bU:c9=2^i7 - 1:=by decide +kernel
lemma z4 (r:ℕ):c9.testBit r=decide (r < i7):=by
 rw[bU,ax]
def Fq:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dI (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y0:W (W ac):=Fq.map dI
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Dg (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (Dg M)
def E4 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q8 e w.tt)&&beq w.hi (q7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x6 w.tt d)&&beq w.b (x7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n6 d.length) w.c)
def F8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q8 e w
 let hi:=q7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x6 w d
 let b:=x7 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u6:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u6 xs d else u6 xs (x::d)
lemma P3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:E4 M e d w=true):d9 M e d w:=by
 unfold E4 at h;simp only[ah,cj,beq_eq,i0,i6,r3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zd w.tt d
 . rw[hb];exact Ze w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w8 (J.map fun w=>w.getD i false)
lemma aV (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v9 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Z0,aV]
lemma Z5 {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Z4 {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma aX {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma aW {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fi (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Aa {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v9,v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[aX (by rw[hl _ (Z5 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Z4 (cy h)]
lemma bG {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v9,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Z5 h)];exact hi)
 . rw[Z4 (cy h)];rfl
lemma cB {J:W (W ac)} (hN:J.length=i7) (i r:ℕ) (hr:i7<=r) :
  (g5 J i).testBit r=false:=by
 rw[v9,Z4 (by omega)];rfl
lemma Fo {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=false):x&&&c9=x:=by
 apply aw;intro r;rw[ar,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
lemma Fr {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=false):x|||c9=c9:=by
 apply aw;intro r;rw[au,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
def Ac (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x8 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i7<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=aW (w:=J.getD r []) (g:=g);rw[hl _ (Z5 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ft:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w5 (gs:W Gate):ℕ:=(gs.filter fun g=>Ft g.op).length
lemma Yg (C:Circuit):w5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma bI {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i7) (av:ad ℕ) (d:∀ i,j9 c9 av (g5 J i))
  (g:Gate) (hg:Ac g) :
  ∃ z,(j9 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c9 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c9 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=cB hN;have m:∀ r,i7<=r->c9.testBit r=false:=fun r hr=>by rw[z4];simp;omega
 have hmk':∀ r,r < i7->c9.testBit r=true:=fun r hr=>by rw[z4];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fo (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fo (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fr (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fr (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I3 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma bM (gs:W Gate) :
  ∀ J,I3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[I3]
 | cons g gs ih=>intro J;show I3 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma bN (gs:W Gate) (hg:∀ g ∈ gs,Ac g)
  (m:g4≠0) (l:g4≠c9) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i7 ->
   (∀ i,j9 c9 av (g5 J i))->∀ o,g5 (I3 gs J) o=g4 ->
   k7 (e8 c9) (g2 c9) g4 gs.length (w5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=bI hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i7:=by simp[hN]
  have e:w5 gs<=w5 (g::gs):=by
   unfold w5;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c9 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Aa hl g hi];exact d i
    exact inl (B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w5 (g::gs)=w5 gs+1:=by
     unfold w5;rw[List.filter_cons,ite_eq_left (by simp[Ft,j])];simp
    have h:w5 (g::gs) - 1=w5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cT:y0.length=i7:=by decide +kernel
lemma Fs:∀ w ∈ y0,w.length=12:=by decide +kernel
lemma G7:g4≠0/\g4≠c9/\g4&&&c9=g4:=by decide +kernel
lemma cF:(List.range 12).all (fun i =>
 let x:=g5 y0 i
 beq x 0||beq x c9||(a3.map (fun u=>land u c9)).contains x)=true:=by decide +kernel
lemma cE:w8 (Fq.map (fun p=>(9938394685:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def O8 (i j w:Nat):Nat:=M7 (Nat.pow 2 i) fun pi=>M7 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q22 (i j w:Nat):O8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold O8;rw[Ah,Ah,Q4,Q4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zq (i j w k:Nat) :
  (O8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q22]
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
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>O8 i j (m8 xs w)
def Y3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Y3 xs)
lemma G5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m8 xs w).testBit k=w.testBit (Y3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Zq i j _ k).trans (ih _)
lemma Zo (xs:W (Nat×Nat)):Function.Injective (m8 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Y3 xs).surjective k;simpa only[G5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zn (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a&&&b)=m8 xs a&&&m8 xs b:=by
 apply aw;intro j;simp only[G5,ar]
lemma Zw (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a|||b)=m8 xs a|||m8 xs b:=by
 apply aw;intro j;simp only[G5,au]
lemma Zp (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a^^^b)=m8 xs a^^^m8 xs b:=by
 apply aw;intro j;simp only[G5,ay]
lemma Zf (xs:W (Nat×Nat)):m8 xs 0=0:=by
 apply aw;intro j;simp[G5]
lemma Yr (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e8 m) (g2 m) g k nu s ->
  k7 (e8 (m8 xs m)) (g2 (m8 xs m))
   (m8 xs g) k nu (s.image (m8 xs)):=by
 let f:=m8 xs;have fi:Function.Injective f:=Zo xs;have z0:f 0=0:=Zf xs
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
      . exact bh.mpr (inl (Zn xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Zw xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zp xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l7 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (l7 M A)
def z9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z9 xs (am/2) else z9 xs (am/2)
def B (am:ℕ):W ℕ:=z9 a3 am
lemma Zh {M k:ℕ} (h:c5 M k):V M a3 k:=h
lemma Es {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma bQ {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l7 M A ⊆ l7 M A':=by
 intro x hx;simp only[l7,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ec {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (D5 hb (bQ h))
lemma Yy {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Ec (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma O7 (L:W ℕ):∀ (am a:ℕ),a ∈ z9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z9] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Yh (am:ℕ) {M k:ℕ} (h:c5 M k):V M (B am) k :=
 Ec (fun a ha=>O7 a3 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma W0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma aG (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l7,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t1 M d (List.range i7)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u6 raw []).map (F8 e f)
def x5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (E4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a7 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma a9 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:a7 M g h K f=true) :
  d6 M d e i g h K f=true:=by
 unfold d6;unfold j2 at hb;unfold a7 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma aB (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x5 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t1 M d (List.range i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fh:∀ (xs d:W ℕ) (y:ℕ),y ∈ u6 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u6]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[u6,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u6,ite_eq_right hc,ih,aN,aN];tauto
lemma aC:∀ (xs d:W ℕ),d.Nodup->(u6 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[u6,ite_eq_left hc];exact ih d h
  . rw[u6,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma dH (d e:W (ℕ×ℕ)) (w:ℕ):(F8 d e w).tt=w:=rfl
lemma bJ (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (F8 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,dH]
lemma Fl (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l6 M d e A).map J.tt =
   u6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 bJ _ _ _
lemma bH {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E4 M d e (F8 d e y)=true:=by
 unfold E4 F8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fj {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ l6 M d e A) :
  ∃ x ∈ A,w=F8 (t1 M d (List.range i7)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[l6,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fh _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Y1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=true) :
  x5 M d f j g i K e (l6 M d e A) A=true:=by
 rw[aB,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fl];exact aC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fj hw;exact bH (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l6 M d e A).map J.tt).contains (land x M))=true
   rw[Fl]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fh _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fj hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=bS ha hl
lemma Zg {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Yb {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (D5 (O9 (Ea (n9 d)) f (le_refl 1)) hS)
lemma Fg {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x5 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t1 M d (List.range i7)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  P3 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n9 hpor'
 have zt:l.length<=K+1:=by
  have:=o4 htr';rw[bR za,cb] at this;omega
 have xn:=N6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H9 j (by omega)
 have zb:=l9 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q5 (fun M'=>l7 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact D2 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D0 v j htr';rw[hl,z7] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x0 zv m o K l=true:=by
  unfold x0;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D0 v j htr'
    . simp only[ai];exact B0 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact W7 v za j htr' t h
    . rfl
 have zw:I4 M zu l=true:=by
  simp only[I4,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Ys {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x5 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:x0 zn o j K f=true ->
   !k8 M d ze zn o K true 0 (sub j (f7 f)) f=true) :
  U M A K A:=by
 unfold x5 at zt
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t1 M d (List.range i7)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g4&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xc,?_⟩
  . rw[zb];intro he;simp[he] at xk
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xo x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xf:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xn:=xo u z1;rw[zf] at xn;exact decide_eq_true xn
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>P3 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l7,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=n9 hpor'
 have zu:f.length<=K+1:=by
  have:=o4 htr';rw[bR g,cb] at this;omega
 have xh:=N6 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=H9 m (by omega)
 have zc:=l9 e.length (l4 K e) (f7 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q5 (fun M'=>l7 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l7 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f7 f)&&&o=o:=by
  rw[zj];exact D2 (avM_fn:=fun M'=>l7 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D0 r m htr';rw[hl,z7] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i7
      . by_cases za:M.testBit b=true
        . have xw:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:x0 zn o j K f=true:=by
  unfold x0;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact D0 r m htr'
    . simp only[ai];exact B0 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact W7 r g m htr' z h
    . rfl
 have h1:=Eu (avM_fn:=fun M'=>l7 M' A) xm xl r v K true 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k8 M d ze zn o K true 0 (j - f7 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma x4 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (l6 M d e A)),l6 M d e A⟩]:W g7).all
   (fun s=>!k8 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Ys (Y1 k) hL (fun _=>by simpa using i)
lemma Yu {K m:ℕ}
  (d:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (h:U c9 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n4 (e8 c9) (g2 c9) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp d x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g4&&&c9=g4:=G7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Yy h h'
lemma b7 (am:ℕ) {M k:ℕ} (h:c5 M k):V M (B am) k:=Yh am h
lemma b6 {M k:ℕ} (h:c5 M k):V M a3 k:=h
lemma d5 {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma c7 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=aG w hA h1 h2
lemma c6 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Zg e h
lemma t5 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Yb d h
lemma j8 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=W0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def Q2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Q2 M A<->x ∈ l7 M A:=by
 simp only[Q2,l7,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m8 xs M) M'&&beq (m8 xs (land g4 M)) (land g4 M')&&(Q2 M A).all (fun x=>(Q2 M' A').contains (m8 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Yr xs M (g4&&&M) k 1 (l7 M A) hb;rw[hM,hT] at hb';apply h;apply D5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Dx.mp (e x (Dx.mpr hx))
lemma X8:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z9
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (O7 xs (m/2) x e),X8 xs (m/2) d.2⟩
  . exact X8 xs (m/2) d.2
def h7 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c9) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma i1 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (z1:a3.Nodup)
  (d:h7 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c9 (B m) K (B m):=by
 unfold h7 at d;simp only[ah,cj,beq_eq,ble_eq,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&c9=g4:=G7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp p x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l7,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n9 k
 have g:∀ t ∈ (B m).toFinset,j9 M_sub (l7 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Dy j z0 z zs 1 (B m).toFinset (l7 M_sub (B m)) y g;have q:(B m).Nodup:=X8 a3 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=true)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=true)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (O9 z2 e (le_refl 1))
def D7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W g7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (d4 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W g7)
       (Bool.rec (motive:=fun _=>W g7) []
        (D7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W g7) []
       (M7 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W g7) []
         (M7 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W g7) []
           (D7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=D7 h e K g M d (E5 true d) 0 f 0 []
lemma bF (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma bO {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma W2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=false:=by
 rw[m0];simp only[List.any_eq_false];intro w hw;have h1:=bO (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Eb {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d9 M d f w) (h:d4 false ws=2^d.length - 1) :
  d4 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m0,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m0,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[W2 g r i,ax];simp[hr]
lemma Dv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:d4 true (l1++l2)=2^d.length - 1) :
  lor (d4 true l1) (d4 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m0,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw[m0,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[W2 h r j,W2 g r j,ax];simp[hr]
lemma Zc {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W J} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=N6 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H9 n (by omega);have j:=H9 m (by simp at t;omega)
 have i:=l9 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l9 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t9 d.length _ i.1] at hg;rw[t9 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dw {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   I4 M zb (d.reverse++l2)=true ->
   x0 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:g7) ∈
    D7 (2^e.length - 1) (f8 lanes.length) K zb M ws (E5 true ws)
     d.length (l4 K lanes - f7 d.reverse) (d4 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x0 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb o hnc
  unfold D7
  have zi:(!d.isEmpty&&beq (d4 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d4 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:g7) ∈
   Bool.rec (motive:=fun _=>W g7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d4 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x0 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:d4 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb zm hnc
  rw[bD true (w::ws)];unfold D7;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true d.reverse) (d4 true ws)=2^e.length - 1 :=
    Dv hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e lanes x:=fun x hx=>by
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
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,bF];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Zc zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d4 true d.reverse) w.s1=d4 true (w::d).reverse:=by
    rw[be,z3];change (d4 true d.reverse)|||w.s1=(d4 true d.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::d).reverse) (d4 true ws)=2^e.length - 1:=by
    apply Dv hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Ah,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Zx {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x5 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(u7 zf k g K zr M m).all
   (fun s=>!k8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x5 at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t1 M e (List.range i7)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Y5 M e (List.range i7)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>P3 (zd w hw);apply Fg zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:g7) ∈ u7 zf k g K zr M m:=by
  unfold u7;rw[zi,r,t]
  have h1:=Dw xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,d4] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n9 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o4 htr';rw[bR zj,cb] at this;omega
 have x1:=N6 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H9 zg (by omega)
 have y:=l9 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q5 (fun M'=>l7 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l7 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Eu (avM_fn:=fun M'=>l7 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !k8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u7 j f h K k M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Zx (Y1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 W0 (c0 k hL i)
lemma m5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d6 M d g j f h K e=true)
  (hL:∀ p ∈ e,c5 p.1 (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e a3)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  c5 M K :=
 Es (d7 k (fun p hp=>Zh (hL p hp)) i)
abbrev w7 (cell target ngoal m60 guard k:ℕ) (s:g7):ac :=
 !k8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Fu (cell target ngoal m60 guard k:ℕ) (q:ac×g7):ac :=
 !k8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u7 M60 GD BI K req M (l6 M T L A)).all (w7 M T NG M60 GD K)
lemma bA {K u t:ℕ} {masks:W ℕ}
  (z1:d6 c9 g4 t u 0 0 K []=true)
  (v:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (z0:(u7 u 0 0 K [] c9 (l6 c9 g4 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c9 (B m) K (B m)) :
  c5 c9 K:=by
 have d:=Y1 (A:=a3) z1;have z:=d;unfold x5 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t1 c9 g4 (List.range i7)
 have k:∀ w ∈ l6 c9 g4 [] a3,d9 c9 r [] w :=
  fun w hw=>P3 (g w hw)
 apply Es;apply W0;apply Fg z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l6 c9 g4 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:g7) ∈
   u7 u 0 0 K [] c9 (l6 c9 g4 [] a3):=by
  unfold u7
  have h1:=Dw (lanes:=[]) z2 (fun _ h=>by cases h)
   (l6 c9 g4 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l4] using y)
  rw[q];simpa[f7,d4,f8,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Yu v (every m hm) zs hz hp
lemma vgProper : a3.all (fun x => (Nat.land x c9 == x) && (x != 0) && (x != c9)) = true := by decide +kernel
lemma vgNodup : a3.Nodup := by decide +kernel
lemma vgLt {M k j : ℕ} {A : List ℕ} (hj : j ≤ k) (h : V M A k) : V M A j := fun b => h (O9 b hj (Nat.le_refl 1))

abbrev vgT (M : ℕ) : ℕ := g4 &&& M
abbrev vgN (M : ℕ) : ℕ := M ^^^ vgT M
abbrev vgPairs (M : ℕ) : ℕ := 2 ^ (t1 M (vgT M) (List.range i7)).length - 1
abbrev vgGuard (p : List (ℕ × ℕ)) : ℕ := f8 p.length

theorem vgPack {M a k : ℕ} (p : List (ℕ × ℕ))
    (deps : ∀ l ∈ p, V l.1 (B a) (l.2 - 1))
    (chk : d6 M (vgT M) (vgN M) (vgPairs M) (vgGuard p) (l4 k p) k p = true)
    (ok : a5 M (vgT M) (vgN M) (vgPairs M) (vgGuard p) (l4 k p) k [] p (B a) = true) :
    V M (B a) k := d7 chk deps ok

theorem vgPackExact {M a k : ℕ} (p : List (ℕ × ℕ))
    (deps : ∀ l ∈ p, V l.1 (B a) (l.2 - 1))
    (chk : d6 M (vgT M) (vgN M) (vgPairs M) (vgGuard p) (l4 k p) k p = true)
    (ok : a5 M (vgT M) (vgN M) (vgPairs M) (vgGuard p) (l4 k p) k (B a) p (B a) = true) :
    U M (B a) k (B a) := c0 chk deps ok

def vgSwaps : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | d + 1, n => (n % 64, n / 64 % 64) :: vgSwaps d (n / 4096)

theorem vgIso (m a : ℕ) {m' k : ℕ} {a' : List ℕ} (p : List (ℕ × ℕ))
    (ok : X p m m' (B a) a' = true) (h : V m' a' k) : V m (B a) k := Z ok h

theorem vgIncl (a : ℕ) {m k : ℕ} {a' : List ℕ}
    (ok : (B a).all (fun u => a'.contains u) = true) (h : V m a' k) : V m (B a) k := b5 ok h

theorem vgProject (a : ℕ) {m k : ℕ} {a' : List ℕ}
    (ok : X [] m m (B a) a' = true) (h : V m a' k) : V m (B a) k := Z ok h

lemma psa : V 30072112896 (B 1834) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psb : V 13962052416 (B 874) 5 :=
  Z (xs := (vgSwaps 5 614319722019202450)) (by decide +kernel) psa
lemma psc : V 47256177408 (B 2858) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psd : V 39738149184 (B 2410) 5 :=
  Z (xs := (vgSwaps 6 0x5465c848950b85e8e0)) (by decide +kernel) psc
lemma pse : V 44034165312 (B 2666) 5 :=
  Z (xs := (vgSwaps 9 0x5468868c858978948a84a50b817)) (by decide +kernel) psa
lemma psf : V 48330181440 (B 2922) 7 :=
  vgPack [(13962052416,6),(39738149184,6),(44034165312,6),(47256177408,6)] (I (vgProject 2922 (by decide +kernel) psb) (I (vgProject 2922 (by decide +kernel) psd) (I (vgProject 2922 (by decide +kernel) pse) (I (vgProject 2922 (by decide +kernel) psc) a4)))) rfl (by decide +kernel)
lemma psg : V 30534649600 (B 1846) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psh : V 869216256 (B 3292) 5 :=
  Z (xs := (vgSwaps 12 0x60830948a6cd4ce70e58f40f85189769981d)) (by decide +kernel) psg
lemma psi : V 20724920320 (B 1276) 5 :=
  Z (xs := (vgSwaps 10 0x34830958a40a4ce48f6d869985e81f)) (by decide +kernel) psg
lemma psj : V 56720624896 (B 3386) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psk : V 38177484800 (B 2300) 5 :=
  Z (xs := (vgSwaps 10 0x34830a44b5925138988197da79c8dd)) (by decide +kernel) psj
lemma psl : V 53448478720 (B 3196) 5 :=
  Z (xs := (vgSwaps 9 0x5c848958a3cc44e6d875a85e8e0)) (by decide +kernel) psg
lemma psm : V 54539264000 (B 3260) 5 :=
  Z (xs := (vgSwaps 6 0x34840a44b51369981f)) (by decide +kernel) psj
lemma psn : V 54774411264 (B 3308) 5 :=
  Z (xs := (vgSwaps 12 0x5c888848940958a3cc6cd78e8517137da8e0)) (by decide +kernel) psg
lemma pso : V 55616679936 (B 3316) 5 :=
  Z (xs := (vgSwaps 12 0x60830a78b88d5cd5907115118197da8da75a)) (by decide +kernel) psj
lemma psp : V 55629840384 (B 3320) 5 :=
  Z (xs := (vgSwaps 9 0x60848a78b71351389769981d7dd)) (by decide +kernel) psj
lemma psq : V 55848209664 (B 3370) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psr : V 596520960 (B 2268) 4 :=
  Z (xs := (vgSwaps 8 0x34830a44b5925138988198dd)) (by decide +kernel) psq
lemma pss : V 20719939584 (B 1268) 4 :=
  Z (xs := (vgSwaps 9 0x60830a78b88d5cd5907148198df)) (by decide +kernel) psq
lemma pst : V 53448278016 (B 3192) 4 :=
  Z (xs := (vgSwaps 6 0x60848a78b71489781d)) (by decide +kernel) psq
lemma psv : V 26172555264 (B 1588) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaa : V 56720621568 (B 3384) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
abbrev plaf : List (ℕ × ℕ) := [(869216256,6),(20724920320,6),(38177484800,6),(53448478720,6),(54539264000,6),(54774411264,6),(55616679936,6),(55629840384,6),(596520960,5),(20719939584,5),(53448278016,5),(53700403200,5),(9318400,4),(13312000,4),(18538893312,4),(18543280128,4),(38168309760,4),(38177341440,4),(54526156800,4),(54539059200,4)]
abbrev piaf : List J := (l6 55630049280 1347358720 plaf (B 3324))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcaf : d6 55630049280 1347358720 54282690560 18446744073709551615 0x8421084210842108421084210 0xa5294a52949ce7394a5294a52 8 plaf = true := by decide +kernel
abbrev praf : List g7 := u7 18446744073709551615 0x8421084210842108421084210 0xa5294a52949ce7394a5294a52 8 [] 55630049280 piaf
abbrev pfaf (st : g7) : Bool := !k8 55630049280 1347358720 54282690560 18446744073709551615 0x8421084210842108421084210 8 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh31_0 : (praf.take 12).all pfaf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh31_1 : (praf.drop 12).all pfaf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poaf : praf.all pfaf = true :=
  Xz vgCh31_0 (vgCh31_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaf : V 55630049280 (B 3324) 8 :=
  d7 (A := B 3324) pcaf (I (vgProject 3324 (by decide +kernel) psh) (I (vgProject 3324 (by decide +kernel) psi) (I (vgProject 3324 (by decide +kernel) psk) (I (vgProject 3324 (by decide +kernel) psl) (I (vgProject 3324 (by decide +kernel) psm) (I (vgProject 3324 (by decide +kernel) psn) (I (vgProject 3324 (by decide +kernel) pso) (I (vgProject 3324 (by decide +kernel) psp) (I (vgProject 3324 (by decide +kernel) psr) (I (vgProject 3324 (by decide +kernel) pss) (I (vgProject 3324 (by decide +kernel) pst) (I (vgIso 53700403200 3324 (vgSwaps 5 236510054819379231) (by decide +kernel) psq) (I (vgIso 9318400 3324 (vgSwaps 6 0x3cc6cd490851713897) (by decide +kernel) psv) (I (vgIso 13312000 3324 (vgSwaps 6 0x6cd58f40f851713897) (by decide +kernel) psv) (I (vgIso 18538893312 3324 (vgSwaps 3 16314632286) (by decide +kernel) psv) (I (vgIso 18543280128 3324 (vgSwaps 4 80219527284830) (by decide +kernel) psv) (I (vgIso 38168309760 3324 (vgSwaps 9 0x58c5cd5118988d969979c81d7dd) (by decide +kernel) psaa) (I (vgIso 38177341440 3324 (vgSwaps 7 0x5925138988197da79c8dd) (by decide +kernel) psaa) (I (vgIso 54526156800 3324 (vgSwaps 7 0x5cd5905117596998df81f) (by decide +kernel) psaa) (I (vgIso 54539059200 3324 (vgSwaps 3 21800523807) (by decide +kernel) psaa) a4)))))))))))))))))))) poaf
lemma psag : V 55629840435 (B 3321) 8 :=
  Z (xs := (vgSwaps 4 52790537765957)) (by decide +kernel) psaf
lemma psah : V 3728256 (B 910) 5 :=
  Z (xs := (vgSwaps 8 0x8078883488493c938a513593)) (by decide +kernel) psa
lemma psai : V 12249984 (B 2958) 6 :=
  vgPack [(3728256,6)] (I (vgProject 2958 (by decide +kernel) psah) a4) rfl (by decide +kernel)
lemma psaj : V 45108169344 (B 2730) 5 :=
  Z (xs := (vgSwaps 3 8712697887)) (by decide +kernel) psc
lemma psak : V 49404185472 (B 2986) 6 :=
  vgPack [(45108169344,6),(47256177408,6)] (I (vgProject 2986 (by decide +kernel) psaj) (I (vgProject 2986 (by decide +kernel) psc) a4)) rfl (by decide +kernel)
lemma psal : V 47256357632 (B 2862) 6 :=
  vgPack [(47256177408,6)] (I (vgProject 2862 (by decide +kernel) psc) a4) rfl (by decide +kernel)
lemma psam : V 10119552 (B 2446) 5 :=
  Z (xs := (vgSwaps 9 0x80788834844938a84b5135935d5)) (by decide +kernel) psa
lemma psao : V 40812308864 (B 2478) 6 :=
  vgPack [(10119552,6),(40812306432,5)] (I (vgProject 2478 (by decide +kernel) psam) (I (vgIso 40812306432 2478 (vgSwaps 7 0x34838a44b51359381f89f) (by decide +kernel) psq) a4)) rfl (by decide +kernel)
lemma psap : V 15036112896 (B 940) 5 :=
  Z (xs := (vgSwaps 7 0x3483c938a51359381f89f)) (by decide +kernel) psa
lemma psaq : V 45108338688 (B 2732) 5 :=
  Z (xs := (vgSwaps 5 236505588053391391)) (by decide +kernel) psc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psar : V 49404373888 (B 2990) 8 :=
  vgPack [(12249984,7),(49404185472,7),(47256357632,7),(40812308864,7),(3728256,6),(10119552,6),(15036112896,6),(45108169344,6),(45108338688,6)] (I (vgProject 2990 (by decide +kernel) psai) (I (vgProject 2990 (by decide +kernel) psak) (I (vgProject 2990 (by decide +kernel) psal) (I (vgProject 2990 (by decide +kernel) psao) (I (vgProject 2990 (by decide +kernel) psah) (I (vgProject 2990 (by decide +kernel) psam) (I (vgProject 2990 (by decide +kernel) psap) (I (vgProject 2990 (by decide +kernel) psaj) (I (vgProject 2990 (by decide +kernel) psaq) a4))))))))) rfl (by decide +kernel)
lemma psas : V 30072227584 (B 1838) 6 :=
  vgPack [(30072112896,6)] (I (vgProject 1838 (by decide +kernel) psa) a4) rfl (by decide +kernel)
lemma psat : V 7989120 (B 1934) 6 :=
  Z (xs := (vgSwaps 6 0x80750938a88d58f853)) (by decide +kernel) psas
lemma psau : V 32220243840 (B 1966) 7 :=
  vgPack [(7989120,7)] (I (vgProject 1966 (by decide +kernel) psat) a4) rfl (by decide +kernel)
lemma psaw : V 30541874944 (B 1850) 6 :=
  vgPack [(30541873152,6)] (I (vgIso 30541873152 1850 (vgSwaps 9 0x88854858970b84b50b6d78178da) (by decide +kernel) psc) a4) rfl (by decide +kernel)
lemma psax : V 64440241920 (B 3882) 6 :=
  Z (xs := (vgSwaps 6 0x88858970b8546d78da)) (by decide +kernel) psaw
lemma psay : V 64440487680 (B 3886) 7 :=
  vgPack [(64440241920,7),(30072227584,7)] (I (vgProject 3886 (by decide +kernel) psax) (I (vgProject 3886 (by decide +kernel) psas) a4)) rfl (by decide +kernel)
lemma psaz : V 14380416 (B 3470) 6 :=
  Z (xs := (vgSwaps 9 0x8072c950938a88d44f58f8535d5)) (by decide +kernel) psas
lemma psba : V 53700406400 (B 3246) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psbb : V 57996438912 (B 3502) 7 :=
  vgPack [(14380416,7),(40812308864,7),(53700406400,6)] (I (vgProject 3502 (by decide +kernel) psaz) (I (vgProject 3502 (by decide +kernel) psao) (I (vgProject 3502 (by decide +kernel) psba) a4))) rfl (by decide +kernel)
lemma psbd : V 62292467712 (B 3756) 6 :=
  Z (xs := (vgSwaps 11 0x3488883c958940a7118535136d78da81f)) (by decide +kernel) psaw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psbe : V 66588503936 (B 4014) 9 :=
  vgPack [(49404373888,9),(32220243840,8),(64440487680,8),(57996438912,8),(7989120,7),(62292233856,7),(62292467712,7)] (I (vgProject 4014 (by decide +kernel) psar) (I (vgProject 4014 (by decide +kernel) psau) (I (vgProject 4014 (by decide +kernel) psay) (I (vgProject 4014 (by decide +kernel) psbb) (I (vgProject 4014 (by decide +kernel) psat) (I (vgIso 62292233856 4014 (vgSwaps 9 0x88720758970b8535136d78da81f) (by decide +kernel) psaw) (I (vgProject 4014 (by decide +kernel) psbd) a4))))))) rfl (by decide +kernel)
lemma psbf : V 7190208 (B 1742) 6 :=
  Z (xs := (vgSwaps 9 0x20680750948938a30a88d58f853)) (by decide +kernel) psas
lemma psbh : V 2929344 (B 718) 5 :=
  Z (xs := (vgSwaps 8 0x8868073488493c930a592513)) (by decide +kernel) psa
lemma psbi : V 11814044352 (B 746) 5 :=
  Z (xs := (vgSwaps 7 0x8868077c884978a592513)) (by decide +kernel) psa
lemma psbj : V 27924104832 (B 1706) 5 :=
  Z (xs := (vgSwaps 3 8712697887)) (by decide +kernel) psa
lemma psbk : V 27924209664 (B 1708) 5 :=
  Z (xs := (vgSwaps 5 236505586962872351)) (by decide +kernel) psa
lemma psbl : V 26850100800 (B 1642) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psbn : V 11717376 (B 2830) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psbp : V 20401173696 (B 1254) 4 :=
  Z (xs := (vgSwaps 9 0x20680750a30a78b88d5cd5908df)) (by decide +kernel) psq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psbr : V 28998219456 (B 1774) 8 :=
  vgPack [(7190208,7),(28998217728,7),(2929344,6),(11814044352,6),(27924104832,6),(27924209664,6),(26850100800,6),(20406154432,6),(6923904,5),(20401173696,5),(2396736,4)] (I (vgProject 1774 (by decide +kernel) psbf) (I (vgIso 28998217728 1774 (vgSwaps 11 0x3488884893c958930a40a78e85351381f) (by decide +kernel) psas) (I (vgProject 1774 (by decide +kernel) psbh) (I (vgProject 1774 (by decide +kernel) psbi) (I (vgProject 1774 (by decide +kernel) psbj) (I (vgProject 1774 (by decide +kernel) psbk) (I (vgProject 1774 (by decide +kernel) psbl) (I (vgIso 20406154432 1774 (vgSwaps 11 0x6c668734830970a58a40a4ce48f85e81f) (by decide +kernel) psg) (I (vgIso 6923904 1774 (vgSwaps 8 0x5472073ca2ca5cd58e450513) (by decide +kernel) psbn) (I (vgProject 1774 (by decide +kernel) psbp) (I (vgIso 2396736 1774 (vgSwaps 6 0x6c67093cc40c852895) (by decide +kernel) psv) a4))))))))))) rfl (by decide +kernel)
lemma psbt : V 53435436145 (B 3187) 6 :=
  Z (xs := (vgSwaps 11 0x3803c44452062897948957578d781885c)) (by decide +kernel) psal
lemma psbu : V 647653760 (B 2462) 6 :=
  Z (xs := (vgSwaps 3 33713924317)) (by decide +kernel) psao
lemma psbv : V 920350080 (B 3486) 7 :=
  vgPack [(14380416,7),(647653760,7)] (I (vgProject 3486 (by decide +kernel) psaz) (I (vgProject 3486 (by decide +kernel) psbu) a4)) rfl (by decide +kernel)
lemma psbx : V 53435636800 (B 3190) 6 :=
  Z (xs := (vgSwaps 10 0x20628938c40f7948957578d781885c)) (by decide +kernel) psal
lemma psbz : V 37581109440 (B 2278) 4 :=
  Z (xs := (vgSwaps 9 0x20680730a50b78b88d5917d78d7)) (by decide +kernel) psq
lemma psca : V 56720834560 (B 3388) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pscc : V 55616683200 (B 3318) 7 :=
  vgPack [(53435636800,7),(53435436096,6),(55616679936,6),(20401173696,5),(37581109440,5),(855850176,5)] (I (vgProject 3318 (by decide +kernel) psbx) (I (vgIso 53435436096 3318 (vgSwaps 8 0x2062897948957578d781885c) (by decide +kernel) psc) (I (vgProject 3318 (by decide +kernel) pso) (I (vgProject 3318 (by decide +kernel) psbp) (I (vgProject 3318 (by decide +kernel) psbz) (I (vgIso 855850176 3318 (vgSwaps 11 0x68680738a50b70c44c58c88d6177578d9) (by decide +kernel) psca) a4)))))) rfl (by decide +kernel)
lemma pscd : V 52626398272 (B 3182) 6 :=
  Z (xs := (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0)) (by decide +kernel) psas
lemma psce : V 53448281152 (B 3194) 6 :=
  Z (xs := (vgSwaps 9 0x5465c848958a50b6d875a85e8e0)) (by decide +kernel) psaw
set_option maxRecDepth 8192 in
lemma pscg : V 55630052544 (B 3326) 9 :=
  vgPack [(55630049280,9),(869219520,8),(55616683200,8),(52626398272,7),(53448281152,7),(37590141120,6)] (I (vgProject 3326 (by decide +kernel) psaf) (I (vgIso 869219520 3326 (vgSwaps 4 35611927979672) (by decide +kernel) psbv) (I (vgProject 3326 (by decide +kernel) pscc) (I (vgProject 3326 (by decide +kernel) pscd) (I (vgProject 3326 (by decide +kernel) psce) (I (vgIso 37590141120 3326 (vgSwaps 9 0x5465c720748950b4cb85e8df81f) (by decide +kernel) psc) a4)))))) rfl (by decide +kernel)
lemma psch : V 7866270 (B 1931) 6 :=
  Z (xs := (vgSwaps 9 0x8812823825833c3404807509853)) (by decide +kernel) psas
lemma psci : V 15270936590 (B 953) 6 :=
  Z (xs := (vgSwaps 10 0x3413824436477c768880884b5d58db)) (by decide +kernel) psao
lemma pscl : V 49404185518 (B 2987) 8 :=
  Z (xs := (vgSwaps 4 57258394006597)) (by decide +kernel) psar
lemma psco : V 67612184448 (B 4018) 6 :=
  vgPack [(65431146240,6),(28353496704,5)] (I (vgIso 65431146240 4018 (vgSwaps 11 0x8885c86c828958970b50b84b81a8da75a) (by decide +kernel) psj) (I (vgIso 28353496704 4018 (vgSwaps 9 0x8875c76c828958984b7148198df) (by decide +kernel) psq) a4)) rfl (by decide +kernel)
lemma pscq : V 58902405120 (B 3516) 6 :=
  vgPack [(920346624,6)] (I (vgIso 920346624 3516 (vgSwaps 12 0x6486884c970938950a6cd58f40f85189781d) (by decide +kernel) psg) a4) rfl (by decide +kernel)
lemma pscs : V 65431392000 (B 3894) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pscu : V 63250341888 (B 3764) 5 :=
  Z (xs := (vgSwaps 12 0x6c83ca84b88d5cd5907115118197da8da75a)) (by decide +kernel) psj
lemma pscv : V 63250345600 (B 3766) 6 :=
  vgPack [(63250108032,6),(63250341888,6)] (I (vgIso 63250108032 3766 (vgSwaps 12 0x8875c76c828958970b50b84b8197da8da75a) (by decide +kernel) psj) (I (vgProject 3766 (by decide +kernel) pscu) a4)) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psdd : V 67612438400 (B 4022) 8 :=
  vgPack [(67612184448,7),(32715696000,7),(65431392000,7),(63250345600,7),(32715694080,6),(63250341888,6),(30534534912,5),(503441280,5),(906194304,5),(49392315264,5),(637692288,4),(23622411648,4)] (I (vgProject 4022 (by decide +kernel) psco) (I (vgIso 32715696000 4022 (vgSwaps 16 0x8077476886487c88c83897094c950a88d5cd6cd40f58f851) (by decide +kernel) pscq) (I (vgProject 4022 (by decide +kernel) pscs) (I (vgProject 4022 (by decide +kernel) pscv) (I (vgIso 32715694080 4022 (vgSwaps 11 0x6c83ca84b88d5cd70e50e5908197598df) (by decide +kernel) psj) (I (vgProject 4022 (by decide +kernel) pscu) (I (vgIso 30534534912 4022 (vgSwaps 9 0x8885c86c828958984b71481a8da) (by decide +kernel) psq) (I (vgIso 503441280 4022 (vgSwaps 11 0x80768874850938a70a44a88d58f6d78d9) (by decide +kernel) psca) (I (vgIso 906194304 4022 (vgSwaps 11 0x8076887485c838a70a44a58a50b88d8d9) (by decide +kernel) psca) (I (vgIso 49392315264 4022 (vgSwaps 12 0x80774768838970950b88d40f5918517d78d7) (by decide +kernel) psca) (I (vgIso 637692288 4022 (vgSwaps 9 0x74788768880870b5cd50e5918d9) (by decide +kernel) psaa) (I (vgIso 23622411648 4022 (vgSwaps 7 0x74768870a5cd50e5908df) (by decide +kernel) psaa) a4)))))))))))) rfl (by decide +kernel)
lemma psdf : V 46182173376 (B 2794) 7 :=
  Z (xs := (vgSwaps 3 8712697887)) (by decide +kernel) psf
lemma psdg : V 11451072 (B 2766) 6 :=
  Z (xs := (vgSwaps 3 8694318354)) (by decide +kernel) psai
lemma psdh : V 37590284480 (B 2286) 6 :=
  Z (xs := (vgSwaps 12 0x88680734844930a84b5925135d57da8db79c)) (by decide +kernel) psaw
lemma psdi : V 44034333248 (B 2670) 6 :=
  Z (xs := (vgSwaps 12 0x5468868c858978948a84a50b3cc40c44e817)) (by decide +kernel) psas
lemma psdj : V 46182346752 (B 2796) 6 :=
  Z (xs := (vgSwaps 11 0x3485483093c978b44b84b48e5138177d7)) (by decide +kernel) psal
set_option maxRecDepth 8192 in
lemma psdk : V 46182349504 (B 2798) 8 :=
  vgPack [(46182173376,8),(11451072,7),(37590284480,7),(44034333248,7),(46182346752,7),(2929344,6),(45108338688,6)] (I (vgProject 2798 (by decide +kernel) psdf) (I (vgProject 2798 (by decide +kernel) psdg) (I (vgProject 2798 (by decide +kernel) psdh) (I (vgProject 2798 (by decide +kernel) psdi) (I (vgProject 2798 (by decide +kernel) psdj) (I (vgProject 2798 (by decide +kernel) psbh) (I (vgProject 2798 (by decide +kernel) psaq) a4))))))) rfl (by decide +kernel)
lemma psdl : V 13962105664 (B 878) 6 :=
  Z (xs := (vgSwaps 6 0x88680884978a40c592)) (by decide +kernel) psas
lemma psdm : V 39738300736 (B 2414) 6 :=
  Z (xs := (vgSwaps 8 0x5465c848950b3cc44e85e8e0)) (by decide +kernel) psal
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psdn : V 48330365760 (B 2926) 8 :=
  vgPack [(48330181440,8),(13962105664,7),(39738300736,7),(44034333248,7),(47256357632,7)] (I (vgProject 2926 (by decide +kernel) psf) (I (vgProject 2926 (by decide +kernel) psdl) (I (vgProject 2926 (by decide +kernel) psdm) (I (vgProject 2926 (by decide +kernel) psdi) (I (vgProject 2926 (by decide +kernel) psal) a4))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psdo : V 50478382016 (B 3054) 9 :=
  vgPack [(46182349504,9),(48330365760,9)] (I (vgProject 3054 (by decide +kernel) psdk) (I (vgProject 3054 (by decide +kernel) psdn) a4)) rfl (by decide +kernel)
lemma psdq : V 66537652224 (B 3960) 7 :=
  vgPack [(62174527488,7)] (I (vgIso 62174527488 3960 (vgSwaps 11 0x6c754884b60d48e7917135948178977dd) (by decide +kernel) psao) a4) rfl (by decide +kernel)
lemma psdr : V 38177487040 (B 2302) 7 :=
  Z (xs := (vgSwaps 15 0x5466c784b48c58c60d5cd88d7915117137598d98197da)) (by decide +kernel) psdq
lemma psdt : V 784001920 (B 2974) 7 :=
  vgPack [(238609280,7),(12249984,7)] (I (vgIso 238609280 2974 (vgSwaps 6 0x2c944f5d57d981a8db) (by decide +kernel) psao) (I (vgProject 2974 (by decide +kernel) psai) a4)) rfl (by decide +kernel)
lemma psdu : V 732871360 (B 2782) 7 :=
  Z (xs := (vgSwaps 4 35611927979672)) (by decide +kernel) psdt
lemma psdv : V 46903767040 (B 2812) 7 :=
  Z (xs := (vgSwaps 15 0x5466c73ca84b40c48c88d5cd60d7114d17917d98d9759)) (by decide +kernel) pscc
lemma psdx : V 44722031168 (B 2682) 6 :=
  Z (xs := (vgSwaps 12 0x5c61c65485094cb48b60d8cd84e79181b7dd)) (by decide +kernel) psao
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psdy : V 46903769792 (B 2814) 9 :=
  vgPack [(46182349504,9),(38177487040,8),(732871360,8),(46903767040,8),(187478720,7),(44722031168,7),(45108338688,6)] (I (vgProject 2814 (by decide +kernel) psdk) (I (vgProject 2814 (by decide +kernel) psdr) (I (vgProject 2814 (by decide +kernel) psdu) (I (vgProject 2814 (by decide +kernel) psdv) (I (vgIso 187478720 2814 (vgSwaps 9 0x2062c938c44f5125d58187d98db) (by decide +kernel) psao) (I (vgProject 2814 (by decide +kernel) psdx) (I (vgProject 2814 (by decide +kernel) psaq) a4))))))) rfl (by decide +kernel)
lemma psdz : V 44722199104 (B 2686) 7 :=
  vgPack [(44034333248,7),(44722031168,7)] (I (vgProject 2686 (by decide +kernel) psdi) (I (vgProject 2686 (by decide +kernel) psdx) a4)) rfl (by decide +kernel)
lemma pseb : V 16361779200 (B 1020) 7 :=
  Z (xs := (vgSwaps 12 0x6477c768880878a84b40c44f5925d58988db)) (by decide +kernel) psbb
set_option maxRecDepth 8192 in
lemma psec : V 16361780160 (B 1022) 8 :=
  vgPack [(14180209472,8),(16361779200,8)] (I (vgIso 14180209472 1022 (vgSwaps 10 0x5465c848950b3cc44e6d875a85e8e0) (by decide +kernel) psdz) (I (vgProject 1022 (by decide +kernel) pseb) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psed : V 42540628416 (B 2558) 8 :=
  vgPack [(38177487040,8),(647653760,7)] (I (vgProject 2558 (by decide +kernel) psdr) (I (vgProject 2558 (by decide +kernel) psbu) a4)) rfl (by decide +kernel)
lemma psee : V 30541987840 (B 1852) 6 :=
  Z (xs := (vgSwaps 12 0x88854858970b84b50b44e40e3ce6d78178da)) (by decide +kernel) psal
lemma psef : V 30541989632 (B 1854) 7 :=
  vgPack [(30541987840,7)] (I (vgProject 1854 (by decide +kernel) psee) a4) rfl (by decide +kernel)
lemma pseg : V 50478379008 (B 3052) 7 :=
  Z (xs := (vgSwaps 14 0x7c88084c984950978a38a40c88d58f48f7116d78da)) (by decide +kernel) psef
set_option maxRecDepth 8192 in
lemma pseh : V 51266908160 (B 3068) 8 :=
  vgPack [(50478379008,8),(46903767040,8)] (I (vgProject 3068 (by decide +kernel) pseg) (I (vgProject 3068 (by decide +kernel) psdv) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psei : V 51266911168 (B 3070) 10 :=
  vgPack [(50478382016,10),(46903769792,10),(16361780160,9),(42540628416,9),(51266908160,9),(48330181440,8),(784001920,8)] (I (vgProject 3070 (by decide +kernel) psdo) (I (vgProject 3070 (by decide +kernel) psdy) (I (vgProject 3070 (by decide +kernel) psec) (I (vgProject 3070 (by decide +kernel) psed) (I (vgProject 3070 (by decide +kernel) pseh) (I (vgProject 3070 (by decide +kernel) psf) (I (vgProject 3070 (by decide +kernel) psdt) a4))))))) rfl (by decide +kernel)
lemma psej : V 51266718703 (B 3067) 10 :=
  Z (xs := (vgSwaps 5 216230040507790405)) (by decide +kernel) psei
lemma psel : V 48330181485 (B 2923) 8 :=
  Z (xs := (vgSwaps 4 52791628018757)) (by decide +kernel) psdn
lemma pseo : V 15036113806 (B 943) 6 :=
  vgPack [(3670926,6)] (I (vgIso 3670926 943 (vgSwaps 8 0x201881282243843807513593) (by decide +kernel) psa) a4) rfl (by decide +kernel)
lemma pseq : V 32220241950 (B 1965) 6 :=
  vgPack [(15036055566,6)] (I (vgIso 15036055566 1965 (vgSwaps 7 0x20128224351359381f89f) (by decide +kernel) psa) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pses : V 32220243870 (B 1967) 8 :=
  vgPack [(32220243840,8),(7866270,7),(30072112924,7),(15036113806,7),(32220241950,7),(27924103194,6)] (I (vgProject 1967 (by decide +kernel) psau) (I (vgProject 1967 (by decide +kernel) psch) (I (vgIso 30072112924 1967 (vgSwaps 3 15069885444) (by decide +kernel) psas) (I (vgProject 1967 (by decide +kernel) pseo) (I (vgProject 1967 (by decide +kernel) pseq) (I (vgIso 27924103194 1967 (vgSwaps 5 144436462439446559) (by decide +kernel) psa) a4)))))) rfl (by decide +kernel)
lemma pset : V 16110121935 (B 1007) 8 :=
  Z (xs := (vgSwaps 8 0x1008867c780884978a40c592)) (by decide +kernel) pses
lemma psew : V 61069299200 (B 3638) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psfb : V 47256357676 (B 2863) 7 :=
  vgPack [(47256177452,7),(47256357632,7),(11537196,5),(47256354860,5),(3146508,4),(9439524,4),(12888047628,4)] (I (vgIso 47256177452 2863 (vgSwaps 3 15069885509) (by decide +kernel) psal) (I (vgProject 2863 (by decide +kernel) psal) (I (vgIso 11537196 2863 (vgSwaps 3 15069885509) (by decide +kernel) psbn) (I (vgIso 47256354860 2863 (vgSwaps 11 0x2422832c53ce40e8547148958d775781b) (by decide +kernel) psew) (I (vgIso 3146508 2863 (vgSwaps 6 0x3c24036c8709854895) (by decide +kernel) psv) (I (vgIso 9439524 2863 (vgSwaps 6 0x3c24056c870b854897) (by decide +kernel) psv) (I (vgIso 12888047628 2863 (vgSwaps 6 0x3c240385471489581b) (by decide +kernel) psv) a4))))))) rfl (by decide +kernel)
lemma psfc : V 30541987868 (B 1853) 7 :=
  Z (xs := (vgSwaps 15 0x1421020c288854858970b84b50b44e40e3ce6d78178da)) (by decide +kernel) psfb
lemma psfe : V 920346678 (B 3485) 6 :=
  vgPack [(647651366,6)] (I (vgIso 647651366 3485 (vgSwaps 8 0x1c12822c540e5947d989a8dd) (by decide +kernel) psba) a4) rfl (by decide +kernel)
lemma psfg : V 32715694110 (B 1973) 6 :=
  Z (xs := (vgSwaps 7 0x1c12c224328444e75a8e0)) (by decide +kernel) pscv
set_option maxRecDepth 8192 in
lemma psfh : V 32723558430 (B 1981) 8 :=
  vgPack [(30541987868,8),(15270936590,7),(511303710,7),(32715694110,7),(32220241950,7)] (I (vgProject 1981 (by decide +kernel) psfc) (I (vgProject 1981 (by decide +kernel) psci) (I (vgIso 511303710 1981 (vgSwaps 4 22214902372187) (by decide +kernel) psfe) (I (vgProject 1981 (by decide +kernel) psfg) (I (vgProject 1981 (by decide +kernel) pseq) a4))))) rfl (by decide +kernel)
lemma psfi : V 41886317031 (B 2543) 8 :=
  Z (xs := (vgSwaps 14 0x1001438867c764780868884b40c44f5925d58db79c)) (by decide +kernel) psfh
lemma psfj : V 50478186543 (B 3049) 7 :=
  Z (xs := (vgSwaps 14 0x4008812825837057c88084c984950978e48f6d78da)) (by decide +kernel) psef
lemma psfk : V 12249984 (B 2958) 6 :=
  vgPack [(3728256,6),(10119552,6)] (I (vgProject 2958 (by decide +kernel) psah) (I (vgProject 2958 (by decide +kernel) psam) a4)) rfl (by decide +kernel)
abbrev plfo : List (ℕ × ℕ) := [(50478382016,10),(46182173419,9),(48330181485,9),(49404185518,9),(16110121935,9),(41886317031,9),(50478186543,8),(11274987,7),(12061614,7),(16110059535,7)]
abbrev pifo : List J := (l6 50478382063 9665698349 plfo (B 3055))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcfo : d6 50478382063 9665698349 40812683714 0x3fffffffffffffffffffffffffffffffffffff 581109629338128 690066541823536 10 plfo = true := by decide +kernel
abbrev prfo : List g7 := u7 0x3fffffffffffffffffffffffffffffffffffff 581109629338128 690066541823536 10 [] 50478382063 pifo
abbrev pffo (st : g7) : Bool := !k8 50478382063 9665698349 40812683714 0x3fffffffffffffffffffffffffffffffffffff 581109629338128 10 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh170_0 : (prfo.take 3).all pffo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh170_1 : (prfo.drop 3).all pffo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pofo : prfo.all pffo = true :=
  Xz vgCh170_0 (vgCh170_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psfo : V 50478382063 (B 3055) 10 :=
  d7 (A := B 3055) pcfo (I (vgProject 3055 (by decide +kernel) psdo) (I (vgIso 46182173419 3055 (vgSwaps 4 52790537499717) (by decide +kernel) psdk) (I (vgProject 3055 (by decide +kernel) psel) (I (vgProject 3055 (by decide +kernel) pscl) (I (vgProject 3055 (by decide +kernel) pset) (I (vgProject 3055 (by decide +kernel) psfi) (I (vgProject 3055 (by decide +kernel) psfj) (I (vgIso 11274987 3055 (vgSwaps 6 0x3803413c3445206512) (by decide +kernel) psfk) (I (vgIso 12061614 3055 (vgSwaps 4 57258394006597) (by decide +kernel) psfk) (I (vgIso 16110059535 3055 (vgSwaps 11 0x4008812825837c88084c984950978e48f) (by decide +kernel) psas) a4)))))))))) pofo
set_option maxRecDepth 8192 in
lemma psfp : V 51266911215 (B 3071) 11 :=
  vgPack [(51266718703,11),(50478382063,11)] (I (vgProject 3071 (by decide +kernel) psej) (I (vgProject 3071 (by decide +kernel) psfo) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psfq : V 63366479552 (B 3822) 9 :=
  vgPack [(46182349504,9),(28998219456,9)] (I (vgProject 3822 (by decide +kernel) psdk) (I (vgProject 3822 (by decide +kernel) psbr) a4)) rfl (by decide +kernel)
lemma psfs : V 27262977600 (B 1650) 5 :=
  Z (xs := (vgSwaps 8 0x2062897946d5895716856818)) (by decide +kernel) psa
lemma psft : V 27269531200 (B 1658) 6 :=
  vgPack [(27262977600,6)] (I (vgProject 1658 (by decide +kernel) psfs) a4) rfl (by decide +kernel)
lemma psfu : V 62174531136 (B 3706) 7 :=
  vgPack [(27269531200,7)] (I (vgProject 3706 (by decide +kernel) psft) a4) rfl (by decide +kernel)
lemma psfv : V 31632656192 (B 1914) 7 :=
  Z (xs := (vgSwaps 9 0x5465c848958a50b6d875a85e8e0)) (by decide +kernel) psfu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psfw : V 66537656128 (B 3962) 9 :=
  vgPack [(48330181440,8),(66521665344,8),(66537652224,8),(31632656192,8),(62174531136,8),(30541874944,7),(53448281152,7)] (I (vgProject 3962 (by decide +kernel) psf) (I (vgIso 66521665344 3962 (vgSwaps 9 0x5465c848958a50b6d875a85e8e0) (by decide +kernel) psdq) (I (vgProject 3962 (by decide +kernel) psdq) (I (vgProject 3962 (by decide +kernel) psfv) (I (vgProject 3962 (by decide +kernel) psfu) (I (vgProject 3962 (by decide +kernel) psaw) (I (vgProject 3962 (by decide +kernel) psce) a4))))))) rfl (by decide +kernel)
lemma psfx : V 64356093632 (B 3834) 9 :=
  Z (xs := (vgSwaps 4 35687208949791)) (by decide +kernel) psfw
set_option maxRecDepth 8192 in
lemma psfy : V 64356335296 (B 3838) 10 :=
  vgPack [(63366479552,10),(64356093632,10)] (I (vgProject 3838 (by decide +kernel) psfq) (I (vgProject 3838 (by decide +kernel) psfx) a4)) rfl (by decide +kernel)
lemma psfz : V 64356093691 (B 3835) 10 :=
  Z (xs := (vgSwaps 5 216230041598575685)) (by decide +kernel) psfy
lemma psga : V 64356089915 (B 3833) 9 :=
  Z (xs := (vgSwaps 19 0x4008815c16013412835844843047054c57854455466c784b7d98d9759)) (by decide +kernel) pscg
lemma psgb : V 64356331520 (B 3836) 9 :=
  Z (xs := (vgSwaps 16 0x5466c73ca84b40c58c48c88d5cd60d7114d17917d98d9759)) (by decide +kernel) pscg
lemma psgc : V 54539267200 (B 3262) 6 :=
  vgPack [(53700406400,6)] (I (vgProject 3262 (by decide +kernel) psba) a4) rfl (by decide +kernel)
lemma psgf : V 30534649628 (B 1847) 6 :=
  vgPack [(30534534940,6)] (I (vgIso 30534534940 1847 (vgSwaps 3 15069885444) (by decide +kernel) psg) a4) rfl (by decide +kernel)
lemma psgg : V 53448478769 (B 3197) 6 :=
  Z (xs := (vgSwaps 11 0xc01425c848958a3cc44e6d875a85e8e0)) (by decide +kernel) psgf
lemma psgh : V 54539264050 (B 3261) 6 :=
  Z (xs := (vgSwaps 3 7535608517)) (by decide +kernel) psgc
lemma psgl : V 596520995 (B 2269) 5 :=
  Z (xs := (vgSwaps 8 0x2801c12c540c5928987d98dd)) (by decide +kernel) psba
abbrev plgy : List (ℕ × ℕ) := [(55629840435,9),(55630049280,9),(38177484835,7),(53448478769,7),(54539264050,7),(869216307,7),(54774411315,7),(55616679987,7),(596520995,6),(869007411,6),(869216256,6),(20724842515,6),(20724920320,6),(38177341475,6),(38177484800,6),(53448278065,6),(53448478720,6),(53700403250,6),(54539059250,6),(54539264000,6),(54774202419,6),(54774411264,6),(55616471091,6),(55616679936,6),(55629840384,6),(9318435,5),(13312050,5),(596377635,5),(596520960,5),(20719861779,5),(20719939584,5),(53448278016,5)]
abbrev pigy : List J := (l6 55630049331 1347358769 plgy (B 3325))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcgy : d6 55630049331 1347358769 54282690562 0x7ffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 0xa5294a52939ce739ce739ce739ce7394a5294a10 9 plgy = true := by decide +kernel
abbrev prgy : List g7 := u7 0x7ffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 0xa5294a52939ce739ce739ce739ce7394a5294a10 9 [] 55630049331 pigy
abbrev pfgy (st : g7) : Bool := !k8 55630049331 1347358769 54282690562 0x7ffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 9 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh206_0 : (prgy.take 1).all pfgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh206_1 : ((prgy.drop 1).take 1).all pfgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh206_2 : ((prgy.drop 2).take 1).all pfgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh206_3 : (prgy.drop 3).all pfgy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pogy : prgy.all pfgy = true :=
  Xz vgCh206_0 (y6 vgCh206_1 (y6 vgCh206_2 (vgCh206_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psgy : V 55630049331 (B 3325) 9 :=
  d7 (A := B 3325) pcgy (I (vgProject 3325 (by decide +kernel) psag) (I (vgProject 3325 (by decide +kernel) psaf) (I (vgIso 38177484835 3325 (vgSwaps 9 0x2801c12c540c5928987d979c8dd) (by decide +kernel) psgc) (I (vgProject 3325 (by decide +kernel) psgg) (I (vgProject 3325 (by decide +kernel) psgh) (I (vgIso 869216307 3325 (vgSwaps 4 8811332052632) (by decide +kernel) psfe) (I (vgIso 54774411315 3325 (vgSwaps 10 0x10008040c38c5925127d989a79c8dd) (by decide +kernel) psfe) (I (vgIso 55616679987 3325 (vgSwaps 7 0x2401c12842c53cc6d885e) (by decide +kernel) pscv) (I (vgProject 3325 (by decide +kernel) psgl) (I (vgIso 869007411 3325 (vgSwaps 12 0x2406c13c484560848a4ce70e59089769981d) (by decide +kernel) psg) (I (vgProject 3325 (by decide +kernel) psh) (I (vgIso 20724842515 3325 (vgSwaps 10 0x2402012844ce48f5906d869985e81f) (by decide +kernel) psg) (I (vgProject 3325 (by decide +kernel) psi) (I (vgIso 38177341475 3325 (vgSwaps 10 0x2802012c55925138988197da79c8dd) (by decide +kernel) psj) (I (vgProject 3325 (by decide +kernel) psk) (I (vgIso 53448278065 3325 (vgSwaps 10 0x3c04043855c848958a6d875a85e8e0) (by decide +kernel) psg) (I (vgProject 3325 (by decide +kernel) psl) (I (vgIso 53700403250 3325 (vgSwaps 3 7535608517) (by decide +kernel) psba) (I (vgIso 54539059250 3325 (vgSwaps 6 0x2012842c551369981f) (by decide +kernel) psj) (I (vgProject 3325 (by decide +kernel) psm) (I (vgIso 54774202419 3325 (vgSwaps 12 0x3c06c12448455c888858a78e4907137da8e0) (by decide +kernel) psg) (I (vgProject 3325 (by decide +kernel) psn) (I (vgIso 55616471091 3325 (vgSwaps 12 0x2808815c158470550560878b8197da8da75a) (by decide +kernel) psj) (I (vgProject 3325 (by decide +kernel) pso) (I (vgProject 3325 (by decide +kernel) psp) (I (vgIso 9318435 3325 (vgSwaps 9 0x3c05412453485c830b44b48e513) (by decide +kernel) psbn) (I (vgIso 13312050 3325 (vgSwaps 9 0x5413c42453485c840b44b58e513) (by decide +kernel) psbn) (I (vgIso 596377635 3325 (vgSwaps 8 0x2802012c55925138988198dd) (by decide +kernel) psq) (I (vgProject 3325 (by decide +kernel) psr) (I (vgIso 20719861779 3325 (vgSwaps 9 0x2808815c158460878b7148198df) (by decide +kernel) psq) (I (vgProject 3325 (by decide +kernel) pss) (I (vgProject 3325 (by decide +kernel) pst) a4)))))))))))))))))))))))))))))))) pogy
lemma psha : V 62174760960 (B 3708) 7 :=
  Z (xs := (vgSwaps 16 0x6c75483ca84b40c58c50c60d48e7114d17916978978d9759)) (by decide +kernel) psbv
lemma pshb : V 27269529625 (B 1657) 6 :=
  Z (xs := (vgSwaps 12 0x4003833c460888854878958948a71485481b)) (by decide +kernel) psas
lemma pshc : V 56720834612 (B 3389) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pshe : V 64440483900 (B 3885) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pshg : V 61218459705 (B 3693) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pshj : V 62174761017 (B 3709) 8 :=
  vgPack [(62174527545,8),(62174760960,8),(27269529625,7),(53448478769,7),(44722196521,6),(62159818809,6),(61218459705,6),(60144451640,5),(61069295672,5)] (I (vgIso 62174527545 3709 (vgSwaps 16 0x4002835845047054c56c754884b60d48e7916978978d9759) (by decide +kernel) psbv) (I (vgProject 3709 (by decide +kernel) psha) (I (vgProject 3709 (by decide +kernel) pshb) (I (vgProject 3709 (by decide +kernel) psgg) (I (vgIso 44722196521 3709 (vgSwaps 12 0x1000c240c3ce7128546957967578d789881b) (by decide +kernel) pshc) (I (vgIso 62159818809 3709 (vgSwaps 12 0x8010338c40f7946d58957168567578d7818) (by decide +kernel) pshe) (I (vgProject 3709 (by decide +kernel) pshg) (I (vgIso 60144451640 3709 (vgSwaps 6 0x2432842c56d5716757) (by decide +kernel) psew) (I (vgIso 61069295672 3709 (vgSwaps 3 9716646597) (by decide +kernel) psew) a4))))))))) rfl (by decide +kernel)
lemma psho : V 45812984448 (B 2750) 6 :=
  vgPack [(45108169344,6)] (I (vgProject 2750 (by decide +kernel) psaj) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pshq : V 64356331579 (B 3837) 10 :=
  vgPack [(64356089915,10),(64356331520,10),(55630049331,10),(62174761017,9),(27269529625,7),(28360310810,7),(28998107163,7),(46182170667,7),(62292230202,7),(45812981802,7)] (I (vgProject 3837 (by decide +kernel) psga) (I (vgProject 3837 (by decide +kernel) psgb) (I (vgProject 3837 (by decide +kernel) psgy) (I (vgProject 3837 (by decide +kernel) pshj) (I (vgProject 3837 (by decide +kernel) pshb) (I (vgIso 28360310810 3837 (vgSwaps 6 0x20124328451369981f) (by decide +kernel) psaw) (I (vgIso 28998107163 3837 (vgSwaps 11 0x40088120158324328478e48f85351381f) (by decide +kernel) psas) (I (vgIso 46182170667 3837 (vgSwaps 11 0x3c05412012438452c548e7915138177d7) (by decide +kernel) psal) (I (vgIso 62292230202 3837 (vgSwaps 11 0x8812015832432847058535136d78da81f) (by decide +kernel) psaw) (I (vgIso 45812981802 3837 (vgSwaps 3 7535342277) (by decide +kernel) psho) a4)))))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pshr : V 64356335355 (B 3839) 11 :=
  vgPack [(64356093691,11),(64356331579,11)] (I (vgProject 3839 (by decide +kernel) psfz) (I (vgProject 3839 (by decide +kernel) pshq) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pshs : V 67662512064 (B 4078) 10 :=
  vgPack [(50478382016,10),(63366479552,10)] (I (vgProject 4078 (by decide +kernel) psdo) (I (vgProject 4078 (by decide +kernel) psfq) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psht : V 66537902080 (B 3964) 8 :=
  vgPack [(66537652224,8),(62174760960,8)] (I (vgProject 3964 (by decide +kernel) psdq) (I (vgProject 3964 (by decide +kernel) psha) a4)) rfl (by decide +kernel)
lemma pshu : V 15270993920 (B 956) 6 :=
  Z (xs := (vgSwaps 8 0x6477c768880884b44f5d58db)) (by decide +kernel) psao
lemma pshv : V 32723558400 (B 1980) 7 :=
  vgPack [(15270993920,7)] (I (vgProject 1980 (by decide +kernel) pshu) a4) rfl (by decide +kernel)
lemma pshw : V 16110120960 (B 1004) 6 :=
  Z (xs := (vgSwaps 11 0x7c88084c984950978a38a40c88d58f48f)) (by decide +kernel) psas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pshx : V 68719472640 (B 4092) 10 :=
  vgPack [(64356331520,10),(55630049280,9),(51266908160,9),(66537902080,9),(66537652224,8),(32723558400,8),(16110120960,7)] (I (vgProject 4092 (by decide +kernel) psgb) (I (vgProject 4092 (by decide +kernel) psaf) (I (vgProject 4092 (by decide +kernel) pseh) (I (vgProject 4092 (by decide +kernel) psht) (I (vgProject 4092 (by decide +kernel) psdq) (I (vgProject 4092 (by decide +kernel) pshv) (I (vgProject 4092 (by decide +kernel) pshw) a4))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pshy : V 68719476672 (B 4094) 11 :=
  vgPack [(67662512064,11),(68719472640,11)] (I (vgProject 4094 (by decide +kernel) pshs) (I (vgProject 4094 (by decide +kernel) pshx) a4)) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psic : V 66537905984 (B 3966) 10 :=
  vgPack [(66537656128,10),(48330365760,9),(66521915200,9),(66537902080,9),(30541989632,8),(53448481856,8)] (I (vgProject 3966 (by decide +kernel) psfw) (I (vgProject 3966 (by decide +kernel) psdn) (I (vgIso 66521915200 3966 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psht) (I (vgProject 3966 (by decide +kernel) psht) (I (vgProject 3966 (by decide +kernel) psef) (I (vgIso 53448481856 3966 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psef) a4)))))) rfl (by decide +kernel)
lemma psid : V 66537656189 (B 3963) 10 :=
  Z (xs := (vgSwaps 5 216234508364563525)) (by decide +kernel) psic
lemma psie : V 27263080000 (B 1654) 6 :=
  Z (xs := (vgSwaps 10 0x20628938c40f7946d5895716856818)) (by decide +kernel) psas
lemma psif : V 27269633600 (B 1662) 7 :=
  vgPack [(27263080000,7)] (I (vgProject 1662 (by decide +kernel) psie) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psig : V 62174764608 (B 3710) 8 :=
  vgPack [(27269633600,8),(44722199104,8)] (I (vgProject 3710 (by decide +kernel) psif) (I (vgProject 3710 (by decide +kernel) psdz) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psii : V 62174764665 (B 3711) 9 :=
  vgPack [(62174531193,9),(62174761017,9)] (I (vgIso 62174531193 3711 (vgSwaps 4 52792718804037) (by decide +kernel) psig) (I (vgProject 3711 (by decide +kernel) pshj) a4)) rfl (by decide +kernel)
lemma psij : V 31632775005 (B 1919) 9 :=
  Z (xs := (vgSwaps 13 0xc01425465c848958a50b3cc44e6d875a85e8e0)) (by decide +kernel) psii
set_option maxRecDepth 8192 in
lemma psik : V 49085340525 (B 2943) 9 :=
  vgPack [(48330181485,9)] (I (vgProject 2943 (by decide +kernel) psel) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psil : V 66537902141 (B 3965) 9 :=
  vgPack [(62174761017,9),(30541987868,8)] (I (vgProject 3965 (by decide +kernel) pshj) (I (vgProject 3965 (by decide +kernel) psfc) a4)) rfl (by decide +kernel)
lemma psim : V 66521915261 (B 3959) 9 :=
  Z (xs := (vgSwaps 13 0xc01425465c848958a50b3cc44e6d875a85e8e0)) (by decide +kernel) psil
lemma psin : V 39738300773 (B 2415) 7 :=
  Z (xs := (vgSwaps 10 0xc01425465c848950b3cc44e85e8e0)) (by decide +kernel) psfb
lemma psio : V 61218463296 (B 3694) 7 :=
  vgPack [(44034333248,7),(52626398272,7)] (I (vgProject 3694 (by decide +kernel) psdi) (I (vgProject 3694 (by decide +kernel) pscd) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psir : V 65514495869 (B 3951) 9 :=
  vgPack [(48330365760,9),(39738300773,8),(47256357676,8),(31146116957,8),(61218229881,8)] (I (vgProject 3951 (by decide +kernel) psdn) (I (vgProject 3951 (by decide +kernel) psin) (I (vgProject 3951 (by decide +kernel) psfb) (I (vgIso 31146116957 3951 (vgSwaps 11 0x3c04423034045465c848958a50b85e8e0) (by decide +kernel) psio) (I (vgIso 61218229881 3951 (vgSwaps 4 52792718804037) (by decide +kernel) psio) a4))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psit : V 30541989660 (B 1855) 8 :=
  vgPack [(30541874972,8),(30541987868,8)] (I (vgIso 30541874972 1855 (vgSwaps 3 15069885444) (by decide +kernel) psef) (I (vgProject 1855 (by decide +kernel) psfc) a4)) rfl (by decide +kernel)
abbrev pliv : List (ℕ × ℕ) := [(66537656189,11),(66537905984,11),(31632775005,10),(49085340525,10),(62174764665,10),(66521915261,10),(66537902141,10),(65514495869,10),(53448481905,9),(30541987868,8),(39738300773,8)]
abbrev piiv : List J := (l6 66537906045 9937870397 pliv (B 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pciv : d6 66537906045 9937870397 56600035648 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 18595508138820112 22080995466987024 11 pliv = true := by decide +kernel
abbrev priv : List g7 := u7 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 18595508138820112 22080995466987024 11 [] 66537906045 piiv
abbrev pfiv (st : g7) : Bool := !k8 66537906045 9937870397 56600035648 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 18595508138820112 11 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh255_0 : (priv.take 3).all pfiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh255_1 : (priv.drop 3).all pfiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poiv : priv.all pfiv = true :=
  Xz vgCh255_0 (vgCh255_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psiv : V 66537906045 (B 3967) 11 :=
  d7 (A := B 3967) pciv (I (vgProject 3967 (by decide +kernel) psid) (I (vgProject 3967 (by decide +kernel) psic) (I (vgProject 3967 (by decide +kernel) psij) (I (vgProject 3967 (by decide +kernel) psik) (I (vgProject 3967 (by decide +kernel) psii) (I (vgProject 3967 (by decide +kernel) psim) (I (vgProject 3967 (by decide +kernel) psil) (I (vgProject 3967 (by decide +kernel) psir) (I (vgIso 53448481905 3967 (vgSwaps 13 0xc01425465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psit) (I (vgProject 3967 (by decide +kernel) psfc) (I (vgProject 3967 (by decide +kernel) psin) a4))))))))))) poiv
lemma psiw : V 68719214655 (B 4089) 10 :=
  Z (xs := (vgSwaps 6 0x3003413823c3404445)) (by decide +kernel) pshx
lemma psiz : V 58902405174 (B 3517) 7 :=
  vgPack [(54539264050,7),(920346678,7)] (I (vgProject 3517 (by decide +kernel) psgh) (I (vgProject 3517 (by decide +kernel) psfe) a4)) rfl (by decide +kernel)
lemma psjb : V 50176122926 (B 3005) 7 :=
  vgPack [(15270936590,7)] (I (vgProject 3005 (by decide +kernel) psci) a4) rfl (by decide +kernel)
lemma psjc : V 49085337645 (B 2941) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psje : V 51266908207 (B 3069) 9 :=
  vgPack [(51266908160,9),(50478186543,8),(16361717775,8),(46903590955,8),(42540625959,8),(50176122926,8),(49085337645,7),(238608398,6),(596520995,6)] (I (vgProject 3069 (by decide +kernel) pseh) (I (vgProject 3069 (by decide +kernel) psfj) (I (vgIso 16361717775 3069 (vgSwaps 14 0x4003413824436477c768880878a84b5925d58988db) (by decide +kernel) psbb) (I (vgIso 46903590955 3069 (vgSwaps 15 0x4008812837055466c784b48c5cd60d4d17917d98d9759) (by decide +kernel) pscc) (I (vgIso 42540625959 3069 (vgSwaps 8 0x10040c5928987d981a79c8dd) (by decide +kernel) psiz) (I (vgProject 3069 (by decide +kernel) psjb) (I (vgProject 3069 (by decide +kernel) psjc) (I (vgIso 238608398 3069 (vgSwaps 10 0x1c12822c340e44f5945d57d989a8db) (by decide +kernel) psba) (I (vgProject 3069 (by decide +kernel) psgl) a4))))))))) rfl (by decide +kernel)
lemma psjf : V 13372659 (B 3275) 6 :=
  Z (xs := (vgSwaps 12 0x2803808814045853c520680748950b8535d5)) (by decide +kernel) psas
lemma psjh : V 14646775 (B 3535) 7 :=
  vgPack [(13372659,7),(10385895,7)] (I (vgProject 3535 (by decide +kernel) psjf) (I (vgIso 10385895 3535 (vgSwaps 13 0x801001438067c788884b38c40c44f5125925d5) (by decide +kernel) pseq) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psjj : V 67662508095 (B 4077) 8 :=
  vgPack [(33294250015,8)] (I (vgIso 33294250015 4077 (vgSwaps 14 0x1000801438067c788878a84b40c38c44f5925125d5) (by decide +kernel) psjh) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psjk : V 68719472703 (B 4093) 11 :=
  vgPack [(68719214655,11),(68719472640,11),(64356331579,11),(55630049331,10),(66537902141,10),(51266908207,10),(32723558430,9),(67662508095,9)] (I (vgProject 4093 (by decide +kernel) psiw) (I (vgProject 4093 (by decide +kernel) pshx) (I (vgProject 4093 (by decide +kernel) pshq) (I (vgProject 4093 (by decide +kernel) psgy) (I (vgProject 4093 (by decide +kernel) psil) (I (vgProject 4093 (by decide +kernel) psje) (I (vgProject 4093 (by decide +kernel) psfh) (I (vgProject 4093 (by decide +kernel) psjj) a4)))))))) rfl (by decide +kernel)
lemma psjl : V 55629843699 (B 3323) 9 :=
  Z (xs := (vgSwaps 4 52790537765957)) (by decide +kernel) pscg
set_option maxRecDepth 8192 in
lemma psjm : V 55630052595 (B 3327) 10 :=
  vgPack [(55629843699,10),(55630049331,10)] (I (vgProject 3327 (by decide +kernel) psjl) (I (vgProject 3327 (by decide +kernel) psgy) a4)) rfl (by decide +kernel)
lemma psjo : V 460175040 (B 1758) 7 :=
  Z (xs := (vgSwaps 8 0x2062c938c44f5125d569875b)) (by decide +kernel) psbv
lemma psjp : V 29444126400 (B 1782) 7 :=
  Z (xs := (vgSwaps 16 0x20680760738950a30a78b88d5cd6cd40f58f8517137d98d9)) (by decide +kernel) psbb
lemma psjr : V 54774414528 (B 3310) 7 :=
  vgPack [(13581504,7)] (I (vgIso 13581504 3310 (vgSwaps 11 0x20680748938a30a50b88d44f58f8535d5) (by decide +kernel) psas) a4) rfl (by decide +kernel)
lemma psjt : V 11998593728 (B 762) 6 :=
  Z (xs := (vgSwaps 10 0x2062c964d7cd78e8515125d58188db)) (by decide +kernel) psao
lemma psju : V 28360312448 (B 1722) 6 :=
  Z (xs := (vgSwaps 4 35687208949791)) (by decide +kernel) psaw
set_option maxRecDepth 8192 in
lemma psjv : V 29451204288 (B 1790) 9 :=
  vgPack [(28998219456,9),(27269633600,8),(460175040,8),(29444126400,8),(29451202560,8),(11998593728,7),(28360312448,7)] (I (vgProject 1790 (by decide +kernel) psbr) (I (vgProject 1790 (by decide +kernel) psif) (I (vgProject 1790 (by decide +kernel) psjo) (I (vgProject 1790 (by decide +kernel) psjp) (I (vgIso 29451202560 1790 (vgSwaps 12 0x6068866477c770a78a84b40c44f5925d58db) (by decide +kernel) psjr) (I (vgProject 1790 (by decide +kernel) psjt) (I (vgProject 1790 (by decide +kernel) psju) a4))))))) rfl (by decide +kernel)
lemma psjx : V 24702186944 (B 1518) 6 :=
  Z (xs := (vgSwaps 15 0x6c668774834830970a58a40a4cb38b48f51185e81f8df)) (by decide +kernel) pscs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psjz : V 33294251968 (B 2030) 9 :=
  vgPack [(28998219456,9),(31146235712,8),(32220243840,8),(16110120960,7),(24702186944,7),(3728256,6),(13962052416,6),(24696157632,6)] (I (vgProject 2030 (by decide +kernel) psbr) (I (vgIso 31146235712 2030 (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0) (by decide +kernel) psio) (I (vgProject 2030 (by decide +kernel) psau) (I (vgProject 2030 (by decide +kernel) pshw) (I (vgProject 2030 (by decide +kernel) psjx) (I (vgProject 2030 (by decide +kernel) psah) (I (vgProject 2030 (by decide +kernel) psb) (I (vgIso 24696157632 2030 (vgSwaps 12 0x20668680774750a30a78b88d5cd70e5908df) (by decide +kernel) psj) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pskb : V 58902408576 (B 3518) 8 :=
  vgPack [(57996438912,8),(920350080,8)] (I (vgProject 3518 (by decide +kernel) psbb) (I (vgProject 3518 (by decide +kernel) psbv) a4)) rfl (by decide +kernel)
lemma pskc : V 33806219200 (B 2038) 8 :=
  Z (xs := (vgSwaps 20 0x2066866467c68c68077476073897094c950a30a78b88d5cd6cd40f58f851)) (by decide +kernel) pskb
set_option maxRecDepth 8192 in
lemma pske : V 59070447040 (B 3566) 8 :=
  vgPack [(41886316992,8),(54774414528,8)] (I (vgIso 41886316992 3566 (vgSwaps 12 0x8867c764780868884b40c44f5925d58db79c) (by decide +kernel) pshv) (I (vgProject 3566 (by decide +kernel) psjr) a4)) rfl (by decide +kernel)
lemma pskh : V 33294124992 (B 2026) 7 :=
  vgPack [(31146116928,7),(11814044352,6),(27924104832,6)] (I (vgIso 31146116928 2026 (vgSwaps 6 0x60878948a71489581b) (by decide +kernel) psft) (I (vgProject 2026 (by decide +kernel) psbi) (I (vgProject 2026 (by decide +kernel) psbj) a4))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pskj : V 33814218688 (B 2042) 8 :=
  vgPack [(33294124992,8),(31632656192,8),(11998593728,7),(28360312448,7),(29444015808,7)] (I (vgProject 2042 (by decide +kernel) pskh) (I (vgProject 2042 (by decide +kernel) psfv) (I (vgProject 2042 (by decide +kernel) psjt) (I (vgProject 2042 (by decide +kernel) psju) (I (vgIso 29444015808 2042 (vgSwaps 12 0x20680760738950a78b6cd8517138977d98d9) (by decide +kernel) psao) a4))))) rfl (by decide +kernel)
lemma pskk : V 511305600 (B 1950) 7 :=
  Z (xs := (vgSwaps 4 49015498299227)) (by decide +kernel) psbv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pskl : V 33814345664 (B 2046) 10 :=
  vgPack [(29451204288,10),(33294251968,10),(16361780160,9),(31632774976,9),(33806219200,9),(33814343680,9),(33814218688,9),(511305600,8)] (I (vgProject 2046 (by decide +kernel) psjv) (I (vgProject 2046 (by decide +kernel) psjz) (I (vgProject 2046 (by decide +kernel) psec) (I (vgIso 31632774976 2046 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psig) (I (vgProject 2046 (by decide +kernel) pskc) (I (vgIso 33814343680 2046 (vgSwaps 14 0x6068866477c768880870a78a84b40c44f5925d58db) (by decide +kernel) pske) (I (vgProject 2046 (by decide +kernel) pskj) (I (vgProject 2046 (by decide +kernel) pskk) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psko : V 59993193920 (B 3582) 10 :=
  vgPack [(55630052544,10),(55630049280,9),(57996438912,8),(647653760,7),(39738300736,7),(53435636800,7),(56922213696,7),(24702186944,7)] (I (vgProject 3582 (by decide +kernel) pscg) (I (vgProject 3582 (by decide +kernel) psaf) (I (vgProject 3582 (by decide +kernel) psbb) (I (vgProject 3582 (by decide +kernel) psbu) (I (vgProject 3582 (by decide +kernel) psdm) (I (vgProject 3582 (by decide +kernel) psbx) (I (vgIso 56922213696 3582 (vgSwaps 12 0x5466c85c888848958928984b7147948da81a) (by decide +kernel) psaw) (I (vgProject 3582 (by decide +kernel) psjx) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pskq : V 1056698240 (B 3998) 8 :=
  vgPack [(511305600,8),(784001920,8)] (I (vgProject 3998 (by decide +kernel) pskk) (I (vgProject 3998 (by decide +kernel) psdt) a4)) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psks : V 67628691328 (B 4030) 10 :=
  vgPack [(66588503936,10),(49404373888,9),(1056698240,9),(58902408576,9),(67612438400,9),(511305600,8),(15270993920,7),(28360312448,7),(28360417280,7),(30541874944,7),(30541987840,7)] (I (vgProject 4030 (by decide +kernel) psbe) (I (vgProject 4030 (by decide +kernel) psar) (I (vgProject 4030 (by decide +kernel) pskq) (I (vgProject 4030 (by decide +kernel) pskb) (I (vgProject 4030 (by decide +kernel) psdd) (I (vgProject 4030 (by decide +kernel) pskk) (I (vgProject 4030 (by decide +kernel) pshu) (I (vgProject 4030 (by decide +kernel) psju) (I (vgIso 28360417280 4030 (vgSwaps 6 0x3483c940a51369981f) (by decide +kernel) psaw) (I (vgProject 4030 (by decide +kernel) psaw) (I (vgProject 4030 (by decide +kernel) psee) a4))))))))))) rfl (by decide +kernel)
lemma pskw : V 32715696030 (B 1975) 7 :=
  vgPack [(30534649628,7),(32715694110,7)] (I (vgProject 1975 (by decide +kernel) psgf) (I (vgProject 1975 (by decide +kernel) psfg) a4)) rfl (by decide +kernel)
lemma psla : V 58888252854 (B 3511) 6 :=
  vgPack [(56707206452,6)] (I (vgIso 56707206452 3511 (vgSwaps 7 0x1425c858a50b44e75a8e0) (by decide +kernel) pshc) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslc : V 33806219231 (B 2039) 9 :=
  vgPack [(31625172829,9),(33806219200,9),(29444015835,8),(32715696030,8),(24696157655,7),(25082032151,7),(16357848015,7)] (I (vgIso 31625172829 2039 (vgSwaps 12 0xc01425465c848958a3cc44e6d875a85e8e0) (by decide +kernel) pshj) (I (vgProject 2039 (by decide +kernel) pskc) (I (vgIso 29444015835 2039 (vgSwaps 16 0x2805008815c140358420680760738978b6cd8517137d98d9) (by decide +kernel) psbb) (I (vgProject 2039 (by decide +kernel) pskw) (I (vgIso 24696157655 2039 (vgSwaps 12 0x2401c16412c22847046c67483cc44e85e8e0) (by decide +kernel) pscv) (I (vgIso 25082032151 2039 (vgSwaps 10 0x2401c12c22843cc44e6d875a85e8e0) (by decide +kernel) pscv) (I (vgIso 16357848015 2039 (vgSwaps 14 0x1401037466477c768880870984a78b44c40f8d889b) (by decide +kernel) psla) a4))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psld : V 68702961663 (B 4087) 10 :=
  vgPack [(66521915261,10),(33806219231,10)] (I (vgProject 4087 (by decide +kernel) psim) (I (vgProject 4087 (by decide +kernel) pslc) a4)) rfl (by decide +kernel)
lemma psle : V 29451093723 (B 1787) 9 :=
  Z (xs := (vgSwaps 4 52790537499652)) (by decide +kernel) psjv
lemma pslf : V 33294125023 (B 2027) 9 :=
  Z (xs := (vgSwaps 5 216230040507790340)) (by decide +kernel) psjz
lemma pslg : V 46903593707 (B 2811) 9 :=
  Z (xs := (vgSwaps 4 52790537499717)) (by decide +kernel) psdy
lemma psli : V 63366237947 (B 3819) 9 :=
  Z (xs := (vgSwaps 5 216230041598575685)) (by decide +kernel) psfq
set_option maxRecDepth 8192 in
lemma psll : V 16361780175 (B 1023) 9 :=
  vgPack [(16110121935,9),(16361718735,9)] (I (vgProject 1023 (by decide +kernel) pset) (I (vgIso 16361718735 1023 (vgSwaps 4 52790537233347) (by decide +kernel) psec) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslm : V 32723560320 (B 1982) 8 :=
  vgPack [(30541989632,8),(511305600,8)] (I (vgProject 1982 (by decide +kernel) psef) (I (vgProject 1982 (by decide +kernel) pskk) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslo : V 32723560350 (B 1983) 9 :=
  vgPack [(32723437470,9),(32723558430,9)] (I (vgIso 32723437470 1983 (vgSwaps 4 57258394006532) (by decide +kernel) pslm) (I (vgProject 1983 (by decide +kernel) psfh) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslq : V 42540628455 (B 2559) 9 :=
  vgPack [(41886317031,9),(42540468711,9)] (I (vgProject 2559 (by decide +kernel) psfi) (I (vgIso 42540468711 2559 (vgSwaps 4 52790537233477) (by decide +kernel) psed) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslr : V 50176125870 (B 3007) 9 :=
  vgPack [(49404185518,9)] (I (vgProject 3007 (by decide +kernel) pscl) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslt : V 64340868800 (B 3830) 8 :=
  vgPack [(29444126400,8),(62159822400,8)] (I (vgProject 3830 (by decide +kernel) psjp) (I (vgIso 62159822400 3830 (vgSwaps 12 0x20628938c40f7946d58957168567578d7818) (by decide +kernel) psay) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pslu : V 68702961600 (B 4086) 9 :=
  vgPack [(33806219200,9),(64340868800,9)] (I (vgProject 4086 (by decide +kernel) pskc) (I (vgProject 4086 (by decide +kernel) pslt) a4)) rfl (by decide +kernel)
abbrev pllw : List (ℕ × ℕ) := [(48330181440,8),(55629840435,9),(66588503936,10),(28998219456,9),(596523200,7),(53435436145,7),(55630052544,10),(7866270,7),(15270936590,7),(28998108891,9),(27262977625,7),(49404185518,9),(67612184510,9),(51266911215,12),(64356335355,12),(68719218687,12),(68719476672,12),(66537906045,12),(68719472703,12),(55630052595,11),(67662254079,11),(67662512064,11),(68719214655,11),(68719472640,11),(33814218719,11),(51266718703,11),(59992968695,11),(64356093691,11),(64356335296,11),(66537656189,11),(67628437438,11),(51266911168,11),(66537905984,11),(33814345664,11),(67628691328,11),(64356331579,11),(59993193920,11),(50478382063,11),(68702961663,11),(29451093723,10),(33294125023,10),(46903593707,10),(50478189551,10),(50478382016,10),(55629843699,10),(63366237947,10),(63366479552,10),(64356089915,10),(64356093632,10),(64356331520,10),(66588250046,10),(29451204288,10),(66537656128,10),(33294251968,10),(46903769792,10),(55630049331,10),(16361780175,10),(31632775005,10),(32723560350,10),(42540628455,10),(49085340525,10),(50176125870,10),(62174764665,10),(68702703615,10)]
abbrev pilw : List J := (l6 68719476735 9938394685 pllw (B 4095))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pclw : d6 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 0x9ce739ce739ce739ce739ce739ce739ca5294a5294a5294a5294a52946318c634a5a96b4ed6a4e95 13 pllw = true := by decide +kernel
abbrev prlw : List g7 := u7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 0x9ce739ce739ce739ce739ce739ce739ca5294a5294a5294a5294a52946318c634a5a96b4ed6a4e95 13 (B 4095) 68719476735 pilw
abbrev pflw (st : g7) : Bool := !k8 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 13 true st.ls st.pz st.ws
abbrev pxrlw : List (Bool × g7) := prlw.flatMap (fun s => u9 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 12 (true,s))
abbrev pxflw (p : Bool × g7) : Bool := !k8 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 12 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_0 : (pxrlw.take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_1 : ((pxrlw.drop 8).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_2 : ((pxrlw.drop 16).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_3 : ((pxrlw.drop 24).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_4 : ((pxrlw.drop 32).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_5 : ((pxrlw.drop 40).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_6 : ((pxrlw.drop 48).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_7 : ((pxrlw.drop 56).take 8).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh334_8 : (pxrlw.drop 64).all pxflw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxlw : pxrlw.all pxflw = true :=
  Xz vgCh334_0 (y6 vgCh334_1 (y6 vgCh334_2 (y6 vgCh334_3 (y6 vgCh334_4 (y6 vgCh334_5 (y6 vgCh334_6 (y6 vgCh334_7 (vgCh334_8))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma polw : prlw.all pflw = true :=
  Eg 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 10 prlw (by decide +kernel) pxlw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pslw : U 68719476735 (B 4095) 13 (B 4095) :=
  c0 (A := B 4095) pclw (I (vgProject 4095 (by decide +kernel) psf) (I (vgProject 4095 (by decide +kernel) psag) (I (vgProject 4095 (by decide +kernel) psbe) (I (vgProject 4095 (by decide +kernel) psbr) (I (vgIso 596523200 4095 (vgSwaps 6 0x20638c5128187d98dd) (by decide +kernel) psao) (I (vgProject 4095 (by decide +kernel) psbt) (I (vgProject 4095 (by decide +kernel) pscg) (I (vgProject 4095 (by decide +kernel) psch) (I (vgProject 4095 (by decide +kernel) psci) (I (vgIso 28998108891 4095 (vgSwaps 4 52790537499652) (by decide +kernel) psbr) (I (vgIso 27262977625 4095 (vgSwaps 11 0x3804033c42062897946d5895716856818) (by decide +kernel) psas) (I (vgProject 4095 (by decide +kernel) pscl) (I (vgIso 67612184510 4095 (vgSwaps 5 234530381850756165) (by decide +kernel) psdd) (I (vgProject 4095 (by decide +kernel) psfp) (I (vgProject 4095 (by decide +kernel) pshr) (I (vgIso 68719218687 4095 (vgSwaps 6 0x3003413823c3404445) (by decide +kernel) pshy) (I (vgProject 4095 (by decide +kernel) pshy) (I (vgProject 4095 (by decide +kernel) psiv) (I (vgProject 4095 (by decide +kernel) psjk) (I (vgProject 4095 (by decide +kernel) psjm) (I (vgIso 67662254079 4095 (vgSwaps 6 0x3003413823c3404445) (by decide +kernel) pshs) (I (vgProject 4095 (by decide +kernel) pshs) (I (vgProject 4095 (by decide +kernel) psiw) (I (vgProject 4095 (by decide +kernel) pshx) (I (vgIso 33814218719 4095 (vgSwaps 5 216230040507790340) (by decide +kernel) pskl) (I (vgProject 4095 (by decide +kernel) psej) (I (vgIso 59992968695 4095 (vgSwaps 5 216230040508056645) (by decide +kernel) psko) (I (vgProject 4095 (by decide +kernel) psfz) (I (vgProject 4095 (by decide +kernel) psfy) (I (vgProject 4095 (by decide +kernel) psid) (I (vgIso 67628437438 4095 (vgSwaps 5 234530381850756165) (by decide +kernel) psks) (I (vgProject 4095 (by decide +kernel) psei) (I (vgProject 4095 (by decide +kernel) psic) (I (vgProject 4095 (by decide +kernel) pskl) (I (vgProject 4095 (by decide +kernel) psks) (I (vgProject 4095 (by decide +kernel) pshq) (I (vgProject 4095 (by decide +kernel) psko) (I (vgProject 4095 (by decide +kernel) psfo) (I (vgProject 4095 (by decide +kernel) psld) (I (vgProject 4095 (by decide +kernel) psle) (I (vgProject 4095 (by decide +kernel) pslf) (I (vgProject 4095 (by decide +kernel) pslg) (I (vgIso 50478189551 4095 (vgSwaps 5 216230040507790405) (by decide +kernel) psdo) (I (vgProject 4095 (by decide +kernel) psdo) (I (vgProject 4095 (by decide +kernel) psjl) (I (vgProject 4095 (by decide +kernel) psli) (I (vgProject 4095 (by decide +kernel) psfq) (I (vgProject 4095 (by decide +kernel) psga) (I (vgProject 4095 (by decide +kernel) psfx) (I (vgProject 4095 (by decide +kernel) psgb) (I (vgIso 66588250046 4095 (vgSwaps 5 234530381850756165) (by decide +kernel) psbe) (I (vgProject 4095 (by decide +kernel) psjv) (I (vgProject 4095 (by decide +kernel) psfw) (I (vgProject 4095 (by decide +kernel) psjz) (I (vgProject 4095 (by decide +kernel) psdy) (I (vgProject 4095 (by decide +kernel) psgy) (I (vgProject 4095 (by decide +kernel) psll) (I (vgProject 4095 (by decide +kernel) psij) (I (vgProject 4095 (by decide +kernel) pslo) (I (vgProject 4095 (by decide +kernel) pslq) (I (vgProject 4095 (by decide +kernel) psik) (I (vgProject 4095 (by decide +kernel) pslr) (I (vgProject 4095 (by decide +kernel) psii) (I (vgIso 68702703615 4095 (vgSwaps 6 0x3003413823c3404445) (by decide +kernel) pslu) a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) polw
lemma pslx : V 22906404864 (B 1392) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psly : V 20724842496 (B 1264) 5 :=
  Z (xs := (vgSwaps 3 21800523807)) (by decide +kernel) pslx
lemma pslz : V 8726249472 (B 24) 1 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psmc : V 20724920320 (B 1268) 7 :=
  vgPack [(20724842496,6),(34086912,2),(2148016128,2)] (I (vgProject 1268 (by decide +kernel) psly) (I (vgIso 34086912 1268 (vgSwaps 3 22775412441) (by decide +kernel) pslz) (I (vgIso 2148016128 1268 (vgSwaps 3 22775412699) (by decide +kernel) pslz) a4))) rfl (by decide +kernel)
lemma psme : V 30534647808 (B 1840) 5 :=
  Z (xs := (vgSwaps 5 364308839390873694)) (by decide +kernel) pslx
lemma psmf : V 32715694080 (B 1968) 6 :=
  vgPack [(30534647808,6)] (I (vgProject 1968 (by decide +kernel) psme) a4) rfl (by decide +kernel)
lemma psmi : V 9586944 (B 270) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psml : V 13089374208 (B 792) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psmo : V 28353601536 (B 1712) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psmq : V 9666036288 (B 586) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psms : V 374956032 (B 1428) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psmv : V 872631552 (B 1302) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
abbrev plmx : List (ℕ × ℕ) := [(869007411,8),(54539059250,7),(851968050,6),(18538823697,5),(18543280128,5),(20719861760,5),(53435432960,5),(53700198450,5),(13107250,4),(323747859,4),(834928689,4),(20406075411,4)]
abbrev pimx : List J := (l6 55629840435 1347158065 plmx (B 2297))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcmx : d6 55629840435 1347158065 54282682370 18446744073709551615 595056260442243600 781011306362326609 9 plmx = true := by decide +kernel
abbrev prmx : List g7 := u7 18446744073709551615 595056260442243600 781011306362326609 9 [] 55629840435 pimx
abbrev pfmx (st : g7) : Bool := !k8 55629840435 1347158065 54282682370 18446744073709551615 595056260442243600 9 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh361_0 : (prmx.take 1).all pfmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh361_1 : ((prmx.drop 1).take 2).all pfmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh361_2 : (prmx.drop 3).all pfmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pomx : prmx.all pfmx = true :=
  Xz vgCh361_0 (y6 vgCh361_1 (vgCh361_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psmx : V 55629840435 (B 2297) 9 :=
  d7 (A := B 2297) pcmx (I (vgIso 869007411 2297 (vgSwaps 9 0x3006013414844047857138977dd) (by decide +kernel) psmc) (I (vgIso 54539059250 2297 (vgSwaps 12 0x6c13c48455cd88d4ce70e5906998d97d981d) (by decide +kernel) psmf) (I (vgIso 851968050 2297 (vgSwaps 8 0x60148478571351389769981d) (by decide +kernel) pslx) (I (vgIso 18538823697 2297 (vgSwaps 6 0x38044460870b794897) (by decide +kernel) psmi) (I (vgIso 18543280128 2297 (vgSwaps 6 0x60870b48e591794897) (by decide +kernel) psmi) (I (vgIso 20719861760 2297 (vgSwaps 6 0x7946156d97da85c8a0) (by decide +kernel) psml) (I (vgIso 53435432960 2297 (vgSwaps 6 0x7946158da75b85c8a0) (by decide +kernel) psml) (I (vgIso 53700198450 2297 (vgSwaps 9 0x6c13c48455cd88d5907138d97d9) (by decide +kernel) psmo) (I (vgIso 13107250 2297 (vgSwaps 6 0x1817844854c95d5856) (by decide +kernel) psmq) (I (vgIso 323747859 2297 (vgSwaps 6 0x38068150460d490713) (by decide +kernel) psms) (I (vgIso 834928689 2297 (vgSwaps 9 0x4005845047054c560d48e697759) (by decide +kernel) psms) (I (vgIso 20406075411 2297 (vgSwaps 9 0x2802012c44ce4905917da79c89d) (by decide +kernel) psmv) a4)))))))))))) pomx
lemma psmz : V 15036113792 (B 938) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psna : V 32220241920 (B 1960) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psnb : V 32220243840 (B 1962) 8 :=
  vgPack [(7989120,7),(15036113792,7),(32220241920,7),(30072227584,7),(27924209664,6)] (I (vgProject 1962 (by decide +kernel) psat) (I (vgProject 1962 (by decide +kernel) psmz) (I (vgProject 1962 (by decide +kernel) psna) (I (vgProject 1962 (by decide +kernel) psas) (I (vgProject 1962 (by decide +kernel) psbk) a4))))) rfl (by decide +kernel)
lemma psnc : V 16110121920 (B 1002) 8 :=
  Z (xs := (vgSwaps 7 0x8867c780884978a40c592)) (by decide +kernel) psnb
lemma psnd : V 30072225792 (B 1832) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psng : V 158080 (B 390) 2 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psni : V 153920 (B 326) 2 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psnl : V 30541987840 (B 1848) 7 :=
  vgPack [(30534647808,6),(30072225792,5),(12888096768,4),(25776193536,4),(26172555264,4),(204521472,3),(409042944,3),(21810462720,3)] (I (vgProject 1848 (by decide +kernel) psme) (I (vgProject 1848 (by decide +kernel) psnd) (I (vgIso 12888096768 1848 (vgSwaps 5 578216226929042706) (by decide +kernel) psmq) (I (vgIso 25776193536 1848 (vgSwaps 6 0x88654658978f850490) (by decide +kernel) psmq) (I (vgProject 1848 (by decide +kernel) psv) (I (vgIso 204521472 1848 (vgSwaps 6 0x6c75483cb68d44e50e) (by decide +kernel) psng) (I (vgIso 409042944 1848 (vgSwaps 6 0x5466c83cb58c70e450) (by decide +kernel) psni) (I (vgIso 21810462720 1848 (vgSwaps 6 0x80768870b38b88d450) (by decide +kernel) psng) a4)))))))) rfl (by decide +kernel)
lemma psnm : V 14180155392 (B 856) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psno : V 511303680 (B 1940) 6 :=
  vgPack [(238608384,6)] (I (vgIso 238608384 1940 (vgSwaps 9 0x54d80d48e50f78f8536586d8698) (by decide +kernel) psnm) a4) rfl (by decide +kernel)
lemma psnp : V 511303680 (B 1944) 6 :=
  Z (xs := (vgSwaps 5 382050487057843929)) (by decide +kernel) psno
set_option maxRecDepth 8192 in
lemma psnq : V 32723558400 (B 1976) 8 :=
  vgPack [(30541987840,8),(511303680,7),(15270993920,7),(32715694080,7),(32220241920,7)] (I (vgProject 1976 (by decide +kernel) psnl) (I (vgProject 1976 (by decide +kernel) psnp) (I (vgProject 1976 (by decide +kernel) pshu) (I (vgProject 1976 (by decide +kernel) psmf) (I (vgProject 1976 (by decide +kernel) psna) a4))))) rfl (by decide +kernel)
lemma psnr : V 41886316992 (B 2538) 8 :=
  Z (xs := (vgSwaps 12 0x8867c764780868884b40c44f5925d58db79c)) (by decide +kernel) psnq
lemma psns : V 3994560 (B 970) 6 :=
  Z (xs := (vgSwaps 8 0x8067c788884938c40c512592)) (by decide +kernel) psna
lemma psnu : V 41876093376 (B 2530) 6 :=
  Z (xs := (vgSwaps 8 0x6c664768870b3cc45085e8e2)) (by decide +kernel) psmf
lemma psnv : V 31632654336 (B 1904) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psnx : V 50478382016 (B 3050) 10 :=
  vgPack [(16110121920,9),(41886316992,9),(48330365760,9),(49404373888,9),(46182349504,9),(3994560,7),(10385856,7),(11451072,7),(16110120960,7),(41876093376,7),(46182346752,7),(49404370944,7),(12249984,7)] (I (vgProject 3050 (by decide +kernel) psnc) (I (vgProject 3050 (by decide +kernel) psnr) (I (vgProject 3050 (by decide +kernel) psdn) (I (vgProject 3050 (by decide +kernel) psar) (I (vgProject 3050 (by decide +kernel) psdk) (I (vgProject 3050 (by decide +kernel) psns) (I (vgIso 10385856 3050 (vgSwaps 10 0x8067c788884b38c40c44f5125925d5) (by decide +kernel) psna) (I (vgProject 3050 (by decide +kernel) psdg) (I (vgProject 3050 (by decide +kernel) pshw) (I (vgProject 3050 (by decide +kernel) psnu) (I (vgProject 3050 (by decide +kernel) psdj) (I (vgIso 49404370944 3050 (vgSwaps 12 0x54d88d48e58f5117918537138176178da7db) (by decide +kernel) psnv) (I (vgProject 3050 (by decide +kernel) psai) a4))))))))))))) rfl (by decide +kernel)
lemma psnz : V 30534649600 (B 1842) 7 :=
  Z (xs := (vgSwaps 10 0x34830940a58a4ce48f6d869985e81f)) (by decide +kernel) psmc
lemma psoa : V 32212379520 (B 1954) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psob : V 637692288 (B 406) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psod : V 620910912 (B 342) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psof : V 2496 (B 448) 2 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psoh : V 32715696000 (B 1970) 8 :=
  vgPack [(30534649600,8),(32715694080,7),(28353601536,5),(32212379520,5),(234939264,4),(369190272,4),(4362092800,3)] (I (vgProject 1970 (by decide +kernel) psnz) (I (vgProject 1970 (by decide +kernel) psmf) (I (vgProject 1970 (by decide +kernel) psmo) (I (vgProject 1970 (by decide +kernel) psoa) (I (vgIso 234939264 1970 (vgSwaps 6 0x6873892c974d6cd44f) (by decide +kernel) psob) (I (vgIso 369190272 1970 (vgSwaps 9 0x64668620660730a70b38b74d450) (by decide +kernel) psod) (I (vgIso 4362092800 1970 (vgSwaps 4 141158502658955) (by decide +kernel) psof) a4))))))) rfl (by decide +kernel)
lemma psoi : V 238608384 (B 920) 5 :=
  Z (xs := (vgSwaps 7 0x80d78e84f4d2512658698)) (by decide +kernel) psnm
lemma psoj : V 39728601408 (B 358) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psol : V 13089424128 (B 826) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
abbrev plom : List (ℕ × ℕ) := [(32723558400,9),(32220243840,9),(32715696000,9),(30541987840,8),(7989120,7),(30072227584,7),(3728256,6),(238608384,6),(443129856,6),(15036112896,6),(27924209664,6),(13089424128,6)]
abbrev piom : List J := (l6 32723560320 8864253440 plom (B 1978))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcom : d6 32723560320 8864253440 23859306880 0xfffffffffffffffffffffffff 595056260442243600 743820325518132785 10 plom = true := by decide +kernel
abbrev prom : List g7 := u7 0xfffffffffffffffffffffffff 595056260442243600 743820325518132785 10 [] 32723560320 piom
abbrev pfom (st : g7) : Bool := !k8 32723560320 8864253440 23859306880 0xfffffffffffffffffffffffff 595056260442243600 10 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh402_0 : (prom.take 2).all pfom = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh402_1 : (prom.drop 2).all pfom = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poom : prom.all pfom = true :=
  Xz vgCh402_0 (vgCh402_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psom : V 32723560320 (B 1978) 10 :=
  d7 (A := B 1978) pcom (I (vgProject 1978 (by decide +kernel) psnq) (I (vgProject 1978 (by decide +kernel) psnb) (I (vgProject 1978 (by decide +kernel) psoh) (I (vgProject 1978 (by decide +kernel) psnl) (I (vgProject 1978 (by decide +kernel) psat) (I (vgProject 1978 (by decide +kernel) psas) (I (vgProject 1978 (by decide +kernel) psah) (I (vgProject 1978 (by decide +kernel) psoi) (I (vgIso 443129856 1978 (vgSwaps 9 0x5466c83cb58c8cd70e450793819) (by decide +kernel) psoj) (I (vgProject 1978 (by decide +kernel) psap) (I (vgProject 1978 (by decide +kernel) psbk) (I (vgProject 1978 (by decide +kernel) psol) a4)))))))))))) poom
lemma psoo : V 22548665664 (B 1378) 5 :=
  Z (xs := (vgSwaps 6 0x60668870a48c50e590)) (by decide +kernel) pslx
lemma psop : V 22900985856 (B 1392) 5 :=
  Z (xs := (vgSwaps 3 19533981072)) (by decide +kernel) pslx
lemma psoq : V 23997276160 (B 1460) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psos : V 31625172800 (B 1906) 8 :=
  vgPack [(30534649600,8),(27263080000,7),(22548665664,6),(22900985856,6),(14176801600,6)] (I (vgProject 1906 (by decide +kernel) psnz) (I (vgProject 1906 (by decide +kernel) psie) (I (vgProject 1906 (by decide +kernel) psoo) (I (vgProject 1906 (by decide +kernel) psop) (I (vgIso 14176801600 1906 (vgSwaps 12 0x6867c664870950c60d80d4ce78e58f85089b) (by decide +kernel) psoq) a4))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psot : V 31632774976 (B 1914) 9 :=
  vgPack [(31625172800,9)] (I (vgProject 1914 (by decide +kernel) psos) a4) rfl (by decide +kernel)
lemma psou : V 47256357632 (B 2858) 7 :=
  Z (xs := (vgSwaps 12 0x54888858950b84b70b3ce40e44e8176d78da)) (by decide +kernel) psnl
lemma psov : V 47994555136 (B 2874) 8 :=
  vgPack [(47256357632,8)] (I (vgProject 2874 (by decide +kernel) psou) a4) rfl (by decide +kernel)
lemma psow : V 40359057728 (B 2426) 8 :=
  Z (xs := (vgSwaps 10 0x5465c848950b3cc44e6d875a85e8e0)) (by decide +kernel) psov
lemma psox : V 30541989632 (B 1850) 8 :=
  vgPack [(30534649600,8)] (I (vgProject 1850 (by decide +kernel) psnz) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psoz : V 57811623232 (B 3450) 9 :=
  vgPack [(40359057728,9),(53448481856,9)] (I (vgProject 3450 (by decide +kernel) psow) (I (vgIso 53448481856 3450 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psox) a4)) rfl (by decide +kernel)
lemma pspa : V 62174764608 (B 3706) 9 :=
  Z (xs := (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0)) (by decide +kernel) psot
lemma pspb : V 65447120640 (B 3898) 9 :=
  Z (xs := (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0)) (by decide +kernel) psoz
set_option maxRecDepth 8192 in
lemma pspd : V 65514495808 (B 3946) 9 :=
  vgPack [(48330365760,9),(22548665664,6),(60144451584,6)] (I (vgProject 3946 (by decide +kernel) psdn) (I (vgProject 3946 (by decide +kernel) psoo) (I (vgIso 60144451584 3946 (vgSwaps 8 0x48f59071051161569785e8e0) (by decide +kernel) pslx) a4))) rfl (by decide +kernel)
lemma pspe : V 53435636800 (B 3186) 7 :=
  Z (xs := (vgSwaps 9 0x54658a50b3cc44e6d875a85e8e0)) (by decide +kernel) psnl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pspg : V 66537905984 (B 3962) 11 :=
  vgPack [(31632774976,10),(57811623232,10),(62174764608,10),(65447120640,10),(65514495808,10),(48330365760,9),(30534649600,8),(53435636800,8),(53448478720,8),(30541987840,8)] (I (vgProject 3962 (by decide +kernel) psot) (I (vgProject 3962 (by decide +kernel) psoz) (I (vgProject 3962 (by decide +kernel) pspa) (I (vgProject 3962 (by decide +kernel) pspb) (I (vgProject 3962 (by decide +kernel) pspd) (I (vgProject 3962 (by decide +kernel) psdn) (I (vgProject 3962 (by decide +kernel) psnz) (I (vgProject 3962 (by decide +kernel) pspe) (I (vgIso 53448478720 3962 (vgSwaps 6 0x48c5cd5904d17598df) (by decide +kernel) psmc) (I (vgProject 3962 (by decide +kernel) psnl) a4)))))))))) rfl (by decide +kernel)
lemma pspl : V 32715696000 (B 950) 7 :=
  vgPack [(30534649600,7)] (I (vgIso 30534649600 950 (vgSwaps 12 0x6886483897094c950a80d6cd40f58f84f895) (by decide +kernel) psno) a4) rfl (by decide +kernel)
lemma pspo : V 47256354816 (B 2856) 5 :=
  Z (xs := (vgSwaps 9 0x58e48f51171161569785e8a08e0)) (by decide +kernel) pslx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pspp : V 51266908160 (B 3064) 9 :=
  vgPack [(50478379008,8),(16361779200,8),(42540625920,8),(46903767040,8),(238608384,6),(596520960,6),(47256354816,6)] (I (vgProject 3064 (by decide +kernel) pseg) (I (vgProject 3064 (by decide +kernel) pseb) (I (vgIso 42540625920 3064 (vgSwaps 16 0x8c76877486487c880850978a38a40c88d60d48f7118536d7) (by decide +kernel) pspl) (I (vgProject 3064 (by decide +kernel) psdv) (I (vgProject 3064 (by decide +kernel) psoi) (I (vgIso 596520960 3064 (vgSwaps 7 0x78c80d8515135d569975b) (by decide +kernel) psnm) (I (vgProject 3064 (by decide +kernel) pspo) a4))))))) rfl (by decide +kernel)
lemma pspt : V 22554084672 (B 1378) 5 :=
  Z (xs := (vgSwaps 3 25877317386)) (by decide +kernel) pslx
lemma pspu : V 22906406208 (B 1394) 6 :=
  vgPack [(22554084672,6)] (I (vgProject 1394 (by decide +kernel) pspt) a4) rfl (by decide +kernel)
lemma pspx : V 41876093376 (B 486) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pspz : V 40358906176 (B 2418) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psqc : V 65446874880 (B 2874) 8 :=
  vgPack [(1022365440,7),(30541874944,7),(56720624896,7),(65431146240,7),(65446871040,7),(60144225792,6)] (I (vgIso 1022365440 2874 (vgSwaps 12 0x5468886c828958948970b50b78b61781a75a) (by decide +kernel) pspu) (I (vgProject 2874 (by decide +kernel) psaw) (I (vgIso 56720624896 2874 (vgSwaps 11 0x6c83ca84b5cd88d50e70e5907598198df) (by decide +kernel) psmf) (I (vgIso 65431146240 2874 (vgSwaps 12 0x6c668734874830944a38b70b85e89f8df81f) (by decide +kernel) pspx) (I (vgIso 65446871040 2874 (vgSwaps 11 0x5466c884b59279471461789781a8da75a) (by decide +kernel) pspz) (I (vgIso 60144225792 2874 (vgSwaps 9 0x5465c830944a38b58b85e8a08e0) (by decide +kernel) psoj) a4)))))) rfl (by decide +kernel)
lemma psqe : V 7989120 (B 1930) 6 :=
  vgPack [(3728256,6)] (I (vgProject 1930 (by decide +kernel) psah) a4) rfl (by decide +kernel)
lemma psqg : V 54539062400 (B 2234) 6 :=
  Z (xs := (vgSwaps 12 0x6c73ca84b5cd88d4ce70e5906998d97d981d)) (by decide +kernel) psmf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psql : V 55629843699 (B 2299) 10 :=
  vgPack [(55629840435,10),(869010675,9),(55629843648,9),(13372659,7),(52626197617,7),(53435436145,7),(54539062400,7),(55616474304,7),(834931776,6),(20401095891,6),(20406076608,6)] (I (vgProject 2299 (by decide +kernel) psmx) (I (vgIso 869010675 2299 (vgSwaps 15 0x2406c13c484560720730a48a78b4ce70e59089769981d) (by decide +kernel) psos) (I (vgIso 55629843648 2299 (vgSwaps 13 0x5465c720748958a50b4cb6d875969985e8df81f) (by decide +kernel) psqc) (I (vgProject 2299 (by decide +kernel) psjf) (I (vgIso 52626197617 2299 (vgSwaps 12 0x5803804042853c55468c75c82c988d512793) (by decide +kernel) psqe) (I (vgProject 2299 (by decide +kernel) psbt) (I (vgProject 2299 (by decide +kernel) psqg) (I (vgIso 55616474304 2299 (vgSwaps 9 0x60720748a78b71489769981d7dd) (by decide +kernel) pspz) (I (vgIso 834931776 2299 (vgSwaps 8 0x60668648a70a50a78b89781d) (by decide +kernel) pslx) (I (vgIso 20401095891 2299 (vgSwaps 9 0x4806017845045466c784a7da8a0) (by decide +kernel) psnm) (I (vgIso 20406076608 2299 (vgSwaps 7 0x2072ca48c4ce59181f8e2) (by decide +kernel) psoj) a4))))))))))) rfl (by decide +kernel)
lemma psqm : V 64356331520 (B 3832) 10 :=
  Z (xs := (vgSwaps 19 0x4005804803418815c16013044457054c57855466c73ca84b7d98d9759)) (by decide +kernel) psql
lemma psqn : V 55630049280 (B 3320) 9 :=
  Z (xs := (vgSwaps 15 0x4005804803418815c16013044457054c57857d98d9759)) (by decide +kernel) psmx
lemma psqp : V 47994552320 (B 2872) 6 :=
  vgPack [(47256354816,6)] (I (vgProject 2872 (by decide +kernel) pspo) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psqs : V 57797729600 (B 3442) 8 :=
  vgPack [(53435636800,8),(40349358400,7),(22548665664,6),(22900985856,6),(56707206400,6)] (I (vgProject 3442 (by decide +kernel) pspe) (I (vgIso 40349358400 3442 (vgSwaps 12 0x8065c68c854884b38c44c3cc7946987586d8) (by decide +kernel) psqp) (I (vgProject 3442 (by decide +kernel) psoo) (I (vgProject 3442 (by decide +kernel) psop) (I (vgIso 56707206400 3442 (vgSwaps 10 0x34840a58a38b4cb5117596998df81f) (by decide +kernel) psoq) a4))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psqu : V 66537902080 (B 3960) 9 :=
  vgPack [(62174760960,9),(65447116800,9)] (I (vgIso 62174760960 3960 (vgSwaps 10 0x5465c848958a3cc44e6d875a85e8e0) (by decide +kernel) psos) (I (vgIso 65447116800 3960 (vgSwaps 10 0x5465c858a50b3cc44e6d875a85e8e0) (by decide +kernel) psqs) a4)) rfl (by decide +kernel)
lemma psqv : V 33294249984 (B 2024) 7 :=
  vgPack [(16110120960,7),(32220241920,7)] (I (vgProject 2024 (by decide +kernel) pshw) (I (vgProject 2024 (by decide +kernel) psna) a4)) rfl (by decide +kernel)
lemma psqx : V 28360312474 (B 699) 7 :=
  vgPack [(27924104858,7)] (I (vgIso 27924104858 699 (vgSwaps 9 0x8015033848873475893c940a853) (by decide +kernel) psna) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psqz : V 68719472640 (B 4088) 11 :=
  vgPack [(64356331520,11),(55630049280,10),(66537902080,10),(51266908160,10),(32723558400,9),(33294249984,8),(66588499968,8),(511303680,7)] (I (vgProject 4088 (by decide +kernel) psqm) (I (vgProject 4088 (by decide +kernel) psqn) (I (vgProject 4088 (by decide +kernel) psqu) (I (vgProject 4088 (by decide +kernel) pspp) (I (vgProject 4088 (by decide +kernel) psnq) (I (vgProject 4088 (by decide +kernel) psqv) (I (vgIso 66588499968 4088 (vgSwaps 12 0x8015033843478873c958940a7118536d78d9) (by decide +kernel) psqx) (I (vgProject 4088 (by decide +kernel) psnp) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psra : V 68719476672 (B 4090) 12 :=
  vgPack [(68719472640,12)] (I (vgProject 4090 (by decide +kernel) psqz) a4) rfl (by decide +kernel)
lemma psrc : V 68719214655 (B 4088) 11 :=
  Z (xs := (vgSwaps 6 0x3003413823c3404445)) (by decide +kernel) psqz
set_option maxRecDepth 8192 in
lemma psrd : V 16361780160 (B 1018) 9 :=
  vgPack [(16110121920,9)] (I (vgProject 1018 (by decide +kernel) psnc) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psre : V 33806219200 (B 2034) 9 :=
  vgPack [(31625172800,9),(32715696000,9)] (I (vgProject 2034 (by decide +kernel) psos) (I (vgProject 2034 (by decide +kernel) psoh) a4)) rfl (by decide +kernel)
lemma psrh : V 25088061440 (B 1528) 7 :=
  vgPack [(25082032128,7)] (I (vgIso 25082032128 1528 (vgSwaps 3 16314632286) (by decide +kernel) psmf) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psri : V 33814345664 (B 2042) 11 :=
  vgPack [(32723560320,11),(16361780160,10),(29451204288,10),(31632774976,10),(33294251968,10),(33806219200,10),(30541987840,8),(8255424,8),(33294249984,8),(25088061440,8)] (I (vgProject 2042 (by decide +kernel) psom) (I (vgProject 2042 (by decide +kernel) psrd) (I (vgProject 2042 (by decide +kernel) psjv) (I (vgProject 2042 (by decide +kernel) psot) (I (vgProject 2042 (by decide +kernel) psjz) (I (vgProject 2042 (by decide +kernel) psre) (I (vgProject 2042 (by decide +kernel) psnl) (I (vgIso 8255424 2042 (vgSwaps 9 0x8067c788884978a38c40c512592) (by decide +kernel) psqv) (I (vgProject 2042 (by decide +kernel) psqv) (I (vgProject 2042 (by decide +kernel) psrh) a4)))))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psrk : V 51266911168 (B 3066) 11 :=
  vgPack [(50478382016,11)] (I (vgProject 3066 (by decide +kernel) psnx) a4) rfl (by decide +kernel)
lemma psrm : V 511305600 (B 1946) 7 :=
  vgPack [(7989120,7)] (I (vgProject 1946 (by decide +kernel) psat) a4) rfl (by decide +kernel)
lemma psrp : V 41449840640 (B 2484) 6 :=
  vgPack [(647651328,6)] (I (vgIso 647651328 2484 (vgSwaps 9 0x54d48e5117918538177586986d9) (by decide +kernel) psnm) a4) rfl (by decide +kernel)
lemma psrs : V 16357848000 (B 1010) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psrv : V 33806219200 (B 1526) 9 :=
  vgPack [(29444126400,8),(31625172800,8),(32715573120,7),(32715694080,7),(16357848000,7),(16106189760,6)] (I (vgProject 1526 (by decide +kernel) psjp) (I (vgIso 31625172800 1526 (vgSwaps 16 0x2066866466073897094c978950a30a80d6cd40f58f84f895) (by decide +kernel) psrm) (I (vgIso 32715573120 1526 (vgSwaps 12 0x6878c78087c864874850938a88d7118536d7) (by decide +kernel) psrp) (I (vgIso 32715694080 1526 (vgSwaps 10 0x8866477c768880884b40c44f8db79c) (by decide +kernel) pspx) (I (vgIso 16357848000 1526 (vgSwaps 6 0x80668738984c6cd7d8) (by decide +kernel) psrs) (I (vgIso 16106189760 1526 (vgSwaps 12 0x3468867c78076876484c940c70e78e58f854) (by decide +kernel) psoq) a4)))))) rfl (by decide +kernel)
lemma psrw : V 58902408576 (B 3514) 9 :=
  Z (xs := (vgSwaps 20 0x8c67c66466862066077478074c970938930a50a78b6cd5cd88d58f40f851)) (by decide +kernel) psrv
set_option maxRecDepth 8192 in
lemma psry : V 55616683200 (B 3314) 8 :=
  vgPack [(53435636800,8),(55616679936,7),(20401173696,5),(37581109440,5)] (I (vgProject 3314 (by decide +kernel) pspe) (I (vgIso 55616679936 3314 (vgSwaps 6 0x3cc44e6d875a85e8e0) (by decide +kernel) psmf) (I (vgProject 3314 (by decide +kernel) psbp) (I (vgProject 3314 (by decide +kernel) psbz) a4)))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psrz : V 59978776000 (B 3570) 9 :=
  vgPack [(57797729600,9),(55616683200,9)] (I (vgProject 3570 (by decide +kernel) psqs) (I (vgProject 3570 (by decide +kernel) psry) a4)) rfl (by decide +kernel)
lemma pssc : V 255652800 (B 986) 7 :=
  vgPack [(3994560,7)] (I (vgProject 986 (by decide +kernel) psns) a4) rfl (by decide +kernel)
lemma psse : V 42530404800 (B 2546) 7 :=
  vgPack [(41876093376,7)] (I (vgProject 2546 (by decide +kernel) psnu) a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pssf : V 59993193920 (B 3578) 11 :=
  vgPack [(55630049280,10),(58902408576,10),(59978776000,10),(39738300736,8),(14646720,8),(664697280,8),(25088061440,8),(42530404800,8)] (I (vgProject 3578 (by decide +kernel) psqn) (I (vgProject 3578 (by decide +kernel) psrw) (I (vgProject 3578 (by decide +kernel) psrz) (I (vgIso 39738300736 3578 (vgSwaps 10 0x88680868884b40c44f5925d58db79c) (by decide +kernel) psnl) (I (vgIso 14646720 3578 (vgSwaps 11 0x8067c788878a84b38c40c44f5125925d5) (by decide +kernel) psqv) (I (vgIso 664697280 3578 (vgSwaps 4 49015498299227) (by decide +kernel) pssc) (I (vgProject 3578 (by decide +kernel) psrh) (I (vgProject 3578 (by decide +kernel) psse) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pssh : V 64356335296 (B 3834) 11 :=
  vgPack [(64356331520,11)] (I (vgProject 3834 (by decide +kernel) psqm) a4) rfl (by decide +kernel)
lemma pssk : V 16510848 (B 3982) 7 :=
  vgPack [(7989120,7),(12249984,7)] (I (vgProject 3982 (by decide +kernel) psat) (I (vgProject 3982 (by decide +kernel) psai) a4)) rfl (by decide +kernel)
lemma pssl : V 50176122880 (B 3000) 7 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pssm : V 67628691328 (B 4026) 11 :=
  vgPack [(32723560320,11),(58902408576,10),(63265546240,9),(32715696000,9),(47256357632,8),(16510848,8),(784001920,8),(50176122880,8)] (I (vgProject 4026 (by decide +kernel) psom) (I (vgProject 4026 (by decide +kernel) psrw) (I (vgIso 63265546240 4026 (vgSwaps 13 0x3488883c958940a44b70b8535136d78d969981f) (by decide +kernel) psqc) (I (vgProject 4026 (by decide +kernel) psoh) (I (vgProject 4026 (by decide +kernel) psou) (I (vgProject 4026 (by decide +kernel) pssk) (I (vgProject 4026 (by decide +kernel) psdt) (I (vgProject 4026 (by decide +kernel) pssl) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psso : V 55630052544 (B 3322) 10 :=
  vgPack [(55630049280,10)] (I (vgProject 3322 (by decide +kernel) psqn) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pssr : V 68702961600 (B 4082) 10 :=
  vgPack [(33806219200,10),(59978776000,10)] (I (vgProject 4082 (by decide +kernel) psre) (I (vgProject 4082 (by decide +kernel) psrz) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pssw : V 42540628416 (B 2554) 9 :=
  vgPack [(41886316992,9)] (I (vgProject 2554 (by decide +kernel) psnr) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pssy : V 49085340480 (B 2938) 9 :=
  vgPack [(40359057728,9),(47994555136,9)] (I (vgProject 2938 (by decide +kernel) psow) (I (vgProject 2938 (by decide +kernel) psov) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psta : V 50176125824 (B 3002) 9 :=
  vgPack [(49404373888,9)] (I (vgProject 3002 (by decide +kernel) psar) a4) rfl (by decide +kernel)
abbrev pltl : List (ℕ × ℕ) := [(55629840435,10),(50478189551,11),(32723437470,11),(66537656189,12),(30534534940,8),(30541873180,8),(51266715695,10),(53435436145,8),(68719218687,13),(68719476672,13),(68719214655,12),(68719472640,12),(33814218719,12),(51266718703,12),(51266911168,12),(59992968695,12),(64356093691,12),(64356335296,12),(67628437438,12),(67628691328,12),(66537905984,12),(59993193920,12),(33814345664,12),(55629843699,11),(55630052544,11),(64356089915,11),(64356331520,11),(50478382016,11),(32723560320,11),(68702703615,11),(68702961600,11),(55630049280,10),(16361718735,10),(16361780160,10),(29451093723,10),(31632656221,10),(31632774976,10),(33294125023,10),(33806092255,10),(33806219200,10),(42540468711,10),(42540628416,10),(46903593707,10),(49085156205,10),(49085340480,10),(50175937454,10),(50176125824,10),(57811406197,10),(57811623232,10),(58902187446,10),(58902408576,10),(59978550775,10),(59978776000,10),(62174531193,10),(62174764608,10),(63366237947,10),(63366479552,10),(64356093632,10),(65446874940,10),(65447120640,10),(65514246013,10),(66521665405,10),(66521915200,10),(66537652285,10)]
abbrev pitl : List J := (l6 68719476735 9938394685 pltl (B 4090))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pctl : d6 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 0x9ce739ce739ce739ce739ce739ce739ce739ce739ca5294a52946318c6318c6318c610aceb58ca53 13 pltl = true := by decide +kernel
abbrev prtl : List g7 := u7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 0x9ce739ce739ce739ce739ce739ce739ce739ce739ca5294a52946318c6318c6318c610aceb58ca53 13 (B 4090) 68719476735 pitl
abbrev pftl (st : g7) : Bool := !k8 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 13 true st.ls st.pz st.ws
abbrev pxrtl : List (Bool × g7) := prtl.flatMap (fun s => u9 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 12 (true,s))
abbrev pxftl (p : Bool × g7) : Bool := !k8 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 12 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_0 : (pxrtl.take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_1 : ((pxrtl.drop 8).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_2 : ((pxrtl.drop 16).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_3 : ((pxrtl.drop 24).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_4 : ((pxrtl.drop 32).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_5 : ((pxrtl.drop 40).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_6 : ((pxrtl.drop 48).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_7 : ((pxrtl.drop 56).take 8).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh531_8 : (pxrtl.drop 64).all pxftl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxtl : pxrtl.all pxftl = true :=
  Xz vgCh531_0 (y6 vgCh531_1 (y6 vgCh531_2 (y6 vgCh531_3 (y6 vgCh531_4 (y6 vgCh531_5 (y6 vgCh531_6 (y6 vgCh531_7 (vgCh531_8))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma potl : prtl.all pftl = true :=
  Eg 68719476735 9938394685 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210 10 prtl (by decide +kernel) pxtl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pstl : U 68719476735 (B 4090) 13 (B 4090) :=
  c0 (A := B 4090) pctl (I (vgIso 55629840435 4090 (vgSwaps 12 0x1005804808815c16017054c57857d98d9759) (by decide +kernel) psmx) (I (vgIso 50478189551 4090 (vgSwaps 5 216230040507790405) (by decide +kernel) psnx) (I (vgIso 32723437470 4090 (vgSwaps 4 57258394006532) (by decide +kernel) psom) (I (vgIso 66537656189 4090 (vgSwaps 5 216234508364563525) (by decide +kernel) pspg) (I (vgIso 30534534940 4090 (vgSwaps 10 0x4c248358434830940a6d869985e81f) (by decide +kernel) psmc) (I (vgIso 30541873180 4090 (vgSwaps 3 15069885444) (by decide +kernel) psnl) (I (vgIso 51266715695 4090 (vgSwaps 5 216230040507790405) (by decide +kernel) pspp) (I (vgIso 53435436145 4090 (vgSwaps 10 0x3c040438554658a50b6d875a85e8e0) (by decide +kernel) psnl) (I (vgIso 68719218687 4090 (vgSwaps 6 0x3003413823c3404445) (by decide +kernel) psra) (I psra (I (vgProject 4090 (by decide +kernel) psrc) (I (vgProject 4090 (by decide +kernel) psqz) (I (vgIso 33814218719 4090 (vgSwaps 5 216230040507790340) (by decide +kernel) psri) (I (vgIso 51266718703 4090 (vgSwaps 5 216230040507790405) (by decide +kernel) psrk) (I (vgProject 4090 (by decide +kernel) psrk) (I (vgIso 59992968695 4090 (vgSwaps 5 216230040508056645) (by decide +kernel) pssf) (I (vgIso 64356093691 4090 (vgSwaps 5 216230041598575685) (by decide +kernel) pssh) (I (vgProject 4090 (by decide +kernel) pssh) (I (vgIso 67628437438 4090 (vgSwaps 5 234530381850756165) (by decide +kernel) pssm) (I (vgProject 4090 (by decide +kernel) pssm) (I (vgProject 4090 (by decide +kernel) pspg) (I (vgProject 4090 (by decide +kernel) pssf) (I (vgProject 4090 (by decide +kernel) psri) (I (vgIso 55629843699 4090 (vgSwaps 4 52790537765957) (by decide +kernel) psso) (I (vgProject 4090 (by decide +kernel) psso) (I (vgIso 64356089915 4090 (vgSwaps 16 0x1005804808815c16012837054c57855466c784b7d98d9759) (by decide +kernel) psql) (I (vgProject 4090 (by decide +kernel) psqm) (I (vgProject 4090 (by decide +kernel) psnx) (I (vgProject 4090 (by decide +kernel) psom) (I (vgIso 68702703615 4090 (vgSwaps 6 0x3003413823c3404445) (by decide +kernel) pssr) (I (vgProject 4090 (by decide +kernel) pssr) (I (vgProject 4090 (by decide +kernel) psqn) (I (vgIso 16361718735 4090 (vgSwaps 4 52790537233347) (by decide +kernel) psrd) (I (vgProject 4090 (by decide +kernel) psrd) (I (vgProject 4090 (by decide +kernel) psle) (I (vgIso 31632656221 4090 (vgSwaps 4 52791628018692) (by decide +kernel) psot) (I (vgProject 4090 (by decide +kernel) psot) (I (vgProject 4090 (by decide +kernel) pslf) (I (vgIso 33806092255 4090 (vgSwaps 5 216230040507790340) (by decide +kernel) psre) (I (vgProject 4090 (by decide +kernel) psre) (I (vgIso 42540468711 4090 (vgSwaps 4 52790537233477) (by decide +kernel) pssw) (I (vgProject 4090 (by decide +kernel) pssw) (I (vgProject 4090 (by decide +kernel) pslg) (I (vgIso 49085156205 4090 (vgSwaps 4 52791628018757) (by decide +kernel) pssy) (I (vgProject 4090 (by decide +kernel) pssy) (I (vgIso 50175937454 4090 (vgSwaps 4 57258394006597) (by decide +kernel) psta) (I (vgProject 4090 (by decide +kernel) psta) (I (vgIso 57811406197 4090 (vgSwaps 4 52791628284997) (by decide +kernel) psoz) (I (vgProject 4090 (by decide +kernel) psoz) (I (vgIso 58902187446 4090 (vgSwaps 20 0x6c12423c48458c67c664668620660774780730a50a78b5cd88d4ce70e590) (by decide +kernel) psrv) (I (vgProject 4090 (by decide +kernel) psrw) (I (vgIso 59978550775 4090 (vgSwaps 5 216230040508056645) (by decide +kernel) psrz) (I (vgProject 4090 (by decide +kernel) psrz) (I (vgIso 62174531193 4090 (vgSwaps 13 0x3c03034043855465c848958a50b6d875a85e8e0) (by decide +kernel) psot) (I (vgProject 4090 (by decide +kernel) pspa) (I (vgProject 4090 (by decide +kernel) psli) (I (vgProject 4090 (by decide +kernel) psfq) (I (vgProject 4090 (by decide +kernel) psfx) (I (vgIso 65446874940 4090 (vgSwaps 13 0x4423034043855465c848958a50b6d875a85e8e0) (by decide +kernel) psoz) (I (vgProject 4090 (by decide +kernel) pspb) (I (vgIso 65514246013 4090 (vgSwaps 5 216234508364563525) (by decide +kernel) pspd) (I (vgIso 66521665405 4090 (vgSwaps 14 0x3c04423034043855465c848958a50b6d875a85e8e0) (by decide +kernel) psqu) (I (vgIso 66521915200 4090 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psqu) (I (vgIso 66537652285 4090 (vgSwaps 5 216234508364563525) (by decide +kernel) psqu) a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) potl
lemma pstm : V 65431146240 (B 1842) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psto : V 20724920320 (B 1272) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pstq : V 9586944 (B 2062) 4 :=
  Z (xs := (vgSwaps 3 24835568718)) (by decide +kernel) psmi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pstr : V 41886316992 (B 2286) 8 :=
  vgPack [(40812308864,7),(39738149184,6),(41876093376,6),(41886314496,6),(9586944,5)] (I (vgProject 2286 (by decide +kernel) psao) (I (vgProject 2286 (by decide +kernel) psd) (I (vgIso 41876093376 2286 (vgSwaps 12 0x6c668774834830944a70b38b85e81f8df89f) (by decide +kernel) pstm) (I (vgIso 41886314496 2286 (vgSwaps 12 0x48c58c38c60d80d5107914d17118978d97d9) (by decide +kernel) psto) (I (vgProject 2286 (by decide +kernel) pstq) a4))))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psts : V 59070447040 (B 3310) 9 :=
  vgPack [(41886316992,9)] (I (vgProject 3310 (by decide +kernel) pstr) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma pstt : V 65514495808 (B 1902) 9 :=
  vgPack [(48330365760,9)] (I (vgProject 1902 (by decide +kernel) psdn) a4) rfl (by decide +kernel)
lemma pstv : V 65514245952 (B 1898) 8 :=
  vgPack [(48330181440,8)] (I (vgProject 1898 (by decide +kernel) psf) a4) rfl (by decide +kernel)
lemma pstx : V 30072112896 (B 1802) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pstz : V 27269531200 (B 1642) 7 :=
  vgPack [(27262977600,6),(27269529600,6)] (I (vgProject 1642 (by decide +kernel) psfs) (I (vgIso 27269529600 1642 (vgSwaps 9 0x60888854878958948a71485481b) (by decide +kernel) pstx) a4)) rfl (by decide +kernel)
lemma psub : V 13847808 (B 1294) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psue : V 61218463296 (B 1646) 8 :=
  vgPack [(61218229824,8),(13048896,6),(44023585344,6)] (I (vgIso 61218229824 1646 (vgSwaps 10 0x88654628958948978984970b6178db) (by decide +kernel) pstz) (I (vgIso 13048896 1646 (vgSwaps 3 8694318354) (by decide +kernel) psub) (I (vgIso 44023585344 1646 (vgSwaps 7 0x20628938c40f7948568d7) (by decide +kernel) psub) a4))) rfl (by decide +kernel)
lemma psug : V 30541873152 (B 1816) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psuh : V 39738149184 (B 362) 6 :=
  Z (xs := (vgSwaps 9 0x5466c884b5927147948978da81a)) (by decide +kernel) psug
lemma psui : V 9853248 (B 334) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psuj : V 39738300736 (B 366) 7 :=
  vgPack [(39738149184,7),(9853248,6),(39728601408,6)] (I (vgProject 366 (by decide +kernel) psuh) (I (vgProject 366 (by decide +kernel) psui) (I (vgProject 366 (by decide +kernel) psoj) a4))) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psuk : V 56922430784 (B 1390) 8 :=
  vgPack [(39738300736,8)] (I (vgProject 1390 (by decide +kernel) psuj) a4) rfl (by decide +kernel)
lemma psuo : V 30541874944 (B 1818) 7 :=
  vgPack [(30541873152,7)] (I (vgProject 1818 (by decide +kernel) psug) a4) rfl (by decide +kernel)
lemma psus : V 16110121920 (B 974) 7 :=
  vgPack [(13962105664,7)] (I (vgProject 974 (by decide +kernel) psdl) a4) rfl (by decide +kernel)
lemma psuu : V 64440487680 (B 1838) 7 :=
  vgPack [(47256357632,7)] (I (vgProject 1838 (by decide +kernel) psal) a4) rfl (by decide +kernel)
lemma psuw : V 67645996992 (B 3814) 7 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psux : V 47256177408 (B 2602) 6 :=
  Z (xs := (vgSwaps 6 0x88858970b8546d78da)) (by decide +kernel) psug
abbrev pluy : List (ℕ × ℕ) := [(33294251968,10),(50478382016,10),(59070447040,10),(63366479552,10),(65514495808,10),(66588503936,10),(65514245952,9),(31146235712,9),(48330365760,9),(49404373888,9),(64440487680,9),(46182349504,9),(41886316992,9),(28998219456,9),(31146116928,8),(46182173376,8),(47256357632,8),(48330181440,8),(64440241920,8),(15711936,8),(16510848,8),(50478379008,8),(63366475776,8),(16110121920,8),(32220243840,8),(54774414528,8),(56922430784,8),(57996438912,8),(61218463296,8),(67645996992,8),(47256177408,7),(7190208,7)]
abbrev piuy : List J := (l6 67662512064 9669959168 pluy (B 3822))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcuy : d6 67662512064 9669959168 57992552896 0xfffffffffffffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 0xa52739ce739ce739ce739ce5294a5294a318c631 11 pluy = true := by decide +kernel
abbrev pruy : List g7 := u7 0xfffffffffffffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 0xa52739ce739ce739ce739ce5294a5294a318c631 11 [] 67662512064 piuy
abbrev pfuy (st : g7) : Bool := !k8 67662512064 9669959168 57992552896 0xfffffffffffffffffffffffffffffffffff 0x8421084210842108421084210842108421084210 11 true st.ls st.pz st.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh570_0 : (pruy.take 1).all pfuy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh570_1 : ((pruy.drop 1).take 2).all pfuy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh570_2 : (pruy.drop 3).all pfuy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pouy : pruy.all pfuy = true :=
  Xz vgCh570_0 (y6 vgCh570_1 (vgCh570_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psuy : V 67662512064 (B 3822) 11 :=
  d7 (A := B 3822) pcuy (I (vgProject 3822 (by decide +kernel) psjz) (I (vgProject 3822 (by decide +kernel) psdo) (I (vgProject 3822 (by decide +kernel) psts) (I psfq (I (vgIso 65514495808 3822 (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0) (by decide +kernel) pstt) (I (vgProject 3822 (by decide +kernel) psbe) (I (vgIso 65514245952 3822 (vgSwaps 7 0x5465c848958a50b85e8e0) (by decide +kernel) pstv) (I (vgIso 31146235712 3822 (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0) (by decide +kernel) psue) (I (vgProject 3822 (by decide +kernel) psdn) (I (vgProject 3822 (by decide +kernel) psar) (I (vgIso 64440487680 3822 (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0) (by decide +kernel) psuk) (I (vgProject 3822 (by decide +kernel) psdk) (I (vgProject 3822 (by decide +kernel) pstr) (I (vgProject 3822 (by decide +kernel) psbr) (I (vgIso 31146116928 3822 (vgSwaps 6 0x60878948a71489581b) (by decide +kernel) pstz) (I (vgProject 3822 (by decide +kernel) psdf) (I (vgIso 47256357632 3822 (vgSwaps 8 0x5465c848950b3cc44e85e8e0) (by decide +kernel) psuj) (I (vgProject 3822 (by decide +kernel) psf) (I (vgIso 64440241920 3822 (vgSwaps 6 0x88858970b8546d78da) (by decide +kernel) psuo) (I (vgIso 15711936 3822 (vgSwaps 3 8694318354) (by decide +kernel) pssk) (I (vgProject 3822 (by decide +kernel) pssk) (I (vgProject 3822 (by decide +kernel) pseg) (I (vgIso 63366475776 3822 (vgSwaps 14 0x3488884893c958930a40a78e7118535136d78da81f) (by decide +kernel) psef) (I (vgIso 16110121920 3822 (vgSwaps 6 0x3467c84c978e48f854) (by decide +kernel) psus) (I (vgProject 3822 (by decide +kernel) psau) (I (vgProject 3822 (by decide +kernel) psjr) (I (vgIso 56922430784 3822 (vgSwaps 9 0x5465c848958a50b3cc44e85e8e0) (by decide +kernel) psuu) (I (vgProject 3822 (by decide +kernel) psbb) (I (vgProject 3822 (by decide +kernel) psio) (I (vgProject 3822 (by decide +kernel) psuw) (I (vgProject 3822 (by decide +kernel) psux) (I (vgProject 3822 (by decide +kernel) psbf) a4)))))))))))))))))))))))))))))))) pouy
lemma psuz : V 15270993920 (B 940) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psvb : V 31632656192 (B 1898) 8 :=
  vgPack [(27269531200,8),(14180156224,7)] (I (vgProject 1898 (by decide +kernel) pstz) (I (vgIso 14180156224 1898 (vgSwaps 10 0x8063467c88493c978e5124d2698658) (by decide +kernel) psuz) a4)) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psvc : V 31632774976 (B 1902) 9 :=
  vgPack [(31632656192,9)] (I (vgProject 1902 (by decide +kernel) psvb) a4) rfl (by decide +kernel)
lemma psve : V 27269633600 (B 1646) 8 :=
  vgPack [(27269531200,8)] (I (vgProject 1646 (by decide +kernel) pstz) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psvh : V 1005567680 (B 3790) 8 :=
  vgPack [(460175040,8),(732871360,8)] (I (vgProject 3790 (by decide +kernel) psjo) (I (vgProject 3790 (by decide +kernel) psdu) a4)) rfl (by decide +kernel)
abbrev plvi : List (ℕ × ℕ) := [(29451204288,10),(55630052544,10),(62174764608,10),(63366479552,10),(64356093632,10),(64356331520,10),(46903769792,10),(27269633600,9),(29451093696,9),(55630049280,9),(62174531136,9),(46182349504,9),(28998219456,9),(1005567680,9),(64340868800,9)]
abbrev pivi : List J := (l6 64356335296 9937329664 plvi (B 3822))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pcvi : d6 64356335296 9937329664 54419005632 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 0x4a5294a52946318c631 11 plvi = true := by decide +kernel
abbrev prvi : List g7 := u7 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 0x4a5294a52946318c631 11 [] 64356335296 pivi
abbrev pfvi (st : g7) : Bool := !k8 64356335296 9937329664 54419005632 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 11 true st.ls st.pz st.ws
abbrev pxrvi : List (Bool × g7) := prvi.flatMap (fun s => u9 64356335296 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 10 (true,s))
abbrev pxfvi (p : Bool × g7) : Bool := !k8 64356335296 9937329664 54419005632 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 10 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_0 : (pxrvi.take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_1 : ((pxrvi.drop 24).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_2 : ((pxrvi.drop 48).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_3 : ((pxrvi.drop 72).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_4 : ((pxrvi.drop 96).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_5 : ((pxrvi.drop 120).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_6 : ((pxrvi.drop 144).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_7 : ((pxrvi.drop 168).take 24).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCh580_8 : (pxrvi.drop 192).all pxfvi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxvi : pxrvi.all pxfvi = true :=
  Xz vgCh580_0 (y6 vgCh580_1 (y6 vgCh580_2 (y6 vgCh580_3 (y6 vgCh580_4 (y6 vgCh580_5 (y6 vgCh580_6 (y6 vgCh580_7 (vgCh580_8))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma povi : prvi.all pfvi = true :=
  Eg 64356335296 9937329664 54419005632 0xfffffffffffffffffffffffffffffffffffffff 0x4210842108421084210 8 prvi (by decide +kernel) pxvi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psvi : V 64356335296 (B 3822) 11 :=
  d7 (A := B 3822) pcvi (I (vgProject 3822 (by decide +kernel) psjv) (I (vgProject 3822 (by decide +kernel) pscg) (I (vgIso 62174764608 3822 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psvc) (I psfq (I (vgProject 3822 (by decide +kernel) psfx) (I (vgProject 3822 (by decide +kernel) psgb) (I (vgProject 3822 (by decide +kernel) psdy) (I (vgProject 3822 (by decide +kernel) psve) (I (vgIso 29451093696 3822 (vgSwaps 4 35687208949791) (by decide +kernel) psvb) (I (vgProject 3822 (by decide +kernel) psaf) (I (vgIso 62174531136 3822 (vgSwaps 9 0x5465c848958a50b6d875a85e8e0) (by decide +kernel) psvb) (I (vgProject 3822 (by decide +kernel) psdk) (I (vgProject 3822 (by decide +kernel) psbr) (I (vgProject 3822 (by decide +kernel) psvh) (I (vgProject 3822 (by decide +kernel) pslt) a4))))))))))))))) povi
lemma psvj : V 8788032 (B 78) 4 :=
  Z (xs := (vgSwaps 3 8694318354)) (by decide +kernel) psmi
lemma psvk : V 35433617472 (B 102) 4 :=
  Z (xs := (vgSwaps 4 35611930609879)) (by decide +kernel) psmi
lemma psvl : V 52345110528 (B 1072) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psvn : V 39738300736 (B 362) 8 :=
  vgPack [(8788032,5),(35433617472,5),(9586944,5),(38664290304,4)] (I (vgProject 362 (by decide +kernel) psvj) (I (vgProject 362 (by decide +kernel) psvk) (I (vgProject 362 (by decide +kernel) psmi) (I (vgIso 38664290304 362 (vgSwaps 4 71361224865952) (by decide +kernel) psvl) a4)))) rfl (by decide +kernel)
lemma psvp : V 14159232 (B 2434) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psvq : V 9853248 (B 330) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psvs : V 14380416 (B 2438) 7 :=
  vgPack [(14159232,6),(13315200,6)] (I (vgProject 2438 (by decide +kernel) psvp) (I (vgIso 13315200 2438 (vgSwaps 8 0x1c634830a48b4cb40e511591) (by decide +kernel) psvq) a4)) rfl (by decide +kernel)
lemma psvu : V 10119552 (B 398) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psvv : V 27269529600 (B 1624) 6 :=
  Z (xs := (vgSwaps 9 0x6c754884b60d48e791713594897)) (by decide +kernel) psvu
lemma psvw : V 31632654336 (B 1880) 7 :=
  vgPack [(27269529600,7),(30541873152,7)] (I (vgProject 1880 (by decide +kernel) psvv) (I (vgProject 1880 (by decide +kernel) psug) a4)) rfl (by decide +kernel)
lemma pswa : V 13089424128 (B 314) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswb : V 886263040 (B 1306) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswd : V 38664292608 (B 298) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswh : V 35442268224 (B 106) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswj : V 13847808 (B 1290) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswn : V 9586944 (B 266) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswp : V 26172555264 (B 1556) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psww : V 26178748416 (B 1560) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pswz : V 579479680 (B 158) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psxb : V 886259712 (B 1304) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psxd : V 374956032 (B 404) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psxf : V 30541989632 (B 1338) 10 :=
  vgPack [(30541987840,9),(30072227584,8),(30534649600,8),(30541874944,8),(30072112896,7),(30541873152,7),(13089424128,7),(477218560,7),(204522240,6),(12888097536,6),(13089423360,6),(26178846720,6),(7456512,6),(30072225792,6),(30534534912,6),(30534647808,6),(3195648,5),(7341824,5),(12888096768,5),(25776096768,5),(25776193536,5),(26172458496,5),(26172555264,5),(30072111104,5),(30534533120,5),(13089374976,5),(477216768,5),(30064887552,5)] (I (vgIso 30541987840 1338 (vgSwaps 10 0x88668880884b40c44f5925d58db79c) (by decide +kernel) psvn) (I (vgIso 30072227584 1338 (vgSwaps 9 0x8075092c938a88d58f44f8535d5) (by decide +kernel) psvs) (I (vgProject 1338 (by decide +kernel) psnz) (I (vgIso 30541874944 1338 (vgSwaps 6 0x60878948a71489581b) (by decide +kernel) psvw) (I (vgIso 30072112896 1338 (vgSwaps 9 0x80734888844938a84b5935135d5) (by decide +kernel) psvu) (I (vgIso 30541873152 1338 (vgSwaps 3 30409316379) (by decide +kernel) psug) (I (vgProject 1338 (by decide +kernel) pswa) (I (vgIso 477218560 1338 (vgSwaps 4 49015498299227) (by decide +kernel) pswb) (I (vgIso 204522240 1338 (vgSwaps 5 200767481034418395) (by decide +kernel) pswd) (I (vgIso 12888097536 1338 (vgSwaps 8 0x8072074c938a84b50b58f5d5) (by decide +kernel) psvp) (I (vgIso 13089423360 1338 (vgSwaps 6 0x68880884b44f5d58db) (by decide +kernel) pswd) (I (vgIso 26178846720 1338 (vgSwaps 8 0x88684b40c44f5925d58db79c) (by decide +kernel) pswh) (I (vgIso 7456512 1338 (vgSwaps 3 11966674389) (by decide +kernel) pswj) (I (vgIso 30072225792 1338 (vgSwaps 9 0x80688884b40c38c44f5925125d5) (by decide +kernel) psvq) (I (vgIso 30534534912 1338 (vgSwaps 6 0x60878948a71489581b) (by decide +kernel) psnm) (I (vgProject 1338 (by decide +kernel) psme) (I (vgIso 3195648 1338 (vgSwaps 3 11966674389) (by decide +kernel) pswn) (I (vgIso 7341824 1338 (vgSwaps 6 0x6c88493ca590714895) (by decide +kernel) pswp) (I (vgIso 12888096768 1338 (vgSwaps 4 141322866718165) (by decide +kernel) pswn) (I (vgIso 25776096768 1338 (vgSwaps 6 0x88844938a84b5945d5) (by decide +kernel) psmi) (I (vgIso 25776193536 1338 (vgSwaps 6 0x88884b40e44f5945d5) (by decide +kernel) pswn) (I (vgIso 26172458496 1338 (vgSwaps 6 0x88844938a84b7146d7) (by decide +kernel) psmi) (I (vgIso 26172555264 1338 (vgSwaps 6 0x88884b40e44f7146d7) (by decide +kernel) pswn) (I (vgIso 30072111104 1338 (vgSwaps 5 402070823301371925) (by decide +kernel) psww) (I (vgIso 30534533120 1338 (vgSwaps 3 30409316379) (by decide +kernel) psml) (I (vgIso 13089374976 1338 (vgSwaps 8 0x2072c980d8515135d569975b) (by decide +kernel) pswz) (I (vgIso 477216768 1338 (vgSwaps 3 18511386459) (by decide +kernel) psxb) (I (vgIso 30064887552 1338 (vgSwaps 9 0x34840950938a4ca58f81989a85c) (by decide +kernel) psxd) a4)))))))))))))))))))))))))))) rfl (by decide +kernel)
lemma psxi : V 52626197568 (B 2146) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psxj : V 3728256 (B 650) 6 :=
  Z (xs := (vgSwaps 9 0x5468c788878950a4cb5cd58e48f)) (by decide +kernel) psxi
lemma psxk : V 12249984 (B 2698) 7 :=
  vgPack [(3728256,7)] (I (vgProject 2698 (by decide +kernel) psxj) a4) rfl (by decide +kernel)
lemma psxm : V 32220120960 (B 936) 7 :=
  vgPack [(27924104832,7)] (I (vgIso 27924104832 936 (vgSwaps 7 0x5465c748958a4cb85e8df) (by decide +kernel) psxi) a4) rfl (by decide +kernel)
lemma psxp : V 44722031168 (B 2138) 7 :=
  vgPack [(44034165312,7)] (I (vgIso 44034165312 2138 (vgSwaps 5 182810475099416791) (by decide +kernel) psxi) a4) rfl (by decide +kernel)
lemma psxr : V 53448281152 (B 2162) 7 :=
  vgPack [(52626197568,7)] (I (vgProject 2162 (by decide +kernel) psxi) a4) rfl (by decide +kernel)
lemma psxz : V 37581109440 (B 226) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psyb : V 56720834560 (B 2348) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psyi : V 36516274176 (B 2216) 4 :=
  Z (xs := (vgSwaps 6 0x80d8515135d57da8db)) (by decide +kernel) psml
lemma psyk : V 54526156800 (B 1200) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psyn : V 49404373888 (B 2730) 10 :=
  vgPack [(47256357632,9),(12249984,8),(15036113792,8),(40812308864,8),(49404370944,8),(3728256,7),(10119552,7),(15036112896,7),(47256177408,7),(12247040,6),(12888097536,6),(38664292608,6),(11717376,6),(40812306432,6),(45108169344,6),(45108338688,6),(47256354816,6),(49392315264,6),(3195648,5),(3727360,5),(9586944,5),(10117120,5),(11537152,5),(12888096768,5),(36516274176,5),(47256174592,5),(40802347392,5),(47244823296,5)] (I (vgIso 47256357632 2730 (vgSwaps 8 0x5465c848950b3cc44e85e8e0) (by decide +kernel) psvn) (I (vgProject 2730 (by decide +kernel) psxk) (I (vgIso 15036113792 2730 (vgSwaps 9 0x7c78072074c984950938a88d58f) (by decide +kernel) psxm) (I (vgIso 40812308864 2730 (vgSwaps 12 0x1c65c654850948b4cb8cd60d84e79181b7dd) (by decide +kernel) psxp) (I (vgIso 49404370944 2730 (vgSwaps 12 0x5463ca84b88d58e7115127936178177dd8dd) (by decide +kernel) psxr) (I (vgProject 2730 (by decide +kernel) psxj) (I (vgIso 10119552 2730 (vgSwaps 9 0x3465c68c788850a78b4cb58e491) (by decide +kernel) psxi) (I (vgIso 15036112896 2730 (vgSwaps 9 0x54650a4cb5cd58e48f85e8df8a0) (by decide +kernel) psxi) (I (vgProject 2730 (by decide +kernel) psux) (I (vgIso 12247040 2730 (vgSwaps 8 0x5473485c844a50a3cb4cb58e) (by decide +kernel) psvp) (I (vgIso 12888097536 2730 (vgSwaps 8 0x5465c848950b3cc44e85e8e0) (by decide +kernel) pswh) (I (vgIso 38664292608 2730 (vgSwaps 4 101726489471200) (by decide +kernel) pswd) (I (vgIso 11717376 2730 (vgSwaps 6 0x5465c848950b3cc44e) (by decide +kernel) psvq) (I (vgIso 40812306432 2730 (vgSwaps 8 0x5c68073478c738b44b50c793) (by decide +kernel) psxz) (I psaj (I (vgProject 2730 (by decide +kernel) psaq) (I (vgProject 2730 (by decide +kernel) pspo) (I (vgIso 49392315264 2730 (vgSwaps 12 0x80774768838970950b88d40f5918517d78d7) (by decide +kernel) psyb) (I (vgIso 3195648 2730 (vgSwaps 6 0x5c85485092c944e3ce) (by decide +kernel) pswn) (I (vgIso 3727360 2730 (vgSwaps 6 0x5483cb5cd44e4ce50e) (by decide +kernel) pswn) (I (vgProject 2730 (by decide +kernel) pstq) (I (vgIso 10117120 2730 (vgSwaps 6 0x3485c84cb50b38b44b) (by decide +kernel) pswn) (I (vgIso 11537152 2730 (vgSwaps 5 614838754892662487) (by decide +kernel) psww) (I (vgIso 12888096768 2730 (vgSwaps 6 0x54884b50b44e3ce817) (by decide +kernel) pswn) (I (vgProject 2730 (by decide +kernel) psyi) (I (vgIso 47256174592 2730 (vgSwaps 3 35776198874) (by decide +kernel) psml) (I (vgIso 40802347392 2730 (vgSwaps 7 0x64774870b44e40e8e08a0) (by decide +kernel) psyk) (I (vgIso 47244823296 2730 (vgSwaps 8 0x5c858950b44e40f8da85c81d) (by decide +kernel) psxb) a4)))))))))))))))))))))))))))) rfl (by decide +kernel)
lemma psyo : V 35433617472 (B 70) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psyr : V 56922213696 (B 1378) 8 :=
  vgPack [(39738149184,7),(12848192,5),(13634816,5)] (I (vgProject 1378 (by decide +kernel) psuh) (I (vgIso 12848192 1378 (vgSwaps 5 219120248708208855) (by decide +kernel) psyo) (I (vgIso 13634816 1378 (vgSwaps 6 0x20630a78b50b5918d7) (by decide +kernel) psyo) a4))) rfl (by decide +kernel)
lemma psyt : V 30541989632 (B 798) 9 :=
  vgPack [(30541874944,9)] (I (vgIso 30541874944 798 (vgSwaps 12 0x5468885c86c828958948984b79471481a8da) (by decide +kernel) psyr) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psyv : V 57811406144 (B 1394) 9 :=
  vgPack [(56922213696,9)] (I (vgProject 1394 (by decide +kernel) psyr) a4) rfl (by decide +kernel)
lemma psyx : V 53448278016 (B 1136) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psyy : V 40802347392 (B 390) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszb : V 57811402752 (B 1392) 7 :=
  vgPack [(53448278016,6),(40358903808,5),(56720621568,5)] (I (vgProject 1392 (by decide +kernel) psyx) (I (vgIso 40358903808 1392 (vgSwaps 9 0x6875c88c880850b60d78e4917dd) (by decide +kernel) psyy) (I (vgIso 56720621568 1392 (vgSwaps 9 0x74780768850b88d70e5918d77d7) (by decide +kernel) psyy) a4))) rfl (by decide +kernel)
lemma pszd : V 53448478720 (B 1140) 6 :=
  vgPack [(53448278016,6)] (I (vgProject 1140 (by decide +kernel) psyx) a4) rfl (by decide +kernel)
lemma psze : V 35433617505 (B 71) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszg : V 41875933632 (B 450) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszi : V 44711283264 (B 594) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszk : V 39728601408 (B 326) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pszo : V 55630049280 (B 1268) 9 :=
  vgPack [(55629840384,8),(53448478720,7),(13578240,6),(37086699520,6),(596520960,6),(852172800,6),(37590282240,6),(53700403200,6)] (I (vgIso 55629840384 1268 (vgSwaps 3 21800523807) (by decide +kernel) pszb) (I (vgProject 1268 (by decide +kernel) pszd) (I (vgIso 13578240 1268 (vgSwaps 8 0x4003004853464cb7915918d7) (by decide +kernel) psze) (I (vgIso 37086699520 1268 (vgSwaps 8 0x3466477487c84cb7918d7817) (by decide +kernel) pszg) (I (vgIso 596520960 1268 (vgSwaps 8 0x34630944b8527938d76d8658) (by decide +kernel) pszi) (I (vgIso 852172800 1268 (vgSwaps 9 0x3466484cb40c70e7915918d781d) (by decide +kernel) pszk) (I (vgIso 37590282240 1268 (vgSwaps 8 0x3467c84cb48e44e78e8d7817) (by decide +kernel) pszk) (I (vgIso 53700403200 1268 (vgSwaps 9 0x34640944b7938568d77577d889b) (by decide +kernel) pszi) a4)))))))) rfl (by decide +kernel)
lemma pszq : V 920346624 (B 1428) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszr : V 20406154432 (B 206) 6 :=
  Z (xs := (vgSwaps 11 0x3466866474ca70a38c5104907918977dd)) (by decide +kernel) pszq
lemma pszs : V 53448281152 (B 1138) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma pszt : V 54774205632 (B 2250) 6 :=
  Z (xs := (vgSwaps 6 0x60748a78b7138977dd)) (by decide +kernel) pszs
lemma pszu : V 54774411264 (B 2252) 6 :=
  Z (xs := (vgSwaps 6 0x60d4907917138977dd)) (by decide +kernel) pszd
set_option maxRecDepth 8192 in
lemma pszv : V 54774414528 (B 2254) 8 :=
  vgPack [(20406154432,7),(52626398272,7),(54774205632,7),(54774411264,7)] (I (vgProject 2254 (by decide +kernel) pszr) (I (vgProject 2254 (by decide +kernel) pscd) (I (vgProject 2254 (by decide +kernel) pszt) (I (vgProject 2254 (by decide +kernel) pszu) a4)))) rfl (by decide +kernel)
lemma pszw : V 30541987840 (B 796) 7 :=
  vgPack [(30541873152,7)] (I (vgProject 796 (by decide +kernel) psug) a4) rfl (by decide +kernel)
lemma pszz : V 40358906176 (B 370) 7 :=
  vgPack [(39738149184,7)] (I (vgProject 370 (by decide +kernel) psuh) a4) rfl (by decide +kernel)
lemma psaab : V 26178848256 (B 542) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaad : V 57996217728 (B 1442) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaaf : V 53700406400 (B 2190) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaag : V 41876093376 (B 454) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaai : V 55630052544 (B 2270) 11 :=
  vgPack [(53448481856,10),(55629843648,10),(55630049280,10),(54774414528,9),(53435636800,8),(54539062400,8),(55616474304,8),(18543350848,7),(20406154432,7),(20719940800,7),(53700406400,7),(54774205632,7),(54774411264,7),(55616679936,7)] (I (vgIso 53448481856 2270 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psyt) (I (vgIso 55629843648 2270 (vgSwaps 10 0x60720748a78b71351389769981d7dd) (by decide +kernel) psyv) (I (vgIso 55630049280 2270 (vgSwaps 6 0x60d4907917138977dd) (by decide +kernel) pszo) (I (vgProject 2270 (by decide +kernel) pszv) (I (vgIso 53435636800 2270 (vgSwaps 9 0x54658a50b3cc44e6d875a85e8e0) (by decide +kernel) pszw) (I (vgIso 54539062400 2270 (vgSwaps 9 0x60748a78b71351389769981d7dd) (by decide +kernel) pszb) (I (vgIso 55616474304 2270 (vgSwaps 9 0x60720748a78b71489769981d7dd) (by decide +kernel) pszz) (I (vgIso 18543350848 2270 (vgSwaps 7 0x54630958a40a48f6d885e) (by decide +kernel) psaab) (I (vgProject 2270 (by decide +kernel) pszr) (I (vgIso 20719940800 2270 (vgSwaps 12 0x1c67c68c66084ca30a78b88d5cd590714819) (by decide +kernel) psaad) (I (vgProject 2270 (by decide +kernel) psaaf) (I (vgProject 2270 (by decide +kernel) pszt) (I (vgProject 2270 (by decide +kernel) pszu) (I (vgIso 55616679936 2270 (vgSwaps 8 0x60664774870b40e44e8a08e0) (by decide +kernel) psaag) a4)))))))))))))) rfl (by decide +kernel)
lemma psaak : V 57797512512 (B 1394) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psaal : V 57811406144 (B 1402) 8 :=
  vgPack [(39738149184,7),(53448281152,7),(57797512512,7)] (I (vgProject 1402 (by decide +kernel) psuh) (I (vgProject 1402 (by decide +kernel) psce) (I (vgProject 1402 (by decide +kernel) psaak) a4))) rfl (by decide +kernel)
lemma psaam : V 55629843648 (B 3290) 8 :=
  Z (xs := (vgSwaps 10 0x60720748a78b71351389769981d7dd)) (by decide +kernel) psaal
lemma psaan : V 53435436096 (B 3154) 6 :=
  Z (xs := (vgSwaps 7 0x54658a50b6d875a85e8e0)) (by decide +kernel) psug
set_option maxRecDepth 8192 in
lemma psaao : V 55616683200 (B 3286) 8 :=
  vgPack [(53435436096,7)] (I (vgProject 3286 (by decide +kernel) psaan) a4) rfl (by decide +kernel)
lemma psaaq : V 57811402752 (B 1400) 6 :=
  vgPack [(53448278016,5)] (I (vgProject 1400 (by decide +kernel) pst) a4) rfl (by decide +kernel)
lemma psaas : V 31632654336 (B 1896) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaat : V 54774205632 (B 3274) 6 :=
  Z (xs := (vgSwaps 11 0x88660680778a70a84b5925135d57da8db)) (by decide +kernel) psaas
lemma psaau : V 26172556800 (B 1558) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaaw : V 26178846720 (B 1564) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaaz : V 13089423360 (B 796) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psabb : V 55630052544 (B 3294) 10 :=
  vgPack [(55629843648,9),(55630049280,9),(55616683200,9),(53448281152,8),(37590284480,7),(52626398272,7),(54539062400,7),(54774205632,7),(18258138176,6),(18538894400,6),(18543349760,6),(35987265600,6)] (I (vgProject 3294 (by decide +kernel) psaam) (I (vgProject 3294 (by decide +kernel) psaf) (I (vgProject 3294 (by decide +kernel) psaao) (I (vgIso 53448281152 3294 (vgSwaps 9 0x5465c848958a50b6d875a85e8e0) (by decide +kernel) psuo) (I (vgProject 3294 (by decide +kernel) psdh) (I (vgProject 3294 (by decide +kernel) pscd) (I (vgIso 54539062400 3294 (vgSwaps 9 0x60748a78b71351389769981d7dd) (by decide +kernel) psaaq) (I (vgProject 3294 (by decide +kernel) psaat) (I (vgIso 18258138176 3294 (vgSwaps 7 0x6c630970a58a40a48f85e) (by decide +kernel) psaau) (I (vgIso 18538894400 3294 (vgSwaps 5 380088679092029534) (by decide +kernel) psaaw) (I (vgIso 18543349760 3294 (vgSwaps 6 0x30958a40a48f6d885e) (by decide +kernel) psaau) (I (vgIso 35987265600 3294 (vgSwaps 8 0x54650b3cc44e6d875a85e8e0) (by decide +kernel) psaaz) a4)))))))))))) rfl (by decide +kernel)
lemma psabe : V 920346624 (B 2452) 7 :=
  vgPack [(13312000,5)] (I (vgIso 13312000 2452 (vgSwaps 5 236523316654970257) (by decide +kernel) pswn) a4) rfl (by decide +kernel)
lemma psabf : V 39728601408 (B 354) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psabi : V 920350080 (B 2454) 9 :=
  vgPack [(14380416,8),(920346624,8),(851971200,6),(886050048,6)] (I (vgProject 2454 (by decide +kernel) psvs) (I (vgProject 2454 (by decide +kernel) psabe) (I (vgIso 851971200 2454 (vgSwaps 9 0x1c664830a78b4cb70e5918d781d) (by decide +kernel) psabf) (I (vgIso 886050048 2454 (vgSwaps 9 0x68620630a78b50b70e5918d781d) (by decide +kernel) psabf) a4)))) rfl (by decide +kernel)
lemma psabl : V 20406154432 (B 230) 7 :=
  Z (xs := (vgSwaps 11 0x3466866474ca70a38c5104907918977dd)) (by decide +kernel) psabe
lemma psabm : V 52626398272 (B 2150) 7 :=
  vgPack [(52626197568,7)] (I (vgProject 2150 (by decide +kernel) psxi) a4) rfl (by decide +kernel)
lemma psabn : V 54774205632 (B 2274) 7 :=
  Z (xs := (vgSwaps 6 0x60748a78b7138977dd)) (by decide +kernel) psxr
lemma psabp : V 53700403200 (B 2212) 5 :=
  Z (xs := (vgSwaps 9 0x8863465c78c77c74cb40c791591)) (by decide +kernel) psxz
set_option maxRecDepth 8192 in
lemma psabq : V 54774414528 (B 2278) 9 :=
  vgPack [(13581504,8),(20406154432,8),(52626398272,8),(54774205632,8),(53700201600,6),(53700403200,6)] (I (vgIso 13581504 2278 (vgSwaps 3 8694318354) (by decide +kernel) psvs) (I (vgProject 2278 (by decide +kernel) psabl) (I (vgProject 2278 (by decide +kernel) psabm) (I (vgProject 2278 (by decide +kernel) psabn) (I (vgIso 53700201600 2278 (vgSwaps 9 0x5c68c67c61c630a78b4cb88d591) (by decide +kernel) psxz) (I (vgProject 2278 (by decide +kernel) psabp) a4)))))) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psabu : V 55630049280 (B 2292) 9 :=
  vgPack [(869216256,8),(20724920320,8),(852172800,6),(20724842496,6),(53448278016,6),(53700403200,6)] (I (vgIso 869216256 2292 (vgSwaps 3 15239030424) (by decide +kernel) psabe) (I (vgProject 2292 (by decide +kernel) psmc) (I (vgIso 852172800 2292 (vgSwaps 9 0x3466484cb40c70e7915918d781d) (by decide +kernel) psabf) (I (vgProject 2292 (by decide +kernel) psly) (I (vgIso 53448278016 2292 (vgSwaps 8 0x60674770b48c5cd59189f8df) (by decide +kernel) psxz) (I (vgProject 2292 (by decide +kernel) psabp) a4)))))) rfl (by decide +kernel)
lemma psabv : V 852176000 (B 2198) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psabw : V 920128896 (B 2450) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psabz : V 55630052544 (B 2294) 11 :=
  vgPack [(869219520,10),(54774414528,10),(55630049280,10),(20406154432,8),(53448281152,8),(54774205632,8),(852176000,7),(869010624,7),(20724843712,7),(54539062400,7)] (I (vgIso 869219520 2294 (vgSwaps 4 35611927979672) (by decide +kernel) psabi) (I (vgProject 2294 (by decide +kernel) psabq) (I (vgProject 2294 (by decide +kernel) psabu) (I (vgProject 2294 (by decide +kernel) psabl) (I (vgProject 2294 (by decide +kernel) psxr) (I (vgProject 2294 (by decide +kernel) psabn) (I (vgProject 2294 (by decide +kernel) psabv) (I (vgIso 869010624 2294 (vgSwaps 6 0x1c62064d2512658698) (by decide +kernel) psabw) (I (vgIso 20724843712 2294 (vgSwaps 11 0x1c66466866084ca70a50a48a78b8977dd) (by decide +kernel) psabw) (I (vgProject 2294 (by decide +kernel) psqg) a4)))))))))) rfl (by decide +kernel)
lemma psacb : V 40812308864 (B 398) 7 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psacc : V 62174527488 (B 1624) 7 :=
  Z (xs := (vgSwaps 11 0x6c754884b60d48e7917135948178977dd)) (by decide +kernel) psacb
lemma psacd : V 66537652224 (B 1880) 8 :=
  vgPack [(62174527488,8)] (I (vgProject 1880 (by decide +kernel) psacc) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psacf : V 62174760960 (B 1628) 8 :=
  vgPack [(62174527488,8)] (I (vgProject 1628 (by decide +kernel) psacc) a4) rfl (by decide +kernel)
lemma psacg : V 47994374912 (B 794) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psach : V 65446874880 (B 1818) 8 :=
  vgPack [(30541873152,7),(47994374912,7),(64440241920,7)] (I (vgProject 1818 (by decide +kernel) psug) (I (vgProject 1818 (by decide +kernel) psacg) (I (vgProject 1818 (by decide +kernel) psax) a4))) rfl (by decide +kernel)
lemma psack : V 49085153280 (B 856) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psacm : V 49392315264 (B 902) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psaco : V 46903767040 (B 732) 8 :=
  vgPack [(45812981760,7),(46182346752,7),(46903590912,7),(44722196480,6)] (I (vgIso 45812981760 732 (vgSwaps 6 0x3483c944b51369981f) (by decide +kernel) psacg) (I (vgProject 732 (by decide +kernel) psdj) (I (vgIso 46903590912 732 (vgSwaps 3 21800523807) (by decide +kernel) psack) (I (vgIso 44722196480 732 (vgSwaps 11 0x6c75483093c978b44b84b60d48e8177dd) (by decide +kernel) psacm) a4)))) rfl (by decide +kernel)
lemma psacq : V 56720624896 (B 1306) 6 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psacs : V 64356331520 (B 1756) 10 :=
  vgPack [(64356089856,9),(62174760960,9),(63265546240,9),(46903767040,9),(55630049280,9),(28360310784,7),(55629840384,7),(62292467712,7)] (I (vgIso 64356089856 1756 (vgSwaps 3 21800523807) (by decide +kernel) psacd) (I (vgProject 1756 (by decide +kernel) psacf) (I (vgIso 63265546240 1756 (vgSwaps 7 0x3483c940a44b51369981f) (by decide +kernel) psach) (I (vgProject 1756 (by decide +kernel) psaco) (I (vgProject 1756 (by decide +kernel) psaf) (I (vgIso 28360310784 1756 (vgSwaps 3 21800523807) (by decide +kernel) psug) (I (vgIso 55629840384 1756 (vgSwaps 9 0x60848a78b71351389769981d7dd) (by decide +kernel) psacq) (I (vgProject 1756 (by decide +kernel) psbd) a4)))))))) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psacx : V 55630052544 (B 3166) 10 :=
  vgPack [(55629843648,9),(55630049280,9),(55616683200,9),(37590284480,7),(54539062400,7),(54774205632,7),(13578240,6)] (I (vgProject 3166 (by decide +kernel) psaam) (I (vgProject 3166 (by decide +kernel) psaf) (I (vgProject 3166 (by decide +kernel) psaao) (I (vgProject 3166 (by decide +kernel) psdh) (I (vgIso 54539062400 3166 (vgSwaps 9 0x5c720758a50b4cb7596998df81f) (by decide +kernel) psacq) (I (vgProject 3166 (by decide +kernel) psaat) (I (vgIso 13578240 3166 (vgSwaps 7 0x48930a88d58f7118536d7) (by decide +kernel) psaau) a4))))))) rfl (by decide +kernel)
lemma psacz : V 9320640 (B 206) 6 :=
  Z (xs := (vgSwaps 3 8694318354)) (by decide +kernel) psvu
lemma psada : V 37590141120 (B 234) 6 :=
  Z (xs := (vgSwaps 9 0x5466c784b5927137948977da8e0)) (by decide +kernel) psug
lemma psadc : V 26172456960 (B 1552) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psadf : V 46182349504 (B 750) 9 :=
  vgPack [(9320640,7),(37590141120,7),(46170901184,6),(44034165312,6),(45108169344,6),(45108338688,6),(8788032,5),(35433617472,5),(8652864,4),(9052160,4)] (I (vgProject 750 (by decide +kernel) psacz) (I (vgProject 750 (by decide +kernel) psada) (I (vgIso 46170901184 750 (vgSwaps 8 0x5466c73c984b38b7947da8e0) (by decide +kernel) psaaz) (I (vgProject 750 (by decide +kernel) pse) (I (vgProject 750 (by decide +kernel) psaj) (I (vgProject 750 (by decide +kernel) psaq) (I (vgProject 750 (by decide +kernel) psvj) (I (vgProject 750 (by decide +kernel) psvk) (I (vgIso 8652864 750 (vgSwaps 4 119195198105751) (by decide +kernel) psadc) (I (vgIso 9052160 750 (vgSwaps 4 119676335110295) (by decide +kernel) psadc) a4)))))))))) rfl (by decide +kernel)
lemma psadg : V 62174527488 (B 1648) 7 :=
  vgPack [(53448278016,6)] (I (vgProject 1648 (by decide +kernel) psyx) a4) rfl (by decide +kernel)
lemma psadl : V 43620928000 (B 534) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psadn : V 47244823296 (B 774) 3 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psadp : V 41886316992 (B 2254) 9 :=
  vgPack [(40812308864,8),(39738149184,6),(40812306432,6),(9439488,4),(35433482304,4),(5370040640,4),(7518056448,4)] (I (vgIso 40812308864 2254 (vgSwaps 11 0x6c754884b60d48e7917135948978177dd) (by decide +kernel) psadg) (I (vgProject 2254 (by decide +kernel) psd) (I (vgIso 40812306432 2254 (vgSwaps 8 0x60d48e7917135948978177dd) (by decide +kernel) psyx) (I (vgIso 9439488 2254 (vgSwaps 4 150113595246295) (by decide +kernel) psadc) (I (vgIso 35433482304 2254 (vgSwaps 4 119189830756578) (by decide +kernel) psadc) (I (vgIso 5370040640 2254 (vgSwaps 8 0x6c674830938b48f51185e8e0) (by decide +kernel) psadl) (I (vgIso 7518056448 2254 (vgSwaps 9 0x3483094cb38b48f51185e81f8df) (by decide +kernel) psadn) a4))))))) rfl (by decide +kernel)
lemma psadr : V 37590284480 (B 234) 8 :=
  vgPack [(9320640,7),(35433617472,5),(36516274176,5)] (I (vgProject 234 (by decide +kernel) psacz) (I (vgProject 234 (by decide +kernel) psvk) (I (vgProject 234 (by decide +kernel) psyi) a4))) rfl (by decide +kernel)
lemma psads : V 14376960 (B 1416) 5 :=
  vgPack [] (a4) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psadu : V 41886316992 (B 490) 10 :=
  vgPack [(37590284480,9),(39738300736,9),(9320640,7),(10119552,7),(41876093376,7),(10383360,6),(8788032,5),(36516274176,5),(9586944,5)] (I (vgProject 490 (by decide +kernel) psadr) (I (vgProject 490 (by decide +kernel) psvn) (I (vgProject 490 (by decide +kernel) psacz) (I (vgProject 490 (by decide +kernel) psvu) (I (vgProject 490 (by decide +kernel) pspx) (I (vgIso 10383360 490 (vgSwaps 4 62414671390098) (by decide +kernel) psads) (I (vgProject 490 (by decide +kernel) psvj) (I (vgProject 490 (by decide +kernel) psyi) (I (vgProject 490 (by decide +kernel) pswn) a4))))))))) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaeb : V 31146116928 (B 1890) 8 :=
  vgPack [(13962052416,7),(30072112896,7),(22554084672,6),(6555200,5),(7341824,5),(13962051584,5),(26850099200,5)] (I (vgIso 13962052416 1890 (vgSwaps 9 0x3468072074c984b50b78e4915d5) (by decide +kernel) psvu) (I (vgIso 30072112896 1890 (vgSwaps 8 0x8075092c938a88d5918535d5) (by decide +kernel) psvu) (I (vgProject 1890 (by decide +kernel) pspt) (I (vgIso 6555200 1890 (vgSwaps 6 0x20650938a48b5915d5) (by decide +kernel) psmi) (I (vgIso 7341824 1890 (vgSwaps 5 362870257172944341) (by decide +kernel) psmi) (I (vgIso 13962051584 1890 (vgSwaps 6 0x80884b50b78e4915d5) (by decide +kernel) psmi) (I (vgIso 26850099200 1890 (vgSwaps 6 0x88858b78e4918545d5) (by decide +kernel) psmi) a4))))))) rfl (by decide +kernel)
lemma psaed : V 62159588928 (B 1618) 7 :=
  vgPack [(53435436096,7)] (I (vgProject 1618 (by decide +kernel) psaan) a4) rfl (by decide +kernel)
lemma psaef : V 41886157248 (B 458) 7 :=
  vgPack [(37590141120,7)] (I (vgProject 458 (by decide +kernel) psada) a4) rfl (by decide +kernel)
set_option maxRecDepth 8192 in
lemma psaeg : V 41886316992 (B 462) 9 :=
  vgPack [(37590284480,8),(39738300736,8),(41886157248,8),(40812308864,8)] (I (vgIso 37590284480 462 (vgSwaps 9 0x60730948a78b6cd8517138977dd) (by decide +kernel) psaed) (I (vgProject 462 (by decide +kernel) psuj) (I (vgProject 462 (by decide +kernel) psaef) (I (vgProject 462 (by decide +kernel) psacb) a4)))) rfl (by decide +kernel)
lemma psaem : V 27269531200 (B 1626) 8 :=
  vgPack [(27262977600,7),(27269529600,7),(18258068544,5),(18543280128,5),(25776096768,5)] (I (vgIso 27262977600 1626 (vgSwaps 9 0x20660738950a78b6cd851713897) (by decide +kernel) psvu) (I (vgProject 1626 (by decide +kernel) psvv) (I (vgIso 18258068544 1626 (vgSwaps 5 488201461698201694) (by decide +kernel) pswp) (I (vgIso 18543280128 1626 (vgSwaps 4 80219527284830) (by decide +kernel) pswp) (I (vgIso 25776096768 1626 (vgSwaps 4 66606527764246) (by decide +kernel) pswp) a4))))) rfl (by decide +kernel)
lemma psaen : V 31146116928 (B 1386) 8 :=
  Z (xs := (vgSwaps 6 0x60878948a71489581b)) (by decide +kernel) psaem
lemma psaeo : V 61218229824 (B 3626) 8 :=
  Z (xs := (vgSwaps 10 0x88654628958948978984970b6178db)) (by decide +kernel) psaem
lemma psaeq : V 48330181440 (B 842) 8 :=
  vgPack [(39738149184,7),(47256177408,6),(44023417408,5)] (I (vgProject 842 (by decide +kernel) psuh) (I (vgProject 842 (by decide +kernel) psc) (I (vgIso 44023417408 842 (vgSwaps 3 13043808337) (by decide +kernel) psyo) a4))) rfl (by decide +kernel)
lemma psaet : V 9963904 (B 392) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaev : V 36516274176 (B 168) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psaex : V 39738149184 (B 360) 7 :=
  vgPack [(35442133056,5),(38664145152,5)] (I (vgIso 35442133056 360 (vgSwaps 5 416051251941025684) (by decide +kernel) psaet) (I (vgIso 38664145152 360 (vgSwaps 4 57742803941407) (by decide +kernel) psaev) a4)) rfl (by decide +kernel)
lemma psafc : V 9054336 (B 134) 4 :=
  vgPack [] (a4) rfl (by decide +kernel)
lemma psafd : V 10119552 (B 390) 7 :=
  vgPack [(9054336,5),(9586944,5)] (I (vgProject 390 (by decide +kernel) psafc) (I (vgProject 390 (by decide +kernel) psmi) a4)) rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafe : U 68719476735 (B 2015) 13 (B 2015) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2015 (by decide +kernel) psaeq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaff : U 68719476735 (B 2031) 13 (B 2031) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 55630052544 2031 (vgSwaps 16 0x5466c73ca84b48c58c40c60d5cd88d7914d17117598d97d9) (by decide +kernel) psacs)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafg : U 68719476735 (B 2039) 13 (B 2039) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2039 (by decide +kernel) psafd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafh : U 68719476735 (B 2042) 13 (B 2042) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2042 (by decide +kernel) psadu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafi : U 68719476735 (B 2043) 13 (B 2043) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2043 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafj : U 68719476735 (B 2045) 13 (B 2045) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2045 (by decide +kernel) psaex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafk : U 68719476735 (B 2046) 13 (B 2046) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2046 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafl : U 68719476735 (B 2047) 13 (B 2047) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 2047 (by decide +kernel) psadf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafm : U 68719476735 (B 3039) 13 (B 3039) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3039 (by decide +kernel) psql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafn : U 68719476735 (B 3055) 13 (B 3055) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3055 (by decide +kernel) psql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafo : U 68719476735 (B 3063) 13 (B 3063) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3063 (by decide +kernel) psql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafp : U 68719476735 (B 3066) 13 (B 3066) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 64356331520 3066 (vgSwaps 16 0x5466c73ca84b40c58c48c88d5cd60d7114d17917d98d9759) (by decide +kernel) psabz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafq : U 68719476735 (B 3067) 13 (B 3067) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3067 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafr : U 68719476735 (B 3069) 13 (B 3069) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3069 (by decide +kernel) psql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafs : U 68719476735 (B 3070) 13 (B 3070) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3070 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaft : U 68719476735 (B 3071) 13 (B 3071) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3071 (by decide +kernel) psql)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafu : U 68719476735 (B 3551) 13 (B 3551) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3551 (by decide +kernel) psaen)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafv : U 68719476735 (B 3567) 13 (B 3567) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 32723558400 3567 (vgSwaps 12 0x8866477c768880884b40c44f5925d58db79c) (by decide +kernel) psaeg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafw : U 68719476735 (B 3575) 13 (B 3575) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3575 (by decide +kernel) psaen)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafx : U 68719476735 (B 3578) 13 (B 3578) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3578 (by decide +kernel) psxf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafy : U 68719476735 (B 3579) 13 (B 3579) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3579 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psafz : U 68719476735 (B 3581) 13 (B 3581) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3581 (by decide +kernel) psaen)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaga : U 68719476735 (B 3582) 13 (B 3582) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3582 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagb : U 68719476735 (B 3583) 13 (B 3583) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3583 (by decide +kernel) psaen)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagc : U 68719476735 (B 3807) 13 (B 3807) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 48330181440 3807 (vgSwaps 6 0x5465c848950b85e8e0) (by decide +kernel) psaeq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagd : U 68719476735 (B 3823) 13 (B 3823) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 32723558400 3823 (vgSwaps 12 0x8866477c768880884b40c44f5925d58db79c) (by decide +kernel) psadp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psage : U 68719476735 (B 3831) 13 (B 3831) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 47256177408 3831 (vgSwaps 6 0x5465c848950b85e8e0) (by decide +kernel) psaex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagf : U 68719476735 (B 3834) 13 (B 3834) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3834 (by decide +kernel) psyn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagg : U 68719476735 (B 3835) 13 (B 3835) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3835 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagh : U 68719476735 (B 3837) 13 (B 3837) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 64440241920 3837 (vgSwaps 7 0x5465c848958a50b85e8e0) (by decide +kernel) psyr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagi : U 68719476735 (B 3838) 13 (B 3838) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3838 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagj : U 68719476735 (B 3839) 13 (B 3839) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3839 (by decide +kernel) psuy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagk : U 68719476735 (B 3935) 13 (B 3935) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 46182173376 3935 (vgSwaps 9 0x5465c720748950b4cb85e8df81f) (by decide +kernel) psaeq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagl : U 68719476735 (B 3951) 13 (B 3951) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 64356331520 3951 (vgSwaps 16 0x5466c73ca84b40c58c48c88d5cd60d7114d17917d98d9759) (by decide +kernel) psacx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagm : U 68719476735 (B 3959) 13 (B 3959) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 45108338688 3959 (vgSwaps 9 0x5463485c84cb48f51185e8df81f) (by decide +kernel) psaex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagn : U 68719476735 (B 3962) 13 (B 3962) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 64356331520 3962 (vgSwaps 16 0x5466c73ca84b40c58c48c88d5cd60d7114d17917d98d9759) (by decide +kernel) psaai)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psago : U 68719476735 (B 3963) 13 (B 3963) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3963 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagp : U 68719476735 (B 3965) 13 (B 3965) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 62292233856 3965 (vgSwaps 10 0x5465c720748958a50b4cb85e8df81f) (by decide +kernel) psyr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagq : U 68719476735 (B 3966) 13 (B 3966) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3966 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagr : U 68719476735 (B 3967) 13 (B 3967) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 64356331520 3967 (vgSwaps 16 0x5466c73ca84b40c58c48c88d5cd60d7114d17917d98d9759) (by decide +kernel) psabb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psags : U 68719476735 (B 3999) 13 (B 3999) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 3999 (by decide +kernel) psaem)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagt : U 68719476735 (B 4015) 13 (B 4015) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 55630049280 4015 (vgSwaps 12 0x48c58c40c60d5cd88d7914d17117598d97d9) (by decide +kernel) pszo)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagu : U 68719476735 (B 4023) 13 (B 4023) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4023 (by decide +kernel) psaeo)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagv : U 68719476735 (B 4026) 13 (B 4026) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 53448481856 4026 (vgSwaps 11 0x5465c848958a50b3cc44e6d875a85e8e0) (by decide +kernel) psxf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagw : U 68719476735 (B 4027) 13 (B 4027) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4027 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagx : U 68719476735 (B 4029) 13 (B 4029) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4029 (by decide +kernel) psaeo)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagy : U 68719476735 (B 4030) 13 (B 4030) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4030 (by decide +kernel) psrc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psagz : U 68719476735 (B 4031) 13 (B 4031) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4031 (by decide +kernel) psaeo)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psaha : U 68719476735 (B 4063) 13 (B 4063) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4063 (by decide +kernel) psaem)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psahb : U 68719476735 (B 4079) 13 (B 4079) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4079 (by decide +kernel) psvi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psahc : U 68719476735 (B 4087) 13 (B 4087) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4087 (by decide +kernel) psaeb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psahd : U 68719476735 (B 4091) 13 (B 4091) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4091 (by decide +kernel) psra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psahe : U 68719476735 (B 4093) 13 (B 4093) :=
  i1 vgProper vgNodup (by decide +kernel) (vgIso 61218229824 4093 (vgSwaps 7 0x5465c848958a50b85e8e0) (by decide +kernel) psaeb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma psahf : U 68719476735 (B 4094) 13 (B 4094) :=
  i1 vgProper vgNodup (by decide +kernel) (vgProject 4094 (by decide +kernel) psrc)
abbrev vgMasks : List ℕ := [2015, 2031, 2039, 2042, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3066, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3578, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3834, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3962, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4026, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4090, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgFull : d6 c9 g4 58781082050 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCoverRoot : (u7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 [] c9 (l6 c9 g4 [] a3)).all (fun s => vgMasks.any (fun m => s.ws.map J.tt == B m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC : c5 c9 13 := bA vgFull vgProper vgCoverRoot (I psafe (I psaff (I psafg (I psafh (I psafi (I psafj (I psafk (I psafl (I psafm (I psafn (I psafo (I psafp (I psafq (I psafr (I psafs (I psaft (I psafu (I psafv (I psafw (I psafx (I psafy (I psafz (I psaga (I psagb (I psagc (I psagd (I psage (I psagf (I psagg (I psagh (I psagi (I psagj (I psagk (I psagl (I psagm (I psagn (I psago (I psagp (I psagq (I psagr (I psags (I psagt (I psagu (I psagv (I psagw (I psagx (I psagy (I psagz (I psaha (I psahb (I psahc (I pstl (I psahd (I psahe (I psahf (I pslw a4))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(9938394685:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c9 (Dg c9) (g5 y0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp cF i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 y0 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 y0 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (bG Fs (Nat.le_of_not_lt h))
 have hfin:g5 (I3 C.gates y0) C.output=g4:=by
  rw [← cE,g5,bM,List.map_map]
  congr 1;unfold y0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O9 (nu2:=1) (bN C.gates hF G7.1 G7.2.1 12 y0 (Dg c9) Fs cT hinv C.output hfin) hs (by rw [Yg];exact hN)
 rw [← G7.2.2] at hb
 exact bC hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (9938394685:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125032__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr

def vgWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [10, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [18, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [23, 22]⟩, ⟨.or, [21, 24]⟩], 25⟩
theorem vgBasis : PEqualNP.MetaComplexity.FanInTwo vgWitness := by
  intro g hg
  simp only [vgWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125032__k14_aux

open PEqualNP.Outside.V_meta_125032__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125032__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9938394685 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9938394685 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨vgWitness, vgBasis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
