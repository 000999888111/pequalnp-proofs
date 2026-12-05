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
  Projection veto checker adapted from bose317's V_meta_125399__k14.lean.
  Extension proof adapted from bose317's V_meta_125399__k14.lean (Apache-2.0).
-/

namespace PEqualNP.Outside.V_meta_124750__k15_aux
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
def g4:ℕ:=4441784148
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
lemma cE:w8 (Fq.map (fun p=>(4441784148:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
lemma Es {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma O7 (L:W ℕ):∀ (am a:ℕ),a ∈ z9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z9] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma W0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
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
lemma Yu {K m:ℕ}
  (d:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (h:U c9 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n4 (e8 c9) (g2 c9) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp d x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g4&&&c9=g4:=G7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def Q2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Q2 M A<->x ∈ l7 M A:=by
 simp only[Q2,l7,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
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
abbrev w7 (cell target ngoal m60 guard k:ℕ) (s:g7):ac :=
 !k8 cell target ngoal m60 guard k true s.ls s.pz s.ws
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

lemma vq : a3.all (fun x => (Nat.land x c9 == x) && (x != 0) && (x != c9)) = true := by decide +kernel
lemma vr : a3.Nodup := by decide +kernel
abbrev vgT (M : ℕ) : ℕ := g4 &&& M
abbrev vib (M : ℕ) : ℕ := 2 ^ (t1 M (vgT M) (List.range i7)).length - 1
abbrev vax := Nat × Nat × List Nat

def vd5 (b : vax) : Bool :=
  let m := b.1
  let t := vgT m
  let bits := vib m
  let k := b.2.1
  (m &&& c9 == m) && (t != 0) && (t != m) &&
    d6 m t (m ^^^ t) bits 0 0 k [] &&
    a5 m t (m ^^^ t) bits 0 0 k [] [] b.2.2

def vbd (m : Nat) (pool : List Nat) (ws : List J) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun k => Nat.beq k 0)
    (fun w _ ih k =>
      let x := Nat.land w.tt m
      if x == 0 || x == m then ih (k-1)
      else if pool.contains x then ih k else false) ws

lemma vhv (m : Nat) (a : List Nat) (ws : List J) :
    ∀ k, vbd m a ws k = true →
      k ≤ ((ws.map J.tt).filter (g1 m)).length ∧
      (ws.map J.tt).all (fun x => g1 m x || a.contains (x &&& m)) = true := by
  induction ws with
  | nil =>
    intro k h
    change Nat.beq k 0 = true at h
    simp [Nat.eq_of_beq_eq_true h]
  | cons w tail ih =>
    intro k h
    change (if (Nat.land w.tt m == 0 || Nat.land w.tt m == m) then
      vbd m a tail (k-1) else
      if a.contains (Nat.land w.tt m) then vbd m a tail k else false) = true at h
    have same : ((Nat.land w.tt m == 0 || Nat.land w.tt m == m) : Bool) = g1 m w.tt := by
      apply Bool.eq_iff_iff.mpr
      simp [u0, Bool.or_eq_true, beq_iff_eq]
    rw [same] at h
    cases hz : g1 m w.tt with
    | true =>
      rw [hz] at h
      obtain ⟨len,all⟩:=ih _ h
      simp only [List.map_cons,List.filter_cons,hz,↓reduceIte,List.length_cons,
        List.all_cons,Bool.true_or,Bool.true_and,all,and_true]
      omega
    | false =>
      rw [hz] at h
      rw [i0] at h
      cases good : a.contains (w.tt &&& m) with
      | false => simp only [good,Bool.false_eq_true,↓reduceIte] at h
      | true =>
        have ht : vbd m a tail k = true := by
          simpa only [good,Bool.false_eq_true,↓reduceIte] using h
        obtain ⟨hle,all⟩ := ih _ ht
        simp only [List.map_cons,List.filter_cons,hz,↓reduceIte,
          List.all_cons,Bool.false_or,good,Bool.true_and,all,and_true]
        exact hle

inductive vab where
| leaf : vax → vab
| branch : Nat → vab → vab → vab

def veq : vab → Bool
| .leaf b => vd5 b
| .branch _ l r => veq l && veq r

def vbv (x : Nat) : vab → vax
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vbv x l else vbv x r

def vbx : vab → List vax
| .leaf a => [a]
| .branch _ l r => vbx l ++ vbx r

def vbe (tree : vab) (key : Nat → List J → Nat) (k : Nat) (ws : List J) : Bool :=
  M7 (key k ws) fun x =>
    if x == 0 then false
    else let b := vbv x tree
         vbd b.1 b.2.2 ws (k-b.2.1)

def vfh (f : Nat → List J → Bool) (M target ng bits guard : Nat) :
    Nat → Bool → Nat → Nat → List J → Bool
| 0, nb, ls, z, ws => k8 M target ng bits guard 0 nb ls z ws
| 1, nb, ls, z, ws => k8 M target ng bits guard 1 nb ls z ws
| 2, nb, ls, z, ws => k8 M target ng bits guard 2 nb ls z ws
| k+3, nb, ls, z, ws =>
  if f (k+3) ws then false else
    u8 target ws || (u9 M bits guard (k+2) (nb,⟨ls,z,ws⟩)).any
      (fun q => vfh f M target ng bits guard (k+2) q.1 q.2.ls q.2.pz q.2.ws)

def vgVQ (Q : ℕ) (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (Q&&&M) k 1 (l7 M A)

def vgUQ (Q : ℕ) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (e8 M) (g2 M) (Q&&&M) 1 0 zs S

lemma vh6 {Q : ℕ} {M K:ℕ} {A:W ℕ} (h:vgUQ Q M A K []) :
  vgVQ Q M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d

def vgXQ (Q : ℕ) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (E4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)

def vaw (Q : ℕ) (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))

lemma ve7 {Q : ℕ} (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  vgXQ Q M d g j h i K f e A =
   (vaw Q M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t1 M d (List.range i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl

lemma vd9 {Q : ℕ} {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:vaw Q M d f j g i K e=true) :
  vgXQ Q M d f j g i K e (l6 M d e A) A=true:=by
 rw[ve7,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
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

lemma vgz {Q : ℕ} {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:vgXQ Q M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,vgVQ Q p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  vgUQ Q M A K zu:=by
 unfold vgXQ at zr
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
  have z2:d&&&p.1=Q&&&p.1:=by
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

lemma vep {Q : ℕ} {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:vgXQ Q M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,vgVQ Q p.1 A (p.2 - 1))
  (ev : ℕ → ℕ → ℕ → ℕ → ℕ → W J → ac)
  (yes : e ≠ 0 → e ≠ M →
    (∀ p ∈ d, p.1 &&& M = p.1 ∧ e &&& p.1 ≠ 0 ∧ e &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ k7 (e8 p.1) (g2 p.1) (e &&& p.1) (p.2 - 1) 1 (l7 p.1 A)) →
    ∀ (ls z : ℕ) (zs : W ℕ) (ws : W J), (ws.map J.tt).Nodup →
      (∀ w ∈ ws,d9 M (t1 M e (List.range i7)) d w) →
      q5 (fun m => l7 m A) d K 1 z ws →
      n4 (e8 M) (g2 M) e 1 ls zs (ws.map J.tt).toFinset → zs.length ≤ K →
      ev (M ^^^ e) (2^(t1 M e (List.range i7)).length - 1) (f8 d.length) ls z ws = true)
  (zq:(u7 zf k g K zr M m).all
   (fun s=>!ev z1 zf k s.ls s.pz s.ws)=true) :
  vgUQ Q M A K zr:=by
 have zz:=zc;unfold vgXQ at zc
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
  have q:e&&&p.1=Q&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>P3 (zd w hw);apply vgz zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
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
 have h1:=yes xe xd o 0 (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !ev z1 zf k 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2

lemma vea {Q : ℕ} {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J} {A zr:W ℕ}
  (zc:vgXQ Q M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,vgVQ Q p.1 A (p.2 - 1))
  (zq:(u7 zf k g K zr M m).all
    (fun s=>!k8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  vgUQ Q M A K zr :=
  vep zc hL (fun ng bits guard => k8 M e ng bits guard K true)
    (fun hn hf hl ls z zs ws nd wd q tr le =>
      Eu hn hf (Y5 M e (List.range i7)) hl K true ls z zs ws nd wd q tr le) zq

lemma vic {Q : ℕ} {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:vaw Q M d g j f h K e=true)
  (hL:∀ p ∈ e,vgVQ Q p.1 A (p.2 - 1))
  (i:(u7 j f h K k M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  vgUQ Q M A K k :=
 vea (vd9 l) hL i

lemma va6 {Q : ℕ} {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:vaw Q M d g j f h K e=true)
  (hL:∀ p ∈ e,vgVQ Q p.1 A (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  vgVQ Q M A K :=
 vh6 (vic k hL i)

def vdp : Nat → Nat → List (Nat × Nat)
| 0, _ => []
| n+1, p =>
  let d := p % 4096
  if d == 0 then [] else ((d-1)/64,(d-1)%64) :: vdp n (p/4096)

def vhi (code M M' T T' : Nat) (A A' : List Nat) : Bool :=
  let f := m8 (vdp 64 code)
  f M == M' && f (T &&& M) == (T' &&& M') &&
    (Q2 M A).all (fun w => (Q2 M' A').contains (f w))

lemma vgTr (code : Nat) {M M' T T' k : Nat} {A A' : List Nat}
    (ok : vhi code M M' T T' A A' = true)
    (h : vgVQ T' M' A' k) : vgVQ T M A k := by
  unfold vhi at ok
  dsimp only at ok
  simp only [ah,beq_iff_eq,bt,bu] at ok
  obtain ⟨⟨hm,ht⟩,coverage⟩:=ok
  intro b
  have on := Yr (vdp 64 code) M (T&&&M) k 1 (l7 M A) b
  rw [hm,ht] at on
  apply h
  apply D5 on
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  exact Dx.mp (coverage x (Dx.mpr hx))

lemma vm (code : Nat) {M M' T T' k : Nat} {A A' : List Nat}
    (h : vgVQ T' M' A' k) (ok : vhi code M M' T T' A A' = true) :
    vgVQ T M A k :=
  vgTr code ok h

lemma vfd {M E z : Nat} {A : ad Nat}
    (sub : M &&& E = M) (b : Bool)
    (h : Fv (e8 M) (g2 M) b A z) (f : Nat → Nat)
    (agree : ∀ x ∈ A, f x &&& M = x) :
    ∃ w, w &&& M = z ∧ Fv (e8 E) (g2 E) b (A.image f) w := by
  have nonflat (w : Nat) (hw : w&&&M=z) (hz : z≠0 ∧ z≠M) : w≠0 ∧ w≠E := by
    constructor
    · rintro rfl
      simp at hw
      exact hz.1 hw.symm
    · rintro rfl
      rw [Nat.and_comm,sub] at hw
      exact hz.2 hw.symm
  cases b with
  | false =>
    obtain ⟨x,y,hne,rfl,hxy⟩:=h
    have hfx := agree x (by simp)
    have hfy := agree y (by simp)
    have ne : f x ≠ f y := by intro eq; rw [eq,hfy] at hfx; exact hne hfx.symm
    have hp := Finset.mem_filter.mp hxy
    rcases Finset.mem_insert.mp hp.1 with h0 | h1
    · have eq : (f x&&&f y)&&&M=z := by rw [q9,hfx,hfy,h0]
      exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
    · have eq : (f x|||f y)&&&M=z := by rw [r8,hfx,hfy,Finset.mem_singleton.mp h1]
      exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  | true =>
    obtain ⟨x,rfl,hx⟩:=h
    have hz:=Finset.mem_filter.mp hx
    have eq : (E^^^f x)&&&M=z := by rw [H1 sub,agree x (by simp),Finset.mem_singleton.mp hz.1]
    exact ⟨_,eq,f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩

lemma vbw {M E z : Nat} {S S' : ad Nat} {b : Bool}
    (sub : M &&& E = M) (h : q4 (e8 M) (g2 M) b S z S')
    (f : Nat → Nat) (agree : ∀ x ∈ S, f x &&& M=x) :
    ∃ (w : Nat) (g : Nat → Nat), (∀ x ∈ S', g x &&& M=x) ∧
      q4 (e8 E) (g2 E) b (S.image f) w (S'.image g) := by
  obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
  have ra : r ⊆ S := by rw [eq]; exact Finset.subset_union_right
  obtain ⟨w,split,hw⟩:=vfd sub b hg f (fun x hx=>agree x (eq ▸ Finset.mem_union_left _ hx))
  have hn : w ∉ S.image f := by
    intro h
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
    have old:=agree x hx
    rw [he,split] at old
    exact fresh (old.symm ▸ hx)
  let g:=fun x=>if x=z then w else f x
  have gz : g z=w := by simp [g]
  have gr : ∀ x ∈ r, g x=f x := by
    intro x hx
    have ne : x≠z := fun h=>fresh (h ▸ ra hx)
    simp [g,ne]
  refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · rw [gz,split]
    · rw [gr _ old,agree _ (ra old)]
  · rw [eq,Finset.image_union]
  · rw [Finset.image_insert,gz,Finset.image_congr gr]

lemma vef {M E target : Nat} (sub : M &&& E=M) (zs : List Nat) :
    ∀ nu (S : ad Nat) (f : Nat → Nat),
      i8 (e8 M) (g2 M) target nu zs S →
      (∀ x ∈ S, f x &&& M=x) →
      ∃ y vs, y&&&M=target ∧ vs.length=zs.length ∧ i8 (e8 E) (g2 E) y nu vs (S.image f) := by
  induction zs with
  | nil =>
    intro nu S f tr ok
    change S={target} at tr
    subst S
    exact ⟨f target,[],ok target (by simp),rfl,by simp [i8]⟩
  | cons z zs ih =>
    intro nu S f tr ok
    obtain ⟨S',hb | ⟨hn,hu,rest⟩⟩:=tr
    · obtain ⟨w,g,agree,step⟩:=vbw sub hb.1 f ok
      obtain ⟨y,vs,hy,hlen,out⟩:=ih nu S' g hb.2 agree
      exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inl ⟨step,out⟩⟩
    · obtain ⟨w,g,agree,step⟩:=vbw sub hu f ok
      obtain ⟨y,vs,hy,hlen,out⟩:=ih (nu-1) S' g rest agree
      exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inr ⟨hn,step,out⟩⟩

def vdi (d : Nat) : Nat := 2^(36+d)-1
def vgY (j : Nat) : Nat := g4+68719476736*j

lemma ve9 (d y : Nat) (hy : y &&& c9=g4) :
    ∃ j<2^d, y&&&vdi d=vgY j := by
  change y &&& (2^36-1)=g4 at hy
  rw [Nat.and_two_pow_sub_one_eq_mod] at hy
  change y % 68719476736 = g4 at hy
  unfold vdi vgY
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=g4+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb : y%(68719476736*2^d)<68719476736*2^d :=
    Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega

def vay (d j K : Nat) (U' : List Nat) : Prop :=
  ∀ y zs, y&&&vdi d=vgY j → zs.length≤K →
    ¬i8 (e8 (vdi d)) (g2 (vdi d)) y 1 zs U'.toFinset

def va9 (d j K m k : Nat) (U' : List Nat) : Bool :=
  (m &&& vdi d == m) && (vgY j &&& m != 0) && (vgY j &&& m != m) &&
  decide (K≤k+(U'.toFinset.filter (fun w=>g1 m w=true)).card)

lemma vbl {d j K m k : Nat} {U' : List Nat}
    (ok : va9 d j K m k U' = true) (h : vgVQ (vgY j) m U' k) :
    vay d j K U' := by
  simp only [va9,ah,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok
  intro y zs hy hl tr
  have hp : y&&&m=vgY j&&&m := by rw [←hy,Nat.and_assoc,Nat.and_comm (vdi d),sub]
  have inv : ∀ x ∈ U'.toFinset, j9 m (l7 m U') (x&&&m) := by
    intro x hx
    by_cases h0 : x&&&m=0
    · exact Or.inl h0
    by_cases h1 : x&&&m=m
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩),h0,h1⟩))
  obtain ⟨n,len,proof⟩:=Dy sub (by rw [hp];exact hn) (by rw [hp];exact hf) zs 1 _ _ tr inv
  rw [hp] at proof
  exact h (O9 proof (by omega) (le_refl 1))

abbrev vac := Nat × Nat × Nat

def vai (d K : Nat) (U' : List Nat) (b : vac) : Bool :=
  (b.1 &&& vdi d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
  decide (K ≤ b.2.2 + (U'.toFinset.filter (fun w => g1 b.1 w = true)).card)

def vbu (d K : Nat) (U' : List Nat) (L : List vac) : Bool :=
  L.all (vai d K U') &&
    (List.range (2^d)).all (fun j => L.any (fun b => vgY j &&& b.1 == b.2.1))

lemma vav {d K : Nat} {U' : List Nat} {L : List vac}
    (shape : L.all (vai d K U') = true)
    (covers : ∀ j ∈ List.range (2^d), L.any (fun b => vgY j &&& b.1 == b.2.1) = true)
    (proofs : ∀ b ∈ L, vgVQ b.2.1 b.1 U' b.2.2) :
    ∀ j ∈ List.range (2^d), vay d j K U' := by
  have checked := List.all_eq_true.mp shape
  intro j hj
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp (covers j hj)
  have same := beq_iff_eq.mp eq
  apply vbl (m := b.1) (k := b.2.2)
  · unfold va9
    rw [same]
    exact checked b hb
  · have masked : b.2.1 &&& b.1 = vgY j &&& b.1 := by rw [← same, Nat.and_assoc, Nat.and_self]
    simpa only [vgVQ, masked] using proofs b hb

lemma vt {d K : Nat} {U' : List Nat} {L : List vac}
    (ok : vbu d K U' L = true)
    (proofs : ∀ b ∈ L, vgVQ b.2.1 b.1 U' b.2.2) :
    ∀ j ∈ List.range (2^d), vay d j K U' := by
  simp only [vbu, ah, List.all_eq_true] at ok
  exact vav (List.all_eq_true.mpr ok.1) ok.2 proofs

def vp (start length : Nat) (L : List vac) : Bool :=
  (List.range length).all (fun i => L.any (fun b => vgY (start+i) &&& b.1 == b.2.1))

lemma va7 {d K width : Nat} {U' : List Nat} {L : List vac}
    (pos : 0 < width) (sh : L.all (vai d K U') = true)
    (blocks : ∀ q ∈ List.range ((2^d+width-1)/width),
      vp (q*width) width L = true)
    (proofs : ∀ b ∈ L, vgVQ b.2.1 b.1 U' b.2.2) :
    ∀ j ∈ List.range (2^d), vay d j K U' := by
  apply vav sh ?_ proofs
  intro j hj
  have below := List.mem_range.mp hj
  have lt : (j / width + 1) * width ≤ 2^d+width-1 := by
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.div_mul_le_self j width
    omega
  have b : j / width < (2^d+width-1)/width :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le pos).mpr lt)
  have rem : j % width < width := Nat.mod_lt j pos
  have h := List.all_eq_true.mp (blocks (j / width) (List.mem_range.mpr b))
    (j % width) (List.mem_range.mpr rem)
  change L.any (fun b => vgY (j / width * width + j % width) &&& b.1 == b.2.1) = true at h
  rw [Nat.mul_comm (j / width) width, Nat.div_add_mod] at h
  exact h

lemma vu (a d K : Nat) (U' : List Nat) (f : Nat → Nat)
    (sub : c9&&&vdi d=c9)
    (ok : (B a).all (fun w=>f (w&&&c9)&&&c9==w&&&c9)=true)
    (eq : (l7 c9 (B a)).image f = U'.toFinset)
    (all : ∀ j ∈ List.range (2^d),vay d j K U') : U c9 (B a) K (B a) := by
  intro zs S hl hs req tr
  have es : S=l7 c9 (B a) := by
    apply Finset.Subset.antisymm hs
    intro x hx
    simp only [l7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
    obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
    exact req w hw
  have agree : ∀ x ∈ S,f x&&&c9=x := by
    intro x hx
    have vv:=hs hx
    simp only [l7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at vv
    obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv
    exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
  have h := n9 tr
  rw [G7.2.2] at h
  obtain ⟨y,vs,hy,hv,tr'⟩:=vef sub zs 1 S f h agree
  obtain ⟨j,hj,out⟩:=ve9 d y hy
  rw [es,eq] at tr'
  exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'

abbrev vba (M T : Nat) := 2^(t1 M T (List.range i7)).length - 1

theorem vn {M T K : Nat} {A : List Nat} (lanes : List (Nat × Nat))
    (data : vaw T M T (M^^^T) (vba M T) (f8 lanes.length) (l4 K lanes) K lanes = true)
    (deps : ∀ p ∈ lanes, vgVQ T p.1 A (p.2 - 1))
    (check : (u7 (vba M T) (f8 lanes.length) (l4 K lanes) K [] M (l6 M T lanes A)).all
      (fun s => !k8 M T (M^^^T) (vba M T) (f8 lanes.length) K true s.ls s.pz s.ws) = true) :
    vgVQ T M A K :=
  va6 data deps check

def v5 (M T : Nat) (b : vax) : Bool :=
  let m := b.1
  let t := T &&& m
  let bits := 2^(t1 m t (List.range i7)).length-1
  let k := b.2.1
  (m &&& M == m) && (t != 0) && (t != m) &&
    vaw T m t (m ^^^ t) bits 0 0 k [] &&
    a5 m t (m ^^^ t) bits 0 0 k [] [] b.2.2

lemma ve8 {M T : Nat} {b : vax} (h : v5 M T b = true) :
    b.1 &&& M = b.1 ∧ T &&& b.1 ≠ 0 ∧ T &&& b.1 ≠ b.1 ∧ vgVQ T b.1 b.2.2 b.2.1 := by
  unfold v5 at h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨s,h0⟩,h1⟩,data⟩,checked⟩ := h
  exact ⟨s,h0,h1,va6 data a4 checked⟩

def v6 (M T : Nat) : vab → Bool
  | .leaf b => v5 M T b
  | .branch _ l r => v6 M T l && v6 M T r

lemma vhg (M T : Nat) (tree : vab) (x : Nat) (h : v6 M T tree = true) :
    v5 M T (vbv x tree) = true := by
  induction tree with
  | leaf b => exact h
  | branch n l r il ir =>
    simp only [v6,Bool.and_eq_true] at h
    simp only [vbv]
    split
    · exact il h.1
    · exact ir h.2

def vhh (M T : Nat) (f : Nat → List J → Bool) : Prop :=
  ∀ k nu ws zs, nu ≤ 1 → (ws.map J.tt).Nodup →
    i8 (e8 M) (g2 M) T nu zs (ws.map J.tt).toFinset →
    zs.length ≤ k → f k ws = false

lemma veg {M T : Nat} {tree : vab} (key : Nat → List J → Nat) (valid : v6 M T tree = true) :
    vhh M T (vbe tree key) := by
  intro k nu ws zs hun nd tr hl
  unfold vbe
  rw [Ah]
  split
  · rfl
  · let b := vbv (key k ws) tree
    change vbd b.1 b.2.2 ws (k-b.2.1) = false
    cases e : vbd b.1 b.2.2 ws (k-b.2.1) with
    | false => rfl
    | true =>
      exfalso
      have vb : v5 M T b = true := vhg M T tree (key k ws) valid
      obtain ⟨sub,h0,h1,refute⟩ := ve8 vb
      obtain ⟨count,ok⟩ := vhv _ _ _ _ e
      let xs := ws.map J.tt
      have avail : ∀ x ∈ xs.toFinset, j9 b.1 (l7 b.1 b.2.2) (x &&& b.1) := by
        intro x hx
        have found := List.all_eq_true.mp ok x (List.mem_toFinset.mp hx)
        rcases (af _ _) ▸ found with flat | good
        · rcases (u0 _ _).mp flat with e0 | e1
          · exact Or.inl e0
          · exact Or.inr (Or.inl e1)
        · by_cases e0 : x &&& b.1 = 0
          · exact Or.inl e0
          by_cases e1 : x &&& b.1 = b.1
          · exact Or.inr (Or.inl e1)
          exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr
               ⟨_,List.contains_iff_mem.mp good,by rw [Nat.and_assoc,Nat.and_self]⟩),e0,e1⟩))
      have eq : (xs.filter (g1 b.1)).toFinset =
          xs.toFinset.filter (fun w => g1 b.1 w = true) := by ext x; simp
      have card := List.toFinset_card_of_nodup (nd.filter (g1 b.1))
      change (xs.filter (g1 b.1)).toFinset.card = _ at card
      rw [eq] at card
      obtain ⟨n,hlen,build⟩ := Dy sub h0 h1 zs nu xs.toFinset _ tr avail
      exact refute (O9 build (by omega) hun)

def vfe (top rep mask p q r s t hi : Nat) : List J → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat)
    (fun hits score => Nat.land (Nat.shiftRight hits (top - 10)) score)
    (fun w _ next hits score =>
      M7 (Nat.land mask (Nat.mul w.tt rep)) fun v =>
      M7 (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
      M7 (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
      M7 (Nat.land hits (Nat.lor (Nat.lor flat good) (Nat.sub hi (Nat.xor v t)))) fun live =>
        Bool.rec (motive := fun _ => Nat)
          (next live (Nat.add score (Nat.shiftRight (Nat.land hi flat) top))) 0
          (Nat.beq live 0))

def vam (top rep mask p q r s t lb k : Nat) (ws : List J) : Nat :=
  M7 (Nat.shiftLeft rep top) fun hi =>
    vfe top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 k)))

abbrev v4 := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vah {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : v4) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vd4 (pitch i : Nat) (d : v4) : vax :=
  vah (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vaf (pitch : Nat) (d : v4) : Nat → Nat → Nat → vab
  | 0, l, _ => .leaf (vd4 pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vd4 pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vaf pitch d k l mid) (vaf pitch d k mid r)

abbrev vau (pitch count height : Nat) (d : v4) :=
  vaf pitch d height 0 count
abbrev vaj := Nat → Nat → List J → Bool

def vx (on0 on1 : vaj) (nb : Bool) : vaj :=
  if nb then on1 else on0

def v7 (M T bits guard k : Nat) (on0 on1 : vaj) (nb : Bool) : vaj :=
  if nb then Q1 M T bits guard (Nat.shiftRight guard 4) (k+2) on0 on1
  else P6 M T bits guard (Nat.shiftRight guard 4) (k+2) on0

lemma veb {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (on0 on1 : vaj) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=c8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u8 target st0.ws||(u9 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>vx on0 on1 q.1 q.2.ls q.2.pz q.2.ws))=true ->
   v7 M target (2^pairs.length - 1) (f8 lanes.length) k on0 on1 nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w6];exact ble_eq.mpr t
 cases nb
 . unfold v7 u9;simp only[ae,↓reduceIte,aj,an];unfold P6;simp only[g3,A0,P9,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,vx,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[w6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ex M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold v7 u9;simp only[↓reduceIte,ai,ao];unfold Q1;simp only[g3,A0,P9,Q0,Fd,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,vx,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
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
       . simp only[hc,↓reduceIte,List.any_map,bs,vx,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O2 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma vdm (f i m g e k2:ℕ) (p:ac×g7) (on0 on1 : vaj) :
  v7 f i g e k2 on0 on1 p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u8 i p.2.ws||(u9 f g e (succ (succ k2)) p).any
    (fun q=>vx on0 on1 q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold v7 u9;simp only[s,ae,↓reduceIte,aj,an];unfold P6;simp only[e9,P9,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs,vx]
     cases n:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ex f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold v7 u9;simp only[s,↓reduceIte,ai,ao];unfold Q1;simp only[e9,P9,Q0,Fd,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,vx,af]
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
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs,vx];rw[beq_eq.mp j];rw[O2 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d


def vag (key : Nat → List J → Bool) (M target ng bits guard : Nat) :
    Nat → vaj × vaj :=
  Nat.rec (w3 M target ng bits guard 0) fun k ih =>
    match k with
    | 0 => w3 M target ng bits guard 1
    | 1 => w3 M target ng bits guard 2
    | j+2 =>
      let step := v7 M target bits guard j ih.1 ih.2
      (fun ls pz ws => if key (j+3) ws then false else step false ls pz ws,
       fun ls pz ws => if key (j+3) ws then false else step true ls pz ws)

abbrev vw (key : Nat → List J → Bool) (M target ng bits guard k : Nat) (nb : Bool) : vaj :=
  vx (vag key M target ng bits guard k).1 (vag key M target ng bits guard k).2 nb

lemma vaz (key : Nat → List J → Bool) (M T ng bits guard k : Nat)
    (nb : Bool) (ls pz : Nat) (ws : List J) :
    vw key M T ng bits guard (k+3) nb ls pz ws =
    (if key (k+3) ws then false else
      v7 M T bits guard k (vw key M T ng bits guard (k+2) false)
        (vw key M T ng bits guard (k+2) true) nb ls pz ws) := by
  cases nb <;> rfl

lemma vbi {key : Nat → List J → Bool} {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (safe : vhh M target key)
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
   vw key M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k
 induction k with
 | zero =>
   intro nb ls pz zs ws nd wd q tr le
   have old := Eu z y hp t 0 nb ls pz zs ws nd wd q tr le
   cases nb <;> simpa [vw,vx,vag,k8] using old
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws nd wd q tr le
   have old := Eu z y hp t 1 nb ls pz zs ws nd wd q tr le
   cases nb <;> simpa [vw,vx,vag,k8] using old
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws nd wd q tr le
    have old := Eu z y hp t 2 nb ls pz zs ws nd wd q tr le
    cases nb <;> simpa [vw,vx,vag,k8] using old
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have hs := safe (k+3) nb.toNat ws zs (by cases nb <;> decide) e (n9 d) f
    rw [vaz,hs]
    simp only [Bool.false_eq_true,↓reduceIte]
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=c8 pz l :=
     (t9 lanes.length pz j.1).mp (D2 t e m j (n9 d) f)
    apply veb (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k
      (vw key M target (M^^^target) (2^pairs.length-1) (f8 lanes.length) (k+2) false)
      (vw key M target (M^^^target) (2^pairs.length-1) (f8 lanes.length) (k+2) true)
      nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,vx,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,vx,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩


lemma vdj (key : Nat → List J → Bool) (M T ng bits guard k : Nat) (L : List (Bool × g7))
    (nr : L.all (fun p => !u8 T p.2.ws) = true)
    (nc : (L.flatMap (u9 M bits guard (k+2))).all
      (fun p => !vw key M T ng bits guard (k+2) p.1 p.2.ls p.2.pz p.2.ws) = true) :
    L.all (fun p => !vw key M T ng bits guard (k+3) p.1 p.2.ls p.2.pz p.2.ws) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  cases h : vw key M T ng bits guard (k+3) p.1 p.2.ls p.2.pz p.2.ws
  · rfl
  · exfalso
    rw [vaz] at h
    split at h
    · contradiction
    · have step := vdm M T ng bits guard k p _ _ h
      have noGoal : u8 T p.2.ws = false := by simpa using List.all_eq_true.mp nr p hp
      rw [noGoal,Bool.false_or] at step
      obtain ⟨q,hq,hyes⟩ := List.any_eq_true.mp step
      have hno := List.all_eq_true.mp nc q (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
      have bad : vw key M T ng bits guard (k+2) q.1 q.2.ls q.2.pz q.2.ws = true := by
        cases b : q.1 <;> simpa [vw,vx,b] using hyes
      simp [bad] at hno

lemma vfa (key : Nat → List J → Bool) (M T ng bits guard k : Nat) (L : List g7)
    (nr : L.all (fun s => !u8 T s.ws) = true)
    (nc : (L.flatMap (fun s => u9 M bits guard (k+2) (true,s))).all
      (fun p => !vw key M T ng bits guard (k+2) p.1 p.2.ls p.2.pz p.2.ws) = true) :
    L.all (fun s => !vw key M T ng bits guard (k+3) true s.ls s.pz s.ws) = true := by
  have h := vdj key M T ng bits guard k (L.map (fun s => (true,s)))
    (by simpa only [List.all_map,Function.comp_def] using nr)
    (by simpa only [List.flatMap_map,Function.comp_def] using nc)
  simpa only [List.all_map,Function.comp_def] using h

theorem var {Q M d g j f h K : Nat} {e : List (Nat × Nat)} {A : List Nat}
    (tree : vab) (key : Nat → List J → Nat)
    (ok : v6 M d tree = true) (data : vaw Q M d g j f h K e = true)
    (deps : ∀ p ∈ e, vgVQ Q p.1 A (p.2 - 1))
    (test : (u7 j f h K [] M (l6 M d e A)).all
      (fun s => !vw (vbe tree key) M d g j f K true s.ls s.pz s.ws) = true) :
    vgVQ Q M A K := by
  apply vh6
  apply vep (vd9 (A:=A) data) deps
    (fun ng bits guard => vw (vbe tree key) M d ng bits guard K true) ?_ test
  intro hn hf hL ls pz zs ws nd wd q tr le
  exact vbi (veg key ok) hn hf (Y5 M d (List.range i7))
    hL K true ls pz zs ws nd wd q tr le
abbrev vgw0 := 1073741823
abbrev vgw1 := 1056964608
abbrev vgw2 := 1090785345
abbrev vgw3 := 1100568592384
abbrev vgw4 := 137438957504
abbrev vgw5 := 17452565520
abbrev vgw6 := 2181570690
abbrev vgw7 := 2266668990464
abbrev vgw8 := 274878164992
abbrev vgw9 := 34905131040
abbrev vgwa := 4363141380
abbrev vgwb := 549772328960
abbrev vgwc := 67645734912
abbrev vgwd := 68719476799
abbrev vgwe := 8726282760
abbrev vgwf := 1116964193296
abbrev vbm := 139620524162
abbrev vbn := 2233928386592
abbrev vbo := 279241048324
abbrev vbp := 558482096648
abbrev vbq := 69810262081
abbrev veh := 1152921504606846975
abbrev vfi := 581109629338128
abbrev vhw := 3149298880565
lemma vgG0 : vgVQ 29 63 [7,9,18] 4 := vn [] rfl (a4) (by decide +kernel)
lemma vgG2 : vgVQ 10 63 [7,9,36] 4 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vgG3 : vgVQ 4608 13059 [3,768,4353] 4 := vm 0x304600d0ce10904c10124429305410224539f3e04612525245ca3955cf vgG2 rfl
set_option maxRecDepth 8192 in
lemma vgG4 : vgVQ 4608 30464 [1792,4352,17408] 4 := vm 0xf05208d0ce10914c1012422831542842852863e025848b49f524495813 vgG2 rfl
set_option maxRecDepth 8192 in
lemma vgG5 : vgVQ 4608 47872 [2816,4352,34816] 4 := vm 0xf05208d0ce10914c10124229314314414515f3c62584e05243d54d0814 vgG2 rfl
lemma vgG6 : vgVQ 10 63 [7,9,18] 3 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vgG7 : vgVQ 516 26118 [6,1536,17412] 3 := vm 0xf0450820ce08914c0952442811543212462833e044d48b2644925ca793 vgG6 rfl
lemma vgG8 : vgVQ 85 511 [7,56,73,146] 5 := vn [] rfl (a4) (by decide +kernel)
lemma vie : vgVQ 94 511 [7,56,146,292,448] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdk : vgVQ 4732 65535 [15,240,3840,4369,17476,34952] 10 := vn [(13104,5),(13059,5),(30464,5),(47872,5),(26118,4),(45243,6)] rfl (I (vm 0xf05208d0ce1011442022452932d425f3e02152e421820a vgG0 rfl) (I (vm 0 vgG3 rfl) (I (vm 0 vgG4 rfl) (I (vm 0 vgG5 rfl) (I (vm 0 vgG7 rfl) (I (vm 0x404608d0050431a11c22152582932d41c734939f3c84602d23a42d0 vgG8 rfl) a4)))))) (by decide +kernel)
lemma vz : vgVQ 10 63 [7,18,36] 4 := vn [] rfl (a4) (by decide +kernel)
lemma vii : vgVQ 29 63 [7,9,36] 4 := vn [] rfl (a4) (by decide +kernel)
lemma vht : vgVQ 11 63 [7,18,36] 3 := vn [] rfl (a4) (by decide +kernel)
abbrev praf : List g7 := u7 0x7ffffffffffffffffffffff 0x210842108421084210 0x2d6b5ad6b5ad6b5ad6 11 [] 1048575 (l6 1048575 39250 [(709632,5),(22550,5),(21525,5),(675860,5),(168965,5),(169120,5),(21140,5),(439296,5),(28700,5),(29568,5),(14784,5),(13728,5),(405888,5),(12684,5)] [31,992,33825,67650,270600,541200,1015808])
abbrev pfaf (s : g7) : Bool := !k8 1048575 39250 1009325 0x7ffffffffffffffffffffff 0x210842108421084210 11 true s.ls s.pz s.ws
abbrev vaq : List (Bool × g7) := praf.flatMap (fun s => u9 1048575 0x7ffffffffffffffffffffff 0x210842108421084210 10 (true,s))
abbrev vap (p : Bool × g7) : Bool := !k8 1048575 39250 1009325 0x7ffffffffffffffffffffff 0x210842108421084210 10 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhj : (vaq.take 2).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhk : ((vaq.drop 2).take 2).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhl : ((vaq.drop 4).take 1).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhm : ((vaq.drop 5).take 1).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhn : ((vaq.drop 6).take 3).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vho : ((vaq.drop 9).take 3).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhp : ((vaq.drop 12).take 1).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhq : ((vaq.drop 13).take 8).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhr : ((vaq.drop 21).take 1).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhs : ((vaq.drop 22).take 1).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgf : ((vaq.drop 23).take 2).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgg : ((vaq.drop 25).take 8).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgh : ((vaq.drop 33).take 7).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgi : ((vaq.drop 40).take 5).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgj : ((vaq.drop 45).take 9).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgk : (vaq.drop 54).all vap = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxaf : vaq.all vap = true :=
  Xz vhj (y6 vhk (y6 vhl (y6 vhm (y6 vhn (y6 vho (y6 vhp (y6 vhq (y6 vhr (y6 vhs (y6 vgf (y6 vgg (y6 vgh (y6 vgi (y6 vgj (vgk)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poaf : praf.all pfaf = true :=
  Eg 1048575 39250 1009325 0x7ffffffffffffffffffffff 0x210842108421084210 8 praf (by decide +kernel) pxaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg5 : vgVQ 39250 1048575 [31,992,33825,67650,270600,541200,1015808] 11 := va6 (d:=39250) (g:=1009325) (j:=0x7ffffffffffffffffffffff) (f:=0x210842108421084210) (h:=0x2d6b5ad6b5ad6b5ad6) (e:=[(709632,5),(22550,5),(21525,5),(675860,5),(168965,5),(169120,5),(21140,5),(439296,5),(28700,5),(29568,5),(14784,5),(13728,5),(405888,5),(12684,5)]) rfl (I (vm 0xf0490950db10e15018a1d605c19828530429e00600240844149a4c34d218d4cb vz rfl) (I (vm 0xf0410820db10315018a1d621c18c29218430535e30630e40829449a29529828d20b vii rfl) (I (vm 0x30490db10215018a1d611c19828630435e38528e40845449a44f51218d50b vz rfl) (I (vm 0xf0490850db08215018a1d609c19829230435e14e40828649a4c318d4cb vz rfl) (I (vm 0x30490060db10f01018a1d605c19828130435e11528240844549a4ce45418d vz rfl) (I (vm 0xf0490950db11014318a1c605c19828130435e29610240844549a4ce41429118d44b vz rfl) (I (vm 0xf0490850db08215018a1c609c18329230435e1ce40829449a29855128d287 vz rfl) (I (vm 0xf0490950db11a15018a1d605c19828530434601e3424084414834ce49218d2934cb vz rfl) (I (vm 0xf0490810c310215018a1d611c19829230434630540829449a29b51e18d287 vz rfl) (I (vm 0xf0490950db11815018a1c11832923043451c61ce40829449a29c19e55154d547 vz rfl) (I (vm 0xf0490950db11c1501811c21c324c29224430534619e40829449a29641829128d247 vii rfl) (I (vm 0xf0490950db11014318a1c11982863043451d240841449a41c29e55118d54b vz rfl) (I (vm 0xf0490950db11a15018a1c519829230434135414e40828648329c49649118d vz rfl) (I (vm 0xf0490860c311b0d018a1c519829230434135530e40829449a29c31631118d vz rfl) a4)))))))))))))) poaf
lemma vfb : vgVQ 85 511 [7,56,73,292,448] 6 := vn [] rfl (a4) (by decide +kernel)
lemma viy : vgVQ 310 4095 [15,240,273,546,1092] 6 := vn [] rfl (a4) (by decide +kernel)
def vas : v4 := (0x8000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x5d815dc00e0e50050585a6665be1edf0f670702664a0aa505503b803839a01e46600505018181c1c8a0a484c81980ae0e9b0b230300cc0013299092a828181814149bbb4d8582eed2016570748049401ca00a5770,0x8801c00020200050080800241e00000f070000024000a0005008800038001e060000050001808080a000004811000e000b00030000440001200090002810101010000b00058002c0016000700048001c000a0070,0x44004440080840040404024001e1e0f0007070044400a010510220010102002066004040101010100a0a0808818000e0e0b0b030300c000022090002800180014000b000580004442002070008008400420020700,0x580045c00e0000000580044442202110122020240020220000038002020a00a44400000000001c0088080000000002202110122020000000001101088080000000011110880822212012110100001401400001110,0x1110000000000000000000880855054404000000000000000000000100100000000000000000000000000000008808880800000000000000000000000000000088884c8482c000000550500000000000004440,0x1101088080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x20001400080003000200010000e000700028001000080003000200010000a000400018000c0008000400018000c000c000600020000c0006000400020000c0006000700030001c0008000600018001000060006)
def vff : Nat → List J → Nat := vah (vam 16) vas
def vbb : vab := vau 17 40 6 vas
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdn : v6 65535 4700 vbb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh8 : vgVQ 4700 65535 [15,240,3840,4369,17476,34952] 10 := var vbb vff vdn (d:=4700) (g:=60835) (j:=veh) (f:=541200) (h:=743093) (e:=[(30464,5),(13059,5),(47872,5),(26118,4)]) rfl (I (vm 0 vgG4 rfl) (I (vm 0 vgG3 rfl) (I (vm 0 vgG5 rfl) (I (vm 0 vgG7 rfl) a4)))) (by decide +kernel)
lemma vi0 : vgVQ 53 255 [15,34,68,136] 5 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vi4 : vgVQ 103424 777216 [23552,67584,135168,540672] 5 := vm 0x180530890d910d14a1961cf09c1502812c210335b1c41454064472de4c851444c291512 vi0 rfl
lemma vfc : vgVQ 29 63 [7,18,36] 4 := vn [] rfl (a4) (by decide +kernel)
lemma vk9 : vgVQ 87 511 [56,73,292,448] 5 := vn [] rfl (a4) (by decide +kernel)
lemma vi8 : vgVQ 87 511 [56,73,146,448] 5 := vn [] rfl (a4) (by decide +kernel)
def vat : v4 := (0x40000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x340ded6b82e73de002a0a9cf78006b400541501ad0000ce400672b5c1718e038c7380a5ac0b5c1739ef02409cca02d694c13481398c701c06b5a0673902b5a9cf780639c0b5c17681bdb40deda06f694c1339ef014b5816b82eb5c1739ef0340ded204e694c1318e700c701ca02d652d604a7398c6318a5ad65294a18e73b40ded294a4c03396019ca950554a82a635a031ad00c6018a02949025218c6014a5012902431c00280b024004c6300c318c0280a514a500639c031c07280b5a409492902490273296b025304c6300050140480090c6000a028090012,0x6c0002e001e000802000780003400001500840000064002100001700003800380002c005c0001e0000004c0001600013000098070000001a000190000a80078003800000170000d80006c006c000013000f00005800002e05c0001e0000006c00026000130007000001c000160016000009800018000160000a00003800d8000024000190000c8000540002a001a0000d00000180001400012000600005000002401c00000b000004c0000c000c000005000500001c000007000058000480002400013000b000004c0300000140000090060000028000012,0xd800b80003c000200800f0000210001004010800004200042005c0000e000070000580005c1701ef0040108002c004c000013004200800340003200015000f7802108005c17001b0000dec006f61080208420042100210041080208420040108004c004c0000e00007000002c002c0000130000300002c000140000700401080048000320001900150000a8000340001a00006000002800024000c0000a0000900021000200802000400300001800000a000a0000380001c00000b00009000900000260016000130004200040100400080420002008010002,0x40108210041084002a00042100042000401001a00000840006401080208401042100210801080208420200840200841080208021084010021080210800842042100421001080208021040108200848401010840108400420082100410840100420200841080208420042008200841084002600006000058000280000e001004200900080210200840840110802021080210800840108021080210108401084010802031800280a02400482100410840080210421002108010802080210401082100410042084200420080000000000000000000000000000000,0x10042042008210800000008f2000000000000000000000000000025c0408e0384738025ac021004108402009c0202d614c130813988401c042100421002108084200421c021004201b41004208021084c102108010b4010802021017108f0200841004268401310e40087010802d0421600842104210821084108420842110046c21084c03186018c2940514a02863180318c00000000000000000000000000000000000000000000000000000000000000000000006318031806280a50000000000090252294a02520480000000000000000000000000000000,0x200841080204210000000108400000000000000000000000000008401010802084200842008401021080000000802108401040108000000068000640002a00108400000008401040108200841004200000021e800000010b8208401021080200dc000000000000000000000000000000004a529000000a52940000018c632008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1c0000e000070000200001c0000800004000020000100000800007000028000140000a00007000038000140000a00005000028000140000a000050000280001c0000a000070000380001c0000e00005000038000140000e000070000380001c0000c00006000030000180000c00006000038000140000e000050000380001c0000a00006000030000180000c00006000030000100000800004000020000100000800004000020000100000800004000020000100000c000060000300001000008000060000300001800006000030000180000c0000600003)
def vfg : Nat → List J → Nat := vah (vam 20) vat
def vbc : vab := vau 21 83 7 vat
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdo : v6 1048575 103729 vbc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg8 : vgVQ 103729 1048575 [31,992,31744,67650,135300,270600,541200] 11 := var vbc vfg vdo (d:=103729) (g:=944846) (j:=0xffffffffffffffffffffffff) (f:=528) (h:=693) (e:=[(753687,6),(777216,6)]) rfl (I (vm 0x8409910314a1961d221c1502892d535b14540649e4c72d45d1 vi0 rfl) (I (vm 0 vi4 rfl) a4)) (by decide +kernel)
lemma va0 : vgVQ 292 4095 [15,240,273,546,1092] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjg : vgVQ 1160 30653 [29,1057,4228,8456,29696] 6 := vm 0x70580850c60880cb02a08908a08c0c30cf3013423ce4274544665253d1510 va0 rfl
lemma vd8 : vgVQ 293 4095 [240,273,546,1092,3840] 6 := vn [] rfl (a4) (by decide +kernel)
lemma vh9 : vgVQ 53 4095 [15,273,546,1092,3840] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjp : vgVQ 310 4095 [240,273,546,1092,2184,3840] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjr : vgVQ 36032 507360 [15360,33824,67648,135296,270592,491520] 7 := vm 0xf04e0950d81271411821c320426a2852c63073082e53c940a44b48c4e63133d131044d vjp rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjt : vgVQ 36042 1048575 [31,31744,33825,67650,135300,270600,1015808] 10 := vn [(236768,7),(30653,7),(951229,7),(754423,7),(984030,7),(507360,8)] rfl (I (vm 0xf0540950ce1271411841c721326a2822c53083121653c34063092a63cc5d15d0 vie rfl) (I (vm 0 vjg rfl) (I (vm 0x70580850c60880cb02a08908a08c0cd08f0d33540a53c34274410c2344526351512355 va0 rfl) (I (vm 0xa04908b0d810c1421811c314e1841cd1141d31673a53c64054471d240852a3909553a6 vd8 rfl) (I (vm 0xf0410820c31041521851c620724828d2d829336a2253ce4094cc5274d14d0955 vh9 rfl) (I (vm 0 vjr rfl) a4)))))) (by decide +kernel)
lemma vy : vgVQ 84 511 [7,56,73,146] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vdl : vgVQ 94 511 [56,146,292,448] 7 := vn [] rfl (a4) (by decide +kernel)
lemma va4 : vgVQ 85 511 [7,73,292,448] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vbj : vgVQ 238 511 [7,56,73,292] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma va1 : vgVQ 363 4095 [15,240,546,1092,2184] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vad : vgVQ 857 4095 [15,240,546,1092,2184] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vju : vgVQ 4104 39177 [9,2304,34824] 4 := vm 0x504f0aa0c201e15a19c1db20624e2902c330426632828144946729230c vz rfl
set_option maxRecDepth 8192 in
lemma vjv : vgVQ 4608 47872 [2816,8704,34816] 4 := vm 0x2704e0aa0cf11e15a19c1db2012422902c330424532828644929226630c vz rfl
set_option maxRecDepth 8192 in
lemma vla : vgVQ 4680 65535 [15,240,3840,8738,17476,34952] 9 := vn [(13104,5),(39177,5),(47872,5),(20565,5)] rfl (I (vm 0x1e04e0aa0da10610319c1db2052422902cf3042412e82a744932625230a vz rfl) (I (vm 0 vju rfl) (I (vm 0 vjv rfl) (I (vm 0x605c0ea01a1821db21224e2902cf3042662c12a72e8 vz rfl) a4)))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vhf : vgVQ 858 4095 [15,240,273,1092,2184] 8 := vn [] rfl (a4) (by decide +kernel)
lemma vhu : vgVQ 14 63 [18,36,56] 4 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vee : vgVQ 4681 65535 [15,240,8738,17476,34952,61440] 10 := vn [(30464,5),(47872,5),(13059,5),(1799,5),(13104,5),(819,5)] rfl (I (vm 0x170530960d811d15919c1de2052442862d230234138340931138d24f vgG2 rfl) (I (vm 0x170530960d811d15919c1de2052442902c630234138d28340944c39129224f vgG2 rfl) (I (vm 0x30460160d811d05919c1de2012442902d230234538d29340929129728e24f24b vhu rfl) (I (vm 0x20d811d15919c1de2052442862d231135338d38935724f vgG2 rfl) (I (vm 0x170530960d810610319c1de2052422902d230434139129d38924d39924f24b vgG2 rfl) (I (vm 0x404109605810610319c1de2052422902d231135339729d30934d35938e24f24b vgG2 rfl) a4)))))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vif : vgVQ 29 511 [7,146,292,448] 5 := vn [(63,5)] rfl (I (vm 0 vfc rfl) a4) (by decide +kernel)
lemma vhx : vgVQ 85 511 [56,146,292,448] 5 := vn [] rfl (a4) (by decide +kernel)
abbrev prdb : List g7 := u7 veh 554189328 694867637 10 [] 65535 (l6 65535 4700 [(221,5),(3808,5),(20565,5),(26208,5),(238,4),(1911,6)] [15,3840,4369,8738,34952,61440])
abbrev pfdb (s : g7) : Bool := !k8 65535 4700 60835 veh 554189328 10 true s.ls s.pz s.ws
abbrev vbz : List (Bool × g7) := prdb.flatMap (fun s => u9 65535 veh 554189328 9 (true,s))
abbrev vby (p : Bool × g7) : Bool := !k8 65535 4700 60835 veh 554189328 9 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfj : (vbz.take 2).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfk : ((vbz.drop 2).take 2).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfl : ((vbz.drop 4).take 3).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfm : ((vbz.drop 7).take 8).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfn : ((vbz.drop 15).take 3).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfo : ((vbz.drop 18).take 10).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfp : ((vbz.drop 28).take 8).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfq : (vbz.drop 36).all vby = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxdb : vbz.all vby = true :=
  Xz vfj (y6 vfk (y6 vfl (y6 vfm (y6 vfn (y6 vfo (y6 vfp (vfq)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma podb : prdb.all pfdb = true :=
  Eg 65535 4700 60835 veh 554189328 7 prdb (by decide +kernel) pxdb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vig : vgVQ 4700 65535 [15,3840,4369,8738,34952,61440] 10 := va6 (d:=4700) (g:=60835) (j:=veh) (f:=554189328) (h:=694867637) (e:=[(221,5),(3808,5),(20565,5),(26208,5),(238,4),(1911,6)]) rfl (I (vm 0x20160810c31581841c621b25c29d2de3213623a33e4517195 vfc rfl) (I (vm 0x150560970d811e1451841c621b2422812c33213623a33e429d25c2c72c8 vz rfl) (I (vm 0x20160850d80811571841e321b25c29d2de3033623863e4521315387388 vfc rfl) (I (vm 0x150560970d81221411841e321b2422852de3213433863e439d25c34734838b38e vz rfl) (I (vm 0x150430410c21161841c521b25c29d2de3213623a33e41971d8 vht rfl) (I (vm 0x90480870d810314210115b1062452842de3213623a33e451c55d296255 vhx rfl) a4)))))) podb
lemma vih : vgVQ 892 65535 [15,240,3840,4369,17476,34952] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhy : vgVQ 36046 1048575 [992,31744,33825,67650,135300,270600,1015808] 10 := vn [(30653,7),(951229,7),(885627,7),(777975,8)] rfl (I (vm 0x20150810c310414a1971c91cb14c1c61d33053473883ce4254513943a63273e944d39044f vd8 rfl) (I (vm 0x20150810c310414a1971c91cb14c1cd1541d13533a53c61e64453473c846736938e44f vd8 rfl) (I (vm 0x20a60c310414a1891d718b14c18d1541953533a53c64054513473c83673e938e450 vd8 rfl) (I (vm 0x200608a0d710e1851c91d508d2832c72d33c440844c454450469 vih rfl) a4)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg0 : vgVQ 4681 65535 [15,240,4369,8738,34952,61440] 10 := vn [(1638,5),(26208,5),(3808,5),(1904,5),(1799,4)] rfl (I (vm 0x100430460d911d0411841db2112422852cf3173532d625524b30a19c vgG2 rfl) (I (vm 0x1005909c0d311d1411841db2112422852cf3173432c62d518e2cb54c30a316 vgG2 rfl) (I (vm 0x1005908d0db11d1411821c32112442852c61d73533962d52cb38c1ca18f6c7 vgG2 rfl) (I (vm 0x1005908d0dd1031411821db2062442852cf2973532d621540940b40a1916c7 vgG2 rfl) (I (vm 0x20cd11d15919c1db2052442862cf2573532d63d54093cb vgG6 rfl) a4))))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vd6 : vgVQ 859 4095 [15,546,1092,2184,3840] 8 := vn [] rfl (a4) (by decide +kernel)
lemma va5 : vgVQ 14 63 [7,18,36] 4 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vij : vgVQ 5806 65535 [15,240,3840,8738,17476,34952] 10 := vn [(28679,5),(39177,5),(53261,5),(47872,5),(45067,5),(21840,5),(13104,5),(39312,5)] rfl (I (vm 0x430cc1141571951d824f0d13043462453d2 va5 rfl) (I (vm 0 vju rfl) (I (vm 0x4b0820c31141571951d824f0cc0d23043512453c634d350 va5 rfl) (I (vm 0 vjv rfl) (I (vm 0x890c31141571951d80cb2510cc0d23043453c624d25034a va5 rfl) (I (vm 0x804b0890cc1061171830181852550d43043513813d234d34a347 vz rfl) (I (vm 0x804b0890cc1061031950182422570d43043413d240d40a40e va5 rfl) (I (vm 0x804b0890cc1571950020862540180c33043513c134d450 vz rfl) a4)))))))) (by decide +kernel)
lemma vd7 : vgVQ 29 511 [7,56,146,292] 5 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vik : vgVQ 4683 65535 [240,3840,4369,8738,34952,61440] 10 := vn [(221,5),(119,5),(238,5),(1365,5),(3276,5),(49356,5),(24678,5),(30471,6)] rfl (I (vm 0x200b0810c31511841c62152571942d63213633a03e21d018918824e18a vhu rfl) (I (vm 0x20030ca1841d02151972942d63213633a01e228928818e vhu rfl) (I (vm 0x90430410c210f1841c51952572942d63213631e03e228a18828e19018b vhu rfl) (I (vm 0x200b0850ca0811511841d02031972062d63213633a01e221450f18e508 vgG2 rfl) (I (vm 0x904b0850c208f1511841c11d52571862c33213632e03e219418a1d054c18e548 vgG2 rfl) (I (vm 0x904b0850c208f1511841c11d52571942d63213630863c33e018a1d018e vgG2 rfl) (I (vm 0x90850ca08f1411841d01551972942d63213433461e242035118e1881a3 vgG2 rfl) (I (vm 0x4408704a10f15108e1d02022052882d63033062a23234d54e058b4d780d4e1 vd7 rfl) a4)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vil : vgVQ 39246 1048575 [31,992,31744,33825,67650,135300,270600] 10 := vn [(236768,7),(229607,7),(439309,7)] rfl (I (vm 0x1104b08e0d71291831c91d826a0442c13073153a73c52c24484944a63102cf44c vfb rfl) (I (vm 0x40410870571291c91d826a28f2d230c3552a73c54023084944a635030e vfb rfl) (I (vm 0x404b08108712915208c1cf21826a0460953033491e73c5414488426310591357353 vfb rfl) a4))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vei : vgVQ 363 4095 [15,273,1092,2184,3840] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vej : vgVQ 362 4095 [15,240,273,1092,2184] 8 := vn [] rfl (a4) (by decide +kernel)
abbrev prif : List g7 := u7 0xfffffffffffffffffffff 0x2108421084210842108421084210 0x2d6b5ad6b5ad6b5ad6b5ad6b5ad6 11 [] 1048575 (l6 1048575 35220 [(168965,5),(164005,5),(169120,5),(425997,5),(426400,5),(295209,5),(304416,5),(229383,5),(236544,5),(371712,5),(101379,5),(229600,5),(360800,5),(101472,5),(688149,5),(819225,5),(622611,5),(642048,5),(574481,5),(688800,5),(820000,5),(557617,5)] [31,992,31744,67650,135300,270600,541200])
abbrev pfif (s : g7) : Bool := !k8 1048575 35220 1013355 0xfffffffffffffffffffff 0x2108421084210842108421084210 11 true s.ls s.pz s.ws
abbrev vbh : List (Bool × g7) := prif.flatMap (fun s => u9 1048575 0xfffffffffffffffffffff 0x2108421084210842108421084210 10 (true,s))
abbrev vbg (p : Bool × g7) : Bool := !k8 1048575 35220 1013355 0xfffffffffffffffffffff 0x2108421084210842108421084210 10 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfr : (vbh.take 4).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfs : ((vbh.drop 4).take 3).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vft : ((vbh.drop 7).take 1).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfu : ((vbh.drop 8).take 6).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfv : ((vbh.drop 14).take 10).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfw : ((vbh.drop 24).take 1).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfx : ((vbh.drop 25).take 15).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfy : ((vbh.drop 40).take 10).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfz : (vbh.drop 50).all vbg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxif : vbh.all vbg = true :=
  Xz vfr (y6 vfs (y6 vft (y6 vfu (y6 vfv (y6 vfw (y6 vfx (y6 vfy (vfz))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poif : prif.all pfif = true :=
  Eg 1048575 35220 1013355 0xfffffffffffffffffffff 0x2108421084210842108421084210 8 prif (by decide +kernel) pxif
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vim : vgVQ 35220 1048575 [31,992,31744,67650,135300,270600,541200] 11 := va6 (d:=35220) (g:=1013355) (j:=0xfffffffffffffffffffff) (f:=0x2108421084210842108421084210) (h:=0x2d6b5ad6b5ad6b5ad6b5ad6b5ad6) (e:=[(168965,5),(164005,5),(169120,5),(425997,5),(426400,5),(295209,5),(304416,5),(229383,5),(236544,5),(371712,5),(101379,5),(229600,5),(360800,5),(101472,5),(688149,5),(819225,5),(622611,5),(642048,5),(574481,5),(688800,5),(820000,5),(557617,5)]) rfl (I (vm 0x505b0820d502115119d1cf2172632862dc3033561e23c42994414df3cb448 vz rfl) (I (vm 0x505b0820d502119d1c32172632902dc3563a22844194414df1cf448 va5 rfl) (I (vm 0xf05b08d0d512114519d1c22172632862dc3560223c44194414df3cb4101d1 vz rfl) (I (vm 0x5b0820c312115119d1cf2172632902dc3561e22841594454864df50b448 vz rfl) (I (vm 0xf05b0970d512114119d1c22032632902dc3561622844194454864df4131d1448 va5 rfl) (I (vm 0x605b0950c312100519d1d12022632902dc3563a22841d94534414df5891cf448 vz rfl) (I (vm 0xf05b0960d512114519d1d12022632862dc3430223c41d94534414df3cb5891d0 vz rfl) (I (vm 0x430d512115119d1cf2172632902dc3561e22844454df448 vz rfl) (I (vm 0xf05b08d0d512115119d1d92172632812c23562a23c41454464df3cb1d02dc448 vz rfl) (I (vm 0xf05b0960d512115119d1d92172632812c23432a23c41454504864df44b1d32dc vz rfl) (I (vm 0x604305b0d512101119d1d02172632852c23563a21c44594df1cb44f2dc vz rfl) (I (vm 0xf05b09d0d51211411831c22172632902dc3561622844064454df1d1448 vz rfl) (I (vm 0xf05b09d0d51211411831d32022632902dc3561622844064511c54df589 vz rfl) (I (vm 0xf05b09d0d51211831d02172632852c23560221c44014594df1cb4512dc vz rfl) (I (vm 0x5b0820d510315119d1cf2172632902dc3561e22841594454c64df461448 va5 rfl) (I (vm 0x5b0950c310215119d1df2172632902dc3563a228415944f4864c54e11d4 vz rfl) (I (vm 0x4305b0d510215119d1df2172632902dc3563a228444f4c54e11d4 vz rfl) (I (vm 0xf05b0a20d512115119d1d92172632812c23562833c41454504c644b1df2dc1d4 vz rfl) (I (vm 0x505b0a20d500215119d1cf2172632862dc3561c33c429945f4c13cb4e1454448 vz rfl) (I (vm 0xf05b0a30d512114119d1c22172432902dc3561622844194454c641f1d11d4448 vz rfl) (I (vm 0xf05b0a30d512114119d1d32022432902dc3561622844194511c54c658945f454 vz rfl) (I (vm 0x505b0a30d500219d1cf2172432902dc3561e228441945f4c14e1454448 vz rfl) a4)))))))))))))))))))))) poif
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg1 : vgVQ 34988 1048575 [31,992,33825,67650,135300,270600,1015808] 10 := vn [(7399,7),(236768,7),(14798,7),(28539,7),(777239,7),(912411,7)] rfl (I (vm 0x90460e11270470441c11e32692882c530235f3a53d841240f4a44ea50c31129548b vfb rfl) (I (vm 0x1504f0980e11271411841c72232692822c530835f2a53c34064494a44ea40c58d59148b vfb rfl) (I (vm 0x150440810471271570461c32692932c53023483a53d84122a44ea34c32178e30f vfb rfl) (I (vm 0x20a10c31041851d120724828a2c930f34b30c3d83523574a44ea52536378e32778d49f4a9 va0 rfl) (I (vm 0x20e11041571911d222326928a2c930b35f38c3c61851c74a44c85253d84e738d48f4ea va0 rfl) (I (vm 0x20a10c31041571911d222326928a2c930f34b30c3c61851d84874c85253e44d078e4a74df4aa4d3 va0 rfl) a4)))))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vhz : vgVQ 857 65535 [15,240,3840,4369,8738,17476] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vg2 : vgVQ 34959 1048575 [31,992,31744,33825,67650,135300,270600] 9 := vn [(777975,9)] rfl (I (vm 0x490850e608d14318b1c705624f1c22ca36a2ce3c440c4484a24d05114574638274a84d38154e1 vhz rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vg3 : vgVQ 3241 1048575 [31,992,31744,33825,67650,135300,541200] 9 := vn [(507375,9)] rfl (I (vm 0x1151451861c72082562892ca30b34c3933cd40e44f4504e846642a61f6e2627459451a12 vhz rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vh0 : vgVQ 34824 912411 [27,27648,33793,67586,270344] 6 := vm 0x910c31041551961d72132682852c631d3473883c928a4633cb4cc4dc3593a969f4ea3276a169084d85b va0 rfl
set_option maxRecDepth 8192 in
lemma vg4 : vgVQ 34952 1048575 [31,992,31744,33825,67650,135300,270600] 9 := vn [(912411,7)] rfl (I (vm 0 vh0 rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vin : vgVQ 103729 33554431 [31,992,31744,1015808,1082401,2164802,4329604,8659208] 11 := vn [(24895223,10),(29224827,10),(31389629,10),(33522687,10),(33553439,10),(32538623,10),(32472030,10)] rfl (I (vm 0x4b0860db11008418e1c91dc2530432cd2c819d39210240c3872594d150554f58a5e95945285965a17aa5a68558a25a789f vg2 rfl) (I (vm 0x4b0950c61100c318d1d62082520442ce1972c939310240c2633874d14cf4e85ca6146a76dd6df6ea82685b5d982985c5e1 vg2 rfl) (I (vm 0x690860cb1100821a11c720c2510c322230834d39210425d38948e4d350556758a5cf6146966df5996ea5a65d58a859b89c vg2 rfl) (I (vm 0x850c31ca2082a62e731735d3a33cb40c44f48d4ce5105514945d26136a16e261f6286956d65eaa18 vg3 rfl) (I (vm 0xc515d1a61d621c2622862c730834a3893cb40c44d48f4ce5104515925d46136a162351f5295e75955d79ea vg3 rfl) (I (vm 0x450820c318a1c72082cf30c34d3d641d46a4994df5105145915d26a16e25a35276a86e65956db59ca18 vg3 rfl) (I (vm 0x1f0410860cb1100a81821c720c2510db20330834d39211624438948e4d352658a5cf61459d6e95995aa8278558a18975dc vg4 rfl) a4))))))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vh1 : vgVQ 34988 1048575 [31,992,31744,33825,67650,135300,270600] 9 := vn [(912411,7),(951229,7)] rfl (I (vm 0 vh0 rfl) (I (vm 0x530820c31041451951c620724828f2cd2d13522a73c92df34a34b4cc3d85a13e84ea59088e8d7923924 viy rfl) a4)) (by decide +kernel)
abbrev prkd : List g7 := u7 0x1ffffffffffffffffffffffffffffffffffffffff vfi 653748436915893 12 [] vgw0 (l6 vgw0 17318488 [(732692523,7),(869007411,7),(664694784,7),(755159085,7),(889409589,7),(956305017,7),(801042479,10),(937390135,10),(1005326075,10),(1023663997,10)] [63,4032,258048,16515072,17043521,34087042,68174084,136348168,272696336])
abbrev pfkd (s : g7) : Bool := !k8 vgw0 17318488 1056423335 0x1ffffffffffffffffffffffffffffffffffffffff vfi 12 true s.ls s.pz s.ws
abbrev va3 : List (Bool × g7) := prkd.flatMap (fun s => u9 vgw0 0x1ffffffffffffffffffffffffffffffffffffffff vfi 11 (true,s))
abbrev va2 (p : Bool × g7) : Bool := !k8 vgw0 17318488 1056423335 0x1ffffffffffffffffffffffffffffffffffffffff vfi 11 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf0 : (va3.take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf1 : ((va3.drop 1).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf2 : ((va3.drop 2).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf3 : ((va3.drop 3).take 2).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf4 : ((va3.drop 5).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf5 : ((va3.drop 6).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf6 : ((va3.drop 7).take 2).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf7 : ((va3.drop 9).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf8 : ((va3.drop 10).take 1).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf9 : ((va3.drop 11).take 3).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve5 : ((va3.drop 14).take 5).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve6 : (va3.drop 19).all va2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxkd : va3.all va2 = true :=
  Xz vf0 (y6 vf1 (y6 vf2 (y6 vf3 (y6 vf4 (y6 vf5 (y6 vf6 (y6 vf7 (y6 vf8 (y6 vf9 (y6 ve5 (ve6)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pokd : prkd.all pfkd = true :=
  Eg vgw0 17318488 1056423335 0x1ffffffffffffffffffffffffffffffffffffffff vfi 9 prkd (by decide +kernel) pxkd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vio : vgVQ 17318488 vgw0 [63,4032,258048,16515072,17043521,34087042,68174084,136348168,272696336] 12 := va6 (d:=17318488) (g:=1056423335) (j:=0x1ffffffffffffffffffffffffffffffffffffffff) (f:=vfi) (h:=653748436915893) (e:=[(732692523,7),(869007411,7),(664694784,7),(755159085,7),(889409589,7),(956305017,7),(801042479,10),(937390135,10),(1005326075,10),(1023663997,10)]) rfl (I (vm 0x50470960c60180c804d0cf2272552972e505b3590dc3dd41e4694814c32504c229248434964b4e248a4a440c79a80e8914a88aa82349f4a1 va0 rfl) (I (vm 0x50470960d700600804d00f2272552982e505b35901c3dd41e4694814c32504d10c228434964b6624a34cc79a80e7944928e87aa82481f4a1 va0 rfl) (I (vm 0x150530960d711816818d1cf22725b29c2e51853471c63dd41e4480414c34d10d234460964b6633e44cc79a80e8547907a986a62281f va0 rfl) (I (vm 0x530820c31181441971d522825b29c2e53053593863c741e4484cd4505514e734965f72454c80e8548967298aa823721 va0 rfl) (I (vm 0x530820d71031441981d522825b29c2e53053593863dd40744830f4cd4505514d256734965f2a34cb74c80e8548568e976a824 va0 rfl) (I (vm 0x530960c21031441851d52282462872c831b35939c3dd41e46924f4cd2d02915925e734965f4e22cb80e8978e58ea5e38245e1 viy rfl) (I (vm 0x60490870c811800a0a20e905d0272952e530b38c3cd41e44f4814c43c25435a36106536916d262469479a81956a5a17a879b vg4 rfl) (I (vm 0x60490870d710800a0a412905e0272952e530b38c3dd40d44f4814c44025624c35c56106536916e361269479a81956a6e16987a879b vg4 rfl) (I (vm 0x960c31041451861c72182482892ca31b35939c3dd41e46948b4cc5214cd58e48f5906514e249259365479a5237aa52452891f9a5527 vh1 rfl) (I (vm 0x640820c31041451861d52072482892ca30b35938c3cd40e44f4a94dd4615625a35e741065f6916d24d37546de56a5966a891c5e55d7 vh1 rfl) a4)))))))))) pokd
lemma vip : vgVQ 362 65535 [15,240,3840,4369,8738,17476] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma viq : vgVQ 1226 32767 [31,1057,2114,4228,8456,31744] 8 := vn [(30653,7)] rfl (I (vm 0 vjg rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vir : vgVQ 39246 1048575 [31,992,33825,67650,135300,270600,1015808] 9 := vn [(1048544,9)] rfl (I (vm 0x110540a40d71231411821c32042452862c730834938a3cb3cc44d48e3cf4984a87d33e746a3d27d0 viq rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vis : vgVQ 36042 1048575 [31,31744,33825,67650,135300,270600,1015808] 9 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vit : vgVQ 36046 1048575 [31,31744,33825,67650,135300,270600,1015808] 9 := vn [(507360,8)] rfl (I (vm 0 vjr rfl) a4) (by decide +kernel)
abbrev prkq : List g7 := u7 0x3fffffffffffffffffffffffffffffffffffff 17318416 18400915 11 [] 33554431 (l6 33554431 103928 [(16235535,8),(23091926,7),(24895223,10),(32472030,10),(31389629,10)] [31,992,31744,1015808,1082401,2164802,8659208,17318416])
abbrev pfkq (s : g7) : Bool := !k8 33554431 103928 33450503 0x3fffffffffffffffffffffffffffffffffffff 17318416 11 true s.ls s.pz s.ws
abbrev ves : List (Bool × g7) := prkq.flatMap (fun s => u9 33554431 0x3fffffffffffffffffffffffffffffffffffff 17318416 10 (true,s))
abbrev ver (p : Bool × g7) : Bool := !k8 33554431 103928 33450503 0x3fffffffffffffffffffffffffffffffffffff 17318416 10 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vga : (ves.take 8).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgb : ((ves.drop 8).take 5).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgc : ((ves.drop 13).take 7).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgd : ((ves.drop 20).take 16).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vge : (ves.drop 36).all ver = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxkq : ves.all ver = true :=
  Xz vga (y6 vgb (y6 vgc (y6 vgd (vge))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pokq : prkq.all pfkq = true :=
  Eg 33554431 103928 33450503 0x3fffffffffffffffffffffffffffffffffffff 17318416 8 prkq (by decide +kernel) pxkq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viu : vgVQ 103928 33554431 [31,992,31744,1015808,1082401,2164802,8659208,17318416] 11 := va6 (d:=103928) (g:=33450503) (j:=0x3fffffffffffffffffffffffffffffffffffff) (f:=17318416) (h:=18400915) (e:=[(16235535,8),(23091926,7),(24895223,10),(32472030,10),(31389629,10)]) rfl (I (vm 0xa04b08c0c91231521a71e60d80283043413933c64073c838550e54f5906205558d6591 vip rfl) (I (vm 0x1104a0820cd10610e1891c11a70852a02cb0c30e63873d71d846852354c3c41df60862455992a3d23a53cf vd8 rfl) (I (vm 0x4608b0e51101cc22625136739210424938e4a04d350554a58f5df6148958d68979ea vir rfl) (I (vm 0x250410860cb1100a61821c720c2510e420330834d39211724438948e4d352354554a5cf6147a87d97d87ea vis rfl) (I (vm 0x650860cb1100821a61c720c2510c322730834d39210425838948e4d350556458a58f6147a87d98958977ea vit rfl) a4))))) pokq
lemma viv : vgVQ 29 511 [7,73,292,448] 5 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viw : vgVQ 103800 1048575 [31,992,31744,67650,135300,270600,541200] 10 := vn [(777216,6),(688149,5),(819225,5),(236551,6),(426413,6),(642067,6)] rfl (I (vm 0 vi4 rfl) (I (vm 0x550d71021651931e822425f2a72cf3512d23c43612c61a34c54d83ea4c924c vz rfl) (I (vm 0x550930c21031651981e82232642a72cf3512d23c43612df4c63d73ea189254 va5 rfl) (I (vm 0x70480890d711816500d0670a125f2812c22833513923c43453864a34e450f3ea35324c28e2a850a50b vif rfl) (I (vm 0x60550890c31180041971c72682a72cf3512d23c53612c84824e44a32e53d378c3ea78a viv rfl) (I (vm 0x40460930170651a11ea2182552872c93513883c134345f3634c22643e82cf44c28e2a72543d2 vhx rfl) a4)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vix : vgVQ 34988 1048575 [992,31744,33825,67650,135300,270600,1015808] 10 := vn [(426413,7),(28539,7),(777239,7),(31710,7),(30653,7),(492015,8)] rfl (I (vm 0x530840871281420951c520826528f2cd2d13522a73c32df3463494ea3d85a43d781088e vie rfl) (I (vm 0xb04a0970c910c1431821d20c11841063113453883e131f3a34a44ea50f35836532850e48d513995 va0 rfl) (I (vm 0xa04b0890d810c14d1911e30a10251031413523843c63454a44c851f3a75283504ce48f4d54ea va0 rfl) (I (vm 0x150810c310415818a1c91cb18c1cf1863053473e141f4634a44ea3125913685a530e98d vd8 rfl) (I (vm 0x70530850c60880c30170c12022442cd2c934a38c3e141f4633a44ea3515e536744e398392 vh9 rfl) (I (vm 0x4408212814518818620726528f2cd2d13522a73c934a48b4ea5185a151359088e8d7524 vjp rfl) a4)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma viz : vgVQ 857 65535 [15,240,3840,8738,17476,34952] 9 := vn [(47883,6),(53469,6),(30576,6)] rfl (I (vm 0x9b0c310a15619c1cc20429e1c63073483a93c93653e8326350 vd7 rfl) (I (vm 0x550820c31041561851c620c25829e20a3073683883c931b3a53dc3293e639038d vd7 rfl) (I (vm 0x2905509b0dc1011421831cc2042452861de3073483893e529628a3283a634b38d38e vd7 rfl) a4))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi1 : vgVQ 4975 65535 [240,3840,4369,8738,17476,61440] 9 := vn [(3276,4),(43530,4),(41130,4),(3549,6),(45243,6)] rfl (I (vm 0x904b0811151571821c50a52681832c63213633a43ea1ca2d82c7 vht rfl) (I (vm 0x904108c1151571981e80632422aa0853213433a43c634a3e53cb vht rfl) (I (vm 0x904108c1151421981c51632682aa0a53213433a43c61ca3ce3cb vht rfl) (I (vm 0x4b0820c31041571851c62072582082c93213633a43ea50a526 vi8 rfl) (I (vm 0x8c0c31041451981c62262572a81e53073483a43c950a50b32188e8aa3d53e3 vi8 rfl) a4))))) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vi2 : vgVQ 363 4095 [240,273,546,2184,3840] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi3 : vgVQ 4974 65535 [240,3840,4369,17476,34952,61440] 9 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vh2 : vgVQ 305 825 [264,528,800] 4 := vm 0x404a08b0061901d12032282d63173543951a91dc45d49a35b3491e61e7 vfc rfl
lemma vek : vgVQ 95 511 [56,146,292,448] 4 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi5 : vgVQ 103735 1048575 [992,31744,67650,135300,270600,541200,1015808] 10 := vn [(825,5),(363,5),(429,5),(642067,5),(709653,5)] rfl (I (vm 0 vh2 rfl) (I (vm 0x404508b0060491821d118324f1a82d63173542553e91dc45d49a35b25034a1e61e718e vfc rfl) (I (vm 0x404a0850060891901c21cf2a82d63173541d51a941c45d49a35b1d134b1e61e7 vfc rfl) (I (vm 0x8b0d61031671901d120e24f1072c83172142491042c545d49a24650a69c6a951b9d5 vek rfl) (I (vm 0x4a0820dd1031671901d120e10f2842d63052143061dc44849a50b58d697468512695 vek rfl) a4))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi6 : vgVQ 36279 1048575 [992,31744,67650,135300,270600,541200,1015808] 10 := vn [(825,5),(360811,6),(236551,5),(642067,5)] rfl (I (vm 0 vh2 rfl) (I (vm 0x200508e0c800a14118418d2071502a52cb2270a639114338645f4894e27d38aa2e02e3 vk9 rfl) (I (vm 0xe310a1671911cd20e1102842c51c620b3a52c72c84494a04e27927aa39f94f2e6 vek rfl) (I (vm 0xaa0e31031671911cd20e2502842c51e620b38624724845f4a04c985484a92290f vek rfl) a4)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vi7 : vgVQ 34988 1048575 [31,31744,33825,67650,135300,270600,1015808] 10 := vn [(688821,6),(28539,7),(24311,7),(777952,7),(30653,7)] rfl (I (vm 0x20130850d80881411a108422324728f2cd2d13522a73c32df3463644c95255aa3d72504ce4d54ca vd7 rfl) (I (vm 0x50470970c60080c904b0150ca0cc0410c33113423843e131f4634a44ea35338d5e73a544e398 va0 rfl) (I (vm 0xb04a0890d810c1431821c114d1841c71063523883e141f3634a44ea50f525428491513995 vd8 rfl) (I (vm 0x150530970d81281411821c320d2442852c62073523883c940a34b3e44cc4d13a14e57aa39088e4df9a3 vd8 rfl) (I (vm 0x20130810c31041971c520724828a2cd2c934b38c3e141f4633644ea5183915283a744e45590f912 vh9 rfl) a4))))) (by decide +kernel)
lemma vel : vgVQ 115 1023 [7,73,146,292,448,568] 6 := vn [] rfl (a4) (by decide +kernel)
lemma vg6 : vgVQ 13 255 [19,44,69,138] 3 := vn [] rfl (a4) (by decide +kernel)
lemma vg7 : vgVQ 313 1023 [7,73,146,292,448,568] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vi9 : vgVQ 955 524287 [4103,8248,16832,36352,66121,132242,264484] 8 := vn [(221400,4),(20423,7)] rfl (I (vm 0x150660a810314c1821c12182612a31643253463853ea4084474b042d5af21734944e vg6 rfl) (I (vm 0xe410b14c1841c520624732536638a3ea42d46f4b05215a35d55e8398 vel rfl) a4)) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vja : vgVQ 3317 524287 [4111,8432,20224,33041,66082,132164,264328] 8 := vn [(189776,4),(405708,4),(11195,7)] rfl (I (vm 0x150570a60e810414a1831cc2021562811d83253463853c842e4474b028934b36d3ef44e450 vg6 rfl) (I (vm 0xb04c0810c210914a1831c41151561971d83053463a83ed42e44748832536646f4b0 vg6 rfl) (I (vm 0xa60c310414518b1c62072482172c932534a3a83ed42e46f4b050c558 vg7 rfl) a4))) (by decide +kernel)
def vao : v4 := (0x4000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001,0x1d41c1c60066636b43407e77701c01c1cb60bb038c03b8d50d0d38c03b8d00d0d158154077077739c3bb8e00e0e03a66409e99901694140bab0b019c199896099019c1998c50c0c1edc1dca60aa00ecc0cc0ebbb02faeec03b30331981980e70eee19c19985705552982a8033003318c0198c50c0c0e8c0c00d5505175541455050532f033059500517554145d550503554140d55053c03c3c79700715815409609901d41c1ca60aa002f033075070716941409a90900e8c0c066066030c03309a90901581540c50c0c35434343300331c01c1cd50d0d18c0198c70ccc24c0264d00d0d340343470700739438387007071541414e00e0e154141459500530c0330c50c0c,0x4001c0000660080340020070000001c0200b0004003801000d008038000000d008014003007700c03b8000e00002220002009000801400200b00040018020090008018001000c00801c00200a000800c000111000802c0010003008018001000e00c019801000500802800200300080180040c0000800c00011010040014010005004003001000500400140100050004404004404000003c0100070080140020090004001c0200a00010110010007008014002009000800c002006000803000200900080140040c000040034010003000001c01000d004001801000c004002400000d00000340000070040038000007004001400000e0040014010005004003001000c,0x501c0400066004040400407000401c041201b00080380140d0108400b8100d0104805401001110183b804004040080240089000040404010101000801801201900101800040c00021c000040a00020c0000088800102c0002003009018800200e0018198002005009028801000110840098400404040404000440402140001001010080300101001010140008500000110100100050403c0408700001014001409100101c00040a0000202201407010214000101010020c0000406001000110089000050144040040405034040200300001c00040d0000801800200c00080240000d00040340400700001038001007010101400000e0005014040850000080300040c00,0xc00c0c20022212341001011100c00c0c140b10180019840040410001104004040501440160771080088880080e0084640121190121410028b020090188814091008408984004040404044240a2004040440200b004044401010111001100240e220800888100111200220021002310001108008080a0c08001000504044041405011010110404004021400014150100400140415011001010101001040044080088004004042002200040030400404040404088908004040402002202040230101010100110081080c100101010001104004041001010800088040c00040004410010110010101010011001010400404040040440040410010101010011000110400404,0x1001010400444202020028722010010102002203000330800808204023880080810011002002221001110000000010644014191000000008080801001110800880100111081080c084809c800880084808c040b000a2c880283022000000040044410011101605510000000000000000000081080c0000000041501050540440040420202204850040404404404404010140008500020020204040041001100000000100101080088000803000000001010100000000080808040044000000008080800000000000000200202020002210010104004041000110400444200022040040420020204040042002020000000100101080080800000004040042000220800808,0x4044400000000800880000000090090900000009009090000000400444200222000000002240008088800000000000000000000000000000000000000001010110000000000000008b220202220000000000000008008880000000400444000000000000000000000000000000000085000101101000000000000000000001011010000000021400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008080000000800888000000080080800000000000000000000000000000000000000000000000000000000000000000,0xc0000030000010000006000000c00000400000100000040000010000004000000c00000500000140000030000010000004000000c00000400000100000030000010000003000001800000300000100000060000018000004000000c0000060000010000004000000c000003000000c000003000000c0000040000010000003000000c000003000001000000400000100000040000010000003000000c000003000000c000003000000c000003000000c000003000000c000003000000c000003000000c0000030000010000003000000c000004000000c000004000000c0000040000010000003000000c000003000000c000003000000c000003000000c000003)
def vak : Nat → List J → Nat := vah (vam 25) vao
def vaa : vab := vau 26 80 7 vao
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vbk : v6 33554431 7413 vaa = true := by decide +kernel
abbrev prps : List g7 := u7 0xffffffffffffffffffffffffffffffffffff 17318416 18402931 10 [] 33554431 (l6 33554431 7413 [(318733,7),(161648,7),(179120,7),(14671325,9),(16191487,9)] [65551,131312,265984,585728,1052945,2105890,4211780,8423560])
abbrev vds := prps.flatMap (fun s => u9 33554431 0xffffffffffffffffffffffffffffffffffff 17318416 9 (true,s))
abbrev vdq (p : Bool × g7) : Bool := !vw (vbe vaa vak) 33554431 7413 33547018 0xffffffffffffffffffffffffffffffffffff 17318416 9 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgl : (vds.take 2).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgm : ((vds.drop 2).take 11).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgn : ((vds.drop 13).take 3).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgo : ((vds.drop 16).take 6).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgp : ((vds.drop 22).take 3).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgq : ((vds.drop 25).take 19).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgr : (vds.drop 44).all vdq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxps : vds.all vdq = true :=
  Xz vgl (y6 vgm (y6 vgn (y6 vgo (y6 vgp (y6 vgq (vgr))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pops : prps.all (fun (s : g7) => !vw (vbe vaa vak) 33554431 7413 33547018 0xffffffffffffffffffffffffffffffffffff 17318416 10 true s.ls s.pz s.ws) = true := vfa (vbe vaa vak) 33554431 7413 33547018 0xffffffffffffffffffffffffffffffffffff 17318416 7 prps (by decide +kernel) pxps
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjb : vgVQ 7413 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := var vaa vak vbk (d:=7413) (g:=33547018) (j:=0xffffffffffffffffffffffffffffffffffff) (f:=17318416) (h:=18402931) (e:=[(318733,7),(161648,7),(179120,7),(14671325,9),(16191487,9)]) rfl (I (vm 0x550820c312416818b1cc2042561851c63073623883c942546648a4ea3ed4ae5af5f063180d88f8108938188978a1 vel rfl) (I (vm 0xb0550960d71061841cc2032421d83093483873e442544a4a84ea46d32e3af37063180d84e88f952963826 vg7 rfl) (I (vm 0xc0550960d810618b1c42032421973093483a33c742544a4a84ea46d32e3ef37063180d84e8d0952964826 vg7 rfl) (I (vm 0x580820c31041611851c62072562882c930a36238b3cc40d44e48f4d051152e5924d36314e55a68a88ea4ed5af8b08d4523595 vi9 rfl) (I (vm 0x3213623a33e440d44e48f4ea5105515925d36315655a65e852d56e5af5f0 vja rfl) a4))))) pops
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh3 : vgVQ 525268 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vn [] rfl (a4) (by decide +kernel)
lemma vg9 : vgVQ 10358 524287 [4103,8248,16832,36352,66121,132242,264484] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjc : vgVQ 955 8191 [7,56,585,1170,2340,3584,4544] 7 := vn [(8135,7)] rfl (I (vm 0xe410b14c1841c520624730a5215a35d55e8318 vel rfl) a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjd : vgVQ 142566 16777215 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 9 := vn [(323086,7)] rfl (I (vm 0x170410820c312316418b1cc2142441851c63203473883c942546648a3ea52c56d4af5f080e80f8109d3815828 vel rfl) a4) (by decide +kernel)
abbrev prqg : List g7 := u7 0xffffffffffffffffffffffffffffffffffffffffffffffffff 17318416 18467410 11 [] vgw0 (l6 vgw0 2277862 [(451993053,9),(250640247,9),(259458935,9),(9363694,8),(532672767,10)] [1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696])
abbrev pfqg (s : g7) : Bool := !k8 vgw0 2277862 1071463961 0xffffffffffffffffffffffffffffffffffffffffffffffffff 17318416 11 true s.ls s.pz s.ws
abbrev vdt : List (Bool × g7) := prqg.flatMap (fun s => u9 vgw0 0xffffffffffffffffffffffffffffffffffffffffffffffffff 17318416 10 (true,s))
abbrev vdr (p : Bool × g7) : Bool := !k8 vgw0 2277862 1071463961 0xffffffffffffffffffffffffffffffffffffffffffffffffff 17318416 10 p.1 p.2.ls p.2.pz p.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgs : (vdt.take 5).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgt : ((vdt.drop 5).take 2).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgu : ((vdt.drop 7).take 6).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgv : ((vdt.drop 13).take 10).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgw : ((vdt.drop 23).take 2).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgx : ((vdt.drop 25).take 3).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgy : (vdt.drop 28).all vdr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pxqg : vdt.all vdr = true :=
  Xz vgs (y6 vgt (y6 vgu (y6 vgv (y6 vgw (y6 vgx (vgy))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma poqg : prqg.all pfqg = true :=
  Eg vgw0 2277862 1071463961 0xffffffffffffffffffffffffffffffffffffffffffffffffff 17318416 8 prqg (by decide +kernel) pxqg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vje : vgVQ 2277862 vgw0 [1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696] 11 := va6 (d:=2277862) (g:=1071463961) (j:=0xffffffffffffffffffffffffffffffffffffffffffffffffff) (f:=17318416) (h:=18467410) (e:=[(451993053,9),(250640247,9),(259458935,9),(9363694,8),(532672767,10)]) rfl (I (vm 0xa05808c0cb10416f1861c52070271c90883013553833c24204614a34e435054e58f54d62a6516ad6d37127716667176f04e54ec65665471c vg9 rfl) (I (vm 0xd51041451861d72072482892ed30a34b38c3d84204614a34e434d54e54f62a6516926d37307716666ac6ef4e54e765669a vg9 rfl) (I (vm 0x430e11041851e32072492882ed3143553973d840a44c48b32434d54e3e86106516936d27307717e666c6af5655677d662a6db vg9 rfl) (I (vm 0x230410820c31171441851c620e24f2912d23142072483c92a02ca48b30c5255663e75cd62a66c6ad6ef7307714958245d38283e1 vjc rfl) (I (vm 0x2212632a52e630934a38b3cc40d44e48f4d05115525a75d36146556966d77187717ef6706a88e072a62d6ec6a47196da71b71c vjd rfl) a4))))) poqg
set_option maxRecDepth 8192 in
lemma van : vgVQ 419 1023 [21,42,67,140,304] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vem : vgVQ 691 1023 [56,71,137,274,548] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vh4 : vgVQ 398 2047 [56,71,137,274,548] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vha : vgVQ 481 1023 [7,56,73,146,292] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjf : vgVQ 527482 16777215 [32775,65592,131520,265728,552960,1053257,2106514,4213028] 10 := vn [] rfl (a4) (by decide +kernel)
lemma vae : vgVQ 56 127 [10,12,19,37] 6 := vn [] rfl (a4) (by decide +kernel)
lemma ven : vgVQ 99 255 [19,44,69,138] 6 := vn [] rfl (a4) (by decide +kernel)
lemma vbs : vgVQ 600 1023 [42,67,140,304,533] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vhb : vgVQ 129 255 [19,44,69,138] 4 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjh : vgVQ 8463 32767 [519,1080,2496,4169,8338,16676] 8 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vji : vgVQ 2277862 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjj : vgVQ 2104565 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjk : vgVQ 262721 524287 [4111,8432,20224,33041,66082,132164,264328] 9 := vn [(317705,5),(354976,5),(405708,5)] rfl (I (vm 0x4f0900c211915b19c1dd2032612a22c43053692c620742d46e4883272ea22b4af78988c891 vhb rfl) (I (vm 0xd04f0900d111914319c1c421f2412a22c22673462c536b1c746e4882e96aa4ad72f80a88c81b88e81d8a14a3 vhb rfl) (I (vm 0xd04f11915b1811c221f2612a22e31863451ea3eb42d4474883674696ee72f35044e49145c49d vhb rfl) a4))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjl : vgVQ 8399894 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjm : vgVQ 14691350 33554431 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vn [] rfl (a4) (by decide +kernel)
lemma vbt : vgVQ 71 127 [10,12,19,37] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjn : vgVQ 733 1023 [18,36,71,184,265] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vhc : vgVQ 744 1023 [42,67,140,304,533] 7 := vn [] rfl (a4) (by decide +kernel)
lemma veo : vgVQ 482 1023 [18,71,184,265,548] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vhd : vgVQ 846 1023 [42,67,140,304,533] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vjo : vgVQ 409 511 [19,44,69,138] 6 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjq : vgVQ 539 1023 [21,42,67,140,304] 7 := vn [] rfl (a4) (by decide +kernel)
lemma vhe : vgVQ 73 127 [3,12,21,42,112] 5 := vn [] rfl (a4) (by decide +kernel)
lemma vh5 : vgVQ 32276 32767 [519,1080,2496,4169,8338,16676] 7 := vn [] rfl (a4) (by decide +kernel)
set_option maxRecDepth 8192 in
lemma vjs : vgVQ 520332 524287 [4103,8248,16832,36352,66121,132242,264484] 9 := vn [(34520,6),(35373,6),(36230,6),(507455,8),(516039,8)] rfl (I (vm 0xd05c09f0c11021511831c421d2452862e31e53673a93c72ab46e4af62a2483ca84b vhe rfl) (I (vm 0x20110811101431991dc21d2462a22c53253673a92c726b46e4af2ea78a88c31f88d vhe rfl) (I (vm 0x1d0810cd1101511991c420325f2862c51e53673a92c72ab46e4af2ea6c884b88c6e289c vhe rfl) (I (vm 0x20c51991dc21d2482872c930a34b3a93cc40e44d48f41f4623e34254673ea42b46e4af vh5 rfl) (I (vm 0xeb1101511841c52062472882c930a36738b38c38d44e48f61f6e27236256e972a46e6ef71c49d vh5 rfl) a4))))) (by decide +kernel)
lemma vjw : U c9 (B 2015) 14 (B 2015) := i1 (M_sub:=41886316992) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1f0520a10e41151542052582932c63033443813e0 vdk rfl)
lemma vjx : U c9 (B 2031) 14 (B 2031) := i1 (M_sub:=732871360) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1a05209c0de1181542162452932c63033443993c1 vdk rfl)
lemma vjy : U c9 (B 2039) 14 (B 2039) := i1 (M_sub:=784001966) (K_sub:=11) vq vr (by decide +kernel) (vm 0x1e0540850ca09514f19b1d12020c729c3183501413461d644b49a212 vg5 rfl)
lemma vjz : U c9 (B 2043) 14 (B 2043) := i1 (M_sub:=56922427445) (K_sub:=10) vq vr (by decide +kernel) (vm 0xb0510e110714f1171e32132580152df30a3521423e4 vh8 rfl)
lemma vj0 : U c9 (B 2045) 14 (B 2045) := i1 (M_sub:=766958445) (K_sub:=11) vq vr (by decide +kernel) (vm 0x305e00d0c81161521810d920b24621c2d018535b2ca4182d44822d5 vg8 rfl)
lemma vj1 : U c9 (B 2046) 14 (B 2046) := i1 (M_sub:=10385895) (K_sub:=10) vq vr (by decide +kernel) (vm 0xf05008d0d411514e2052582932c62c4052 vdk rfl)
abbrev vet : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbq,vbm,vbo,vbp,vgwf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj2 : U c9 (B 2047) 14 (B 2047) := vu 2047 6 14 vet (fun w : Nat => if w = vgw2 then vbq else if w = vgw6 then vbm else if w = vgwa then vbo else if w = vgwe then vbp else if w = vgw5 then vgwf else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(2680069978599,8403268,10),(2542630338597,68727865348,7),(2611350077478,137447342084,7),(2405190863040,206166820928,7),(2542630490112,274886299648,7),(2611350233088,274886303744,7),(3629247365172,2203318222868,7),(2405181831360,2336462223424,7),(2954937678528,2199023270464,8),(2542630490149,2542629031940,8),(3024406708268,3023799582724,8),(3161867870254,2199157481476,9),(2611340274086,2336462219524,8),(2680059754944,2199023270208,8),(2818197327872,2817641156608,8)]) (by decide +kernel) (I (vm 0xe05308409512714918c1d114226a2a630b0103813a51d844644d4d2 vjt rfl) (I (vm 0x20130850d50a514819816722a vy rfl) (I (vm 0x140850d50a614819816722a vy rfl) (I (vm 0x2a04c0980e5126153185214 vdl rfl) (I (vm 0x1504f0a70d310d1651981d222a vy rfl) (I (vm 0x1504f0a70d410e1661981d222a vy rfl) (I (vm 0x2a0690810e71031421a11e4223 va4 rfl) (I (vm 0x2a04c0a60ce11214d1831c1225 vbj rfl) (I (vm 0x2804e0900e511214d1821c322a2442a62c1 va1 rfl) (I (vm 0x30530070cd12714b0251cf22a2581552d2 vad rfl) (I (vm 0x2705508408812814c19c09b22a25829e156 vad rfl) (I (vm 0x1a08411e14119c1db2122662a72e832a34a38c3cb vla rfl) (I (vm 0xf0430470ce11214b0661c120526a1672c9 vhf rfl) (I (vm 0x2704e08f0ea11214d1821c32042652a62c1 va1 rfl) (I (vm 0x250530990cd12815619c1d022a25829e2d2 vad rfl) a4))))))))))))))))
lemma vj3 : U c9 (B 3039) 14 (B 3039) := i1 (M_sub:=24702186944) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1f0510a10e31151532052572862d43033443813e0 vdk rfl)
lemma vj4 : U c9 (B 3055) 14 (B 3055) := i1 (M_sub:=453097179) (K_sub:=10) vq vr (by decide +kernel) (vm 0xb04c09c0c910a15a0dd0060513033443993c1 vdk rfl)
lemma vj5 : U c9 (B 3063) 14 (B 3063) := i1 (M_sub:=32723560320) (K_sub:=11) vq vr (by decide +kernel) (vm 0x2305c0950db12115d1a21d120224728c2963173503813461cb46049a4d2 vg5 rfl)
lemma vj6 : U c9 (B 3067) 14 (B 3067) := i1 (M_sub:=971477049) (K_sub:=10) vq vr (by decide +kernel) (vm 0xe0530960cf10d15019c1de21125d2992d210a0170d814b vee rfl)
lemma vj7 : U c9 (B 3069) 14 (B 3069) := i1 (M_sub:=31632774976) (K_sub:=11) vq vr (by decide +kernel) (vm 0x150630990df11c1611811db20624b2502d630536238a41445d482417 vg8 rfl)
lemma vj8 : U c9 (B 3070) 14 (B 3070) := i1 (M_sub:=65446871100) (K_sub:=10) vq vr (by decide +kernel) (vm 0x150560850c60870c80970d821b25c29d2de3213623a33e4 vig rfl)
abbrev veu : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbq,vbm,vbo,vbp,vbn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vj9 : U c9 (B 3071) 14 (B 3071) := vu 3071 6 14 veu (fun w : Nat => if w = vgw2 then vbq else if w = vgw6 then vbm else if w = vgwa then vbo else if w = vgwe then vbp else if w = vgw9 then vbn else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(1580554089943,4207956,10),(1465663094784,73018638336,7),(1535456575488,141738115072,7),(1305670059219,206158431312,7),(1443114602496,274882105344,7),(1443114516501,343601578004,7),(1580548060608,1099511641408,8),(1465657675797,1172526075924,8),(1305670137024,1236950594624,7),(1855425984192,1099511641664,8),(1465663180800,1447408177152,8),(1954687221760,1928578727936,8)]) (by decide +kernel) (I (vm 0xd0520880d710316518c11120726728221500b35038636610112948e4d3 vhy rfl) (I (vm 0x130550970df1211631a51e7229 vy rfl) (I (vm 0x140550970e01211631a61e7229 vy rfl) (I (vm 0x60490a60e510302918504b vdl rfl) (I (vm 0x1504f0a70d310d1651971d1229 vy rfl) (I (vm 0x80570850e70821551a5029213 vdl rfl) (I (vm 0x2604e08f0e911114d1821c32042652812e7 va1 rfl) (I (vm 0x650850cd0891671a11cf09f2692a32d1 vhf rfl) (I (vm 0x2904b0a60ce11114d1831c1225 vbj rfl) (I (vm 0x2604e0900e511114d1821c32292442812e8 va1 rfl) (I (vm 0x2505309f0cd1271551a11cf2292572a32d1 vad rfl) (I (vm 0x2705509b0e112815619c1e222925729d2e3 vad rfl) a4)))))))))))))
lemma vka : U c9 (B 3551) 14 (B 3551) := i1 (M_sub:=16357848000) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1f0600a10e211b15c2052462992da3033443813c2 vdk rfl)
lemma vkb : U c9 (B 3567) 14 (B 3567) := i1 (M_sub:=784001966) (K_sub:=11) vq vr (by decide +kernel) (vm 0x150540850cf09b14a19a1d120214c29614731c3500c134b1de446498213 vg5 rfl)
lemma vkc : U c9 (B 3575) 14 (B 3575) := i1 (M_sub:=971477049) (K_sub:=10) vq vr (by decide +kernel) (vm 0x805d0910cc10415019801721625c29911330735e39214b vee rfl)
lemma vkd : U c9 (B 3579) 14 (B 3579) := i1 (M_sub:=494260253) (K_sub:=10) vq vr (by decide +kernel) (vm 0x201d08410115919c1db2112572952d630a35338c3cb vg0 rfl)
lemma vke : U c9 (B 3581) 14 (B 3581) := i1 (M_sub:=766958445) (K_sub:=11) vq vr (by decide +kernel) (vm 0x305900d0d211e14818115b20b2502182c618535525441c0ca484496 vg8 rfl)
lemma vkf : U c9 (B 3582) 14 (B 3582) := i1 (M_sub:=251720655) (K_sub:=10) vq vr (by decide +kernel) (vm 0xf05008d0ce11b15c2052462992da vdk rfl)
abbrev vev : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbq,vbm,vbo,vgwf,vbn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkg : U c9 (B 3583) 14 (B 3583) := vu 3583 6 14 vev (fun w : Nat => if w = vgw2 then vbq else if w = vgw6 then vbm else if w = vgwa then vbo else if w = vgw5 then vgwf else if w = vgw9 then vbn else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(1031043871695,134230852,10),(893571301389,68853694468,7),(962307555342,137573171204,7),(756098794176,206292648512,7),(893571354624,275012128768,7),(962307612672,275012132864,7),(1924152688668,549760008212,7),(755914289856,687194780224,7),(1855425984192,549755827776,8),(893571354637,893487419396,8),(1030792213440,549755827008,8),(1718406451225,1718121140240,8),(1924622450716,1924283760660,8)]) (by decide +kernel) (I (vm 0xe05308408912716518c1d108224729926830b0103813861dc45a09b4e6 vjt rfl) (I (vm 0x20190850c80a516719c0db228 vy rfl) (I (vm 0x1a0850c80a616719c0db228 vy rfl) (I (vm 0x2804a09c0e512615918521a vdl rfl) (I (vm 0x1b04f0a70d910d16519c1d0228 vy rfl) (I (vm 0x1b04f0a70da10e16619c1d0228 vy rfl) (I (vm 0x280690c21011671971d6215 va4 rfl) (I (vm 0x2804a0a60ce11014d1831c1225 vbj rfl) (I (vm 0x2504e0910e611014d1821c32282412842e9 va1 rfl) (I (vm 0x30590070cb12715b0251cf22825c0cd2d0 vad rfl) (I (vm 0x2504e08f0e811014d1821c32042412a62e7 va1 rfl) (I (vm 0x30590250cb10715d1291d122825c0cd2d0 vad rfl) (I (vm 0x2906808a0c61020d719c1d622709d29b2d5 vd6 rfl) a4))))))))))))))
lemma vkh : U c9 (B 3807) 14 (B 3807) := i1 (M_sub:=32723560320) (K_sub:=11) vq vr (by decide +kernel) (vm 0x1505d0a20d611c16319b1d120c24228721732135038b3411c646049a4d3 vg5 rfl)
lemma vki : U c9 (B 3823) 14 (B 3823) := i1 (M_sub:=251720655) (K_sub:=10) vq vr (by decide +kernel) (vm 0xb04c08a0c911c15b0c608501a0593033443823c1 vdk rfl)
lemma vkj : U c9 (B 3831) 14 (B 3831) := i1 (M_sub:=10385895) (K_sub:=10) vq vr (by decide +kernel) (vm 0xb04c08a0d51131490980120453033443823d4 vdk rfl)
lemma vkk : U c9 (B 3835) 14 (B 3835) := i1 (M_sub:=31625170973) (K_sub:=10) vq vr (by decide +kernel) (vm 0x201b0810c310415919c1dd2222612a32d130a35f3893cb vee rfl)
lemma vkl : U c9 (B 3837) 14 (B 3837) := i1 (M_sub:=766958445) (K_sub:=11) vq vr (by decide +kernel) (vm 0x20190910c711814c0c11d621024629c24b30535e39420a09b44f483455 vg8 rfl)
lemma vkm : U c9 (B 3838) 14 (B 3838) := i1 (M_sub:=784001966) (K_sub:=11) vq vr (by decide +kernel) (vm 0x1505208d0c311c14819815120c24229b2070d635038b34115e24649a4d3 vg5 rfl)
abbrev vew : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbq,vbm,vbp,vgwf,vbn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkn : U c9 (B 3839) 14 (B 3839) := vu 3839 6 14 vew (fun w : Nat => if w = vgw2 then vbq else if w = vgw6 then vbm else if w = vgwe then vbp else if w = vgw5 then vgwf else if w = vgw9 then vbn else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(1605244122583,4294980948,10),(893571301389,68853694468,7),(962307555342,137573171204,7),(481036337607,206158430532,7),(1030792213440,274877920064,8),(1443114602517,343601582100,8),(481036366272,412316873024,7),(893353250829,549755817988,7),(962072731662,549755822084,7),(1580548060608,274877920576,8),(893571354637,893487419396,8),(1465657675776,1103806599168,7),(1465663180800,1447408177152,8),(1954687221760,1928578727936,8),(3573426421812,2473913745428,7)]) (by decide +kernel) (I (vm 0xd0520e110816718c1112022692872a500b35038135f1062234a04e6 vhy rfl) (I (vm 0x590c211c15b1a51e8227 vy rfl) (I (vm 0x1a0410c211c15b1a61e8227 vy rfl) (I (vm 6938092442633793925 vdl rfl) (I (vm 0x2704e0900e510f14d1821c32012442a62e8 va1 rfl) (I (vm 0x650890cd1691971d10932672952cf vhf rfl) (I (vm 0x270650a60ce10f14d1831c1202 vbj rfl) (I (vm 0x20100c110d14f1a81e5227 vy rfl) (I (vm 0x100c110e14f1a81e6227 vy rfl) (I (vm 0x2704e0910e610f14d1821c32012652842e9 va1 rfl) (I (vm 0x202508a0c61280cd19c1d022709929b2cf vad rfl) (I (vm 0x230510a90df10d1651a11cf227 vy rfl) (I (vm 0x2505f0930cd1291631971d12272612952cf vad rfl) (I (vm 0x280620960dc1291631971dd2272612952db vad rfl) (I (vm 0x170550820d81031411aa1e7229 vbj rfl) a4))))))))))))))))
lemma vko : U c9 (B 3935) 14 (B 3935) := i1 (M_sub:=57996435510) (K_sub:=10) vq vr (by decide +kernel) (vm 0x150460850d80870480970542232602912d232134a3893e4 vh8 rfl)
lemma vkp : U c9 (B 3951) 14 (B 3951) := i1 (M_sub:=511303710) (K_sub:=10) vq vr (by decide +kernel) (vm 0x110430441011551961d421d25c29a2db3173473883c6 vg0 rfl)
lemma vkq : U c9 (B 3959) 14 (B 3959) := i1 (M_sub:=988520506) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1704c09d0c810415019c11621425229a05131834a39e vee rfl)
lemma vkr : U c9 (B 3963) 14 (B 3963) := i1 (M_sub:=14380470) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1804908b0d710a14c1951c104311414431134d3d2 vij rfl)
lemma vks : U c9 (B 3965) 14 (B 3965) := i1 (M_sub:=32220243840) (K_sub:=10) vq vr (by decide +kernel) (vm 0x150540a20d71201511a31c32012442822d63213473853c8 vik rfl)
lemma vkt : U c9 (B 3966) 14 (B 3966) := i1 (M_sub:=511303710) (K_sub:=10) vq vr (by decide +kernel) (vm 0x1704908d0c50c115519c1d605125b29a2d409d34a38e3c6 vee rfl)
abbrev vex : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbq,vbo,vbp,vgwf,vbn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vku : U c9 (B 3967) 14 (B 3967) := vu 3967 6 14 vex (fun w : Nat => if w = vgw2 then vbq else if w = vgwa then vbo else if w = vgwe then vbp else if w = vgw5 then vgwf else if w = vgw9 then vbn else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(3710866124214,12594452,10),(481036337607,137438953796,7),(962072675214,137438954244,7),(962307612672,275012132864,7),(481036366272,412316873024,7),(962072732558,412316869380,8),(962072731662,549755822084,7),(962307556238,687328985860,8),(962307612686,824767946756,8),(962072732558,962072683268,8),(1535450898432,1103806603264,7),(2611340271654,2199023263748,7)]) (by decide +kernel) (I (vm 0x2705208d0d710314819815120c26a28220712935038b3551413864a64d3 vil rfl) (I (vm 10396569020790890853 va4 rfl) (I (vm 0x270480870c912616808a0c1 va4 rfl) (I (vm 0xf05008e0db11c15a1a71e8226 vy rfl) (I (vm 0xf04e08d0e51261671861c5204 vbj rfl) (I (vm 0x2804808408c12716618e04520124929008f vei rfl) (I (vm 0x100480850c20a816718e0cf226 vy rfl) (I (vm 0x2804b0870c31271660dc1ca2061c21db2da va1 rfl) (I (vm 0xf04c08408811016819c09b20e26629a067 vej rfl) (I (vm 0x2704808408c12616818e04620229008f vd6 rfl) (I (vm 0x1104f08e0e31211601a91e7226 vy rfl) (I (vm 0x120480850cf0aa14218e167226 vy rfl) a4)))))))))))))
lemma vkv : U c9 (B 3999) 14 (B 3999) := i1 (M_sub:=56922427445) (K_sub:=10) vq vr (by decide +kernel) (vm 0x60530850d80870080970152232612912d230a35f3893e4 vh8 rfl)
lemma vkw : U c9 (B 4015) 14 (B 4015) := i1 (M_sub:=494260253) (K_sub:=10) vq vr (by decide +kernel) (vm 0x30510040021011551971d321d25c2992db3073563883c6 vg0 rfl)
lemma vkx : U c9 (B 4023) 14 (B 4023) := i1 (M_sub:=971477049) (K_sub:=10) vq vr (by decide +kernel) (vm 0xc05109d0c810415019c11621325829901730a35239e vee rfl)
lemma vky : U c9 (B 4027) 14 (B 4027) := i1 (M_sub:=31632773149) (K_sub:=11) vq vr (by decide +kernel) (vm 0x1205b0cd10815919d1212172632952dc0d03563810cb4063a24df vim rfl)
lemma vkz : U c9 (B 4029) 14 (B 4029) := i1 (M_sub:=766958445) (K_sub:=11) vq vr (by decide +kernel) (vm 0x1405b0850ca09514f1901d62010c62992cb31135e0c231844c49221c vg8 rfl)
lemma vk0 : U c9 (B 4030) 14 (B 4030) := i1 (M_sub:=494260253) (K_sub:=10) vq vr (by decide +kernel) (vm 0x905108d0c50c115519c1d60d725d2992d308a35b38e3c6 vee rfl)
abbrev vey : List Nat := [63,4032,258048,16515072,vgw1,vgwc,vbm,vbo,vbp,vgwf,vbn]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk1 : U c9 (B 4031) 14 (B 4031) := vu 4031 6 14 vey (fun w : Nat => if w = vgw6 then vbm else if w = vgwa then vbo else if w = vgwe then vbp else if w = vgw5 then vgwf else if w = vgw9 then vbn else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(3699054694453,4307554324,10),(1443114516501,68723671060,7),(893571354624,275012128768,7),(1465657675797,347892355092,8),(893353250829,549755817988,7),(893571354637,824767942660,8),(893571354637,893487419396,8),(1465657675776,1103806599168,7),(1443114602517,1168235302932,8),(1443114602517,1443113209876,8),(2542620790821,2199023259652,7)]) (by decide +kernel) (I (vm 0xd0650e11081521971272232692a42d500c35f3823d840715148b4ea vg1 rfl) (I (vm 0x20250e91011671971d3215 va4 rfl) (I (vm 0xf05008d0db11c1591a71e8225 vy rfl) (I (vm 0x50670810e108916518d1df08f2692912e3 vei rfl) (I (vm 0x804f0850c20a816718d010225 vy rfl) (I (vm 0xc06708408811016819c09b20d26529900f vej rfl) (I (vm 0xc04f08408812815019c09b22524d299027 vad rfl) (I (vm 0x1104f08d0e312115f1a91e7225 vy rfl) (I (vm 0x50690890d716518d1d309126728f2d5 vei rfl) (I (vm 0x606508a0d710202918d1d322709128f2d5 vd6 rfl) (I (vm 0x80670850cf0aa14218d012225 vy rfl) a4))))))))))))
abbrev vez : List Nat := [vgwd,vgw4,vgw8,vgwb,vgw3,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk2 : U c9 (B 4063) 14 (B 4063) := vu 4063 6 14 vez (fun w : Nat => if w = 63 then vgwd else if w = 4032 then vgw4 else if w = 258048 then vgw8 else if w = 16515072 then vgwb else if w = vgw1 then vgw3 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(4292240332608,4433385280,11),(4258425983037,4441772052,12),(3284589821171,206171028560,11),(3045137137664,279177068544,7),(3029027016704,554050785280,7),(3046211145728,828932886528,8),(3578865405952,1103806599168,7),(2423435297873,2199023256656,7),(2614561353920,2199023267904,7),(2623151321792,2336462221888,8),(vhw,2546928193556,10),(2869050736688,2199035838480,7),(3046211145728,3027956142080,8)]) (by decide +kernel) (I (vm 0x1c0630a60db1211621901e72012462e831135d38230c46a4924df50354858d5e9613 vin rfl) (I (vm 0x80630870c910a14b0aa0240e91271682e53143613933d54164573823223c14034445c560e65f68d6cf710751 vio rfl) (I (vm 0xe04f0a70e510b14c1891ca19f1e61061073040050683ea4014425235645905d1620 viu rfl) (I (vm 0xf0510a70d51171681a11e322a vy rfl) (I (vm 0x1504f0a10d310d15f1a81e722a vy rfl) (I (vm 0xf0670910cd1151681971d322126a2a32df vej rfl) (I (vm 0x1b04f0a10d910d15f1a91e722a vy rfl) (I (vm 0x90630aa0e61031651df00b va4 rfl) (I (vm 0xd05f08e0e712a1661831c91e0 va4 rfl) (I (vm 0x2604e0900df12714d1821c322a2442a02e2 va1 rfl) (I (vm 0x80550870d710914a0a30281181652a72df36138c3ea40e44f4834e4 viw rfl) (I (vm 0x170630aa0e81031491981e4165 va4 rfl) (I (vm 0x2704f0910cd1281551971d322a2612a32df vad rfl) a4))))))))))))))
abbrev ve0 : List Nat := [vgwd,vgw4,vgw8,vgwb,vgw7,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk3 : U c9 (B 4079) 14 (B 4079) := vu 4079 6 14 ve0 (fun w : Nat => if w = 63 then vgwd else if w = 4032 then vgw4 else if w = 258048 then vgw8 else if w = 16515072 then vgwb else if w = vgwc then vgw7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(3982457045052,4441767956,10),(1443260043273,68853698560,7),(1443310387212,275012124676,7),(1443327168525,343731605508,8),(1718191390732,549890031620,7),(1305753944389,1099511628100,7),(1305871385356,1168365323012,7),(1511945957824,1236950593856,8),(1718327705620,1099515822100,7),(1443327168525,1443243233284,8),(1718872965172,1649280024596,8),(3393426817048,2199157473296,7)]) (by decide +kernel) (I (vm 0x150560860c71080890d812809726529b2dc31d35e3a93e14224634a44ea vg1 rfl) (I (vm 0x20100a50c110d16719c1d9229 vy rfl) (I (vm 0x1004f0850c209c15b1a71e5229 vy rfl) (I (vm 0x306500411016718d1cf21c2692992db vej rfl) (I (vm 0x160550850c209c15b1a81e5229 vy rfl) (I (vm 10401923574806237657 va4 rfl) (I (vm 0xa05c08408111b1661a51e9206 vbj rfl) (I (vm 0x2604e08f0e912714d1821c320425929a2db va1 rfl) (I (vm 0x2905d0870e51011680971db215 va4 rfl) (I (vm 0x306500400212715018d1cf22925c2992db vad rfl) (I (vm 0x280570870d810610809512522925d29b2de va1 rfl) (I (vm 0x2206309c0c215d1aa1e5229 vy rfl) a4)))))))))))))
abbrev ve1 : List Nat := [vgwd,vgw4,vgw8,vgw3,vgw7,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk4 : U c9 (B 4087) 14 (B 4087) := vu 4087 6 14 ve1 (fun w : Nat => if w = 63 then vgwd else if w = 4032 then vgw4 else if w = 258048 then vgw8 else if w = vgw1 then vgw3 else if w = vgwc then vgw7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(vhw,4307554324,10),(893361983521,68727869440,7),(893362782244,274886295556,7),(893365977136,343609966608,7),(755915555141,549755814212,7),(755923683620,618483681540,7),(962074538432,687194779968,8),(893358788629,824637919252,8),(893363048485,893361590276,8),(1718600335396,1099520016388,7),(3041915113472,2199027453952,7)]) (by decide +kernel) (I (vm 0x70640860d81080890151280972652a72df30c36338b3e140d44e4824ea vix rfl) (I (vm 0x20270a50d210d1411981d3228 vy rfl) (I (vm 0x120550850cf0981421a71e5228 vy rfl) (I (vm 0x280570980e51a71d1212 vdl rfl) (I (vm 10400234724929196499 va4 rfl) (I (vm 0x2605808408c1151411a51e8206 vbj rfl) (I (vm 0x2604e08f0e812714d1821c32042532942d5 va1 rfl) (I (vm 0x80670870cd16508f0112172682952d3 vhf rfl) (I (vm 0x305200402512714218d1cf2282582932d5 vad rfl) (I (vm 0x1e0550850db0981421a91e5228 vy rfl) (I (vm 0x230510970df10d1531aa1e7228 vy rfl) a4))))))))))))
abbrev ve2 : List Nat := [vgwd,vgw4,vgwb,vgw3,vgw7,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk5 : U c9 (B 4091) 14 (B 4091) := vu 4091 6 14 ve2 (fun w : Nat => if w = 63 then vgwd else if w = 4032 then vgw4 else if w = 16515072 then vgwb else if w = vgw1 then vgw3 else if w = vgwc then vgw7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(vhw,4307554324,10),(481036378762,68719485440,7),(481036349635,206158442560,7),(481036387084,274877907716,7),(481036357957,343597388100,7),(481036395406,412316869380,8),(481036395406,481036346116,8),(893354528773,549755817988,7),(1443192918021,1099511631876,7),(2560874319889,2199023259664,7)]) (by decide +kernel) (I (vm 0x70640860d81080890151280972652a72df30c36338b3e140d44e4824ea vg1 rfl) (I (vm 0x100410a50c210a16618e1c4227 vy rfl) (I (vm 0x804908e0e612516718500604d vdl rfl) (I (vm 0x2604f0c912716518a1d00c1 va4 rfl) (I (vm 0x4d0840a510f1661831e7206 vbj rfl) (I (vm 0x1004b0890cc10f16718e1c31c1244066265 vei rfl) (I (vm 0x2604b08a0cc12714f18e1c32021c42251d0 vd6 rfl) (I (vm 0x20130850d508d14f1a81e5227 vy rfl) (I (vm 0x20190850db08d14f1a91e5227 vy rfl) (I (vm 0x201f08d0e31511aa1e5227 vy rfl) a4)))))))))))
abbrev ve3 : List Nat := [vgwd,vgw8,vgwb,vgw3,vgw7,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk6 : U c9 (B 4093) 14 (B 4093) := vu 4093 6 14 ve3 (fun w : Nat => if w = 63 then vgwd else if w = 258048 then vgw8 else if w = 16515072 then vgwb else if w = vgw1 then vgw3 else if w = vgwc then vgw7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(1856175606572,142609156,9),(481036378762,68719485440,7),(3010785709364,141746507028,9),(1030800939105,206166825024,8),(481036391245,274877911876,8),(481036374601,343597388352,7),(1030797477140,412321056020,8),(3723938022144,416746046208,8),(962074272128,549755822336,7),(1030793482565,687194771780,8),(1030794015175,755914256708,9),(1511929176448,1099511636224,7),(1580631871813,1236950585668,8),(3182576092416,416616023296,8),(2062095607680,2061722724096,10),(2698313274449,2336462214224,8),(2709050734299,2680059606608,10),(1580749341452,412451078916,8)]) (by decide +kernel) (I (vm 0x1605508408811814c19c09b20124529e1493263683a93e5 viz rfl) (I (vm 0x100a50c110e16718a226 vy rfl) (I (vm 0x250570890e610a14b1981e80811151422c33213633a43ea vi1 rfl) (I (vm 0x20180930cd1271811d22262652a82c5 vad rfl) (I (vm 0xa0670890cc10f14d1821d00810842a50a6 vi2 rfl) (I (vm 0x806508a0c910d1501820260e7 vdl rfl) (I (vm 0xf06608a0d71021651a71e80912812d5 vd6 rfl) (I (vm 0x2604f09b0e112715019c1e22012452a92ea vad rfl) (I (vm 0x1504f0a60d410e1671a81c6203 vy rfl) (I (vm 0x30530070cd1261551cf2052682a52e7 vad rfl) (I (vm 0xb04f0870e812615508a1ce2060a50272d33091cd0453d4 vi3 rfl) (I (vm 0x1b04f0a60da10e1671a91c6203 vy rfl) (I (vm 0x30590070cd12615b1cf2052692a52e7 vad rfl) (I (vm 0x2604f0950e11281511971e32012672852ea vad rfl) (I (vm 0x260550a80dc11b1671a91c42052422832d631734938a3c740845d49a4ce vi5 rfl) (I (vm 0x305f0250cd1071631011d122626a2852e7 vad rfl) (I (vm 0xd04e0a30cf10c1671831c422524528226a0082890263ca40745f4a04e2 vi6 rfl) (I (vm 0x2604f08408812715019c09b2012452a92e5 vad rfl) a4)))))))))))))))))))
abbrev ve4 : List Nat := [vgw4,vgw8,vgwb,vgw3,vgw7,vgw2,vgw6,vgwa,vgwe,vgw5,vgw9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk7 : U c9 (B 4094) 14 (B 4094) := vu 4094 6 14 ve4 (fun w : Nat => if w = 4032 then vgw4 else if w = 258048 then vgw8 else if w = 16515072 then vgwb else if w = vgw1 then vgw3 else if w = vgwc then vgw7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vt (L:=[(vhw,4307554324,10),(481036349635,68719489088,7),(481036382923,206158443072,8),(893362782244,274886295556,7),(481036357957,343597388100,7),(893366243377,343609970704,8),(893354528773,549755817988,7),(893358522388,824637915156,7),(893363048485,893361590276,8),(1443192918021,1099511631876,7),(2560874319889,2199023259664,7)]) (by decide +kernel) (I (vm 0x70640860d81080890151280972652a72df30c36338b3e140d44e4824ea vi7 rfl) (I (vm 0x200808e0e712516618300900d va4 rfl) (I (vm 0xa04b0900cc12714d1821c322500418e026 va1 rfl) (I (vm 0xf0520870d51181480a7168225 vy rfl) (I (vm 0x50660820cd00f1671861e5203 vbj rfl) (I (vm 0xc0670920cd10914b1981d3117265168011 vhf rfl) (I (vm 0x604f0d310d0151a81e7225 vy rfl) (I (vm 0x250570e81021551a71d120f vdl rfl) (I (vm 0xc04f08a0cd12814b1981d3225092155027 vad rfl) (I (vm 0x604f0d910d01b1a91e7225 vy rfl) (I (vm 0x605108d0df1030231aa1e7225 vy rfl) a4))))))))))))
abbrev vbr : List Nat := [vgwd,vgw4,vgw8,vgwb,vgw3,vgw7,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
abbrev vo : List vac := [(548377145118524,4307554068,10),(471621780290283,68727880256,10),(522257300155830,141746515220,11),(281956013060291,206158442560,7),(4879082869061,343597388100,7),(299548199117190,412316868868,7),(281956013089418,481036345856,7),(348476470522831,549755827012,10),(18348109728036,618483681540,7),(282437050183872,687194779712,7),(282368335233044,824637915156,7),(282986855542976,1236950593600,7),(36971487430144,1649405855232,7),(500261697559665,2199035845712,10),(284089538064576,2336462221376,7),(284039072268308,2478196129812,7),(285941751349281,4466774376448,6),(14018774052864,4947802337280,6),(5841239429125,5497558142980,7),(6958920830993,6597069770768,7),(290339789209795,8864812499008,6),(150220785059968,8933540366336,6),(290820826333376,9345848836160,6),(291370631692480,9895604650048,6),(312261302288839,13194139533636,7),(58686651290432,17592320267072,8),(520000294841782,17729637592340,10),(299342045986816,17867068145664,6),(300166758289408,18691697676288,6),(373833958948885,21990236749844,7),(548377145118524,35188679642900,10),(55057185767436,35257386532868,6),(317209107009536,35734127906816,6),(318868035768320,37383395348480,6),(404620286361628,52776562327572,7),(131148386783232,70373173366784,9),(352119001546752,70643756302336,6),(352943517798400,71468255809536,6),(354060997824512,72567767437312,6),(373856502022165,74771085656084,7),(510778999308288,87965237772288,7),(373833959034880,92358980931584,7),(404650343792668,105557411233812,7),(404620756123648,123145440722944,7),(517720740679733,140741795909652,10),(422281184677921,140806207836160,6),(422487343120420,141012366262276,6),(424446921936896,142936511614976,6),(496979268599857,145135547449360,7),(45217583465088,8933666193920,6),(228767151685684,158329686982676,7),(517720740679733,228702726131732,10),(286010462196032,281474976715072,6),(299157357068308,281479271677972,6),(352393489285168,281474989293584,6),(286147901141184,281474976723008,6),(286285340111296,281887293583680,7),(316796938748480,281475110928960,6),(7220915077125,5020816769028,7),(22608717545509,5016530190340,7),(18485544566804,18416823959572,7),(27212918644736,18416823967744,7),(9277129371843,9002251464768,7),(40750867808269,5566411833348,7),(422349912672320,281474985101376,6),(5291401039877,4947802329092,7),(10101930853002,9002385670656,7),(75935441223705,5566411833360,7),(5291408494625,4466774380544,7),(361464452423680,352118602997760,6),(284313955336212,281479275872276,7),(113620558123033,113593429266448,9),(6821481808977,6665789244496,7),(6116323098641,5566281809936,7),(18485548826660,17867072339972,7),(20637323182080,17871363112960,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma va8 : vo.all (vai 13 14 vbr) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdu : vp 0 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdv : vp 128 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdw : vp 256 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdx : vp 384 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdy : vp 512 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdz : vp 640 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd0 : vp 768 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd1 : vp 896 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd2 : vp 1024 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd3 : vp 1152 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb0 : vp 1280 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb1 : vp 1408 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb2 : vp 1536 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb3 : vp 1664 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb4 : vp 1792 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb5 : vp 1920 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb6 : vp 2048 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb7 : vp 2176 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb8 : vp 2304 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vb9 : vp 2432 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vca : vp 2560 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcb : vp 2688 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcc : vp 2816 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcd : vp 2944 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vce : vp 3072 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcf : vp 3200 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcg : vp 3328 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vch : vp 3456 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vci : vp 3584 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcj : vp 3712 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vck : vp 3840 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcl : vp 3968 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcm : vp 4096 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcn : vp 4224 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vco : vp 4352 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcp : vp 4480 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcq : vp 4608 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcr : vp 4736 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcs : vp 4864 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vct : vp 4992 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcu : vp 5120 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcv : vp 5248 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcw : vp 5376 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcx : vp 5504 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcy : vp 5632 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vcz : vp 5760 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc0 : vp 5888 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc1 : vp 6016 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc2 : vp 6144 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc3 : vp 6272 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc4 : vp 6400 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc5 : vp 6528 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc6 : vp 6656 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc7 : vp 6784 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc8 : vp 6912 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc9 : vp 7040 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vda : vp 7168 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdb : vp 7296 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdc : vp 7424 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdd : vp 7552 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vde : vp 7680 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdf : vp 7808 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdg : vp 7936 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vdh : vp 8064 128 vo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk8 : U c9 (B 4095) 14 (B 4095) := vu 4095 13 14 vbr (fun w : Nat => if w = 63 then vgwd else if w = 4032 then vgw4 else if w = 258048 then vgw8 else if w = 16515072 then vgwb else if w = vgw1 then vgw3 else if w = vgwc then vgw7 else if w = vgw2 then 4399137296449 else if w = vgw6 then 8798274592898 else if w = vgwa then 17596549185796 else if w = vgwe then 35193098371592 else if w = vgw5 then 70386196743184 else if w = vgw9 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (va7 (by decide : 0 < 128) va8 (I vdu (I vdv (I vdw (I vdx (I vdy (I vdz (I vd0 (I vd1 (I vd2 (I vd3 (I vb0 (I vb1 (I vb2 (I vb3 (I vb4 (I vb5 (I vb6 (I vb7 (I vb8 (I vb9 (I vca (I vcb (I vcc (I vcd (I vce (I vcf (I vcg (I vch (I vci (I vcj (I vck (I vcl (I vcm (I vcn (I vco (I vcp (I vcq (I vcr (I vcs (I vct (I vcu (I vcv (I vcw (I vcx (I vcy (I vcz (I vc0 (I vc1 (I vc2 (I vc3 (I vc4 (I vc5 (I vc6 (I vc7 (I vc8 (I vc9 (I vda (I vdb (I vdc (I vdd (I vde (I vdf (I vdg (I vdh a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (I (vm 0x2d06e0810c21031441af1f02052462872c83213623a33e44254664a84ea50954a58b5cc631 vjb rfl) (I (vm 0xd04e0a60d012814f1851c62272482b02c700904a06c0cc42544b4814c252b5445ae5c36314145d2551598 vh3 rfl) (I (vm 0x210410820e51031441a01c52062672872c832434938a3e840b44c4a34cd50e56658f5d062a66c6ad6ef730771 vje rfl) (I (vm 0x404306502610d14e1861c52272711c2181189 van rfl) (I (vm 0x30650060e710d00f1821e620526b20120418a1c9 vem rfl) (I (vm 0x260460e710e04f1a51c520226d2b11c420118a vh4 rfl) (I (vm 0x310a60c50ce1501a51c32272460c1244188189 vha rfl) (I (vm 0x1271681851c62072482ab2ec30934a38b3cc42546648d4ce50f5505ad5ee631 vh3 rfl) (I (vm 0x280580810cc1151441a51e620226d14514320618818918a vem rfl) (I (vm 0x2606708d0ce1131541861c52282710820c11c41831c9 van rfl) (I (vm 0xf0550810d11021571a51e7228271 van rfl) (I (vm 0x2606708d0ce11915a1861c52292710820c11c41831c9 van rfl) (I (vm 0x2e04b0960d711c15d1a61e82292422450c62411891ca188 vem rfl) (I (vm 0x700b10df1021431841e62272682852c63073633a43e540844948a4ea52b56f58b5cc vjf rfl) (I (vm 0x2606708d0ce11f1601861c522a2710820c11c41831c9 van rfl) (I (vm 0xf0610820d11011631a51e722a271104103106 van rfl) (I (vm 0x6b0930d81251421b1 vae rfl) (I (vm 0xd04e0930d41271681ab1ec ven rfl) (I (vm 0x304d00400f11915b1a51e722926b045006041188189 vbs rfl) (I (vm 0x305f00d0d11041631a51e722a26b005006041188189 vbs rfl) (I (vm 0x20b10c812516c184183 vae rfl) (I (vm 0x3004c0940d81261681ac1c30411c41c2107148106 ven rfl) (I (vm 0x310480930d412816c184181106 vae rfl) (I (vm 0x310480990da12916c184181106 vae rfl) (I (vm 0x50430410eb06c16d1861c42022711c9 van rfl) (I (vm 0x1905c0a60eb12e1501811db2022432a72e930436d385 vjh rfl) (I (vm 0x260410820ec1031441a51c520626f2872c832834938a3f040b44c4a74cd50e56d58f5d0631 vji rfl) (I (vm 0xf0510950d712716d1b1 vae rfl) (I (vm 0xd04f0990db12916d1b1004106 vae rfl) (I (vm 0x40550860131020971ab1ed22f271003188189 van rfl) (I (vm 0x2d06e0810c21031441af1f02052462872c83213623a33e44254664a84ea50954a58b5cc631 vjj rfl) (I (vm 0x210620810c312516a1ad1ee0c2107148 ven rfl) (I (vm 0xd0500930d612816e1b1004106 vae rfl) (I (vm 0xd05009f0e212a16e1b1004106 vae rfl) (I (vm 0x160550861020971ad1ee22f271003189 van rfl) (I (vm 0x2706a0ab0ed11915b19c1dd21f2612a22e33013693823c340446e4af vjk rfl) (I (vm 0x1005109c0dd12716f1b1002084 vae rfl) (I (vm 0xd0510990dd12916f1b1004106 vae rfl) (I (vm 0xd05109f0e312a16f1b1004106 vae rfl) (I (vm 0x406108201f1061231ab1ed22f271003188 van rfl) (I (vm 0x150570980e11231641a81ed22f2702b1 vh4 rfl) (I (vm 0xd04f0910d31151571ab1ed22f271 vha rfl) (I (vm 0x220610821061231ad1ee22f271081 van rfl) (I (vm 0x150560970db11c15d1ad1ee22f2710020030c50c6188189 vha rfl) (I (vm 0x5f0820e31031441a51e722826b2af2f03053613863e44074484894ea50a56d58b5cc631 vjl rfl) (I (vm 0x203008d0d21251411b1084 vae rfl) (I (vm 0xf0700840921271421b1003106 vae rfl) (I (vm 0xd05209f0e412a1701b1004106 vae rfl) (I (vm 0x30570180d31011451ab1ef230271188 van rfl) (I (vm 0x2e04a09a0dc1261691ac1c30411c41c2107148106 ven rfl) (I (vm 0x180570810d51021431a51ed22f270 vem rfl) (I (vm 0x5f0820e31031441a51e722826b2af2f03053613863e44074484894ea50a56d58b5cc631 vjm rfl) (I (vm 0x3104908d0cf12616b181 vbt rfl) (I (vm 0x210650810e310216d1b1 vbt rfl) (I (vm 0x2806f0970d81031441b1101142 vbt rfl) (I (vm 0x3104808d0ce12716b183044181 vbt rfl) (I (vm 0x260670ab0cd10e14f1811c2203271 vjn rfl) (I (vm 0x3104a0990dc12616e182181084 vbt rfl) (I (vm 0x305300401511f1611a51e822a26b041188 vhc rfl) (I (vm 0x40580860131150851a51e822b26d188 veo rfl) (I (vm 0xf0550d11041571a51e722826d005006041188189 vhd rfl) (I (vm 0xe04f0910d41151571a71e822c26d00604408504304118820a veo rfl) (I (vm 0x60450a50e604d00e1821c122726c1841c31c9 vhd rfl) (I (vm 0x590820c311b15c1a51e922b26e veo rfl) (I (vm 0x3104c0930d8126170182181084 vbt rfl) (I (vm 0x304d00400f1131551a51e722826b045006041188189 vbs rfl) (I (vm 0x2c0410a60c211a15c1a51c3229244 vhc rfl) (I (vm 0x405909c00500601d1a51e922b26f041082188 veo rfl) (I (vm 0x5808d0d21131421a51e722826b0850c61c9 vbs rfl) (I (vm 0xe0510940d71271681ac1ef231 vjo rfl) (I (vm 0x150610810d71021631a51e822a271 vjq rfl) (I (vm 0x650aa0c210316b1991dc21d25f2a22e33043673a93c540646e4af vjs rfl) (I (vm 0x5f0a50cb1021631831e622a26b vhd rfl) (I (vm 0x30590130d710415d1a51e822926b005006041188189 vhc rfl) (I (vm 0xf0580850d20951a51e722826d0c21891c7 vbs rfl) (I (vm 0xf0510950d71211631a71e822a26d vbs rfl) a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev via : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vid : d6 c9 g4 64277692587 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ved : (u7 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s => via.any (fun m => s.ws.map J.tt == B m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC : c5 c9 14 := bA vid vq ved (I vjw (I vjx (I vjy (I vjz (I vj0 (I vj1 (I vj2 (I vj3 (I vj4 (I vj5 (I vj6 (I vj7 (I vj8 (I vj9 (I vka (I vkb (I vkc (I vkd (I vke (I vkf (I vkg (I vkh (I vki (I vkj (I vkk (I vkl (I vkm (I vkn (I vko (I vkp (I vkq (I vkr (I vks (I vkt (I vku (I vkv (I vkw (I vkx (I vky (I vkz (I vk0 (I vk1 (I vk2 (I vk3 (I vk4 (I vk5 (I vk6 (I vk7 (I vk8 a4)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vec (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4441784148:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (4441784148:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124750__k15_aux.vec C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr

def vbf : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [19, 6]⟩, ⟨.not, [18]⟩, ⟨.and, [13, 21]⟩, ⟨.and, [20, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [25, 24]⟩], 26⟩
theorem vh7 : PEqualNP.MetaComplexity.FanInTwo vbf := by
  intro g hg
  simp only [vbf, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124750__k15_aux

open PEqualNP.Outside.V_meta_124750__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124750__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4441784148 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4441784148 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨vbf, vh7, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
