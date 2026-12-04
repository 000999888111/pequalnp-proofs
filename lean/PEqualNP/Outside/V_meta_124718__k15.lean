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
namespace PEqualNP.Outside.V_meta_124718__k15_aux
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
def g4:ℕ:=3109051746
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
lemma cE:w8 (Fq.map (fun p=>(3109051746:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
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
abbrev dg:=[(25088061440,10)]
abbrev dh:=[(42530402304,9)]
abbrev di:=[(664694823,10)]
abbrev dj:=[(13045809,8)]
abbrev dk:=[(903303168,9)]
abbrev dl:=[(654471207,9)]
abbrev dm:=[(234938382,8)]
abbrev dn:=[(54774411315,10)]
abbrev dp:=[(42530402343,10),(664694823,10)]
abbrev dq:=[(771943342,10)]
abbrev dr:=[(460173339,10)]
abbrev ds:=[(391999511,10)]
abbrev dt:=[(494260224,9)]
abbrev du:=[(234881934,8)]
abbrev dv:=B 4094
abbrev dw:=B 4093
abbrev dx:=B 4079
abbrev dy:=B 4091
abbrev dz:=B 4031
abbrev ea:=B 2047
abbrev eb:=B 3583
abbrev ec:=B 3839
abbrev ed:=B 4063
abbrev ee:=B 4087
abbrev ef:=B 3579
abbrev eg:=B 3581
abbrev eh:=B 3071
abbrev ei:=B 3967
abbrev ej:=B 2031
abbrev ek:=B 2043
abbrev el:=B 3582
abbrev em:=B 3575
abbrev en:=B 4029
abbrev eo:=B 2045
abbrev ep:=B 2046
abbrev er:=B 3567
abbrev es:=B 3551
abbrev et:=B 4027
abbrev eu:=B 3823
abbrev ev:=B 4015
abbrev ew:=B 3951
abbrev ex:=B 2039
abbrev ey:=B 4030
abbrev ez:=B 3838
abbrev fa:=B 3069
abbrev fb:=B 3966
abbrev fc:=B 4023
abbrev fd:=B 3837
abbrev fe:=B 3835
abbrev ff:=B 3067
abbrev fg:=B 3965
abbrev fh:=B 3963
abbrev fj:=B 3055
abbrev fk:=B 3959
abbrev fl:=B 3807
abbrev fm:=B 2015
abbrev fo:=B 3999
abbrev fp:=B 3063
abbrev fq:=B 3935
abbrev fr:=B 3070
abbrev fs:=B 3039
abbrev ft:=B 3831
abbrev fu:=34905131040
abbrev fv:=1090785345
abbrev fw:=4363141380
abbrev fx:=2181570690
abbrev fy:=1056964608
abbrev fz:=16515072
abbrev ga:=17452565520
abbrev gb:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gc:=258048
abbrev gf:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gg:=0x7fffffffffffffff
abbrev gh:=8726282760
abbrev gi:=67645734912
abbrev gj:=0xffffffffffffffffffffffff
abbrev gk:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gl:=0x7ffffffffffffffffffffffff
abbrev gm:=59993193920
abbrev gn:=0xfffffffffffffffffffffffff
abbrev gp:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gq:=903303221
abbrev gr:=42530402343
abbrev gu:=528349151
abbrev gv:=55630049331
abbrev gw:=0xffffffffffffffff
abbrev gx:=42540625959
abbrev gy:=771943342
abbrev gz:=664697319
abbrev ia:=0xfffffffffffffff
abbrev ib:=869216307
abbrev ic:=59993190455
abbrev ie:=0x7ffffffff
abbrev ig:=0x84210
abbrev ii:=1073741823
abbrev ij:=1039654720
abbrev ik:=54774411315
abbrev il:=801045487
abbrev im:=1005567739
abbrev io:=0x21084210
abbrev ip:=16244605
abbrev iq:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ir:=59070447040
abbrev it:=0x1084210
abbrev iu:=0x4210842108421084210842108421084210842108421084210
abbrev iv:=1040445374
abbrev iw:=57018359936
abbrev ix:=25088061440
abbrev iy:=0x421084210
abbrev iz:=755161965
abbrev ja:=654471207
abbrev jb:=528347167
abbrev jc:=0x7fffffffffffff
abbrev jd:=15179385
abbrev je:=391999511
abbrev jf:=3109051746
abbrev jg:=2974833984
abbrev jh:=766958445
abbrev ji:=620908581
abbrev jj:=587345955
abbrev jk:=494260224
abbrev jl:=392000983
abbrev jm:=16357786560
abbrev jn:=738380544
abbrev jo:=654473703
abbrev jp:=16912
abbrev jq:=55616679987
abbrev jr:=37581107235
abbrev js:=664694823
abbrev jt:=54774414579
abbrev ju:=0xfffffffff
abbrev jv:=0x108421084210842108421084210
abbrev jw:=1022611200
abbrev jx:=766958400
abbrev jy:=41439881638
abbrev jz:=41439879206
abbrev kc:=117469191
abbrev kd:=903306560
abbrev ke:=119275975
abbrev kf:=25088062912
abbrev kg:=7633633728
abbrev kh:=424695106
abbrev kk:=218104640
abbrev kl:=103654045
abbrev km:=0x8421084210
abbrev kn:=65610424989
abbrev ko:=55630049280
abbrev kp:=38168166435
abbrev kq:=32715696000
abbrev kr:=0xffffffffffffffffffffffffffffffffffff
abbrev ks:=503441310
abbrev kt:=0xfffffffffffffffffffffffffffffffffff
abbrev ku:=0xfffff
abbrev kv:=52656283665
abbrev kx:=37580966115
abbrev ky:=738377772
abbrev kz:=494262080
abbrev la:=469878528
abbrev lc:=369190294
abbrev ld:=323825683
abbrev lf:=15179328
abbrev lg:=903303168
abbrev lh:=738200320
abbrev li:=39838425093
abbrev lj:=38168309760
abbrev lk:=20724920320
abbrev ll:=2973765666
abbrev lm:=827346976
abbrev ln:=477216768
abbrev lp:=385970199
abbrev lq:=357826560
abbrev lr:=255591375
abbrev lu:=234938382
abbrev lv:=41439725952
abbrev lw:=40802344998
abbrev lx:=39829250053
abbrev ly:=38168309795
abbrev lz:=2702200866
abbrev ma:=14110773
abbrev mb:=872628276
abbrev md:=771754926
abbrev me:=637689894
abbrev mf:=630607909
abbrev mg:=630456357
abbrev mh:=554719586
abbrev mi:=553783329
abbrev mj:=221564928
abbrev ml:=109977733
abbrev mm:=5591040
abbrev mo:=0x842108421084210
abbrev mq:=85197120
abbrev mr:=75956245
abbrev ms:=58902405120
abbrev mt:=42530402304
abbrev mu:=2701152290
abbrev mv:=158118
abbrev mw:=15267267456
abbrev mx:=145635
abbrev my:=1006882620
abbrev mz:=835129393
abbrev nd:=766774125
abbrev nf:=749734656
abbrev ng:=738380588
abbrev nh:=688036457
abbrev ni:=671107362
abbrev nj:=221512512
abbrev nl:=100835980
abbrev nm:=0xffffffffffffff
abbrev nn:=13045809
abbrev np:=11799405
abbrev nq:=0x3ffffffffffff
abbrev nr:=0x2108421084210
abbrev nt:=961568098
abbrev nv:=961568064
abbrev nx:=872631604
abbrev ny:=630610240
abbrev nz:=57996438966
abbrev oa:=54539059250
abbrev ob:=53700201600
abbrev oc:=460173339
abbrev od:=436209306
abbrev oe:=41886317031
abbrev og:=184594443
abbrev oh:=11983725
abbrev oi:=0x84210842108421084210
abbrev oj:=0x7807c1802884
abbrev ol:=0x1981d929c2dd
abbrev oo:=0x108421084210
abbrev oq:=886046772
abbrev os:=688937314
abbrev ot:=604129536
abbrev ou:=335627520
abbrev ov:=112173725
abbrev ow:=112108173
abbrev ox:=1073741760
abbrev oy:=9850917
abbrev oz:=58902183990
abbrev pa:=57018359829
abbrev pb:=55629840435
abbrev pc:=54774414528
abbrev pd:=50164067246
abbrev pe:=50163878830
abbrev pf:=42540625920
abbrev pg:=42540466215
abbrev ph:=40802347430
abbrev pk:=20719939584
abbrev pl:=20406154432
abbrev pm:=14176748352
abbrev pn:=12586032
abbrev po:=10977821
abbrev pp:=0x210842108421084210
abbrev pt:=79059
abbrev pu:=6123543
abbrev pv:=954207800
abbrev pw:=886259712
abbrev px:=838860850
abbrev py:=688937312
abbrev ra:=630458725
abbrev rb:=426088000
abbrev rc:=119304199
abbrev rd:=0x4af5ad29494af9c6318c631294e749ce95ad6b5ad6b6b5ad6
abbrev re:=6543114624
abbrev rf:=2974830626
abbrev rg:=0x6803810842056cc3cd0d02516523d33961d775825921c2dd
abbrev rh:=7188507
abbrev ri:=56917696640
abbrev rj:=54761045235
abbrev rk:=54525952050
abbrev rl:=5266784
abbrev rm:=52622729233
abbrev rn:=42530245095
abbrev ro:=40802347392
abbrev rp:=11995710144
abbrev rq:=237177
abbrev rr:=960502882
abbrev rt:=920346624
abbrev ru:=826282018
abbrev rv:=78086656
abbrev rx:=749731884
abbrev ry:=704817834
abbrev rz:=654313959
abbrev sc:=630607872
abbrev sd:=486659904
abbrev se:=443023386
abbrev sf:=357912597
abbrev sg:=0x42108421084210
abbrev sh:=8253471
abbrev si:=7635468736
abbrev sj:=7518056448
abbrev sk:=5059795
abbrev sl:=2152750400
abbrev sn:=2151682082
abbrev so:=137313
abbrev sp:=0xffffffff
abbrev sq:=57996435510
abbrev sr:=53687094450
abbrev ss:=45064857
abbrev su:=42934289
abbrev sv:=42540628416
abbrev sw:=42540468711
abbrev sx:=40359055397
abbrev sy:=37581109440
abbrev s2:=32715573120
abbrev s3:=23628177408
abbrev s4:=20724842496
abbrev s5:=20406076608
abbrev s6:=16240701
abbrev s7:=14945913
abbrev s8:=10385895
abbrev s9:=0x68050138574c5cd652
abbrev ta:=0x60664774b
abbrev tb:=0x149d2b195af6
abbrev tc:=9853285
abbrev td:=939543842
abbrev te:=755161920
abbrev tf:=721599211
abbrev tg:=620910949
abbrev th:=587202595
abbrev ti:=553671010
abbrev tj:=528222175
abbrev tk:=520222687
abbrev tm:=424693762
abbrev tn:=374865942
abbrev tp:=369100182
abbrev tq:=357912576
abbrev tr:=289738752
abbrev ts:=117440967
abbrev tu:=103653405
abbrev tv:=100901532
abbrev tw:=100802693
abbrev tx:=0x3ffff
abbrev ty:=74898
abbrev tz:=7635496960
abbrev ua:=7635468288
abbrev ub:=1073483775
abbrev uc:=1023663997
abbrev ud:=1022607420
abbrev ue:=78021133
abbrev uf:=15175737
abbrev ug:=13048945
abbrev uh:=0x4403813423057586995de51f4e04a3
abbrev ui:=0x2011c22c580d7ce8d169951f4e05e3
abbrev uj:=990101243
abbrev uk:=973082298
abbrev ul:=906194358
abbrev um:=906190902
abbrev uo:=869007411
abbrev uq:=835129344
abbrev ur:=827350336
abbrev ut:=822284337
abbrev uu:=687888736
abbrev uv:=664535079
abbrev uw:=647495718
abbrev ux:=503441280
abbrev uy:=477102080
abbrev uz:=352407552
abbrev va:=251719695
abbrev vb:=249660
abbrev vc:=238551054
abbrev vd:=234881934
abbrev ve:=191406
abbrev vf:=178923
abbrev vg:=170601
abbrev vh:=100687878
abbrev vi:=59070443575
abbrev vj:=58902408576
abbrev vk:=58902405174
abbrev vl:=56922427445
abbrev vm:=54774411264
abbrev vn:=54539059200
abbrev vo:=53700198450
abbrev vp:=52656283648
abbrev vq:=52647108625
abbrev vr:=50175937408
abbrev vs:=50164067200
abbrev vt:=50164064302
abbrev vu:=49085340525
abbrev vv:=45097159338
abbrev vw:=42530242599
abbrev vx:=41886157287
abbrev vy:=41449687424
abbrev vz:=41449685030
abbrev wc:=41439881600
abbrev wd:=41439879168
abbrev we:=40812153254
abbrev wf:=40812153216
abbrev wg:=40802191782
abbrev wh:=40349356032
abbrev wi:=38755508356
abbrev wj:=37581109475
abbrev wk:=37581107200
abbrev wl:=33814345664
abbrev wm:=22906490880
abbrev wn:=14059307648
abbrev wo:=0x8007c178288438c692653614716
abbrev wp:=0x128c6528d296c5e77a52f3b5ad8
abbrev wq:=7190235
abbrev wr:=4527168
abbrev wt:=75956224
abbrev wu:=67273229
abbrev wv:=3222012096
abbrev ww:=2973765632
abbrev wx:=2969571362
abbrev wy:=2684373282
abbrev wz:=2298478912
abbrev xd:=13844532
abbrev xe:=12061614
abbrev xf:=1057226751
abbrev xg:=1056694334
abbrev xh:=1039654781
abbrev xi:=1022365500
abbrev xj:=0x8020638c
abbrev xk:=0x252956b2
abbrev xl:=0x1000c47066476ca6cc64d250
abbrev xm:=0x7ffffffffffffffffffffff
abbrev xn:=0x2d6bdef79ce74ac65294a52
abbrev xo:=0x21084210842108421084210
abbrev xp:=973319866
abbrev xq:=971480640
abbrev xr:=944786688
abbrev xt:=937390135
abbrev xu:=920350134
abbrev xv:=91542
abbrev xw:=886259764
abbrev xx:=886046720
abbrev xy:=855846963
abbrev xz:=852172800
abbrev ya:=817889328
abbrev yc:=805326112
abbrev yd:=766774080
abbrev ye:=688937280
abbrev yf:=671107360
abbrev yg:=637692326
abbrev yh:=553668642
abbrev yi:=511303710
abbrev yj:=477216796
abbrev yk:=469878556
abbrev yl:=453097179
abbrev ym:=436315802
abbrev yn:=424695104
abbrev yo:=424693760
abbrev yp:=423628802
abbrev yq:=391999488
abbrev yr:=391905303
abbrev yu:=323825664
abbrev yv:=318844947
abbrev yw:=290477378
abbrev yx:=290476034
abbrev yy:=290476032
abbrev yz:=255651855
abbrev zd:=221512525
abbrev ze:=201327372
abbrev zf:=117440519
abbrev zg:=101523605
abbrev zh:=101523477
abbrev zi:=100802565
abbrev zj:=0x28658c50e54f5d1412718
abbrev zk:=6657600
abbrev zl:=1835463
abbrev zm:=0x963129ce96bca73b5ad5
abbrev zn:=0x8c634a5294a5294aca54
abbrev zo:=(ib,10)
abbrev zp:=(lf,7)
abbrev zq:=(jd,9)
abbrev zr:=(gq,10)
abbrev zt:=(lh,5)
abbrev zu:=(kk,5)
abbrev zv:=(kz,9)
abbrev zw:=(ks,9)
lemma h9:a3.all (fun x=>(Nat.land x c9==x)&&(x != 0)&&(x != c9))=true:=by decide +kernel
lemma i2:a3.Nodup:=by decide +kernel
abbrev Xw:List (ℕ×ℕ):=[]
abbrev Xx:List (ℕ×ℕ):=[]
abbrev Xy:=[(od,7)]
abbrev Wd:=[(mw,8),(15267323904,8),(23622411648,7),(28353603200,8)]
abbrev Wf:List (ℕ×ℕ):=[]
abbrev Wg:=[zt]
abbrev Wh:List (ℕ×ℕ):=[]
abbrev We:List (ℕ×ℕ):=[]
abbrev Wi:List (ℕ×ℕ):=[]
abbrev Wj:List (ℕ×ℕ):=[]
abbrev Wk:List (ℕ×ℕ):=[]
abbrev Wl:=[(ji,7),(637689856,5),(jj,7)]
abbrev Wm:=[(sj,6)]
abbrev Wo:=[(lk,8),(uq,6),(lj,6)]
abbrev Wp:=[(mz,9),(uq,6),(vn,6),(oa,9),(ly,9),(ko,9)]
abbrev Wr:=[(ya,5)]
abbrev Ws:=[(jr,7),(ji,8),(wd,8)]
abbrev Wu:=[(35433615393,5)]
abbrev Wn:List (ℕ×ℕ):=[]
abbrev Wv:=[(12845105,5),(px,5),(th,5)]
abbrev Ww:=[(oy,8),(mv,7),(mx,7),(10226151,9)]
abbrev Wx:=[(mq,5),(wr,5)]
abbrev Wy:=[(kg,6),(si,8),(pl,8),(wv,5),(kd,9)]
abbrev Wq:List (ℕ×ℕ):=[]
abbrev Gf:=[(uz,5),(tn,6),(kc,6),(85217280,5),(340869120,5),(lq,5),(335626260,5),(85196805,5),(ld,8)]
abbrev Gg:=dg
abbrev Gh:=[(lq,5),(uz,5),(mj,7),(ln,7)]
abbrev Gi:=dk
abbrev Gj:=[(wd,8)]
abbrev Gk:=[(vh,5),(tp,7),(xv,7)]
abbrev Gl:=[(mw,8)]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(mw,8)]
abbrev Go:=[(kg,7),(rp,7)]
abbrev Gp:=dh
abbrev Gq:List (ℕ×ℕ):=[]
abbrev Gr:=[(ln,6)]
abbrev Gs:=[(ot,5),(lg,8)]
abbrev Gt:=[(kd,9),(wc,8),(vy,8),(pc,9)]
abbrev Gu:=dt
abbrev Gv:=[(vc,8)]
abbrev Gw:=dm
abbrev Gx:List (ℕ×ℕ):=[]
abbrev Gy:=[(rh,7),(se,7),(og,7),(ld,9)]
abbrev Gz:=dr
abbrev Hb:=[(pw,6)]
abbrev Hc:=[(xv,6),(yk,7),(ux,7),(od,6),(tp,6)]
abbrev Hd:=[(se,6)]
abbrev He:=[(jk,8),(yi,9),(yz,9),(uy,5),(234938368,5),(oc,8)]
abbrev Hf:=[(59993190400,11)]
abbrev Hg:=dk
abbrev Hh:=dg
abbrev Hi:=[(ko,10)]
abbrev Hj:=[(ou,5),(wr,5)]
abbrev Hk:=[(ob,6),(pl,8),(kd,9),(23991510400,8)]
abbrev Hl:=dg
abbrev Hm:=[(lc,8),(ke,8)]
abbrev Ho:List (ℕ×ℕ):=[]
abbrev Hp:=[(sf,7),(kc,6),(1863687,6),(yv,6),(yq,7),(tn,6)]
abbrev Hq:=[(je,9)]
abbrev Hr:List (ℕ×ℕ):=[]
abbrev Hs:=[(pt,6),(og,6),(ts,6),(sd,7),zw]
abbrev Ht:=[(sy,6),(s3,6),(ro,6),(mm,5),(vm,7)]
abbrev Hu:=[(s5,6),(wf,6),(ob,6),(mm,5)]
abbrev Hv:=[(pc,10)]
abbrev Hw:=[(pc,9),(ro,6)]
abbrev Hx:List (ℕ×ℕ):=[]
abbrev Hy:=[(ro,6),(s5,6),(sj,6),(22554169344,5)]
abbrev Hz:=[(lq,5),(mj,7),(ln,7)]
abbrev Ia:=[(jn,7)]
abbrev Ib:=[(lg,9),(mq,5),(ou,5),(886263040,8),(ny,8)]
abbrev Ic:=[(kf,10),(ms,9),(lv,6),(sv,10),(ir,10),(kd,10)]
abbrev Id:=[(ir,10),(lv,7),(lk,9)]
abbrev Ie:=dk
abbrev If:=dg
abbrev Ig:=[(ny,7),(ir,10),(pl,8),(wc,8),(vy,8)]
abbrev Ih:=dh
abbrev Ii:=dg
abbrev Ij:=[(wm,7),(yq,7),(rt,7),(ix,9),(kg,6),(pw,6),(sc,6),(yu,5),(ms,9),(20401173696,6),(s5,6),(lv,6),(pf,9),(ir,10)]
abbrev Ik:=[(mz,9)]
abbrev Il:=[(ky,7),(ot,5),(149796,5)]
abbrev Im:=[(xy,9)]
abbrev In:List (ℕ×ℕ):=[]
abbrev Io:=[(ld,8),(mz,8),(jj,7)]
abbrev Ip:=[(ld,8),(mz,8),(uq,6),(px,5)]
abbrev Iq:=[(md,9)]
abbrev Ir:=du
abbrev Is:=du
abbrev It:=[(uo,9)]
abbrev Iu:=[(ld,9)]
abbrev Iv:=[(2470,5),zt,(ze,5)]
abbrev Iw:=dl
abbrev Ix:=dm
abbrev Iy:=dh
abbrev Iz:=dh
abbrev Ja:=dl
abbrev Jb:=[(jj,6),(ji,6),(me,6),(kc,6)]
abbrev Jc:=[(ja,8),(kp,7),(lj,6)]
abbrev Jd:=[(mb,7)]
abbrev Je:=[(s3,6),(lw,7)]
abbrev Jf:=[(mf,8)]
abbrev Jg:=[(wf,6),(ph,8),(sy,6),(we,8),(tc,8),(9439524,5),(41886314535,9),(37590284515,9)]
abbrev Jh:=[(jn,8)]
abbrev Ji:=[zt,(201375756,5)]
abbrev Jj:=[(ng,9)]
abbrev Jk:=[(688033833,6)]
abbrev Jl:=[(jn,7),(nh,8),(ji,7)]
abbrev Jm:=[(jn,7),zt,zu,(620908544,5),(218157056,5),(nh,8)]
abbrev Jn:=[(iz,10)]
abbrev Jo:=[(gm,12),(gy,10),zo,(oz,10),(gr,10),(783813550,10),(nz,11),(oe,11),(1039404925,11),(uc,11)]
abbrev Jp:=[(sk,9),(ke,9),(lc,9),(lp,9),(yr,9),(pu,9)]
abbrev Jq:=[(um,9),(771940398,9)]
abbrev Jr:=[(mt,9),(25082032128,9),(24702185472,9),(lk,9),(59992965175,11),(sx,9),(wm,7)]
abbrev Js:=[(lq,5),(uz,5),(tr,5),(je,10),(lg,9),zo,(ja,9)]
abbrev Jt:=[(xt,12)]
abbrev Ju:=dj
abbrev Jv:=[(5058579,8)]
abbrev Jw:=[(jr,8)]
abbrev Jx:=dj
abbrev Jy:=[(8785953,5),(jr,7),(vm,7)]
abbrev Jz:=[(251659215,9)]
abbrev Ka:=dj
abbrev Kb:=[(mf,9)]
abbrev Kc:=dj
abbrev Kd:=dk
abbrev Ke:=[(mf,8),(tr,5),(oy,6)]
abbrev Kf:=[(ik,10),(pg,10),(ix,10),zr,(je,10),(sj,6)]
abbrev Kg:=[(oy,7),(uw,6),(jj,7),(rc,9)]
abbrev Kh:=[(jz,9)]
abbrev Ki:=[(ji,8)]
abbrev Kj:=dl
abbrev Kk:=[(jj,7),(kc,7),(jz,8)]
abbrev Kl:=[(ik,10),(ix,10),zr,(ji,7),(pf,9),(lp,8),(gr,10)]
abbrev Km:=[(yr,9),(lp,9),(ld,9),(pu,9),zr,(js,10)]
abbrev Kn:=[(yg,9)]
abbrev Ko:=[(jz,9)]
abbrev Kp:=[(wg,6),(mv,7),(jz,8)]
abbrev Kq:=[(md,9)]
abbrev Kr:=[(yg,9)]
abbrev Ks:=[(mv,8)]
abbrev Kt:=dm
abbrev Ku:=[(mv,7),(me,6)]
abbrev Kv:=dn
abbrev Kw:=[(tr,5),(s4,6),(wk,5)]
abbrev Kx:=[(xw,8),(ln,6),(ky,6),(rx,6),(yj,7)]
abbrev Ky:=[(922972215,10),(ix,10),zr,zo,(js,10),(je,10),(vi,11),(jr,7),(lp,8),(ko,9),(pb,9),(pf,9),(wk,5),(tr,5),(zf,5),(mm,5),(sj,6),(s4,6)]
abbrev Kz:=[(jj,7),(kp,6),(mi,5),(jr,7),(pk,6)]
abbrev La:=[(786627,5),(so,5),(sy,6),(pl,8),(ug,9),(wv,5),(kx,7),(rj,10)]
abbrev Lb:=[(vt,11)]
abbrev Le:=dq
abbrev Lf:=dm
abbrev Lg:=dq
abbrev Lh:=[(ng,9)]
abbrev Lc:List (ℕ×ℕ):=[]
abbrev Ld:=[(jj,6),(ry,7),(vf,7)]
abbrev Li:List (ℕ×ℕ):=[]
abbrev Lj:=[(14683704,5),(183084,5),(13847860,7)]
abbrev Lk:=[(me,6),(mv,6),(jn,6),(ky,6)]
abbrev Ll:=[(my,9),zw,(ky,6),(ve,7),zt,(xp,8),(gy,9)]
abbrev Lm:=[(iv,11)]
abbrev Ln:=[(216372,6)]
abbrev Lo:=[(mx,7),(mv,7),(tg,8),(rz,8)]
abbrev Lp:=dl
abbrev Lq:=[(ji,8)]
abbrev Lr:=[(ji,7),(rz,8),(ot,5)]
abbrev Ls:=[(js,10),(jo,10)]
abbrev Lt:=[(rc,9),(ke,9)]
abbrev Lu:=[(mb,6),(px,5),(lc,9),(mv,7)]
abbrev Lv:=[(664537575,10),(js,10)]
abbrev Lw:=[(so,5),(mq,5),(mx,7),(ke,8)]
abbrev Lx:=di
abbrev Ly:=di
abbrev Lz:=[(mv,6),(ts,6),(ja,8),(mx,6),(tg,7)]
abbrev Ma:=[(ny,7),(2275,5),(ke,8),(ra,8),(tc,8),(jo,9)]
abbrev Mb:=[(uv,9)]
abbrev Mc:=di
abbrev Md:=[(ke,9)]
abbrev Me:=[(kx,6),(kg,6),(wg,6),(kp,6),(ts,6),(lv,6),(rz,7),(vw,7)]
abbrev Mf:=[(mg,6),(sc,6),(ts,6),(ji,6),(uw,6),(oy,6),(mx,6),(mf,8),(ja,8),(s8,9)]
abbrev Mg:=[(iz,10)]
abbrev Mh:List (ℕ×ℕ):=[]
abbrev Mi:=[zt,zu,(yd,7),(ny,7)]
abbrev Mk:List (ℕ×ℕ):=[]
abbrev Ml:=[(np,8)]
abbrev Mm:=[(tc,8)]
abbrev Mn:List (ℕ×ℕ):=[]
abbrev Mo:=[(ra,8),(jx,9),zu,(oh,9),(mq,5),(so,5),(zd,8)]
abbrev Mp:=[(jn,7),(nj,7),(mj,7),(ny,8)]
abbrev Mq:=[(jx,10)]
abbrev Mj:List (ℕ×ℕ):=[]
abbrev Mr:=[(jx,9),(ze,5),(oh,9),(vg,6),(nd,9)]
abbrev Ms:=[(ra,8),(jx,9),zt,zu,(oh,9)]
abbrev Mt:=[(gz,11),(jh,11)]
abbrev Mu:=[(va,9)]
abbrev Mv:=[(gz,11)]
abbrev Mw:=[(gz,11),(iz,10)]
abbrev Mx:=dq
abbrev My:=[(vc,8)]
abbrev Mz:=[(lr,9),(og,6),(ky,6),(766955565,9),(gy,9),(nd,9)]
abbrev Na:=[(gz,11)]
abbrev Nb:=[(nh,8),zo,(rb,8),(pv,8)]
abbrev Nc:=[(pn,5),(so,5),(uf,7)]
abbrev Nd:=[(988286650,9),zq,(se,6),(715655850,7),zp,(uf,7),(s7,7)]
abbrev Nf:=[(tf,9),zq,(og,6),(ry,7),zp,(rq,7)]
abbrev Ng:=dr
abbrev Nh:=[(lf,8),(s7,8),(rq,8),(vg,6)]
abbrev Ni:=[(jd,10)]
abbrev Nj:List (ℕ×ℕ):=[]
abbrev Nk:=[(og,6)]
abbrev Nl:=[(og,6),(184550091,6),(rq,7),(xp,8)]
abbrev Nm:=[(s7,7),(rq,7),(vf,7),(pv,6),(yl,8),(15208122,7),(uj,10),(1005326075,10),zp,(nh,6),(rb,6)]
abbrev Nn:=[(mv,7)]
abbrev No:=[(sk,9),(ve,8),(np,7),(ma,9)]
abbrev Np:=[(ud,9),(nd,9),(my,9),zq,(yj,7)]
abbrev Nq:=[(ub,12),(jb,11),(il,12),(im,12),(iv,11),(16777215,12),(xh,12)]
abbrev Nr:=[(im,12),(xi,10),(ng,9),(jk,9)]
abbrev Ns:=[(lg,9),(jk,9)]
abbrev Nt:=[(la,6)]
abbrev Nu:=[(jk,8),(jx,9),(uy,5),zp]
abbrev Nv:=[(jk,8),(jw,9),zp,(jn,6)]
abbrev Nw:=[(lf,8)]
abbrev Nx:=[(lf,8)]
abbrev Hn:List (ℕ×ℕ):=[]
abbrev Ny:=[(la,6),(tq,6),(mj,6),(nj,6),(494143296,7),(sd,7),(zk,5)]
abbrev Nz:=[(16244544,9),(jw,9),(xq,9),(jx,9),zv,zu]
abbrev Oa:=[(jk,8),zv,(la,6),(nj,6),zp]
abbrev Ob:List (ℕ×ℕ):=[]
abbrev Oc:=[(la,6),(ky,7),(vb,7)]
abbrev Od:=[zp,(jn,6),(ve,7),(ij,11),(im,12),(lu,8),(sh,9),(my,10),(s6,9)]
abbrev Oe:=du
abbrev Of:=[(jb,11)]
abbrev Og:=[(ma,8)]
abbrev Oh:=[zv,(lr,9),(tk,10),(mq,5),(jl,10),(wq,9)]
abbrev Oi:=ds
abbrev Oj:=[(mq,5),(jk,9),(nj,7),(la,7)]
abbrev Ok:=[zw,(je,9),(lr,9),(kz,10)]
abbrev Ol:=dt
abbrev Om:=[zw,zv,(tj,10),(jl,10),(ou,5),(wq,9)]
abbrev On:=dr
abbrev Oo:=ds
abbrev Op:=[(ke,9),(ld,9)]
abbrev Oq:=dg
abbrev Os:=[(jl,11)]
abbrev Ot:=ds
abbrev Ou:=[zv,(tj,10),(tk,10),zu,(lc,8),(ke,8),(wq,9)]
abbrev Ov:=[(rc,9)]
abbrev Ow:=dt
abbrev Ox:=[(yi,9),zw,zv,(yz,9),(lr,9),(ln,6),(tq,6),(mj,6),(pt,6),(je,9)]
abbrev Oy:=[zu,(vb,7),(gu,12),(xe,7),(my,9),(ub,12),(ij,11),(il,12),(iv,11),(wq,9),(jd,10),(np,8)]
abbrev Oz:List (ℕ×ℕ):=[]
abbrev Pa:List (ℕ×ℕ):=[]
abbrev Pb:=[(nj,6),(np,7),(rx,7)]
abbrev Pc:List (ℕ×ℕ):=[]
abbrev Pd:=[zp,(nf,6),(xe,7),(ij,11),(im,12),(vc,8),(sh,9),(nd,10),(s6,9)]
abbrev Pe:=dj
abbrev Pf:=[(mb,7),(mg,7),(lg,9)]
abbrev Pg:=[(ma,9)]
abbrev Ph:=[(mf,8),(mb,7)]
abbrev Pi:=[(ma,9)]
abbrev Pj:=[(ji,7),(ya,5),(lg,8),(ma,9)]
abbrev Pk:=[(xw,8),(mf,8),(mb,6),(sc,6),(mg,6),(tq,6),(xd,6),(sf,7)]
abbrev Pl:=[(mm,5),zq]
abbrev Pm:=[(zk,5),(vg,5),(ug,8)]
abbrev Pn:=[zq,(tc,8)]
abbrev Po:=[zq,(oy,7)]
abbrev Pp:=[(ma,8)]
abbrev Pq:=[zq]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Ps:List (ℕ×ℕ):=[]
abbrev Pt:=[(zk,5),(xd,6),(vb,7),zp,(np,7)]
abbrev Pu:=[(5591061,5),(oy,6)]
abbrev Pv:=[zu,(vb,7),(np,7),zp,zr,(mj,6),zw,(lr,9),(ky,6),(ip,10),(nf,6),(uy,5),(xe,7),(nd,9),(my,9),(ub,12),(jb,11),(ij,11),(il,12),(im,12),(iv,11)]
abbrev Pw:=[(jn,8),(pw,8),(nf,8),(ln,7)]
abbrev Wt:List (ℕ×ℕ):=[]
abbrev Px:=[(lg,9),(ln,7),(jk,9),(jw,10),(jx,10),(738377728,5)]
abbrev Py:=[(ij,12)]
abbrev Pz:=[zt,(jw,10),(jn,7),(nf,7),(jx,10),(kd,10),(kz,10)]
abbrev Qa:=[(ma,8),(gy,10),(jk,9),(lg,9),(vz,9),(vx,10),(jw,10),(jx,10)]
abbrev Qb:=[(kp,8),(rk,8),(pk,7),(xy,9)]
abbrev Qc:=[(ld,9),(lk,9)]
abbrev Qd:=[zo,(pb,10)]
abbrev Qe:=[(jq,10),zo]
abbrev Qf:=dn
abbrev Qg:=[(ko,10)]
abbrev Qh:=[zo]
abbrev Qi:=dn
abbrev Qj:=[(ld,9)]
abbrev Qk:=[zo]
abbrev Ql:=[(vn,6),(oa,8),(ly,8),(yu,5),(yv,6),(jr,6),(851968050,6),(vo,6),(s4,6),(jj,6),(kp,6),(lj,6),(pk,6),(ib,9),(pb,9),(jq,9)]
abbrev Qm:=[(jt,11),(ke,9),(mt,9),(s2,9)]
abbrev Qn:=dp
abbrev Qo:=[(vz,9),(jz,9)]
abbrev Qp:=[(mt,9),(rc,9)]
abbrev Qq:=dp
abbrev Qr:=[(uv,9)]
abbrev Qs:=dh
abbrev Qt:=di
abbrev Qu:=[(gr,10)]
abbrev Qv:=di
abbrev Qw:=[(7633661952,6),(ji,6),(jj,6),(ly,8),(ja,8),(pg,9),(mg,6),(1863687,6),(lw,6),(lj,6),(jr,6),(uw,6),(mf,8),(pf,9)]
abbrev Qx:=[(jk,9),zo,(gr,10),(iz,10),(vk,11),(rb,8),(lk,8),(xi,10)]
abbrev Ha:List (ℕ×ℕ):=[]
abbrev Qy:=[(53687299250,7),(13315200,4),(ph,8),(57982283190,9),(149796,5),(s3,6),(xd,6),(xv,6),(ro,6),(sq,9),(14380470,9)]
abbrev Qz:=[zq,(xu,11),(gv,11),(uv,9),(ms,9),(gu,12),(lr,9),zr,(mg,7),(ix,10),(oe,11),(vr,9)]
abbrev Ra:=[(um,9),(gz,11),(gm,12),(gu,12),(sv,10),zw,zq,zr,(mb,7),(vs,9),(ik,10),(nz,11)]
abbrev Rb:=[(ra,8),(kx,7),(si,8),(41449687462,10)]
abbrev Rc:=[(jh,11)]
abbrev Rd:=[zq,(ph,8),(nx,8),(ra,8),(jt,11),(xu,11),(gm,12),(sr,7),(pl,8),(pe,10),(58888252854,11),(sw,11),(65447120700,12),(zl,6),(xv,6),(wl,12)]
abbrev Re:=[(ma,9),(ul,10),(oc,10),(ke,9),(sk,9)]
abbrev Rf:=[(ly,8),(ph,8),(oa,8),(we,8),(ja,8),(rn,9),(63250108090,9),zv,(pg,9),(kq,9),(32723558400,9),(pe,9),(13581555,9),(ip,10),(gx,11),(vk,11),zr,(jt,11),(gv,11),(gu,12),(gm,12),(jn,6),(rp,6),(kg,6),(od,6),(sc,6),(pw,6),(nf,6),(pm,5),(56720621620,7),(il,12),(1056698302,12),(tj,10),(vj,10),(sv,10),(vr,9),(vs,9),(40349356069,7),(wl,12)]
lemma b8:(((((((((((X (Y 0x1cd20e24f) vd lu eg ef)&&(X (Y 0x2011c22438077c8849699) mw vd es eg))&&((X (Y 0x3473883c9) 15267323904 mw es es)&&(X (Y 0x44774814b35935a05d39f3600a3) me lv dy ei)))&&((X (Y 0x2811c218510d28e01141911a31d) pt me dv dy)&&(X (Y 0x8007c188420638c) 23622411648 pt ed dv)))&&((X (Y xl) od pt dv dv)&&(X (Y 0x7c1843884) 28353603200 ym ed dv)))&&(((((es.all (fun a=>ed.contains a))&&(X (Y 0x870480c914a80d7ce84f8d069975c462) vt kq ef es))&&((X (Y 0x5014c25c358580d7ce8cf89169975b71d8a1423) ms vt fm ef)&&(h7 ms 10 14 fm)))&&((X (Y 0x2850561d7) 3250 pn dw ea)&&(X (Y 0x58148450540730a38b) mm 3250 dy dw)))&&((X (Y 0x60e010452754156) mi mm dz dy)&&(X (Y 0x60504c651) th mi dv dz))))&&(((((X (Y 0x2402011856d86996dd) kk th dw dv)&&(X (Y 0x7466c86892d8) lh kk dx dw))&&((ej.all (fun a=>dx.contains a))&&(X (Y 0x30148200360540758810970b4595da61b) mz md ej ej)))&&((X (Y 0x8038c21829c2dd) 216372 ut dw dx)&&(X (Y 0x4825c458560874a70b30e450) uq 216372 dx dw)))&&((X (Y 0x10058c4cd50e718) tn kc a3 a3)&&(X (Y 0x5815c24c41548998da7dc) vo tn a3 a3))))&&(((((X (Y 0x2811c42c58937d68d7) ob vo a3 a3)&&(X (Y 0x64770a74b) vn ob a3 a3))&&((X (Y 0x418a7a2) kx sr dw dw)&&(X (Y 0x64060174560664774b35e31f463) jj kx dv dw)))&&((X (Y 0x1981d92dd) mx jj dv dv)&&(X (Y 0x44038130574668760b08d) ji mx dy dv)))&&((X (Y 0x68038574c) ji ji ea dy)&&(X (Y 0x760809905f0a0) zf re dz dw))))&&((((((((X (Y 0x1c034229811941a) ty zf dw dz)&&(X (Y 0x2811c440d) ty ty dv dw))&&((X (Y 0x74144468738a64d650) 637689856 ty ea dv)&&(ej.all (fun a=>ea.contains a))))&&((X (Y 0x3017826057ce6518da) ly ja ej ej)&&(X (Y 0x10058c4cd5d171889e) oa ly ej ej)))&&((X (Y 0x10218c1cd28e1981d941a) pt kc a3 a3)&&(X (Y 0x7807c18c460664774a450) lj pt a3 a3)))&&(((((X (Y 0x50c4cd4913984d951d81e823) sj lj a3 a3)&&(X (Y 0x4c08d14e6526937547d88198da09e15f460) jz tz dv dy))&&((X (Y 0x2011c22851cd20e11169971d21f1e0423) lc jz dw dv)&&(X (Y 0x7c178288464760870a30e4d949a59c) lk lc dx dw)))&&((h7 gv 11 14 ej)&&(X (Y 0x14144d8d981a7dd) lw me dy dy)))&&((X (Y 0x230e7a0) jr lw dy dy)&&(X (Y 0x70a74b) ya pn ea ea))))&&(((((ex.all (fun a=>ea.contains a))&&(X (Y 0x439431645761c) ji oq ek ex))&&((X (Y 0x7c18028c344f75b) wd lu ek ef)&&(ek.all (fun a=>dy.contains a))))&&((X (Y 0x10058c4cd50e5d171889e) oz gr ex ek)&&(h7 oz 10 14 ex)))&&((h7 gr 10 14 ek)&&(X (Y ol) jt gv eo ej))))&&(((((h7 jt 11 14 eo)&&(X (Y 0x30144400714a78d8d0) 35433615393 ty dy dv))&&((et.all (fun a=>dy.contains a))&&(X (Y 0x44038130508d5de51f4a3) oy jr ep et)))&&((X (Y xj) mv mx dv dv)&&(X (Y 0x100718) px th dv dv)))&&((ep.all (fun a=>ea.contains a))&&(ep.all (fun a=>dv.contains a))))))&&((((((((X (Y 0x845161981d921c2dd) 10226151 uo ep ep)&&(h7 s8 10 14 ep))&&((X (Y 0x7807c180218c1cd20e) kg kc a3 a3)&&(X (Y 0x18c1cd20e) si tz dw dy)))&&((X (Y 0x7c178288418830e4d949a59c) pl lc dw dw)&&(X (Y 0x1884d949a7a0) wv re dw dw)))&&((X (Y 0x60848951b) mq kk dz dw)&&(X (Y 0x28859431841a) wr mq dz dz)))&&(((((en.all (fun a=>dz.contains a))&&(en.all (fun a=>dw.contains a)))&&((X (Y 0x70c60e690692714616) uz mm dx dy)&&(X (Y 0x1982dd) so mi dv dv)))&&((X (Y 0x48030550638b58c411) mm so dz dv)&&(X (Y 0x60c70e690594) lq mm dz dz)))&&((X (Y 0x69239631c) 85217280 lq dx dz)&&(X (Y 0x70c58e692) 340869120 mm dx dz))))&&(((((X (Y 0x706588692) lq mq dx dz)&&(X (Y 0x8434738a64d690) vh ty dv dv))&&((X (Y 0x70168240d119) 335626260 vh dx dv)&&(X (Y 0x60168448750a00d090) 85196805 ty dx dv)))&&((X (Y 0x264760870a30e4d949a59c) ld lc dx dw)&&(X (Y 0x3404c264438c4cd50e690692653594716718) je je dz dx)))&&((X (Y oj) ix je dz dz)&&(dz.all (fun a=>a==4032||en.contains a)))))&&((((([4032].all (fun r=>(4032::[]).contains r))&&(X (Y 0x3c03813056c668760b55e51f4a3) mj kx dx dw))&&((X (Y 0x6806c170550654758b38c3cd411) ln mx dx dv)&&(X (Y 0x44f5d575b) lg jk dx dx)))&&((X (Y 0x8430634738a60c64d690) kc pt dv dv)&&(X (Y 0x10028c1cd20e718) tp kc dv dv)))&&((X (Y xj) xv pt dv dv)&&(X (Y 0x7c16421c488770884d6ce250819) s2 lc ei dv)))))&&((((((((X (Y 0x18a61c7a2) jm s2 ei ei)&&(fq.all (fun a=>ei.contains a)))&&((X (Y 0x8528137d46d869925e21f1e0) mw ua fl fk)&&(X (Y 0x7807c180420a60c64d690) kg pt ed dv)))&&((X (Y 0x6066476c825a860) rp kg ed ed)&&(ed.all (fun a=>a==fw||fl.contains a))))&&(([fx,fw,gh].all (fun r=>(fw::[fx,gh]).contains r))&&(ed.all (fun a=>a==gh||es.contains a))))&&((((([fx,gh].all (fun r=>(gh::[fx]).contains r))&&(ed.all (fun a=>a==fx||fq.contains a)))&&(([fx].all (fun r=>(fx::[]).contains r))&&(X (Y 0x760848909951b01e05f0a04e1) ke jm ei ed)))&&((X (Y 0x340642306347608412113714398) lp ke dv ei)&&(X (Y 0x7807c18028c445075c) mt lp ed dv)))&&((fm.all (fun a=>ed.contains a))&&(X (Y 0x68070538c41121829d) ou mi ec dz))))&&(((((X (Y 0x2ca45075c) ot ou ec ec)&&(X (Y 0x2c874e691) ot ot ea ec))&&((X (Y 0x8c07827c52cc18e1d17d88da05d) kx ji a3 a3)&&(X (Y ta) kp kx a3 a3)))&&((X (Y 0x1c02012c52180992dd35e39f463) mv kp a3 a3)&&(X (Y 0x6c16827452473cd) jn mv a3 a3)))&&((X (Y 0x50854958b41171d) ln jn a3 a3)&&(X (Y 0x44f5d575b) lg jk ea eb))))&&(((((X (Y 0x2011c22c580d7ce8d1699) wc jz dw dv)&&(X (Y ui) vy jz dw dv))&&((X (Y ol) pc ko dw dx)&&(eo.all (fun a=>ea.contains a))))&&((eo.all (fun a=>dw.contains a))&&(er.all (fun a=>dx.contains a))))&&((X (Y 0x5d359431845941a01e15f120) nn ua ex fk)&&(X (Y 0x6406846c504c0900d14d2516557) vc nn em ex)))))=true:=by decide +kernel
lemma b3:(((((((((((X (Y 0x1000c47066476ca58c4cd550) se pt dv dv)&&(X (Y 0xc260c64d6ce3da) og kc dv dv))&&((X (Y 0x218830e4d949a59c) sk lc dv dv)&&(X (Y 0x60664770a) ld sk dv dv)))&&((el.all (fun a=>dv.contains a))&&(X (Y xj) xv pt a3 a3)))&&((X (Y 0x28b41171d) la jn a3 a3)&&(X (Y 0x18a50e54f49061c) nj la a3 a3)))&&(((((X (Y 0x3063884495d575b) sc nj a3 a3)&&(X (Y 0x58c50e5d1412718) pw sc a3 a3))&&((X (Y 0x3cd30e4503d12531942d61d70d901a15c05d) vf rt a3 a3)&&(X (Y 0x6806c164370520624728b38c3cd411) ux vf a3 a3)))&&((X (Y 0x1077084090cd6ce099) yk ux a3 a3)&&(X (Y xl) od pt a3 a3)))&&((X (Y 0x1d3214296) tp tn a3 a3)&&(X (Y 0x4c750854958a) yi ks a3 a3))))&&(((((X (Y 0x418a4cd50e54f49061c) lr ks a3 a3)&&(X (Y 0x3063473883c9) yz lr a3 a3))&&((X (Y 0x5d2758) xx lq ea dz)&&(X (Y 0x5576dd) uy xx eb ea)))&&((X (Y 0x6c13c468738a64d650) 234938368 ty eb dv)&&(X (Y 0x4c754958a) se od a3 a3)))&&((eb.all (fun a=>a==63||el.contains a))&&([63,gc,fz,fy].all (fun r=>(63::[gc,fz,fy]).contains r)))))&&(((((eb.all (fun a=>a==gc||ef.contains a))&&([gc,fz,fy].all (fun r=>(gc::[fz,fy]).contains r)))&&((eb.all (fun a=>a==fz||em.contains a))&&([fz,fy].all (fun r=>(fz::[fy]).contains r))))&&((eb.all (fun a=>a==fy||er.contains a))&&([fy].all (fun r=>(fy::[]).contains r))))&&((X (Y 0x7807c18028c388444f5d575b) 59993190400 jb ea eb)&&(ea.all (fun a=>a==4032||eo.contains a)))))&&(((((((([4032,gc,fy,gi,fv].all (fun r=>(4032::[gc,fy,gi,fv]).contains r))&&(ea.all (fun a=>a==gi||fm.contains a)))&&(([gc,fy,gi,fv].all (fun r=>(gi::[gc,fy,fv]).contains r))&&(ea.all (fun a=>a==gc||ek.contains a))))&&(([gc,fy,fv].all (fun r=>(gc::[fy,fv]).contains r))&&(ea.all (fun a=>a==fy||ej.contains a))))&&(([fy,fv].all (fun r=>(fy::[fv]).contains r))&&(fj.all (fun a=>dx.contains a))))&&(((((X (Y wo) ix je ee dx)&&(fp.all (fun a=>ee.contains a)))&&((X (Y 0x7807c18c388444f5d575b) ko oc ed dv)&&(fs.all (fun a=>ed.contains a))))&&((X (Y 0x28870e690) ou ou eh ec)&&(X (Y 0x48458518a18b316417) wr pn eh ea)))&&((fa.all (fun a=>eh.contains a))&&(X (Y 0x2011c228580d7ce89169971d423) 23991510400 jz dw dv))))&&(((((fa.all (fun a=>dw.contains a))&&(X (Y 0x38c80d50e69069289359471671879981e8a0) ix ix eh ee))&&((eh.all (fun a=>a==4032||fa.contains a))&&([4032,fz,fy,gi,fv,fu].all (fun r=>(4032::[fz,fy,gi,fv,fu]).contains r))))&&((eh.all (fun a=>a==gi||fs.contains a))&&([fz,fy,gi,fv,fu].all (fun r=>(gi::[fz,fy,fv,fu]).contains r))))&&((eh.all (fun a=>a==fz||fp.contains a))&&([fz,fy,fv,fu].all (fun r=>(fz::[fy,fv,fu]).contains r)))))&&(((((eh.all (fun a=>a==fy||fj.contains a))&&([fy,fv,fu].all (fun r=>(fy::[fv,fu]).contains r)))&&((X (Y 0x1e05f0a0) ke si dw dw)&&(X (Y 0x2065184d949a09e05f020) zl kg a3 a3)))&&((X (Y 0x306347388) 1863687 zl a3 a3)&&(X (Y 0x10260c64d70e41a) yv kc a3 a3)))&&((X (Y 0x6404c234470c58e692) yq sf a3 a3)&&(a3.all (fun a=>a==4032||dw.contains a))))))&&((((((((X (Y oj) kf jl a3 a3)&&(X (Y 0x7c18028c38844c75085c958a44f75b) ms ks a3 a3))&&((X (Y 0x2c67588de) lv kg a3 a3)&&(X (Y 0x43473c930a61c) og od a3 a3)))&&((X (Y 0x18c1cd20e) ts kc a3 a3)&&(X (Y 0x10028658c4cd50e54f490718) tj tk a3 a3)))&&((X (Y 0x4c07c16423431c45868877084095d28d37544552d675881939b) vj tj a3 a3)&&(X (Y 0x18a4cd50e4905d131661c7a2) sv vj a3 a3)))&&(((((X (Y 0x7807c18c42ca450) sy pt a3 a3)&&(X (Y 0x38c4115184d959d81e8a3) s3 lj a3 a3))&&((X (Y 0x14c08d0117586995de51f4a3) mg lj a3 a3)&&(X (Y 0xc03d23944576d8) ky mg a3 a3)))&&((X (Y 0x68264374534f05b) me ky a3 a3)&&(X (Y 0x14144d8d981a7dd) lw me a3 a3)))&&((X (Y 0x2011c22c580d7ce8d1) ro lw a3 a3)&&(X (Y 0x3403013c34044d2) rh rh dy dv))))&&(((((X (Y 0x7807c18c388444f5d5) vm rh dy dy)&&(X (Y 0x18b4977a3) s5 ob a3 a3))&&((X (Y 0x20a516822) wf ob a3 a3)&&(X (Y 0x58c50e490) mm mm ee dy)))&&((X (Y 0x7807c18c388444f5d51981d92db29c) pc oc ed dv)&&(X (Y 0x30638844975b8e1) wh pm a3 a3)))&&((X (Y 0x38c41151849a59d81e8a3) 22554169344 wh a3 a3)&&([4032,gc,fz,gi].all (fun r=>(4032::[gc,fz,gi]).contains r)))))&&(((((a3.all (fun a=>a==gi||ed.contains a))&&([gc,fz,gi].all (fun r=>(gi::[gc,fz]).contains r)))&&((a3.all (fun a=>a==fz||ee.contains a))&&([gc,fz].all (fun r=>(fz::[gc]).contains r))))&&((a3.all (fun a=>a==gc||dy.contains a))&&([gc].all (fun r=>(gc::[]).contains r))))&&((X (Y 0x692614716) lq lq ec dz)&&(X (Y 0x301185447) mx mx dz dv)))))&&((((((((X (Y ta) jj mx dz dz)&&(X (Y 0x6806c170538c3cd41121825929d) la jj ec dz))&&((X (Y 0x3883c930a50e54f49061c) mj la ec ec)&&(X (Y 0x50854958a) ln la ec ec)))&&((X (Y 0x44f5d575b) lg jk ec ec)&&(X (Y 0x206692614) mq mq ec dz)))&&((X (Y 0x6806c174538c3cd2182592dd) jn jj dx dv)&&(X (Y 0x28670840958b58c74e44f5d171875b51d) 886263040 te ec dx)))&&(((((X (Y 0x60848930b74e5cf51b) ny te ec dx)&&(X (Y 0x6407c14c234470c88d58e79949a) lk lp ei dv))&&((X (Y 0x60848930a2cc74e5cf45051b75c) ny sd a3 a3)&&(X (Y 0x70c88d58e692813799) ix ix dx dz)))&&((X (Y 0x60c64d70e69059401e05f1200a2) je ix dy dx)&&(X (Y oj) ix je dy dy)))&&((X (Y 0x780802884) wm sf a3 a3)&&(X (Y oj) ix je a3 a3))))&&(((((X (Y 0x60848951b1de6604e1) 119275968 pm a3 a3)&&(X (Y 0x2062472c80920d31543983d945a) 183084 119275968 a3 a3))&&((X (Y 0x4824c358560864970b30e34f411) yu 183084 a3 a3)&&(X (Y 0x7807c1884) 20401173696 pt a3 a3)))&&((X (Y 0x4cd50e4905d131661c7a2) pf ms a3 a3)&&([4032,gc,fz,fy,gi,fv,fx,fw,ga,fu].all (fun r=>(gc::[4032,fz,fy,gi,fv,fx,fw,ga,fu]).contains r))))&&(([4032,fz,fy,gi,fv,fx,fw,ga,fu].all (fun r=>(gi::[4032,fz,fy,fv,fx,fw,ga,fu]).contains r))&&([4032,fz,fy,fv,fx,fw,ga,fu].all (fun r=>(4032::[fz,fy,fv,fx,fw,ga,fu]).contains r)))))&&((((([fz,fy,fv,fx,fw,ga,fu].all (fun r=>(fz::[fy,fv,fx,fw,ga,fu]).contains r))&&(a3.all (fun a=>a==fy||dx.contains a)))&&(([fy,fv,fx,fw,ga,fu].all (fun r=>(fy::[fv,fx,fw,ga,fu]).contains r))&&(a3.all (fun a=>a==fx||ei.contains a))))&&(([fv,fx,fw,ga,fu].all (fun r=>(fx::[fv,fw,ga,fu]).contains r))&&(a3.all (fun a=>a==fw||ec.contains a))))&&(([fv,fw,ga,fu].all (fun r=>(fw::[fv,ga,fu]).contains r))&&(a3.all (fun a=>a==ga||eh.contains a))))))=true:=by decide +kernel
lemma a6:((((((((((([fv,ga,fu].all (fun r=>(ga::[fv,fu]).contains r))&&(a3.all (fun a=>a==fu||ea.contains a)))&&(([fv,fu].all (fun r=>(fu::[fv]).contains r))&&(a3.all (fun a=>a==fv||dz.contains a))))&&(([fv].all (fun r=>(fv::[]).contains r))&&(X (Y 0x7466876c81580990da45e39f3e0) ky kg dy ed)))&&((X (Y 0x44038538c0912d821d) 149796 mi dy dv)&&(ek.all (fun a=>ea.contains a))))&&(((((X (Y 0x10240370570844974b04e34f65101a31b61d) xy ng ew ek)&&(ev.all (fun a=>dx.contains a)))&&((ev.all (fun a=>dz.contains a))&&(X (Y 0x701644745) px px dx dv)))&&((dx.all (fun a=>a==fv||ev.contains a))&&([fv,fx,fu].all (fun r=>(fv::[fx,fu]).contains r))))&&((dx.all (fun a=>a==fx||ew.contains a))&&([fx,fu].all (fun r=>(fx::[fu]).contains r)))))&&(((((dx.all (fun a=>a==fu||ej.contains a))&&([fu].all (fun r=>(fu::[]).contains r)))&&((X (Y rg) gy ib ea dx)&&(X (Y 0xc26476c868974b) md md eo ej)))&&((X (Y 0x6c168264324d20e1cf) vd lu fg ef)&&(dv.all (fun a=>a==fu||ep.contains a))))&&((X (Y rg) gy ib ec dv)&&(fd.all (fun a=>ec.contains a)))))&&(((((X (Y 0x8420a) 2470 3250 dw dw)&&(X (Y 0x2c6758) lh kk dw dw))&&((X (Y 0x2470d909a6df0a0) ze re dw dw)&&(dw.all (fun a=>a==fw||fd.contains a))))&&(([fx,fw,gh,fu].all (fun r=>(fw::[fx,gh,fu]).contains r))&&(dw.all (fun a=>a==gh||eg.contains a))))&&(([fx,gh,fu].all (fun r=>(gh::[fx,fu]).contains r))&&(dw.all (fun a=>a==fx||fg.contains a)))))&&((((((((dw.all (fun a=>a==fu||eo.contains a))&&(X (Y 0x3010024836054476085c974b30e4cf65141911a59b71d) ib gy ea dw))&&((X (Y 0x7807c18c280360c64d74e68f45a75b) mt va eu ef)&&(X (Y 0x64774868960a35945a39b31c8e08e17a2) mt s2 ei ei)))&&((ew.all (fun a=>ei.contains a))&&(X (Y 0x44014174538c08d69139869939d09e39f6a3) ja ly ev ej)))&&((X (Y 0x218830e) mx mv a3 a3)&&(X (Y ta) jj mx a3 a3)))&&(((((X (Y ta) kp kx dx dw)&&([fv,fx,fw,fu].all (fun r=>(fv::[fx,fw,fu]).contains r)))&&(([fx,fw,fu].all (fun r=>(fx::[fw,fu]).contains r))&&(dx.all (fun a=>a==fw||eu.contains a))))&&(([fw,fu].all (fun r=>(fw::[fu]).contains r))&&(X (Y 0x10058188270558c4cd7ce6517185d98da89e51f) oz gr ea dx)))&&((X (Y 0x435339431645761c7a2) gr oz ea ea)&&(X (Y 0x4cd50e54f5d1) 783813550 gy ea ea))))&&(((((X (Y 0x3017821857ce1d11981d98da2dd) wj ja a3 a3)&&(X (Y 0x10070664774b58c4cd5d189e) oa wj a3 a3))&&((X (Y 0x843533964571d921c2dd822) ph oa a3 a3)&&(X (Y 0x4cd50e5d1) we ph a3 a3)))&&((X (Y 0x68038108474644714a70c40d090) mb pt ec dv)&&(X (Y 0x5c24845052c818a50e0105d15da31c51d) tc nx ea ec)))&&((X (Y 0x8420a516) 9439524 pn ea ea)&&(X (Y 0x38180450544d50e8d05d15d37d631f0207a24a3) 41886314535 sq ea dy))))&&(((((X (Y 0x68050138574c5cd499) mf ja a3 a3)&&(X (Y 0x44034230504e8d27d47972d81da19d4e0) 37590284515 sx ea dz))&&((X (Y 0x10028658c4cd50e5d141289e) nz oe ea ea)&&(X (Y 0x3c24443856d475669725a2dc21d) jn oq eu ex)))&&((X (Y 0x6c16823cd0d9) 201375756 vh dx dv)&&(X (Y 0xc43d06dc) 688033833 ut dx dx)))&&((X (Y 0x6806c160521825919d) kk th dx dv)&&(X (Y 0x60830b74e) 620908544 ot dx ec)))))&&((((((((X (Y 0x6cc60e6903d26d4616) 218157056 mm dx dy)&&([fw,gh,fu].all (fun r=>(fu::[fw,gh]).contains r)))&&((dx.all (fun a=>a==gh||er.contains a))&&([fw,gh].all (fun r=>(gh::[fw]).contains r))))&&(([fw].all (fun r=>(fw::[]).contains r))&&(X (Y 0x2403c26c530860b691) iz iz ea dx)))&&((X (Y 0x10028658c50e54f4905d1718) 1039404925 uc ea ea)&&(X (Y 0x418a4cd50e49061c) ke lc dv dv)))&&(((((X (Y 0x8038c5184d949a59c) pu lp dv dv)&&(X (Y 0x10260c64d70e690594) yr pu dv dv))&&((X (Y oj) kf jl ed dv)&&(h7 kf 11 14 fs)))&&((X (Y wo) 25082032128 pu ed dv)&&(X (Y oj) 24702185472 pu ed dv)))&&((X (Y 0x7807c188460664770a) lk sk ed dv)&&(X (Y 0x8003816847cc6508d2453154756) jz pu ec dv))))&&(((((X (Y 0x74144268d71f420123) um jz dy ec)&&(X (Y 0x3403814423c438c44d14e0d06526937546d6) 771940398 pu dy dv))&&((X (Y 0x5014c24835c458580d7ce78f8d089101569961b75c) 59992965175 xg ed dy)&&(fo.all (fun a=>ed.contains a))))&&((fo.all (fun a=>dz.contains a))&&(X (Y 0x48058541171d) tr mi dz dz)))&&((X (Y 0x5814825c340d30e44f11901a15b) nn lu ek ef)&&(X (Y 0x5814824c340d30e40f11901a59b) 5058579 lu fh ef))))&&(((((X (Y 0x71481094995da59b31f460421) nn mw ff es)&&(X (Y 0x30144400714a48d5d0) 8785953 ty dy dv))&&((dy.all (fun a=>a==ga||ff.contains a))&&([fv,fx,ga,fu].all (fun r=>(ga::[fv,fx,fu]).contains r))))&&((dy.all (fun a=>a==fv||et.contains a))&&(dy.all (fun a=>a==fx||fh.contains a))))&&((dy.all (fun a=>a==fu||ek.contains a))&&(X (Y 0x10058c4cd4905d189e) ik ik ee dy)))))&&((((((((X (Y 0x800c420c1cd18e2506926536146d6) 251659215 pu dv dv)&&(X (Y 0x5c05014c24831464c75085c98d28137d479575869975b) pg lr ee dv))&&((X (Y 0x4404043055d2) nn nn fc ex)&&(X (Y 0x68050138574c5cd499) mf ja et ej)))&&((X (Y 0x5815c248310d14e00f41945a31b) nn lu ey ef)&&(X (Y 0x1413064473885d3) oy zl a3 a3)))&&((dz.all (fun a=>a==fy||ev.contains a))&&([63,gc,fz,fy].all (fun r=>(fy::[63,gc,fz]).contains r))))&&(((((dz.all (fun a=>a==63||ey.contains a))&&([63,gc,fz].all (fun r=>(63::[gc,fz]).contains r)))&&((dz.all (fun a=>a==gc||et.contains a))&&([gc,fz].all (fun r=>(gc::[fz]).contains r))))&&((dz.all (fun a=>a==fz||fc.contains a))&&([fz].all (fun r=>(fz::[]).contains r))))&&((fc.all (fun a=>ee.contains a))&&(fc.all (fun a=>dz.contains a)))))&&(((((X (Y 0x30600760841211371439809935e05f0a0) lp si dz dw)&&(X (Y 0x8014138c44d5185d949a) oy kc dv dv))&&((X (Y 0x4cd50e5d1) uw me a3 a3)&&(X (Y 0x8430634738a60c64d690516) rc sk dv dv)))&&((X (Y 0x6407c13427c560c78d60e6516928136147977588d98da7dd) gr js ei dv)&&(fb.all (fun a=>ei.contains a))))&&((ez.all (fun a=>ec.contains a))&&(X (Y 0x440381342305758699) ja ja ey ek))))&&(((((dv.all (fun a=>a==fv||ey.contains a))&&(dv.all (fun a=>a==fw||ez.contains a)))&&(([fx,fw,fu].all (fun r=>(fw::[fx,fu]).contains r))&&(dv.all (fun a=>a==fx||fb.contains a))))&&((X (Y 0x3017826057ce6518da) gr gr dz dv)&&(et.all (fun a=>dz.contains a))))&&((X (Y uh) js gr dx dx)&&(X (Y s9) js js dz dx)))))=true:=by decide +kernel
lemma b9:(((((((((((ey.all (fun a=>dv.contains a))&&(ey.all (fun a=>dz.contains a)))&&((X (Y 0x6826437451c934f05b) yg ng fb er)&&(X (Y 0x8020681e) wg kx a3 a3)))&&(([fx,fw].all (fun r=>(fw::[fx]).contains r))&&(X (Y 0x30100260544760874b30e65141911a71d31f020123) 922972215 jy dz dv)))&&((X (Y 0x6c1682643745247) md md ep ej)&&(X (Y 0x44034238538c04e3512d81da21d) mv ji ez ek)))&&(((((X (Y 0x3813423c3699) lu lu el ef)&&(dv.all (fun a=>a==gh||el.contains a)))&&(([fx,fw,gh,fu].all (fun r=>(gh::[fx,fw,fu]).contains r))&&(X (Y 0x5811024037055c770844974b4cd58e4cf65149901a31b61d) ib gy eh dv)))&&((X (Y 0x10058c4cd4905d1718) ib ib dz eh)&&(X (Y 0x3404c47c5490791897) ik ik dz dy)))&&((X (Y 0x3427c500d30e7917a0) jr lw dz dy)&&(X (Y 0x64770a60b4977a3) s4 ob a3 a3))))&&(((((X (Y 0x3017843477ca44d8d0) wk ty dz dv)&&(X (Y 0x10058c50e5d1412718) xw mf a3 a3))&&((X (Y 0x50e54f5d1) rx ky a3 a3)&&(X (Y 0xcd6ce5503d11137145570996dd) yj rt a3 a3)))&&((X (Y 0x3424034443057ce88f8d079105479531601765a71b75c61d) jq ud a3 a3)&&(X (Y 0x10058c4cd4905d171889e) pb jq a3 a3)))&&(([63,gc,fz,fy,gi].all (fun r=>(63::[gc,fz,fy,gi]).contains r))&&([gc,fz,fy,gi].all (fun r=>(gc::[fz,fy,gi]).contains r)))))&&((((([fz,fy,gi].all (fun r=>(fz::[fy,gi]).contains r))&&([fy,gi].all (fun r=>(fy::[gi]).contains r)))&&((dz.all (fun a=>a==gi||fo.contains a))&&([gi].all (fun r=>(gi::[]).contains r))))&&((X (Y 0x10058c4cd50e4905d171889e) ic ic eh dz)&&(h7 ic 12 14 fj)))&&((fj.all (fun a=>eh.contains a))&&(h7 ic 12 14 fp))))&&((((((((fp.all (fun a=>eh.contains a))&&(h7 ic 12 14 ff))&&((ff.all (fun a=>eh.contains a))&&(X (Y 0x1884d949a05f020) 786627 re dw dw)))&&((X (Y 0x1982dd) so mi dz dz)&&(X (Y 0x4404043055d22d829c19d) ug mz en ej)))&&((X (Y 0x41171d8a3) pk lj a3 a3)&&(X (Y ol) rj jq dz dz)))&&(((((X (Y 0x10028658c4cd4905d189e) jt jt fa en)&&(h7 jt 11 14 fa))&&((h7 jl 11 14 fr)&&(fr.all (fun a=>dv.contains a))))&&((h7 ic 12 14 eh)&&(X (Y 0x2011c22432c580d7ce84f8d1699) pd pd es ef)))&&((h7 pd 11 14 es)&&(eg.all (fun a=>dw.contains a)))))&&(((((X (Y 0x68050108320560648768960b6cc54d08f6917585d921b) nd tf eb dy)&&(X (Y 0x1002864123943d5457718) my nd eb eb))&&((X (Y xj) ve vf a3 a3)&&(X (Y 0x2406c52c674b20c691) lh so eb dv)))&&((X (Y 0x2c61485c929811a59b5de0e0561) 14683704 pm a3 a3)&&(X (Y 0x1414435c42c55c740958a58b09939b51c21d) 13847860 uk a3 a3)))&&((X (Y 0x6423431c40457484492ca04b6ce4503517143550561d7) xp 15978300 a3 a3)&&([63,4032,gc,fy].all (fun r=>(fy::[63,4032,gc]).contains r)))))&&((((([63,4032,gc].all (fun r=>(63::[4032,gc]).contains r))&&([4032,gc].all (fun r=>(gc::[4032]).contains r)))&&((eb.all (fun a=>a==4032||eg.contains a))&&(X (Y 0x10028658c4cd50e54f4905d1718) ub xf eb eb)))&&((X (Y uh) js gr dy dv)&&(X (Y s9) js js ea dy)))&&((X (Y 0x1981d92dd) mx jj eo ej)&&(X (Y 0x8038c2181d92dd) mv jj eo ej)))))&&((((((((X (Y 0x30800960b08f69115b) tg te ea dx)&&(X (Y 0x68420574a04e6501d101a61c19d) rz nx ea dw))&&(([4032,gc,fy].all (fun r=>(gc::[4032,fy]).contains r))&&([4032,fy].all (fun r=>(fy::[4032]).contains r))))&&((X (Y 0x306347388) rc ke ei ei)&&(X (Y 0x10340f71b) mb ky a3 a3)))&&((X (Y 0x5016842055c774a4cd50e6505d149901a61c19d) 664537575 ul ec dv)&&(X (Y s9) js js ec dv)))&&((((([4032,fx,fw,fu].all (fun r=>(4032::[fx,fw,fu]).contains r))&&(X (Y 0x418a) 2275 3250 dw dw))&&((X (Y 0x418a50e4905d161c) ra nx dw dw)&&(X (Y 0x4805c25052c831845a39d) tc ra dw dw)))&&((X (Y 0x2c860c74e691012154097) tg ny a3 a3)&&(X (Y 0x44cd50e4905d161c) uv um ee dy)))&&((X (Y 0x8300464768960a74b21b19c) rz uk a3 a3)&&(X (Y 0x6828036847488c914a60e78f01065a7db05c) vw yk a3 a3))))&&(((((X (Y 0x5c01414422c550644738838b59811941a29d4de39f360463) 14380470 rn a3 a3)&&(X (Y 0x418a4cd50e4905d1316) s8 14380470 a3 a3))&&((a3.all (fun a=>a==63||dv.contains a))&&([63,4032,gc,fz,fy,fv,fx,fw,fu].all (fun r=>(63::[4032,gc,fz,fy,fv,fx,fw,fu]).contains r))))&&(([4032,gc,fz,fy,fv,fx,fw,fu].all (fun r=>(fy::[4032,gc,fz,fv,fx,fw,fu]).contains r))&&([4032,gc,fz,fv,fx,fw,fu].all (fun r=>(fz::[4032,gc,fv,fx,fw,fu]).contains r))))&&(([4032,gc,fv,fx,fw,fu].all (fun r=>(4032::[gc,fv,fx,fw,fu]).contains r))&&([gc,fv,fx,fw,fu].all (fun r=>(gc::[fv,fx,fw,fu]).contains r)))))&&(((((X (Y 0x8008420620a50c54f4905d1) np rq eg eg)&&([gh].all (fun r=>(gh::[]).contains r)))&&((X (Y 0x2ca45075c) jn la ec ec)&&(X (Y 0x18a50e54f49061c) nj la ec ec)))&&((X (Y 0x1812432c500731f3e1463) vg vv eg el)&&(eg.all (fun a=>eb.contains a))))&&(([fv,fw,gh,fu].all (fun r=>(gh::[fv,fw,fu]).contains r))&&([fv,fw,fu].all (fun r=>(fw::[fv,fu]).contains r))))))&&((((((((dw.all (fun a=>a==fv||en.contains a))&&([fv,fu].all (fun r=>(fv::[fu]).contains r)))&&((dy.all (fun a=>a==gh||ef.contains a))&&([4032,gh].all (fun r=>(gh::[4032]).contains r))))&&((X (Y 0x4403813c430508d0d07586996dc5de51f5624a3) 766955565 jq a3 a3)&&([63,4032,gc,fz,fy].all (fun r=>(fz::[63,4032,gc,fy]).contains r))))&&(([63,4032,gc,fy].all (fun r=>(63::[4032,gc,fy]).contains r))&&(a3.all (fun a=>a==gh||eb.contains a))))&&((((([4032,gc,fy,gh].all (fun r=>(gh::[4032,gc,fy]).contains r))&&([4032,gc,fy].all (fun r=>(fy::[4032,gc]).contains r)))&&((X (Y 0x48054358528b41171d) rb nh dx dx)&&(X (Y 0x2862ca58c54f5d01120d515671875c) pv rb dx dx)))&&((X (Y 0x10028658c4cd54f5d1718) 988286650 tf ee dy)&&(X (Y 0x10028658c5d1) pn so dv dv)))&&((X (Y 0x14144d5d3) uf rh dv dv)&&(X (Y 0x4805435c45852ca450) jd jd ee dv))))&&(((((X (Y 0x4cd54f5d1) 715655850 ry ee dy)&&(X (Y 0x50108320548700918b54d08f0115d921b19d) np ry eb dy))&&((X (Y 0x4004423c33852862c81123943d5457) vb np eb eb)&&(X (Y 0x4825435c45851882ca30e450) lf vb eb eb)))&&((X (Y 0x4805815435c440d4505d3156) uf rh ee dv)&&(X (Y 0x102288594) s7 np eb eb)))&&((em.all (fun a=>ee.contains a))&&(em.all (fun a=>eb.contains a)))))&&(((((X (Y 0x4403c34043052c65d2) jd jd dy dv)&&(X (Y 0x218830e) rq vb eb eb))&&((ef.all (fun a=>dy.contains a))&&(ef.all (fun a=>eb.contains a))))&&((X (Y 0x4805435c45852ca450) lf rq eg eg)&&(X (Y 0x10028658c54f4905d1) s7 rq eg eg)))&&((X (Y 0x10028658c4cd54f5d1) 15208122 vf a3 a3)&&(X (Y 0x418a61c) 184550091 od a3 a3)))))=true:=by decide +kernel
lemma d0:(((((((((((X (Y 0x10028658c4cd54f4905d1718) 1005326075 uj eb eb)&&(X (Y 0x418a3d531645761c) nh pv a3 a3))&&((X (Y 0x48054358528b41171d) rb nh a3 a3)&&([63,4032,gc,fz,fy].all (fun r=>(4032::[63,gc,fz,fy]).contains r))))&&((X (Y 0x14144d5d3) ma pu dv dv)&&(el.all (fun a=>eb.contains a))))&&((X (Y 0x10028658c50e54f5d1718) xi iz dx dx)&&(er.all (fun a=>eb.contains a))))&&(((((X (Y 0x18a50e54f4905d131661c) jx jw em ef)&&(X (Y zj) jw jx dw dw))&&((X (Y 0x3063883c9) mj nj a3 a3)&&(X (Y 0x28658c50e54f490718) 494143296 sd a3 a3)))&&((X (Y 0x218830e) vg 183084 a3 a3)&&(X (Y 0x48054358528b411) zk vg a3 a3)))&&((X (Y 0x21419625761c6dd) kk xx eb ea)&&([4032,gc,fz,fy].all (fun r=>(4032::[gc,fz,fy]).contains r)))))&&(((((X (Y 0x14144d5d3) s6 sh ef ef)&&(X (Y 0x8014138c44d5185d949a59c) ma lp ec dz))&&((X (Y 0x4c01c234404558c28e3511944d755e2603e20e3) wq vl dw ec)&&([4032,gh].all (fun r=>(4032::[gh]).contains r))))&&((X (Y 0x4c064234458c70e614) je je eh dy)&&(eh.all (fun a=>a==63||fr.contains a))))&&(([63,4032,fy,fv,fw,gh].all (fun r=>(63::[4032,fy,fv,fw,gh]).contains r))&&([4032,fy,fv,fw,gh].all (fun r=>(4032::[fy,fv,fw,gh]).contains r)))))&&((((([fy,fv,fw,gh].all (fun r=>(fy::[fv,fw,gh]).contains r))&&(X (Y 0x6404c234470c58e49a) ld lp ei dv))&&((X (Y 0x20638c69265361471609e05f020122) jl kf ee dx)&&([63,4032,gc,fz,fy,fv,fx,fw,gh,ga].all (fun r=>(fy::[63,4032,gc,fz,fv,fx,fw,gh,ga]).contains r))))&&(([63,4032,gc,fz,fv,fx,fw,gh,ga].all (fun r=>(63::[4032,gc,fz,fv,fx,fw,gh,ga]).contains r))&&([4032,gc,fz,fv,fx,fw,gh,ga].all (fun r=>(4032::[gc,fz,fv,fx,fw,gh,ga]).contains r))))&&(([gc,fz,fv,fx,fw,gh,ga].all (fun r=>(gc::[fz,fv,fx,fw,gh,ga]).contains r))&&([fz,fv,fx,fw,gh,ga].all (fun r=>(fz::[fv,fx,fw,gh,ga]).contains r)))))&&(((((((([fv,fx,fw,gh,ga].all (fun r=>(fx::[fv,fw,gh,ga]).contains r))&&([fv,fw,gh,ga].all (fun r=>(ga::[fv,fw,gh]).contains r)))&&(([fv,fw,gh].all (fun r=>(fw::[fv,gh]).contains r))&&([fv,gh].all (fun r=>(fv::[gh]).contains r))))&&((X (Y 0x8020650c4cd54f5d1) xe vf a3 a3)&&(X (Y 0x50e54f5d1) nf jn a3 a3)))&&((X (Y 0x68050174c5cd14e499) mg kc ec dv)&&(fe.all (fun a=>ec.contains a))))&&(((((X (Y 0x4401415c438608750a44d4905d3) ma sk ea dv)&&(X (Y 0x70168274540d119) mb me dy dy))&&(([fv,fw,ga,fu].all (fun r=>(fu::[fv,fw,ga]).contains r))&&([fv,fw,ga].all (fun r=>(fv::[fw,ga]).contains r))))&&((dy.all (fun a=>a==fw||fe.contains a))&&([fw,ga].all (fun r=>(fw::[ga]).contains r))))&&(([ga].all (fun r=>(ga::[]).contains r))&&(X (Y 0x10058c50e4905d1718) gq gq ee dy))))&&(((((X (Y 0x44240338510f5da59b51d) xd ky a3 a3)&&([63,gc,fz,fy,fv,fw,fu].all (fun r=>(fu::[63,gc,fz,fy,fv,fw]).contains r)))&&(([63,gc,fz,fy,fv,fw].all (fun r=>(fw::[63,gc,fz,fy,fv]).contains r))&&([63,gc,fz,fy,fv].all (fun r=>(fv::[63,gc,fz,fy]).contains r))))&&(([63,gc,fz,fy].all (fun r=>(fz::[63,gc,fy]).contains r))&&([63,gc,fy].all (fun r=>(fy::[63,gc]).contains r))))&&(([63,gc].all (fun r=>(63::[gc]).contains r))&&(X (Y 0x19829c2dd) ug mz dw dx))))&&(((((X (Y 0x38c41151849a59d09e020123) 5591061 wh a3 a3)&&([63,4032,gc,fz,fv,fw,gh,ga].all (fun r=>(gh::[63,4032,gc,fz,fv,fw,ga]).contains r)))&&(([63,4032,gc,fz,fv,fw,ga].all (fun r=>(ga::[63,4032,gc,fz,fv,fw]).contains r))&&([63,4032,gc,fz,fv,fw].all (fun r=>(fv::[63,4032,gc,fz,fw]).contains r))))&&(([63,4032,gc,fz,fw].all (fun r=>(gc::[63,4032,fz,fw]).contains r))&&([63,4032,fz,fw].all (fun r=>(fw::[63,4032,fz]).contains r))))&&(([63,4032,fz].all (fun r=>(63::[4032,fz]).contains r))&&([4032,fz].all (fun r=>(4032::[fz]).contains r))))))&&(((((((([63,4032,gc,fy].all (fun r=>(4032::[63,gc,fy]).contains r))&&([63,gc,fy].all (fun r=>(gc::[63,fy]).contains r)))&&(([63,fy].all (fun r=>(fy::[63]).contains r))&&([63].all (fun r=>(63::[]).contains r))))&&((h7 ii 13 14 er)&&(h7 ii 13 14 em)))&&((h7 ii 13 14 ef)&&(h7 ii 13 14 eg)))&&(((((h7 ii 13 14 el)&&(h7 ii 13 14 eb))&&((h7 kf 11 14 fl)&&(fl.all (fun a=>ed.contains a))))&&((X (Y 0x442404385754716697) pw oq eu ex)&&(X (Y 0x5425c45056d475669725a2dc21d) nf oq eu ex)))&&((eu.all (fun a=>dx.contains a))&&(h7 jw 10 14 eu))))&&(((((X (Y zj) jw jx ec ec)&&(X (Y 0x4403c238574c6ce691) 738377728 151589 ec ea))&&((X (Y 0x28658c4cd50e54f4905d1718) ox ox ft fe)&&(h7 ox 12 14 ft)))&&((h7 ox 12 14 fe)&&(X (Y 0x2ca50e54f5d075c) nf la ec ec)))&&((fd.all (fun a=>dw.contains a))&&(h7 ij 11 14 fd))))&&(((((h7 jl 11 14 ez)&&(ez.all (fun a=>dv.contains a)))&&((X (Y 0x4cd50e5d1) vz jz ec ec)&&(X (Y 0x8008450c4cd4905d12181d919c2dd81e822) vx jq ec dz)))&&((h7 kf 11 14 fq)&&(fq.all (fun a=>ed.contains a))))&&((X (Y 0x7828c47c561475665701a7dc05d) kp oq ew ex)&&(X (Y 0x8828c47c57147566578da7dc05d) rk oq ew ex)))))&&((((((((X (Y 0x6407c134260c78d60e71889941a) pk kc ei dv)&&(h7 jq 10 14 ew))&&((X (Y 0x78760848918a84d6ce54f49081951b61c4e17a2) 16361718720 kq fk es)&&(h7 16361718720 10 14 fk)))&&((X (Y 0x88770840984d6ce819) kq kq fh es)&&(h7 kq 10 14 fh)))&&((X (Y ol) rj jq fg ew)&&(h7 rj 10 14 fg)))&&(((((h7 jl 11 14 fb)&&(fb.all (fun a=>dv.contains a)))&&((X (Y 0x10260664770874b5948a0) pb vx eh ec)&&(X (Y ta) ly wj a3 a3)))&&((X (Y 0x230e7a0) jr lw a3 a3)&&(X (Y 0x10071889e) rk kp a3 a3)))&&((X (Y 0x70164474559f4e25e3) 851968050 rk a3 a3)&&(X (Y 0x6c16426837456876c864974b84d7ce80f8d1) pe gy a3 a3))))&&(((((X (Y 0x1414425c374500730848960b11941a59b71d71f3604e1123) ib pe a3 a3)&&([63,gc,fz,fy,gi,fv,fx,ga,fu].all (fun r=>(fy::[63,gc,fz,gi,fv,fx,ga,fu]).contains r)))&&(([63,gc,fz,gi,fv,fx,ga,fu].all (fun r=>(63::[gc,fz,gi,fv,fx,ga,fu]).contains r))&&([gc,fz,gi,fv,fx,ga,fu].all (fun r=>(gc::[fz,gi,fv,fx,ga,fu]).contains r))))&&(([fz,gi,fv,fx,ga,fu].all (fun r=>(fu::[fz,gi,fv,fx,ga]).contains r))&&([fz,gi,fv,fx,ga].all (fun r=>(gi::[fz,fv,fx,ga]).contains r))))&&(([fz,fv,fx,ga].all (fun r=>(fz::[fv,fx,ga]).contains r))&&([fv,fx,ga].all (fun r=>(fv::[fx,ga]).contains r)))))&&((((([fx,ga].all (fun r=>(ga::[fx]).contains r))&&(X (Y ol) jt gv a3 a3))&&((h7 kf 11 14 fo)&&(h7 ic 12 14 ev)))&&((h7 ic 12 14 fc)&&(h7 ic 12 14 et)))&&((h7 jt 11 14 en)&&(h7 jl 11 14 ey)))))=true:=by decide +kernel
lemma j7:(((((((h7 ic 12 14 dz)&&((h7 kf 11 14 ed)&&(X (Y 0x60c64d69139d823) 7633661952 lj a3 a3)))&&((X (Y 0x14c08d04e0118d28137d4797758699) pg pf a3 a3)&&([63,gc,fz,fy,gi,fv,fx,fw,fu].all (fun r=>(fy::[63,gc,fz,gi,fv,fx,fw,fu]).contains r))))&&(([63,gc,fz,gi,fv,fx,fw,fu].all (fun r=>(63::[gc,fz,gi,fv,fx,fw,fu]).contains r))&&([gc,fz,gi,fv,fx,fw,fu].all (fun r=>(gc::[fz,gi,fv,fx,fw,fu]).contains r))))&&((((([fz,gi,fv,fx,fw,fu].all (fun r=>(gi::[fz,fv,fx,fw,fu]).contains r))&&([fz,fv,fx,fw,fu].all (fun r=>(fz::[fv,fx,fw,fu]).contains r)))&&((X (Y 0x10058c4cd50e5d141271889e) vk gx a3 a3)&&(X (Y 0x10028658c4cd50e5d1412718) xu gz a3 a3)))&&((X (Y 0x74668760815809901a5de51f4a0) mg kg ee ed)&&(X (Y 0x40d28e1108918932d41568d71191da05c7dd) 53687299250 rt a3 a3)))&&((X (Y 0x1d929c2dd) 13315200 xz a3 a3)&&(X (Y 0x8038c2181d929c2dd81e) 57982283190 jq a3 a3))))&&(((((X (Y 0x418a4cd50e4905d13167a2) oe nz ee dy)&&(X (Y 0x7c18028438c42ca4cd50e54f5d075c) vr ks a3 a3))&&((X (Y 0x7c1802843884) kq ks a3 a3)&&(X (Y 0x2ca45075c8e2) vs kq a3 a3)))&&((X (Y 0x1c07c16447c520c80d6900912528536d60d72d88d975c7dd) pe ib dw dz)&&(X (Y ui) 41449687462 jy dw dv)))&&((X (Y 0x10028641235339445771889e) 58888252854 sw dw dw)&&(X (Y 0x10028658c50e54f5d141271889e) 65447120700 vu dw dw))))&&(((((X (Y 0x7807c1802843884) wl gu a3 a3)&&(X (Y 0x1000c27066476c874b29825a89e860) 63250108090 rn a3 a3))&&((X (Y 0x7c18028438844c750854958a) 32723558400 ks a3 a3)&&(X (Y ol) 13581555 ib a3 a3)))&&((X (Y 0x6066476c825a860) rp kg a3 a3)&&(X (Y 0x88758810970a80d50e08f6908d95da15b75c) 56720621620 ux a3 a3)))&&((X (Y 0x10028658c4cd50e54f5d1412718) 1056698302 il a3 a3)&&(X (Y 0x3017826054598da39f) 40349356069 vw a3 a3))))=true:=by decide +kernel
lemma j3:((((((((d6 lu 134234114 100704268 tx 0 0 7 Xw)&&(d6 lv 2684356864 38755369088 ku 0 0 6 Xx))&&((d6 ym 402654210 33661592 sp 16 16 7 Xy)&&(d6 kq 2550154496 30165541504 ia ig 0x94e52 10 Wd)))&&((d6 pn 4197408 8388624 255 0 0 4 Wf)&&(d6 md 671090978 100663948 ju 16 19 8 Wg)))&&((d6 ut 822087712 196625 ku 0 0 5 Wh)&&(d6 kc 16797698 100671493 ku 0 0 5 We)))&&(((((d6 sr 2147486754 51539607696 ku 0 0 6 Wi)&&(d6 re 2147483904 4395630720 255 0 0 4 Wj))&&((d6 jj 553652258 33693697 ku 0 0 6 Wk)&&(d6 tz 2165329920 5470167040 ie 16 17 7 Wm)))&&((d6 ko ww vp ia jp 19024 8 Wo)&&(d6 oq 810549280 75497492 ku 16 18 7 Wr)))&&((d6 jr 2147487778 35433619457 ku 16 18 7 Wu)&&(d6 12845105 4194336 8650769 255 0 0 4 Wn))))&&(((((d6 uo 826277922 42729489 ju jp 20083 8 Wv)&&(d6 s8 1071458 9314437 gw ig 0x8ce72 10 Ww))&&((d6 mi 553652256 131073 255 0 0 4 Wq)&&(d6 je yx zh gg oo 0x11a5294a4e74 9 Gf)))&&((d6 lc 268453122 100737172 ie jp 17971 8 Gk)&&(d6 ua 2165309440 5470158848 tx 0 0 7 Gm)))&&((d6 ji 553668640 67239941 ku 0 0 5 Gq)&&(d6 rh 4198402 2990105 0x7ffffff 0 0 6 Gx))))&&(((((d6 oc yp 36544537 ia ig 0x84a52 9 Gy)&&(d6 rt 810565632 109780992 ie 16 16 6 Hb))&&((d6 ks 402670850 100770460 ia it 0x1294632 8 Hc)&&(d6 oc yp 36544537 ia 16 17 7 Hd)))&&((d6 sf yy 67436565 ju 0 0 6 Ho)&&(d6 je yx zh gg io 0x25194a51 8 Hp)))&&((d6 sd 419452224 67207680 sp 0 0 6 Hr)&&(d6 tk 419452226 100770461 gl it 0x1094e73 9 Hs))))=true:=by decide +kernel
lemma j4:((((((((d6 pm 150995264 14025753088 ku 0 0 4 Hx)&&(d6 te 687888704 67273216 sp 16 16 7 Ia))&&((d6 ng yf 67273228 ju jp 20081 8 Il)&&(d6 mz 826282016 8847377 ju 0 0 7 In)))&&((d6 va 151015426 100704269 ie 16 16 8 Ix)&&(d6 nx yc 67305492 ie 16 16 7 Jd)))&&((d6 sq 2152742946 55843692564 ia 528 562 8 Je)&&(d6 sx 554717216 39804338181 0x3fffffffffffff 16 16 8 Jf)))&&(((((d6 oe 2148555106 39737761925 gl km 0x8c6b295254 10 Jg)&&(d6 ng yf 67273228 ju 528 627 8 Ji))&&((d6 nh 687872096 164361 ie 16 17 7 Jk)&&(d6 uc 956325216 67338781 gl 16 16 10 Jn)))&&((d6 xg 944783394 111910940 gj 528 561 10 Jq)&&(d6 xt 827346978 110043157 gl iy 0x4a328dad6 11 Js)))&&((d6 lr 152043842 103547533 ia 16 16 9 Jz)&&(d6 js 554717218 109977605 gg ig 0x84a72 9 Kg))))&&(((((d6 vi 2152747042 56917696533 xm 16 16 10 Kv)&&(d6 ko ww vp ia jp 20051 8 Kw))&&((d6 ud 944783392 77824028 gg it 0x1194a50 8 Kx)&&(d6 jq wx vq gg it 0x1395272 9 Kz)))&&((d6 jt 2151685218 52622729361 gj km 0x8d2d29d6d6 11 La)&&(d6 pd 2818591010 47345476236 gj 16 16 11 Lb)))&&((d6 ry 671090722 33727112 ie 0 0 6 Lc)&&(d6 tf 687872098 33727113 gw jp 17970 8 Ld))))&&(((((d6 uk 939527202 33555096 ie 0 0 6 Li)&&(d6 15978300 5262624 10715676 gg jp 16978 7 Lj))&&((d6 xf 956325218 100901533 kr 16 16 11 Lm)&&(d6 nx yc 67305492 ie 16 17 7 Ln)))&&((d6 ul 805326114 100868244 gw ig 0x94293 9 Lu)&&(d6 rn 2701134178 39829110917 gw km 0x8c65294a52 8 Me)))&&((d6 yd 688916800 77857280 ie 0 0 6 Mh)&&(d6 jx ye 78021120 gg ig 0x8c673 8 Mi))))=true:=by decide +kernel
lemma j5:((((((((d6 rq 7264 229913 ie 0 0 7 Mk)&&(d6 oh 1071456 10912269 gg 16 16 8 Ml))&&((d6 oh 1071456 10912269 gg 16 16 8 Mm)&&(d6 zd 152043840 69468685 ie 0 0 7 Mn)))&&((d6 jx ye 78021120 gg ig 0x8ca52 9 Mp)&&(d6 vv 2147485730 42949673608 ku 0 0 5 Mj)))&&((d6 pv 943721504 10486296 ie 0 0 5 Nj)&&(d6 yl 419435586 33661593 gg 16 17 7 Nk)))&&(((((d6 uj 956308578 33792665 gn ig 0x8ca73 9 Nl)&&(d6 ve 18722 172684 ie 16 16 7 Nn))&&((d6 16777215 5266786 11510429 kt ig 0x95272 11 No)&&(d6 xh 961568096 78086685 gk it 0x1494a52 11 Np)))&&((d6 jw xr 77824512 gg 16 18 8 Nt)&&(d6 16244544 5266752 10977792 nm 16 16 8 Nw)))&&((d6 xq 960502848 10977792 gg 16 16 8 Nx)&&(d6 tq yy 67436544 tx 0 0 5 Hn))))&&(((((d6 kz yn 69566976 ia iy 0x4e3194a52 8 Ny)&&(d6 sh 5263362 2990109 nq 0 0 8 Ob))&&((d6 my 939543840 67338780 gw jp 19027 9 Oc)&&(d6 vl 5263392 56917164053 jc 16 16 8 Og)))&&((d6 kz yn 69566976 ia ig 0x94a14 9 Oj)&&(d6 kf 2437961024 22650101888 gn 16 16 10 Oq)))&&((d6 sh 5263362 2990109 nq 0 0 8 Oz)&&(d6 rx 672137248 77594636 ku 0 0 6 Pa))))&&(((((d6 nd 688916832 77857293 gw jp 19027 9 Pb)&&(d6 s6 5263392 10977309 nq 0 0 8 Pc))&&((d6 jw xr 77824512 gg ig 0x9ca52 10 Pw)&&(d6 151589 20512 131077 511 0 0 4 Wt)))&&((d6 ox nv 112173696 kr 16 16 12 Py)&&(d6 jq wx vq gg ig 0x8ce52 10 Qb)))&&((d6 xz 809500672 42672128 tx 0 0 3 Ha)&&(d6 nz 2152746274 55843692692 gl sg 0x4634a52958cad3 10 Qy))))=true:=by decide +kernel
lemma Wz:((d6 sw 2702182754 39838285957 gl ig 0x84a72 10 Rb)&&(d6 vu py 48396403213 kt 16 16 11 Rc))=true:=by decide +kernel
lemma a8:(((((((j2 ja yh zi ju)&&((j2 gv ll kv gj)&&(j2 gr mu lx gg)))&&((j2 kd ur wt jc)&&(j2 gm jg iw gk)))&&((j2 jk yo 69566464 ie)&&(j2 jm wz wn ie)))&&(((((j2 jb tm tu gj)&&(j2 jl yw zg gn))&&((j2 ir sl ri gl)&&(j2 ib ru su gg)))&&((j2 gy ni nl gg)&&(j2 iz uu wu gg)))&&((j2 c9 jf kn gf)&&(j2 ic rf pa iq))))&&((((j2 ik sn rm jc)&&((j2 gq lm mr gw)&&(j2 jy wy wi nm)))&&((j2 iv td tv gl)&&(j2 jo ti tw gg)))&&((j2 gz mh ml gn)&&(j2 jh py ue gn))))&&(((((j2 il os ow gb)&&(j2 im rr ss gb))&&((j2 jd 4201568 10977817 ia)&&(j2 ii nt ov gp)))&&((j2 ij nv rv gj)&&(j2 gu kh kl gb)))&&((j2 ip rl po gl)&&(j2 gx lz li gj))))=true:=by decide +kernel
lemma f0:((((((((((a7 ja jp 18033 8 Wl)&&(a7 gv io xk 11 Wp))&&(a7 gr jp 19027 10 Ws))&&(a7 kd 528 627 8 Wx))&&((((a7 gm it 0x12b4e75 11 Wy)&&(a7 gm 16 17 11 Gg))&&(a7 jk ig 0x8c673 8 Gh))&&(a7 gm 16 18 11 Gi)))&&((((a7 gm 16 19 11 Gj)&&(a7 jm 16 16 8 Gl))&&(a7 jm 16 16 8 Gn))&&(a7 jm 528 561 8 Go)))&&((((a7 gm 16 18 11 Gp)&&(a7 jk 16 17 7 Gr))&&(a7 kd 528 531 8 Gs))&&(a7 gm ig 0x94e72 11 Gt)))&&(((((((a7 jb 16 17 10 Gu)&&(a7 jb 16 18 10 Gv))&&(a7 jb 16 18 10 Gw))&&(a7 jb 16 16 10 Gz))&&((((a7 jb io 0x255ac632 10 He)&&(a7 gm 16 16 11 Hf))&&(a7 gm 16 18 11 Hg))&&(a7 gm 16 17 11 Hh)))&&((((a7 gm 16 17 11 Hi)&&(a7 kd 528 627 8 Hj))&&(a7 gm ig 0x9ca75 11 Hk))&&(a7 gm 16 17 11 Hl)))&&((((a7 jl 528 561 9 Hm)&&(a7 jl 16 16 9 Hq))&&(a7 ir it 0x12a4e73 9 Ht))&&(a7 ir ig 0xa4e73 9 Hu))))&&(((((((a7 ir 16 15 9 Hv)&&(a7 ir 528 624 9 Hw))&&(a7 ir ig 0xa4e73 9 Hy))&&(a7 jk jp 17971 8 Hz))&&((((a7 kd it 0x118d290 9 Ib)&&(a7 gm io 0x2318d651 11 Ic))&&(a7 gm jp 19089 11 Id))&&(a7 gm 16 18 11 Ie)))&&((((a7 gm 16 17 11 If)&&(a7 gm it 0x139ce34 11 Ig))&&(a7 gm 16 18 11 Ih))&&(a7 gm 16 17 11 Ii)))&&((((a7 gm pp 0x232ad6b2b56b595294 11 Ij)&&(a7 ib 16 16 9 Ik))&&(a7 ib 16 16 9 Im))&&(a7 ib jp 18993 9 Io))))&&(((((((a7 ib ig 0xa4e31 9 Ip)&&(a7 gy 16 16 9 Iq))&&(a7 gy 16 17 9 Ir))&&(a7 gy 16 17 9 Is))&&((((a7 ib 16 16 9 It)&&(a7 ib 16 16 9 Iu))&&(a7 gy jp 21140 9 Iv))&&(a7 gr 16 16 9 Iw)))&&((((a7 gr 16 16 9 Iy)&&(a7 gr 16 16 9 Iz))&&(a7 gr 16 16 9 Ja))&&(a7 ja ig 0x8c631 7 Jb)))&&((((a7 gr jp 20049 9 Jc)&&(a7 iz 16 17 9 Jh))&&(a7 iz 16 16 9 Jj))&&(a7 iz jp 18994 9 Jl))))=true:=by decide +kernel
lemma f1:((((((((((a7 iz io 0x234a5292 9 Jm)&&(a7 c9 nr 0x2739ce94a5292 14 Jo))&&(a7 jl io 0x25294a52 11 Jp))&&(a7 ic iy 0x56719ce73 12 Jr))&&((((a7 ic 16 16 12 Jt)&&(a7 ik 16 17 9 Ju))&&(a7 ik 16 17 9 Jv))&&(a7 ik 16 17 9 Jw)))&&((((a7 ik 16 17 9 Jx)&&(a7 ik jp 19028 9 Jy))&&(a7 gq 16 17 9 Ka))&&(a7 gq 16 16 9 Kb)))&&((((a7 gq 16 17 9 Kc)&&(a7 gq 16 16 9 Kd))&&(a7 gq jp 20113 9 Ke))&&(a7 ic io 0x2d294a52 12 Kf)))&&(((((((a7 gr 16 16 9 Kh)&&(a7 ja 16 16 8 Ki))&&(a7 gr 16 16 9 Kj))&&(a7 gr jp 18002 9 Kk))&&((((a7 ic iy 0x4a93aca52 12 Kl)&&(a7 ic io 0x2529ce73 12 Km))&&(a7 jy 16 16 9 Kn))&&(a7 jy 16 16 9 Ko)))&&((((a7 jy jp 18003 9 Kp)&&(a7 gy 16 16 9 Kq))&&(a7 gy 16 16 9 Kr))&&(a7 gy 16 17 9 Ks)))&&((((a7 gy 16 17 9 Kt)&&(a7 gy 528 626 9 Ku))&&(a7 ic xo xn 12 Ky))&&(a7 iv 16 16 10 Le))))&&(((((((a7 iv 16 18 10 Lf)&&(a7 iv 16 16 10 Lg))&&(a7 iv 16 17 10 Lh))&&(a7 gy ig 0x94a52 8 Lk))&&((((a7 iv iy 0x46559d231 10 Ll)&&(a7 jo ig 0x8c652 9 Lo))&&(a7 jo 16 16 9 Lp))&&(a7 jo 16 17 9 Lq)))&&((((a7 jo jp 21042 9 Lr)&&(a7 gz 528 528 10 Ls))&&(a7 gz 528 561 10 Lt))&&(a7 gz 528 528 10 Lv)))&&((((a7 gz ig 0x94eb5 10 Lw)&&(a7 gz 16 16 10 Lx))&&(a7 gz 16 16 10 Ly))&&(a7 jo it 0x1194252 8 Lz))))&&(((((((a7 gz io 0x23294ab3 10 Ma)&&(a7 gz 16 17 10 Mb))&&(a7 gz 16 16 10 Mc))&&(a7 gz 16 17 10 Md))&&((((a7 gz nr 0x23295294a5294 10 Mf)&&(a7 jh 16 16 10 Mg))&&(a7 jh iy 0x4ab58d632 10 Mo))&&(a7 jh 16 16 10 Mq)))&&((((a7 jh it 0x11a46b1 10 Mr)&&(a7 jh it 0x11ad632 10 Ms))&&(a7 il 528 528 11 Mt))&&(a7 il 16 18 11 Mu)))&&((((a7 il 16 16 11 Mv)&&(a7 il 528 560 11 Mw))&&(a7 il 16 17 11 Mx))&&(a7 il 16 19 11 My))))=true:=by decide +kernel
lemma f2:((((((((((a7 il io xk 11 Mz)&&(a7 il 16 16 11 Na))&&(a7 im ig 0x9ce33 11 Nb))&&(a7 jd jp 18035 8 Nc))&&((((a7 im iy 0x5294a5652 11 Nd)&&(a7 im io 0x294a5652 11 Nf))&&(a7 im 16 17 11 Ng))&&(a7 jd ig 0x9c631 9 Nh)))&&((((a7 im 16 17 11 Ni)&&(a7 im sg 0x56b48c693ad294 11 Nm))&&(a7 ii iy 0x46328c651 13 Nq))&&(a7 ii ig 0xa5271 13 Nr)))&&((((a7 ij 528 561 10 Ns)&&(a7 ij ig 0x9d632 10 Nu))&&(a7 ij ig 0xa4e32 10 Nv))&&(a7 ij io 0x2b18c631 10 Nz)))&&(((((((a7 ij it 0x13a5232 10 Oa)&&(a7 ii oo tb 13 Od))&&(a7 gu 16 19 11 Oe))&&(a7 gu 16 16 11 Of))&&((((a7 gu io 0x251b4652 11 Oh)&&(a7 gu 16 17 11 Oi))&&(a7 gu ig 0x8ca52 11 Ok))&&(a7 gu 16 18 11 Ol)))&&((((a7 gu io 0x2568c652 11 Om)&&(a7 gu 16 17 11 On))&&(a7 gu 16 17 11 Oo))&&(a7 gu 528 594 11 Op)))&&((((a7 gu 16 16 11 Os)&&(a7 gu 16 17 11 Ot))&&(a7 gu iy 0x4a73b4632 11 Ou))&&(a7 gu 16 18 11 Ov))))&&(((((((a7 gu 16 18 11 Ow)&&(a7 gu nr 0x255ad6b294a52 11 Ox))&&(a7 ii mo 0xace928ca34b46d8 13 Oy))&&(a7 ii oo tb 13 Pd))&&((((a7 gq 16 17 9 Pe)&&(a7 gq jp 16978 9 Pf))&&(a7 gq 16 16 9 Pg))&&(a7 gq 528 593 9 Ph)))&&((((a7 gq 16 16 9 Pi)&&(a7 gq ig 0x84692 9 Pj))&&(a7 gq km 0x94e739ce31 9 Pk))&&(a7 ip 528 532 9 Pl)))&&((((a7 jd jp 17011 8 Pm)&&(a7 ip 528 560 9 Pn))&&(a7 ip 528 592 9 Po))&&(a7 ip 16 17 9 Pp))))&&(((((((a7 ip 16 16 9 Pq)&&(a7 ip 0 0 9 Pr))&&(a7 ip 0 0 9 Ps))&&(a7 ip it 0x1294a74 9 Pt))&&((((a7 ip 528 628 9 Pu)&&(a7 ii jv wp 13 Pv))&&(a7 ij io 0x2d18ca92 11 Px))&&(a7 ij iy 0x4631a5236 11 Pz)))&&((((a7 c9 km 0xa5295ad696 14 Qa)&&(a7 gv 528 561 10 Qc))&&(a7 gv 528 528 10 Qd))&&(a7 gv 528 528 10 Qe)))&&((((a7 gv 16 16 10 Qf)&&(a7 gv 16 16 10 Qg))&&(a7 gv 16 16 10 Qh))&&(a7 gv 16 16 10 Qi))))=true:=by decide +kernel
lemma n5:(((((((a7 gv 16 17 10 Qj)&&(a7 gv 16 16 10 Qk))&&(a7 gv oi zn 10 Ql))&&((a7 c9 ig 0xad6b3 14 Qm)&&(a7 gx 528 528 10 Qn)))&&((((a7 gx 528 561 10 Qo)&&(a7 gx 528 561 10 Qp))&&(a7 gx 528 528 10 Qq))&&((a7 gx 16 17 10 Qr)&&(a7 gx 16 17 10 Qs))))&&((((a7 gx 16 16 10 Qt)&&(a7 gx 16 16 10 Qu))&&(a7 gx 16 16 10 Qv))&&((a7 gx pp 0x232a5294a523295294 10 Qw)&&(a7 c9 km 0xa5ad3a5295 14 Qx))))&&((((a7 c9 mo 0xace97a5655ace75 14 Qz)&&(a7 c9 mo 0x9d2b7a56b494a75 14 Ra))&&(a7 c9 oi zm 14 Rd))&&((a7 c9 it 0x15ad295 14 Re)&&(a7 c9 iu rd 14 Rf))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 lu 134234114 100704268 tx 0 0 7 [] Xw ef)&&(a5 lv 2684356864 38755369088 ku 0 0 6 [] Xx ei))&&(a5 ym 402654210 33661592 sp 16 16 7 [] Xy dv))&&(a5 pn 4197408 8388624 255 0 0 4 [] Wf ea))&&((((a5 md 671090978 100663948 ju 16 19 8 [] Wg ej)&&(a5 ut 822087712 196625 ku 0 0 5 [] Wh dx))&&(a5 kc 16797698 100671493 ku 0 0 5 [] We a3))&&(a5 sr 2147486754 51539607696 ku 0 0 6 [] Wi dw)))&&((((a5 re 2147483904 4395630720 255 0 0 4 [] Wj dw)&&(a5 jj 553652258 33693697 ku 0 0 6 [] Wk ej))&&(a5 ja yh zi ju jp 18033 8 [] Wl ej))&&(a5 tz 2165329920 5470167040 ie 16 17 7 [] Wm dy)))&&((((a5 ko ww vp ia jp 19024 8 [] Wo dx)&&(a5 oq 810549280 75497492 ku 16 18 7 [] Wr ex))&&(a5 gr mu lx gg jp 19027 10 [] Ws ek))&&(a5 jr 2147487778 35433619457 ku 16 18 7 [] Wu et)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t7:(((((a5 12845105 4194336 8650769 255 0 0 4 [] Wn ea)&&((a5 uo 826277922 42729489 ju jp 20083 8 [] Wv ep)&&(a5 s8 1071458 9314437 gw ig 0x8ce72 10 [] Ww ep)))&&((a5 kd ur wt jc 528 627 8 [] Wx en)&&((a5 gm jg iw gk it 0x12b4e75 11 [] Wy en)&&(a5 mi 553652256 131073 255 0 0 4 [] Wq dv))))&&((a5 gm jg iw gk 16 17 11 [4032] Gg dz)&&((a5 gm jg iw gk 16 18 11 [fv] Gi ej)&&(a5 gm jg iw gk 16 19 11 [fy,fv] Gj ek))))&&((((a5 lc 268453122 100737172 ie jp 17971 8 [] Gk dv)&&(a5 jm wz wn ie 16 16 8 [fx] Gl es))&&(a5 ua 2165309440 5470158848 tx 0 0 7 [] Gm fk))&&(a5 jm wz wn ie 16 16 8 [fx,gh] Gn fl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 jm wz wn ie 528 561 8 [fx,fw,gh] Go ed)&&(a5 gm jg iw gk 16 18 11 [gc,fy,fv] Gp fm))&&(a5 ji 553668640 67239941 ku 0 0 5 [] Gq a3))&&(a5 jk yo 69566464 ie 16 17 7 [] Gr eb))&&((((a5 kd ur wt jc 528 531 8 [] Gs ea)&&(a5 gm jg iw gk ig 0x94e72 11 [gc,fy,gi,fv] Gt eo))&&(a5 jb tm tu gj 16 17 10 [] Gu er))&&(a5 jb tm tu gj 16 18 10 [fy] Gv em)))&&((((a5 jb tm tu gj 16 18 10 [fz,fy] Gw ef)&&(a5 rh 4198402 2990105 0x7ffffff 0 0 6 [] Gx dv))&&(a5 oc yp 36544537 ia ig 0x84a52 9 [] Gy dv))&&(a5 jb tm tu gj 16 16 10 [gc,fz,fy] Gz el)))&&((((a5 rt 810565632 109780992 ie 16 16 6 [] Hb a3)&&(a5 oc yp 36544537 ia 16 17 7 [] Hd a3))&&(a5 gm jg iw gk 16 16 11 [4032,gc,fy,gi,fv] Hf ea))&&(a5 gm jg iw gk 16 18 11 [fv,fu] Hg fj)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v7:(((((a5 gm jg iw gk 16 17 11 [fy,fv,fu] Hh fp)&&((a5 gm jg iw gk 16 17 11 [fz,fy,fv,fu] Hi fs)&&(a5 kd ur wt jc 528 627 8 [] Hj fa)))&&((a5 gm jg iw gk ig 0x9ca75 11 [fz,fy,gi,fv,fu] Hk fa)&&((a5 gm jg iw gk 16 17 11 [4032,fz,fy,gi,fv,fu] Hl eh)&&(a5 jl yw zg gn 528 561 9 [] Hm dw))))&&((a5 sf yy 67436565 ju 0 0 6 [] Ho a3)&&((a5 je yx zh gg io 0x25194a51 8 [] Hp a3)&&(a5 jl yw zg gn 16 16 9 [4032] Hq a3))))&&((a5 sd 419452224 67207680 sp 0 0 6 [] Hr a3)&&((a5 tk 419452226 100770461 gl it 0x1094e73 9 [] Hs a3)&&(a5 ir sl ri gl it 0x12a4e73 9 [] Ht dy))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((a5 ir sl ri gl ig 0xa4e73 9 [gc] Hu ee)&&((a5 ir sl ri gl 16 15 9 [gc,fz] Hv ed)&&(a5 ir sl ri gl 528 624 9 [gc,fz,gi] Hw dw)))&&((((a5 pm 150995264 14025753088 ku 0 0 4 [] Hx a3)&&(a5 jk yo 69566464 ie jp 17971 8 [] Hz ec))&&(a5 te 687888704 67273216 sp 16 16 7 [] Ia dx))&&(a5 kd ur wt jc it 0x118d290 9 [] Ib ec)))&&((a5 gm jg iw gk io 0x2318d651 11 [fv,ga,fu] Ic ec)&&((a5 gm jg iw gk jp 19089 11 [fv,fw,ga,fu] Id ei)&&(a5 gm jg iw gk 16 18 11 [fv,fx,fw,ga,fu] Ie dx))))&&((((a5 gm jg iw gk 16 17 11 [fy,fv,fx,fw,ga,fu] If ee)&&(a5 gm jg iw gk 16 18 11 [4032,fz,fy,fv,fx,fw,ga,fu] Ih ed))&&(a5 gm jg iw gk 16 17 11 [4032,fz,fy,gi,fv,fx,fw,ga,fu] Ii dy))&&(a5 ib ru su gg 16 16 9 [] Ik ej)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 ng yf 67273228 ju jp 20081 8 [] Il ek)&&(a5 ib ru su gg 16 16 9 [fu] Im ew))&&(a5 mz 826282016 8847377 ju 0 0 7 [] In dx))&&(a5 ib ru su gg jp 18993 9 [fx,fu] Io ev))&&((((a5 gy ni nl gg 16 16 9 [] Iq eo)&&(a5 gy ni nl gg 16 17 9 [fu] Ir fg))&&(a5 gy ni nl gg 16 17 9 [fx,fu] Is eg))&&(a5 ib ru su gg 16 16 9 [] It ep)))&&((((a5 ib ru su gg 16 16 9 [fu] Iu dv)&&(a5 gr mu lx gg 16 16 9 [] Iw ej))&&(a5 va 151015426 100704269 ie 16 16 8 [] Ix ef))&&(a5 gr mu lx gg 16 16 9 [fu] Iy eu)))&&((((a5 gr mu lx gg 16 16 9 [fw,fu] Iz ew)&&(a5 gr mu lx gg 16 16 9 [fx,fw,fu] Ja ev))&&(a5 ja yh zi ju ig 0x8c631 7 [] Jb a3))&&(a5 gr mu lx gg jp 20049 9 [fv,fx,fw,fu] Jc dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 nx yc 67305492 ie 16 16 7 [] Jd ec)&&(a5 sq 2152742946 55843692564 ia 528 562 8 [] Je dy))&&(a5 sx 554717216 39804338181 0x3fffffffffffff 16 16 8 [] Jf dz))&&(a5 iz uu wu gg 16 17 9 [] Jh eu))&&((((a5 ng yf 67273228 ju 528 627 8 [] Ji er)&&(a5 iz uu wu gg 16 16 9 [fw] Jj er))&&(a5 iz uu wu gg jp 18994 9 [fw,gh] Jl ej))&&(a5 uc 956325216 67338781 gl 16 16 10 [] Jn ea)))&&((((a5 jl yw zg gn io 0x25294a52 11 [] Jp dv)&&(a5 xg 944783394 111910940 gj 528 561 10 [] Jq dy))&&(a5 ic rf pa iq iy 0x56719ce73 12 [] Jr fo))&&(a5 ic rf pa iq 16 16 12 [gi] Jt ev)))&&((((a5 ik sn rm jc 16 17 9 [] Ju ek)&&(a5 ik sn rm jc 16 17 9 [fu] Jv fh))&&(a5 ik sn rm jc 16 17 9 [fx,fu] Jw et))&&(a5 ik sn rm jc 16 17 9 [fv,fx,fu] Jx ff)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 lr 152043842 103547533 ia 16 16 9 [] Jz dv)&&(a5 gq lm mr gw 16 17 9 [] Ka fc))&&(a5 gq lm mr gw 16 16 9 [fz] Kb et))&&(a5 gq lm mr gw 16 17 9 [gc,fz] Kc ey))&&((((a5 gq lm mr gw 16 16 9 [] Kd dx)&&(a5 ic rf pa iq io 0x2d294a52 12 [fy,gi] Kf fc))&&(a5 js 554717218 109977605 gg ig 0x84a72 9 [] Kg dv))&&(a5 gr mu lx gg 16 16 9 [fx,fu] Kh ez)))&&((((a5 ja yh zi ju 16 16 8 [] Ki ek)&&(a5 gr mu lx gg 16 16 9 [fx,fw,fu] Kj ey))&&(a5 gr mu lx gg jp 18002 9 [fv,fx,fw,fu] Kk dv))&&(a5 ic rf pa iq iy 0x4a93aca52 12 [fz,fy,gi] Kl et)))&&((((a5 ic rf pa iq io 0x2529ce73 12 [gc,fz,fy,gi] Km ey)&&(a5 jy wy wi nm 16 16 9 [] Kn fb))&&(a5 jy wy wi nm 16 16 9 [fx] Ko ez))&&(a5 gy ni nl gg 16 16 9 [] Kq ep)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 gy ni nl gg 16 16 9 [fu] Kr fb)&&(a5 gy ni nl gg 16 17 9 [fx,fu] Ks ez))&&(a5 gy ni nl gg 16 17 9 [fx,fw,fu] Kt el))&&(a5 vi 2152747042 56917696533 xm 16 16 10 [] Kv dz))&&((((a5 ko ww vp ia jp 20051 8 [] Kw dz)&&(a5 ud 944783392 77824028 gg it 0x1194a50 8 [] Kx a3))&&(a5 pd 2818591010 47345476236 gj 16 16 11 [] Lb ef))&&(a5 iv td tv gl 16 16 10 [] Le eg)))&&((((a5 iv td tv gl 16 18 10 [4032] Lf ef)&&(a5 iv td tv gl 16 16 10 [4032,gc] Lg el))&&(a5 iv td tv gl 16 17 10 [63,4032,gc] Lh er))&&(a5 ry 671090722 33727112 ie 0 0 6 [] Lc dy)))&&((((a5 tf 687872098 33727113 gw jp 17970 8 [] Ld dy)&&(a5 uk 939527202 33555096 ie 0 0 6 [] Li a3))&&(a5 15978300 5262624 10715676 gg jp 16978 7 [] Lj a3))&&(a5 xf 956325218 100901533 kr 16 16 11 [] Lm eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 nx yc 67305492 ie 16 17 7 [] Ln dw)&&(a5 jo ti tw gg ig 0x8c652 9 [] Lo eo))&&(a5 jo ti tw gg 16 16 9 [4032] Lp ej))&&(a5 jo ti tw gg 16 17 9 [4032,fy] Lq ek))&&((((a5 gz mh ml gn 528 528 10 [] Ls ea)&&(a5 gz mh ml gn 528 561 10 [fu] Lt ei))&&(a5 ul 805326114 100868244 gw ig 0x94293 9 [] Lu dv))&&(a5 gz mh ml gn 528 528 10 [fx,fu] Lv ec)))&&((((a5 gz mh ml gn 16 16 10 [4032,fx,fw,fu] Lx dz)&&(a5 gz mh ml gn 16 16 10 [fv,fx,fw,fu] Ly dy))&&(a5 jo ti tw gg it 0x1194252 8 [] Lz a3))&&(a5 gz mh ml gn 16 17 10 [4032,gc,fv,fx,fw,fu] Mb ee)))&&((((a5 gz mh ml gn 16 16 10 [4032,gc,fz,fv,fx,fw,fu] Mc dx)&&(a5 gz mh ml gn 16 17 10 [4032,gc,fz,fy,fv,fx,fw,fu] Md dv))&&(a5 jh py ue gn 16 16 10 [] Mg eo))&&(a5 yd 688916800 77857280 ie 0 0 6 [] Mh dw)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 jx ye 78021120 gg ig 0x8c673 8 [] Mi dw)&&(a5 rq 7264 229913 ie 0 0 7 [] Mk eg))&&(a5 oh 1071456 10912269 gg 16 16 8 [] Ml eg))&&(a5 oh 1071456 10912269 gg 16 16 8 [gh] Mm dw))&&((((a5 zd 152043840 69468685 ie 0 0 7 [] Mn en)&&(a5 jx ye 78021120 gg ig 0x8ca52 9 [] Mp ec))&&(a5 jh py ue gn 16 16 10 [fv,fu] Mq fd))&&(a5 vv 2147485730 42949673608 ku 0 0 5 [] Mj el)))&&((((a5 il os ow gb 528 528 11 [] Mt dw)&&(a5 il os ow gb 16 18 11 [4032] Mu ef))&&(a5 il os ow gb 16 16 11 [4032,gh] Mv dy))&&(a5 il os ow gb 528 560 11 [4032,gc] Mw dx)))&&((((a5 il os ow gb 16 17 11 [4032,gc,fy] Mx el)&&(a5 il os ow gb 16 19 11 [63,4032,gc,fy] My em))&&(a5 il os ow gb 16 16 11 [4032,gc,fy,gh] Na a3))&&(a5 im rr ss gb ig 0x9ce33 11 [] Nb er)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((a5 jd 4201568 10977817 ia jp 18035 8 [] Nc dv)&&((a5 im rr ss gb 16 17 11 [gc,fz,fy] Ng el)&&(a5 jd 4201568 10977817 ia ig 0x9c631 9 [] Nh eg)))&&((a5 im rr ss gb 16 17 11 [63,gc,fz,fy] Ni eg)&&((a5 pv 943721504 10486296 ie 0 0 5 [] Nj a3)&&(a5 yl 419435586 33661593 gg 16 17 7 [] Nk a3))))&&((a5 uj 956308578 33792665 gn ig 0x8ca73 9 [] Nl eb)&&((a5 ve 18722 172684 ie 16 16 7 [] Nn dv)&&(a5 16777215 5266786 11510429 kt ig 0x95272 11 [] No el))))&&((((a5 xh 961568096 78086685 gk it 0x1494a52 11 [] Np el)&&(a5 ii nt ov gp iy 0x46328c651 13 [] Nq el))&&(a5 ii nt ov gp ig 0xa5271 13 [63] Nr er))&&(a5 ij nv rv gj 528 561 10 [] Ns dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v6:(((((a5 jw xr 77824512 gg 16 18 8 [] Nt ef)&&((a5 16244544 5266752 10977792 nm 16 16 8 [] Nw eg)&&(a5 xq 960502848 10977792 gg 16 16 8 [] Nx eg)))&&((a5 tq yy 67436544 tx 0 0 5 [] Hn a3)&&((a5 ij nv rv gj io 0x2b18c631 10 [gc,fz,fy] Nz eg)&&(a5 sh 5263362 2990109 nq 0 0 8 [] Ob ef))))&&((a5 gu kh kl gb 16 19 11 [] Oe eg)&&((a5 gu kh kl gb 16 16 11 [4032] Of eb)&&(a5 vl 5263392 56917164053 jc 16 16 8 [] Og ec))))&&((a5 gu kh kl gb io 0x251b4652 11 [gh] Oh en)&&((a5 gu kh kl gb 16 17 11 [4032,gh] Oi dz)&&(a5 kz yn 69566976 ia ig 0x94a14 9 [] Oj ec))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 gu kh kl gb ig 0x8ca52 11 [fv,gh] Ok ec)&&(a5 gu kh kl gb 16 18 11 [fv,fw,gh] Ol fj))&&(a5 gu kh kl gb io 0x2568c652 11 [fy,fv,fw,gh] Om fa))&&(a5 gu kh kl gb 16 17 11 [4032,fy,fv,fw,gh] On fr))&&((((a5 gu kh kl gb 16 17 11 [63,4032,fy,fv,fw,gh] Oo eh)&&(a5 gu kh kl gb 528 594 11 [fv,fw,gh,ga] Op ei))&&(a5 kf 2437961024 22650101888 gn 16 16 10 [] Oq dx))&&(a5 gu kh kl gb 16 16 11 [fv,fx,fw,gh,ga] Os ee)))&&((((a5 gu kh kl gb 16 17 11 [fz,fv,fx,fw,gh,ga] Ot dy)&&(a5 gu kh kl gb 16 18 11 [4032,gc,fz,fv,fx,fw,gh,ga] Ov dv))&&(a5 gu kh kl gb 16 18 11 [63,4032,gc,fz,fv,fx,fw,gh,ga] Ow dx))&&(a5 sh 5263362 2990109 nq 0 0 8 [] Oz em)))&&((((a5 rx 672137248 77594636 ku 0 0 6 [] Pa em)&&(a5 s6 5263392 10977309 nq 0 0 8 [] Pc em))&&(a5 gq lm mr gw 16 17 9 [] Pe ff))&&(a5 gq lm mr gw jp 16978 9 [] Pf ec)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 gq lm mr gw 16 16 9 [fv,fw,ga] Pg ek)&&(a5 gq lm mr gw 528 593 9 [fv,fw,ga,fu] Ph dy))&&(a5 gq lm mr gw 16 16 9 [] Pi dv))&&(a5 gq lm mr gw ig 0x84692 9 [] Pj ea))&&((((a5 ip rl po gl 528 532 9 [] Pl ee)&&(a5 jd 4201568 10977817 ia jp 17011 8 [] Pm dw))&&(a5 ip rl po gl 528 560 9 [fz] Pn dw))&&(a5 ip rl po gl 528 592 9 [4032,fz] Po dv)))&&((((a5 ip rl po gl 16 17 9 [63,4032,fz] Pp ec)&&(a5 ip rl po gl 16 16 9 [63,4032,fz,fw] Pq dy))&&(a5 ip rl po gl 0 0 9 [63,4032,gc,fz,fw] Pr dz))&&(a5 ip rl po gl 0 0 9 [63,4032,gc,fz,fv,fw] Ps eh)))&&((((a5 ip rl po gl it 0x1294a74 9 [63,4032,gc,fz,fv,fw,ga] Pt eb)&&(a5 jw xr 77824512 gg ig 0x9ca52 10 [] Pw eu))&&(a5 151589 20512 131077 511 0 0 4 [] Wt ea))&&(a5 ij nv rv gj io 0x2d18ca92 11 [] Px fe)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 ox nv 112173696 kr 16 16 12 [] Py fe)&&(a5 ij nv rv gj iy 0x4631a5236 11 [] Pz fd))&&(a5 jq wx vq gg ig 0x8ce52 10 [] Qb ew))&&(a5 gv ll kv gj 528 561 10 [] Qc ei))&&((((a5 gv ll kv gj 528 528 10 [fx] Qd eh)&&(a5 gv ll kv gj 528 528 10 [fx,ga] Qe dz))&&(a5 gv ll kv gj 16 16 10 [fv,fx,ga] Qf ee))&&(a5 gv ll kv gj 16 16 10 [fz,fv,fx,ga] Qg ed)))&&((((a5 gv ll kv gj 16 16 10 [fz,gi,fv,fx,ga] Qh ea)&&(a5 gv ll kv gj 16 16 10 [fz,gi,fv,fx,ga,fu] Qi dy))&&(a5 gv ll kv gj 16 17 10 [gc,fz,gi,fv,fx,ga,fu] Qj dv))&&(a5 gv ll kv gj 16 16 10 [63,gc,fz,gi,fv,fx,ga,fu] Qk dx)))&&((((a5 gx lz li gj 528 528 10 [] Qn ea)&&(a5 gx lz li gj 528 561 10 [fu] Qo ec))&&(a5 gx lz li gj 528 561 10 [fw,fu] Qp ei))&&(a5 gx lz li gj 528 528 10 [fx,fw,fu] Qq dz)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma A6:(((((a5 gx lz li gj 16 17 10 [fv,fx,fw,fu] Qr ee)&&(a5 gx lz li gj 16 17 10 [fz,fv,fx,fw,fu] Qs ed))&&((a5 gx lz li gj 16 16 10 [fz,gi,fv,fx,fw,fu] Qt dy)&&(a5 gx lz li gj 16 16 10 [gc,fz,gi,fv,fx,fw,fu] Qu dv)))&&((a5 gx lz li gj 16 16 10 [63,gc,fz,gi,fv,fx,fw,fu] Qv dx)&&(a5 xz 809500672 42672128 tx 0 0 3 [] Ha a3)))&&((a5 sw 2702182754 39838285957 gl ig 0x84a72 10 [] Rb dw)&&(a5 vu py 48396403213 kt 16 16 11 [] Rc dw)))=true:=by decide +kernel
lemma s0:V lu ef 7:=d7 (O (G (G j3))) a4 (G (G p7))
lemma s1:V vd eg 7:=Z (O (G (G (G b8)))) s0
lemma h8:V mw es 7:=Z (N (G (G (G b8)))) s1
lemma q2u:V 15267323904 es 7:=Z (O (H (G (G b8)))) h8
lemma Ya:V lv ei 6:=d7 (N (G (G j3))) a4 (H (G p7))
lemma Du:V me dy 6:=Z (N (H (G (G b8)))) Ya
lemma C8:V pt dv 6:=Z (O (F (G (G b8)))) Du
lemma q2v:V 23622411648 ed 6:=Z (N (F (G (G b8)))) C8
lemma q2w:V od dv 6:=Z (O (E (G (G b8)))) C8
lemma q2x:V ym dv 7:=d7 (O (H (G j3))) (I q2w a4) (F (G p7))
lemma q25:V 28353603200 ed 7:=Z (N (E (G (G b8)))) q2x
set_option maxHeartbeats 0 in
lemma q23:a5 kq 2550154496 30165541504 ia ig 0x94e52 10 [] Wd es=true:=by decide +kernel
lemma Dh:V kq es 10:=d7 (N (H (G j3))) (I h8 (I q2u (I (b5 (O (G (H (G b8)))) q2v) (I (b5 (O (G (H (G b8)))) q25) a4)))) q23
lemma Xa:V vt ef 10:=Z (N (G (H (G b8)))) Dh
lemma q26:V ms fm 10:=Z (O (H (H (G b8)))) Xa
lemma q27:U c9 fm 14 fm:=i1 h9 i2 (N (H (H (G b8)))) q26
lemma U8:V pn ea 4:=d7 (O (F (G j3))) a4 (E (G p7))
lemma Di:V 3250 dw 4:=Z (O (F (H (G b8)))) U8
lemma M0:V mm dy 4:=Z (N (F (H (G b8)))) Di
lemma M1:V mi dz 4:=Z (O (E (H (G b8)))) M0
lemma U9:V th dv 4:=Z (N (E (H (G b8)))) M1
lemma C4:V kk dw 4:=Z (O (G (F (G b8)))) U9
lemma Dj:V lh dx 4:=Z (N (G (F (G b8)))) C4
lemma Dk:V md ej 8:=d7 (N (F (G j3))) (I (b5 (O (H (F (G b8)))) Dj) a4) (G (H p7))
lemma Dl:V mz ej 8:=Z (N (H (F (G b8)))) Dk
lemma Xb:V ut dx 5:=d7 (O (E (G j3))) a4 (H (H p7))
lemma Xc:V 216372 dw 5:=Z (O (F (F (G b8)))) Xb
lemma Dm:V uq dx 5:=Z (N (F (F (G b8)))) Xc
lemma A7:c5 kc 5:=m5 (N (E (G j3))) a4 (F (H p7))
lemma V0:c5 tn 5:=d5 (Z (O (E (F (G b8)))) (b6 A7))
lemma Xd:c5 vo 5:=d5 (Z (N (E (F (G b8)))) (b6 V0))
lemma G0:c5 ob 5:=d5 (Z (O (G (E (G b8)))) (b6 Xd))
lemma Xe:c5 vn 5:=d5 (Z (N (G (E (G b8)))) (b6 G0))
lemma Xf:V sr dw 6:=d7 (O (G (H j3))) a4 (E (H p7))
lemma M2:V kx dw 6:=Z (O (H (E (G b8)))) Xf
lemma V1:V jj dv 6:=Z (N (H (E (G b8)))) M2
lemma M3:V mx dv 6:=Z (O (F (E (G b8)))) V1
lemma Xg:V ji dy 6:=Z (N (F (E (G b8)))) M3
lemma V2:V ji ea 6:=Z (O (E (E (G b8)))) Xg
lemma V3:V re dw 4:=d7 (N (G (H j3))) a4 (G (F p7))
lemma Xh:V zf dz 4:=Z (N (E (E (G b8)))) V3
lemma q28:V ty dw 4:=Z (O (G (G (H b8)))) Xh
lemma C5:V ty dv 4:=Z (N (G (G (H b8)))) q28
lemma q29:V 637689856 ea 4:=Z (O (H (G (H b8)))) C5
lemma Dn:V jj ej 6:=d7 (O (H (H j3))) a4 (H (F p7))
lemma V4:V ja ej 8:=d7 (a9 (G (G a8)) (G (G (G f0)))) (I (b5 (N (H (G (H b8)))) V2) (I (b5 (N (H (G (H b8)))) q29) (I Dn a4))) (F (F p7))
lemma Do:V ly ej 8:=Z (O (F (G (H b8)))) V4
lemma q2a:V oa ej 8:=Z (N (F (G (H b8)))) Do
lemma C3:c5 pt 5:=d5 (Z (O (E (G (H b8)))) (b6 A7))
lemma y5:c5 lj 5:=d5 (Z (N (E (G (H b8)))) (b6 C3))
lemma V5:c5 sj 5:=d5 (Z (O (G (H (H b8)))) (b6 y5))
lemma Xi:V tz dy 7:=d7 (N (H (H j3))) (I (b7 4091 V5) a4) (E (F p7))
lemma G1:V jz dv 7:=Z (N (G (H (H b8)))) Xi
lemma M4:V lc dw 7:=Z (O (H (H (H b8)))) G1
lemma Xj:V lk dx 7:=Z (N (H (H (H b8)))) M4
lemma Xk:V ko dx 8:=d7 (O (F (H j3))) (I Xj (I Dm (I (b7 4079 y5) a4))) (G (E p7))
lemma q24:a5 gv ll kv gj io xk 11 [] Wp ej=true:=by decide +kernel
lemma Xl:V gv ej 11:=d7 (a9 (O (H (G a8))) (H (G (G f0)))) (I Dl (I (b5 (O (H (F (G b8)))) Dm) (I (b7 2031 Xe) (I q2a (I Do (I (b5 (O (H (F (G b8)))) Xk) a4)))))) q24
lemma q2d:U c9 ej 14 ej:=i1 h9 i2 (O (F (H (H b8)))) Xl
lemma Dp:V lw dy 6:=Z (N (F (H (H b8)))) Du
lemma Xm:V jr dy 6:=Z (O (E (H (H b8)))) Dp
lemma Xp:V ya ea 4:=Z (N (E (H (H b8)))) U8
lemma G2:V oq ex 7:=d7 (N (F (H j3))) (I (b5 (O (G (F (H b8)))) Xp) a4) (H (E p7))
lemma V8:V ji ek 7:=Z (N (G (F (H b8)))) G2
lemma Xq:V wd ek 7:=Z (O (H (F (H b8)))) s0
lemma Xr:V gr ek 10:=d7 (a9 (N (H (G a8))) (F (G (G f0)))) (I (b5 (N (H (F (H b8)))) Xm) (I V8 (I Xq a4))) (F (E p7))
lemma q2e:V oz ex 10:=Z (O (F (F (H b8)))) Xr
lemma q2f:U c9 ex 14 ex:=i1 h9 i2 (N (F (F (H b8)))) q2e
lemma q2g:U c9 ek 14 ek:=i1 h9 i2 (O (E (F (H b8)))) Xr
lemma q2h:V jt eo 11:=Z (N (E (F (H b8)))) Xl
lemma q2i:U c9 eo 14 eo:=i1 h9 i2 (O (G (E (H b8)))) q2h
lemma q2k:V 35433615393 dy 4:=Z (N (G (E (H b8)))) C5
lemma Xt:V jr et 7:=d7 (O (E (H j3))) (I (b5 (O (H (E (H b8)))) q2k) a4) (E (E p7))
lemma q2l:V oy ep 7:=Z (N (H (E (H b8)))) Xt
lemma M5:V mv dv 6:=Z (O (F (E (H b8)))) M3
lemma q2c:V 12845105 ea 4:=d7 (N (E (H j3))) a4 (O (G t7))
lemma Dr:V px dv 4:=Z (N (F (E (H b8)))) U9
lemma Xu:V uo ep 8:=d7 (O (G (F j3))) (I (b5 (O (E (E (H b8)))) q2c) (I (b5 (N (E (E (H b8)))) Dr) (I (b5 (N (E (E (H b8)))) U9) a4))) (O (N (G t7)))
lemma q2m:V 10226151 ep 8:=Z (O (G (G (F b8)))) Xu
lemma q2n:V s8 ep 10:=d7 (N (G (F j3))) (I q2l (I (b5 (N (E (E (H b8)))) M5) (I (b5 (N (E (E (H b8)))) M3) (I q2m a4)))) (N (N (G t7)))
lemma q2o:U c9 ep 14 ep:=i1 h9 i2 (N (G (G (F b8)))) q2n
lemma C6:c5 kg 5:=d5 (Z (O (H (G (F b8)))) (b6 A7))
lemma V9:V si dw 7:=Z (N (H (G (F b8)))) Xi
lemma M6:V pl dw 7:=Z (O (F (G (F b8)))) M4
lemma Xv:V wv dw 4:=Z (N (F (G (F b8)))) V3
lemma C7:V mq dz 4:=Z (O (E (G (F b8)))) C4
lemma q2p:V wr dz 4:=Z (N (E (G (F b8)))) C7
lemma q2q:V kd en 8:=d7 (a9 (O (F (G a8))) (E (G (G f0)))) (I (b5 (O (G (H (F b8)))) C7) (I (b5 (O (G (H (F b8)))) q2p) a4)) (O (H t7))
lemma q2r:U gm en 11 []:=c0 (a9 (N (F (G a8))) (G (H (G f0)))) (I (b7 4029 C6) (I (b5 (N (G (H (F b8)))) V9) (I (b5 (N (G (H (F b8)))) M6) (I (b5 (N (G (H (F b8)))) Xv) (I q2q a4))))) (O (N (H t7)))
lemma Dt:V uz dx 4:=Z (O (H (H (F b8)))) M0
lemma Xn:V mi dv 4:=d7 (O (H (F j3))) a4 (N (N (H t7)))
lemma V6:V so dv 4:=Z (N (H (H (F b8)))) Xn
lemma Dq:V mm dz 4:=Z (O (F (H (F b8)))) V6
lemma V7:V lq dz 4:=Z (N (F (H (F b8)))) Dq
lemma q2s:V 85217280 dx 4:=Z (O (E (H (F b8)))) V7
lemma q2t:V 340869120 dx 4:=Z (N (E (H (F b8)))) Dq
lemma Rg:V lq dx 4:=Z (O (G (F (F b8)))) C7
lemma Am:V vh dv 4:=Z (N (G (F (F b8)))) C5
lemma gT:V 335626260 dx 4:=Z (O (H (F (F b8)))) Am
lemma gU:V 85196805 dx 4:=Z (N (H (F (F b8)))) C5
lemma An:V ld dx 7:=Z (O (F (F (F b8)))) M4
set_option maxHeartbeats 0 in
lemma eB:a5 je yx zh gg oo 0x11a5294a4e74 9 [] Gf dx=true:=by decide +kernel
lemma Ao:V je dx 9:=d7 (N (H (F j3))) (I Dt (I (b7 4079 V0) (I (b7 4079 A7) (I q2s (I q2t (I Rg (I gT (I gU (I An a4))))))))) eB
lemma Q8:V je dz 9:=Z (N (F (F (F b8)))) Ao
lemma Ap:V ix dz 9:=Z (O (E (F (F b8)))) Q8
lemma gV:U gm dz 11 [4032]:=c0 (a9 (N (F (G a8))) (H (H (G f0)))) (I Ap a4) (O (F t7))
lemma gW:U gm dz 11 []:=c7 4032 (N (E (F (F b8)))) q2r (c6 (O (G (E (F b8)))) gV)
lemma gY:V mj dx 6:=Z (N (G (E (F b8)))) M2
lemma Rh:V ln dx 6:=Z (O (H (E (F b8)))) M3
set_option maxHeartbeats 0 in
lemma eC:a5 jk yo 69566464 ie ig 0x8c673 8 [] Gh dx=true:=by decide +kernel
lemma B6:V jk dx 8:=d7 (a9 (O (E (G a8))) (F (H (G f0)))) (I Rg (I Dt (I gY (I Rh a4)))) eC
lemma E7:V lg dx 8:=Z (N (H (E (F b8)))) B6
lemma gZ:U gm ej 11 [fv]:=c0 (a9 (N (F (G a8))) (E (H (G f0)))) (I (b5 (O (H (F (G b8)))) E7) a4) (O (N (F t7)))
lemma hE:U gm ek 11 [fy,fv]:=c0 (a9 (N (F (G a8))) (G (F (G f0)))) (I Xq a4) (N (N (F t7)))
lemma E8:V kc dv 6:=Z (O (F (E (F b8)))) C8
lemma hH:V tp dv 6:=Z (N (F (E (F b8)))) E8
lemma hI:V xv dv 6:=Z (O (E (E (F b8)))) C8
lemma I9:V lc dv 8:=d7 (O (F (F j3))) (I Am (I hH (I hI a4))) (G (E t7))
lemma Aq:V s2 ei 8:=Z (N (E (E (F b8)))) I9
lemma hJ:V jm ei 8:=Z (O (G (G (E b8)))) Aq
lemma hQ:U jm fq 8 []:=t5 [] (b5 (N (G (G (E b8)))) hJ)
lemma hU:U jm es 8 [fx]:=c0 (a9 (N (E (G a8))) (H (F (G f0)))) (I h8 a4) (H (E t7))
lemma Ri:V ua fk 7:=d7 (N (F (F j3))) a4 (F (E t7))
lemma hV:V mw fl 7:=Z (O (H (G (E b8)))) Ri
lemma hW:U jm fl 8 [fx,gh]:=c0 (a9 (N (E (G a8))) (F (F (G f0)))) (I hV a4) (E (E t7))
lemma Q9:V kg ed 6:=Z (N (H (G (E b8)))) C8
lemma hX:V rp ed 6:=Z (O (F (G (E b8)))) Q9
lemma hY:U jm ed 8 [fx,fw,gh]:=c0 (a9 (N (E (G a8))) (E (F (G f0)))) (I Q9 (I hX a4)) (G (G p8))
lemma hZ:U jm ed 8 [fx,gh]:=c7 fw (N (F (G (E b8)))) hW (c6 (O (E (G (E b8)))) hY)
lemma iA:U jm ed 8 [fx]:=c7 gh (N (E (G (E b8)))) hU (c6 (O (G (H (E b8)))) hZ)
lemma iB:U jm ed 8 []:=c7 fx (N (G (H (E b8)))) hQ (c6 (O (H (H (E b8)))) iA)
lemma iC:V jm ed 8:=j8 iB
lemma J0:V ke ei 8:=Z (N (H (H (E b8)))) iC
lemma E9:V lp dv 8:=Z (O (F (H (E b8)))) J0
lemma R0:V mt ed 8:=Z (N (F (H (E b8)))) E9
lemma iD:U gm fm 11 [gc,fy,fv]:=c0 (a9 (N (F (G a8))) (G (E (G f0)))) (I (b5 (O (E (H (E b8)))) R0) a4) (H (G p8))
lemma Ar:V ou ec 4:=Z (N (E (H (E b8)))) M1
lemma Rk:V ot ec 4:=Z (O (G (F (E b8)))) Ar
lemma As:V ot ea 4:=Z (N (G (F (E b8)))) Rk
lemma R1:c5 ji 5:=m5 (O (E (F j3))) a4 (F (G p8))
lemma Au:c5 kx 5:=d5 (Z (O (H (F (E b8)))) (b6 R1))
lemma J1:c5 kp 5:=d5 (Z (N (H (F (E b8)))) (b6 Au))
lemma R2:c5 mv 5:=d5 (Z (O (F (F (E b8)))) (b6 J1))
lemma B7:c5 jn 5:=d5 (Z (N (F (F (E b8)))) (b6 R2))
lemma Aw:c5 ln 5:=d5 (Z (O (E (F (E b8)))) (b6 B7))
lemma J4:V jk eb 7:=d7 (a9 (O (E (G a8))) (H (E (G f0)))) (I (b7 3583 Aw) a4) (E (G p8))
lemma Rl:V lg ea 7:=Z (N (E (F (E b8)))) J4
lemma iE:V kd ea 8:=d7 (a9 (O (F (G a8))) (F (E (G f0)))) (I As (I Rl a4)) (G (H p8))
lemma Rm:V wc dw 7:=Z (O (G (E (E b8)))) G1
lemma Rn:V vy dw 7:=Z (N (G (E (E b8)))) G1
lemma Ro:V pc dw 8:=Z (O (H (E (E b8)))) Xk
lemma iH:U gm eo 11 [gc,fy,gi,fv]:=c0 (a9 (N (F (G a8))) (E (E (G f0)))) (I (b5 (N (H (E (E b8)))) iE) (I (b5 (O (F (E (E b8)))) Rm) (I (b5 (O (F (E (E b8)))) Rn) (I (b5 (O (F (E (E b8)))) Ro) a4)))) (H (H p8))
lemma iI:U jb er 10 []:=c0 (a9 (O (G (H a8))) (G (G (H f0)))) (I (b5 (N (F (E (E b8)))) B6) a4) (F (H p8))
lemma Rp:V nn ex 7:=Z (O (E (E (E b8)))) Ri
lemma Ax:V vc em 7:=Z (N (E (E (E b8)))) Rp
lemma iJ:U jb em 10 [fy]:=c0 (a9 (O (G (H a8))) (H (G (H f0)))) (I Ax a4) (E (H p8))
lemma iK:U jb ef 10 [fz,fy]:=c0 (a9 (O (G (H a8))) (F (G (H f0)))) (I s0 a4) (G (F p8))
lemma R3:V rh dv 6:=d7 (N (E (F j3))) a4 (H (F p8))
lemma iM:V se dv 6:=Z (O (G (G (G b3)))) C8
lemma iN:V og dv 6:=Z (N (G (G (G b3)))) E8
lemma B8:V sk dv 8:=Z (O (H (G (G b3)))) I9
lemma R4:V ld dv 8:=Z (N (H (G (G b3)))) B8
lemma F0:V oc dv 9:=d7 (O (G (E j3))) (I R3 (I iM (I iN (I R4 a4)))) (F (F p8))
lemma iO:U jb el 10 [gc,fz,fy]:=c0 (a9 (O (G (H a8))) (E (G (H f0)))) (I (b5 (O (F (G (G b3)))) F0) a4) (E (F p8))
lemma Ay:c5 xv 5:=d5 (Z (N (F (G (G b3)))) (b6 C3))
lemma J2:c5 la 5:=d5 (Z (O (E (G (G b3)))) (b6 B7))
lemma J3:c5 nj 5:=d5 (Z (N (E (G (G b3)))) (b6 J2))
lemma J5:c5 sc 5:=d5 (Z (O (G (H (G b3)))) (b6 J3))
lemma Az:c5 pw 5:=d5 (Z (N (G (H (G b3)))) (b6 J5))
lemma R5:c5 rt 6:=m5 (N (G (E j3))) (I Az a4) (G (E p8))
lemma F1:c5 vf 6:=d5 (Z (O (H (H (G b3)))) (b6 R5))
lemma Ba:c5 ux 6:=d5 (Z (N (H (H (G b3)))) (b6 F1))
lemma Rq:c5 yk 6:=d5 (Z (O (F (H (G b3)))) (b6 Ba))
lemma J6:c5 od 5:=d5 (Z (N (F (H (G b3)))) (b6 C3))
lemma iQ:c5 tp 5:=d5 (Z (O (E (H (G b3)))) (b6 V0))
set_option maxHeartbeats 0 in
lemma eD:a5 ks 402670850 100770460 ia it 0x1294632 8 [] Hc a3=true:=by decide +kernel
lemma t6:c5 ks 8:=m5 (O (H (E j3))) (I Ay (I Rq (I Ba (I J6 (I iQ a4))))) eD
lemma Rr:c5 yi 8:=d5 (Z (N (E (H (G b3)))) (b6 t6))
lemma B9:c5 lr 8:=d5 (Z (O (G (F (G b3)))) (b6 t6))
lemma Rs:c5 yz 8:=d5 (Z (N (G (F (G b3)))) (b6 B9))
lemma Xo:V xx ea 4:=Z (O (H (F (G b3)))) V7
lemma At:V uy eb 4:=Z (N (H (F (G b3)))) Xo
lemma iR:V 234938368 eb 4:=Z (O (F (F (G b3)))) C5
lemma Rt:c5 se 5:=d5 (Z (N (F (F (G b3)))) (b6 J6))
lemma iS:c5 oc 7:=m5 (N (H (E j3))) (I Rt a4) (H (E p8))
set_option maxHeartbeats 0 in
lemma eE:a5 jb tm tu gj io 0x255ac632 10 [63,gc,fz,fy] He eb=true:=by decide +kernel
lemma iT:U jb eb 10 [63,gc,fz,fy]:=c0 (a9 (O (G (H a8))) (G (H (H f0)))) (I J4 (I (b7 3583 Rr) (I (b7 3583 Rs) (I At (I iR (I (b7 3583 iS) a4)))))) eE
lemma iU:U jb eb 10 [gc,fz,fy]:=c7 63 (O (E (F (G b3)))) iO (c6 (N (E (F (G b3)))) iT)
lemma iV:U jb eb 10 [fz,fy]:=c7 gc (O (G (E (G b3)))) iK (c6 (N (G (E (G b3)))) iU)
lemma iW:U jb eb 10 [fy]:=c7 fz (O (H (E (G b3)))) iJ (c6 (N (H (E (G b3)))) iV)
lemma iX:U jb eb 10 []:=c7 fy (O (F (E (G b3)))) iI (c6 (N (F (E (G b3)))) iW)
lemma R6:V jb eb 10:=j8 iX
lemma iY:V 59993190400 ea 10:=Z (O (E (E (G b3)))) R6
lemma iZ:U gm ea 11 [4032,gc,fy,gi,fv]:=c0 (a9 (N (F (G a8))) (H (H (H f0)))) (I iY a4) (F (E p8))
lemma jA:U gm ea 11 [gc,fy,gi,fv]:=c7 4032 (N (E (E (G b3)))) iH (c6 (O (G (G (H b3)))) iZ)
lemma jB:U gm ea 11 [gc,fy,fv]:=c7 gi (N (G (G (H b3)))) iD (c6 (O (H (G (H b3)))) jA)
lemma jC:U gm ea 11 [fy,fv]:=c7 gc (N (H (G (H b3)))) hE (c6 (O (F (G (H b3)))) jB)
lemma jD:U gm ea 11 [fv]:=c7 fy (N (F (G (H b3)))) gZ (c6 (O (E (G (H b3)))) jC)
lemma jE:U gm fj 11 [fv,fu]:=c0 (a9 (N (F (G a8))) (F (H (H f0)))) (I (b5 (N (E (G (H b3)))) E7) a4) (E (E p8))
lemma J8:V ix ee 9:=Z (O (G (H (H b3)))) Ao
lemma jF:U gm fp 11 [fy,fv,fu]:=c0 (a9 (N (F (G a8))) (E (H (H f0)))) (I (b5 (N (G (H (H b3)))) J8) a4) (O (G v7))
lemma Ru:V ko ed 9:=Z (O (H (H (H b3)))) F0
lemma jG:U gm fs 11 [fz,fy,fv,fu]:=c0 (a9 (N (F (G a8))) (G (F (H f0)))) (I (b5 (N (H (H (H b3)))) Ru) a4) (O (N (G v7)))
lemma Rv:V ou eh 4:=Z (O (F (H (H b3)))) Ar
lemma jH:V wr eh 4:=Z (N (F (H (H b3)))) U8
lemma jI:V kd fa 8:=d7 (a9 (O (F (G a8))) (H (F (H f0)))) (I (b5 (O (E (H (H b3)))) Rv) (I (b5 (O (E (H (H b3)))) jH) a4)) (N (N (G v7)))
lemma jJ:V 23991510400 dw 7:=Z (N (E (H (H b3)))) G1
lemma jK:U gm fa 11 [fz,fy,gi,fv,fu]:=c0 (a9 (N (F (G a8))) (F (F (H f0)))) (I (b7 3069 G0) (I (b5 (O (G (F (H b3)))) M6) (I jI (I (b5 (O (G (F (H b3)))) jJ) a4)))) (O (H v7))
lemma jL:V ix eh 9:=Z (N (G (F (H b3)))) J8
lemma jM:U gm eh 11 [4032,fz,fy,gi,fv,fu]:=c0 (a9 (N (F (G a8))) (E (F (H f0)))) (I jL a4) (O (N (H v7)))
lemma jN:U gm eh 11 [fz,fy,gi,fv,fu]:=c7 4032 (O (H (F (H b3)))) jK (c6 (N (H (F (H b3)))) jM)
lemma jO:U gm eh 11 [fz,fy,fv,fu]:=c7 gi (O (F (F (H b3)))) jG (c6 (N (F (F (H b3)))) jN)
lemma jP:U gm eh 11 [fy,fv,fu]:=c7 fz (O (E (F (H b3)))) jF (c6 (N (E (F (H b3)))) jO)
lemma jQ:U gm eh 11 [fv,fu]:=c7 fy (O (G (E (H b3)))) jE (c6 (N (G (E (H b3)))) jP)
lemma R7:V ke dw 7:=Z (O (H (E (H b3)))) V9
lemma jR:U jl dw 9 []:=c0 (a9 (N (G (H a8))) (G (E (H f0)))) (I M4 (I R7 a4)) (N (N (H v7)))
lemma R8:c5 sf 6:=m5 (O (F (E j3))) a4 (O (F v7))
lemma Bc:c5 zl 5:=d5 (Z (N (H (E (H b3)))) (b6 C6))
lemma Rw:c5 1863687 5:=d5 (Z (O (F (E (H b3)))) (b6 Bc))
lemma Rx:c5 yv 5:=d5 (Z (N (F (E (H b3)))) (b6 A7))
lemma Ry:c5 yq 6:=d5 (Z (O (E (E (H b3)))) (b6 R8))
lemma R9:c5 je 8:=m5 (N (F (E j3))) (I R8 (I A7 (I Rw (I Rx (I Ry (I V0 a4)))))) (O (N (F v7)))
lemma jS:U jl a3 9 [4032]:=c0 (a9 (N (G (H a8))) (H (E (H f0)))) (I (b6 R9) a4) (N (N (F v7)))
lemma jT:U jl a3 9 []:=c7 4032 (N (E (E (H b3)))) jR (c6 (O (G (E (F b8)))) jS)
lemma Bd:c5 jl 9:=d5 (j8 jT)
lemma jU:c5 kf 9:=d5 (Z (O (G (G (F b3)))) (b6 Bd))
lemma S0:c5 ms 8:=d5 (Z (N (G (G (F b3)))) (b6 t6))
lemma Be:c5 lv 5:=d5 (Z (O (H (G (F b3)))) (b6 C6))
lemma J7:c5 og 5:=d5 (Z (N (H (G (F b3)))) (b6 J6))
lemma S1:c5 ts 5:=d5 (Z (O (F (G (F b3)))) (b6 A7))
lemma S2:c5 sd 6:=m5 (O (E (E j3))) a4 (O (E v7))
lemma Bf:c5 tk 9:=m5 (N (E (E j3))) (I C3 (I J7 (I S1 (I S2 (I t6 a4))))) (O (N (E v7)))
lemma S3:c5 tj 9:=d5 (Z (N (F (G (F b3)))) (b6 Bf))
lemma Rz:c5 vj 9:=d5 (Z (O (E (G (F b3)))) (b6 S3))
lemma Bg:c5 sv 9:=d5 (Z (N (E (G (F b3)))) (b6 Rz))
lemma Ds:c5 sy 5:=d5 (Z (O (G (H (F b3)))) (b6 C3))
lemma Bh:c5 s3 5:=d5 (Z (N (G (H (F b3)))) (b6 y5))
lemma S4:c5 mg 5:=d5 (Z (O (H (H (F b3)))) (b6 y5))
lemma y3:c5 ky 5:=d5 (Z (N (H (H (F b3)))) (b6 S4))
lemma J9:c5 me 5:=d5 (Z (O (F (H (F b3)))) (b6 y3))
lemma Bi:c5 lw 5:=d5 (Z (N (F (H (F b3)))) (b6 J9))
lemma S5:c5 ro 5:=d5 (Z (O (E (H (F b3)))) (b6 Bi))
lemma jW:V rh dy 6:=Z (N (E (H (F b3)))) R3
lemma Sa:V vm dy 6:=Z (O (G (F (F b3)))) jW
lemma jX:U ir dy 9 []:=c0 (a9 (O (H (H a8))) (F (E (H f0)))) (I (b7 4091 Ds) (I (b7 4091 Bh) (I (b7 4091 S5) (I M0 (I Sa a4))))) (N (N (E v7)))
lemma Bj:c5 s5 5:=d5 (Z (N (G (F (F b3)))) (b6 G0))
lemma Rj:c5 wf 5:=d5 (Z (O (H (F (F b3)))) (b6 G0))
lemma Sb:V mm ee 4:=Z (N (H (F (F b3)))) M0
lemma jY:U ir ee 9 [gc]:=c0 (a9 (O (H (H a8))) (E (E (H f0)))) (I (b7 4087 Bj) (I (b7 4087 Rj) (I (b7 4087 G0) (I Sb a4)))) (O (G r4))
lemma jZ:V pc ed 9:=Z (O (F (F (F b3)))) F0
lemma kA:U ir ed 9 [gc,fz]:=c0 (a9 (O (H (H a8))) (G (G (F f0)))) (I jZ a4) (O (N (G r4)))
lemma kB:U ir dw 9 [gc,fz,gi]:=c0 (a9 (O (H (H a8))) (H (G (F f0)))) (I Ro (I (b7 4093 S5) a4)) (N (N (G r4)))
lemma S6:c5 pm 4:=m5 (O (G (G j4))) a4 (G (H r4))
lemma Sc:c5 wh 4:=d5 (Z (N (F (F (F b3)))) (b6 S6))
lemma kC:c5 22554169344 4:=d5 (Z (O (E (F (F b3)))) (b6 Sc))
set_option maxHeartbeats 0 in
lemma eF:a5 ir sl ri gl ig 0xa4e73 9 [4032,gc,fz,gi] Hy a3=true:=by decide +kernel
lemma kD:U ir a3 9 [4032,gc,fz,gi]:=c0 (a9 (O (H (H a8))) (F (G (F f0)))) (I (b6 S5) (I (b6 Bj) (I (b6 V5) (I (b6 kC) a4)))) eF
lemma kE:U ir a3 9 [gc,fz,gi]:=c7 4032 (N (E (E (H b3)))) kB (c6 (N (E (F (F b3)))) kD)
lemma kF:U ir a3 9 [gc,fz]:=c7 gi (O (G (E (F b3)))) kA (c6 (N (G (E (F b3)))) kE)
lemma kG:U ir a3 9 [gc]:=c7 fz (O (H (E (F b3)))) jY (c6 (N (H (E (F b3)))) kF)
lemma kH:U ir a3 9 []:=c7 gc (O (F (E (F b3)))) jX (c6 (N (F (E (F b3)))) kG)
lemma S7:c5 ir 9:=d5 (j8 kH)
lemma kI:V lq ec 4:=Z (O (E (E (F b3)))) V7
lemma Sd:V mx dz 6:=Z (N (E (E (F b3)))) M3
lemma Bk:V jj dz 6:=Z (O (G (G (E b3)))) Sd
lemma F2:V la ec 6:=Z (N (G (G (E b3)))) Bk
lemma Se:V mj ec 6:=Z (O (H (G (E b3)))) F2
lemma Sf:V ln ec 6:=Z (N (H (G (E b3)))) F2
lemma S8:V jk ec 8:=d7 (a9 (O (E (G a8))) (E (G (F f0)))) (I kI (I Se (I Sf a4))) (H (H r4))
lemma S9:V lg ec 8:=Z (O (F (G (E b3)))) S8
lemma Sg:V mq ec 4:=Z (N (F (G (E b3)))) C7
lemma Bl:V jn dx 6:=Z (O (E (G (E b3)))) V1
lemma Bm:V te dx 7:=d7 (N (G (G j4))) (I Bl a4) (F (H r4))
lemma kJ:V 886263040 ec 7:=Z (N (E (G (E b3)))) Bm
lemma Sh:V ny ec 7:=Z (O (G (H (E b3)))) Bm
lemma Si:V kd ec 9:=d7 (a9 (O (F (G a8))) (G (H (F f0)))) (I S9 (I Sg (I Ar (I kJ (I Sh a4))))) (E (H r4))
lemma kK:U gm ec 11 [fv,ga,fu]:=c0 (a9 (N (F (G a8))) (H (H (F f0)))) (I (b7 3839 jU) (I (b7 3839 S0) (I (b7 3839 Be) (I (b7 3839 Bg) (I (b7 3839 S7) (I Si a4)))))) (O (F r4))
lemma Sj:V lk ei 8:=Z (N (G (H (E b3)))) E9
lemma kL:U gm ei 11 [fv,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (F (H (F f0)))) (I (b7 3967 S7) (I Ya (I Sj a4))) (O (N (F r4)))
lemma kM:U gm dx 11 [fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (E (H (F f0)))) (I E7 a4) (N (N (F r4)))
lemma kN:U gm ee 11 [fy,fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (G (F (F f0)))) (I J8 a4) (G (E r4))
lemma T0:c5 ny 6:=d5 (Z (O (H (H (E b3)))) (b6 S2))
set_option maxHeartbeats 0 in
lemma eG:a5 gm jg iw gk it 0x139ce34 11 [fz,fy,fv,fx,fw,ga,fu] Ig dw=true:=by decide +kernel
lemma kO:U gm dw 11 [fz,fy,fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (H (F (F f0)))) (I (b7 4093 T0) (I (b7 4093 S7) (I M6 (I Rm (I Rn a4))))) eG
lemma kP:U gm ed 11 [4032,fz,fy,fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (F (F (F f0)))) (I R0 a4) (H (E r4))
lemma Sk:V ix dx 9:=Z (N (H (H (E b3)))) Ap
lemma Bn:V je dy 9:=Z (O (F (H (E b3)))) Sk
lemma Sl:V ix dy 9:=Z (N (F (H (E b3)))) Bn
lemma kQ:U gm dy 11 [4032,fz,fy,gi,fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (E (F (F f0)))) (I Sl a4) (F (E r4))
lemma Sm:c5 wm 6:=d5 (Z (O (E (H (E b3)))) (b6 R8))
lemma kR:c5 ix 8:=d5 (Z (N (E (H (E b3)))) (b6 R9))
lemma kS:c5 119275968 4:=d5 (Z (O (G (F (E b3)))) (b6 S6))
lemma Bo:c5 183084 4:=d5 (Z (N (G (F (E b3)))) (b6 kS))
lemma Sn:c5 yu 4:=d5 (Z (O (H (F (E b3)))) (b6 Bo))
lemma jV:c5 20401173696 5:=d5 (Z (N (H (F (E b3)))) (b6 C3))
lemma K0:c5 pf 8:=d5 (Z (O (F (F (E b3)))) (b6 S0))
set_option maxHeartbeats 0 in
lemma eH:a5 gm jg iw gk pp 0x232ad6b2b56b595294 11 [4032,gc,fz,fy,gi,fv,fx,fw,ga,fu] Ij a3=true:=by decide +kernel
lemma kT:U gm a3 11 [4032,gc,fz,fy,gi,fv,fx,fw,ga,fu]:=c0 (a9 (N (F (G a8))) (G (E (F f0)))) (I (b6 Sm) (I (b6 Ry) (I (b6 R5) (I (b6 kR) (I (b6 C6) (I (b6 Az) (I (b6 J5) (I (b6 Sn) (I (b6 S0) (I (b6 jV) (I (b6 Bj) (I (b6 Be) (I (b6 K0) (I (b6 S7) a4)))))))))))))) eH
lemma kU:U gm a3 11 [4032,fz,fy,gi,fv,fx,fw,ga,fu]:=c7 gc (O (F (E (F b3)))) kQ (c6 (N (F (F (E b3)))) kT)
lemma kV:U gm a3 11 [4032,fz,fy,fv,fx,fw,ga,fu]:=c7 gi (O (G (E (F b3)))) kP (c6 (O (E (F (E b3)))) kU)
lemma kW:U gm a3 11 [fz,fy,fv,fx,fw,ga,fu]:=c7 4032 (N (E (E (H b3)))) kO (c6 (N (E (F (E b3)))) kV)
lemma kX:U gm a3 11 [fy,fv,fx,fw,ga,fu]:=c7 fz (O (H (E (F b3)))) kN (c6 (O (G (E (E b3)))) kW)
lemma kY:U gm a3 11 [fv,fx,fw,ga,fu]:=c7 fy (N (G (E (E b3)))) kM (c6 (O (H (E (E b3)))) kX)
lemma kZ:U gm a3 11 [fv,fw,ga,fu]:=c7 fx (N (H (E (E b3)))) kL (c6 (O (F (E (E b3)))) kY)
lemma lA:U gm a3 11 [fv,ga,fu]:=c7 fw (N (F (E (E b3)))) kK (c6 (O (E (E (E b3)))) kZ)
lemma lB:U gm a3 11 [fv,fu]:=c7 ga (N (E (E (E b3)))) jQ (c6 (O (G (G (G a6)))) lA)
lemma lC:U gm a3 11 [fv]:=c7 fu (N (G (G (G a6)))) jD (c6 (O (H (G (G a6)))) lB)
lemma lD:U gm a3 11 []:=c7 fv (N (H (G (G a6)))) gW (c6 (O (F (G (G a6)))) lC)
lemma T1:c5 gm 11:=d5 (j8 lD)
lemma lE:U ib ej 9 []:=c0 (a9 (N (H (H a8))) (H (E (F f0)))) (I Dl a4) (E (E r4))
lemma So:V ky dy 6:=Z (N (F (G (G a6)))) Q9
lemma Sp:V 149796 dy 4:=Z (O (E (G (G a6)))) Xn
lemma lF:V ng ek 8:=d7 (O (H (G j4))) (I (b5 (N (H (F (H b8)))) So) (I (b5 (N (E (G (G a6)))) As) (I (b5 (N (H (F (H b8)))) Sp) a4))) (G (G p9))
lemma Sq:V xy ew 8:=Z (O (G (H (G a6)))) lF
lemma lG:U ib ew 9 [fu]:=c0 (a9 (N (H (H a8))) (F (E (F f0)))) (I Sq a4) (H (G p9))
lemma Bp:V mz dx 7:=d7 (N (H (G j4))) a4 (F (G p9))
lemma lH:U ib ev 9 [fx,fu]:=c0 (a9 (N (H (H a8))) (E (E (F f0)))) (I (b5 (N (G (H (G a6)))) An) (I (b5 (N (G (H (G a6)))) Bp) (I (b5 (O (H (H (G a6)))) Bk) a4))) (E (G p9))
lemma lI:V px dx 4:=Z (N (H (H (G a6)))) Dr
set_option maxHeartbeats 0 in
lemma eI:a5 ib ru su gg ig 0xa4e31 9 [fv,fx,fu] Ip dx=true:=by decide +kernel
lemma lJ:U ib dx 9 [fv,fx,fu]:=c0 (a9 (N (H (H a8))) (G (G (E f0)))) (I An (I Bp (I Dm (I lI a4)))) eI
lemma lK:U ib dx 9 [fx,fu]:=c7 fv (O (F (H (G a6)))) lH (c6 (N (F (H (G a6)))) lJ)
lemma lL:U ib dx 9 [fu]:=c7 fx (O (E (H (G a6)))) lG (c6 (N (E (H (G a6)))) lK)
lemma lM:U ib dx 9 []:=c7 fu (O (G (F (G a6)))) lE (c6 (N (G (F (G a6)))) lL)
lemma K1:V ib dx 9:=j8 lM
lemma Sr:V gy ea 9:=Z (O (H (F (G a6)))) K1
lemma lN:V md eo 8:=Z (N (H (F (G a6)))) Dk
lemma lO:U gy eo 9 []:=c0 (a9 (O (F (H a8))) (H (G (E f0)))) (I lN a4) (G (H p9))
lemma lP:V vd fg 7:=Z (O (F (F (G a6)))) s0
lemma lQ:U gy fg 9 [fu]:=c0 (a9 (O (F (H a8))) (F (G (E f0)))) (I lP a4) (H (H p9))
lemma lR:U gy eg 9 [fx,fu]:=c0 (a9 (O (F (H a8))) (E (G (E f0)))) (I s1 a4) (F (H p9))
lemma lS:U ib ep 9 []:=c0 (a9 (N (H (H a8))) (G (H (E f0)))) (I Xu a4) (E (H p9))
lemma lT:U ib dv 9 [fu]:=c0 (a9 (N (H (H a8))) (H (H (E f0)))) (I R4 a4) (G (F p9))
lemma lU:U ib dv 9 []:=c7 fu (N (F (F (G a6)))) lS (c6 (N (G (F (G a6)))) lT)
lemma lV:V ib dv 9:=j8 lU
lemma Ss:V gy ec 9:=Z (O (E (F (G a6)))) lV
lemma lW:U gy fd 9 [fx,gh,fu]:=t5 [fx,gh,fu] (b5 (N (E (F (G a6)))) Ss)
lemma lX:V 2470 dw 4:=Z (O (G (E (G a6)))) Di
lemma T2:V lh dw 4:=Z (N (G (E (G a6)))) C4
lemma Sv:V ze dw 4:=Z (O (H (E (G a6)))) V3
set_option maxHeartbeats 0 in
lemma eJ:a5 gy ni nl gg jp 21140 9 [fx,fw,gh,fu] Iv dw=true:=by decide +kernel
lemma lY:U gy dw 9 [fx,fw,gh,fu]:=c0 (a9 (O (F (H a8))) (F (H (E f0)))) (I lX (I T2 (I Sv a4))) eJ
lemma lZ:U gy dw 9 [fx,gh,fu]:=c7 fw (N (H (E (G a6)))) lW (c6 (O (F (E (G a6)))) lY)
lemma mA:U gy dw 9 [fx,fu]:=c7 gh (N (F (E (G a6)))) lR (c6 (O (E (E (G a6)))) lZ)
lemma mB:U gy dw 9 [fu]:=c7 fx (N (E (E (G a6)))) lQ (c6 (N (E (H (G a6)))) mA)
lemma mC:U gy dw 9 []:=c7 fu (O (G (G (H a6)))) lO (c6 (N (G (F (G a6)))) mB)
lemma Sw:V gy dw 9:=j8 mC
lemma Sx:V ib ea 9:=Z (N (G (G (H a6)))) Sw
lemma mD:U gr ej 9 []:=c0 (a9 (N (H (G a8))) (E (H (E f0)))) (I V4 a4) (H (F p9))
lemma Sy:V va ef 8:=d7 (O (F (G j4))) (I s0 a4) (F (F p9))
lemma mE:V mt eu 8:=Z (O (H (G (H a6)))) Sy
lemma mF:U gr eu 9 [fu]:=c0 (a9 (N (H (G a8))) (G (F (E f0)))) (I mE a4) (E (F p9))
lemma Bq:V mt ei 8:=Z (N (H (G (H a6)))) Aq
lemma mG:U gr ew 9 [fw,fu]:=c0 (a9 (N (H (G a8))) (H (F (E f0)))) (I (b5 (O (F (G (H a6)))) Bq) a4) (G (E p9))
lemma Sz:V ja ev 8:=Z (N (F (G (H a6)))) Do
lemma mH:U gr ev 9 [fx,fw,fu]:=c0 (a9 (N (H (G a8))) (F (F (E f0)))) (I Sz a4) (H (E p9))
lemma Br:c5 mx 5:=d5 (Z (O (E (G (H a6)))) (b6 R2))
lemma T3:c5 jj 5:=d5 (Z (N (E (G (H a6)))) (b6 Br))
lemma C0:c5 ja 7:=m5 (a9 (G (G a8)) (E (F (E f0)))) (I T3 (I R1 (I J9 (I A7 a4)))) (F (E p9))
lemma mI:V kp dx 6:=Z (O (G (H (H a6)))) M2
lemma mJ:U gr dx 9 [fv,fx,fw,fu]:=c0 (a9 (N (H (G a8))) (G (E (E f0)))) (I (b7 4079 C0) (I mI (I (b7 4079 y5) a4))) (E (E p9))
lemma mK:U gr dx 9 [fx,fw,fu]:=c7 fv (O (F (H (G a6)))) mH (c6 (N (G (H (H a6)))) mJ)
lemma mL:U gr dx 9 [fw,fu]:=c7 fx (O (E (H (G a6)))) mG (c6 (O (H (H (H a6)))) mK)
lemma mM:U gr dx 9 [fu]:=c7 fw (N (H (H (H a6)))) mF (c6 (O (F (H (H a6)))) mL)
lemma mN:U gr dx 9 []:=c7 fu (O (G (F (G a6)))) mD (c6 (N (G (F (G a6)))) mM)
lemma Bs:V gr dx 9:=j8 mN
lemma Ta:V oz ea 9:=Z (N (F (H (H a6)))) Bs
lemma Bt:V gr ea 9:=Z (O (E (H (H a6)))) Ta
lemma mO:V 783813550 ea 9:=Z (N (E (H (H a6)))) Sr
lemma Tc:c5 wj 7:=d5 (Z (O (G (F (H a6)))) (b6 C0))
lemma Bu:c5 oa 7:=d5 (Z (N (G (F (H a6)))) (b6 Tc))
lemma K2:c5 ph 7:=d5 (Z (O (H (F (H a6)))) (b6 Bu))
lemma Td:c5 we 7:=d5 (Z (N (H (F (H a6)))) (b6 K2))
lemma Te:V mb ec 6:=Z (O (F (F (H a6)))) C8
lemma mP:V nx ec 7:=d7 (N (F (G j4))) (I Te a4) (G (G q0))
lemma mQ:V tc ea 7:=Z (N (F (F (H a6)))) mP
lemma mR:V 9439524 ea 4:=Z (O (E (F (H a6)))) U8
lemma Tf:V sq dy 8:=d7 (O (E (G j4))) (I (b7 4091 Bh) (I Dp a4)) (H (G q0))
lemma mS:V 41886314535 ea 8:=Z (N (E (F (H a6)))) Tf
lemma C1:c5 mf 7:=d5 (Z (O (G (E (H a6)))) (b6 C0))
lemma Th:V sx dz 8:=d7 (N (E (G j4))) (I (b7 4031 C1) a4) (F (G q0))
lemma mU:V 37590284515 ea 8:=Z (N (G (E (H a6)))) Th
set_option maxHeartbeats 0 in
lemma eK:a5 oe 2148555106 39737761925 gl km 0x8c6b295254 10 [] Jg ea=true:=by decide +kernel
lemma Ti:V oe ea 10:=d7 (O (G (H j4))) (I (b7 2047 Rj) (I (b7 2047 K2) (I (b7 2047 Ds) (I (b7 2047 Td) (I mQ (I mR (I mS (I mU a4)))))))) eK
lemma mV:V nz ea 10:=Z (O (H (E (H a6)))) Ti
lemma Tj:V jn eu 7:=Z (N (H (E (H a6)))) G2
lemma mW:U iz eu 9 []:=c0 (a9 (N (F (H a8))) (H (E (E f0)))) (I Tj a4) (E (G q0))
lemma mX:V 201375756 dx 4:=Z (O (F (E (H a6)))) Am
lemma T4:V ng er 8:=d7 (N (G (H j4))) (I (b5 (N (F (E (E b8)))) Dj) (I (b5 (N (F (E (E b8)))) mX) a4)) (G (H q0))
lemma mY:U iz er 9 [fw]:=c0 (a9 (N (F (H a8))) (F (E (E f0)))) (I T4 a4) (H (H q0))
lemma mZ:V 688033833 dx 5:=Z (N (F (E (H a6)))) Xb
set_option maxHeartbeats 0 in
lemma eL:a5 nh 687872096 164361 ie 16 17 7 [] Jk dx=true:=by decide +kernel
lemma T5:V nh dx 7:=d7 (O (H (H j4))) (I mZ a4) eL
lemma nA:U iz ej 9 [fw,gh]:=c0 (a9 (N (F (H a8))) (E (E (E f0)))) (I (b5 (O (H (F (G b8)))) Bl) (I (b5 (O (H (F (G b8)))) T5) (I (b5 (N (H (G (H b8)))) V2) a4))) (F (H q0))
lemma nB:V kk dx 4:=Z (O (E (E (H a6)))) U9
lemma nC:V 620908544 dx 4:=Z (N (E (E (H a6)))) Rk
lemma gX:V 218157056 dx 4:=Z (O (G (G (F a6)))) M0
set_option maxHeartbeats 0 in
lemma eM:a5 iz uu wu gg io 0x234a5292 9 [fw,gh,fu] Jm dx=true:=by decide +kernel
lemma nD:U iz dx 9 [fw,gh,fu]:=c0 (a9 (N (F (H a8))) (G (G (G f1)))) (I Bl (I Dj (I nB (I nC (I gX (I T5 a4)))))) eM
lemma nE:U iz dx 9 [fw,gh]:=c7 fu (O (G (F (G a6)))) nA (c6 (N (G (G (F a6)))) nD)
lemma nF:U iz dx 9 [fw]:=c7 gh (O (H (G (F a6)))) mY (c6 (N (H (G (F a6)))) nE)
lemma nG:U iz dx 9 []:=c7 fw (N (H (H (H a6)))) mW (c6 (O (F (G (F a6)))) nF)
lemma T6:V iz dx 9:=j8 nG
lemma Tk:V iz ea 9:=Z (N (F (G (F a6)))) T6
lemma Tl:V uc ea 10:=d7 (N (H (H j4))) (I Tk a4) (E (H q0))
lemma nH:V 1039404925 ea 10:=Z (O (E (G (F a6)))) Tl
abbrev Fw:=l6 c9 jf Jo ea
abbrev dP:=w7 c9 jf kn gf nr
abbrev gL:List g7:=[⟨0,Nat.sub 0x2739ce94a5292 (f7 Fw),Fw⟩]
lemma eN:gL.all (dP 14)=true:=by decide +kernel
lemma nI:U c9 ea 14 ea:=x4 (a9 (O (E (H a8))) (H (G (G f1)))) (I (b7 2047 T1) (I Sr (I Sx (I Ta (I Bt (I mO (I mV (I Ti (I nH (I Tl a4)))))))))) eN
lemma Bw:V ke dv 8:=Z (N (E (G (F a6)))) I9
lemma y4:V pu dv 8:=Z (O (G (H (F a6)))) E9
lemma Tm:V yr dv 8:=Z (N (G (H (F a6)))) y4
lemma K3:V jl dv 11:=d7 (a9 (N (G (H a8))) (F (G (G f1)))) (I B8 (I Bw (I I9 (I E9 (I Tm (I y4 a4)))))) (G (F q0))
lemma K4:V kf ed 11:=Z (O (H (H (F a6)))) K3
lemma nJ:U c9 fs 14 fs:=i1 h9 i2 (N (H (H (F a6)))) (b5 (N (H (H (H b3)))) K4)
lemma nK:V 25082032128 ed 8:=Z (O (F (H (F a6)))) y4
lemma nL:V 24702185472 ed 8:=Z (N (F (H (F a6)))) y4
lemma nM:V lk ed 8:=Z (O (E (H (F a6)))) B8
lemma K5:V jz ec 8:=Z (N (E (H (F a6)))) y4
lemma Bx:V um dy 8:=Z (O (G (F (F a6)))) K5
lemma nN:V 771940398 dy 8:=Z (N (G (F (F a6)))) y4
lemma nO:V xg dy 10:=d7 (O (F (H j4))) (I Bx (I nN a4)) (H (F q0))
lemma nP:V 59992965175 ed 10:=Z (O (H (F (F a6)))) nO
lemma nQ:U ic fo 12 []:=c0 (a9 (N (E (H a8))) (E (G (G f1)))) (I (b5 (N (H (F (F a6)))) R0) (I (b5 (N (H (F (F a6)))) nK) (I (b5 (N (H (F (F a6)))) nL) (I (b5 (N (H (F (F a6)))) nM) (I (b5 (N (H (F (F a6)))) nP) (I (b5 (O (F (F (F a6)))) Th) (I (b7 3999 Sm) a4))))))) (F (F q0))
lemma T7:V tr dz 4:=Z (N (F (F (F a6)))) M1
set_option maxHeartbeats 0 in
lemma eO:a5 xt 827346978 110043157 gl iy 0x4a328dad6 11 [] Js ev=true:=by decide +kernel
lemma nR:V xt ev 11:=d7 (N (F (H j4))) (I (b5 (O (H (H (G a6)))) V7) (I (b5 (N (G (H (G a6)))) Dt) (I (b5 (O (H (H (G a6)))) T7) (I (b5 (N (G (H (G a6)))) Ao) (I (b5 (N (G (H (G a6)))) E7) (I (b5 (N (G (H (G a6)))) K1) (I Sz a4))))))) eO
lemma nS:U ic ev 12 [gi]:=c0 (a9 (N (E (H a8))) (G (H (G f1)))) (I nR a4) (E (F q0))
lemma nT:V nn ek 7:=Z (O (E (F (F a6)))) s0
lemma nU:U ik ek 9 []:=c0 (a9 (G (F a8)) (H (H (G f1)))) (I nT a4) (G (E q0))
lemma nV:V 5058579 fh 7:=Z (N (E (F (F a6)))) s0
lemma nW:U ik fh 9 [fu]:=c0 (a9 (G (F a8)) (F (H (G f1)))) (I nV a4) (H (E q0))
lemma nX:U ik et 9 [fx,fu]:=c0 (a9 (G (F a8)) (E (H (G f1)))) (I Xt a4) (F (E q0))
lemma Tn:V nn ff 7:=Z (O (G (E (F a6)))) h8
lemma nY:U ik ff 9 [fv,fx,fu]:=c0 (a9 (G (F a8)) (G (F (G f1)))) (I Tn a4) (E (E q0))
lemma nZ:V 8785953 dy 4:=Z (N (G (E (F a6)))) C5
set_option maxHeartbeats 0 in
lemma eP:a5 ik sn rm jc jp 19028 9 [fv,fx,ga,fu] Jy dy=true:=by decide +kernel
lemma oA:U ik dy 9 [fv,fx,ga,fu]:=c0 (a9 (G (F a8)) (H (F (G f1)))) (I nZ (I Xm (I Sa a4))) eP
lemma oB:U ik dy 9 [fv,fx,fu]:=c7 ga (O (H (E (F a6)))) nY (c6 (N (H (E (F a6)))) oA)
lemma oC:U ik dy 9 [fx,fu]:=c7 fv (O (F (E (F a6)))) nX (c6 (N (F (H (G a6)))) oB)
lemma oD:U ik dy 9 [fu]:=c7 fx (N (F (E (F a6)))) nW (c6 (N (E (H (G a6)))) oC)
lemma oE:U ik dy 9 []:=c7 fu (O (E (E (F a6)))) nU (c6 (N (G (F (G a6)))) oD)
lemma K6:V ik dy 9:=j8 oE
lemma To:V ik ee 9:=Z (N (E (E (F a6)))) K6
lemma oF:V 251659215 dv 8:=Z (O (G (G (E a6)))) y4
lemma oG:V lr dv 9:=d7 (O (E (H j4))) (I oF a4) (G (G q1))
lemma oH:V pg ee 9:=Z (N (G (G (E a6)))) oG
lemma oI:V nn fc 7:=Z (O (H (G (E a6)))) Rp
lemma oJ:U gq fc 9 []:=c0 (a9 (O (H (F a8))) (F (F (G f1)))) (I oI a4) (H (G q1))
lemma oK:V mf et 8:=Z (N (H (G (E a6)))) V4
lemma oL:U gq et 9 [fz]:=c0 (a9 (O (H (F a8))) (E (F (G f1)))) (I oK a4) (F (G q1))
lemma oM:V nn ey 7:=Z (O (F (G (E a6)))) s0
lemma oN:U gq ey 9 [gc,fz]:=c0 (a9 (O (H (F a8))) (G (E (G f1)))) (I oM a4) (E (G q1))
lemma Tp:V gq dx 9:=d7 (a9 (O (H (F a8))) (H (E (G f1)))) (I E7 a4) (G (H q1))
lemma oO:U gq ev 9 [63,gc,fz]:=t5 [63,gc,fz] (b5 (N (G (H (G a6)))) Tp)
lemma By:c5 oy 5:=d5 (Z (N (F (G (E a6)))) (b6 Bc))
set_option maxHeartbeats 0 in
lemma eQ:a5 gq lm mr gw jp 20113 9 [63,gc,fz,fy] Ke dz=true:=by decide +kernel
lemma Tq:U gq dz 9 [63,gc,fz,fy]:=c0 (a9 (O (H (F a8))) (F (E (G f1)))) (I (b7 4031 C1) (I T7 (I (b7 4031 By) a4))) eQ
lemma oP:U gq dz 9 [63,gc,fz]:=c7 fy (O (E (G (E a6)))) oO (c6 (N (E (G (E a6)))) Tq)
lemma oQ:U gq dz 9 [gc,fz]:=c7 63 (O (G (H (E a6)))) oN (c6 (N (G (H (E a6)))) oP)
lemma oR:U gq dz 9 [fz]:=c7 gc (O (H (H (E a6)))) oL (c6 (N (H (H (E a6)))) oQ)
lemma oS:U gq dz 9 []:=c7 fz (O (F (H (E a6)))) oJ (c6 (N (F (H (E a6)))) oR)
lemma K7:V gq dz 9:=j8 oS
lemma oT:U ic fc 12 [fy,gi]:=c0 (a9 (N (E (H a8))) (E (E (G f1)))) (I (b5 (O (E (H (E a6)))) To) (I (b5 (O (E (H (E a6)))) oH) (I (b5 (O (E (H (E a6)))) J8) (I (b5 (N (E (H (E a6)))) K7) (I (b5 (N (E (H (E a6)))) Q8) (I (b7 4023 V5) a4)))))) (H (H q1))
lemma Ca:V lp dz 7:=Z (O (G (F (E a6)))) V9
lemma oU:U gr ep 9 []:=t5 [] (b5 (O (E (E (H b8)))) Bt)
lemma Tr:V oy dv 6:=Z (N (G (F (E a6)))) E8
lemma Cb:c5 uw 5:=d5 (Z (O (H (F (E a6)))) (b6 J9))
lemma Ts:V rc dv 8:=Z (N (H (F (E a6)))) B8
lemma Tt:V js dv 9:=d7 (N (E (H j4))) (I Tr (I (b7 4094 Cb) (I V1 (I Ts a4)))) (F (H q1))
lemma oV:V gr ei 9:=Z (O (F (F (E a6)))) Tt
lemma oW:U gr fb 9 [fu]:=t5 [fu] (b5 (N (F (F (E a6)))) oV)
lemma oX:U gr ez 9 [fx,fu]:=c0 (a9 (N (H (G a8))) (G (G (H f1)))) (I (b5 (O (E (F (E a6)))) K5) a4) (E (H q1))
lemma oY:V ja ek 8:=d7 (a9 (G (G a8)) (H (G (H f1)))) (I V8 a4) (G (F q1))
lemma oZ:V ja ey 8:=Z (N (E (F (E a6)))) oY
lemma pA:U gr ey 9 [fx,fw,fu]:=c0 (a9 (N (H (G a8))) (F (G (H f1)))) (I oZ a4) (H (F q1))
lemma pB:U gr dv 9 [fv,fx,fw,fu]:=c0 (a9 (N (H (G a8))) (E (G (H f1)))) (I V1 (I E8 (I G1 a4))) (F (F q1))
lemma pC:U gr dv 9 [fx,fw,fu]:=c7 fv (O (G (E (E a6)))) pA (c6 (N (G (H (H a6)))) pB)
lemma pD:U gr dv 9 [fx,fu]:=c7 fw (N (G (E (E a6)))) oX (c6 (O (H (E (E a6)))) pC)
lemma pE:U gr dv 9 [fu]:=c7 fx (N (H (E (E a6)))) oW (c6 (N (E (H (G a6)))) pD)
lemma pF:U gr dv 9 []:=c7 fu (N (F (F (G a6)))) oU (c6 (N (G (F (G a6)))) pE)
lemma Cc:V gr dv 9:=j8 pF
lemma Tu:V gr dz 9:=Z (O (F (E (E a6)))) Cc
lemma pG:U ic et 12 [fz,fy,gi]:=c0 (a9 (N (E (H a8))) (G (H (H f1)))) (I (b5 (O (H (E (H b8)))) K6) (I (b5 (O (H (E (H b8)))) Sl) (I (b5 (N (F (E (E a6)))) K7) (I (b5 (O (H (E (H b8)))) Xg) (I (b7 4027 K0) (I (b5 (N (F (E (E a6)))) Ca) (I (b5 (N (F (E (E a6)))) Tu) a4))))))) (E (F q1))
lemma Bz:V js dx 9:=Z (O (E (E (E a6)))) Bs
lemma T8:V js dz 9:=Z (N (E (E (E a6)))) Bz
lemma pH:U ic ey 12 [gc,fz,fy,gi]:=c0 (a9 (N (E (H a8))) (H (H (H f1)))) (I (b5 (O (G (G (G b9)))) Tm) (I (b5 (O (G (G (G b9)))) E9) (I (b5 (O (G (G (G b9)))) R4) (I (b5 (O (G (G (G b9)))) y4) (I (b5 (N (G (G (G b9)))) K7) (I (b5 (N (G (G (G b9)))) T8) a4)))))) (G (E q1))
lemma Tv:V yg fb 8:=Z (O (H (G (G b9)))) T4
lemma pI:U jy fb 9 []:=c0 (a9 (N (H (F a8))) (F (H (H f1)))) (I Tv a4) (H (E q1))
lemma pJ:U jy ez 9 [fx]:=c0 (a9 (N (H (F a8))) (E (H (H f1)))) (I (b5 (O (E (F (E a6)))) K5) a4) (F (E q1))
lemma Tw:c5 wg 5:=d5 (Z (N (H (G (G b9)))) (b6 Au))
set_option maxHeartbeats 0 in
lemma eR:a5 jy wy wi nm jp 18003 9 [fx,fw] Kp dv=true:=by decide +kernel
lemma pK:U jy dv 9 [fx,fw]:=c0 (a9 (N (H (F a8))) (G (F (H f1)))) (I (b7 4094 Tw) (I M5 (I G1 a4))) eR
lemma pL:U jy dv 9 [fx]:=c7 fw (N (G (E (E a6)))) pJ (c6 (O (F (G (G b9)))) pK)
lemma pM:U jy dv 9 []:=c7 fx (N (H (E (E a6)))) pI (c6 (O (H (H (E b8)))) pL)
lemma Tx:V jy dv 9:=j8 pM
lemma pN:V 922972215 dz 9:=Z (N (F (G (G b9)))) Tx
lemma pO:V md ep 8:=Z (O (E (G (G b9)))) Dk
lemma pP:U gy ep 9 []:=c0 (a9 (O (F (H a8))) (H (F (H f1)))) (I pO a4) (E (E q1))
lemma pQ:U gy fb 9 [fu]:=c0 (a9 (O (F (H a8))) (F (F (H f1)))) (I Tv a4) (G (G q2))
lemma pR:V mv ez 7:=Z (N (E (G (G b9)))) V8
lemma pS:U gy ez 9 [fx,fu]:=c0 (a9 (O (F (H a8))) (E (F (H f1)))) (I pR a4) (H (G q2))
lemma pT:V lu el 7:=Z (O (G (H (G b9)))) s0
lemma pU:U gy el 9 [fx,fw,fu]:=c0 (a9 (O (F (H a8))) (G (E (H f1)))) (I pT a4) (F (G q2))
set_option maxHeartbeats 0 in
lemma eS:a5 gy ni nl gg 528 626 9 [fx,fw,gh,fu] Ku dv=true:=by decide +kernel
lemma pV:U gy dv 9 [fx,fw,gh,fu]:=c0 (a9 (O (F (H a8))) (H (E (H f1)))) (I M5 (I (b7 4094 J9) a4)) eS
lemma pW:U gy dv 9 [fx,fw,fu]:=c7 gh (N (G (H (G b9)))) pU (c6 (O (H (H (G b9)))) pV)
lemma pX:U gy dv 9 [fx,fu]:=c7 fw (N (G (E (E a6)))) pS (c6 (O (H (E (E a6)))) pW)
lemma pY:U gy dv 9 [fu]:=c7 fx (N (H (E (E a6)))) pQ (c6 (N (E (H (G a6)))) pX)
lemma pZ:U gy dv 9 []:=c7 fu (N (F (F (G a6)))) pP (c6 (N (G (F (G a6)))) pY)
lemma Cd:V gy dv 9:=j8 pZ
lemma Ty:V ib eh 9:=Z (N (H (H (G b9)))) Cd
lemma Ce:V ib dz 9:=Z (O (F (H (G b9)))) Ty
lemma qA:V ik dz 9:=Z (N (F (H (G b9)))) K6
lemma qB:V vi dz 10:=d7 (O (G (F j4))) (I qA a4) (E (G q2))
lemma Tz:V jr dz 6:=Z (O (E (H (G b9)))) Dp
lemma Cf:c5 s4 5:=d5 (Z (N (E (H (G b9)))) (b6 G0))
lemma Xs:V wk dz 4:=Z (O (G (F (G b9)))) C5
lemma qC:V ko dz 8:=d7 (N (G (F j4))) (I T7 (I (b7 4031 Cf) (I Xs a4))) (G (H q2))
lemma Ua:c5 xw 7:=d5 (Z (N (G (F (G b9)))) (b6 C1))
lemma qD:c5 rx 5:=d5 (Z (O (H (F (G b9)))) (b6 y3))
lemma Ub:c5 yj 6:=d5 (Z (N (H (F (G b9)))) (b6 R5))
lemma Uc:c5 ud 8:=m5 (O (H (F j4))) (I Ua (I Aw (I y3 (I qD (I Ub a4))))) (H (H q2))
lemma T9:c5 jq 8:=d5 (Z (O (F (F (G b9)))) (b6 Uc))
lemma Ud:c5 pb 8:=d5 (Z (N (F (F (G b9)))) (b6 T9))
set_option maxHeartbeats 0 in
lemma eT:a5 ic rf pa iq xo xn 12 [63,gc,fz,fy,gi] Ky dz=true:=by decide +kernel
lemma qE:U ic dz 12 [63,gc,fz,fy,gi]:=c0 (a9 (N (E (H a8))) (F (E (H f1)))) (I pN (I Ap (I K7 (I Ce (I T8 (I Q8 (I qB (I Tz (I Ca (I qC (I (b7 4031 Ud) (I (b7 4031 K0) (I Xs (I T7 (I Xh (I Dq (I (b7 4031 V5) (I (b7 4031 Cf) a4)))))))))))))))))) eT
lemma qF:U ic dz 12 [gc,fz,fy,gi]:=c7 63 (O (G (H (E a6)))) pH (c6 (O (E (F (G b9)))) qE)
lemma qG:U ic dz 12 [fz,fy,gi]:=c7 gc (O (H (H (E a6)))) pG (c6 (N (E (F (G b9)))) qF)
lemma qH:U ic dz 12 [fy,gi]:=c7 fz (O (F (H (E a6)))) oT (c6 (O (G (E (G b9)))) qG)
lemma qI:U ic dz 12 [gi]:=c7 fy (O (E (G (E a6)))) nS (c6 (N (G (E (G b9)))) qH)
lemma qJ:U ic dz 12 []:=c7 gi (O (H (E (G b9)))) nQ (c6 (N (H (E (G b9)))) qI)
lemma K8:V ic dz 12:=j8 qJ
lemma U0:V ic eh 12:=Z (O (F (E (G b9)))) K8
lemma qK:U c9 fj 14 fj:=i1 h9 i2 (N (F (E (G b9)))) (b5 (O (E (E (G b9)))) U0)
lemma qL:U c9 fp 14 fp:=i1 h9 i2 (N (E (E (G b9)))) (b5 (O (G (G (H b9)))) U0)
lemma qM:U c9 ff 14 ff:=i1 h9 i2 (N (G (G (H b9)))) (b5 (O (H (G (H b9)))) U0)
lemma qN:V 786627 dw 4:=Z (N (H (G (H b9)))) V3
lemma Cg:V so dz 4:=Z (O (F (G (H b9)))) M1
lemma qO:V ug en 8:=Z (N (F (G (H b9)))) Dl
lemma Ue:c5 pk 5:=d5 (Z (O (E (G (H b9)))) (b6 y5))
set_option maxHeartbeats 0 in
lemma eU:a5 jq wx vq gg it 0x1395272 9 [] Kz dz=true:=by decide +kernel
lemma Ch:V jq dz 9:=d7 (N (H (F j4))) (I Bk (I (b7 4031 J1) (I M1 (I Tz (I (b7 4031 Ue) a4))))) eU
lemma qP:V rj dz 9:=Z (N (E (G (H b9)))) Ch
set_option maxHeartbeats 0 in
lemma eV:a5 jt 2151685218 52622729361 gj km 0x8d2d29d6d6 11 [] La en=true:=by decide +kernel
lemma Uf:V jt en 11:=d7 (O (F (F j4))) (I (b5 (N (G (H (F b8)))) qN) (I (b5 (O (G (H (F b8)))) Cg) (I (b7 4029 Ds) (I (b5 (N (G (H (F b8)))) M6) (I qO (I (b5 (N (G (H (F b8)))) Xv) (I (b5 (N (G (H (F b8)))) M2) (I (b5 (O (G (H (F b8)))) qP) a4)))))))) eV
lemma qQ:V jt fa 11:=Z (O (G (H (H b9)))) Uf
lemma qR:U c9 fa 14 fa:=i1 h9 i2 (N (G (H (H b9)))) qQ
lemma qS:U c9 fr 14 fr:=i1 h9 i2 (O (H (H (H b9)))) (b5 (N (H (H (H b9)))) K3)
lemma qT:U c9 eh 14 eh:=i1 h9 i2 (O (F (H (H b9)))) U0
lemma qU:V pd ef 11:=d7 (N (F (F j4))) (I Xa a4) (F (H q2))
lemma qV:V pd es 11:=Z (N (F (H (H b9)))) qU
lemma qW:U c9 es 14 es:=i1 h9 i2 (O (E (H (H b9)))) qV
lemma qX:U iv eg 10 []:=c0 (a9 (O (F (F a8))) (E (E (H f1)))) (I (b5 (N (E (H (H b9)))) Sw) a4) (E (H q2))
lemma qY:U iv ef 10 [4032]:=c0 (a9 (O (F (F a8))) (G (G (F f1)))) (I s0 a4) (G (F q2))
lemma qZ:U iv el 10 [4032,gc]:=c0 (a9 (O (F (F a8))) (H (G (F f1)))) (I (b5 (O (F (G (G b3)))) Cd) a4) (H (F q2))
lemma rA:U iv er 10 [63,4032,gc]:=c0 (a9 (O (F (F a8))) (F (G (F f1)))) (I T4 a4) (F (F q2))
lemma U1:V ry dy 6:=d7 (O (E (F j4))) a4 (E (F q2))
lemma Ci:V tf dy 8:=d7 (N (E (F j4))) (I (b7 4091 T3) (I U1 (I (b7 4091 F1) a4))) (G (E q2))
lemma K9:V nd eb 8:=Z (O (G (F (H b9)))) Ci
lemma U2:V my eb 8:=Z (N (G (F (H b9)))) K9
lemma Su:c5 ve 6:=d5 (Z (O (H (F (H b9)))) (b6 F1))
lemma rB:V lh eb 4:=Z (N (H (F (H b9)))) V6
lemma rC:c5 14683704 4:=d5 (Z (O (F (F (H b9)))) (b6 S6))
lemma Ug:c5 uk 6:=m5 (O (G (E j4))) a4 (H (E q2))
lemma rD:c5 13847860 6:=d5 (Z (N (F (F (H b9)))) (b6 Ug))
lemma rE:c5 15978300 7:=m5 (N (G (E j4))) (I rC (I Bo (I rD a4))) (F (E q2))
lemma Uh:c5 xp 7:=d5 (Z (O (E (F (H b9)))) (b6 rE))
set_option maxHeartbeats 0 in
lemma eW:a5 gy ni nl gg ig 0x94a52 8 [] Lk a3=true:=by decide +kernel
lemma Cj:c5 gy 8:=m5 (a9 (O (F (H a8))) (E (G (F f1)))) (I J9 (I R2 (I B7 (I y3 a4)))) eW
set_option maxHeartbeats 0 in
lemma eX:a5 iv td tv gl iy 0x46559d231 10 [63,4032,gc,fy] Ll eb=true:=by decide +kernel
lemma rF:U iv eb 10 [63,4032,gc,fy]:=c0 (a9 (O (F (F a8))) (G (H (F f1)))) (I U2 (I (b7 3583 t6) (I (b7 3583 y3) (I (b7 3583 Su) (I rB (I (b7 3583 Uh) (I (b7 3583 Cj) a4))))))) eX
lemma rG:U iv eb 10 [63,4032,gc]:=c7 fy (O (F (E (G b3)))) rA (c6 (N (E (F (H b9)))) rF)
lemma rH:U iv eb 10 [4032,gc]:=c7 63 (O (E (F (G b3)))) qZ (c6 (O (G (E (H b9)))) rG)
lemma rI:U iv eb 10 [4032]:=c7 gc (O (G (E (G b3)))) qY (c6 (N (G (E (H b9)))) rH)
lemma rJ:U iv eb 10 []:=c7 4032 (O (H (E (H b9)))) qX (c6 (O (G (E (F b8)))) rI)
lemma U3:V iv eb 10:=j8 rJ
lemma rK:V xf eb 11:=d7 (O (H (E j4))) (I U3 a4) (E (E q2))
lemma Ck:V ub eb 11:=Z (N (H (E (H b9)))) rK
lemma Cl:V js dy 9:=Z (O (F (E (H b9)))) Cc
lemma Ui:V js ea 9:=Z (N (F (E (H b9)))) Cl
lemma rL:V mx eo 6:=Z (O (E (E (H b9)))) Dn
lemma rM:V mv eo 6:=Z (N (E (E (H b9)))) Dn
lemma rN:V tg ea 7:=Z (O (G (G (F b9)))) Bm
lemma Cm:V nx dw 7:=d7 (N (H (E j4))) (I Xc a4) (G (G q3))
lemma Uj:V rz ea 7:=Z (N (G (G (F b9)))) Cm
lemma rO:U jo eo 9 []:=c0 (a9 (N (F (F a8))) (H (H (F f1)))) (I rL (I rM (I (b5 (N (H (E (E b8)))) rN) (I (b5 (N (H (E (E b8)))) Uj) a4)))) (H (G q3))
lemma rP:U jo ej 9 [4032]:=c0 (a9 (N (F (F a8))) (F (H (F f1)))) (I V4 a4) (F (G q3))
lemma rQ:U jo ek 9 [4032,fy]:=c0 (a9 (N (F (F a8))) (E (H (F f1)))) (I V8 a4) (E (G q3))
set_option maxHeartbeats 0 in
lemma eY:a5 jo ti tw gg jp 21042 9 [4032,gc,fy] Lr ea=true:=by decide +kernel
lemma rR:U jo ea 9 [4032,gc,fy]:=c0 (a9 (N (F (F a8))) (G (F (F f1)))) (I V2 (I Uj (I As a4))) eY
lemma rS:U jo ea 9 [4032,fy]:=c7 gc (N (H (G (H b3)))) rQ (c6 (O (H (G (F b9)))) rR)
lemma rT:U jo ea 9 [4032]:=c7 fy (N (F (G (H b3)))) rP (c6 (N (H (G (F b9)))) rS)
lemma rU:U jo ea 9 []:=c7 4032 (N (E (E (G b3)))) rO (c6 (O (G (E (F b8)))) rT)
lemma rV:V jo ea 9:=j8 rU
lemma rW:U gz ea 10 []:=c0 (a9 (O (E (F a8))) (H (F (F f1)))) (I Ui (I rV a4)) (G (H q3))
lemma Uk:V rc ei 8:=Z (O (F (G (F b9)))) J0
lemma rX:U gz ei 10 [fu]:=c0 (a9 (O (E (F a8))) (F (F (F f1)))) (I Uk (I J0 a4)) (H (H q3))
lemma Ul:c5 mb 5:=d5 (Z (N (F (G (F b9)))) (b6 y3))
lemma Um:V ul dv 9:=d7 (O (F (E j4))) (I (b7 4094 Ul) (I Dr (I I9 (I M5 a4)))) (F (H q3))
lemma rY:V 664537575 ec 9:=Z (O (E (G (F b9)))) Um
lemma rZ:V js ec 9:=Z (N (E (G (F b9)))) Tt
lemma sA:U gz ec 10 [fx,fu]:=c0 (a9 (O (E (F a8))) (E (F (F f1)))) (I rY (I rZ a4)) (E (H q3))
lemma eZ:a5 gz mh ml gn ig 0x94eb5 10 [fx,fw,fu] Lw en=true:=by decide +kernel
lemma sB:U gz en 10 [fx,fw,fu]:=c0 (a9 (O (E (F a8))) (G (E (F f1)))) (I (b5 (O (G (H (F b8)))) Cg) (I (b5 (O (G (H (F b8)))) C7) (I (b5 (O (G (H (F b8)))) Sd) (I (b5 (N (G (H (F b8)))) R7) a4)))) eZ
lemma sC:U gz dz 10 [4032,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (H (E (F f1)))) (I T8 a4) (G (F q3))
lemma sD:U gz dz 10 [fx,fw,fu]:=c7 4032 (N (E (F (F b8)))) sB (c6 (O (G (H (F b9)))) sC)
lemma sE:U gz dy 10 [fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (F (E (F f1)))) (I Cl a4) (H (F q3))
lemma sG:V 2275 dw 4:=Z (N (G (H (F b9)))) Di
lemma F3:V ra dw 7:=Z (O (H (H (F b9)))) Cm
lemma Cn:V tc dw 7:=Z (N (H (H (F b9)))) F3
lemma sF:c5 tg 6:=d5 (Z (O (F (H (F b9)))) (b6 T0))
lemma sI:c5 jo 8:=m5 (a9 (N (F (F a8))) (E (E (F f1)))) (I R2 (I S1 (I C0 (I Br (I sF a4))))) (F (F q3))
set_option maxHeartbeats 0 in
lemma fB:a5 gz mh ml gn io 0x23294ab3 10 [gc,fv,fx,fw,fu] Ma dw=true:=by decide +kernel
lemma sJ:U gz dw 10 [gc,fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (G (G (E f1)))) (I (b7 4093 T0) (I sG (I R7 (I F3 (I Cn (I (b7 4093 sI) a4)))))) fB
lemma Co:V uv ee 8:=Z (N (F (H (F b9)))) Bx
lemma sK:U gz ee 10 [4032,gc,fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (H (G (E f1)))) (I Co a4) (E (F q3))
lemma sL:U gz dx 10 [4032,gc,fz,fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (F (G (E f1)))) (I Bz a4) (G (E q3))
lemma sM:U gz dv 10 [4032,gc,fz,fy,fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (E (G (E f1)))) (I Bw a4) (H (E q3))
lemma sH:c5 rz 6:=d5 (Z (O (E (H (F b9)))) (b6 Ug))
lemma Tg:c5 vw 6:=d5 (Z (N (E (H (F b9)))) (b6 Rq))
set_option maxHeartbeats 0 in
lemma fC:a5 rn 2701134178 39829110917 gw km 0x8c65294a52 8 [] Me a3=true:=by decide +kernel
lemma Cp:c5 rn 8:=m5 (N (F (E j4))) (I Au (I C6 (I Tw (I J1 (I S1 (I Be (I sH (I Tg a4)))))))) fC
lemma Un:c5 14380470 8:=d5 (Z (O (G (F (F b9)))) (b6 Cp))
lemma sN:c5 s8 8:=d5 (Z (N (G (F (F b9)))) (b6 Un))
set_option maxHeartbeats 0 in
lemma fD:a5 gz mh ml gn nr 0x23295294a5294 10 [63,4032,gc,fz,fy,fv,fx,fw,fu] Mf a3=true:=by decide +kernel
lemma sO:U gz a3 10 [63,4032,gc,fz,fy,fv,fx,fw,fu]:=c0 (a9 (O (E (F a8))) (G (H (E f1)))) (I (b6 S4) (I (b6 J5) (I (b6 S1) (I (b6 R1) (I (b6 Cb) (I (b6 By) (I (b6 Br) (I (b6 C1) (I (b6 C0) (I (b6 sN) a4)))))))))) fD
lemma sP:U gz a3 10 [4032,gc,fz,fy,fv,fx,fw,fu]:=c7 63 (O (H (F (F b9)))) sM (c6 (N (H (F (F b9)))) sO)
lemma sQ:U gz a3 10 [4032,gc,fz,fv,fx,fw,fu]:=c7 fy (N (G (E (E b3)))) sL (c6 (O (F (F (F b9)))) sP)
lemma sR:U gz a3 10 [4032,gc,fv,fx,fw,fu]:=c7 fz (O (H (E (F b3)))) sK (c6 (N (F (F (F b9)))) sQ)
lemma sS:U gz a3 10 [gc,fv,fx,fw,fu]:=c7 4032 (N (E (E (H b3)))) sJ (c6 (O (E (F (F b9)))) sR)
lemma sT:U gz a3 10 [fv,fx,fw,fu]:=c7 gc (O (F (E (F b3)))) sE (c6 (N (E (F (F b9)))) sS)
lemma sU:U gz a3 10 [fx,fw,fu]:=c7 fv (N (H (G (G a6)))) sD (c6 (N (G (H (H a6)))) sT)
lemma sV:U gz a3 10 [fx,fu]:=c7 fw (N (F (E (E b3)))) sA (c6 (O (H (E (E a6)))) sU)
lemma sW:U gz a3 10 [fu]:=c7 fx (N (H (E (E b3)))) rX (c6 (N (E (H (G a6)))) sV)
lemma sX:U gz a3 10 []:=c7 fu (N (G (G (G a6)))) rW (c6 (N (G (F (G a6)))) sW)
lemma F4:c5 gz 10:=d5 (j8 sX)
lemma sY:U jh eo 10 []:=c0 (a9 (N (E (F a8))) (H (H (E f1)))) (I (b5 (N (H (E (E b8)))) Tk) a4) (F (E q3))
lemma sZ:V yd dw 6:=d7 (O (E (E j4))) a4 (E (E q3))
lemma L1:V jx dw 8:=d7 (N (E (E j4))) (I T2 (I C4 (I sZ (I (b7 4093 T0) a4)))) (G (G p3))
lemma U4:V rq eg 7:=d7 (O (G (G j5))) a4 (H (G p3))
lemma Up:V np eg 7:=Z (O (G (E (F b9)))) U4
lemma tB:U oh eg 8 []:=c0 (N (G (G j5))) (I Up a4) (F (G p3))
lemma tC:U oh dw 8 [gh]:=c0 (O (H (G j5))) (I Cn a4) (E (G p3))
lemma tD:U oh dw 8 []:=c7 gh (N (F (E (G a6)))) tB (c6 (N (G (E (F b9)))) tC)
lemma Cq:V oh dw 8:=j8 tD
lemma tE:V zd en 7:=d7 (N (H (G j5))) a4 (G (H p3))
set_option maxHeartbeats 0 in
lemma fE:a5 jh py ue gn iy 0x4ab58d632 10 [fu] Mo en=true:=by decide +kernel
lemma tF:U jh en 10 [fu]:=c0 (a9 (N (E (F a8))) (F (H (E f1)))) (I (b5 (N (G (H (F b8)))) F3) (I (b5 (N (G (H (F b8)))) L1) (I (b5 (N (G (H (F b8)))) C4) (I (b5 (N (G (H (F b8)))) Cq) (I (b5 (O (G (H (F b8)))) C7) (I (b5 (O (G (H (F b8)))) Cg) (I tE a4))))))) fE
lemma Uq:V jn ec 6:=Z (O (H (E (F b9)))) F2
lemma Ur:V nj ec 6:=Z (N (H (E (F b9)))) F2
lemma L2:V jx ec 9:=d7 (O (F (G j5))) (I Uq (I Ur (I Se (I Sh a4)))) (H (H p3))
lemma tH:U jh fd 10 [fv,fu]:=c0 (a9 (N (E (F a8))) (E (H (E f1)))) (I (b5 (N (E (F (G a6)))) L2) a4) (F (H p3))
lemma tA:V vv el 5:=d7 (N (F (G j5))) a4 (E (H p3))
lemma Uo:V vg eg 5:=Z (O (F (E (F b9)))) tA
set_option maxHeartbeats 0 in
lemma fF:a5 jh py ue gn it 0x11a46b1 10 [fv,fw,fu] Mr eg=true:=by decide +kernel
lemma tI:U jh eg 10 [fv,fw,fu]:=c0 (a9 (N (E (F a8))) (G (F (E f1)))) (I (b5 (N (E (H (H b9)))) L1) (I (b5 (N (E (H (H b9)))) Sv) (I (b5 (N (E (H (H b9)))) Cq) (I Uo (I (b5 (N (F (E (F b9)))) K9) a4))))) fF
set_option maxHeartbeats 0 in
lemma fG:a5 jh py ue gn it 0x11ad632 10 [fv,fw,gh,fu] Ms dw=true:=by decide +kernel
lemma tJ:U jh dw 10 [fv,fw,gh,fu]:=c0 (a9 (N (E (F a8))) (H (F (E f1)))) (I F3 (I L1 (I T2 (I C4 (I Cq a4))))) fG
lemma tK:U jh dw 10 [fv,fw,fu]:=c7 gh (N (F (E (G a6)))) tI (c6 (O (E (E (F b9)))) tJ)
lemma tL:U jh dw 10 [fv,fu]:=c7 fw (N (H (E (G a6)))) tH (c6 (N (E (E (F b9)))) tK)
lemma tM:U jh dw 10 [fu]:=c7 fv (O (G (G (E b9)))) tF (c6 (N (G (G (E b9)))) tL)
lemma tN:U jh dw 10 []:=c7 fu (O (G (G (H a6)))) sY (c6 (N (G (F (G a6)))) tM)
lemma Us:V jh dw 10:=j8 tN
lemma tO:U il dw 11 []:=c0 (a9 (O (G (E a8))) (F (F (E f1)))) (I (b7 4093 F4) (I Us a4)) (G (F p3))
lemma tP:U il ef 11 [4032]:=c0 (a9 (O (G (E a8))) (E (F (E f1)))) (I Sy a4) (H (F p3))
lemma tQ:U il dy 11 [4032,gh]:=c0 (a9 (O (G (E a8))) (G (E (E f1)))) (I (b7 4091 F4) a4) (F (F p3))
lemma tR:U il dy 11 [4032]:=c7 gh (O (H (G (E b9)))) tP (c6 (N (H (G (E b9)))) tQ)
lemma tS:U il dx 11 [4032,gc]:=c0 (a9 (O (G (E a8))) (H (E (E f1)))) (I (b7 4079 F4) (I T6 a4)) (E (F p3))
lemma tT:U il el 11 [4032,gc,fy]:=c0 (a9 (O (G (E a8))) (F (E (E f1)))) (I (b5 (O (F (G (G b3)))) Cd) a4) (G (E p3))
lemma tU:U il em 11 [63,4032,gc,fy]:=c0 (a9 (O (G (E a8))) (E (E (E f1)))) (I Ax a4) (H (E p3))
lemma tV:c5 766955565 8:=d5 (Z (O (F (G (E b9)))) (b6 T9))
set_option maxHeartbeats 0 in
lemma fH:a5 il os ow gb io xk 11 [63,4032,gc,fz,fy] Mz eb=true:=by decide +kernel
lemma tW:U il eb 11 [63,4032,gc,fz,fy]:=c0 (a9 (O (G (E a8))) (G (G (G f2)))) (I (b7 3583 B9) (I (b7 3583 J7) (I (b7 3583 y3) (I (b7 3583 tV) (I (b7 3583 Cj) (I K9 a4)))))) fH
lemma tX:U il eb 11 [63,4032,gc,fy]:=c7 fz (O (H (E (G b3)))) tU (c6 (N (F (G (E b9)))) tW)
lemma tY:U il eb 11 [4032,gc,fy]:=c7 63 (O (E (F (G b3)))) tT (c6 (O (E (G (E b9)))) tX)
lemma tZ:U il a3 11 [4032,gc,fy,gh]:=c0 (a9 (O (G (E a8))) (H (G (G f2)))) (I (b6 F4) a4) (F (E p3))
lemma uA:U il a3 11 [4032,gc,fy]:=c7 gh (N (E (G (E b9)))) tY (c6 (O (G (H (E b9)))) tZ)
lemma uB:U il a3 11 [4032,gc]:=c7 fy (N (G (E (E b3)))) tS (c6 (N (G (H (E b9)))) uA)
lemma uC:U il a3 11 [4032]:=c7 gc (O (F (E (F b3)))) tR (c6 (N (G (E (H b9)))) uB)
lemma uD:U il a3 11 []:=c7 4032 (N (E (E (H b3)))) tO (c6 (O (G (E (F b8)))) uC)
lemma L3:c5 il 11:=d5 (j8 uD)
lemma Cs:V rb dx 7:=Z (O (H (H (E b9)))) T5
lemma uE:V pv dx 7:=Z (N (H (H (E b9)))) Cs
lemma uF:U im er 11 []:=c0 (a9 (N (G (E a8))) (F (G (G f2)))) (I (b5 (N (F (E (E b8)))) T5) (I (b5 (N (F (E (E b8)))) K1) (I (b5 (N (F (E (E b8)))) Cs) (I (b5 (N (F (E (E b8)))) uE) a4)))) (E (E p3))
lemma uG:V 988286650 ee 8:=Z (O (F (H (E b9)))) Ci
lemma uH:V pn dv 4:=Z (N (F (H (E b9)))) V6
lemma uI:V uf dv 6:=Z (O (E (H (E b9)))) R3
lemma U5:V jd dv 8:=d7 (a9 (O (H (E a8))) (E (G (G f2)))) (I uH (I V6 (I uI a4))) (O (G t4))
lemma Ct:V jd ee 8:=Z (N (E (H (E b9)))) U5
lemma uJ:V 715655850 ee 6:=Z (O (G (F (E b9)))) U1
lemma F5:V np eb 6:=Z (N (G (F (E b9)))) U1
lemma F6:V vb eb 6:=Z (O (H (F (E b9)))) F5
lemma x3:V lf eb 6:=Z (N (H (F (E b9)))) F6
lemma uK:V uf ee 6:=Z (O (F (F (E b9)))) R3
lemma Uu:V s7 eb 6:=Z (N (F (F (E b9)))) F5
set_option maxHeartbeats 0 in
lemma fI:a5 im rr ss gb iy 0x5294a5652 11 [fy] Nd em=true:=by decide +kernel
lemma uL:U im em 11 [fy]:=c0 (a9 (N (G (E a8))) (G (H (G f2)))) (I (b5 (O (E (F (E b9)))) uG) (I (b5 (O (E (F (E b9)))) Ct) (I (b7 3575 Rt) (I (b5 (O (E (F (E b9)))) uJ) (I (b5 (N (E (F (E b9)))) x3) (I (b5 (O (E (F (E b9)))) uK) (I (b5 (N (E (F (E b9)))) Uu) a4))))))) fI
lemma Cu:V jd dy 8:=Z (O (G (E (E b9)))) U5
lemma Cv:V rq eb 6:=Z (N (G (E (E b9)))) F6
set_option maxHeartbeats 0 in
lemma fJ:a5 im rr ss gb io 0x294a5652 11 [fz,fy] Nf ef=true:=by decide +kernel
lemma uM:U im ef 11 [fz,fy]:=c0 (a9 (N (G (E a8))) (H (H (G f2)))) (I (b5 (O (H (E (E b9)))) Ci) (I (b5 (O (H (E (E b9)))) Cu) (I (b7 3579 J7) (I (b5 (O (H (E (E b9)))) U1) (I (b5 (N (H (E (E b9)))) x3) (I (b5 (N (H (E (E b9)))) Cv) a4)))))) fJ
lemma uN:U im el 11 [gc,fz,fy]:=c0 (a9 (N (G (E a8))) (F (H (G f2)))) (I (b5 (O (F (G (G b3)))) F0) a4) (O (N (G t4)))
lemma Cw:V lf eg 7:=Z (O (F (E (E b9)))) U4
lemma uO:V s7 eg 7:=Z (N (F (E (E b9)))) U4
lemma Uv:V jd eg 9:=d7 (a9 (O (H (E a8))) (E (H (G f2)))) (I Cw (I uO (I U4 (I Uo a4)))) (N (N (G t4)))
lemma uQ:U im eg 11 [63,gc,fz,fy]:=c0 (a9 (N (G (E a8))) (G (F (G f2)))) (I Uv a4) (O (H t4))
lemma Uw:c5 pv 5:=m5 (O (E (G j5))) a4 (O (N (H t4)))
lemma uR:c5 yl 7:=m5 (N (E (G j5))) (I J7 a4) (N (N (H t4)))
lemma uS:c5 15208122 6:=d5 (Z (O (E (E (E b9)))) (b6 F1))
lemma uT:c5 184550091 5:=d5 (Z (N (E (E (E b9)))) (b6 J6))
lemma Ux:V uj eb 9:=d7 (O (G (H j5))) (I (b7 3583 J7) (I (b7 3583 uT) (I Cv (I (b7 3583 Uh) a4)))) (O (F t4))
lemma uU:V 1005326075 eb 9:=Z (O (G (G (G d0)))) Ux
lemma Uy:c5 nh 5:=d5 (Z (N (G (G (G d0)))) (b6 Uw))
lemma uV:c5 rb 5:=d5 (Z (O (H (G (G d0)))) (b6 Uy))
set_option maxHeartbeats 0 in
lemma fK:a5 im rr ss gb sg 0x56b48c693ad294 11 [63,4032,gc,fz,fy] Nm eb=true:=by decide +kernel
lemma uW:U im eb 11 [63,4032,gc,fz,fy]:=c0 (a9 (N (G (E a8))) (H (F (G f2)))) (I Uu (I Cv (I (b7 3583 F1) (I (b7 3583 Uw) (I (b7 3583 uR) (I (b7 3583 uS) (I Ux (I uU (I x3 (I (b7 3583 Uy) (I (b7 3583 uV) a4))))))))))) fK
lemma uX:U im eb 11 [63,gc,fz,fy]:=c7 4032 (O (H (E (H b9)))) uQ (c6 (N (H (G (G d0)))) uW)
lemma uY:U im eb 11 [gc,fz,fy]:=c7 63 (O (E (F (G b3)))) uN (c6 (N (E (F (G b3)))) uX)
lemma uZ:U im eb 11 [fz,fy]:=c7 gc (O (G (E (G b3)))) uM (c6 (N (G (E (G b3)))) uY)
lemma vA:U im eb 11 [fy]:=c7 fz (O (H (E (G b3)))) uL (c6 (N (H (E (G b3)))) uZ)
lemma vB:U im eb 11 []:=c7 fy (O (F (E (G b3)))) uF (c6 (N (F (E (G b3)))) vA)
lemma L5:V im eb 11:=j8 vB
lemma vC:V ve dv 7:=d7 (N (G (H j5))) (I M5 a4) (O (N (F t4)))
lemma Cy:V ma dv 8:=Z (O (F (G (G d0)))) y4
lemma vD:V 16777215 el 11:=d7 (O (H (H j5))) (I (b5 (O (F (G (G b3)))) B8) (I (b5 (O (F (G (G b3)))) vC) (I (b5 (N (F (G (G d0)))) F5) (I (b5 (O (F (G (G b3)))) Cy) a4)))) (N (N (F t4)))
lemma vE:V xh el 11:=d7 (N (H (H j5))) (I (b7 3582 Uc) (I (b5 (N (F (G (G d0)))) K9) (I (b5 (N (F (G (G d0)))) U2) (I (b5 (O (F (G (G b3)))) U5) (I (b7 3582 Ub) a4))))) (G (E t4))
lemma vF:U ii el 13 []:=c0 (a9 (N (H (E a8))) (F (F (G f2)))) (I (b5 (N (F (G (G d0)))) Ck) (I (b5 (N (F (G (G d0)))) R6) (I (b7 3582 L3) (I (b5 (N (F (G (G d0)))) L5) (I (b5 (N (F (G (G d0)))) U3) (I vD (I vE a4))))))) (H (E t4))
lemma Uz:V xi dx 9:=Z (O (E (G (G d0)))) T6
lemma vG:U ii er 13 [63]:=c0 (a9 (N (H (E a8))) (E (F (G f2)))) (I (b5 (N (E (G (G d0)))) L5) (I (b5 (N (F (E (E b8)))) Uz) (I T4 (I (b5 (N (F (E (E b8)))) B6) a4)))) (F (E t4))
lemma vH:V ij dx 10:=d7 (a9 (O (F (E a8))) (G (E (G f2)))) (I E7 (I B6 a4)) (E (E t4))
lemma vI:U ij er 10 []:=t5 [] (b5 (N (F (E (E b8)))) vH)
lemma Va:V jw ef 8:=d7 (O (F (H j5))) (I (b7 3579 J2) a4) (O (G v6))
lemma vJ:V jx em 8:=Z (O (G (H (G d0)))) Va
set_option maxHeartbeats 0 in
lemma fL:a5 ij nv rv gj ig 0x9d632 10 [fy] Nu em=true:=by decide +kernel
lemma vK:U ij em 10 [fy]:=c0 (a9 (O (F (E a8))) (H (E (G f2)))) (I (b5 (N (E (F (E b9)))) J4) (I vJ (I (b5 (N (E (F (E b9)))) At) (I (b5 (N (E (F (E b9)))) x3) a4)))) fL
set_option maxHeartbeats 0 in
lemma fM:a5 ij nv rv gj ig 0xa4e32 10 [fz,fy] Nv ef=true:=by decide +kernel
lemma vL:U ij ef 10 [fz,fy]:=c0 (a9 (O (F (E a8))) (F (E (G f2)))) (I (b5 (N (H (E (E b9)))) J4) (I Va (I (b5 (N (H (E (E b9)))) x3) (I (b7 3579 B7) a4)))) fM
lemma vM:V 16244544 eg 8:=d7 (N (F (H j5))) (I Cw a4) (O (N (G v6)))
lemma vN:V jw dw 8:=Z (N (G (H (G d0)))) L1
lemma vO:V xq eg 8:=d7 (O (E (H j5))) (I Cw a4) (N (N (G v6)))
lemma Bb:c5 tq 5:=m5 (N (E (H j5))) a4 (O (H v6))
lemma Av:c5 mj 5:=d5 (Z (O (H (H (G d0)))) (b6 J3))
lemma vQ:c5 494143296 6:=d5 (Z (N (H (H (G d0)))) (b6 S2))
lemma Ut:c5 vg 4:=d5 (Z (O (F (H (G d0)))) (b6 Bo))
lemma Cx:c5 zk 4:=d5 (Z (N (F (H (G d0)))) (b6 Ut))
set_option maxHeartbeats 0 in
lemma fN:a5 kz yn 69566976 ia iy 0x4e3194a52 8 [] Ny a3=true:=by decide +kernel
lemma C2:c5 kz 8:=m5 (O (G (F j5))) (I J2 (I Bb (I Av (I J3 (I vQ (I S2 (I Cx a4))))))) fN
lemma Cz:V kk eb 4:=Z (O (E (H (G d0)))) Xo
lemma vR:U ij eg 10 [gc,fz,fy]:=c0 (a9 (O (F (E a8))) (E (E (G f2)))) (I vM (I (b5 (N (E (H (H b9)))) vN) (I vO (I (b5 (N (E (H (H b9)))) L1) (I (b7 3581 C2) (I (b5 (N (F (E (F b9)))) Cz) a4)))))) (O (N (H v6)))
set_option maxHeartbeats 0 in
lemma fP:a5 ij nv rv gj it 0x13a5232 10 [4032,gc,fz,fy] Oa eb=true:=by decide +kernel
lemma vS:U ij eb 10 [4032,gc,fz,fy]:=c0 (a9 (O (F (E a8))) (G (G (H f2)))) (I J4 (I (b7 3583 C2) (I (b7 3583 J2) (I (b7 3583 J3) (I x3 a4))))) fP
lemma vT:U ij eb 10 [gc,fz,fy]:=c7 4032 (O (H (E (H b9)))) vR (c6 (N (E (H (G d0)))) vS)
lemma vU:U ij eb 10 [fz,fy]:=c7 gc (O (G (E (G b3)))) vL (c6 (N (G (E (G b3)))) vT)
lemma vV:U ij eb 10 [fy]:=c7 fz (O (H (E (G b3)))) vK (c6 (N (H (E (G b3)))) vU)
lemma vW:U ij eb 10 []:=c7 fy (O (F (E (G b3)))) vI (c6 (N (F (E (G b3)))) vV)
lemma U6:V ij eb 10:=j8 vW
lemma Vb:V sh ef 8:=d7 (N (G (F j5))) a4 (N (N (H v6)))
set_option maxHeartbeats 0 in
lemma fQ:a5 my 939543840 67338780 gw jp 19027 9 [] Oc ef=true:=by decide +kernel
lemma vX:V my ef 9:=d7 (O (H (F j5))) (I (b7 3579 J2) (I (b5 (O (H (E (E b9)))) So) (I (b5 (N (H (E (E b9)))) F6) a4))) fQ
lemma vY:V s6 ef 8:=Z (O (G (F (G d0)))) Vb
set_option maxHeartbeats 0 in
lemma fR:a5 ii nt ov gp oo tb 13 [63,fy] Od ef=true:=by decide +kernel
lemma vZ:U ii ef 13 [63,fy]:=c0 (a9 (N (H (E a8))) (H (G (H f2)))) (I (b5 (N (H (E (E b9)))) x3) (I (b7 3579 B7) (I (b7 3579 Su) (I (b5 (N (H (E (E b9)))) U6) (I (b5 (N (H (E (E b9)))) L5) (I s0 (I Vb (I vX (I vY a4))))))))) fR
lemma wA:U gu eg 11 []:=c0 (a9 (N (F (E a8))) (F (G (H f2)))) (I s1 a4) (O (F v6))
lemma wB:U gu eb 11 [4032]:=c0 (a9 (N (F (E a8))) (E (G (H f2)))) (I R6 a4) (O (N (F v6)))
lemma wC:U gu eb 11 []:=c7 4032 (O (H (E (H b9)))) wA (c6 (O (G (E (F b8)))) wB)
lemma Da:V ma ec 7:=Z (N (G (F (G d0)))) Ca
lemma wD:V vl ec 8:=d7 (N (H (F j5))) (I Da a4) (N (N (F v6)))
lemma U7:V wq dw 8:=Z (O (H (F (G d0)))) wD
lemma wE:U gu en 11 [gh]:=c0 (a9 (N (F (E a8))) (G (H (H f2)))) (I (b7 4029 C2) (I (b7 4029 B9) (I (b7 4029 Bf) (I (b5 (O (G (H (F b8)))) C7) (I (b7 4029 Bd) (I (b5 (N (G (H (F b8)))) U7) a4)))))) (O (E v6))
lemma wF:U gu dz 11 [4032,gh]:=c0 (a9 (N (F (E a8))) (H (H (H f2)))) (I Q8 a4) (O (N (E v6)))
lemma wG:U gu dz 11 [gh]:=c7 4032 (N (E (F (F b8)))) wE (c6 (N (H (F (G d0)))) wF)
lemma Vc:V kz ec 9:=d7 (O (F (F j5))) (I Sg (I S8 (I Ur (I F2 a4)))) (N (N (E v6)))
lemma wH:U gu ec 11 [fv,gh]:=c0 (a9 (N (F (E a8))) (F (H (H f2)))) (I (b7 3839 t6) (I (b7 3839 R9) (I (b7 3839 B9) (I Vc a4)))) (G (G p4))
lemma wI:U gu fj 11 [fv,fw,gh]:=c0 (a9 (N (F (E a8))) (E (H (H f2)))) (I (b5 (N (E (G (H b3)))) B6) a4) (H (G p4))
lemma wJ:U gu fa 11 [fy,fv,fw,gh]:=c0 (a9 (N (F (E a8))) (G (F (H f2)))) (I (b7 3069 t6) (I (b7 3069 C2) (I (b7 3069 S3) (I (b7 3069 Bd) (I (b5 (O (E (H (H b3)))) Rv) (I (b5 (O (G (F (H b3)))) U7) a4)))))) (F (G p4))
lemma wK:U gu fr 11 [4032,fy,fv,fw,gh]:=c0 (a9 (N (F (E a8))) (H (F (H f2)))) (I (b5 (N (H (H (H b9)))) F0) a4) (E (G p4))
lemma wL:V je eh 9:=Z (O (F (F (G d0)))) Bn
lemma wM:U gu eh 11 [63,4032,fy,fv,fw,gh]:=c0 (a9 (N (F (E a8))) (F (F (H f2)))) (I wL a4) (G (H p4))
lemma wN:U gu eh 11 [4032,fy,fv,fw,gh]:=c7 63 (N (F (F (G d0)))) wK (c6 (O (E (F (G d0)))) wM)
lemma wO:U gu eh 11 [fy,fv,fw,gh]:=c7 4032 (O (H (F (H b3)))) wJ (c6 (N (E (F (G d0)))) wN)
lemma wP:U gu eh 11 [fv,fw,gh]:=c7 fy (O (G (E (H b3)))) wI (c6 (O (G (E (G d0)))) wO)
lemma Vd:V ld ei 8:=Z (N (G (E (G d0)))) E9
lemma wQ:U gu ei 11 [fv,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (E (F (H f2)))) (I J0 (I Vd a4)) (H (H p4))
lemma wR:V kf dx 10:=d7 (N (F (F j5))) (I Sk a4) (F (H p4))
lemma wS:V jl ee 10:=Z (O (H (E (G d0)))) wR
lemma wT:U gu ee 11 [fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (G (E (H f2)))) (I wS a4) (E (H p4))
lemma wU:U gu dy 11 [fz,fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (H (E (H f2)))) (I Bn a4) (G (F p4))
set_option maxHeartbeats 0 in
lemma fS:a5 gu kh kl gb iy 0x4a73b4632 11 [gc,fz,fv,fx,fw,gh,ga] Ou dw=true:=by decide +kernel
lemma wV:U gu dw 11 [gc,fz,fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (F (E (H f2)))) (I (b7 4093 C2) (I (b7 4093 S3) (I (b7 4093 Bf) (I C4 (I M4 (I R7 (I U7 a4))))))) fS
lemma wW:U gu dv 11 [4032,gc,fz,fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (E (E (H f2)))) (I Ts a4) (H (F p4))
lemma wX:U gu dx 11 [63,4032,gc,fz,fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (G (G (F f2)))) (I B6 a4) (F (F p4))
set_option maxHeartbeats 0 in
lemma fT:a5 gu kh kl gb nr 0x255ad6b294a52 11 [63,4032,gc,fz,fy,fv,fx,fw,gh,ga] Ox a3=true:=by decide +kernel
lemma wZ:U gu a3 11 [63,4032,gc,fz,fy,fv,fx,fw,gh,ga]:=c0 (a9 (N (F (E a8))) (H (G (F f2)))) (I (b6 Rr) (I (b6 t6) (I (b6 C2) (I (b6 Rs) (I (b6 B9) (I (b6 Aw) (I (b6 Bb) (I (b6 Av) (I (b6 C3) (I (b6 R9) a4)))))))))) fT
lemma xA:U gu a3 11 [63,4032,gc,fz,fv,fx,fw,gh,ga]:=c7 fy (N (G (E (E b3)))) wX (c6 (N (H (E (G d0)))) wZ)
lemma xB:U gu a3 11 [4032,gc,fz,fv,fx,fw,gh,ga]:=c7 63 (O (H (F (F b9)))) wW (c6 (O (F (E (G d0)))) xA)
lemma xC:U gu a3 11 [gc,fz,fv,fx,fw,gh,ga]:=c7 4032 (N (E (E (H b3)))) wV (c6 (N (F (E (G d0)))) xB)
lemma xD:U gu a3 11 [fz,fv,fx,fw,gh,ga]:=c7 gc (O (F (E (F b3)))) wU (c6 (O (E (E (G d0)))) xC)
lemma xE:U gu a3 11 [fv,fx,fw,gh,ga]:=c7 fz (O (H (E (F b3)))) wT (c6 (N (E (E (G d0)))) xD)
lemma xF:U gu a3 11 [fv,fw,gh,ga]:=c7 fx (N (H (E (E b3)))) wQ (c6 (O (G (G (H d0)))) xE)
lemma xG:U gu a3 11 [fv,fw,gh]:=c7 ga (N (E (E (E b3)))) wP (c6 (N (G (G (H d0)))) xF)
lemma xH:U gu a3 11 [fv,gh]:=c7 fw (N (F (E (E b3)))) wH (c6 (O (H (G (H d0)))) xG)
lemma xI:U gu a3 11 [gh]:=c7 fv (N (H (G (G a6)))) wG (c6 (N (H (G (H d0)))) xH)
lemma xJ:U gu a3 11 []:=c7 gh (N (E (G (E b9)))) wC (c6 (N (G (E (F b9)))) xI)
lemma L6:c5 gu 11:=d5 (j8 xJ)
lemma Db:c5 xe 6:=d5 (Z (O (F (G (H d0)))) (b6 F1))
set_option maxHeartbeats 0 in
lemma fU:a5 ii nt ov gp mo 0xace928ca34b46d8 13 [63,gc,fy] Oy eg=true:=by decide +kernel
lemma xK:U ii eg 13 [63,gc,fy]:=c0 (a9 (N (H (E a8))) (F (G (F f2)))) (I (b5 (N (F (E (F b9)))) Cz) (I (b5 (N (F (E (F b9)))) F6) (I (b7 3581 L6) (I (b7 3581 Db) (I (b5 (N (F (E (F b9)))) U2) (I (b5 (N (F (E (F b9)))) Ck) (I (b5 (N (F (E (F b9)))) U6) (I (b7 3581 L3) (I (b5 (N (F (E (F b9)))) U3) (I (b5 (N (E (H (H b9)))) U7) (I Uv (I Up a4)))))))))))) fU
lemma Cr:c5 nf 5:=d5 (Z (N (F (G (H d0)))) (b6 B7))
lemma xL:V sh em 8:=d7 (O (E (F j5))) a4 (E (F p4))
lemma xM:V rx em 6:=d7 (N (E (F j5))) a4 (G (E p4))
set_option maxHeartbeats 0 in
lemma fV:a5 nd 688916832 77857293 gw jp 19027 9 [] Pb em=true:=by decide +kernel
lemma xN:V nd em 9:=d7 (O (G (E j5))) (I (b7 3575 J3) (I (b5 (N (E (F (E b9)))) F5) (I xM a4))) fV
lemma xO:V s6 em 8:=d7 (N (G (E j5))) a4 (H (E p4))
set_option maxHeartbeats 0 in
lemma fW:a5 ii nt ov gp oo tb 13 [63,4032,gc,fy] Pd em=true:=by decide +kernel
lemma xP:U ii em 13 [63,4032,gc,fy]:=c0 (a9 (N (H (E a8))) (E (G (F f2)))) (I (b5 (N (E (F (E b9)))) x3) (I (b7 3575 Cr) (I (b7 3575 Db) (I (b5 (N (E (F (E b9)))) U6) (I (b5 (N (E (F (E b9)))) L5) (I Ax (I xL (I xN (I xO a4))))))))) fW
lemma xQ:U gq ff 9 []:=c0 (a9 (O (H (F a8))) (G (H (F f2)))) (I Tn a4) (F (E p4))
lemma xR:V mg ec 6:=Z (O (E (G (H d0)))) E8
lemma Ve:V gq ec 9:=d7 (a9 (O (H (F a8))) (H (H (F f2)))) (I Te (I xR (I S9 a4))) (E (E p4))
lemma xS:U gq fe 9 [ga]:=t5 [ga] (b5 (N (E (G (H d0)))) Ve)
lemma xT:U gq et 9 [fw,ga]:=t5 [fw,ga] (b5 (N (F (E (E a6)))) K7)
lemma Vf:V ma ea 8:=Z (O (G (H (H d0)))) B8
lemma xU:U gq ek 9 [fv,fw,ga]:=c0 (a9 (O (H (F a8))) (F (H (F f2)))) (I (b5 (N (E (G (G a6)))) Vf) a4) (G (G p5))
lemma Vg:V mb dy 6:=Z (N (G (H (H d0)))) Du
lemma xV:U gq dy 9 [fv,fw,ga,fu]:=c0 (a9 (O (H (F a8))) (E (H (F f2)))) (I (b7 4091 C1) (I Vg a4)) (H (G p5))
lemma xW:U gq dy 9 [fv,fw,ga]:=c7 fu (O (E (E (F a6)))) xU (c6 (O (H (H (H d0)))) xV)
lemma xX:U gq dy 9 [fw,ga]:=c7 fv (O (F (E (F a6)))) xT (c6 (N (H (H (H d0)))) xW)
lemma xY:U gq dy 9 [ga]:=c7 fw (O (F (H (H d0)))) xS (c6 (N (F (H (H d0)))) xX)
lemma Vh:U gq dy 9 []:=c7 ga (O (H (E (F a6)))) xQ (c6 (O (E (H (H d0)))) xY)
lemma xZ:V gq dv 9:=d7 (a9 (O (H (F a8))) (G (F (F f2)))) (I Cy a4) (F (G p5))
lemma yA:U gq dv 9 [gc]:=t5 [gc] xZ
lemma yB:U gq dx 9 [63,gc]:=t5 [63,gc] Tp
lemma Vi:V gq dy 9:=j8 Vh
lemma Vj:V gq ee 9:=Z (N (E (H (H d0)))) Vi
lemma yC:U gq ee 9 [63,gc,fy]:=t5 [63,gc,fy] Vj
lemma yD:U gq ec 9 [63,gc,fz,fy,fv]:=t5 [63,gc,fz,fy,fv] Ve
lemma yE:V gq ea 9:=d7 (a9 (O (H (F a8))) (H (F (F f2)))) (I V2 (I Xp (I Rl (I Vf a4)))) (E (G p5))
lemma yF:U gq ea 9 [63,gc,fz,fy,fv,fw]:=t5 [63,gc,fz,fy,fv,fw] yE
lemma Bv:c5 xd 5:=d5 (Z (O (G (F (H d0)))) (b6 y3))
set_option maxHeartbeats 0 in
lemma fX:a5 gq lm mr gw km 0x94e739ce31 9 [63,gc,fz,fy,fv,fw,fu] Pk a3=true:=by decide +kernel
lemma yG:U gq a3 9 [63,gc,fz,fy,fv,fw,fu]:=c0 (a9 (O (H (F a8))) (F (F (F f2)))) (I (b6 Ua) (I (b6 C1) (I (b6 Ul) (I (b6 J5) (I (b6 S4) (I (b6 Bb) (I (b6 Bv) (I (b6 R8) a4)))))))) fX
lemma yH:U gq a3 9 [63,gc,fz,fy,fv,fw]:=c7 fu (N (G (G (G a6)))) yF (c6 (N (G (F (H d0)))) yG)
lemma yI:U gq a3 9 [63,gc,fz,fy,fv]:=c7 fw (N (F (E (E b3)))) yD (c6 (O (H (F (H d0)))) yH)
lemma yJ:U gq a3 9 [63,gc,fz,fy]:=c7 fv (N (H (G (G a6)))) Tq (c6 (N (H (F (H d0)))) yI)
lemma yK:U gq a3 9 [63,gc,fy]:=c7 fz (O (H (E (F b3)))) yC (c6 (O (F (F (H d0)))) yJ)
lemma yL:U gq a3 9 [63,gc]:=c7 fy (N (G (E (E b3)))) yB (c6 (N (F (F (H d0)))) yK)
lemma yM:U gq a3 9 [gc]:=c7 63 (O (H (F (F b9)))) yA (c6 (O (E (F (H d0)))) yL)
lemma yN:U gq a3 9 []:=c7 gc (O (F (E (F b3)))) Vh (c6 (N (F (E (F b3)))) yM)
lemma Vk:c5 gq 9:=d5 (j8 yN)
lemma yO:U ip ee 9 []:=c0 (a9 (O (E (E a8))) (E (F (F f2)))) (I Sb (I Ct a4)) (G (H p5))
lemma yP:V ug dw 7:=Z (N (E (F (H d0)))) Bp
lemma Vl:V jd dw 8:=d7 (a9 (O (H (E a8))) (G (E (F f2)))) (I (b7 4093 Cx) (I (b7 4093 Ut) (I yP a4))) (H (H p5))
lemma yQ:U ip dw 9 [fz]:=c0 (a9 (O (E (E a8))) (H (E (F f2)))) (I Vl (I Cn a4)) (F (H p5))
lemma yR:U ip dv 9 [4032,fz]:=c0 (a9 (O (E (E a8))) (F (E (F f2)))) (I U5 (I Tr a4)) (E (H p5))
lemma yS:U ip ec 9 [63,4032,fz]:=c0 (a9 (O (E (E a8))) (E (E (F f2)))) (I Da a4) (G (F p5))
lemma yT:U ip dy 9 [63,4032,fz,fw]:=c0 (a9 (O (E (E a8))) (G (G (E f2)))) (I Cu a4) (H (F p5))
lemma yU:U ip dz 9 [63,4032,gc,fz,fw]:=c0 (a9 (O (E (E a8))) (H (G (E f2)))) a4 (F (F p5))
lemma yV:U ip eh 9 [63,4032,gc,fz,fv,fw]:=c0 (a9 (O (E (E a8))) (F (G (E f2)))) a4 (E (F p5))
lemma yW:U ip eb 9 [63,4032,gc,fz,fv,fw,ga]:=c0 (a9 (O (E (E a8))) (E (G (E f2)))) (I (b7 3583 Cx) (I (b7 3583 Bv) (I F6 (I x3 (I F5 a4))))) (G (E p5))
lemma wY:c5 5591061 4:=d5 (Z (O (G (E (H d0)))) (b6 Sc))
set_option maxHeartbeats 0 in
lemma fY:a5 ip rl po gl 528 628 9 [63,4032,gc,fz,fv,fw,gh,ga] Pu a3=true:=by decide +kernel
lemma yX:U ip a3 9 [63,4032,gc,fz,fv,fw,gh,ga]:=c0 (a9 (O (E (E a8))) (G (H (E f2)))) (I (b6 wY) (I (b6 By) a4)) fY
lemma yY:U ip a3 9 [63,4032,gc,fz,fv,fw,ga]:=c7 gh (N (E (G (E b9)))) yW (c6 (N (G (E (H d0)))) yX)
lemma yZ:U ip a3 9 [63,4032,gc,fz,fv,fw]:=c7 ga (N (E (E (E b3)))) yV (c6 (O (H (E (H d0)))) yY)
lemma zA:U ip a3 9 [63,4032,gc,fz,fw]:=c7 fv (N (H (G (G a6)))) yU (c6 (N (H (E (H d0)))) yZ)
lemma zB:U ip a3 9 [63,4032,fz,fw]:=c7 gc (O (F (E (F b3)))) yT (c6 (O (F (E (H d0)))) zA)
lemma zC:U ip a3 9 [63,4032,fz]:=c7 fw (N (F (E (E b3)))) yS (c6 (N (F (E (H d0)))) zB)
lemma zD:U ip a3 9 [4032,fz]:=c7 63 (O (H (F (F b9)))) yR (c6 (O (E (E (H d0)))) zC)
lemma zE:U ip a3 9 [fz]:=c7 4032 (N (E (E (H b3)))) yQ (c6 (N (E (E (H d0)))) zD)
lemma zF:U ip a3 9 []:=c7 fz (O (H (E (F b3)))) yO (c6 (N (F (H (E a6)))) zE)
lemma Vm:c5 ip 9:=d5 (j8 zF)
abbrev dN:=l6 ii nt Pv eb
abbrev dQ:=w7 ii nt ov gp jv
abbrev Ak:=u7 gp jv wp 13 [63,4032,gc,fz,fy] ii dN
abbrev Aj:=Ak.flatMap (fun s=>u9 ii gp jv 12 (true,s))
abbrev Ai:=Fu ii nt ov gp jv 12
set_option maxHeartbeats 0 in
lemma cU:(Aj.take 12).all (Ai)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cV:(Aj.drop 12).all (Ai)=true:=by decide +kernel
lemma dL:Aj.all (Ai)=true:=Xz cU cV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:Ak.all (dQ 13)=true:=Eg ii nt ov gp jv 10 Ak (by decide +kernel) dL
lemma zG:U ii eb 13 [63,4032,gc,fz,fy]:=c0 (a9 (N (H (E a8))) (H (H (E f2)))) (I Cz (I F6 (I F5 (I x3 (I (b7 3583 Vk) (I (b7 3583 Av) (I (b7 3583 t6) (I (b7 3583 B9) (I (b7 3583 y3) (I (b7 3583 Vm) (I (b7 3583 Cr) (I At (I (b7 3583 Db) (I K9 (I U2 (I Ck (I R6 (I U6 (I (b7 3583 L3) (I L5 (I U3 a4))))))))))))))))))))) fZ
lemma zH:U ii eb 13 [63,4032,gc,fy]:=c7 fz (O (H (E (G b3)))) xP (c6 (N (F (G (E b9)))) zG)
lemma zI:U ii eb 13 [63,gc,fy]:=c7 4032 (O (H (E (H b9)))) xK (c6 (O (G (G (F d0)))) zH)
lemma zJ:U ii eb 13 [63,fy]:=c7 gc (O (G (E (G b3)))) vZ (c6 (N (G (G (F d0)))) zI)
lemma zK:U ii eb 13 [63]:=c7 fy (O (F (E (G b3)))) vG (c6 (O (H (G (F d0)))) zJ)
lemma zL:U ii eb 13 []:=c7 63 (O (E (F (G b3)))) vF (c6 (N (H (G (F d0)))) zK)
lemma F7:V ii eb 13:=j8 zL
lemma zM:U c9 er 14 er:=i1 h9 i2 (O (F (G (F d0)))) (b5 (N (E (G (G d0)))) F7)
lemma zN:U c9 em 14 em:=i1 h9 i2 (N (F (G (F d0)))) (b5 (N (E (F (E b9)))) F7)
lemma zO:U c9 ef 14 ef:=i1 h9 i2 (O (E (G (F d0)))) (b5 (N (H (E (E b9)))) F7)
lemma zP:U c9 eg 14 eg:=i1 h9 i2 (N (E (G (F d0)))) (b5 (N (F (E (F b9)))) F7)
lemma zQ:U c9 el 14 el:=i1 h9 i2 (O (G (H (F d0)))) (b5 (N (F (G (G d0)))) F7)
lemma zR:U c9 eb 14 eb:=i1 h9 i2 (N (G (H (F d0)))) F7
lemma zS:U c9 fl 14 fl:=i1 h9 i2 (O (H (H (F d0)))) (b5 (N (H (H (F d0)))) K4)
lemma zT:V pw eu 7:=Z (O (F (H (F d0)))) G2
lemma zU:V nf eu 7:=Z (N (F (H (F d0)))) G2
lemma zV:V jw eu 10:=d7 (O (H (E j5))) (I Tj (I zT (I zU (I (b5 (O (E (H (F d0)))) Rh) a4)))) (H (E p5))
lemma zW:U c9 eu 14 eu:=i1 h9 i2 (N (E (H (F d0)))) zV
lemma Dc:V jw ec 9:=Z (O (G (F (F d0)))) L2
lemma q2j:V 151589 ea 4:=d7 (N (H (E j5))) a4 (F (E p5))
lemma zX:V 738377728 ec 4:=Z (N (G (F (F d0)))) q2j
lemma zY:V ij fe 11:=d7 (a9 (O (F (E a8))) (F (H (E f2)))) (I (b5 (N (E (G (H d0)))) S9) (I (b5 (N (E (G (H d0)))) Sf) (I (b5 (N (E (G (H d0)))) S8) (I (b5 (N (E (G (H d0)))) Dc) (I (b5 (N (E (G (H d0)))) L2) (I (b5 (N (E (G (H d0)))) zX) a4)))))) (E (E p5))
lemma Vn:V ox fe 12:=d7 (O (F (E j5))) (I zY a4) (G (G p6))
lemma zZ:V ox ft 12:=Z (O (H (F (F d0)))) Vn
lemma qa:U c9 ft 14 ft:=i1 h9 i2 (N (H (F (F d0)))) zZ
lemma qb:U c9 fe 14 fe:=i1 h9 i2 (O (F (F (F d0)))) Vn
lemma tG:V nf ec 6:=Z (N (F (F (F d0)))) F2
lemma qc:V ij fd 11:=d7 (a9 (O (F (E a8))) (E (H (E f2)))) (I (b5 (O (E (F (F d0)))) T2) (I (b5 (N (E (F (G a6)))) Dc) (I (b5 (N (E (F (G a6)))) Uq) (I (b5 (N (E (F (G a6)))) tG) (I (b5 (N (E (F (G a6)))) L2) (I (b5 (N (E (F (G a6)))) Si) (I (b5 (N (E (F (G a6)))) Vc) a4))))))) (H (G p6))
lemma qd:U c9 fd 14 fd:=i1 h9 i2 (N (E (F (F d0)))) qc
lemma qe:U c9 ez 14 ez:=i1 h9 i2 (O (G (E (F d0)))) (b5 (N (G (E (F d0)))) K3)
lemma Vo:V vz ec 8:=Z (O (H (E (F d0)))) K5
lemma Vp:V vx ec 9:=Z (N (H (E (F d0)))) Ch
abbrev Fx:=l6 c9 jf Qa ec
abbrev dR:=w7 c9 jf kn gf km
abbrev gM:List g7:=[⟨0,Nat.sub 0xa5295ad696 (f7 Fx),Fx⟩]
lemma gA:gM.all (dR 14)=true:=by decide +kernel
lemma qf:U c9 ec 14 ec:=x4 (a9 (O (E (H a8))) (G (F (E f2)))) (I Da (I Ss (I S8 (I S9 (I Vo (I Vp (I Dc (I L2 a4)))))))) gA
lemma qg:U c9 fq 14 fq:=i1 h9 i2 (O (F (E (F d0)))) (b5 (N (F (E (F d0)))) K4)
lemma qh:V kp ew 7:=Z (O (E (E (F d0)))) G2
lemma qi:V rk ew 7:=Z (N (E (E (F d0)))) G2
lemma qj:V pk ei 6:=Z (O (G (G (E d0)))) E8
lemma Vq:V jq ew 10:=d7 (N (F (E j5))) (I qh (I qi (I (b5 (O (F (G (H a6)))) qj) (I Sq a4)))) (F (G p6))
lemma qk:U c9 ew 14 ew:=i1 h9 i2 (N (G (G (E d0)))) Vq
lemma ql:V 16361718720 fk 10:=Z (O (H (G (E d0)))) Dh
lemma qm:U c9 fk 14 fk:=i1 h9 i2 (N (H (G (E d0)))) ql
lemma qn:V kq fh 10:=Z (O (F (G (E d0)))) Dh
lemma qo:U c9 fh 14 fh:=i1 h9 i2 (N (F (G (E d0)))) qn
lemma qp:V rj fg 10:=Z (O (E (G (E d0)))) Vq
lemma qq:U c9 fg 14 fg:=i1 h9 i2 (N (E (G (E d0)))) qp
lemma qr:U c9 fb 14 fb:=i1 h9 i2 (O (G (H (E d0)))) (b5 (N (G (H (E d0)))) K3)
lemma qs:U gv ei 10 []:=c0 (a9 (O (H (G a8))) (H (F (E f2)))) (I Vd (I Sj a4)) (E (G p6))
lemma qt:V pb eh 9:=Z (O (H (H (E d0)))) Vp
lemma qu:U gv eh 10 [fx]:=c0 (a9 (O (H (G a8))) (F (F (E f2)))) (I Ty (I qt a4)) (G (H p6))
lemma qv:U gv dz 10 [fx,ga]:=c0 (a9 (O (H (G a8))) (E (F (E f2)))) (I Ch (I Ce a4)) (H (H p6))
lemma qw:U gv ee 10 [fv,fx,ga]:=c0 (a9 (O (H (G a8))) (G (E (E f2)))) (I To a4) (F (H p6))
lemma qx:U gv ed 10 [fz,fv,fx,ga]:=c0 (a9 (O (H (G a8))) (H (E (E f2)))) (I Ru a4) (E (H p6))
lemma qy:U gv ea 10 [fz,gi,fv,fx,ga]:=c0 (a9 (O (H (G a8))) (F (E (E f2)))) (I Sx a4) (G (F p6))
lemma qz:U gv dy 10 [fz,gi,fv,fx,ga,fu]:=c0 (a9 (O (H (G a8))) (E (E (E f2)))) (I K6 a4) (H (F p6))
lemma q10:U gv dv 10 [gc,fz,gi,fv,fx,ga,fu]:=c0 (a9 (O (H (G a8))) (G (G n5))) (I R4 a4) (F (F p6))
lemma q11:U gv dx 10 [63,gc,fz,gi,fv,fx,ga,fu]:=c0 (a9 (O (H (G a8))) (H (G n5))) (I K1 a4) (E (F p6))
lemma Dd:c5 ly 7:=d5 (Z (N (H (H (E d0)))) (b6 Tc))
lemma Tb:c5 jr 5:=d5 (Z (O (F (H (E d0)))) (b6 Bi))
lemma q12:c5 rk 5:=d5 (Z (N (F (H (E d0)))) (b6 J1))
lemma q13:c5 851968050 5:=d5 (Z (O (E (H (E d0)))) (b6 q12))
lemma Vr:c5 pe 8:=d5 (Z (N (E (H (E d0)))) (b6 Cj))
lemma Vs:c5 ib 8:=d5 (Z (O (G (F (E d0)))) (b6 Vr))
set_option maxHeartbeats 0 in
lemma gB:a5 gv ll kv gj oi zn 10 [63,gc,fz,fy,gi,fv,fx,ga,fu] Ql a3=true:=by decide +kernel
lemma q14:U gv a3 10 [63,gc,fz,fy,gi,fv,fx,ga,fu]:=c0 (a9 (O (H (G a8))) (F (G n5))) (I (b6 Xe) (I (b6 Bu) (I (b6 Dd) (I (b6 Sn) (I (b6 Rx) (I (b6 Tb) (I (b6 q13) (I (b6 Xd) (I (b6 Cf) (I (b6 T3) (I (b6 J1) (I (b6 y5) (I (b6 Ue) (I (b6 Vs) (I (b6 Ud) (I (b6 T9) a4)))))))))))))))) gB
lemma q15:U gv a3 10 [63,gc,fz,gi,fv,fx,ga,fu]:=c7 fy (N (G (E (E b3)))) q11 (c6 (N (G (F (E d0)))) q14)
lemma q16:U gv a3 10 [gc,fz,gi,fv,fx,ga,fu]:=c7 63 (O (H (F (F b9)))) q10 (c6 (O (H (F (E d0)))) q15)
lemma q17:U gv a3 10 [fz,gi,fv,fx,ga,fu]:=c7 gc (O (F (E (F b3)))) qz (c6 (N (H (F (E d0)))) q16)
lemma q18:U gv a3 10 [fz,gi,fv,fx,ga]:=c7 fu (N (G (G (G a6)))) qy (c6 (O (F (F (E d0)))) q17)
lemma q19:U gv a3 10 [fz,fv,fx,ga]:=c7 gi (O (G (E (F b3)))) qx (c6 (N (F (F (E d0)))) q18)
lemma q1a:U gv a3 10 [fv,fx,ga]:=c7 fz (O (H (E (F b3)))) qw (c6 (O (E (F (E d0)))) q19)
lemma q1b:U gv a3 10 [fx,ga]:=c7 fv (N (H (G (G a6)))) qv (c6 (N (E (F (E d0)))) q1a)
lemma q1c:U gv a3 10 [fx]:=c7 ga (N (E (E (E b3)))) qu (c6 (O (G (E (E d0)))) q1b)
lemma q1d:U gv a3 10 []:=c7 fx (N (H (E (E b3)))) qs (c6 (O (H (H (E b8)))) q1c)
lemma De:c5 gv 10:=d5 (j8 q1d)
lemma Df:c5 jt 10:=d5 (Z (N (G (E (E d0)))) (b6 De))
abbrev Fy:=l6 c9 jf Qm ei
abbrev dS:=w7 c9 jf kn gf ig
abbrev gN:List g7:=[⟨0,Nat.sub 0xad6b3 (f7 Fy),Fy⟩]
lemma gC:gN.all (dS 14)=true:=by decide +kernel
lemma q1e:U c9 ei 14 ei:=x4 (a9 (O (E (H a8))) (O (E (G n5)))) (I (b7 3967 Df) (I J0 (I Bq (I Aq a4)))) gC
lemma q1f:U c9 fo 14 fo:=i1 h9 i2 (O (H (E (E d0)))) (b5 (N (H (F (F a6)))) K4)
lemma q1g:U c9 ev 14 ev:=i1 h9 i2 (N (H (E (E d0)))) (b5 (O (H (H (G a6)))) K8)
lemma q1h:U c9 fc 14 fc:=i1 h9 i2 (O (F (E (E d0)))) (b5 (N (E (H (E a6)))) K8)
lemma q1i:U c9 et 14 et:=i1 h9 i2 (N (F (E (E d0)))) (b5 (N (F (E (E a6)))) K8)
lemma q1j:U c9 en 14 en:=i1 h9 i2 (O (E (E (E d0)))) Uf
lemma q1k:U c9 ey 14 ey:=i1 h9 i2 (N (E (E (E d0)))) (b5 (O (G (G (G b9)))) K3)
lemma q1l:U c9 dz 14 dz:=i1 h9 i2 (G (G j7)) K8
lemma q1m:U c9 ed 14 ed:=i1 h9 i2 (O (H (G j7))) K4
lemma q1n:U gx ea 10 []:=c0 (a9 (N (E (E a8))) (N (E (G n5)))) (I Bt (I Ui a4)) (G (E p6))
lemma q1o:U gx ec 10 [fu]:=c0 (a9 (N (E (E a8))) (G (H n5))) (I Vo (I K5 a4)) (H (E p6))
lemma q1p:U gx ei 10 [fw,fu]:=c0 (a9 (N (E (E a8))) (H (H n5))) (I Bq (I Uk a4)) (F (E p6))
lemma q1q:U gx dz 10 [fx,fw,fu]:=c0 (a9 (N (E (E a8))) (F (H n5))) (I Tu (I T8 a4)) (E (E p6))
lemma q1r:U gx ee 10 [fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (O (E (H n5)))) (I Co a4) (O (G A6))
lemma q1s:U gx ed 10 [fz,fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (N (E (H n5)))) (I R0 a4) (N (G A6))
lemma q1t:U gx dy 10 [fz,gi,fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (G (F n5))) (I Cl a4) (O (H A6))
lemma q1u:U gx dv 10 [gc,fz,gi,fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (H (F n5))) (I Cc a4) (N (H A6))
lemma q1v:U gx dx 10 [63,gc,fz,gi,fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (F (F n5))) (I Bz a4) (O (F A6))
lemma q2b:c5 7633661952 5:=d5 (Z (N (H (G j7))) (b6 y5))
lemma Vt:c5 pg 8:=d5 (Z (O (F (G j7))) (b6 K0))
set_option maxHeartbeats 0 in
lemma gD:a5 gx lz li gj pp 0x232a5294a523295294 10 [63,gc,fz,fy,gi,fv,fx,fw,fu] Qw a3=true:=by decide +kernel
lemma q1w:U gx a3 10 [63,gc,fz,fy,gi,fv,fx,fw,fu]:=c0 (a9 (N (E (E a8))) (O (E (F n5)))) (I (b6 q2b) (I (b6 R1) (I (b6 T3) (I (b6 Dd) (I (b6 C0) (I (b6 Vt) (I (b6 S4) (I (b6 Rw) (I (b6 Bi) (I (b6 y5) (I (b6 Tb) (I (b6 Cb) (I (b6 C1) (I (b6 K0) a4)))))))))))))) gD
lemma q1x:U gx a3 10 [63,gc,fz,gi,fv,fx,fw,fu]:=c7 fy (N (G (E (E b3)))) q1v (c6 (N (F (G j7))) q1w)
lemma q1y:U gx a3 10 [gc,fz,gi,fv,fx,fw,fu]:=c7 63 (O (H (F (F b9)))) q1u (c6 (O (E (G j7))) q1x)
lemma q1z:U gx a3 10 [fz,gi,fv,fx,fw,fu]:=c7 gc (O (F (E (F b3)))) q1t (c6 (N (E (G j7))) q1y)
lemma q1A:U gx a3 10 [fz,fv,fx,fw,fu]:=c7 gi (O (G (E (F b3)))) q1s (c6 (O (G (H j7))) q1z)
lemma q1B:U gx a3 10 [fv,fx,fw,fu]:=c7 fz (O (H (E (F b3)))) q1r (c6 (N (G (H j7))) q1A)
lemma q1C:U gx a3 10 [fx,fw,fu]:=c7 fv (N (H (G (G a6)))) q1q (c6 (N (G (H (H a6)))) q1B)
lemma q1D:U gx a3 10 [fw,fu]:=c7 fx (N (H (E (E b3)))) q1p (c6 (O (H (H (H a6)))) q1C)
lemma q1E:U gx a3 10 [fu]:=c7 fw (N (F (E (E b3)))) q1o (c6 (O (F (H (H a6)))) q1D)
lemma q1F:U gx a3 10 []:=c7 fu (N (G (G (G a6)))) q1n (c6 (N (G (F (G a6)))) q1E)
lemma Vu:c5 gx 10:=d5 (j8 q1F)
lemma Vv:c5 vk 10:=d5 (Z (O (H (H j7))) (b6 Vu))
abbrev Fz:=l6 c9 jf Qx dx
abbrev dT:=w7 c9 jf kn gf km
abbrev gO:List g7:=[⟨0,Nat.sub 0xa5ad3a5295 (f7 Fz),Fz⟩]
lemma gE:gO.all (dT 14)=true:=by decide +kernel
lemma q1G:U c9 dx 14 dx:=x4 (a9 (O (E (H a8))) (N (E (F n5)))) (I B6 (I K1 (I Bs (I T6 (I (b7 4079 Vv) (I Cs (I Xj (I Uz a4)))))))) gE
lemma Vw:c5 xu 10:=d5 (Z (N (H (H j7))) (b6 F4))
lemma q1H:V mg ee 6:=Z (O (F (H j7))) Q9
lemma q1I:c5 53687299250 6:=d5 (Z (N (F (H j7))) (b6 R5))
lemma iP:c5 xz 3:=m5 (O (E (E j5))) a4 (N (F A6))
lemma q1J:c5 13315200 3:=d5 (Z (O (E (H j7))) (b6 iP))
lemma q1K:c5 57982283190 8:=d5 (Z (N (E (H j7))) (b6 T9))
set_option maxHeartbeats 0 in
lemma gF:a5 nz 2152746274 55843692692 gl sg 0x4634a52958cad3 10 [] Qy dy=true:=by decide +kernel
lemma Vx:V nz dy 10:=d7 (N (E (E j5))) (I (b7 4091 q1I) (I (b7 4091 q1J) (I (b7 4091 K2) (I (b7 4091 q1K) (I Sp (I (b7 4091 Bh) (I (b7 4091 Bv) (I (b7 4091 Ay) (I (b7 4091 S5) (I Tf (I (b7 4091 Un) a4))))))))))) gF
lemma q1L:V oe ee 10:=Z (O (G (F j7))) Vx
lemma Vy:c5 vr 8:=d5 (Z (N (G (F j7))) (b6 t6))
abbrev Ga:=l6 c9 jf Qz ee
abbrev dU:=w7 c9 jf kn gf mo
abbrev gP:List g7:=[⟨0,Nat.sub 0xace97a5655ace75 (f7 Ga),Ga⟩]
set_option maxHeartbeats 0 in
lemma gG:gP.all (dU 14)=true:=by decide +kernel
lemma q1M:U c9 ee 14 ee:=x4 (a9 (O (E (H a8))) (G (E n5))) (I Ct (I (b7 4087 Vw) (I (b7 4087 De) (I Co (I (b7 4087 S0) (I (b7 4087 L6) (I (b7 4087 B9) (I Vj (I q1H (I J8 (I q1L (I (b7 4087 Vy) a4)))))))))))) gG
lemma Vz:c5 kq 8:=d5 (Z (O (H (F j7))) (b6 t6))
lemma Wa:c5 vs 8:=d5 (Z (N (H (F j7))) (b6 Vz))
abbrev Gb:=l6 c9 jf Ra dy
abbrev dV:=w7 c9 jf kn gf mo
abbrev gQ:List g7:=[⟨0,Nat.sub 0x9d2b7a56b494a75 (f7 Gb),Gb⟩]
set_option maxHeartbeats 0 in
lemma gH:gQ.all (dV 14)=true:=by decide +kernel
lemma q1N:U c9 dy 14 dy:=x4 (a9 (O (E (H a8))) (H (E n5))) (I Bx (I (b7 4091 F4) (I (b7 4091 T1) (I (b7 4091 L6) (I (b7 4091 Bg) (I (b7 4091 t6) (I Cu (I Vi (I Vg (I (b7 4091 Wa) (I K6 (I Vx a4)))))))))))) gH
lemma q1O:V pe dw 9:=Z (O (F (F j7))) Ce
lemma q1P:V 41449687462 dw 9:=Z (N (F (F j7))) Tx
lemma Wb:V sw dw 10:=d7 (O Wz) (I F3 (I M2 (I V9 (I q1P a4)))) (O (E A6))
lemma q1Q:V 58888252854 dw 10:=Z (O (E (F j7))) Wb
lemma q1R:V vu dw 11:=d7 (N Wz) (I Us a4) (N (E A6))
lemma q1S:V 65447120700 dw 11:=Z (N (E (F j7))) q1R
lemma Wc:c5 wl 11:=d5 (Z (O (G (E j7))) (b6 L6))
abbrev Gc:=l6 c9 jf Rd dw
abbrev dW:=w7 c9 jf kn gf oi
abbrev gR:List g7:=[⟨0,Nat.sub zm (f7 Gc),Gc⟩]
set_option maxHeartbeats 0 in
lemma gI:gR.all (dW 14)=true:=by decide +kernel
lemma q1T:U c9 dw 14 dw:=x4 (a9 (O (E (H a8))) (F (E n5))) (I Vl (I (b7 4093 K2) (I Cm (I F3 (I (b7 4093 Df) (I (b7 4093 Vw) (I (b7 4093 T1) (I Xf (I M6 (I q1O (I q1Q (I Wb (I q1S (I (b7 4093 Bc) (I (b7 4093 Ay) (I (b7 4093 Wc) a4)))))))))))))))) gI
abbrev Gd:=l6 c9 jf Re dv
abbrev dX:=w7 c9 jf kn gf it
abbrev gS:List g7:=[⟨0,Nat.sub 0x15ad295 (f7 Gd),Gd⟩]
lemma gJ:gS.all (dX 14)=true:=by decide +kernel
lemma q1U:U c9 dv 14 dv:=x4 (a9 (O (E (H a8))) (O (E (E n5)))) (I Cy (I Um (I F0 (I Bw (I B8 a4))))) gJ
lemma q1V:c5 63250108090 8:=d5 (Z (N (G (E j7))) (b6 Cp))
lemma q1W:c5 32723558400 8:=d5 (Z (O (H (E j7))) (b6 t6))
lemma q1X:c5 13581555 8:=d5 (Z (N (H (E j7))) (b6 Vs))
lemma q1Y:c5 rp 5:=d5 (Z (O (F (E j7))) (b6 C6))
lemma q1Z:c5 56720621620 6:=d5 (Z (N (F (E j7))) (b6 Ba))
lemma q20:c5 1056698302 11:=d5 (Z (O (E (E j7))) (b6 L3))
lemma mT:c5 40349356069 6:=d5 (Z (N (E (E j7))) (b6 Tg))
abbrev Ge:=l6 c9 jf Rf (B 4095)
abbrev dY:=w7 c9 jf kn gf iu
abbrev Al:List g7:=[⟨0,Nat.sub rd (f7 Ge),Ge⟩]
abbrev v5:=Al.flatMap (fun s=>u9 c9 gf iu 13 (true,s))
abbrev v4:=Fu c9 jf kn gf iu 13
set_option maxHeartbeats 0 in
lemma cW:(v5.take 2).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cX:((v5.drop 2).take 2).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cY:((v5.drop 4).take 5).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cZ:((v5.drop 9).take 2).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dB:((v5.drop 11).take 6).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dC:((v5.drop 17).take 5).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dD:((v5.drop 22).take 5).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dE:((v5.drop 27).take 9).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dF:((v5.drop 36).take 5).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dG:((v5.drop 41).take 7).all (v4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cP:(v5.drop 48).all (v4)=true:=by decide +kernel
lemma dM:v5.all (v4)=true:=Xz cW (y6 cX (y6 cY (y6 cZ (y6 dB (y6 dC (y6 dD (y6 dE (y6 dF (y6 dG cP)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:Al.all (dY 14)=true:=Eg c9 jf kn gf iu 11 Al (by decide +kernel) dM
lemma q21:U c9 (B 4095) 14 (B 4095):=x4 (a9 (O (E (H a8))) (N (E (E n5)))) (I (b7 4095 Dd) (I (b7 4095 K2) (I (b7 4095 Bu) (I (b7 4095 Td) (I (b7 4095 C0) (I (b7 4095 Cp) (I (b7 4095 q1V) (I (b7 4095 C2) (I (b7 4095 Vt) (I (b7 4095 Vz) (I (b7 4095 q1W) (I (b7 4095 Vr) (I (b7 4095 q1X) (I (b7 4095 Vm) (I (b7 4095 Vu) (I (b7 4095 Vv) (I (b7 4095 Vk) (I (b7 4095 Df) (I (b7 4095 De) (I (b7 4095 L6) (I (b7 4095 T1) (I (b7 4095 B7) (I (b7 4095 q1Y) (I (b7 4095 C6) (I (b7 4095 J6) (I (b7 4095 J5) (I (b7 4095 Az) (I (b7 4095 Cr) (I (b7 4095 S6) (I (b7 4095 q1Z) (I (b7 4095 L3) (I (b7 4095 q20) (I (b7 4095 S3) (I (b7 4095 Rz) (I (b7 4095 Bg) (I (b7 4095 Vy) (I (b7 4095 Wa) (I (b7 4095 mT) (I (b7 4095 Wc) a4))))))))))))))))))))))))))))))))))))))) gK
abbrev bZ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:d6 c9 g4 kn gf 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aY:(u7 gf 0 0 14 [] c9 (l6 c9 g4 [] a3)).all (fun s=>bZ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:c5 c9 14:=bA cD h9 aY (I q27 (I q2d (I q2f (I q2g (I q2i (I q2o (I nI (I nJ (I qK (I qL (I qM (I qR (I qS (I qT (I qW (I zM (I zN (I zO (I zP (I zQ (I zR (I zS (I zW (I qa (I qb (I qd (I qe (I qf (I qg (I qk (I qm (I qo (I qq (I qr (I q1e (I q1f (I q1g (I q1h (I q1i (I q1j (I q1k (I q1l (I q1m (I q1G (I q1M (I q1N (I q1T (I q1U (I q21 a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(3109051746:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (3109051746:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124718__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ae:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,8]⟩,⟨.or,[2,11]⟩,⟨.or,[5,12]⟩,⟨.or,[1,12]⟩,⟨.and,[13,15]⟩,⟨.or,[3,7]⟩,⟨.or,[14,17]⟩,⟨.or,[10,14]⟩,⟨.or,[4,6]⟩,⟨.or,[1,17]⟩,⟨.not,[18]⟩,⟨.and,[19,21]⟩,⟨.and,[20,22]⟩,⟨.or,[23,24]⟩,⟨.or,[16,25]⟩],26⟩
theorem dJ:PEqualNP.MetaComplexity.FanInTwo Ae:=by
 intro g hg
 simp only [Ae,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124718__k15_aux
open PEqualNP.Outside.V_meta_124718__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124718__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3109051746 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3109051746 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ae, dJ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
