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
namespace PEqualNP.Outside.V_meta_124761__k15_aux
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
def k5:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k5 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k5 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k5 k (nu - 1) (insert z av))
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def Eq (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q1 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Eq bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i7:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q1 bop uop false s z s'/\i7 nu zs s') \/
   (0 < nu/\q1 bop uop true s z s'/\i7 (nu - 1) zs s')
variable {bop uop goal}
lemma A6 {k d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av) (f:d<=nu2) :
  k5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma N1 {k n d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k5 bop uop goal n nu2 av:=by
 have h1:k5 bop uop goal k nu2 av:=A6 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma C2 {k nu:ℕ} {av1 av2:ad α} (h:k5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma S9 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Dr {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k5 bop uop goal m mn av) :
  k5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using A6 (C2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Dd {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma Df {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m8 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dg {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m8 bop uop (u+1) (un+1) d (insert z av):=by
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
  (hr:m8 bop uop u un h s) (hs:q1 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using S9 (Df hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using S9 (Dg hr ha hz) (ce z e)
lemma Dc {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i7 bop uop goal d zs s) (g:d<=nu2) :
  i7 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dp {k nu:ℕ} {av:ad α} (h:k5 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i7 bop uop goal nu zs s:=by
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
lemma Cx {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  k5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,C2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,C2 hb f⟩)
lemma o2 {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Ux (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Uy (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i7 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma T6 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def G0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Eq bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G0 bop uop false ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\G0 bop uop true ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n7 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  i7 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Vd {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n7 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n7 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Wf {k j:ac} {s0 s1 g5:ad ℕ} {z1 z2:ℕ}
  (h1:q1 bop uop k s0 z1 s1) (h2:q1 bop uop j s1 z2 g5)
  (v:¬ G0 bop uop j z1 s1 z2 g5) :
  (∃ s' ⊆ s0,q1 bop uop k s' z1 g5) \/
  (z2 < z1/\∃ sm,q1 bop uop j s0 z2 sm/\q1 bop uop k sm z1 g5):=by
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
def D0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D0 xs ys)
 | _,_=>False
lemma Vc (d:W ℕ) {xs ys:W ℕ} (h:D0 xs ys) :
  D0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Wr:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D0 ys xs:=by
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
def q8 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q1 bop uop false s0 z sm/\q8 bop uop un zs sm s) \/
   (0 < un/\q1 bop uop true s0 z sm/\q8 bop uop (un - 1) zs sm s)
lemma Vp {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g5:ad ℕ}
  (h1:q8 bop uop u1 p s0 s1) (h2:q8 bop uop u2 q s1 g5) :
  q8 bop uop (u1+u2) (p++q) s0 g5:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Wg {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g5:ad ℕ} {z:ℕ}
  (h1:q8 bop uop un p s0 s1) (h2:q1 bop uop isU s1 z g5) :
  q8 bop uop (un+isU.toNat) (p++[z]) s0 g5:=by
 apply Vp h1
 cases isU with
 | false=>exact ⟨g5,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g5,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Up {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:q8 bop uop u1 p s0 s1) (h2:i7 bop uop goal u2 q s1) :
  i7 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Uz {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:q8 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g5:ad ℕ),
   m8 bop uop u un0 e s1->q8 bop uop un1 p s1 g5 ->
   m8 bop uop (u+p.length) (un0+un1) e g5:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g5 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g5 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Db hr i;have d:=ih (u+1) un0 un1 sm g5 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Db hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g5 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Us:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  q8 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\q8 bop uop d L f e/\q1 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Vn {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i7 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i7 bop uop goal m ys s')->¬ D0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   q8 bop uop h l s0 s ->
   i7 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q1 bop uop n s z2 d ->
    i7 bop uop goal i k d ->
    G0 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:G0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Us prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Wf zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        S9 (Uz hs0 u) hs'sub
       have w:i7 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Cx w
       have zi:k5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        A6 (Dr zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Dp zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i7 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i7 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i7 bop uop goal m ys s0 :=
        Dc (Up u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:D0 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Vc prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':q8 bop uop (h+n.toNat) (l++[z2]) s0 d:=Wg x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Wj {k nu:ℕ} {g:ad ℕ} (h:k5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Dp h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i7 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Wr t (fun xs=>∃ s ⊆ g,i7 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Vn hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Ya {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Yk {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma S3 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ya L f c h1 h2
lemma K6 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Yk L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Yc {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma L5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma El {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i1 (a b:ℕ):land a b=a&&&b:=rfl
lemma i5 (a b:ℕ):lor a b=a|||b:=rfl
lemma r0 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g2 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def b5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma N6 (x l:ℕ):b5 x l=(x/64^l) % 64:=by
 unfold b5;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o8 (x:ℕ):b5 x 0=x % 64:=by rw[N6];simp
lemma o7 (x l:ℕ):b5 x (l+1)=b5 (x/64) l:=by
 rw[N6,N6,Nat.div_div_eq_div_mul,cn,co]
lemma t8 (x y l:ℕ):b5 (x&&&y) l=b5 x l&&&b5 y l:=by
 unfold b5;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o9 (x y l:ℕ):b5 (x|||y) l=b5 x l|||b5 y l:=by
 unfold b5;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma T2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b5 x l+b5 y l < 64) ->
  x+y < 64^L/\∀ l < L,b5 (x+y) l=b5 x l+b5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b5 (x/64) l+b5 (y/64) l < 64:=fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o8,o8,o8,g]
    | succ l=>rw[o7,o7,o7,h];exact f l (dc hl)
lemma l7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b5 y l<=b5 x l) ->
  x - y < 64^L/\∀ l < L,b5 (x - y) l=b5 x l - b5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o8] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,b5 (y/64) l<=b5 (x/64) l:=fun l hl=>by
   simpa[o7] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b5 b l<=b5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o8,o8,o8,f]
  | succ l=>rw[o7,o7,o7,i];exact e l (dc hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def k8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k8 K rest
lemma t6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32<=b5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f7]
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
  rw[e];unfold f7;have hm:(32+64*f7 L) % 64=32:=by omega
  have hd:(32+64*f7 L)/64=f7 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o8];exact h0
    | succ l=>rw[o7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma L7 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  k8 K d < 64^d.length /\
  ∀ l < d.length,b5 (k8 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k8;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o8];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o7];have g:((32+K - p.2)+64*k8 K e)/64=k8 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma O0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Wx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Vw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Wi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Wy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n4 n
lemma U3 (L:ℕ):n4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma F3 (L l:ℕ) (hl:l < L):b5 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[o8];omega
  | succ l =>
   rw[o7];have d:(1+64*n4 L)/64=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ur (L:ℕ):f7 L=32*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f7 n4;rw[ih];omega
lemma Wa (L:ℕ):shiftRight (f7 L) 5=n4 L:=by
 change (f7 L)>>>5=n4 L;rw[Nat.shiftRight_eq_div_pow,Ur];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma G6 (x y l:ℕ):b5 (x^^^y) l=b5 x l^^^b5 y l:=by
 unfold b5;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Dy {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dl:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b5 x l=b5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Xe {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Xl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma U6 (a b:ℕ):a<=a|||b:=by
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
lemma U2 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact U6 (a&&&b) a
lemma Dm (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact U2 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g1 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j5 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ei (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y0 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Dh {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j5 M' av (a&&&M')) (hb:j5 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q7];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y0 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y0 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Di {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j5 M' av (a&&&M')) (hz:z ∈ g1 M a) :
  j5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g1 M' a'):=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[G1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g0 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma t7 (M' w:ℕ):g0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g0;simp
lemma Cv {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i7 (e8 M) (g1 M) f nu zs s ->
   (∀ w ∈ s,j5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g0 M' w=true)).card<=zs.length /\
    k5 (e8 M') (g1 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g0 M' f=false:=by
   cases h:g0 M' f
   . rfl
   . rcases (t7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g0 M' w=true)=∅:=by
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
    have e:∀ w ∈ d,j5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g0 M' w=true)).card <=
      (d.filter (fun w=>g0 M' w=true)).card +
      (if g0 M' a=true then 1 else 0)+(if g0 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g0 M' w=true))
      (d.filter (fun w=>g0 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g0 M' w=true)).card <=
       (if g0 M' a=true then 1 else 0)+(if g0 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g0 M' w=true)).card =
      (d.filter (fun w=>g0 M' w=true)).card+(if g0 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g0 M' a=true->g0 M' b=true->g0 M' z=true:=by
     intro j l;rw[t7] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g0 M' a=true\/g0 M' b=true\/g0 M' z=true
    . have i:j5 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (t7 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q7,h0];left;simp
           . rw[r8,h0,Nat.zero_or];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q7,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,y0 (by rw[bn,cm])];right;left;rfl
       . rcases (t7 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q7,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q7,h1,bn,cm];exact k
           . rw[r8,h1,y0 (by rw[bn,cm])];right;left;rfl
       . rcases (t7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g0 M' a<;>cases l:g0 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g0 M' a=false:=df.mpr j;have hfb':g0 M' b=false:=df.mpr l;have hfz':g0 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Dh av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g0 M' z=g0 M' a:=by
     rw[zb,Bool.eq_iff_iff,t7,t7,G1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g0 M' w=true)).card <=
      (d.filter (fun w=>g0 M' w=true)).card+(if g0 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g0 M' a=true then {a} else ∅)
      (d.filter (fun w=>g0 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g0 M' w=true)).card =
      (d.filter (fun w=>g0 M' w=true)).card+(if g0 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g0 M' a=true
    . have i:j5 M' av (z&&&M'):=by
       rcases (t7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,A6 hb' (by omega)⟩
    . rcases Di z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,A6 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def v7:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*v7 l
lemma V7 (l:W ac) (i:ℕ):(v7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[v7]
 | cons b l ih =>
  cases i with
  | zero=>simp only[v7,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[v7];cases b
   . simp
   . simp;omega
lemma O8 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q4 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma lF (d:W (ℕ×ℕ)) (w:ℕ):q5 d w=v7 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q5 tl w))) (Nat.mul 2 (q5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[O8,ih,bL,v7];cases w.testBit pq.1<;>simp
lemma lE (d:W (ℕ×ℕ)) (w:ℕ):q4 d w=v7 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q4 tl w))) (Nat.mul 2 (q4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[O8,ih,bL,v7];cases w.testBit pq.2<;>simp
lemma Dw {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q5 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[lF,V7,Dw]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q4 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[lE,V7,Dw]
lemma Ys (d:W (ℕ×ℕ)) (a b:ℕ):q5 d (a&&&b)=q5 d a&&&q5 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma Zi (d:W (ℕ×ℕ)) (a b:ℕ):q5 d (a|||b)=q5 d a|||q5 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma Yq (d:W (ℕ×ℕ)) (a b:ℕ):q4 d (a&&&b)=q4 d a&&&q4 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma Yy (d:W (ℕ×ℕ)) (a b:ℕ):q4 d (a|||b)=q4 d a|||q4 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma Yt {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q5 d (M^^^a)=(2^d.length - 1)^^^q5 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Yr {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q4 d (M^^^a)=(2^d.length - 1)^^^q4 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def G8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def W0 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>W0 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!W0 (p,q)).map fun q=>(p,q))
lemma U1 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M d cells<->pq ∈ G8 M d cells:=by
 simp only[t0,G8,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:W0 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma V2 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t0 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[U1] at e;simp only[G8,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure G where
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
 ws:W G
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:G->ℕ->n6->n6
inductive e6 where
 | nil:e6
 | cons:G->ℕ->ℕ->e6->e6
inductive d6 where
 | nil:d6
 | cons:G->ac->ℕ->d6->d6
section FastEval
def h7 (n:ℕ) (f:ℕ->ac):ac:=f n
def K5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f2 (n:ℕ) (f:ℕ->ac):h7 n f=f n:=rfl
lemma X6 {α:Type} (n:ℕ) (f:ℕ->α):K5 n f=f n:=rfl
lemma e9 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma z3 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f8 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f9 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i2 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def z5 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Yu (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=true:=by
 unfold i2;simp only[g2];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Yf (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z5 ls a s=true:=by
 unfold z5;simp only[g2];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i2 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i2;simp only[g2]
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
def e7 (d:ac) (w:G):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c6 (d:ac) (ws:W G):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma y7 (d:ac):c6 d []=0:=rfl
lemma n8 (d:ac) (w:G) (ws:W G):c6 d (w::ws)=(e7 d w)|||c6 d ws:=rfl
lemma y3 (d:ac) (l1 l2:W G):c6 d (l1++l2)=c6 d l1|||c6 d l2:=by
 induction l1 with
 | nil=>simp[y7]
 | cons x xs ih=>simp[n8,ih,bk]
lemma U9 (d:ac) (l:W G):c6 d l.reverse=c6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,y3,ih,n8,n8,y7,cs,bl]
lemma l8 (d:ac) (ws:W G) (r:ℕ) :
  (c6 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[y7]
 | cons w ws ih=>simp[n8,ih]
def a7 (ws:W G):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b3 (ws:W G):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D3 (d:ac):W G->W ℕ
 | []=>[]
 | _::tl =>
  let e:=D3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g5::_=>lor (e7 d w2) g5::e
  | _,[]=>[0]
lemma Xp (d:ac):∀ ws:W G,
  D3 d ws=match ws with | []=>[] | _::tl=>c6 d tl::D3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D3
   simp only[ih];rfl
lemma m2 (ws:W G):a7 ws=c6 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (c6 false ws);rw[ih]
lemma j4 (ws:W G):b3 ws=c6 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b3 ws)=lor w.s1 (c6 true ws);rw[ih]
def q3:W G->n6
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (q3 tl)
def f3:W G->e6
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (a7 tl) (f3 tl)
def C9 (l:n6):W G:=n6.rec (motive:=fun _=>W G) [] (fun w _ _ ih=>w::ih) l
def l5 (l:e6):W G:=e6.rec (motive:=fun _=>W G) [] (fun w _ _ _ ih=>w::ih) l
lemma U0 (ws:W G):C9 (q3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::C9 (q3 tl)=w::tl;rw[ih]
lemma j0 (ws:W G):l5 (f3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l5 (f3 tl)=w::tl;rw[ih]
def X5 (ws:W G) (k:ℕ->e6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma O2 (ws:W G) (k:ℕ->e6->ac) :
  X5 ws k=k (a7 ws) (f3 ws):=by
 have go:∀ (l:W G) (k2:ℕ->ℕ->e6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a7 l) (b3 l) (f3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f4 (ck:G->ac):W G->d6
 | []=>.nil
 | w::tl=>.cons w (ck w) (b3 tl) (f4 ck tl)
def k7 (l:d6):W G:=d6.rec (motive:=fun _=>W G) [] (fun w _ _ _ ih=>w::ih) l
lemma m3 (ck:G->ac) (ws:W G):k7 (f4 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k7 (f4 ck tl)=w::tl;rw[ih]
def X1 (pz h:ℕ) (ws:W G) (k:ℕ->d6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma N7 (pz d:ℕ) (ws:W G) (k:ℕ->d6->ac) :
  X1 pz d ws k=k (a7 ws) (f4 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W G) (k2:ℕ->ℕ->d6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (a7 l) (b3 l) (f4 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f4]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def V9 (ws:W G) (k:ℕ->d6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Dz (ws:W G) (k:ℕ->d6->ac) :
  V9 ws k=k (a7 ws) (f4 (fun _=>false) ws):=by
 have go:∀ (l:W G) (k2:ℕ->ℕ->d6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (a7 l) (b3 l) (f4 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def O5 (ws:W G) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma O1 (ws:W G):∀ k,O5 ws k=k (a7 ws) (q3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change O5 tl _=_;rw[ih];rfl
def f5:W G->ℕ
 | []=>0
 | w::tl=>w.s1|||f5 tl
def e4:W G->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f5 tl)|||e4 tl
lemma G5 (l1 l2:W G):f5 (l1++l2)=f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih,bk]
lemma N3 (l1 l2:W G):e4 (l1++l2)=(f5 l1&&&f5 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f5,e4]
 | cons w tl ih =>
  simp only[ci,e4,f5,G5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f5 tl).testBit r<;>cases (f5 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma M8 (l:W G):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,G5,ih];simp[f5,bl]
lemma V4 (l:W G):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,N3,M8,ih];simp only[f5,e4,cs,Nat.and_zero];rw[bo,bl]
lemma V5 (ws:W G) (r:ℕ) :
  (f5 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih]
lemma F4 (ws:W G) (r:ℕ) :
  (e4 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[V5,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[V5,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W G) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma t9 (ws:W G):∀ s d k,
  r9 ws s d k=k (s|||f5 ws) (d|||(s&&&f5 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f5,e4]
 | cons w tl ih =>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f5,i5,bk]
  . simp only[f5,e4,i5,i1];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f5 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Ej (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Xg (ws:e6):∀ s d k,Ej ws s d k=r9 (l5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m4 (d:ℕ) (w:G):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def v8 (d:ℕ) (w:G):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W G->ℕ
 | []=>0
 | w::tl=>v8 d w|||n5 d tl
lemma M5 (d:ℕ) (l1 l2:W G) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma T9 (d:ℕ) (l:W G):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,M5,ih];simp[n5,bl]
lemma Wm (d:ℕ) (ws:W G) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(v8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def n9 (d:ℕ) (ws:W G) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma N2 (d:ℕ) (ws:W G):∀ e k,
  n9 d ws e k=(ws.all (m4 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n9,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (n9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (n9 d tl (lor e w.a0) k) (n9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g2,ih,all_cons,m4,v8,n5,i5,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def H1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Xf (d:ℕ) (ws:e6):∀ e k,H1 d ws e k=n9 d (l5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (H1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (H1 d tl (lor e w.a0) k) (H1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def k9 (f:ℕ) (ws:W G):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;n9 e ws 0 fun g=>beq g f
lemma G4 (d:ℕ) (ws:W G) :
  k9 d ws=(ws.all (m4 (d^^^e4 ws))&&beq (n5 (d^^^e4 ws) ws) d):=by
 unfold k9;rw[t9,N2];simp
def U4 (k h g f:ℕ) (i j:W G) (e:e6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun g5 d2 =>
 Ej e g5 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n9 d i l fun c1 =>
    n9 d j c1 fun c2 =>
    H1 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def z6 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W G):W G:=e.reverse++(f.reverse++d)
lemma L6 (g:ℕ) (nw:G) (e f:W G) (d:e6) :
  U4 g nw.s0 nw.s1 nw.a0 e f d =
   k9 g (nw::e5 e f (l5 d)):=by
 unfold U4;rw[t9,t9,Xg,t9,G4]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e4 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e4 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (l5 d))|||e4 (l5 d))) =
   e4 (nw::e5 e f (l5 d)):=by
  simp only[e5,e4,N3,G5,V4,M8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f5 (l5 d)).testBit r<;>cases (e4 (l5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l5 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l5 d))
 simp only[g2,Xf,N2,e5,all_cons,all_append,all_reverse,
  m4,v8,n5,M5,T9,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def V8 (ws:d6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Dv (ws:d6):∀ s d k,V8 ws s d k=r9 (k7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def y6 (d:ℕ) (ws:d6) (e:ℕ) (k:ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Du (d:ℕ) (ws:d6):∀ e k,y6 d ws e k=n9 d (k7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (y6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (y6 d tl (lor e w.a0) k) (y6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def L2 (j m k l:ℕ) (e:G) (h i:W G) (f:d6):ac :=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r9 i s1 d1 fun g5 d2 =>
 V8 f g5 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (n9 d h (lor g e.s0) fun c1 =>
      n9 d i c1 fun c2 =>
      y6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (n9 d h (lor g e.a0) fun c1 =>
      n9 d i c1 fun c2 =>
      y6 d f c2 fun c3=>beq c3 j)
     (n9 d h (lor g e.s1) fun c1 =>
      n9 d i c1 fun c2 =>
      y6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma x7 (i:ℕ) (nw d:G) (f g:W G) (e:d6) :
  L2 i nw.s0 nw.s1 nw.a0 d f g e =
   k9 i (nw::d::e5 f g (k7 e)):=by
 unfold L2;rw[t9,t9,Dv,t9,G4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f5 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f5 f)&&&f5 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f5 f)|||f5 g)&&&f5 (k7 e))|||e4 (k7 e))) =
   e4 (nw::d::e5 f g (k7 e)):=by
  simp only[e5,e4,f5,N3,G5,V4,M8,i1,i5];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f5 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f5 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f5 (k7 e)).testBit r<;>cases (e4 (k7 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k7 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k7 e))
 simp only[g2,Du,N2,e5,all_cons,all_append,all_reverse,
  m4,v8,n5,M5,T9,i5,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def L1 (k h g f:ℕ) (i j:W G) (e:d6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun g5 d2 =>
 V8 e g5 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n9 d i l fun c1 =>
   n9 d j c1 fun c2 =>
   y6 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma K8 (g:ℕ) (nw:G) (e f:W G) (d:d6) :
  L1 g nw.s0 nw.s1 nw.a0 e f d =
   k9 g (nw::e5 e f (k7 d)):=by
 unfold L1;rw[t9,t9,Dv,t9,G4]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e4 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e4 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (k7 d))|||e4 (k7 d))) =
   e4 (nw::e5 e f (k7 d)):=by
  simp only[e5,e4,N3,G5,V4,M8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f5 (k7 d)).testBit r<;>cases (e4 (k7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k7 d))
 simp only[g2,Du,N2,e5,all_cons,all_append,all_reverse,
  m4,v8,n5,M5,T9,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def W5 (d:ℕ) (ws:W G)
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
lemma Ea (d:ℕ) (ws:W G) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  W5 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m4 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W G) (f:W G) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m4 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m4 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g2,↓reduceIte] using this
       . simp only[ci,Nat.beq,g2];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold W5;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B0 (z:ℕ) (ws:W G):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Zj (z:ℕ) (ws:W G):B0 z ws=(ws.map G.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (B0 z xs) true (beq z x.tt)=_;rw[g2,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def s6 (d z:ℕ) (ws:W G):ac:=Bool.rec (Bool.rec (Bool.rec true false (B0 z ws)) false (beq z d)) false (beq z 0)
def n1 (z:ℕ) (ws:W G):ac:=Bool.rec (Bool.rec true false (B0 z ws)) false (beq z 0)
def n2 (d z:ℕ) (ws:W G):ac:=Bool.rec (Bool.rec true false (B0 z ws)) false (beq z d)
lemma Dx {d z:ℕ} {ws:W G} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map G.tt) :
  s6 d z ws=true:=by
 unfold s6;simp only[g2,Zj]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map G.tt).contains z=false:=by
  cases h:(ws.map G.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Va {d z:ℕ} {ws:W G} (h:s6 d z ws=true) :
  n1 z ws=true:=by
 unfold s6 at h;unfold n1;simp only[g2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B0 z ws<;>simp_all
lemma Vj {d z:ℕ} {ws:W G} (h:s6 d z ws=true) :
  n2 d z ws=true:=by
 unfold s6 at h;unfold n2;simp only[g2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B0 z ws<;>simp_all
def i4 (xs d:W G) (k:W G->ac):ac:=List.rec (motive:=fun _=>W G->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k4 (xs:W G):∀ d k,i4 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i4 xs (x::d) k=_;rw[ih];simp
def u4 (d:ℕ) (ws:W G):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Eg (d:ℕ) (ws:W G):u4 d ws=(ws.map G.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u4];rfl
  | cons _ _=>simp[u4]
def u5 (nb:ac) (d e:ℕ) (ws:W G):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x3 (nb:ac) (f d e:ℕ) (ws:W G):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:W G):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma v6 (ws:W G):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw[ih]
def i8 (d tt g h f e i:ℕ) (a b:G) (k:G->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def i9 (d tt g h f e i:ℕ) (a b:G) (k:G->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def W6 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W G->ac) (ws:W G)
  (a:G) (l j:W G):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a7 l) (a7 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i4 l j fun r =>
        let nw:G:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (s6 k tt ws))
    (beq (land f d) d))
  (z5 ls a.tt tt)
def A9 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W G->ac) (ws:W G):W G->W G->ac:=fun l f=>List.rec (motive:=fun _=>W G->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (W6 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def F9 (t e d pz:ℕ) (n:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (q k:ℕ) (p s:W G) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i8 d tt i j h g o a b fun nw=>i4 s (C9 l) fun m=>i4 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def G2 (o u e d pz:ℕ) (n:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (s k:ℕ) (q t:W G) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;i9 d tt i j h g p a b fun nw=>i4 t (C9 l) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def G3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W G->ac) (ws:W G)
  (p:n6) (f:W G) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (G2 o n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (F9 n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt)))
     m [] e))
  p f e
def C7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (u:ac) (a b:G) (z2 y:ℕ) (z z0:W G) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:G->W G->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i8 e tt o v n l x a b fun nw =>
       i4 z0 (C9 t) fun m=>i4 z m fun r=>k nw r)
      (i9 e tt o v n l x a b fun nw =>
       i4 z0 (C9 t) fun m=>i4 z m fun r=>k nw r)
      u)
    (Bool.rec (n1 tt ws) (n2 z1 tt ws) u)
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
def N4 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W G->ac) (ws:W G) (t:n6) (i:W G) (g:ℕ):ac:=n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;C7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;C7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) r [] g)) t i g
def y8 (ls:ℕ)
  (n o:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:G) (f:W G) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:G) (f:W G) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:G) (f:W G) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:G) (f:W G) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:G) (f:W G) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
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
     (e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v4 (ls:ℕ)
  (k l:G->ac->G->ac->ℕ->ℕ->W G->W G->d6->ℕ->ac)
  (l1:d6):ac :=
 let n (a:G) (ka:ac) (e:W G) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:G) (ka:ac) (e:W G) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:G) (ka:ac) (e:W G) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:G) (ka:ac) (e:W G) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:G) (ka:ac) (e:W G) (m:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d6.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def G7 (d:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (n o:W G) (j:d6) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i8 d tt f i h e l a b fun nw=>i4 o (k7 j) fun m=>i4 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def H0 (l d:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (o p:W G) (j:d6) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;i9 d tt f i h e n a b fun nw=>i4 p (k7 j) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 l tt ws)
def A7 (s f e:ℕ) (p:ℕ->ℕ->W G->ac) (ws:W G) (a b d:G) (j:ℕ) (o q:W G) (k:d6) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i8 e tt n t h g l a b fun nw=>i4 q (k7 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (L2 s h g l d o q k)) (z6 s j h l d.s0 d.a0)) (beq (land i f) f)
def A8 (t s f e:ℕ) (p:ℕ->ℕ->W G->ac) (ws:W G) (a b d:G) (j:ℕ) (o q:W G) (k:d6) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n u h g l a b fun nw=>i4 q (k7 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 t tt ws)) (L2 s h g l d o q k)) (z6 s j h l d.s0 d.a0)) (beq (land i f) f)
def V3 (l f e:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (q s:W G) (j:d6) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i8 e tt i n h g o a b fun nw=>i4 s (k7 j) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def V6 (n l f e:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (s t:W G) (j:d6) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;i9 e tt i o h g p a b fun nw=>i4 t (k7 j) fun m=>i4 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def B8 (m e d pz:ℕ) (i:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (k f:ℕ) (j l:W G) (h:d6) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (G7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def C1 (j n e d pz:ℕ) (i:ℕ->ℕ->W G->ac) (ws:W G) (a b:G) (l f:ℕ) (k m:W G) (h:d6) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (H0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def M2 (l e d pz:ℕ) (j:ℕ->ℕ->W G->ac) (ws:W G) (a b g:G) (s p:ℕ) (q r:W G) (i:d6) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (A7 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (G7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def M3 (k m e d pz:ℕ) (j:ℕ->ℕ->W G->ac) (ws:W G) (a b g:G) (t q:ℕ) (r s:W G) (i:d6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (A8 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (H0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W G->ac) (ws:W G) (a:G) (ka:ac) (b:G) (kb:ac) (s r:ℕ) (p q:W G) (h:d6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V3 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (A7 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (A7 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (G7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W G->ac) (ws:W G) (a:G) (ka:ac) (b:G) (kb:ac) (t s:ℕ) (q r:W G) (h:d6) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V6 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (A8 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (A8 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (H0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def W8 (l e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a:G) (ka:ac) (b:G) (kb:ac) (j f:ℕ) (i k:W G) (g:d6) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (B8 l e d pz h ws a b j f i k g tt)
       (M2 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (M2 l e d pz h ws a b a j f i k g tt)
       (o5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def X3 (i m e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a:G) (ka:ac) (b:G) (kb:ac) (k f:ℕ) (j l:W G) (g:d6) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (C1 i m e d pz h ws a b k f j l g tt)
       (M3 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (M3 i m e d pz h ws a b a k f j l g tt)
       (o6 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def U7 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W G->ac) (ws:W G) (l1:d6):ac :=
 let dA:=B8 s o k pz r ws
 let dO:=C1 v s o k pz r ws
 let m (a:G) (e:W G) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:G) (e:W G) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:G) (e:W G) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:G) (e:W G) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:G) (e:W G) (l:d6) (d:ℕ):ac :=
  d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d6.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def D5 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W G->ac) (ws:W G) (l1d:d6):ac :=
 Bool.rec
  (let ck (w:G):=beq (land (sub pz w.c) h) h
   let drA:=B8 m h e pz l ws
   let drO:=C1 n m h e pz l ws
   let doA:=W8 m h e pz l ws
   let doO:=X3 n m h e pz l ws
   r9 ws 0 0 fun _ d =>
   W5 (xor m d) ws
    (X1 pz h ws fun _ p=>v4 ls doA doO p)
    (fun v1 =>
     v4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v4 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (U7 n m h e ls pz l ws l1d))
  (X1 pz h ws fun _ p =>
   v4 ls (o5 m h e pz true l ws) (o6 n m h e pz true l ws) p)
  (beq o m)
def F6 (j g e pz:ℕ) (s:ℕ->ℕ->W G->ac) (ws:W G)
  (a b:G) (u p:ℕ) (q t:W G) (k:d6) (tt:ℕ):ac :=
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
       (i8 e tt l o h f n a b fun nw =>
        i4 t (k7 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (L1 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def F8 (u j g e pz:ℕ) (s:ℕ->ℕ->W G->ac) (ws:W G)
  (a b:G) (v p:ℕ) (q t:W G) (k:d6) (tt:ℕ):ac :=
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
       (i9 e tt l o h f n a b fun nw =>
        i4 t (k7 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 u tt ws))
      (L1 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def W3 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W G->ac) (ws:W G) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:G) (t l u n:ℕ) (o p:W G) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:G->W G->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i8 g tt x z1 j i q a b fun nw=>i4 p (l5 f) fun m=>i4 o m fun r=>k nw r)
     (i9 g tt x z1 j i q a b fun nw=>i4 p (l5 f) fun m=>i4 o m fun r=>k nw r)
     z0)
    (Bool.rec (n1 tt ws) (n2 zc tt ws) z0)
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
       (U4 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:G) (t l u n:ℕ) (o p:W G) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:G) (t l u n:ℕ) (o p:W G) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 y8 ls za zb l2
def H6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W G->ac) (ws:W G) (j:d6):ac :=
 Bool.rec
  (v4 ls (fun a _ b _=>F6 h e d pz f ws a b)
          (fun a _ b _=>F8 i h e d pz f ws a b) j)
  (X5 ws fun _ l2=>W3 i h e d ls pz f ws l2)
  (beq g h)
def H7 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W G->ac) (ws:W G) (l2:e6):ac :=
 let bOneG (w:ac) (a b:G) (t i:ℕ) (o p:W G) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:G->W G->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i8 g tt h l x q z0 a b fun nw =>
         i4 p (l5 f) fun m=>i4 o m fun r=>k nw r)
        (i9 g tt h l x q z0 a b fun nw =>
         i4 p (l5 f) fun m=>i4 o m fun r=>k nw r)
        w)
     (Bool.rec (n1 tt ws) (n2 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (k9 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:G) (t i _ _:ℕ) (o p:W G) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:G) (t i _ _:ℕ) (o p:W G) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 y8 ls y za l2
def N8 (j i k g e nk:ℕ) (f:ℕ->ℕ->W G->ac) (ls pz:ℕ) (ws:W G):ac:=let sz:=g6 ws;let d:=succ nk;Bool.rec (Bool.rec false (O5 ws fun h l0=>Bool.rec false (Bool.rec (N4 j k g e d sz ls pz f ws l0 [] 0) (G3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u4 i ws)
def O3 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W G->ac) (ls pz:ℕ) (ws:W G):ac:=let sz:=g6 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (X5 ws fun d l2=>Bool.rec (A9 h j g d ls pz true i ws ws []) true (H7 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (V9 ws fun d l1d=>Bool.rec (A9 h j g d ls pz true i ws ws []) true (D5 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (V9 ws fun d m=>Bool.rec (A9 h j g d ls pz false i ws ws []) true (H6 h j g f d ls pz k ws m)) (beq sz e)) (O5 ws fun d l0=>Bool.rec false (G3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u4 l ws)
def v3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W G->ac)×(ℕ->ℕ->W G->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W G->ac)×(ℕ->ℕ->W G->ac)) (fun _ _ ws=>u4 d ws,fun _ _ ws=>u4 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W G->ac)×(ℕ->ℕ->W G->ac)) (fun _ _ ws=>u5 false d f ws,fun _ _ ws=>u5 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W G->ac)×(ℕ->ℕ->W G->ac)) (fun _ _ ws=>x3 false h d f ws,fun _ _ ws=>x3 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W G->ac)×(ℕ->ℕ->W G->ac)) (fun ih0 ih1=>(N8 h d i g e (succ (succ k2)) ih0,O3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j7 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W G):ac:=if nb then (v3 g d e h f k).2 ls pz ws else (v3 g d e h f k).1 ls pz ws
lemma M0 (f e g h d k:ℕ) :
  v3 f e g h d (k+3) =
   (N8 f e h d (shiftRight d 5) (k+2)
    (v3 f e g h d (k+2)).1,
    O3 f e h d (shiftRight d 5) (k+2)
    (v3 f e g h d (k+2)).1
    (v3 f e g h d (k+2)).2):=by
 rfl
def z4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W G):W g7:=if chkT then (if beq (c6 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k9 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j6 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W G)
  (a b:G) (sa sb pmCut:ℕ) (r u:W G) (h:ac):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n2 v tt ws else n1 tt ws) then [] else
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
 let nw:G:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then z4 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n a.s0 a.a0)
  then z4 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||z6 g other j n b.s0 b.a0)
  then z4 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then z4 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j8 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W G) (a:G) (sa:ℕ) (j:W G) :
  W G->W G->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  j6 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j6 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i3 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W G):W G->W G->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  j8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i3 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def C6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W G) (a:G) (f:ℕ) (r k:W G):W g7 :=
 let tt:=xor h a.tt
 if !z5 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !s6 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:G:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c6 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def u6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W G):W G->W G->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  C6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  u6 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def s7 (f g e nk:ℕ) (p:ac×g7):W (ac×g7) :=
 let sz:=g6 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c6 false p.2.ws) g then
   (i3 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i3 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma l9 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m0 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W G) (f:g7->ac) :
  (z4 d chkT chkS ls pz c).any f =
   if chkT then (beq (c6 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (k9 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z4;cases chkT<;>cases chkS<;>cases beq (c6 false c) d<;>cases k9 d c<;>simp
lemma L3 (nw a b:G) (e f d:W G) :
  c6 false (nw::a::b::e5 e f d) =
   lor (a7 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m2,n8,y3,U9,e7,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 false e).testBit r<;>cases (c6 false f).testBit r<;>cases (c6 false d).testBit r<;>rfl
lemma x9 (nw a:G) (e f d:W G) :
  c6 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (a7 e) (a7 f)) (a7 d)) nw.s0) a.s0:=by
 simp only[e5,m2,n8,y3,U9,e7,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 false e).testBit r<;>cases (c6 false f).testBit r<;>cases (c6 false d).testBit r<;>rfl
lemma Wh (o l e d ls pz:ℕ) (j:ℕ->ℕ->W G->ac)
  (ws:W G) (a b:G) (k:ℕ) (m n f:W G) :
  (Bool.rec false
   (F9 l e (shiftRight e 5) pz j ws a b k (a7 f) m n (q3 f) (land a.tt b.tt))
   (i2 ls a.tt b.tt (land a.tt b.tt))) =
  (j6 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold F9 i8 j6 e5;simp only[g2,k4,U0,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c6 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n1 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[i,g,m0]
lemma Wo (g m e d ls pz:ℕ) (k:ℕ->ℕ->W G->ac)
  (ws:W G) (a b:G) (l:ℕ) (n o f:W G) :
  (Bool.rec false
   (G2 g m e (shiftRight e 5) pz k ws a b l (a7 f) n o (q3 f) (lor a.tt b.tt))
   (i2 ls a.tt b.tt (lor a.tt b.tt))) =
  (j6 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold G2 i9 j6 e5;simp only[g2,k4,U0,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c6 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n2 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (lor a.tt b.tt) ws<;>simp[j,i,m0]
lemma M4 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W G->ac) (ws:W G) :
  ∀ m g n,
   G3 i l d (shiftRight d 5) ls pz f ws (q3 m) g n =
    (i3 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (G2 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (F9 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt)))
    (q3 m) k j =
   (j8 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (G2 i l d (shiftRight d 5) pz f ws a b j (a7 h) g k (q3 h) tt) (i2 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (F9 l d (shiftRight d 5) pz f ws a b j (a7 h) g k (q3 h) tt) (i2 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[j8,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f2];simpa only[e5,bd] using Wh i l d e ls pz f ws a b j g k h
   . congr 1;rw[f2];simpa only[e5,bd] using Wo i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold G3
  change Bool.rec (motive:=fun _=>ac) (G3 i l d (shiftRight d 5) ls pz f ws (q3 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i3,e7,aq];congr 1;exact o a g q [] n
lemma Dt (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W G->ac) (ws:W G)
  (y:sz<=e) :
  ∀ r i n,
   N4 h o d (shiftRight d 5) e sz ls pz l ws (q3 r) i n =
    (i3 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:G) (j:ℕ) (i k f:W G),
   (Bool.rec false
    (h7 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (h7 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h7 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        C7 h o d (shiftRight d 5) e sz pz l ws g a b j (a7 f) i k (q3 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i2 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j6 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold C7 i8 i9 j6 e5
  simp only[f2,g2,z3,k4,U0,m2,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i2 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l9,m0,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i2 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l9,m0,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold N4
  change Bool.rec (motive:=fun _=>ac) (N4 h o d (shiftRight d 5) e sz ls pz l ws (q3 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i3,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (h7 (lor a.lo b.lo) fun p=>h7 (lor a.hi b.hi) fun q =>
            C7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (h7 (land a.lo b.lo) fun p=>h7 (land a.hi b.hi) fun q =>
            C7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt)))
     (q3 rem2) k j =
    (j8 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) _)) true (h7 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[j8,e7,aq,bd];congr 1
    . rw[f2];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f2];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma V1 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W G->ac) (ws:W G)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   A9 i l e j ls pz d k ws o g=true ->
    (u6 i l e f sz ls pz ws o g (a7 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (A9 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[u6,aq,af];rcases h with h1 | h2
  . left;unfold C6;simp only[W6,g2,k4,m2] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:z5 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:s6 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,z3,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             l9,List.any_cons,bc,bq,p,ak,
             <- u,m2,af]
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
    have r:a7 (a::g)=lor (a7 g) a.s0:=by
     change a.s0|||a7 g=a7 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev E7 (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (a:G) (pre:W G) (l:e6) (mid:W G) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev K1 (ls:ℕ) (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (a:G) (pre:W G) (l:e6) (mid:W G) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev K0 (ls:ℕ) (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (a:G) (pre:W G) (l:e6) (mid:W G) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I1 (ls:ℕ) (doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (a:G) (pre:W G) (l:e6) (mid:W G) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I0 (ls:ℕ) (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (a:G) (pre:W G) (l:e6) (mid:W G) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev O9 (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (l:e6) (pre:W G) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (E7 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev P0 (ls:ℕ) (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (l:e6) (pre:W G) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (K0 ls doAnd doOr a pre rest [] pre1 pre0) (K1 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (E7 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev P1 (ls:ℕ) (doAnd doOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac) (l:e6) (pre:W G) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I0 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I1 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma M7 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W G->ac) (ws:W G)
  (p u:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) (land a.tt b.tt)=true ->
   (j6 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b3 d) (b3 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) (lor a.tt b.tt)=true ->
   (j6 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b3 d) (b3 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  y8 ls p u (f3 ws)=true ->
   (i3 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:G) (xs:W G),lor (b3 xs) x.s1=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s1=x.s1|||b3 xs;exact bl _ _
 have t:∀ (x:G) (xs:W G),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W G) (b:G),lor (lor (b3 d) (b3 e)) b.s1=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s1=b3 d|||(b.s1|||b3 e);rw[bk,bl (b3 e) b.s1]
 have q:∀ (d e:W G) (b:G),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold y8;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   E7 p u a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>u a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) tt)) true (h7 (land a.tt b.tt) fun tt=>p a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) tt)=true at h;rw[e9,e9,f2,f2,af,af] at h;simp only[j8,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K1 ls p u a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[j8,e7,aq,af];rcases h with h1 | h2
   . simp only[f2,g2,z3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K0 ls p u a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[j8,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g2] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (U6 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I1 ls u a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[j8,e7,aq,af];rcases h with h1 | h2
   . simp only[f2,g2] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I0 ls p u a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[j8,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g2] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (U6 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   O9 p u (f3 g) d (b3 d) (a7 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b3 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i3,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   P0 ls p u (f3 g) d (b3 d) (a7 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b3 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i3,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g2] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g2] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   P1 ls p u (f3 g) d (b3 d) (a7 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b3 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i3,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g2] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g2] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g2] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i3,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma L9 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W G->ac) (ws:W G)
  (zy:(ws.map G.tt).Nodup)
  (q w:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j6 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b3 d) (b3 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j6 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b3 d) (b3 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) (lor a.tt b.tt)=true) :
  (i3 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   y8 ls q w (f3 ws)=true:=by
 have n:∀ (x:G) (xs:W G),lor (b3 xs) x.s1=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s1=x.s1|||b3 xs;exact bl _ _
 have v:∀ (x:G) (xs:W G),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W G) (b:G),lor (lor (b3 d) (b3 e)) b.s1=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s1=b3 d|||(b.s1|||b3 e);rw[bk,bl (b3 e) b.s1]
 have r:∀ (d e:W G) (b:G),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold y8;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   E7 q w a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j8,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>w a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) tt)) true (h7 (land a.tt b.tt) fun tt=>q a b (lor (b3 d) (b3 e)) (b3 f) (lor (a7 d) (a7 e)) (a7 f) d e (f3 f) tt)=true;rw[e9,e9,f2,f2,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K1 ls q w a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j8,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2,z3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (U2 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f2,g2,z3];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K0 ls q w a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j8,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dm a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I1 ls w a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j8,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (U2 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b3 d) (b3 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I0 ls q w a d (f3 g) e (lor (b3 d) (b3 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j8,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dm a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i3 z z2 p true l sz ls pz ws g d (b3 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   O9 q w (f3 g) d (b3 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i3,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i3 z z2 p true l sz ls pz ws g d (b3 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P0 ls q w (f3 g) d (b3 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i3,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g2]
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
   (i3 z z2 p true l sz ls pz ws g d (b3 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P1 ls q w (f3 g) d (b3 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i3,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g2]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g2]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i3,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:b3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map G.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma M1 (ck:G->ac) (ls:ℕ)
  (n o:G->ac->G->ac->ℕ->ℕ->W G->W G->d6->ℕ->ac)
  (fAnd fOr:G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b3 h) d e (f4 ck h) tt =
   fAnd a b f (b3 h) (lor (a7 d) (a7 e)) (a7 h) d e (f3 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b3 h) d e (f4 ck h) tt =
   fOr a b f (b3 h) (lor (a7 d) (a7 e)) (a7 h) d e (f3 h) tt)
  (ws:W G) :
  v4 ls n o (f4 ck ws)=y8 ls fAnd fOr (f3 ws):=by
 have m:∀ (x:G) (xs:W G),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have k:∀ (d e:W G) (b:G),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have w:∀ d:W G,a7 d=lor (a7 d) (a7 []):=fun d=>by change a7 d=a7 d|||0;simp
 have z0:∀ a:G,a.s0=a7 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:G) (ka:ac) (d:W G) (g:d6):=d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:G) (ka:ac) (d:W G) (g:d6):=d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:G) (ka:ac) (d:W G) (g:d6):=d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:G) (ka:ac) (d:W G) (g:d6):=d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:G) (ka:ac) (d:W G) (g:d6):=d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f4 ck g) e f=E7 fAnd fOr a d (f3 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f4,f3,E7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f4 ck g) e f=K1 ls fAnd fOr a d (f3 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f4,f3,K1] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f4 ck g) e f=K0 ls fAnd fOr a d (f3 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f4,f3,K0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f4 ck g) e f=I1 ls fOr a d (f3 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f4,f3,I1] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f4 ck g) e f=I0 ls fAnd fOr a d (f3 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f4,f3,I0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f4 ck g) d i=O9 fAnd fOr (f3 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,O9];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f4 ck g) d i=P0 ls fAnd fOr (f3 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,P0];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d6.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f4 ck g) d i=P1 ls fAnd fOr (f3 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f4,f3,P1];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v4 y8;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma A3 (j e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a b:G) (i f:ℕ) (k l:W G) (g:d6) (tt:ℕ) :
  B8 j e d pz h ws a b i f k l g tt =
  o5 j e d pz false h ws a false b false i f k l g tt:=by
 unfold B8 o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g2]
lemma A4 (i k e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a b:G) (j f:ℕ) (l m:W G) (g:d6) (tt:ℕ) :
  C1 i k e d pz h ws a b j f l m g tt =
  o6 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold C1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g2]
lemma C3 (l e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a:G) (ka:ac) (b:G) (kb:ac) (j f:ℕ) (i k:W G) (g:d6) (tt:ℕ) :
  W8 l e d pz h ws a ka b kb j f i k g tt =
  o5 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold W8
 cases ka<;>cases kb
 . exact A3 ..
 . simp[M2,o5,g2]
 . simp[M2,o5,g2]
 . rfl
lemma C5 (i m e d pz:ℕ) (h:ℕ->ℕ->W G->ac) (ws:W G)
  (a:G) (ka:ac) (b:G) (kb:ac) (k f:ℕ) (j l:W G) (g:d6) (tt:ℕ) :
  X3 i m e d pz h ws a ka b kb k f j l g tt =
  o6 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold X3
 cases ka<;>cases kb
 . exact A4 ..
 . simp[M3,o6,g2]
 . simp[M3,o6,g2]
 . rfl
lemma Dj (g h e d ls pz:ℕ) (f:ℕ->ℕ->W G->ac) (ws:W G) (l1:d6) :
  U7 g h e d ls pz f ws l1 =
  v4 ls (fun a _ b _=>B8 h e d pz f ws a b)
         (fun a _ b _=>C1 g h e d pz f ws a b) l1:=by
 unfold U7 v4;rfl
lemma T0 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W G->ac} {ws:W G}
  {a:G} {ka:ac} {b:G} {kb:ac} {k f:ℕ} {j l:W G} {g:d6} {tt:ℕ} :
  o5 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o5 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g2]<;>tauto
lemma T1 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W G->ac} {ws:W G}
  {a:G} {ka:ac} {b:G} {kb:ac} {l f:ℕ} {k m:W G} {g:d6} {tt:ℕ} :
  o6 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o6 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g2]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:G):G :=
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
abbrev y5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W G->ac) (ws:W G) (isOr:ac) (a b:G) (pre mid post:W G):ac :=
 h7 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (h7 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h7 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h7 (xor zlo zhi) fun zs1 =>
    h7 (lor (lor (lor (b3 pre) (b3 mid)) (b3 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:G->W G->ac):ac :=
      Bool.rec false (h7 (land zlo zs1) fun zs0=>h7 (xor zs1 zs0) fun za0=>Bool.rec (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l5 (f3 post)) fun m=>i4 pre m fun r=>k nw r) (i9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l5 (f3 post)) fun m=>i4 pre m fun r=>k nw r) isOr) (Bool.rec (n1 tt ws) (n2 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (h7 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (k9 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (h7 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (h7 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Yh (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W G->ac) (ws:W G)
  (zk:succ sz=e) :
  D5 m j d (shiftRight d 5) (a7 ws) ls pz l ws (f4 (fun _=>false) ws)=true ->
   (i3 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':G->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i2 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o6 m j d (shiftRight d 5) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b3 g) (b3 i)) (b3 f) g i (f4 ck' f) (lor a.tt b.tt)
    else o5 j d (shiftRight d 5) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b3 g) (b3 i)) (b3 f) g i (f4 ck' f) (land a.tt b.tt))=true ->
   (j6 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b3 g) (b3 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o5,o6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f8 h;rw[e9,e9,e9,af,af,af] at h;unfold j6
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1
     first | unfold G7 at h1 | unfold H0 at h1
     obtain ⟨hf,h1⟩:=f8 h1;simp only[j4] at hb
     (first | unfold i8 at h1 | unfold i9 at h1)
     simp only[k4,m3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f8 h2;obtain ⟨hb,h2⟩:=f8 h2;simp only[j4] at hb
     first | unfold A7 at h2 | unfold A8 at h2
     obtain ⟨zh,h2⟩:=f8 h2;obtain ⟨u,h2⟩:=f8 h2;simp only[j4] at u;obtain ⟨r,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     (first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,m3] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=x7 j (e0 d false a b) a g i (f4 ck' f);simp only[e0,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=x7 j (e0 d true a b) a g i (f4 ck' f);simp only[e0,↓reduceIte,m3] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f8 h3;obtain ⟨hb,h3⟩:=f8 h3;simp only[j4] at hb
     first | unfold A7 at h3 | unfold A8 at h3
     obtain ⟨zg,h3⟩:=f8 h3;obtain ⟨u,h3⟩:=f8 h3;simp only[j4] at u;obtain ⟨r,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     (first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,m3] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=x7 j (e0 d false a b) b g i (f4 ck' f);simp only[e0,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=x7 j (e0 d true a b) b g i (f4 ck' f);simp only[e0,↓reduceIte,m3] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f8 h4;have z1:a7 ws=j:=beq_eq.mp zf
     first | unfold V3 at h4 | unfold V6 at h4
     obtain ⟨z0,h4⟩:=f8 h4;obtain ⟨y,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i8 at h4 | unfold i9 at h4);simp only[k4,m3] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hc:=(L3 (e0 d false a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(L3 (e0 d true a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:G):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':G->ac) (fA fO:G->ac->G->ac->ℕ->ℕ->W G->W G->d6->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o5 j d (shiftRight d 5) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o6 m j d (shiftRight d 5) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v4 ls fA fO (f4 ck' ws)=true ->
    (i3 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[M1 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f4 ck' (l5 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f4 ck' (l5 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j0])
   (fun _ _ _ _ _ _ _=>by simp only[j0]) ws] at z
  exact M7 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j0,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j0,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold D5
 cases n:beq (a7 ws) j
 . rw[t9];dsimp only;rw[Ea]
   cases ws.filter (fun w=>!m4 (xor j (0|||(0&&&f5 ws)|||e4 ws)) w) with
   | nil =>
    rw[N7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,C3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,C5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[C3] at h;exact h) | (rw[A3] at h;exact T0 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[C5] at h;exact h) | (rw[A4] at h;exact T1 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[C3] at h;exact h) | (rw[A3] at h;exact T0 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[C5] at h;exact h) | (rw[A4] at h;exact T1 h))
     | cons u3 tl3 =>
      rw[Dj];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A3] at h;exact T0 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A4] at h;exact T1 h)
 . rw[N7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Yg (l j e d ls pz:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G) :
  H6 l j e (shiftRight e 5) (a7 ws) ls pz k ws (f4 (fun _=>false) ws)=true ->
   (i3 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold H6
 cases beq (a7 ws) j
 . intro x
   rw[M1 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>F6 j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (l5 f)) tt)
    (fun a b y p _ _ g i f tt=>F8 l j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (l5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j0])
    (fun _ _ _ _ _ _ _=>by simp only[j0]) ws] at x
   refine M7 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[F6,F8] at h;simp only[j0] at h;obtain ⟨hb,h⟩:=f8 h;obtain ⟨z,h⟩:=f8 h;obtain ⟨m,h⟩:=f8 h;obtain ⟨n,h⟩:=f8 h;obtain ⟨hf,h⟩:=f8 h;simp only[j4] at hb m;rw[e9] at m
    (first | unfold i8 at h | unfold i9 at h);simp only[k4,m3] at h
    unfold j6
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j4,aq,bc,l9,m0,af,bq]
    first
    | (have hd:=K8 j (e0 e false a b) g i (f4 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m3] at hd;rw[hd] at n)
    | (have hd:=K8 j (e0 e true a b) g i (f4 (fun _=>false) f);simp only[e0,↓reduceIte,m3] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[O2];unfold W3;refine M7 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f8 h;rw[e9,af] at h;unfold j6
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j4]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f8 h1;simp only[j4] at hb;obtain ⟨m,h1⟩:=f8 h1;simp only[j4] at m;obtain ⟨n,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
      (first | unfold i8 at h1 | unfold i9 at h1);simp only[k4,j0] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
      first
      | (have hd:=L6 j (e0 e false a b) g i (f3 f);simp only[e0,ae,↓reduceIte,j0] at hd;rw[hd] at n)
      | (have hd:=L6 j (e0 e true a b) g i (f3 f);simp only[e0,↓reduceIte,j0] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f8 h2;obtain ⟨z1,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
        (first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,j0] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(x9 (e0 e false a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(x9 (e0 e true a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f8 h3;obtain ⟨z0,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
        (first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,j0] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(x9 (e0 e false a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(x9 (e0 e true a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Yi (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W G->ac) (ws:W G)
  (hsz:succ sz < d) :
  H7 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f3 ws)=true ->
   (i3 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   y5 m n f d sz pz k ws l a b i j e=true ->
   (j6 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b3 i) (b3 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[y5,ae,↓reduceIte] at g h;rw[f2] at h;obtain ⟨z,h⟩:=f8 h;rw[f2,f2,f2,f2,e9,e9,e9,af,af,af] at h;unfold j6
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1;simp only[j4] at hb;rw[f2,f2] at h1;(first | unfold i8 at h1 | unfold i9 at h1);simp only[k4,j0] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f8 h2;simp only[j4] at hb;rw[f2] at h2;obtain ⟨y,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2;rw[f2,f2] at h2;(first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,j0] at h2;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f8 h3;simp only[j4] at hb;rw[f2] at h3;obtain ⟨x,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3;rw[f2,f2] at h3;(first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,j0] at h3;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f2] at h4;obtain ⟨q,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4;rw[f2,f2] at h4;(first | unfold i8 at h4 | unfold i9 at h4);simp only[k4,j0] at h4;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f8 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold H7
 exact M7 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[y5,f2,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[y5,f2,↓reduceIte] using h))
lemma Xw (f i m g e k2:ℕ) (p:ac×g7) :
  j7 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u4 i p.2.ws||(s7 f g e (succ (succ k2)) p).any
    (fun q=>j7 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j7 s7;simp only[s,ae,↓reduceIte,aj,an,M0];unfold N8;simp only[e9,O1,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g6 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g6 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g6 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Dt f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[M4 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j7 s7;simp only[s,↓reduceIte,ai,ao,M0];unfold O3;simp only[e9,O1,O2,Dz,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;have hle_all:g6 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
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
           . left;exact Yi f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact V1 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g6 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Yh f g e (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m2] using hb)
           . right;exact V1 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g6 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Yg f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m2] using hb)
         . right
           have y:false=ble (succ (g6 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g6 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact V1 f g e (c6 false p.2.ws) (succ (succ (succ k2))) (g6 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[M4 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Ve (f d g i e k2:ℕ) (ps:W (ac×g7))
  (k:ps.all (fun p=>!u4 d p.2.ws)=true)
  (j:(ps.flatMap (s7 f i e (succ (succ k2)))).all
   (fun q=>!j7 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u4 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Xw f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (s7 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma T3 (g d f h e k2:ℕ) (rs:W g7)
  (j:rs.all (fun s=>!u4 d s.ws)=true)
  (i:(rs.flatMap (fun s=>s7 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j7 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j7 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Ve g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f6 (ws:W G):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def v9 (f d e k:ℕ) (l:W G):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f6 l)) d) d&&beq (c6 (!beq l.length (k+1)) l) f&&(if beq l.length k then k9 f l else true)
end FastEval
section Soundness
def H2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b5 x l<=1/\(b5 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:G):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q5 pairs w.tt
 hhi:w.hi=q4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:G}
  (hw:d9 M e d w) :
  H2 w.c d.length (fun l=>g0 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W4 i g;refine ⟨h1,fun he=>(t7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma u9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Xc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Yw {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Ys]
 . rw[ha.hhi,hb.hhi,Yq]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q7];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t5 ha.hb.1,fun l hl=>?_⟩;rw[t8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=O0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q7,uP (h2 he).1,vP (h2 he).2,cm]
lemma Zk {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Zi]
 . rw[ha.hhi,hb.hhi,Yy]
 . refine ⟨t5 ha.ha.1,fun l hl=>?_⟩;rw[t8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=O0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,y0 (by rw[bn,cm])]
   . rw[vP h,y0 (by rw[bn,cm])]
lemma Yx {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:G}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Yt (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Yr (fun pq h=>(j pq h).2)]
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
   dsimp only;rw[G1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Xn {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:G} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=b5 pz l)
  (v:∀ l < e.length,b5 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:G),d9 M o e w->∀ l < e.length,¬(b5 w.a l=1/\b5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Dy (U3 _) (n0 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Dy (U3 _) (n0 hb).1;have x:a.c < 64^e.length:=(n0 ha).1;have hbc_lt:b.c < 64^e.length:=(n0 hb).1
 have j:=T2 e.length pz (a.c&&&b.c) m (t5 x) (fun l hl=>by
  rw[t8];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(O0 (by omega:b5 a.c l<=1) (by omega:b5 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i1,i5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=r5 (t5 ha.ha.1) (t5 hb.ha.1);have k:zc < 64^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (t5 ha.hb.1)
   have f:∀ l < e.length,b5 d l<=1/\b5 d l+b5 (a.c&&&b.c) l=b5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Xe h1 h2 h3 h4 h5 h6
    have t:b5 a.nc l=1^^^(b5 a.a l|||b5 a.b l):=by
     rw[ha.hnc,ha.hc,G6,F3 _ _ hl,o9]
    have s:b5 b.nc l=1^^^(b5 b.a l|||b5 b.b l):=by
     rw[hb.hnc,hb.hc,G6,F3 _ _ hl,o9]
    have z:b5 a.c l=b5 a.a l|||b5 a.b l:=by rw[ha.hc,o9]
    have y:b5 b.c l=b5 b.a l|||b5 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,t8,t,s,z,y] using u
   have i:=l7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dl e.length _ _ i.1 h.1 (fun l hl=>by
    change b5 (pz - d) l=b5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=r5 (t5 ha.hb.1) (t5 hb.hb.1);have k:zc < 64^e.length:=r5 (t5 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b5 d l<=1/\b5 d l+b5 (a.c&&&b.c) l=b5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Xl h1 h2 h3 h4 h5 h6
    have t:b5 a.nc l=1^^^(b5 a.a l|||b5 a.b l):=by
     rw[ha.hnc,ha.hc,G6,F3 _ _ hl,o9]
    have s:b5 b.nc l=1^^^(b5 b.a l|||b5 b.b l):=by
     rw[hb.hnc,hb.hc,G6,F3 _ _ hl,o9]
    have z:b5 a.c l=b5 a.a l|||b5 a.b l:=by rw[ha.hc,o9]
    have y:b5 b.c l=b5 b.a l|||b5 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,t8,t,s,z,y] using u
   have i:=l7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dl e.length _ _ i.1 h.1 (fun l hl=>by
    change b5 (pz - d) l=b5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Vh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b5 (a.c&&&b.c) l<=b5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,t8,o9]
 . exact Vw h1 h2 h3 h4
 . exact Wi h1 h2 h3 h4
lemma Ym (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yv (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma C8 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yd (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma B7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W G} (k:∀ w ∈ ws,d9 M e i w)
  (h:i7 (e8 M) (g1 M) f nu zs (ws.map G.tt).toFinset) :
  c6 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ux (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Ym M e[r].1 e[r].2) (Yv M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m6 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m6 (k w hw)] at j;simp[hr] at j
lemma T7 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W G} (i:∀ w ∈ ws,d9 M d f w)
  (h:i7 (e8 M) (g1 M) e 0 zs (ws.map G.tt).toFinset) :
  c6 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Uy (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (C8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma A5 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W G} (n:(ws.map G.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:i7 (e8 M) (g1 M) e nu zs (ws.map G.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c6 false ws=2^d.length - 1:=by
 have f:=o2 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=T6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (C8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma S7 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i7 (e8 M) (g1 M) j nu zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=T6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (C8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases C8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases C8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Yd M d[r].1 d[r].2 a b w hz z1 with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=T6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (C8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma De {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W G) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map G.tt).toFinset) (hS:S ⊆ (ws.map G.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  k9 (2^e.length - 1) ws=true:=by
 rw[G4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i1,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=F4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=F4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i1,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[u9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=F4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=F4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m4;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Wm,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold v8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold v8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[u9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(v8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold v8 at n;split_ifs at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
       . rw[u9 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma T4 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W G} (m:(ws.map G.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:i7 (e8 M) (g1 M) d nu zs (ws.map G.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  k9 (2^f.length - 1) ws=true:=by
 have g:=o2 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=A5 hp m j h (Nat.le_refl _) (by omega);refine De ws j (ws.map G.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l8,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    S7 hp zs nu (ws.map G.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact De ws j R S hR hS n q
lemma Wn {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:G} {r:W G} (z0:((nw::r).map G.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:i7 (e8 M) (g1 M) j nu zs ((nw::r).map G.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c6 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c6 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o2 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map G.tt).toFinset/\S ⊆ ((nw::r).map G.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=A5 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map G.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l8,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact S7 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[l8];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[u9 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[u9 e];simp[hi]
lemma Ds {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:G} {r:W G} (z2:((nw::kw::r).map G.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:i7 (e8 M) (g1 M) j nu zs ((nw::kw::r).map G.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  z6 (2^d.length - 1) (c6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o2 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map G.tt).toFinset/\S ⊆ ((nw::kw::r).map G.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=A5 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map G.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l8,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact S7 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[l8];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i5,i5,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[u9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[u9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[u9 e,u9 f];simp[hi]
    . rw[u9 e,m9 f];simp[hi]
    . rw[m9 e,u9 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold z6;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma T8 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W G}
  (j:(ws.map G.tt).Nodup)
  (h:i7 (e8 M) (g1 M) d nb.toNat zs (ws.map G.tt).toFinset) (s:zs.length<=1) :
  u5 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L5 j h;simp[u5,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map G.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb G.tt,<- bR j,hs',Finset.card_pair u]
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
     . rcases hz.1 with he | he<;>simp[u5,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[u5,e9,af,beq_eq,i1];left;rw[h1,h2,bo,<- he]
       . simp only[u5,e9,af,beq_eq,i5];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map G.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L5 j hs';simp only[g1,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[u5,e9,hx,t]
lemma Dn {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W G}
  (qf:(ws.map G.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i7 (e8 M) (g1 M) e nb.toNat zs (ws.map G.tt).toFinset) (hle:zs.length<=2) :
  x3 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=T8 qf h h1
   cases ws with
   | nil=>simp[u5] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x3,u5] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[u5,e9,af,beq_eq] at zw;simp only[x3,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[u5] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o2 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 g5,
      za.toNat+o.toNat<=nb.toNat /\
      q1 (e8 M) (g1 M) za (ws.map G.tt).toFinset z1 s1 /\
      q1 (e8 M) (g1 M) o s1 z2 g5/\g5={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g5,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨g5,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,g5,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,g5,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,g5,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,g5,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g5,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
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
       have zb:=j a (qu ▸ zu x (by simp));simp only[e8,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e8,bi,bh,bj] at zc;rcases qh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[x3,e9,af,beq_eq,i1,i5];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[x3,e9,af,beq_eq,i1,i5,r0];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x3,e9,af,beq_eq,i1,i5,r0];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x3,e9,af,beq_eq,i1,i5]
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
def g9 (ws:W G) (l:ℕ):ℕ:=(ws.map fun w=>b5 w.c l).sum
lemma Vo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W G} (k:(ws.map G.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g9 ws l<=((ws.map G.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[g9,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map G.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g0 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g9 at iht;omega
  . have n:b5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q2 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W G):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e8 e) (g1 e) u un (f e) av /\
   (∀ w ∈ ws,j5 e av (w.tt&&&e)) /\
   b5 pz l+lb_l+g9 ws l=32+u+k
lemma Vz {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W G}
  (h:q2 d e k nu2 pz ws) (hle:f<=nu2) :
  q2 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma B9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W G}
  (z2:(ws.map G.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q2 avM_fn d k nu pz ws)
  (z0:i7 (e8 M) (g1 M) e nu zs (ws.map G.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f7 d.length=f7 d.length:=by
 rw[t6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map G.tt).toFinset,j5 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Cv f q o zs nu (ws.map G.tt).toFinset av z0 i;have g:=Dr r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (N1 g (by omega) z)
 have hfc:=Vo z2 y hl;omega
lemma Vk {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W G} {a b:G} :
  ∀ (l1 j:W G) (e:ℕ) (f:W G) (c:g7),
   (c ∈ j6 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c6 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ j6 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c6 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ j8 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j8,bp,List.reverse_nil,y7,i5,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j8,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,n8,i5,bk] using hc
lemma Vl {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W G} {a b:G} :
  ∀ (l0 i:W G) (e:ℕ) (l1 f:W G) (c:g7),
   (c ∈ j6 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c6 d l0)) (c6 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j6 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c6 d l0)) (c6 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i3 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i3,bp,List.reverse_nil,y7,i5,cs] at hc ⊢;left;exact Vk l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i3,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,n8,i5,bk] using hc
lemma Ws {i j g:ℕ} {f sz ls pz:ℕ} {ws:W G} {a:G} :
  ∀ (l0 h:W G) (d:ℕ) (e:W G) (c:g7),
   c ∈ C6 i j g f sz ls pz ws a (lor d (c6 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ u6 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,u6,bp,List.reverse_nil,y7,i5,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,u6,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n8,e7,i5,bk] using hc
lemma Eb {l1 l2:W G} (hp:l1.Perm l2) (l:ℕ):g9 l1 l=g9 l2 l :=
 (hp.map _).sum_eq
lemma Uw {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W G} {a b nw:G} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q2 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=b5 pz l)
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
  q2 y e k nu pz' qd /\
  (z0 < 64^e.length/\∀ l < e.length,b5 z0 l<=62 /\
   b5 z0 l+b5 nw.c l=b5 pz l+b5 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 64^e.length:=t5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (t5 j.hb.1)
  . exact r5 (t5 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b5 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,t8,o9]
  . exact Wy h1 h2 h3 h4
  . exact Xd h1 h2 h3 h4
 have zg:∀ l < e.length,b5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[t8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (O0 h1 h2).1
 have zm:=T2 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l7 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Vh j n m
 have d:∀ l < e.length,b5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b5 ((pz+(a.c&&&b.c)) - nw.c) l+b5 nw.c l=b5 pz l+b5 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b5 (a.c&&&b.c) l<=b5 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e8 zo) (g1 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j5 zo av' (w.tt&&&zo)) /\
    b5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g9 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b5 a.c l+b5 b.c l+g9 r l:=by
   rw[Eb v l];simp only[g9,bL,da];omega
  have hsum_nwr:g9 (nw::r) l=b5 nw.c l+g9 r l:=by
   simp only[g9,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b5 a.c l=0/\b5 b.c l=0
  . rcases Dh av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Dd zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:b5 (a.c&&&b.c) l=0:=by rw[t8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Df zc ha' hb' hab' hz',?_,?_⟩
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
      . have qa:b5 (a.c&&&b.c) l=0:=by rw[t8,t.1,t.2];rfl
        omega
  . have zs:b5 a.c l=1\/b5 b.c l=1:=by omega
    have za:j5 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (t7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q7,h0];left;simp
         . rw[r8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q7,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,y0 (by rw[bn,cm])];right;left;rfl
     . rcases (t7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q7,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q7,h1,bn,cm];exact f a q
         . rw[r8,h1,y0 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Wx zz zy).2 zs;rw[t8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::b::r) l=b5 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::a::r) l=b5 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l7 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g9 (nw::a::b::r) l=b5 a.c l+b5 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Vb {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W G} {a nw:G}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g1 M a.tt)
  (v:ws.Perm (a::r))
  (n:q2 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=b5 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q2 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,b5 z l<=62/\b5 z l=b5 pz l - b5 a.c l):=by
 have g:=n0 zd
 have e:=l7 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e8 z1) (g1 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j5 z1 av' (w.tt&&&z1)) /\
    b5 (pz - a.c) l+lb_l+g9 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b5 a.c l+g9 r l:=by
   rw[Eb v l];simp only[g9,bL,da]
  have hsum_nwr:g9 (nw::r) l=b5 a.c l+g9 r l:=by
   simp only[g9,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b5 a.c l=0
  . rcases Di (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dd t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Dg t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':b5 a.c l=1:=by omega
    have q:j5 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,G1 (y _ zb)];rcases (t7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l7 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g9 (nw::a::r) l=b5 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma T5 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W G->ac) (ws:W G)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (u6 M (2^d.length - 1) i g sz ls pz ws n f (a7 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    A9 M (2^d.length - 1) i (a7 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[u6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (A9 M (2^d.length - 1) i (a7 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold C6 at h1
    cases hp':z5 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':s6 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,l9,List.any_cons,bc,bq,z,ak,<- ze,m2,af] at h1;simp only[W6,g2,z3,k4,m2]
    have p:beq (lor (c6 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c6 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l8,m6 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c6 false f) (c6 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c6 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i5,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i5,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c6 false ws|||a.s1=((c6 false f|||c6 false m)|||a.a0)|||a.s0:=by
         rw[y,y3,U9,n8,<- Xc o];apply aw;intro j;simp only[au,e7]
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
    have za:a7 (a::f)=lor (a7 f) a.s0:=by
     change a.s0|||a7 f=a7 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma K9 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=b5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b5 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,b5 c l<=1)
  (h1:beq (land (sub pz δ) (f7 L)) (f7 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f7 L)) (f7 L)=true) :
  beq (land (sub pz c) (f7 L)) (f7 L)=true:=by
 have d:=l7 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=b5 (pz - δ) l :=
  (t6 L (pz - δ) d.1).mp (by simpa[i1,beq_eq] using h1)
 have f:=l7 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=b5 (pz - δ - c) l :=
  (t6 L (pz - δ - c) f.1).mp (by simpa[i1,beq_eq] using h2)
 have e:=l7 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dk {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,b5 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,b5 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,b5 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,b5 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i5,i1,o9,t8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma N9 {M:ℕ} {e d:W (ℕ×ℕ)} {w:G} (hw:d9 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,b5 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 64^d.length:=U3 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[G6,F3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b5 w.c l<;>decide
lemma Da {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W G} {a b:G} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a7 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a7 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i5,i1,r0,au,ar,ay] at g;rw[<- g]
 cases d:(a7 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=true:=by
     rw[m2,l8,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=true:=by
     rw[m2,l8,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i1,i5,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Wv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:G}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i1,i5,r0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Ww {M:ℕ} {d e:W (ℕ×ℕ)} {a b:G}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i1,i5,r0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma M6 {ws e f d:W G} {a b w:G}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma L4 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W G} {a b k:G} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c6 false (e0 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  a7 ws=2^d.length - 1:=by
 rw[m2];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l8]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c6 false (e0 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l8,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Wv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,M6 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr]
lemma Uq (ws:W G) (r:ℕ) :
  (e4 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,V5,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma B6 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W G} {a b i w:G} {p:ac}
  (zt:(ws.map G.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m4 ((2^e.length - 1)^^^e4 ws) w=false) :
  k9 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=M6 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map G.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map G.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map G.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(e4 ws).testBit r=false->(e4 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=true:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Uq] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>F4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg G.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg G.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=false:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Ww ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (M6 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (M6 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m4 (o^^^e4 g) w=false:=by
  unfold m4 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e4 ws) f) 0=false->beq (land (o^^^e4 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i1,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m6 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=false:=by rw[<- i1,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G4]
 have zf:g.all (m4 (o^^^e4 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma C0 {ws e f d:W G} {a b w:G}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Cw {ws:W G} (d:(ws.map G.tt).Nodup)
  {x y:G} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Vy {ws l n j:W G} {a b u1 u2:G}
  (g:(ws.map G.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:G->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map G.tt).Nodup:=g.sublist (List.filter_sublist.map G.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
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
lemma Vx {ws k l i:W G} {a b u1 u2 u3:G} {us:W G}
  (m:(ws.map G.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:G->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map G.tt).Nodup:=m.sublist (List.filter_sublist.map G.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,C0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Xa {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W G->ac) (ws:W G)
  (ze:(ws.map G.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=b5 pz l)
  (qm:succ sz=j) :
  (i3 M (2^zd.length - 1) (f7 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   D5 M (2^zd.length - 1) (f7 n.length) (shiftRight (f7 n.length) 5) (a7 ws) ls pz t ws (f4 (fun _=>false) ws)=true:=by
 let e:=f7 n.length;let k:=2^zd.length - 1;let ck (w:G):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':G->ac) (m:ac) (f:G->G->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((k9 k (e0 e m a b::a::e5 g i d)=true \/
    k9 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (j6 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b3 g) (b3 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o6 M k e (shiftRight e 5) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b3 g) (b3 i)) (b3 d) g i (f4 ck' d) (lor a.tt b.tt)
    else o5 k e (shiftRight e 5) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b3 g) (b3 i)) (b3 d) g i (f4 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,b5 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,b5 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Dk ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (N9 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (N9 q);have hδ_or:=Dk ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (N9 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (N9 q)
  cases m<;>(
   unfold j6 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j4] at h
   first
   | (
    cases u:i2 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases u:i2 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨u,?_⟩;simp only[o5,o6,ae,↓reduceIte];apply f9 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j4] at hb;apply f9 hb
     first | unfold G7 | unfold H0
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[e0] using zg))
     have qo:ck a=true:=by
      first
      | exact K9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact K9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f9 (by simp[qi,qo]);simp only[<- j4] at hb;apply f9 hb
     first | unfold A7 | unfold A8
     apply f9 zx;simp only[<- j4] at zq;apply f9 zq
     first
     | (have hd:=x7 k (e0 e false a b) a g i (f4 ck' d);simp only[e0,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=x7 k (e0 e true a b) a g i (f4 ck' d);simp only[e0,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[e0] using zg))
     have qn:ck b=true:=by
      first
      | exact K9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact K9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f9 (by simp[qi,qn]);simp only[<- j4] at hb;apply f9 hb
     first | unfold A7 | unfold A8
     apply f9 zv;simp only[<- j4] at zq;apply f9 zq
     first
     | (have hd:=x7 k (e0 e false a b) b g i (f4 ck' d);simp only[e0,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=x7 k (e0 e true a b) b g i (f4 ck' d);simp only[e0,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m3];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(L3 (e0 e false a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Da false za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold V3;apply f9 zw;rw[y] at zl;apply f9 zl)
     | (have hc:=(L3 (e0 e true a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Da true za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold V6;apply f9 zw;rw[y] at zl;apply f9 zl)
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m3];exact hn)
 have r:∀ (ck':G->ac) (f:G->G->ac)
   (fA fO:G->ac->G->ac->ℕ->ℕ->W G->W G->d6->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (k9 k (e0 e m a b::a::e5 g i d)=true \/
     k9 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o5 k e (shiftRight e 5) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o6 M k e (shiftRight e 5) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i3 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v4 ls fA fO (f4 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[M1 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f4 ck' (l5 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f4 ck' (l5 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j0])
   (fun _ _ _ _ _ _ _=>by simp only[j0]) ws]
  exact L9 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j0,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j0,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change D5 M k e (shiftRight e 5) (a7 ws) ls pz t ws (f4 (fun _=>false) ws)=true;unfold D5
 cases zb:beq (a7 ws) k
 . rw[t9];simp only[Nat.zero_or,Nat.zero_and,r0];rw[Ea]
   cases hf:ws.filter (fun w=>!m4 (k^^^e4 ws) w) with
   | nil =>
    rw[N7];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,C3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,C5];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (k9 k (e0 e m a b::a::e5 g i d)=true \/
        k9 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m4 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=C0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m4 (k^^^e4 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[B6 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[B6 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,C3,A3];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,C5,A4];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k9 k (e0 e m a b::a::e5 g i d)=true \/
         k9 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Vy ze o (fun w=>!m4 (k^^^e4 ws) w) hf qj;have zh:m4 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[B6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[B6 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,C3,A3];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,C5,A4];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k9 k (e0 e m a b::a::e5 g i d)=true \/
         k9 k (e0 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Vx ze o (fun w=>!m4 (k^^^e4 ws) w) hf;have zh:m4 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[B6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[B6 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Dj];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A4];exact id) v
 . rw[N7];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Wz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W G->ac) (ws:W G)
  (ze:(ws.map G.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i3 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   H6 M (2^n.length - 1) guard (shiftRight guard 5) (a7 ws) ls pz m ws (f4 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold H6
 cases z1:beq (a7 ws) l
 . rw[M1 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>F6 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (l5 f)) tt)
    (fun a b z2 q _ _ i j f tt=>F8 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (l5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j0])
    (fun _ _ _ _ _ _ _=>by simp only[j0]) ws]
   refine L9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j4] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold F6 | unfold F8
    simp only[j0];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j4] at hb;apply f9 hb;apply f9 g;simp only[<- j4] at o;rw[<- e9] at o;apply f9 o
      first
      | (have hd:=K8 l (e0 guard false a b) i j (f4 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m3] at hd;rw[<- hd] at p)
      | (have hd:=K8 l (e0 guard true a b) i j (f4 (fun _=>false) f);simp only[e0,↓reduceIte,m3] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m3];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a7 ws=l:=by
       first
       | exact L4 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact L4 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a7 ws=l:=by
       first
       | exact L4 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact L4 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[O2];unfold W3;refine L9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j4] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f9 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j4] at hb;apply f9 hb;simp only[<- j4] at o;rw[<- e9] at o;apply f9 o
      first
      | (have hd:=L6 l (e0 guard false a b) i j (f3 f);simp only[e0,ae,↓reduceIte,j0] at hd;rw[<- hd] at p)
      | (have hd:=L6 l (e0 guard true a b) i j (f3 f);simp only[e0,↓reduceIte,j0] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j0];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(x9 (e0 guard false a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(x9 (e0 guard true a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zd;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j0];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(x9 (e0 guard false a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(x9 (e0 guard true a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zc;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j0];exact hn)
lemma Xb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W G->ac) (ws:W G)
  (z0:(ws.map G.tt).Nodup) (hsz:succ sz < d) :
  (i3 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   H7 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f3 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j6 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b3 j) (b3 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   y5 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j6 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j4] at h
   first
   | (
    cases f:i2 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases f:i2 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨f,?_⟩;simp only[y5,ae,↓reduceIte];rw[f2];apply f9 n;rw[f2,f2,f2,f2,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j4] at hb;apply f9 hb;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j0];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j4] at hb;apply f9 hb;rw[f2];apply f9 z;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j0];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j4] at hb;apply f9 hb;rw[f2];apply f9 y;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j0];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f2];apply f9 r;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j0]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f9 z1 hn)
 unfold H7
 exact L9 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[y5,f2,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[y5,f2,↓reduceIte] using hd⟩)
lemma Wu {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g7)
  (p:(st0.ws.map G.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=b5 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u4 target st0.ws||(s7 M (2^pairs.length - 1) (f7 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j7 M target f (2^pairs.length - 1) (f7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j7 M target f (2^pairs.length - 1) (f7 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[v6];exact ble_eq.mpr t
 cases nb
 . unfold j7 s7;simp only[ae,↓reduceIte,aj,an,M0];unfold N8;simp only[g2,z3,O1,m2,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c6 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[v6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Dt M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[M4 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j7 s7;simp only[↓reduceIte,ai,ao,M0];unfold O3;simp only[g2,z3,O1,O2,Dz,m2,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[v6] at s
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[v6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[v6,beq_eq.mpr he] at i;cases i
           have x:succ (g6 st0.ws) < succ (k+2):=by rw[v6];omega
           rcases d with hb | hu
           . left;exact Xb M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m2];exact T5 (f7 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v6];omega) (ble_eq.mpr (by rw[v6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m2];exact Xa (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m2];exact T5 (f7 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v6];omega) (ble_eq.mpr (by rw[v6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m2];exact Wz (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m2];exact T5 (f7 lanes.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c6 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[M4 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Xq {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W G}
  (xh:(ws.map G.tt).Nodup) (xd:∀ w ∈ ws,d9 M n f w)
  (qz:q2 qj f (k+3) nb.toNat pz ws)
  (yh:n3 (e8 M) (g1 M) y nb.toNat ls zs (ws.map G.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map G.tt≠[y]) :
  ∃ (c:g7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c6 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i3 M (2^n.length - 1) (f7 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i3 M (2^n.length - 1) (f7 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ u6 M (2^n.length - 1) (f7 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map G.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q2 qj f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e8 M) (g1 M) y nb'.toNat c.ls zs' (c.ws.map G.tt).toFinset:=by
 have u3:=n7 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L5 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f7 f.length
  have qx:∀ l < f.length,32<=b5 pz l :=
   (t6 f.length pz qz.1).mp (B9 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i7 (e8 M) (g1 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W G),
    (m.map G.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map G.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ z4 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold z4;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=T4 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=A5 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=n7 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o2 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map G.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map G.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg G.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:G} {l0 l1 t:W G},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map G.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e8 M) (g1 M) y nu_out z zs' (insert z g) ->
      (∀ m:W G,(m.map G.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map G.tt).toFinset=insert z g->c6 d m=z0) ->
      ∃ c ∈ i3 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map G.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q2 qj f (k+2) nu_out c.pz c.ws /\
        n3 (e8 M) (g1 M) y nu_out c.ls zs' (c.ws.map G.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=n7 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map G.tt).Nodup:=(ze.map G.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map G.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map G.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map G.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d9 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d9 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:s6 M z ws=true :=
      Dx z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:i2 ls a.tt b.tt z=true:=Yu ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n4 f.length^^^zc;let nw:G:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Yw zg qe
      . subst zw;exact Zk zg qe
     have zy:∀ v,v ∈ r.map G.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xm:(ws.map G.tt).toFinset=insert a.tt (insert b.tt (r.map G.tt).toFinset):=by
       ext x;simp[(ze.map G.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map G.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=Uw (nw:=nw) e zg qe zw rfl hz' ze (Vz qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map G.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
       (m.map G.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map G.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yd ▸ by simp[he])
      have ya:z≠b.tt:=fun he=>qq (yd ▸ by simp[he])
      cases qa:o<;>cases xw:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::r).map G.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map G.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb G.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::b::r).map G.tt).Nodup :=
         bf.mpr ⟨by simp[nw,ya,qc],bf.mpr ⟨xn,qf⟩⟩
        have zp:((nw::b::r).map G.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb G.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::a::r).map G.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map G.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb G.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::a::b::r).map G.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,ya,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xn,qf⟩⟩⟩
        have zp:((nw::a::b::r).map G.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb G.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':q2 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=B9 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[t6 f.length zd zn];intro l hl;have xs:=(t6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b5 zi l<=b5 zd l:=by
       rw[zq];have zt:=n0 zg;have qs:=n0 qe
       have yx:∀ j < f.length,31<=b5 zd j:=by
        intro j hj;have hq:b5 zd j+b5 nw.c j=b5 pz j+b5 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l7 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yx j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(l7 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ye:=l7 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)
         have ui:=l7 f.length (zd - a.c) b.c ye.1 qs.1 (fun j hj=>by
          rw[ye.2 j hj];have:=yx j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ui.2 l hl,ye.2 l hl];omega
      omega
     have yk:c6 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d t)=c6 d r:=by
      simp[r,y3,bk]
     have yz:⟨z,zi,m⟩ ∈ j6 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (c6 d l0)) (c6 d l1)) r t e:=by
      unfold j6
      have hpor':i2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i1,i5,<- zw] using yq
      have hfr':(if e then n2 M z ws else n1 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Va yt
       . exact Vj yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Xn ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d t)) (if d then xg else xt) =
        e7 d nw|||c6 d r:=by
       rw[zz,i5,bl];cases d<;>rfl
      have xb:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:G)=nw:=by
       have uh:gd>>>5=n4 f.length:=Wa f.length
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
        e7 d nw|||c6 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,i1,i5,r0] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||c6 d r) z0=true:=by simpa[beq_eq,n8] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (c6 d r) nw.s0) z0||beq (lor (c6 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Wn hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c6 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i5,<- yk,n8,n8];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||z6 z0 (c6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Ds hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c6 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i5,<- yk,n8,n8];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||z6 z0 (c6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Ds hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,qg,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xv:⟨z,zi,m⟩ ∈ i3 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ i3 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Vl l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
         | false=>exact T7 hp xd u3
         | true=>simp at hnb0
       . exact A5 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n3 (e8 M) (g1 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb G.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Vd zl ud
      have qr:∀ (m:W G),(m.map G.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map G.tt).toFinset=insert z g->c6 false m=z0:=fun m _ u zh =>
       T7 hp u (zh ▸ n7 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=El xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Ei M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
    . have ul:nb=true:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst ul
      have xe:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=El xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>B7 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Ei M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>B7 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n3 (e8 M) (g1 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=n7 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o2 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map G.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb G.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:s6 M z ws=true :=
      Dx z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:z5 ls a.tt z=true:=Yf ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map G.tt).Nodup:=(ze.map G.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map G.tt:=(bf.mp xr).1;have qf:(r.map G.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=xd a ym;have qd:∀ w ∈ r,d9 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:G:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst qy;exact Yx (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map G.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xm:(ws.map G.tt).toFinset=insert a.tt (r.map G.tt).toFinset:=by
       ext x;simp[(ze.map G.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map G.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xm,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have ys:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact ⟨hr,ys⟩
      . rintro ⟨hv,ys⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xi:=Vb (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map G.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map G.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map G.tt).toFinset=insert z g:=by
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
      rw[<- cb G.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=B9 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[t6 f.length (pz - a.c) zn];intro l hl;have xs:=(t6 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=n0 zg
        have ye:=l7 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:c6 false m=z0:=T7 hp u (zh ▸ qu)
     have zz:lor (lor 0 (c6 false l0)) (c6 false t)=c6 false r:=by
      simp[r,y3]
     have um:⟨z,zi,m⟩ ∈ C6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c6 false l0)) r t:=by
      unfold C6;have hpor':z5 ls a.tt (xor M a.tt)=true:=by simpa[r0,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':s6 M (xor M a.tt) ws=true:=by simpa[r0,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:G)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (c6 false l0)) (c6 false t)) a.a0 =
        e7 false nw|||c6 false r:=by
       rw[zz,i5,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e7 false nw|||c6 false r) z0=true:=by simpa[beq_eq,n8] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||c6 false r) a.s0) z0=true:=by
         rw[beq_eq,i5,<- xk,n8,n8];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(c6 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(c6 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (c6 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ u6 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ u6 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Ws l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
      rwa [<- qk] at yc
     have yi:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[yi,yj,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Dq {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W G),
   (ws.map G.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   q2 avM_fn lanes k nb.toNat pz ws ->
   n3 (e8 M) (g1 M) target nb.toNat ls zs (ws.map G.tt).toFinset ->
   zs.length<=k ->
   j7 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=L5 e d
  cases nb<;>simp[j7,v3,Eg,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j7 v3;simp only[ae,↓reduceIte];exact T8 e (n7 d) f
   . unfold j7 v3;simp only[↓reduceIte];exact T8 e (n7 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j7 v3;simp only[ae,↓reduceIte];exact Dn e (fun w hw=>(m w hw).sub) z y (n7 d) f
    . unfold j7 v3;simp only[↓reduceIte];exact Dn e (fun w hw=>(m w hw).sub) z y (n7 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o2 (n7 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=b5 pz l :=
     (t6 lanes.length pz j.1).mp (B9 t e m j (n7 d) f)
    apply Wu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map G.tt=[target]
    . left;simp[Eg,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Xq hp t e m j d f hg;unfold s7;simp only[v6]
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
lemma Vr (tt:ℕ) (d:W (ℕ×ℕ)) :
  H2 (w8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[w8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w8;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i1] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e)/64 =
       w8 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Vs (tt:ℕ) (d:W (ℕ×ℕ)) :
  H2 (w9 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[w9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w9;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i1] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e)/64 =
       w9 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma G9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W G} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=63) :
  f6 ws < 64^d.length /\
  ∀ l < d.length,b5 (f6 ws) l=g9 ws l/\g9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f6,g9,N6],by simp[g9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=T2 d.length w.c (f6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b5 (w.c+f6 e) l=b5 w.c l+g9 e l /\
   b5 w.c l+g9 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i6:ℕ:=36
def b7:ℕ:=68719476735
def g3:ℕ:=4943502855
lemma Ye:b7=2^i6 - 1:=by decide +kernel
lemma y4 (r:ℕ):b7.testBit r=decide (r < i6):=by
 rw[Ye,ax]
def Em:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Zu (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x4:W (W ac):=Em.map Zu
def Z:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ce (M:ℕ):ad ℕ:=(Z.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ k5 (e8 M) (g1 M) (g3&&&M) k 1 (Ce M)
def D1 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:G):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q5 e w.tt)&&beq w.hi (q4 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (w8 w.tt d)&&beq w.b (w9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def E6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):G :=
 let lo:=q5 e w
 let hi:=q4 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w8 w d
 let b:=w9 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u0 xs d else u0 xs (x::d)
lemma N5 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:G}
  (h:D1 M e d w=true):d9 M e d w:=by
 unfold D1 at h;simp only[ah,cj,beq_eq,i1,i5,r0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Vr w.tt d
 . rw[hb];exact Vs w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g4 (G:W (W ac)) (i:ℕ):ℕ:=v7 (G.map fun w=>w.getD i false)
lemma Xh (G:W (W ac)) (i r:ℕ) :
  (G.map fun w=>w.getD i false).getD r false=(G.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases G[r]?<;>simp
lemma v0 (G:W (W ac)) (i r:ℕ) :
  (g4 G i).testBit r=(G.getD r []).getD i false:=by
 rw[g4,V7,Xh]
lemma W2 {G:W (W ac)} {r:ℕ} (h:r < G.length):G.getD r [] ∈ G:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma W1 {G:W (W ac)} {r:ℕ} (h:G.length<=r):G.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Xj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Xi {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Ee (G:W (W ac)) (g:Gate) (r:ℕ) :
  (G.map (fun w=>step w g)).getD r []=if r < G.length then step (G.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < G.length
 . simp[h]
 . simp[h]
lemma W7 {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g4 (G.map (fun w=>step w g)) i=g4 G i:=by
 apply aw;intro r;rw[v0,v0,Ee]
 by_cases h:r < G.length
 . simp only[h,↓reduceIte];rw[Xj (by rw[hl _ (W2 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[W1 (cy h)]
lemma Xs {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L) {i:ℕ}
  (hi:L<=i):g4 G i=0:=by
 apply aw;intro r;rw[v0,cp]
 by_cases h:r < G.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (W2 h)];exact hi)
 . rw[W1 (cy h)];rfl
lemma Yl {G:W (W ac)} (hN:G.length=i6) (i r:ℕ) (hr:i6<=r) :
  (g4 G i).testBit r=false:=by
 rw[v0,W1 (by omega)];rfl
lemma Ek {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x&&&b7=x:=by
 apply aw;intro r;rw[ar,y4]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
lemma En {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x|||b7=b7:=by
 apply aw;intro r;rw[au,y4]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
def X0 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x0 {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L)
  (hN:G.length=i6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(G.getD r []).getD i false)) /\
   (i6<=r->z.testBit r=false)) :
  g4 (G.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v0,Ee]
 by_cases h:r < G.length
 . simp only[h,↓reduceIte];have:=Xi (w:=G.getD r []) (g:=g);rw[hl _ (W2 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ep:GateOp->ac
 | GateOp.not=>true
 | _=>false
def v5 (gs:W Gate):ℕ:=(gs.filter fun g=>Ep g.op).length
lemma Ut (C:Circuit):v5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Xu {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L)
  (hN:G.length=i6) (av:ad ℕ) (d:∀ i,j5 b7 av (g4 G i))
  (g:Gate) (hg:X0 g) :
  ∃ z,(j5 b7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 b7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g1 b7 a)) /\
   g4 (G.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Yl hN;have m:∀ r,i6<=r->b7.testBit r=false:=fun r hr=>by rw[y4];simp;omega
 have hmk':∀ r,r < i6->b7.testBit r=true:=fun r hr=>by rw[y4];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b7,inl (inr (inl rfl)),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b7,inl (inr (inl rfl)),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 G i,inl (d i),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v0,GateOp.eval],hi i r⟩
  . refine ⟨g4 G i,inl (d i),x0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v0,GateOp.eval],hi i r⟩
  . refine ⟨b7^^^g4 G i,?_,x0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b7^^^g4 G i=0
        . exact inl (inl f)
        . by_cases e:b7^^^g4 G i=b7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 G i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 G i&&&g4 G j,?_,x0 hl hN _ _ ?_⟩
    . by_cases f:g4 G i&&&g4 G j=0
      . exact inl (inl f)
      . by_cases e:g4 G i&&&g4 G j=b7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Ek (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Ek (hi i)];exact d i
            . by_cases he:g4 G i=g4 G j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v0,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g4 G i|||g4 G j,?_,x0 hl hN _ _ ?_⟩
    . by_cases f:g4 G i|||g4 G j=0
      . exact inl (inl f)
      . by_cases e:g4 G i|||g4 G j=b7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,En (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,En (hi i)] at e;exact absurd rfl e
            . by_cases he:g4 G i=g4 G j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v0,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b7^^^g4 G i,?_,x0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b7^^^g4 G i=0
        . exact inl (inl f)
        . by_cases e:b7^^^g4 G i=b7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 G i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H3 (gs:W Gate) (G:W (W ac)):W (W ac):=gs.foldl (fun G g=>G.map (fun w=>step w g)) G
lemma Xx (gs:W Gate) :
  ∀ G,H3 gs G=G.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro G;simp[H3]
 | cons g gs ih=>intro G;show H3 gs (G.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Xy (gs:W Gate) (hg:∀ g ∈ gs,X0 g)
  (m:g3≠0) (l:g3≠b7) :
  ∀ (L:ℕ) (G:W (W ac)) (av:ad ℕ),(∀ w ∈ G,w.length=L)->G.length=i6 ->
   (∀ i,j5 b7 av (g4 G i))->∀ o,g4 (H3 gs G) o=g3 ->
   k5 (e8 b7) (g1 b7) g3 gs.length (v5 gs) av:=by
 induction gs with
 | nil =>
  intro L G av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L G av hl hN d o ho;obtain ⟨z,hz,f⟩:=Xu hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ G.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(G.map (fun w=>step w g)).length=i6:=by simp[hN]
  have e:v5 gs<=v5 (g::gs):=by
   unfold v5;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j5 b7 av (g4 (G.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[W7 hl g hi];exact d i
    exact inl (A6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j5 b7 (insert z av) (g4 (G.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[W7 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     A6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j5 b7 (insert z av) (g4 (G.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[W7 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:v5 (g::gs)=v5 gs+1:=by
     unfold v5;rw[List.filter_cons,ite_eq_left (by simp[Ep,j])];simp
    have h:v5 (g::gs) - 1=v5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Zm:x4.length=i6:=by decide +kernel
lemma Eo:∀ w ∈ x4,w.length=12:=by decide +kernel
lemma F7:g3≠0/\g3≠b7/\g3&&&b7=g3:=by decide +kernel
lemma Yp:(List.range 12).all (fun i =>
 let x:=g4 x4 i
 beq x 0||beq x b7||(Z.map (fun u=>land u b7)).contains x)=true:=by decide +kernel
lemma Yo:v7 (Em.map (fun p=>(4943502855:ℕ).testBit (6*p.1.val+p.2.val)))=g3:=by decide +kernel
def N0 (i j w:Nat):Nat:=K5 (Nat.pow 2 i) fun pi=>K5 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma zH (i j w:Nat):N0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold N0;rw[X6,X6,O8,O8];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma We (i j w k:Nat) :
  (N0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[zH]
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
def m7:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>N0 i j (m7 xs w)
def V0:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (V0 xs)
lemma F5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m7 xs w).testBit k=w.testBit (V0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (We i j _ k).trans (ih _)
lemma Wc (xs:W (Nat×Nat)):Function.Injective (m7 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(V0 xs).surjective k;simpa only[F5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Wb (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a&&&b)=m7 xs a&&&m7 xs b:=by
 apply aw;intro j;simp only[F5,ar]
lemma Wk (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a|||b)=m7 xs a|||m7 xs b:=by
 apply aw;intro j;simp only[F5,au]
lemma Wd (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a^^^b)=m7 xs a^^^m7 xs b:=by
 apply aw;intro j;simp only[F5,ay]
lemma Vt (xs:W (Nat×Nat)):m7 xs 0=0:=by
 apply aw;intro j;simp[F5]
lemma Vf (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k5 (e8 m) (g1 m) g k nu s ->
  k5 (e8 (m7 xs m)) (g1 (m7 xs m))
   (m7 xs g) k nu (s.image (m7 xs)):=by
 let f:=m7 xs;have fi:Function.Injective f:=Wc xs;have z0:f 0=0:=Vt xs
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
      . exact bh.mpr (inl (Wb xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Wk xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Wd xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l4 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k5 (e8 M) (g1 M) (g3&&&M) k 1 (l4 M A)
def y9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y9 xs (am/2) else y9 xs (am/2)
def B (am:ℕ):W ℕ:=y9 Z am
lemma Vv {M k:ℕ} (h:c5 M k):U M Z k:=h
lemma Do {M k:ℕ} (h:U M Z k):c5 M k:=h
lemma Yb {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l4 M A ⊆ l4 M A':=by
 intro x hx;simp only[l4,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Cz {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (C2 hb (Yb h))
lemma Vm {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':U M A' k):U M A k :=
 Cz (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma M9 (L:W ℕ):∀ (am a:ℕ),a ∈ y9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[y9] at ha
 | cons x xs ih =>
  intro am a ha;simp only[y9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Uv (am:ℕ) {M k:ℕ} (h:c5 M k):U M (B am) k :=
 Cz (fun a ha=>M9 Z am a ha) h
def a3 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e8 M) (g1 M) (g3&&&M) 1 0 zs S
lemma S6 {M K:ℕ} {A:W ℕ} (h:a3 M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Wj hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Wt (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a3 M A' K f) (h2:a3 M A K (w::f)):a3 M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l4,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def H5 (M:ℕ) (d:W ℕ) (l:W G):ac:=d.all (fun r=>(l.map G.tt).contains (land r M))
def j9 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W G :=
 let e:=t0 M d (List.range i6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u0 raw []).map (E6 e f)
def w7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W G)
  (A:W ℕ):ac :=
 let g:=t0 M d (List.range i6)
 beq (land M b7) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f7 e.length) &&
 beq j (k8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map G.tt).Nodup &&
 f.all (D1 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map G.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t0 M d (List.range i6)
 beq (land M b7) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f7 e.length) &&
 beq i (k8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m1 (M d f g:ℕ):ac :=
 let e:=t0 M d (List.range i6)
 beq (land M b7) M &&
 beq d (land g3 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b6 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f7 d.length) &&
 beq f (k8 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g3 p.1) 0&&!beq (land g3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b9 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m1 M d e i=true)
  (hl:b6 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold m1 at hb;unfold b6 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Wp (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W G)
  (A:W ℕ) :
  w7 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map G.tt).Nodup &&
   e.all (D1 M (t0 M d (List.range i6)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map G.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ed:∀ (xs d:W ℕ) (y:ℕ),y ∈ u0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[u0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u0,ite_eq_right hc,ih,aN,aN];tauto
lemma Wq:∀ (xs d:W ℕ),d.Nodup->(u0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[u0,ite_eq_left hc];exact ih d h
  . rw[u0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Zr (d e:W (ℕ×ℕ)) (w:ℕ):(E6 d e w).tt=w:=rfl
lemma Xv (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (E6 d e)).map G.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Zr]
lemma Eh (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j9 M d e A).map G.tt =
   u0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xv _ _ _
lemma Xt {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D1 M d e (E6 d e y)=true:=by
 unfold D1 E6;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Ef {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:G}
  (hw:w ∈ j9 M d e A) :
  ∃ x ∈ A,w=E6 (t0 M d (List.range i6)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j9,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ed _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma U8 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  w7 M d f j g i K e (j9 M d e A) A=true:=by
 rw[Wp,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Eh];exact Wq _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Ef hw;exact Xt (by rw[i1,i1,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j9 M d e A).map G.tt).contains (land x M))=true
   rw[Eh]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ed _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Ef hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Yc ha hl
lemma Vu {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:a3 M A K req'):a3 M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Uo {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  a3 M A K e:=by
 intro zs S f hS _ d;exact h (C2 (N1 (Cx (n7 d)) f (le_refl 1)) hS)
lemma Ec {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W G}
  {A zu:W ℕ}
  (zr:w7 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>H5 M zu l&&v9 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e8 M) (g1 M) d 1 0 zs (l.map G.tt).toFinset) :
  a3 M A K zu:=by
 unfold w7 at zr
 simp only[ah,cj,beq_eq,ble_eq,i1,r0,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=t0 M d (List.range i6)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=V2 M d (List.range i6)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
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
 have za:(l.map G.tt).Nodup:=by
  have ql:(l.map G.tt).Sublist (z.map G.tt):=List.Sublist.map G.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  N5 (zj w (ca.mp hw).1)
 have zq:(l.map G.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[l4,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n3 (e8 M) (g1 M) d 1 0 zs (l.map G.tt).toFinset:=zq ▸ qe;have htr':=n7 hpor'
 have zt:l.length<=K+1:=by
  have:=o2 htr';rw[bR za,cb] at this;omega
 have qp:=L7 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=G9 j (by omega)
 have zb:=l7 e.length (k8 K e) (f6 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q2 (fun M'=>l4 M' A) e K 1 (o - f6 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l4 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f6 l)&&&m=m:=by
  rw[qa];exact B9 (avM_fn:=fun M'=>l4 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=B7 v j htr';rw[hl,y7] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have qw:∃ b < i6,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply xb;apply aw;intro b
      by_cases hb':b < i6
      . by_cases z0:M.testBit b=true
        . have xa:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xa,z0]
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,U1,G8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:v9 zv m o K l=true:=by
  unfold v9;simp only[xj,aj,ak,ah,ble_eq,beq_eq,i1];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact B7 v j htr'
    . simp only[ai];exact A5 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact T4 v za j htr' t h
    . rfl
 have zw:H5 M zu l=true:=by
  simp only[H5,bt,i1,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>H5 M zu l&&v9 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Vg {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W G}
  {A:W ℕ}
  (zt:w7 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:v9 zn o j K f=true ->
   !j7 M d ze zn o K true 0 (sub j (f6 f)) f=true) :
  a3 M A K A:=by
 unfold w7 at zt
 simp only[ah,cj,beq_eq,ble_eq,i1,r0,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=t0 M d (List.range i6)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=V2 M d (List.range i6)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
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
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>N5 (zm w hw)
 have qg:(f.map G.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[l4,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n3 (e8 M) (g1 M) d 1 0 zs (f.map G.tt).toFinset:=qg ▸ qa;have htr':=n7 hpor'
 have zu:f.length<=K+1:=by
  have:=o2 htr';rw[bR g,cb] at this;omega
 have qj:=L7 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=G9 m (by omega)
 have zc:=l7 e.length (k8 K e) (f6 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q2 (fun M'=>l4 M' A) e K 1 (j - f6 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have xe:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l4 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xe.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f6 f)&&&o=o:=by
  rw[zj];exact B9 (avM_fn:=fun M'=>l4 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=B7 r m htr';rw[hl,y7] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have qs:∃ b < i6,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply qn;apply aw;intro b
      by_cases hb':b < i6
      . by_cases za:M.testBit b=true
        . have qy:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[qy,za]
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,U1,G8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:v9 zn o j K f=true:=by
  unfold v9;simp only[xd,aj,ak,ah,ble_eq,beq_eq,i1];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact B7 r m htr'
    . simp only[ai];exact A5 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact T4 r g m htr' z h
    . rfl
 have h1:=Dq (avM_fn:=fun M'=>l4 M' A) qo qn r v K true 0
  (j - f6 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j7 M d ze zn o K true 0 (j - f6 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma x8 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d f j g h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f6 (j9 M d e A)),j9 M d e A⟩]:W g7).all
   (fun s=>!j7 M d f j g K true s.ls s.pz s.ws)=true) :
  a3 M A K A :=
 Vg (U8 k) hL (fun _=>by simpa using i)
lemma Vi {K m:ℕ}
  (d:Z.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=true)
  (h:a3 b7 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n3 (e8 b7) (g1 b7) g3 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b7=x/\x≠0/\x≠b7:=by
  have hp:=bt.mp d x (M9 Z m x hx);simpa[ah,i1,and_assoc] using hp
 have ht:g3&&&b7=g3:=F7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma d8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Vm h h'
lemma a9 (am:ℕ) {M k:ℕ} (h:c5 M k):U M (B am) k:=Uv am h
lemma a6 {M k:ℕ} (h:c5 M k):U M Z k:=h
lemma d4 {M k:ℕ} (h:U M Z k):c5 M k:=h
lemma c9 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a3 M A' K d) (h2:a3 M A K (w::d)):a3 M A K d:=Wt w hA h1 h2
lemma c8 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:a3 M A K req'):a3 M A K d:=Vu e h
lemma m5 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a3 M A K d:=Uo d h
lemma k6 {M K:ℕ} {A:W ℕ} (h:a3 M A K []):U M A K:=S6 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma J {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def O4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cu {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ O4 M A<->x ∈ l4 M A:=by
 simp only[O4,l4,ca,az,bi,aF,
  ah,cj,i1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def X (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m7 xs M) M'&&beq (m7 xs (land g3 M)) (land g3 M')&&(O4 M A).all (fun x=>(O4 M' A').contains (m7 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=true)
  (h:U M' A' k):U M A k:=by
 unfold V at d;simp only[ah,beq_eq,i1,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Vf xs M (g3&&&M) k 1 (l4 M A) hb;rw[hM,hT] at hb';apply h;apply C2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cu.mp (e x (Cu.mpr hx))
lemma U5:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(y9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold y9
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (M9 xs (m/2) x e),U5 xs (m/2) d.2⟩
  . exact U5 xs (m/2) d.2
def g8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b7) M_sub&&!beq (land g3 M_sub) 0&&!beq (land g3 M_sub) M_sub&&ble K ((A.filter (fun u=>g0 M_sub u)).length+K_sub)
lemma h9 {M_sub K_sub K m:ℕ}
  (p:Z.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=true)
  (z1:Z.Nodup)
  (d:g8 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  a3 b7 (B m) K (B m):=by
 unfold g8 at d;simp only[ah,cj,beq_eq,ble_eq,i1] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g3&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g3&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g3&&&b7=g3:=F7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b7=x/\x≠0/\x≠b7:=by
  have hp:=bt.mp p x (M9 Z m x hx);simpa[ah,i1,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l4,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n7 k
 have g:∀ t ∈ (B m).toFinset,j5 M_sub (l4 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Cv j z0 z zs 1 (B m).toFinset (l4 M_sub (B m)) y g;have q:(B m).Nodup:=U5 Z m z1
 have f:((B m).toFinset.filter (fun w=>g0 M_sub w=true)) =
   ((B m).filter (fun w=>g0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g0 M_sub w=true)).card =
   ((B m).filter (fun w=>g0 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (N1 z2 e (le_refl 1))
def C4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W G->W ℕ->ℕ->ℕ->ℕ->W G->W g7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W g7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (k9 e l) (beq len K))
       (beq (c6 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W g7)
       (Bool.rec (motive:=fun _=>W g7) []
        (C4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W g7) []
       (K5 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W g7) []
         (K5 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W g7) []
           (C4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def q9 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W G):W g7:=C4 h e K g M d (D3 true d) 0 f 0 []
lemma Xr (l1 l2:W G):f6 (l1++l2)=f6 l1+f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w ws ih=>change w.c+f6 (ws++l2)=(w.c+f6 ws)+f6 l2;omega
lemma Xz {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma S8 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W G} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c6 d ws).testBit r=false:=by
 rw[l8];simp only[List.any_eq_false];intro w hw;have h1:=Xz (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Cy {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W G} (g:∀ w ∈ ws,d9 M d f w) (h:c6 false ws=2^d.length - 1) :
  c6 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l8,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l8,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[S8 g r i,ax];simp[hr]
lemma Cs {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W G} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:c6 true (l1++l2)=2^d.length - 1) :
  lor (c6 true l1) (c6 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c6 true l1)|||(c6 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,y3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l8,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c6 true ws).testBit r=true:=by
      rw[l8,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[S8 h r j,S8 g r j,ax];simp[hr]
lemma Vq {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W G} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k8 K d - f6 (p++q))&&&f7 d.length=f7 d.length) :
  (k8 K d - f6 p)&&&f7 d.length=f7 d.length:=by
 have u:=L7 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=G9 n (by omega);have j:=G9 m (by simp at t;omega)
 have i:=l7 d.length (k8 K d) (f6 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l7 d.length (k8 K d) (f6 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t6 d.length _ i.1] at hg;rw[t6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g9 p f<=g9 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g9]
  | cons w ws ih=>simp only[ci,g9];exact Nat.add_le_add_left ih _
 omega
lemma Ct {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W G),
   l2.Sublist ws ->
   ((d.reverse++ws).map G.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   H5 M zb (d.reverse++l2)=true ->
   v9 (2^e.length - 1) (f7 lanes.length) (k8 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k8 K lanes - f6 (d.reverse++l2),d.reverse++l2⟩:g7) ∈
    C4 (2^e.length - 1) (f7 lanes.length) K zb M ws (D3 true ws)
     d.length (k8 K lanes - f6 d.reverse) (c6 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold v9 at q;simp only[ah,cj,ble_eq,beq_eq,i1] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c6 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cy o hnc
  unfold C4
  have zi:(!d.isEmpty&&beq (c6 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (k9 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c6 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g2]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k8 K lanes - f6 d.reverse,d.reverse⟩:g7) ∈
   Bool.rec (motive:=fun _=>W g7) [] [⟨0,k8 K lanes - f6 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (k9 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c6 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold v9 at i;simp only[ah,cj,ble_eq,beq_eq,i1] at i
  have l:c6 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cy zm hnc
  rw[Xp true (w::ws)];unfold C4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map G.tt hsub').subset za)
   have k:lor (c6 true d.reverse) (c6 true ws)=2^e.length - 1 :=
    Cs hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map G.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map G.tt)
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
   have zd:f6 (w::d).reverse=f6 d.reverse+w.c:=by
    rw[be,Xr];change f6 d.reverse+(w.c+0)=_;omega
   have zf:sub (k8 K lanes - f6 d.reverse) w.c =
     k8 K lanes - f6 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k8 K lanes - f6 (w::d).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Vq zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c6 true d.reverse) w.s1=c6 true (w::d).reverse:=by
    rw[be,y3];change (c6 true d.reverse)|||w.s1=(c6 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c6 true (w::d).reverse) (c6 true ws)=2^e.length - 1:=by
    apply Cs hsub' m j;rw[n];exact l
   simp only[s,g2,↓reduceIte,X6,zf,i1,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map G.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Wl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W G}
  {A zr:W ℕ}
  (zc:w7 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(q9 zf k g K zr M m).all
   (fun s=>!j7 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  a3 M A K zr:=by
 have zz:=zc;unfold w7 at zc
 simp only[ah,cj,beq_eq,ble_eq,i1,r0,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=t0 M e (List.range i6)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=V2 M e (List.range i6)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=g3&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>N5 (zd w hw);apply Ec zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f6 l,l⟩:g7) ∈ q9 zf k g K zr M m:=by
  unfold q9;rw[zi,r,t]
  have h1:=Ct qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f6,c6] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map G.tt).Nodup:=n.sublist (j.map G.tt);have htr':=n7 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o2 htr';rw[bR zj,cb] at this;omega
 have qa:=L7 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=G9 zg (by omega)
 have y:=l7 d.length (k8 K d) (f6 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q2 (fun M'=>l4 M' A) d K 1 (g - f6 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l4 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Dq (avM_fn:=fun M'=>l4 M' A) qg qf zn o K true 0
  (g - f6 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f6 l,l⟩ ze;change !j7 M e z1 zf k K true 0 (g - f6 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(q9 j f h K k M (j9 M d e A)).all
   (fun s=>!j7 M d g j f K true s.ls s.pz s.ws)=true) :
  a3 M A K k :=
 Wl (U8 l) hL i
lemma d5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(q9 j f h K [] M (j9 M d e A)).all
   (fun s=>!j7 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K :=
 S6 (c7 k hL i)
lemma o3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,c5 p.1 (p.2 - 1))
  (i:(q9 j f h K [] M (j9 M d e Z)).all
   (fun s=>!j7 M d g j f K true s.ls s.pz s.ws)=true) :
  c5 M K :=
 Do (d5 k (fun p hp=>Vv (hL p hp)) i)
lemma Uu {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W G}
  (hI:g=j9 M d e A)
  (l:d0 M d f k h i K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f6 g),g⟩]:W g7).all
   (fun s=>!j7 M d f k h K true s.ls s.pz s.ws)=true) :
  a3 M A K A:=by
 subst hI;exact x8 l hL j
abbrev u7 (cell target ngoal m60 guard k:ℕ) (s:g7):ac :=
 !j7 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev W9 (cell target ngoal m60 guard k:ℕ) (q:ac×g7):ac :=
 !j7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (q9 M60 GD BI K req M (j9 M T L A)).all (u7 M T NG M60 GD K)
lemma Xm {K u t:ℕ} {masks:W ℕ}
  (z1:d0 b7 g3 t u 0 0 K []=true)
  (v:Z.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=true)
  (z0:(q9 u 0 0 K [] b7 (j9 b7 g3 [] Z)).all
   (fun s=>masks.any (fun m=>s.ws.map G.tt==B m))=true)
  (every:∀ m ∈ masks,a3 b7 (B m) K (B m)) :
  c5 b7 K:=by
 have d:=U8 (A:=Z) z1;have z:=d;unfold w7 at d
 simp only[ah,cj,beq_eq,ble_eq,i1,r0,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t0 b7 g3 (List.range i6)
 have k:∀ w ∈ j9 b7 g3 [] Z,d9 b7 r [] w :=
  fun w hw=>N5 (g w hw)
 apply Do;apply S6;apply Ec z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (j9 b7 g3 [] Z):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f6 l,l⟩:g7) ∈
   q9 u 0 0 K [] b7 (j9 b7 g3 [] Z):=by
  unfold q9
  have h1:=Ct (lanes:=[]) z2 (fun _ h=>by cases h)
   (j9 b7 g3 [] Z) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f7,k8] using y)
  rw[q];simpa[f6,c6,f7,k8] using h1
 have h:=bt.mp z0 ⟨0,0 - f6 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Vi v (every m hm) zs hz hp
abbrev dg:=[(323749056,8)]
abbrev dh:=[(42540466215,10)]
abbrev di:=[(22554084672,8)]
abbrev dj:=[(771943342,10),(721599211,10)]
abbrev dk:=[(392000960,10)]
abbrev dl:=[(596377635,8)]
abbrev dm:=[(357913920,9)]
abbrev dn:=B 4094
abbrev dp:=B 3967
abbrev dq:=B 4031
abbrev dr:=B 4091
abbrev ds:=B 3071
abbrev dt:=B 4063
abbrev du:=B 3839
abbrev dv:=B 4093
abbrev dw:=B 4087
abbrev dx:=B 2047
abbrev dy:=B 4079
abbrev dz:=B 3583
abbrev ea:=B 3835
abbrev eb:=B 3963
abbrev ec:=B 3582
abbrev ed:=B 3581
abbrev ee:=B 4029
abbrev ef:=B 3966
abbrev eg:=B 3579
abbrev eh:=B 4023
abbrev ei:=B 4027
abbrev ej:=B 4015
abbrev ek:=B 3999
abbrev el:=B 3823
abbrev em:=B 3959
abbrev en:=B 3838
abbrev eo:=B 3837
abbrev ep:=B 2043
abbrev er:=B 4030
abbrev es:=B 3067
abbrev et:=B 2015
abbrev eu:=B 3965
abbrev ev:=B 3951
abbrev ew:=B 3831
abbrev ex:=B 3551
abbrev ey:=B 2045
abbrev ez:=B 3935
abbrev fa:=B 3070
abbrev fb:=B 3063
abbrev fc:=B 3807
abbrev fd:=B 3039
abbrev fe:=B 3567
abbrev ff:=B 2046
abbrev fg:=B 2031
abbrev fh:=1056964608
abbrev fj:=17452565520
abbrev fk:=4363141380
abbrev fl:=67645734912
abbrev fm:=1090785345
abbrev fo:=0x7fffffffffffffff
abbrev fp:=16515072
abbrev fq:=2181570690
abbrev fr:=0x7ffffffffffffffffffffffff
abbrev fs:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ft:=34905131040
abbrev fu:=258048
abbrev fv:=24702186967
abbrev fw:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fx:=0xfffffffffffffffffffffffff
abbrev fy:=8726282760
abbrev fz:=0xffffffffffffffffffffffff
abbrev ga:=0xffffffffffffffff
abbrev gb:=392000960
abbrev gc:=24702185495
abbrev gf:=59993193920
abbrev gg:=255651855
abbrev gh:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gi:=0xfffffffffffffff
abbrev gj:=869010675
abbrev gk:=0x7ffffffff
abbrev gl:=51266715695
abbrev gm:=788724719
abbrev gn:=0x20820820
abbrev gp:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gq:=1056698302
abbrev gr:=1039404925
abbrev gu:=0x20820
abbrev gv:=0x20820820820
abbrev gw:=0x820820
abbrev gx:=16110120975
abbrev gy:=323826880
abbrev gz:=16361780160
abbrev ia:=0x820820820820820820820820820820820820820
abbrev ib:=32220120990
abbrev ic:=25087968704
abbrev ie:=7635468288
abbrev ig:=766774125
abbrev ii:=771943342
abbrev ij:=20406870480
abbrev ik:=0xfffffffff
abbrev il:=732695275
abbrev im:=119304192
abbrev io:=39738146853
abbrev ip:=15267267456
abbrev iq:=4295316487
abbrev ir:=4943502855
abbrev it:=906194358
abbrev iu:=187432971
abbrev iv:=0x20820820820820820820
abbrev iw:=42540466215
abbrev ix:=40812150822
abbrev iy:=0x820820820820820820820820820820820
abbrev iz:=24702186944
abbrev ja:=14646775
abbrev jb:=0x820820820820820820
abbrev jc:=0x20820820820820
abbrev jd:=59993193975
abbrev je:=57811406144
abbrev jf:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jg:=721599211
abbrev jh:=40358903845
abbrev ji:=16357848000
abbrev jj:=0x820820820
abbrev jk:=620757029
abbrev jl:=460064448
abbrev jm:=290988480
abbrev jn:=101012480
abbrev jo:=0xfffff
abbrev jp:=1039654781
abbrev jq:=1005326075
abbrev jr:=63775973880
abbrev js:=55051821504
abbrev jt:=16357786575
abbrev ju:=357913920
abbrev jv:=221511693
abbrev jw:=0x7fffffffffffff
abbrev jx:=0x58729911389f40170d10959b4158a170328f5c82da1548e044274e1465d84528de7402cc40a11c11640444b15d157445
abbrev jy:=323825664
abbrev jz:=56922210357
abbrev kc:=25088062912
abbrev kd:=23622321558
abbrev ke:=16361717775
abbrev kf:=15036055566
abbrev kg:=0x78430248160518342059f7232a145a5d92db50d20f1d5
abbrev kh:=0x4c748961b1957a100330f50858a5cb
abbrev kk:=7635468295
abbrev kl:=7518056455
abbrev km:=4941372416
abbrev kn:=4981971
abbrev ko:=903089525
abbrev kp:=630458725
abbrev kq:=613416996
abbrev kr:=323749056
abbrev ks:=187433675
abbrev kt:=0x6c72590d385f5413cd68809460601270a11674b157
abbrev ku:=0x3004013823c33444456067076886c964a74b59389f
abbrev kv:=59070447095
abbrev kx:=56922213749
abbrev ky:=50175934510
abbrev kz:=40358903808
abbrev la:=24702092759
abbrev lc:=15270936576
abbrev ld:=11998593035
abbrev lf:=6817434
abbrev lg:=903306613
abbrev lh:=637721095
abbrev li:=369190272
abbrev lj:=151003624
abbrev lk:=5592405
abbrev ll:=0x820820820820820
abbrev lm:=51254590447
abbrev ln:=4943249415
abbrev lp:=46323466280
abbrev lq:=42530404800
abbrev lr:=0x35335f3d53e13943a031231e416422457463
abbrev lu:=0x28971b5958a110340f28671859289e10040c
abbrev lv:=0x10328940f59571b8a1
abbrev lw:=0x5905305f28911b7155a188340f18801a6144a078230e28689811271e58040c15d157163
abbrev lx:=783999022
abbrev ly:=721596459
abbrev lz:=596377635
abbrev ma:=587345955
abbrev mb:=221565760
abbrev md:=184550091
abbrev me:=152576008
abbrev mf:=117469184
abbrev mg:=103075847
abbrev mh:=0x8120738d51369981f
abbrev mi:=10385895
abbrev mj:=6125015
abbrev ml:=3727374
abbrev mm:=59992968640
abbrev mo:=579079171
abbrev mq:=57811623232
abbrev mr:=56922213696
abbrev ms:=55848209664
abbrev mt:=460173339
abbrev mu:=424673656
abbrev mv:=318844947
abbrev mw:=289931504
abbrev mx:=24696157655
abbrev my:=234939264
abbrev mz:=22554084693
abbrev nd:=22554084672
abbrev nf:=21474919680
abbrev ng:=184594443
abbrev nh:=16357847055
abbrev ni:=16110121920
abbrev nj:=16110059535
abbrev nl:=15032443776
abbrev nm:=13962052429
abbrev nn:=13958644557
abbrev np:=11814044363
abbrev nq:=45771
abbrev nr:=0x820820820820
abbrev nt:=0x10058640c29271889e4c75085495cb
abbrev nv:=0x401431441c62c92ca34c44f4506526136947556d671771b75c7de8e18e2
abbrev nx:=937393655
abbrev ny:=822086769
abbrev nz:=749731884
abbrev oa:=648269318
abbrev ob:=553783329
abbrev oc:=408428984
abbrev od:=392000983
abbrev oe:=391999511
abbrev og:=323749075
abbrev oh:=119304640
abbrev oi:=1022365500
abbrev oj:=5858710
abbrev ol:=58902183990
abbrev oo:=58254
abbrev oq:=57996217782
abbrev os:=54539062400
abbrev ot:=51118083
abbrev ou:=50163878830
abbrev ov:=39728449893
abbrev ow:=38168166435
abbrev ox:=13962051597
abbrev oy:=0x820820820820820820820820820
abbrev oz:=0x48c4cd50e54f5905d1
abbrev pa:=0x20820820820820820
abbrev pb:=7989150
abbrev pc:=889195893
abbrev pd:=732692523
abbrev pe:=620759397
abbrev pf:=587348195
abbrev pg:=385971671
abbrev ph:=369188864
abbrev pk:=318846144
abbrev pl:=255652800
abbrev pm:=251720640
abbrev pn:=187433664
abbrev po:=7518056448
abbrev pp:=13847860
abbrev pt:=10117158
abbrev pu:=0x10058640c29271889e4c750810328940f59571b8a158a5cb
abbrev pv:=0x8020638c8127d37948558968d77987d981a85b89c8dd81e
abbrev pw:=0x590db09a2c61585d28de74044c2ca75c5d68e214445015d
abbrev px:=9701733
abbrev py:=58902405120
abbrev qa:=52903805248
abbrev qb:=47994372096
abbrev qc:=22554170688
abbrev qd:=22554083349
abbrev qe:=20692074944
abbrev qf:=20401173715
abbrev qg:=16106189760
abbrev qh:=13962105664
abbrev qi:=11963736512
abbrev qj:=11812741128
abbrev qk:=0x8c47404425c12c371e42059f2a131a49919b50d20f1d5
abbrev ql:=0x7878198938418cd00909b11514f60871474e2922cc5d0
abbrev qm:=0x6406c674c69271e0c714d09311f5485ce5a02cf2a18d0
abbrev qn:=0x5405865cc5184de8418878cd8196c270874e10914f2d0
abbrev qo:=0x3803c641235845e6816c771375f0c81141602952e15e2
abbrev qp:=0x20024c2921d82de6816cd71375f0ce1141604154615e2
abbrev qq:=869007411
abbrev qr:=839065650
abbrev qs:=687868521
abbrev qt:=664694823
abbrev qu:=614730245
abbrev qv:=596379875
abbrev qw:=587204835
abbrev qx:=587202595
abbrev qy:=385970199
abbrev qz:=323826899
abbrev ra:=251719695
abbrev rb:=238608384
abbrev rc:=218104653
abbrev rd:=152043880
abbrev re:=14380470
abbrev rf:=13897077
abbrev rg:=0xffffffffffffff
abbrev rh:=0x79808120738d51381969f1432c944f5d58db76189c
abbrev ri:=0x401431c62c934c44f6526136947557166d77de8e1
abbrev rj:=7518027783
abbrev rk:=5370019845
abbrev rl:=4941152263
abbrev rm:=4398043648
abbrev rn:=4395893760
abbrev ro:=4297379847
abbrev rp:=3993615
abbrev rq:=1056694334
abbrev rr:=0xffffffff
abbrev rt:=0x8628a28e69a59a6a28a249248e79e28a69a48e6
abbrev ru:=65446874880
abbrev rv:=59070447040
abbrev rx:=57996438912
abbrev ry:=57797512565
abbrev rz:=49073359725
abbrev sc:=42530245095
abbrev sd:=42530245056
abbrev se:=41449685030
abbrev sf:=38168309795
abbrev sg:=27923055000
abbrev sh:=25088061463
abbrev si:=25087967255
abbrev sj:=23628177430
abbrev sk:=23622411648
abbrev sl:=22548579669
abbrev sn:=20406870032
abbrev so:=16361718720
abbrev sp:=16357848015
abbrev sq:=16106188815
abbrev sr:=15032443790
abbrev ss:=15032386446
abbrev su:=13110450
abbrev sv:=11811205835
abbrev sw:=988286650
abbrev sx:=7341852
abbrev sy:=7190235
abbrev s2:=614731269
abbrev s3:=511305600
abbrev s4:=5059776
abbrev s5:=424149184
abbrev s8:=374957440
abbrev s9:=318846163
abbrev ta:=251720655
abbrev tb:=234938368
abbrev tc:=0x3ffff
abbrev td:=0xc55578636dd24b3d1
abbrev te:=0x424d47e065a1c834e
abbrev tf:=90134
abbrev tg:=79059
abbrev th:=0x9e78e28a28e38e38a59659659659a69a6
abbrev ti:=7518027776
abbrev tj:=5370040320
abbrev tk:=4941372423
abbrev tm:=4297065990
abbrev tn:=4295315463
abbrev tp:=0x41040000000000000040001001000000
abbrev tq:=0x40040000000040001000001001000001
abbrev tr:=0x40000041000000000000040000040001
abbrev ts:=0x40000001000000001000040001001001
abbrev tu:=0x40000000041041041040040041041040
abbrev tv:=0x1040000041000000001001000040041
abbrev tw:=0x1001040000001000000001040041040
abbrev tx:=0x1001000000000001001000000000000
abbrev ty:=0x1000000001000000001000000000041
abbrev tz:=85217280
abbrev ua:=5058579
abbrev ub:=45067
abbrev uc:=13581555
abbrev ud:=0x7047406826416056c38de44c5d22c6
abbrev ue:=0x7046826416057406c34977a318b311
abbrev uf:=0x20781951369f08138d85b79889c8dd
abbrev ug:=0x805a251e4a04df5e356169838c206
abbrev uh:=920346678
abbrev ui:=903086133
abbrev uj:=715653162
abbrev uk:=596377600
abbrev ul:=581175811
abbrev um:=494262080
abbrev uo:=460064475
abbrev uq:=318768320
abbrev ur:=289939648
abbrev ut:=218157901
abbrev uu:=184595147
abbrev uv:=184595136
abbrev uw:=184550080
abbrev ux:=151519464
abbrev uy:=117469632
abbrev uz:=0x47a261c3101962922141d32d7255
abbrev va:=59992965175
abbrev vb:=58902408576
abbrev vc:=57811402752
abbrev vd:=55629843648
abbrev ve:=55051821552
abbrev vf:=54766608880
abbrev vg:=52626197617
abbrev vh:=52618592304
abbrev vi:=46321902056
abbrev vj:=45801802410
abbrev vk:=42540625959
abbrev vl:=42540468711
abbrev vm:=40359055360
abbrev vn:=40349358437
abbrev vo:=39738149221
abbrev vp:=38654855424
abbrev vq:=38177341475
abbrev vr:=38168168675
abbrev vs:=37599313952
abbrev vt:=37590141155
abbrev vu:=37581109475
abbrev vv:=36516134946
abbrev vw:=35987128353
abbrev vx:=33294251999
abbrev vy:=28998108891
abbrev vz:=26850100825
abbrev wc:=25082033623
abbrev wd:=22548665685
abbrev we:=20406862288
abbrev wf:=18258854208
abbrev wg:=16361779215
abbrev wh:=16106189775
abbrev wi:=15267324800
abbrev wj:=15267323904
abbrev wk:=11962163648
abbrev wl:=11962163208
abbrev wm:=11962155464
abbrev wn:=11812741568
abbrev wo:=0x863925924921924924924924921
abbrev wp:=0x228628a39e69a69a48619a68a2
abbrev wq:=0x20820820820820820820820820
abbrev wr:=8870919
abbrev wt:=5775856
abbrev wu:=5592384
abbrev wv:=4527168
abbrev ww:=3408717
abbrev wx:=0x228a2
abbrev wy:=0x208a2
abbrev wz:=91542
abbrev xd:=7633662400
abbrev xe:=7633661959
abbrev xf:=4940890118
abbrev xg:=4932688391
abbrev xh:=4907817984
abbrev xi:=4395684352
abbrev xj:=4395683847
abbrev xk:=4395631111
abbrev xl:=4303838215
abbrev xm:=4303618053
abbrev xn:=4297380352
abbrev xo:=4295316480
abbrev xp:=4295230471
abbrev xq:=33887232
abbrev xr:=13372659
abbrev xt:=13312050
abbrev xu:=12848241
abbrev xv:=1005326016
abbrev xw:=0x228a28a2
abbrev xx:=0x40000000040000000041000
abbrev xy:=988520506
abbrev xz:=971247168
abbrev ya:=922975735
abbrev yc:=922972215
abbrev yd:=920350134
abbrev ye:=855846963
abbrev yf:=855641331
abbrev yg:=839065600
abbrev yh:=838864000
abbrev yi:=766771245
abbrev yj:=754977645
abbrev yk:=721423083
abbrev yl:=704815146
abbrev ym:=664697319
abbrev yn:=614981125
abbrev yo:=612850693
abbrev yp:=612632581
abbrev yq:=570560515
abbrev yr:=562298913
abbrev yu:=528349151
abbrev yv:=511303680
abbrev yw:=494143296
abbrev yx:=443025024
abbrev yy:=357912597
abbrev yz:=357826560
abbrev zd:=352408917
abbrev ze:=290455920
abbrev zf:=285220912
abbrev zg:=7079643
abbrev zh:=4719762
abbrev zi:=3994575
abbrev zj:=0x41000000000040001040
abbrev zk:=0x25965864921924924921
abbrev zl:=0x259618628a4924924922
abbrev zm:=0x228a28a28a59659628a2
abbrev zn:=0x218629249249209658a2
abbrev zo:=(ii,10)
abbrev zp:=(ko,10)
abbrev zq:=(kn,6)
abbrev zr:=(gc,9)
abbrev zt:=(it,10)
abbrev zu:=(ix,6)
abbrev zv:=(77843,5)
lemma h8:Z.all (fun x=>(Nat.land x b7==x)&&(x != 0)&&(x != b7))=true:=by decide +kernel
lemma i0:Z.Nodup:=by decide +kernel
abbrev Ul:List (ℕ×ℕ):=[]
abbrev Ty:List (ℕ×ℕ):=[]
abbrev Um:=[(io,6),(qd,5)]
abbrev Tm:List (ℕ×ℕ):=[]
abbrev Tn:List (ℕ×ℕ):=[]
abbrev To:=[(jy,7),(s4,5)]
abbrev Tp:List (ℕ×ℕ):=[]
abbrev Tq:=dg
abbrev Tr:List (ℕ×ℕ):=[]
abbrev Ts:=dg
abbrev Tt:=[(jy,7),(uq,5)]
abbrev Tu:=[(mr,9)]
abbrev Tv:List (ℕ×ℕ):=[]
abbrev Tw:=[(iu,6)]
abbrev Tx:=[(sl,6),(ov,6),(pc,8)]
abbrev Tz:=[(uy,5)]
abbrev Ua:List (ℕ×ℕ):=[]
abbrev Ub:=[(tj,5),(nf,5)]
abbrev Jk:=[(ix,7)]
abbrev Jl:=[(mr,9),(iz,9),(41886316992,9),(rx,9)]
abbrev Jm:=[(ov,6),(pe,6),(sd,7),(qw,6)]
abbrev Jn:=[(po,5),zv,(tf,5)]
abbrev Jo:=[(mx,9),(kd,6),(qf,7),(iz,9),zr]
abbrev Jp:List (ℕ×ℕ):=[]
abbrev Jq:List (ℕ×ℕ):=[]
abbrev Jr:List (ℕ×ℕ):=[]
abbrev Js:=[(rj,6)]
abbrev Jt:=[(834931776,6)]
abbrev Ju:=[(wz,7),(wd,8),(24696156183,8),(nf,5),(sk,5)]
abbrev Jv:=[(mj,10)]
abbrev Jw:=di
abbrev Jx:=di
abbrev Jy:=[(rj,6),(tf,5),zv,(kl,8)]
abbrev Jz:=[(gc,10)]
abbrev Ka:=[(ub,5)]
abbrev Kb:=[(qd,5),(kl,8)]
abbrev Kc:List (ℕ×ℕ):=[]
abbrev Kd:=[(zh,5),(rj,6)]
abbrev Ke:=[(tg,7),(kl,8),zr,zq,(wz,7),(la,9),(kd,6)]
abbrev Kf:=[(6123543,8),(ua,6)]
abbrev Kg:=[(io,7)]
abbrev Kh:=[(wv,5)]
abbrev Ki:=[(wv,5),(tf,5),(tg,7),(oj,8),(lk,8),zq]
abbrev Kj:=[(mz,9),(mj,10)]
abbrev Kk:=[(tj,5),(rk,5),(kd,6),(sl,6),(qf,7),(iz,9),zr]
abbrev Kl:=[(px,7),(kq,5),(yr,5),(pe,7)]
abbrev Km:=[(qv,9)]
abbrev Kn:=[(og,9)]
abbrev Ko:=[(143395,5),(ob,5)]
abbrev Kp:=dl
abbrev Kq:=dl
abbrev Kr:=[(uq,5),(ot,5),(su,7),zq]
abbrev Ks:List (ℕ×ℕ):=[]
abbrev Kt:List (ℕ×ℕ):=[]
abbrev Ku:=[(qx,5),(qq,7),(uk,5),(yh,5),(yf,8)]
abbrev Kv:=[(kz,6),(io,6),(rk,5)]
abbrev Kw:=[(uq,5),(uw,5),(yx,7),(pn,7)]
abbrev Kx:=[(838864050,7),(og,9),(xu,6)]
abbrev Ky:=[(px,7),(kq,5),(jk,5),(pe,6)]
abbrev Kz:=[(qq,7),(ny,7),(qv,9)]
abbrev La:=[(qw,6),(xr,8),(qq,7),zq,(lz,6),(ny,6),(su,6),(yf,8)]
abbrev Lb:=[(mf,5),(sd,7)]
abbrev Lc:=[(po,5),(qd,5)]
abbrev Ld:=[(mv,6)]
abbrev Le:=[zu]
abbrev Lf:=[(my,6),(oo,6),(ra,7),(uu,8)]
abbrev Lg:=[(nl,5),(po,5)]
abbrev Lh:=[(io,6),zu,(kz,6),(ie,6),(se,7),(lz,6),(vq,7)]
abbrev Li:=[(iw,9),(ie,6),(ui,7),(qq,7),(si,8),(ow,5),zu,(jz,7),(vc,7),(ol,8)]
abbrev Lj:=[(rk,5),zu,(kz,6),(io,6),(ie,6),(vq,7),(jh,8),(ow,5)]
abbrev Lk:=dh
abbrev Ll:=dh
abbrev Lm:=[(py,9),(nf,5),(23991420288,6),(vp,5),(os,7),(ms,7),(rx,9)]
abbrev Ln:=[(jv,6),(iu,6),(ie,6),(ox,6),(kf,6),(lc,6),(ld,7)]
abbrev Lo:=[(im,6),(jy,6),(qy,7),(si,8),zr]
abbrev Lp:List (ℕ×ℕ):=[]
abbrev Lq:=[(ml,7),(im,7),(rb,6)]
abbrev Lr:=[(ml,7),(85196805,5),(jv,7)]
abbrev Ls:List (ℕ×ℕ):=[]
abbrev Lt:=[(jv,8)]
abbrev Lu:=[(jv,7),(im,7),(ra,7)]
abbrev Lv:=[(85196805,5),(jv,7),(rb,6),(tz,5)]
abbrev Lw:=[(yl,6),(nq,7),(ub,5),(pf,9),(qs,7)]
abbrev Lx:=dl
abbrev Ly:=[(rk,5)]
abbrev Lz:=[(ks,9)]
abbrev Ma:=[(ks,9)]
abbrev Mb:=[(ks,8),(qs,7),(qw,6)]
abbrev Mc:=dj
abbrev Md:=[zo,(ly,9)]
abbrev Me:=[(iu,8)]
abbrev Mf:=[(ng,8)]
abbrev Mg:=[(ng,7),(iu,7),(ml,7)]
abbrev Mh:=[(ng,7),(iu,7),(im,6),(rb,6)]
abbrev Mi:=[(jk,5),(ny,6)]
abbrev Mj:=[(221512525,9)]
abbrev Mk:=[(kp,9)]
abbrev Ml:=[(yg,5)]
abbrev Mm:=[(738200364,8)]
abbrev Mn:List (ℕ×ℕ):=[]
abbrev Mo:=[(rc,8)]
abbrev Mp:=[(rc,7)]
abbrev Mq:=dj
abbrev Mr:=[zo,(pf,9)]
abbrev Ms:=[(pf,9)]
abbrev Mt:=[zo]
abbrev Mu:=[zo]
abbrev Mv:=[(jg,10)]
abbrev Mw:=[(ly,9)]
abbrev Mx:=[(rb,6),(jv,6),(iu,6),(im,6),(ra,7),(rp,7)]
abbrev My:=[(yk,8),(ii,9),(oo,6),(yl,6),(145635,6),(uv,6),(yj,8),(uu,8),(uy,5)]
abbrev Mz:=[(ip,6),(sv,7),(ta,9)]
abbrev Gz:=[(md,7),(ip,7),(nn,7)]
abbrev Hq:=[(ou,9),(lq,9),(ov,6),(ip,6),(gm,11),(sf,7),(sv,7),(vj,7),(vr,7),(vu,7),(rz,9),(sp,10),(jt,10)]
abbrev Hr:=[(ou,9),(lq,9),(ov,6),(ip,6),(gm,11),(sf,7),(sv,7),(vj,7),(vr,7),(vu,7),(rz,9),(sp,10)]
abbrev Na:=[(qf,7),(je,10),(ry,9),(os,7),(vg,7),(rv,11),(fv,11),(ov,6),zu,(gj,10),(py,9),(iz,9),zr,(tj,5),(nf,5),(vp,5),(ms,7),(54539264000,7),(jh,8),(20719939603,7),(vt,7),(va,10),(vk,11),(vl,11),(vb,11),(59978776055,12)]
abbrev Nb:=[(tz,5),(wu,6)]
abbrev Nc:=[(tz,5)]
abbrev Nd:=[(ju,9),(477218560,9),(mb,9)]
abbrev Nf:=[(ng,7),(jy,7),(mv,7),(6922266,7),(iu,7)]
abbrev Ng:=[(yi,9),(io,7),(ie,7),(kz,7),(ix,7),(kf,7),(lc,7),(pd,9),(jh,9),(ke,10),(ky,10),(ox,6),(qb,6)]
abbrev Nh:=[(qr,7),(yg,5),(ob,5),(ma,8),(143395,5)]
abbrev Ni:=[(ye,10)]
abbrev Nj:=[(12884951808,5),(oo,7)]
abbrev Nk:=[(nz,7),(477103872,8),(886050100,9)]
abbrev Nl:=[(ml,8),(ww,8),(oo,8),(2884299,7)]
abbrev Pl:=[(ph,5),(tb,5)]
abbrev Hu:=[(nj,9)]
abbrev Fz:=[(kk,8),(qx,5),(jk,5),(kq,5),(vv,5),(io,6),(rj,6),zu,(ow,5)]
abbrev Hv:=dh
abbrev Ht:=[(qb,6),(lc,6),(kf,6),(ky,9),(ow,5),(ox,6),(ld,7),(ke,9),(iw,10)]
abbrev Hy:=[(iw,9),(qb,6),(kz,6),(lc,6),(nz,6),(uj,6),(ky,9),(jv,6),(iu,6),(ke,9),(qx,5),(uk,5),(jk,5)]
abbrev Hz:=[(pd,9),(jh,9)]
abbrev Ia:=[(pd,9)]
abbrev Ib:=[(iw,9),(qb,6),zu,(kz,6),(io,6),(lc,6),(kf,6),(ie,6),(nz,6),(uj,6),(ky,9),(lz,6),(jv,6),(iu,6),(ow,5),(ox,6),(ld,7),(ke,9)]
abbrev Nm:=[(rv,11)]
abbrev Nn:=[(ml,8)]
abbrev No:=[(rp,9)]
abbrev Np:=[(kl,8),(sq,8),(ox,6)]
abbrev Nq:=[(my,7)]
abbrev Nr:=[(15036112910,9)]
abbrev Ns:=[(ml,7)]
abbrev Nt:=[(kl,8),(ub,5),(nj,8),(rp,7)]
abbrev Nu:=[(kl,8),(ub,5),(ml,7),(kf,6)]
abbrev Nv:=[(gy,9),(42540625920,10)]
abbrev Nw:=dm
abbrev Nx:=dg
abbrev Ny:=[(391999488,9)]
abbrev Nz:=dg
abbrev Oa:=[(jy,6),(pk,6),(im,7)]
abbrev Ob:=[(je,10)]
abbrev Oc:=di
abbrev Od:=dg
abbrev Oe:=[(ie,8)]
abbrev Of:=dg
abbrev Og:=[(yz,5),(ti,5),(ie,7)]
abbrev Oh:=[(ic,10)]
abbrev Oi:=[(mq,11),(kc,11)]
abbrev Oj:=[(gy,9)]
abbrev Ok:=dm
abbrev Ol:=dm
abbrev Om:=[(wu,6)]
abbrev On:=[(ju,8),(wu,6),(ph,5),(mf,5),(gy,8)]
abbrev Oo:=dk
abbrev Op:List (ℕ×ℕ):=[]
abbrev Oq:=[(wj,6),(ra,7),(sq,8)]
abbrev Os:=[(qc,8),(ju,8),(39738300736,8),(56720834560,8),(835132480,6),(vm,7),(57797729600,9)]
abbrev Ot:=[(kc,11),(mq,11)]
abbrev Ou:=[(je,10),(kc,11)]
abbrev Ov:=[(mm,11)]
abbrev Ow:=dk
abbrev Ox:=dk
abbrev Oy:=[(gy,9)]
abbrev Oz:=[(mr,9)]
abbrev Pa:=[(tz,5),(oh,7)]
abbrev Pb:=[(s8,8)]
abbrev Pc:=[(jy,7),(pk,6)]
abbrev Pd:=[(jy,6)]
abbrev Pe:=[(oh,8)]
abbrev Pf:=[(jy,6),(li,6),(s4,5),(im,6),(pk,6)]
abbrev Pg:=[(li,6),(je,9),(gb,9),(vm,7),(im,6),(pk,6),(ms,6),(jy,6),(py,9),(lq,9)]
abbrev Ph:=[(lf,7),(sx,7),(kd,6)]
abbrev Pi:=[(sx,8)]
abbrev Pj:=[(lf,8)]
abbrev Pk:=[(sx,7),(lf,7),(zh,5),(kd,6),(kf,6)]
abbrev Pm:=[(pm,9)]
abbrev Pn:=[(wi,9)]
abbrev Po:=[(ji,10)]
abbrev Pp:=[(qh,9)]
abbrev Pq:=[(ni,10)]
abbrev Pr:=[(ji,10)]
abbrev Ps:=[(7635496960,9)]
abbrev Pt:=[(mf,5),(uv,6)]
abbrev Pu:=[(uv,6),(mf,5),(ji,9),(mb,8),(qh,8)]
abbrev Ey:=[(md,7),(jl,8),(iu,6),(6815770,5),(2884299,7)]
abbrev Ez:=[(gl,11),zp,(gf,12),(qv,9),(9177315,7),(uh,10),zt,(51266718656,11),(kx,10)]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Fb:=[(lf,7),(nq,7),(7188507,8),(tg,7)]
abbrev Fc:=[(jl,9),(yh,5),(uk,5)]
abbrev Fd:=[zv,zq,(ot,5),(mv,7),(gy,9)]
abbrev Fe:=[(wz,7),(s9,8),(tf,5),(ph,5),(og,9),(s8,8),(pg,10),(mj,10),(357913941,10),(qz,10),(gb,10)]
abbrev Ff:=[(od,12)]
abbrev Fg:=[(mz,9)]
abbrev Fh:List (ℕ×ℕ):=[]
abbrev Fi:=[(np,8),(6815770,5),(vz,8)]
abbrev Fj:=[(gl,11),(ib,10),(so,10),(wh,10),(31146116957,10),(vy,10)]
abbrev Fk:=[(ml,8),(oo,8),(lf,7),(sx,7)]
abbrev Fl:=[zo,(my,7),(oo,7),(ly,9),(ut,9)]
abbrev Fm:=[(md,8),(ip,8),(nn,8),(rc,8),(ss,8)]
abbrev Fn:=[(357827925,9),(ig,10)]
abbrev Fo:=[zp,(yi,9)]
abbrev Fp:=[(yw,9),zp]
abbrev Fq:=[(nz,6),(kp,9),(qs,7),(ww,7)]
abbrev Fr:=[(ig,10),zp]
abbrev Fs:=[(yj,8),(7604061,8),(oi,9),zp,(jv,6)]
abbrev Ft:=[(so,10),zo,(gr,11),(jq,11),(ib,10),(gg,10),(wh,10)]
abbrev Fu:=[(zg,8),(gj,10),(yk,8),(yx,7),(jl,9),(pd,9),(sw,10),(il,10),(uj,6)]
abbrev Ho:=[zp,(lk,8),(yy,8),(zd,8),(822287473,8),(ju,8),(pp,8)]
abbrev Hp:=[zp,(lk,7)]
abbrev Fv:=[(155686,5)]
abbrev Fw:=[(s9,8),(ph,5),(pk,6),(mf,5),(tf,5),(zd,8),(qy,7)]
abbrev Fx:=[(kq,5),(yr,5),(pt,7),(ob,5),(143395,5)]
abbrev Fy:=[(oh,8),(pe,6),(mi,9),(qw,6),(qt,10)]
abbrev Ga:=[(gj,10),(gb,10),(mv,6),(qw,6),(ya,11),(lg,11),(s9,8),zq,(145635,6),(tg,6),(pk,6),(yz,5),(mi,9),(uc,10),(oe,10),(ym,11),(869216307,10)]
abbrev Gb:=[zt,(yw,9),(gy,9),(jq,11),(gm,11),(50176122880,10),(gg,10)]
abbrev Gc:=[(mj,10)]
abbrev Gd:=[(40349206885,9)]
abbrev Ge:=[(14643255,10)]
abbrev Gf:List (ℕ×ℕ):=[]
abbrev Gg:=[(pp,9)]
abbrev Gh:=[(re,10)]
abbrev Gi:=[(lk,9)]
abbrev Gj:=[(155686,5),(wu,6),(pp,8),(lk,8),(uc,9),(mi,9)]
abbrev Gk:=[(ja,11)]
abbrev Gl:=[(nl,5)]
abbrev Gm:=[(38177343680,8),(53448281152,8),(os,8)]
abbrev Gn:=[(iz,10)]
abbrev Go:=[(lk,8),(s4,5),(tg,6),(22554169365,8),(wd,8),(qc,8),(sk,5)]
abbrev Gp:=[(kn,7),(kd,7),(mz,9)]
abbrev Gq:=[(la,10)]
abbrev Gr:=[(mj,9),(iz,9),zr,(sj,7),zq]
abbrev Gs:=[(mj,9),zv,(tf,5),zr,(po,5),(mx,9)]
abbrev Gt:=[(la,10)]
abbrev Gu:=[(iz,9),zr,zq,(oj,7)]
abbrev Gv:=[(sl,6),zq,(tg,6),(qf,7),(oj,7),(lk,7),zr,(s4,5),(po,5),(qd,5),(sk,5),(kd,6)]
abbrev Gw:=[(xr,8),(rf,8),(vo,8),(re,9),(ms,6),zu,(40802191782,6),(su,6),(vt,7),(59070443575,10),(fv,11)]
abbrev Gx:=[(pg,10)]
abbrev Hw:=[(gr,11),(mb,8),(ut,9),(lg,11)]
abbrev Hx:=[(gr,11),(mb,8),(lg,11)]
abbrev Hs:=[(gr,11),(lg,11)]
abbrev Gy:=[(ly,9),zo,(vx,12),(oe,10),(32723560320,11),(gy,8),(wc,11),(jp,12),(sy,9),(yy,8)]
abbrev Ha:=[(gf,12),zp,zt,(jg,10),(la,10),(oq,10),(jt,10),(rz,9)]
abbrev Hb:=[(gj,10),zo,(kx,10),(gx,10),(sy,10)]
abbrev Hc:=[(uh,10),zt]
abbrev Hd:=[(rq,11)]
abbrev He:=[(11995754507,8)]
abbrev Hf:=[(lc,6),(kf,6),(ie,6),(nh,9),(ld,8),(gg,10)]
abbrev Hg:=[(rq,11)]
abbrev Hh:=[(lx,10),zt]
abbrev Hi:=[zt,zo]
abbrev Hj:=[(uh,10)]
abbrev Hk:=[zt]
abbrev Hl:=[(lx,10)]
abbrev Hm:=[(xy,9),(it,9),(pb,9),(rb,6),(oo,6),(li,6),(nz,6),(re,9),(ii,9),(oi,9),(sw,9),(s3,9),(lx,9)]
abbrev Hn:=[(nm,8),(pc,8),(s9,8),(xr,8),(gg,9),(it,9),(iw,9),(pb,9),(ru,9),(xy,9),(pl,9),(gq,12),(ya,11),(gm,11),(gr,11),(jq,11),(vx,12),(kv,12),(gf,12),(gl,11),(vc,7),(rp,7)]
lemma b4:(((((((((((V (X 0x35664a4e27dc0501c439768b52381d0912050557c93614db1cf6431d24c605e35864c7c00948083a009a65334735f059) my xu Z Z)&&(V (X kh) im my Z Z))&&((V (X 0x5406c63cc2520d885e4c16476532420c83ce6d455a8606c35496d558470a7165c574b757) nq im Z Z)&&(V (X 0x3004013823433c44456067076886496ca74b3cd40f6126d369471565675789f8a1) mv nq Z Z)))&&((V (X 0x14414214176261e72069f6636e165c75a5d048c58e50d4d154f4d65d42ca2c82c7) io mv Z Z)&&(V (X 0x8010320628938c40f8127d37948958568d77987d981a85b89c8dd81e8a1) nl s4 Z Z)))&&((V (X 0x58729971389f40110d48919b6157a130300f50851a38270659829289e10040c58a59c5cb5dd445) qd nl Z Z)&&(V (X 0x2046826815053808031966143934973127951e266069f3a335e6a129c29a21919d4181db2ca18840730b44638939044d3cc) oh jz Z Z)))&&(((((V (X 0x70058640c29211889e6414c768250810328940f59571b8a170458a7455cb) oj oh Z Z)&&(V (X pv) qf oj Z Z))&&((V (X 0x400427de7e059c4d849a5195dd55b59050c4ce48d5d154f1c61c8) vv vw dn dn)&&(V (X 0x841422162d41d32971922552e22a01df22319e26129c21a1d92dd19825b20a2c839044e) zh vv dn dn)))&&((V (X 0xc58636dd29018c20e1cd2512cf557) lf xt dn dn)&&(V (X 0x406411c23434c47c564660764830948a78b60c68d64e64f5108114d27137147158976986d985d7de85f860) jy lf dp dn)))&&((V (X 0x406413424c31c47c54c66c73c854954a84b34c68d50f5108116526136946556167976d871989d7de89f8a1) pn lf dp dn)&&(eb.all (fun a=>dp.contains a)))))&&(((((V (X 0x40020016167146937576526d51a22a021f2e31de2611dc19a2992dd21825b31030e30d) kr nd em ee)&&(V (X 0x1001017066076886c964a74b40c40d6527136946d561675789e89f) kr kr eu fb))&&((V (X 0x48118230378460550738980a68b54d8506d17d66577987d981a85b89c89d8e2) ti zh dq dn)&&(V (X 0x403464cc6527d81de4c764d7d37d90c23c854e6d485a2605496cf85585b40a59071689c44b5d17578dd) uw ti dp dq)))&&((V (X 0x28971b5958a110340f28871a5948a010240e) uq uw dp dp)&&(dp.all (fun a=>a==4032||eu.contains a))))&&(([4032,fu,fp].all (fun r=>(4032::[fu,fp]).contains r))&&(dp.all (fun a=>a==fp||em.contains a)))))&&((((([fu,fp].all (fun r=>(fp::[fu]).contains r))&&(dp.all (fun a=>a==fu||eb.contains a)))&&(([fu].all (fun r=>(fu::[]).contains r))&&(V (X qp) jl gy dy dp)))&&((V (X 0x811432072c938d44f5135d57988197da8db89c85d) mr jl dt dy)&&(V (X lw) kn ip Z Z)))&&((V (X 0x8008120620738c38d8127937d48558968d77d881979a85b89c8dd) sl kn Z Z)&&(V (X 0x4c70595c915b2d58e174344f50809a2c67585d28de14044c5ca15c2d68e2744450) ix ip Z Z))))&&((((((((V (X 0x12962141932d71d225579f29c21a1d92dd19825b18730d) ov ix Z Z)&&(V (X 0x420c54d455772266069f6e361e7611c824b34e3d1) iu io Z Z))&&((V (X kh) ie ip Z Z)&&(V (X 0x20781951369f08138d2c98db5d576114344f7982ca75c5d68e21444508dd) vo ks Z Z)))&&((V (X 0x8c42c27415c04437961946133152a071f4211da35b389) rf vo Z Z)&&(V (X 0x7167227577636d56e169220651e81838c0808146a065365f) pc rf Z Z)))&&((V (X 0x4c70595490db50809a48601858a11c5cb15d) kf ip Z Z)&&(V (X 0x25929319f2c120d71562174368f41432044228671859259e5c040c8968c48d7) uy nl Z Z)))&&(((((V (X 0x8402416c23c454578678760884930a48b80c60d68e6cf6905118928137146d56966978d889975a7de8a08e2) sd xd dq dv)&&(V (X 0x80088684c8d27987de50158754d5d38d95df1080ce15481a16010328928f2d589b5a114470a8907565dc8e28cb5d1) 20406153235 sd dt dq))&&((V (X ug) sj 20406153235 dw dt)&&(V (X 0x7047426416856006c38968d47d381779285540a44834738b3063c9) os sj dt dw)))&&((V (X 0x8c42c27415c04437961946133152a071f42129c21a2192dd19839b1c834934e) vg jz Z Z)&&(V (X 0x8081e59c51849a4d95dd55b59048c50e4cd5d154f512206) kq ob dn dn)))&&((V (X 0x8848027c17858c084349741c39a35931d4583db40a38834744b3063c9311) tj kq dt dn)&&(V (X 0x7c48028c18857808431d62142d32971922558e28df35c39a45941d3183db2ca2c745044d) nf kq dt dn))))&&(((((V (X 0x78749961319f00130d80951b69522108338f88a59c8cb5dd) ie pn dq dp)&&(V (X 0x48054658c5d25184de4c184788d8d38195c20c810e1545da8e054328f2d52db58445645c757) ix ie dw dq))&&((V (X 0x1c42c22812051802437d68d489381779285535c45a41939d3183db) rx ol dt dw)&&(V (X uz) 41886316992 rx dt dt)))&&((V (X 0x2828815857004037161947934976123152a222021f1a369e3a12da19961d45b1c834934e311) 12848192 kq ds dn)&&(V (X 0x35664a4e21dc7d004439768b52321d8110857d51c936165b4cf0434d26467de1d834c0408143a035335f) tb 12848192 dp ds)))&&((V (X 0x18731949379f00160d18961b4957a100330f39a31841c45d) mf tb dq dp)&&(V (X 0x18701949379f30160d2c915b5d58e144374f09a3823183002ca45c5d68e2744150) pe my Z Z))))&&(((((V (X 0x401431441c62c92ca64c60d68e74f6d07116126536947157566d76587de8e18e2) qw nq Z Z)&&(V (X 0x401441c62ca4cc48d50e54f5d05916526136946d575671765875c7de8e2) mx sc dp dq))&&((V (X pv) kd kn Z Z)&&(V (X 0x4c74d948919b6157a100330f50851a60649858a59c5cb5dd) po nl Z Z)))&&((V (X lw) 77843 tb dp dp)&&(V (X 0x5905305f28911b7155a188340f09a0940a028689811271e58040c59c89612215d157163) tf tb dp dp)))&&((V (X 0x8478d989380178d2db29520318f15a11400e4584125dc) gc gc dt dp)&&(ez.all (fun a=>dp.contains a))))))&&((((((((ez.all (fun a=>dt.contains a))&&(V (X 0x7848808027c18c584362271e6a065f7636e161c3101962922141d32d7255) wz im ea ea))&&((V (X 0x800811431442062072c92ca68c60d64e74f6d07116526936147157566d781e81f8e18e2) jk ub dn dn)&&(V (X 0x38008668c81221851e3c10c76cd85325955f68238840310970f89529b5a128470a71089644544b7518d7) wj ua du dq)))&&((V (X 0x54749959359f5c150d84979b8955a18c380f8c801a1145e014214e58659829289e2c08cc88a59c7442d05cb8dd445) rj wj dn du)&&(V (X 0x3443823014454003c31d62141932d72922557e279f31c39a41945d3583db18a187) wd kk dr dn)))&&((V (X 0x2c01465cc7524588de28110758d71341989f10228870e41459a8a028310940f59571b8a11442ca7504565dc8e2) 834931776 ua dx dq)&&(V (X 0x51648a5224dc5d054409700b56305d1510c53953090a135b0cf81278651e7d838c0802141da08e1d37c704d) kl xz dn dx)))&&(((((V (X kg) 6123543 kl dq dn)&&(V (X 0x8020638c81251869e7d37d969481a10328940f89559b72171689c8d78dd) sq 6123543 du dq))&&((V (X 0x28971b5958a110340f) 24696156183 sq du du)&&(V (X 0x38080120350468530678738830948a60b40c88d50e48f5907118927d38147957d665789885981a7db79c7dd8df8a1) nf ub du dn)))&&((V (X lu) sk nl Z Z)&&(ea.all (fun a=>dr.contains a))))&&((ea.all (fun a=>du.contains a))&&(V (X 0x28967947d38d781285561a18830e) mj mx ei ea))))&&(((((V (X 0x845162222a01df2e319e26169c390) nd nd ek ee)&&(V (X 0x406411c24c33447c51c668750938a80b64c60d68e48f6507914d26d36d685771989d7de89f) ot ub dp dn))&&((V (X 0x6c725985355f3c10cd60819a7944a030200e70a89640474b8d7445) 12884951808 ot dz dp)&&(ef.all (fun a=>dn.contains a))))&&((ef.all (fun a=>dp.contains a))&&(V (X 0x8968ca7e285c8107848d71e325d21118585566168f60381220635e69838c38035406008e7d3) gc gc eh ef)))&&((V (X lv) tg nq dn dn)&&(V (X 0x8010320628938c40f51259569871b81e8a1) wz nq dn dn))))&&(((((V (X ku) jy kn Z Z)&&(V (X 0x18078678c7922c18c714d4537595df8c25c82ce15475a4605c34498cf2d575b16144414a5d08d675c2e2) ow uy Z Z))&&((er.all (fun a=>dn.contains a))&&(V (X 0x18731961349f00178d3db3d53e139a3943a079831241c41642245d457463) 50343939 ot dq dp)))&&((V (X 0x70729959389f40110d28971b5958a110340f70829a5948a040210e60630074b445) wv ot ds dp)&&(dq.all (fun a=>a==63||er.contains a))))&&(([63,4032,fu,fp,fl].all (fun r=>(63::[4032,fu,fp,fl]).contains r))&&(dq.all (fun a=>a==fp||eh.contains a))))))&&(((((((([4032,fu,fp,fl].all (fun r=>(fp::[4032,fu,fl]).contains r))&&(dq.all (fun a=>a==fl||ek.contains a)))&&(([4032,fu,fl].all (fun r=>(fl::[4032,fu]).contains r))&&(dq.all (fun a=>a==4032||ee.contains a))))&&(([4032,fu].all (fun r=>(4032::[fu]).contains r))&&(dq.all (fun a=>a==fu||ei.contains a))))&&((V (X 0x8020638c81269851e7d38558968d7) fv fv du dq)&&(fc.all (fun a=>du.contains a))))&&(((((ek.all (fun a=>dq.contains a))&&(V (X 0x7c44c01c264164534359e2a071f7234215d82da75945b54c24e44d1945d32c7) mz mr ds dt))&&((V (X 0x28058640c71211889e1c14c765320250869458370940f11529b8a170470a7162c55cb757) tf mf ds dq)&&(V (X 0x801431445064c74885c954a58b38c44f4505955d669875b75c81e8e18e2) pt nq dn dn)))&&((V (X 0x7c43400426414c51c341e7e071f5a32a139865a51d21b34e49118f2961921d421355725524b) iu pt dp dn)&&(V (X 0x18749961379f30100d18961b4957a100330f18849a6147a030200e59c4045dd445) im iu dq dp)))&&((V (X pu) li im ds dq)&&(V (X 0x11c15d0db51220681e09838c680059) tg li ds ds))))&&(((((V (X 0x400427de7e065865a5904cc48e50d5d154f2961d21942132d7255) px pt dn dn)&&(V (X 0x5845c24c150548054372276065f6a361e6e129c2da1d921d19825b2c844e) io px dw dn))&&((V (X 0x5043806826812058034e235e66069f1e36a149c31831a39919d35b5d044c18e20d2d11cf5d25d45d32972951c624b) s8 jz ds dw)&&(V (X 0x11c15d0db01809a059) oj s8 ds ds)))&&((fd.all (fun a=>ds.contains a))&&(V (X 0x8848027c17858c08434977226a065f62375e6e161d18b311) rk kq dt dn)))&&((dt.all (fun a=>a==fj||fd.contains a))&&([fm,fq,fk,fj].all (fun r=>(fj::[fm,fq,fk]).contains r)))))&&(((((dt.all (fun a=>a==fm||ek.contains a))&&([fm,fq,fk].all (fun r=>(fm::[fq,fk]).contains r)))&&((dt.all (fun a=>a==fk||fc.contains a))&&([fq,fk].all (fun r=>(fk::[fq]).contains r))))&&((dt.all (fun a=>a==fq||ez.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((V (X 0x5c02c14421437448c550620738844968a80b48c50d48e5cf6107914d28156567d78187997da8db8dc85d8e2) px nq dx dn)&&(V (X 0x1565ca2e28dc75044445714b46315d0d50c90e10db0cf09250621e81868c3803940883a009a05304705f05904d) kq wv dx ds)))))=true:=by decide +kernel
lemma a8:(((((((((((V (X 0x15674a2e28dc5d04444578cb7631510d56c96e10cf01260661e00c0946886a008e05364765f04d) yr wv dx ds)&&(V (X 0x5d62ca8e215c75044445d1510db0cf4d21c67de05864c34009a08e35904d) pe li dx ds))&&((V (X 0x71688a11c69780b22309d3915056d58490db09220681e51838c6808086537c7059) jh kp du dx)&&(V (X 0x48030678c50138780d09369921f5c24488ce15475a2e05433c984f58440a8905c5) qv jh dx du)))&&((V (X 0x7227636e161e4d41c86607da34e042) og mz ds ds)&&(V (X 0x15644a5e22dc8d074401730b4a319d79160519548962179b00f3030523464de1d87cc6407d464836005a1ce4c2) 143395 12848192 dx ds)))&&((V (X qk) ob jk dx dn)&&(ep.all (fun a=>dx.contains a))))&&(((((V (X 0x2c77598d345f5c114d8553e13c38143a038279231e300896422404457163) lz ma ef ep)&&(V (X 0x18701979331f48160d0db8553e13c309a8143a03822c61588d245e5c074c11c8964224048dd8d7163445) lz ma ev ep))&&((V (X 0x4c705905f5c915b2d57618c344f2c88da5d416074244e58611829271e88040c5ca75c2d68e21444505cb8dd163) su pn dp dp)&&(dp.all (fun a=>a==fh||ev.contains a))))&&(([63,fh].all (fun r=>(fh::[63]).contains r))&&(dp.all (fun a=>a==63||ef.contains a))))&&(([63].all (fun r=>(63::[]).contains r))&&(V (X 0x18749961379f00130d18961b4957a100330f18849a6147a000230e59c5dd) ko gj dq dp))))&&(((((V (X 0x4d41c87e065a34e042) gj ko dq dq)&&(V (X 0x7047406426816056c38de7e044c34e5d24d42c61c8) qx jk dy dn))&&((V (X te) qq ui Z Z)&&(V (X 0x6c761369f74170d1952212c328f7948c288e5c058c2ca75c5d68e2144150445) uk ot dy dp)))&&((V (X 0x7406416027036846c56c664774868960a70b70c64d6ce60f7506916926537147556d66178de8e08a18e2) yh ub dy dn)&&(V (X 0x55724b8636dd3d10c54d41c87e065a34e042) zg rf Z Z)))&&((V (X ri) yf zg Z Z)&&(V (X 0x2042821811c52c02436967146136577526d57226a075f62365e6e169c2c718b39030d311) 838864050 px dv dn))))&&(((((V (X ue) kz io Z Z)&&(V (X 0x4c754950858671829289e10040c5cb) yx pn dp dp))&&((V (X 0x5004c654c5985de20124d2992df3822483ce55441a4603c311b161404762445) og jl dv dp)&&(V (X ri) ny lf dn dn)))&&((V (X te) qv kp dn dn)&&(V (X 0x4d41c87e065a34e042) xr rf Z Z)))&&((V (X oz) lz ma Z Z)&&(V (X 0x10729959371f88140d00919b49562178330f1482da5d47608c244e88611859229e70040c8cb15d) ny ip Z Z))))&&((((((((V (X 0x8967228d77638556e17d21c665e4d834c0406541c84e07da34e042) su ny Z Z)&&(Z.all (fun a=>a==63||dn.contains a)))&&(([63,4032,fh,fm,fq,fj,ft].all (fun r=>(63::[4032,fh,fm,fq,fj,ft]).contains r))&&(Z.all (fun a=>a==4032||dv.contains a))))&&(([4032,fh,fm,fq,fj,ft].all (fun r=>(4032::[fh,fm,fq,fj,ft]).contains r))&&(Z.all (fun a=>a==fh||dy.contains a))))&&(([fh,fm,fq,fj,ft].all (fun r=>(fh::[fm,fq,fj,ft]).contains r))&&(Z.all (fun a=>a==fm||dq.contains a))))&&((((([fm,fq,fj,ft].all (fun r=>(fm::[fq,fj,ft]).contains r))&&(Z.all (fun a=>a==fq||dp.contains a)))&&(([fq,fj,ft].all (fun r=>(fq::[fj,ft]).contains r))&&(Z.all (fun a=>a==fj||ds.contains a))))&&(([fj,ft].all (fun r=>(fj::[ft]).contains r))&&(Z.all (fun a=>a==ft||dx.contains a))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(V (X 0x54058648c5d25184de8418874cd8d38190c210854e1540da86024328958f2d511b8a170a15075674574b5d1) gc lq dw dq))))&&(((((V (X 0x3004013823c334444528759371989f) gc gc dr dn)&&(V (X 0x808013822035046852068473c854a6cb38c78d4906118127d37948557d66576988d98dc89f) gc gc du dn))&&((Z.all (fun a=>a==fk||du.contains a))&&([63,fu,fp,fl,fk].all (fun r=>(fk::[63,fu,fp,fl]).contains r))))&&(([63,fu,fp,fl].all (fun r=>(63::[fu,fp,fl]).contains r))&&(Z.all (fun a=>a==fu||dr.contains a))))&&(([fu,fp,fl].all (fun r=>(fu::[fp,fl]).contains r))&&(Z.all (fun a=>a==fp||dw.contains a)))))&&((((([fp,fl].all (fun r=>(fp::[fl]).contains r))&&(Z.all (fun a=>a==fl||dt.contains a)))&&(([fl].all (fun r=>(fl::[]).contains r))&&(V (X 0x590db09a2c61585d28de74044c11c) py gc Z Z)))&&((V (X 0x8848027c18c57808432962141d32d719225541c39a35945d3183db) vp kq dt dn)&&(V (X 0x427e065a29018c1ce20d2d124f4d4) 13634868 xt dn dn)))&&((V (X 0x8848027c18c5780843) ms 13634868 dt dn)&&(V (X 0x7047426416856006c38968d47d38177928552c844e) 54539264000 sj dt dw)))))&&((((((((V (X 0x3804013023c33444456867076086c964a74b8128937948557d68d7) 20719939603 oj Z Z)&&(V (X 0x8010320628950c4cd48e58f5505d18127d37948958568d78187d979a89b85c8dd) np oj Z Z))&&((V (X 0x2c975b5d58e114344f2c875a5d48e014244e2ca75c5d68e2144450) vt np Z Z)&&(V (X 0x8020638c51269881e) oo nq Z Z)))&&((V (X lv) tg nq Z Z)&&(V (X 0xc40c58628636dc6dd3d03d155655724a24b) ra qy Z Z)))&&((V (X lr) uu ks Z Z)&&(V (X 0x440020010051d61942132972d22552222e019f1e329e26135c31a39941d4583db18a1882c718b39044e30d311) lk se Z Z)))&&(((((V (X 0x5c04c648c51259855e2c14cd21329925f44250e41a3e01432c95cf45511b1617445907628c5) uc ta Z Z)&&(V (X 0x801442062ca38c4508127d37948558d68977987d981a85b89c8dd81e8e2) vu oj Z Z))&&((V (X 0x88729971359f40110d80921b69552138308f78819a6144a030200e58689829271e10040c88a89c8964048cb8dd8d7445) si ni Z Z)&&(V (X 0x30118248378460538750980a68b48c3cd50e54f8506d15537d66576d98dc85f) sf qq Z Z)))&&((V (X 0x59048c50e4cd5d154f) vq sf Z Z)&&(V (X ue) vc jz Z Z)))&&((V (X ud) ol si Z Z)&&(V (X lu) 23991420288 ip Z Z))))&&(((((V (X 0xc55577226a065f6e361e76124b3d1) jv io Z Z)&&(V (X td) ox io Z Z))&&((V (X 0xc02463cc5526d885e) lc ie Z Z)&&(V (X kt) ld np Z Z)))&&((V (X pw) ky ke Z Z)&&(V (X 0x2962141d32d7192255) ou ky Z Z)))&&((V (X 0x19648a7a261c3100042d74951897a161b30f0031922141d3) lq py Z Z)&&(V (X 0x4864c750854958a5cb) ml oo ea ea))))&&(((((V (X 0xc58636dd3d155724b) ml pt dn dn)&&(V (X 0xc02463cc5526d885e) rb im Z Z))&&((V (X 0x20769951381f08138d20969b51582108338f) 85196805 ot du dp)&&(V (X 0x20769951381f08138d) jv iu du dp)))&&((en.all (fun a=>dn.contains a))&&(en.all (fun a=>du.contains a))))&&((V (X 0x3003c13823434044454865475084c958a5cb6126d36946557167576d985f) nq ng ec eb)&&(V (X 0x8020638c51269881e) oo nq ec ec)))))&&((((((((V (X 0x6c72598533df5410cd68921b8153a150308f60819a79432048200e70a89642240474b8d7463445) jv oo ew ec)&&(V (X 0x6c070668c65275e54158750d5df3c24084601091612e2) im im dy dq))&&((el.all (fun a=>du.contains a))&&(el.all (fun a=>dy.contains a))))&&((V (X 0x20769951381f38108d20969b51582108338f382300404445) tz ot du dp)&&(du.all (fun a=>a==fh||el.contains a))))&&(([63,fu,fp,fh].all (fun r=>(fh::[63,fu,fp]).contains r))&&(du.all (fun a=>a==fp||ew.contains a))))&&((((([63,fu,fp].all (fun r=>(fp::[63,fu]).contains r))&&(du.all (fun a=>a==63||en.contains a)))&&(([63,fu].all (fun r=>(63::[fu]).contains r))&&(du.all (fun a=>a==fu||ea.contains a))))&&((V (X 0x70590d311f08114d18901b1952a12032cf60809a01472074e3061582d241e74044c2ca15c4564627445d05cb463) ii gg dy du)&&(V (X 0x6c47407026416056838628de86069c6da3d044c3ce5565d255424a2c6248) yl mv Z Z)))&&((V (X 0x427e065a59048c4ce50d5d154f1c8) pf kp dn dn)&&(V (X nv) qs lf dn dn))))&&(((((V (X oz) il jg dn dn)&&(V (X 0x597d335f0db8553e109a8143a02c61588d245e7405cc11c896422457463) lz ma eh ep))&&((ek.all (fun a=>dt.contains a))&&(V (X uf) ks nm ej ek)))&&((V (X 0x68781909321f50138d80921b5156a108338f09460679801270a89c11674b8dd157) ks nm ee ek)&&(V (X 0x30048678c7927983c154784d0d32596df4425c88ce1542da7608438496cf6d58c414a7504565dc2e274544b8d7) qs ie dq dq)))&&(([63,4032,fp,fh].all (fun r=>(4032::[63,fp,fh]).contains r))&&(dq.all (fun a=>a==fh||ej.contains a)))))&&((((([63,fp,fh].all (fun r=>(fh::[63,fp]).contains r))&&([63,fp].all (fun r=>(fp::[63]).contains r)))&&((V (X lr) jg il dq dq)&&(V (X qm) jg jg dy dq)))&&((V (X 0x18725919329f2c120d0090db2d512114308f30809a31442044260615801271e74044c74a2dc1561625c44505dd163) ii gg dr du)&&(V (X 0x5d654a5e249c5104c44573cb52331d3913453d53e119b20f1c331231e68c6403541c84e065a08e04235305f) ly kp dr dx)))&&((V (X 0x6c72598533df5410cd3d50e160819a79432048200e31201e70a89642240474b8d7463445) iu oo em ec)&&(V (X lr) ng iu dp dp)))))=true:=by decide +kernel
lemma c4:((((((((((([63,fu,fp].all (fun r=>(63::[fu,fp]).contains r))&&([fu,fp].all (fun r=>(fu::[fp]).contains r)))&&(([fp].all (fun r=>(fp::[]).contains r))&&(V (X 0x38030644c3d235841e08138714d0d309911f68214874e6d47201434492cf45575b2a17442ca5d045615c4625cb8d1) ii gg dn dp)))&&((V (X 0x1802412c21c328420560c6cd74e64f7106915535d485f8e0) ii ii dv dn)&&(V (X ud) jk jk dy dn)))&&((ej.all (fun a=>dy.contains a))&&(V (X 0x6c45428410c52403c37167148936d72924156626608631de36161c29a1d925d19831b18840b38939030e3d1) 221512525 pc ee ej)))&&(((((ey.all (fun a=>dx.contains a))&&(V (X 0x3044004423813453c342231e36045f3a33e161c75a7593104965d45d318a2c82c7) yg jk dr dn))&&((eb.all (fun a=>dr.contains a))&&(V (X 0xc40c20c10c055655455355286286085f85e6dc6da6d96d83ca40838744b3463093103ce30d3cc) 738200364 qr eo eb)))&&((V (X 0x100549349779f7a361961d18718b30d311) nn ss ed ed)&&(V (X 0x4272261e66069f7636e134e4d41c8) md nn ed ed)))&&((V (X mh) rc md ed ed)&&(V (X 0x1842422812051c02c36166d471369765275566276061f6e371e6a11ca2c818724b3103ce30d3d1) rc 13634868 dv dn))))&&(((((dv.all (fun a=>a==fy||ed.contains a))&&([fm,fk,fy,ft].all (fun r=>(fy::[fm,fk,ft]).contains r)))&&((dv.all (fun a=>a==fk||eo.contains a))&&([fm,fk,ft].all (fun r=>(fk::[fm,ft]).contains r))))&&((dv.all (fun a=>a==ft||ey.contains a))&&([fm,ft].all (fun r=>(ft::[fm]).contains r))))&&((dv.all (fun a=>a==fm||ee.contains a))&&([fm].all (fun r=>(fm::[]).contains r)))))&&(((((V (X 0x4c40427c13456401c35d63548d34577522d54628e045f42371e2a175c65a75931d19b2ca1c82c73cb35044e) jg ig dz dv)&&(V (X qm) jg jg dv dz))&&((V (X 0x30048678c79238150780d09369921f4425c88ce15475a2e03c354984f85540458a8908962c544b5d18d7) pf jh dx du)&&(V (X jx) it gg ds dp)))&&((V (X 0x55624a8626dc3d00c4) ii it dz ds)&&(V (X 0x4c70595490db50809a5c61582d28de74044c2ca75c5d68e21444505cb15d) ii gg du du)))&&((V (X 0x406411c24c37c43454c66c724854984a3cb64c60d4ce48f7906516d26935548166977596da8dc7de8df860) ly pf dp dn)&&(V (X nv) yk zg Z Z))))&&((((((((V (X 0x2475596d385f3c10cd18849a6147a030200e59c4045dd445) rp ra Z Z)&&(V (X 0x7406416826c36047052c62ca44c4505d25d671875c8de8e2) lx gg Z Z))&&((V (X 0x2962d72551922141d3) ii lx Z Z)&&(V (X 0x1431442c92ca44f4505d55d675b75c8e18e2) 145635 nq Z Z)))&&((V (X 0x3c03013824033444456c660768870964a74b40c3cd7126d369465561675765871971b85e85f8a1) uv kn Z Z)&&(V (X 0x6d624a56285c3d00c47577638556e169220651e81838c0808146a065365f) yj rf Z Z)))&&((V (X 0x4044403823013453c38de8df41c35839a45931d3db5d25d32c62c7) 155686 jk dr dn)&&(V (X qo) mf 50343939 dr dq)))&&((((([63,4032,fu,fh,fm,fq,fk,fy,ft].all (fun r=>(fq::[63,4032,fu,fh,fm,fk,fy,ft]).contains r))&&([63,4032,fu,fh,fm,fk,fy,ft].all (fun r=>(fm::[63,4032,fu,fh,fk,fy,ft]).contains r)))&&(([63,4032,fu,fh,fk,fy,ft].all (fun r=>(fk::[63,4032,fu,fh,fy,ft]).contains r))&&(Z.all (fun a=>a==fy||dz.contains a))))&&(([63,4032,fu,fh,fy,ft].all (fun r=>(fy::[63,4032,fu,fh,ft]).contains r))&&([63,4032,fu,fh,ft].all (fun r=>(ft::[63,4032,fu,fh]).contains r))))&&(([63,4032,fu,fh].all (fun r=>(63::[4032,fu,fh]).contains r))&&([4032,fu,fh].all (fun r=>(4032::[fu,fh]).contains r)))))&&((((([fu,fh].all (fun r=>(fu::[fh]).contains r))&&([fh].all (fun r=>(fh::[]).contains r)))&&((V (X 0x3533d5394312416457) sv np Z Z)&&(V (X 0x6d624a86255c3d00c47576521c67de4d834c0404d41c87e065a34e042653) vj vg Z Z)))&&((V (X 0x800811442062072ca68c60d64e6cf7507118127937d48558d68976586997de81f) vr oj Z Z)&&(V (X 0x2048006815053831e27de6a065f4e336119c65849d31b2901cc20e18d59128f2d64d22d524a) 16110060495 ry Z Z)))&&((V (X 0x6808012033845056c68473ca54b64c7cd80e84f7d04d17528d38d671889981a85b7dc8dd7de) rz 16110060495 Z Z)&&(V (X 0x6c72590d355f8413cd8550e16880940a060601201e70a11612274b157163) md pn dz dp))))&&(((((V (X 0xc03c654c2526d885e3474cd38850e54954f40a59044b5d1) ip ie dz dq)&&(V (X 0x8472590d36df5413cd80921b0956a150338f09478679801288a89c1168cb8dd157) nn pn dz dp))&&(([fy].all (fun r=>(fy::[]).contains r))&&(V (X lv) 59978776055 lm Z Z)))&&((V (X uz) pk jy Z Z)&&(V (X lv) s9 uu Z Z)))&&((g8 jd 13 14 et)&&(et.all (fun a=>dt.contains a))))))&&((((((((V (X 0x4003463923d845e2812132592df10228840e1140da1607037157615845e25c5) wu ua dr dq)&&(V (X 0x10058640c29271889e10128740d59371989f50854958a5cb) 477218560 mb ea ea))&&((V (X 0x2002cc2921d825e08120714d1130990df68274e7146e07432c944f41515b4617045d05e28d1) 869219520 um fg ea)&&(g8 869219520 10 14 fg)))&&((V (X 0x8120748c50d4ce54f5905d169981f) yi ly dw dr)&&(V (X qn) ie ie dw dq)))&&((V (X 0x5844c05c24815055435a249e5204df5e356141c35845a31939d3db4d25d41c62c8) kz pt dw dn)&&(V (X 0x4805865cc5525184de4c18878cd85381954210814e0d455a8605832892cf29511b8a15c440a4502d615c8e22c5751) kf ie dw dq)))&&(((((V (X 0x4805865cc5525184de4c18878cd85381950270874e6d454310914f5842d05c5) lc ie dw dq)&&(V (X oz) pd ly dw dr))&&((V (X 0x5845c24c15054805432a22e01df22319e26175a44e) jh kp dw dn)&&(V (X 0x35335f28971b4155a110388f28871a89442010258e31231e457463) mv iu dp dp)))&&((V (X 0x1c06423434c47c52463476c83c954a84b3cc60e4907915527148976d881d85e) 6922266 lf dp dn)&&(V (X 0x10608c0520d815e58750d5595df10228828e59425a2e070970f76114488a2d05d675c8e28d1) ke mt dw dp)))&&((V (X 0x74060668c6526d871e5c164750d55959f2c26c86ce55425a2a01437492cf5d515b1218c470a7108dc44574b) ky mt dw dp)&&(V (X 0x7046826416c574060355755286385e61d6d824b2463d13cc) qb io Z Z))))&&(((((g8 gl 11 14 (B 2039))&&((B 2039).all (fun a=>dw.contains a)))&&((V (X 0x3d640a32235c4503845573cb4a34dd5515052551a11db2031923067d88001d43487e065a4ce642353347059) qr li dr ds)&&(ep.all (fun a=>dr.contains a))))&&((g8 yc 10 14 ep)&&(V (X 0x8042015056803838d62d375245529f71e42129c21a1d92dd1d835b40a38824744b3463c93cc) nz px du dn)))&&((V (X 0x2802411822031c42c57066c760868964a74b6cc60d64e70f6907516927136d465561675789e85f8a08a1) 477103872 md el ed)&&(V (X 0x5406c63cc2520d885e4c16476535026886942436d558470a7165c574b757) oo im dz dq))))&&(((((eg.all (fun a=>dz.contains a))&&(V (X 0x1802812c22031c42452482c960c70d74e68f6506d16126536d47557166977988998da81b7dc85d8e08e1) 886050100 sr el eg))&&((V (X 0x407c16424c31c43454c68476c854954a3cb84c88d70e58f5505517d27936147d579685765881981b81c81d89e8df) pl oi el el)&&(V (X 0x3407c664c0521d84de3c18476cd0d325955f4428c874e1542da5e07435c92cf4558db1615c474a1508d645c2e2) ou pl ey el)))&&((g8 ou 10 14 ey)&&(V (X 0x8050638c21269881e4c754958a5cb) ml nq ec ec)))&&((V (X 0x48c08120750d39369981f54f5905d1) ww nq ec ec)&&(V (X kt) 2884299 iu dz dp)))))&&((((((((ec.all (fun a=>dz.contains a))&&(V (X 0x2c975b5d58e114344f2ca75c5d68e2144450) mi zi ff ec))&&((g8 mi 10 14 ff)&&(V (X 0x7046826416c57406035575527226a065f6236de76124b2463d13cc) nz io Z Z)))&&((V (X 0x7046426816c57406034d45575527226a065f6236de76165a1c824b24634e3d13cc) uj io Z Z)&&(V (X 0x3044003824413453c342231e3a035f4633e161c75931044d4965d318a2c7) ph jk dr dn)))&&((V (X 0x7d61ca6624dc0503446571cb4e37dd3510458152096a151b08f3834d21c67de65804c3407d41c86604da34e042) nj yv ec eb)&&(V (X 0x427e065a34e4d41c8) qx jk dn dn)))&&(((((dn.all (fun a=>a==fy||ec.contains a))&&(V (X oz) pd ly dp dp))&&(([63,fp,fh,fl,fq].all (fun r=>(fq::[63,fp,fh,fl]).contains r))&&([63,fp,fh,fl].all (fun r=>(fp::[63,fh,fl]).contains r))))&&(([63,fh,fl].all (fun r=>(fh::[63,fl]).contains r))&&([63,fl].all (fun r=>(fl::[63]).contains r))))&&((V (X mh) ko gj Z Z)&&(V (X ku) gy og dy dv))))&&(((((V (X 0xc05463cc2526d885e4c750858a5cb) my im dz dq)&&(ed.all (fun a=>dz.contains a)))&&((V (X 0x7804813027831846057c64c73484894ca64b80c50d80f5106918925937d57178587d981a79b89c79d8de89f) 15036112910 pm ef ed)&&(V (X 0x5805414825034c45c52862472882894cc50d58e48f5505d18928537948157d68d781889985a7db79c8dd) nj 7987230 er ea)))&&((dn.all (fun a=>a==fm||er.contains a))&&([fm,fq,fk,fy].all (fun r=>(fm::[fq,fk,fy]).contains r))))&&((dn.all (fun a=>a==fq||ef.contains a))&&([fq,fk,fy].all (fun r=>(fq::[fk,fy]).contains r)))))&&(((((dn.all (fun a=>a==fk||en.contains a))&&([fk,fy].all (fun r=>(fk::[fy]).contains r)))&&((V (X 0x4813026031847856065473c86c96ca84b50d68f6908116556567d77987d981a75b85c8dd8e2) oe gx dq dn)&&(V (X 0x7406c668c65271e5c154750d59f4423c842014314944f5d575b1218c48ca2c5) 42540625920 oe dy dq)))&&((V (X 0x8020638c6926536146d571675781e) ju ju ei ea)&&(V (X 0x2478595536df0c13cd20981b5156a108338f81a79889c8dd) kr nd ej ek)))&&((V (X pu) 391999488 pm eh ed)&&(V (X nt) kr kr ee fb)))))=true:=by decide +kernel
lemma c0:((((((((((([4032,fu,fp,fh].all (fun r=>(4032::[fu,fp,fh]).contains r))&&([fu,fp,fh].all (fun r=>(fp::[fu,fh]).contains r)))&&(([fu,fh].all (fun r=>(fh::[fu]).contains r))&&(V (X ql) je gb dv dq)))&&((V (X 0x1005864c750854948a5cb40c71889e) je je dw dv)&&(V (X 0x7046406826017456c37de34c4d21c6) ip nn ed ed)))&&((V (X kh) ie ip eh ed)&&(V (X 0x79810128740d59389971f81a10328940f59571b8a189c8dd) yz ti dq dq)))&&((((([4032,fp,fh,fl].all (fun r=>(4032::[fp,fh,fl]).contains r))&&([fp,fh,fl].all (fun r=>(fp::[fh,fl]).contains r)))&&(([fh,fl].all (fun r=>(fh::[fl]).contains r))&&(V (X qn) kc mm dw dq)))&&((V (X 0x1026066477086c968a74b40e5948a0) ju ju es ea)&&(V (X 0x7226a065f76361e6e1) ju qc dr dr)))&&((V (X qp) gy jl dr dz)&&(dr.all (fun a=>a==fj||es.contains a)))))&&(((((dr.all (fun a=>a==fk||ea.contains a))&&([fm,fq,fk].all (fun r=>(fk::[fm,fq]).contains r)))&&((dr.all (fun a=>a==fq||eb.contains a))&&([fm,fq].all (fun r=>(fq::[fm]).contains r))))&&((dr.all (fun a=>a==fm||ei.contains a))&&(V (X 0x3803014423433c440544638740830934a3cb68c60d74e64f6d07118127938d47d58568978d881989a79b7dc85d) 39738300736 kk dr dn)))&&((V (X 0x3443824013054403c34d64977e27a341c39a35945d3183db1ca18b350311) 56720834560 kl dr dn)&&(V (X 0x3844424013453003c34563543934173123d56a276071f66361e6e121c2da2991dd19825b1ca1c82c735034e44d) 835132480 xe dr dn))))&&(((((V (X qk) vm qy Z Z)&&(V (X 0x4608c0d215811e0c14c750d5535d959f5083d445a42010358940f8558db8a188a2dc5cb8d7) 56922427445 nh dr du))&&((V (X 0x6046826417057406c31962141d32972d22557a27a375c61d2ca18b310311) 57797729600 56922427445 dr dr)&&(V (X 0x2402cc2922181de8418cd8938196c274e71414f1155d0) kc mm dv dq)))&&((V (X 0x2408416c25443c578760848a30b8cd74e5d0893714819) mm kc dx dr)&&(V (X nt) gb gb ds dq)))&&((V (X rh) mr jl du dp)&&(V (X lu) li my Z Z))))&&((((((((V (X 0x19648a7a261c31000449718b7a361d3110051954897a161b30f0032141d3) oh s8 dq ds)&&([fh,fm,fq,fk,fj].all (fun r=>(fm::[fh,fq,fk,fj]).contains r)))&&(([fh,fq,fk,fj].all (fun r=>(fh::[fq,fk,fj]).contains r))&&([fq,fk,fj].all (fun r=>(fq::[fk,fj]).contains r))))&&(([fk,fj].all (fun r=>(fj::[fk]).contains r))&&([fk].all (fun r=>(fk::[]).contains r))))&&((V (X ql) je gb Z Z)&&(V (X 0x7164221107574631516d53e10cf69220639e51808c8000a008e65335f04d) ms ny Z Z)))&&((((([4032,fu,fp,fh,fl,fm,fq,fk,fj,ft].all (fun r=>(fk::[4032,fu,fp,fh,fl,fm,fq,fj,ft]).contains r))&&([4032,fu,fp,fh,fl,fm,fq,fj,ft].all (fun r=>(fq::[4032,fu,fp,fh,fl,fm,fj,ft]).contains r)))&&(([4032,fu,fp,fh,fl,fm,fj,ft].all (fun r=>(fm::[4032,fu,fp,fh,fl,fj,ft]).contains r))&&([4032,fu,fp,fh,fl,fj,ft].all (fun r=>(fj::[4032,fu,fp,fh,fl,ft]).contains r))))&&(([4032,fu,fp,fh,fl,ft].all (fun r=>(ft::[4032,fu,fp,fh,fl]).contains r))&&([4032,fu,fp,fh,fl].all (fun r=>(4032::[fu,fp,fh,fl]).contains r))))&&(([fu,fp,fh,fl].all (fun r=>(fu::[fp,fh,fl]).contains r))&&(V (X mh) sx lf dn dn))))&&(((((fa.all (fun a=>dn.contains a))&&(V (X 0x2802411822031c42c51c620728828940c3cd40e40f7126d361469565675765869971a71b89e85f8a08a1) sx md en ed))&&((V (X 0x2802411821c32042c520628840c3cd40e7126d361465569675769871a89e85f8a0) lf md ef ed)&&([fk,fj].all (fun r=>(fk::[fj]).contains r))))&&((dn.all (fun a=>a==fj||fa.contains a))&&([fj].all (fun r=>(fj::[]).contains r))))&&((V (X 0x48779961319f30100d60919b7954a100330f78849a19462030200e58a89c8964045cb8dd8d7445) pm nj eb ec)&&(V (X 0xc02415426c38443c554620750868980a38b84c80d58e70f8908916925136557d68177187d981a75b8dc89d89e8e1) so ib dz dn))))&&(((((V (X 0x1c07c604c6524d835e2418470cd6d35593df3c20c884e6d455a26028488a8907162c58cb8d1757) ld oh dp dq)&&(V (X 0x3533d5394312416457) 11995754507 ld dp dp))&&((V (X 0x6006416826c37047456126536946d5716757) wi sr eg eg)&&(V (X 0x4806064c16475426c83ce0d425a86058470a5c574b) ut mb eg ea)))&&((V (X 0x7c77d97d305f80921b6950a150338f08881a0940a078679879201e88a89c8961228cb8dd8d7163) qh ut ea eg)&&(V (X kh) 7635496960 wi ei eg)))&&((V (X 0x3803013c23434044453c638734830940a44b80c78d84e7cf8908d16926136d46557167576d8699) mb kk dr dn)&&(V (X 0x3803013c23434044453c638734830940a44b68c60d6ce64f7107518127938547d58968d78588197da79b89c8dd85e81f) qh kk dr dn)))))&&((((((((dr.all (fun a=>a==fy||eg.contains a))&&(V (X 0x28088170258340578760848930b8cd74e5cf8536d4819) 51266718656 gz dx dr))&&((V (X 0x4c70595c915b2d58e174344f50809a58611829289e70040c2ca75c5d68e2144450) oq so dx dz)&&(V (X 0x5ca4e255c4905041e325d19120566160f68335e380060) oq oq dv dx)))&&((V (X 0x7404462cc5d21588de6413471422c844e5d475a8e06c33c970440a74544b) sw mt dp dp)&&(V (X 0x8442425416c53c07d61d46573522a072341e2da458386) sw ky Z Z)))&&((V (X 0x78749961319f30100d18961b4957a100330f78849a6141a030200e88a59c4048cb5dd445) pl ke Z Z)&&(V (X 0x70058640c29211889e6414c76825086c35497455cb) pb pl Z Z)))&&(((((V (X 0x808016822035043852068476c854a3cb38c8cd74e5d051289371469879981e) ru pb Z Z)&&(V (X 0x1221101631510e10cf01e00c0a008e05f04d) oi ru Z Z))&&((V (X 0x4407465cc2d21588de3416474cd6535c21482ce75445a8e02c344974f1555db8e17445ca1504562dc8e2) 9177315 im dx dq)&&(V (X 0x7402c644c5d21588de6416821432c944f5d575b8e1704745) uh oe dx dq)))&&((V (X jx) it gg dx du)&&(V (X 0xc75592536df8413cd84985b0d50e108851a0940a010659829271e88040c88a89c11612214b5dd157163) 6815770 uw dz dp)))&&((V (X rh) kx uo dx dz)&&(g8 jd 13 14 fd))))&&(((((fd.all (fun a=>dt.contains a))&&(V (X 0x11c15d0db01809a059) wz li ds ds))&&((V (X 0x10028640c59271889e10328940f59571b8a1) ph mf ds dq)&&(V (X 0x4002815821037048853464c828964a7cb38c4cd50e58f69081151269561679771b85d81e8a1) pg sy ds dn)))&&((V (X 0x6401c17c21c34c434560660778864948a30b6cc64d84e60f5506116927938147d581685771869989a79b81c7dd7de8e08a1) 357913941 xv ds dy)&&(V (X ku) qz qz ds dp)))&&((g8 od 11 14 (B 3055))&&((B 3055).all (fun a=>ds.contains a)))))&&(((((g8 od 11 14 fb)&&(fb.all (fun a=>ds.contains a)))&&((g8 od 11 14 es)&&(es.all (fun a=>ds.contains a))))&&((g8 od 11 14 (B 3069))&&((B 3069).all (fun a=>ds.contains a))))&&((g8 od 11 14 fa)&&(fa.all (fun a=>ds.contains a))))))&&((((((((g8 yu 12 14 ds)&&(V (X 0x55724b8636dd3d10c5) ib oq dz dx))&&((V (X 0xc40020c58567947d38978128d58e28636dc61a6dd24a18824b3d030e3d1) wh mj dz ds)&&(V (X 0x79680a8dc7d084401708b86315d0510c56156890db64f5060184cc09a1ce059) 31146116957 kx dt ds)))&&((V (X kt) np ld dz dp)&&(ex.all (fun a=>dz.contains a))))&&((ex.all (fun a=>dt.contains a))&&(ec.all (fun a=>dn.contains a))))&&(((((V (X 0x4c47c00426411c534352281e66069f2233a15dc2181da7592dd45b4902cc1ce20d1912cf5124d45d32972951c624b) mt pb eb ec)&&(V (X 0x38068120350480530660738830948a78b3cc6cd5508515527138976d87dd85e) s3 mt fe eb))&&((g8 s3 10 14 fe)&&(g8 gl 11 14 (B 3575))))&&(((B 3575).all (fun a=>dw.contains a))&&(eg.all (fun a=>dr.contains a))))&&((g8 gm 11 14 eg)&&(g8 jt 10 14 ed))))&&(((((g8 zi 10 14 ec)&&(V (X 0x8047c28818c57808435164d43a236041f46331e3e121c1da2992dd19825b1ca1c8) 357827925 gy dv dy))&&((V (X mh) yw jl dy dy)&&(V (X td) ww px dn dn)))&&((V (X 0x55724b8636dd3d10c5) 7604061 rf Z Z)&&([63,4032,fp,fh].all (fun r=>(63::[4032,fp,fh]).contains r))))&&(([4032,fp,fh].all (fun r=>(fh::[4032,fp]).contains r))&&([4032,fp].all (fun r=>(fp::[4032]).contains r)))))&&((((([4032].all (fun r=>(4032::[]).contains r))&&(V (X te) jq gr Z Z))&&((V (X 0x38020608c69251881e3c12470cd6d355985f404716445757) gg gg dz dp)&&(g8 jd 13 14 fc)))&&((fc.all (fun a=>dt.contains a))&&(g8 pl 10 14 el)))&&((V (X 0x6403421c37c44c56c63c884a54b74c4cd44e54f8d05d16925d481675a79c8e0) il jg dp dn)&&(V (X mh) gr jq du dp)))))=true:=by decide +kernel
lemma d7:((((((((((g8 gr 11 14 ew)&&(ew.all (fun a=>du.contains a)))&&(g8 um 10 14 ea))&&((g8 gr 11 14 eo)&&(eo.all (fun a=>du.contains a))))&&((((g8 gr 11 14 en)&&((g8 gr 11 14 du)&&(g8 jd 13 14 ez)))&&(g8 jq 11 14 ev))&&((ev.all (fun a=>dp.contains a))&&(g8 jq 11 14 em))))&&((((em.all (fun a=>dp.contains a))&&((g8 mt 10 14 eb)&&(g8 jq 11 14 eu)))&&(eu.all (fun a=>dp.contains a)))&&((g8 jq 11 14 ef)&&(g8 jq 11 14 dp))))&&((((g8 jd 13 14 ek)&&((V (X lv) ya gm Z Z)&&(V (X 0x3443023814454003c31d61942132d72922552222a019f2e31de26139c41a31945d3583db18a1c818731034e30d) lk kk dr dn)))&&(V (X 0x3004013823433c44452872893cd40f59359579889981a7db85c8dd85f8a1) yy kl dr dn))&&((V (X 0x3443823014454003c31d62141932d72922556626a061f76371e6e131c39a41945d3583db18a18735030d) zd kk dr dn)&&(V (X 0x3844424013453003c34563543934173123d56a276071f66361e6e121c2da2991dd19825b34a40844738b3063c945034e) 822287473 kk dr dn))))&&(((((((V (X 0x3444424013053803c34163143533974523d53623a041f46331e3e11dc2da29919d21825b40a44834730b3863c9) pp kk dr dn)&&(V (X 0x8c45c22c144074381621339269529f41e7212593d8346) mi mi dq dr))&&(V (X 0x3044003824413453c37a28df41c31839a35945d3db31044d4965d318a2c7) tf jk dr dn))&&((V (X 0x1444422c18c55c07434563942138173926957623e025f86369e6e16dc41a2994582ca34824b3463d030e3d1) uc pg dq dr)&&(V (X 0x2d65ca8e215c4507442550db19201821409a1d3059) pt li dx ds)))&&((((V (X 0x11c49718b7a301d3116050db09a059) qt qt dq dx)&&((V (X kg) 869216307 iw dq dn)&&(g8 nx 12 14 ej)))&&(ej.all (fun a=>dq.contains a)))&&((g8 nx 12 14 eh)&&(eh.all (fun a=>dq.contains a)))))&&((((g8 nx 12 14 ei)&&((ei.all (fun a=>dq.contains a))&&(g8 nx 12 14 ee)))&&(ee.all (fun a=>dq.contains a)))&&((g8 nx 12 14 er)&&(er.all (fun a=>dq.contains a)))))&&((((g8 nx 12 14 dq)&&((g8 jd 13 14 dt)&&(V (X 0xc705911301f08114d0db2951a12032cf09a71462074e2c615841231e74044c11c4225d0463) it gg dy du)))&&(V (X 0x7406416826c36047057066476886c974a60b44c4505d25d68de8e2) 50176122880 gx dy dn))&&((V (X 0x3804063d235845e6817076d375f1080d41605895e12e2) gg gg dy dp)&&(g8 gl 11 14 dw)))))&&(((((((V (X 0x38468080150520332261e6a061f4a31a141c41839a31959d29b3504d11cf4d64d22d51ca1c6) 40349206885 nj eo ec)&&(V (X 0x8c45c04427412c359e42071f2a141c51839a39945d21b59048c48e50d5d118f2965521942132d7255206247) 14643255 vn eb eo))&&(V (X 0x2042821c11852c02435164978227a369c61d390311) lk pp es ea))&&((V (X 0x1432c944f5d575b8e1) re pb Z Z)&&(V (X 0x2962141d32d719225529c21a1d92dd19825b) 40802191782 ix Z Z)))&&((((V (X kg) 59070443575 sh Z Z)&&((V (X 0x2001c62cc2522981de8017c78cd8538995028485ce55459a26058388974f6d571b2a170488a1505c58cb757) 38177343680 qg et eb)&&(V (X 0x64060674c6926d871e7c17078cd81385989f7026c82ce6d425a2a02835cf6d55a188458a1507168c574b757) 53448281152 qg et eb)))&&(V (X 0x4804c65cc51255859e5817c78cd81385989f8028882ce89425a2a054384974f85572188458a1505c58cb8d7) os qg et eb))&&((V (X 0x2402062cc2922181de5415075cd59329959f0c20c814e11425a5606c374f7152a128470a8d089674574b8d7) iz vd eb et)&&(V (X 0x3443824014453003c34d67e265c1ca) 22554169365 kl dr dn))))&&(((([fm,fq,fk,fj].all (fun r=>(fq::[fm,fk,fj]).contains r))&&((V (X 0x2002812421831c42c524624838c40d3ce5125935546987196da81e89f860) kn lf dv dn)&&(V (X 0x1802812422031c42c540d3ce7928938548157d68d77987d981a85b89c8dd89f860) kd lf dv dn)))&&(V (X 0x8120738d5137988197da85b89c8dd) mz og dv dv))&&((eu.all (fun a=>dv.contains a))&&(V (X 0x400811441c62072ca64c68d60e6cf7507117d28137948558d689769869981e81f) mj sc dp dq))))&&((((V (X ug) iz iz dw dt)&&((em.all (fun a=>dw.contains a))&&([63,4032,fu,fp,fl,fm,fk,fj].all (fun r=>(fp::[63,4032,fu,fl,fm,fk,fj]).contains r))))&&([63,4032,fu,fl,fm,fk,fj].all (fun r=>(4032::[63,fu,fl,fm,fk,fj]).contains r)))&&(([63,4032,fu,fp,fl,fm,fq,fk,fj].all (fun r=>(fp::[63,4032,fu,fl,fm,fq,fk,fj]).contains r))&&([63,4032,fu,fl,fm,fq,fk,fj].all (fun r=>(4032::[63,fu,fl,fm,fq,fk,fj]).contains r))))))&&((((((([63,fu,fl,fm,fq,fk,fj].all (fun r=>(fq::[63,fu,fl,fm,fk,fj]).contains r))&&(([63,fu,fl,fm,fk,fj].all (fun r=>(fl::[63,fu,fm,fk,fj]).contains r))&&([63,fu,fm,fk,fj].all (fun r=>(63::[fu,fm,fk,fj]).contains r))))&&([fu,fm,fk,fj].all (fun r=>(fu::[fm,fk,fj]).contains r)))&&(([fm,fk,fj].all (fun r=>(fm::[fk,fj]).contains r))&&(V (X td) vx kv Z Z)))&&((((V (X qo) oe oe dr dq)&&((V (X nt) 32723560320 gz dr dr)&&(V (X 0x5404c648c5125985de2414cd2132992df3c250e41a46054f11b1615907625d1) sy ta Z Z)))&&(V (X 0x2561a221c2d01c43d732339d3454a151b4c38187c0642) it it dv ds))&&((V (X 0x80084688c8d27d86816c770d7530c810e15428f2d5456) jt jt dv dz)&&(V (X 0x5c05064cc59855e2c120720d51329925f44238841a3e01434492cf5d511b1618c42ca4505d689c16274544b) kx uo dn dz))))&&((((V (X uf) nm ks Z Z)&&((V (X 0x25654a8626dc3d00c42d71922141d3) it lx Z Z)&&(V (X 0x40a12244b1633c90e130601e4d434806065a1ce7c2) xy ru Z Z)))&&(V (X 0x54a4a251c5d04c43cb32339d3451a121b1c38187c0642) rq yd dr dx))&&((V (X 0x74060668c6526d871e5c164750d55959f4426883da42014374944f5d515b1212c414a4505d675c1628c574b) rq wg dw dp)&&(V (X 0x70590d311f08114d4890db5a15035cf60809a72074e3061585d241e74044c44a75c5d64621442d015d463) lx gg dy du))))&&((((V (X pw) lx gg du du)&&((V (X 0x6006416826c3704745) s3 pb Z Z)&&([4032,fu,fp,fh,fk,fj,ft].all (fun r=>(fk::[4032,fu,fp,fh,fj,ft]).contains r))))&&([4032,fu,fp,fh,fj,ft].all (fun r=>(fj::[4032,fu,fp,fh,ft]).contains r)))&&(([4032,fu,fp,fh,ft].all (fun r=>(ft::[4032,fu,fp,fh]).contains r))&&([fu,fp,fh].all (fun r=>(fh::[fu,fp]).contains r))))))=true:=by decide +kernel
lemma j1:((((((((d0 xu 8653825 4194416 jo 0 0 5 Ul)&&(d0 s4 332800 4726976 jo 0 0 4 Ty))&&((d0 jz xm vh gk 2080 2144 6 Um)&&(d0 vw 536870913 35450257440 255 0 0 4 Tm)))&&((d0 xt 8585218 4726832 jo 0 0 6 Tn)&&(d0 nd 4295230464 wf tc 0 0 7 Tp)))&&((d0 kr 33817600 289931456 tc 0 0 7 Tr)&&(d0 je 4907600896 qa fo 32 32 9 Tu)))&&(((((d0 ip 4395631104 10871636352 jo 0 0 5 Tv)&&(d0 ks 35914243 151519432 ik 32 33 7 Tw))&&((d0 ry 4898950149 52898562416 fo gu wy 8 Tx)&&(d0 xd 4395651072 3238011328 gk 32 33 6 Tz)))&&((d0 ob 537006081 16777248 255 0 0 4 Ua)&&(d0 iz xo 20406870464 gi 2080 2275 8 Ub)))&&((d0 ol xf 53961293872 fo 32 33 8 Jk)&&(d0 rv 4303838208 54766608832 fr gw 0x861861 10 Jl))))&&(((((d0 sc 4932503559 37597741536 ga gw 0x8a18a2 8 Jm)&&(d0 im 100945920 18358272 jo 0 0 6 Jp))&&((d0 ub 36867 8200 255 0 0 4 Jq)&&(d0 ua 331779 4726800 jo 0 0 5 Jr)))&&((d0 kk 4395892743 3239575552 gk 32 33 7 Js)&&(d0 xz 547622400 423624768 gk 32 33 7 Jt)))&&((d0 mx 4295054343 20401103312 ga gn 0x24921862 9 Ju)&&(d0 nq 37379 8392 jo 32 33 6 Ka))))&&(((((d0 jl 35915264 s5 gk 0 0 7 Kc)&&(d0 la xp we gi 2080 2211 8 Kd))&&((d0 jz xm vh gk 32 32 7 Kg)&&(d0 lk 349189 5243216 gk 32 34 7 Kh)))&&((d0 mj 349191 5775824 ga jj 0x8e1862924 9 Ki)&&(d0 kp yp 17826144 gk gw 0x8638e1 8 Kl)))&&((d0 ma yq 16785440 tc 2080 2210 7 Ko)&&(d0 ma yq 16785440 tc 0 0 5 Ks))))=true:=by decide +kernel
lemma j2:((((((((d0 ui 612630533 290455600 ik 0 0 6 Kt)&&(d0 jh 4907597829 35451306016 gk gu 0x22861 7 Kv))&&((d0 jl 35915264 s5 gk gw 0x8618e3 8 Kw)&&(d0 kp yp 17826144 gk gw 0x8a38e1 8 Ky)))&&((d0 lq 4932655104 37597749696 ga 2080 2147 8 Lb)&&(d0 qy 100749319 285220880 rr 32 32 6 Ld)))&&((d0 se xf 36508794912 gk 32 32 6 Le)&&(d0 ta 100717063 151003592 fo gw 0x8218a2 8 Lf)))&&(((((d0 ni xn wn fo 2080 2210 7 Lg)&&(d0 va rl 55051812912 fr ll 0x8628a39218a28e0 9 Li))&&((d0 vk 4941303815 37599322144 fz 32 32 10 Lk)&&(d0 vl 4941154311 37599314400 fx 32 32 10 Ll)))&&((d0 vb 4941106176 53961302400 fx gv 0x218e3964961 10 Lm)&&(d0 ke 4397989895 11963727880 ga gv 0x218a28a28a2 8 Ln)))&&((d0 sh 4395978759 20692082704 fx gn 0x208628e3 9 Lo)&&(d0 oo 49670 8584 jo 0 0 6 Lp))))&&(((((d0 ng 33591299 151003144 jo 0 0 7 Ls)&&(d0 jg 570595843 151003368 fo gn 0x228248a3 9 Lw))&&((d0 nm 4297327109 9664725320 ik 32 35 8 Ly)&&(d0 pc 603982853 285213040 ik 2080 2211 8 Mi)))&&((d0 qr 570621954 268443696 jo 32 34 7 Ml)&&(d0 ss 4294967814 10737418632 jo 0 0 7 Mn)))&&((d0 sp 4395684359 11962163656 fx gu 0x208a3 9 Mz)&&(d0 jt xk wm fo gu wx 9 Gz))))&&(((((d0 lm xg vi fw iv zn 11 Hq)&&(d0 lm xg vi fw jb 0x8629249249209658a2 11 Hr))&&((d0 jd tk ve gp ia rt 13 Na)&&(d0 ju 67458048 290455872 ik 2080 2211 8 Nb)))&&((d0 mb 69521920 152043840 gk 32 35 8 Nc)&&(d0 um 69588480 424673600 fo gu 0x21861 10 Nd)))&&((d0 mt 36016131 424157208 ga gn xw 9 Nf)&&(d0 ye 570626051 zf gk gn 0x24864922 9 Nh))))=true:=by decide +kernel
lemma j3:((((((((d0 yc 637751303 zf 0x3ffffffffffff 32 32 10 Ni)&&(d0 sr 4295016966 10737426824 ik 2080 2147 8 Nj))&&((d0 oi 614469124 407896376 ga gu 0x218a3 10 Nk)&&(d0 zi 2413063 1581512 fo gw 0x8e28a2 10 Nl)))&&((d0 yv 102875136 408428544 ik 2080 2275 8 Pl)&&(d0 rp 2412551 1581064 rr 32 32 8 Nn)))&&((d0 pm 100717056 151003584 ik 32 33 8 Nq)&&(d0 7987230 2211846 5775384 ik 32 32 7 Ns)))&&(((((d0 mq xh qa fr 32 32 10 Ob)&&(d0 mm 4941155328 55051813312 fz 32 32 10 Oh))&&((d0 qc xo wf ik 32 33 7 Om)&&(d0 kc 4395979776 20692083136 fz 32 32 10 Oo)))&&((d0 xe 4395651079 3238010880 rr 0 0 5 Op)&&(d0 nh xj wl fo gu 0x20862 8 Oq)))&&((d0 mq xh qa fr gv 0x218e48a28a2 10 Os)&&(d0 ni xn wn fo 32 32 9 Pp))))&&(((((d0 uo 35915267 424149208 fo gn 0x22923862 9 Ey)&&(d0 7188507 2461699 4726808 gk 0 0 7 Fa))&&((d0 sy 2463235 4727000 fo gw 0x8a18a2 9 Fb)&&(d0 xv 581176832 s5 rg gu 0x24920 9 Fc)))&&((d0 qz 33887235 289939664 rg gn 0x208a48e4 9 Fd)&&(d0 od 101012487 290988496 fx pa 0x218618618e29a68e4 11 Fe)))&&((d0 yu 103142919 425206232 fw 32 32 12 Ff)&&(d0 kx 4303621125 52618592624 fo 32 32 9 Fg))))&&(((((d0 vz 2360833 26847739992 gk 0 0 7 Fh)&&(d0 vy 2360835 28995748056 gi gu 0x21921 9 Fi))&&((d0 pb 2213382 5775768 ga gw 0x8e38a2 10 Fk)&&(d0 jt xk wm fo gn xw 10 Fm)))&&((d0 jq 581176835 424149240 fx jc 0x258618a2923863 11 Fu)&&(d0 lg yo ze fz gv 0x228a28a28a0 10 Ho)))&&((d0 lg yo ze fz 2080 2272 10 Hp)&&(d0 mi 8804359 1581536 fo 32 35 8 Fv))))=true:=by decide +kernel
lemma p4:(((((((d0 pg 100750343 285221328 fo gv 0x22864923921 9 Fw)&&(d0 qt 646336519 18358304 jw gn 0x24922924 9 Fx))&&(d0 ym 646338567 18358752 fz gn 0x20921922 10 Fy))&&(d0 nx 646405127 290988528 gh wq wp 12 Ga))&&((((d0 vn 4899100677 35450257760 0x3fffffffffffff 32 32 9 Gd)&&(d0 pp 8604676 5243184 gk 0 0 8 Gf))&&(d0 re 8604678 5775792 ga 32 32 9 Gg))&&(d0 kv xl vf fw 32 32 11 Gk)))&&((((d0 qg 4295021056 11811168704 gk 32 34 7 Gl)&&(d0 vd 579079168 55050764480 gi gu 0x21861 9 Gm))&&(d0 la xp we gi gu wy 9 Gp))&&(d0 kv xl vf fw pa 0x208649659658a38e3 11 Gw)))&&((((d0 wc 4395717639 20686315984 fx 32 32 10 Gx)&&(d0 yd 646138886 274211248 fr 2080 2080 10 Hc))&&(d0 nh xj wl fo 32 32 8 He))&&(d0 wg 4398043143 11963736072 fr jj 0x822864924 10 Hf)))=true:=by decide +kernel
lemma b8:(((((((m1 gy xq ur gk)&&(m1 gc tn sn ga))&&(m1 fv iq ij fr))&&((m1 gj mo mw ga)&&(m1 iw rl vs fo)))&&((((m1 gg mg me gi)&&((m1 il ul ux fo)&&(m1 gm lh lj fz)))&&(m1 ig qu rd fo))&&((m1 gl ln lp fx)&&(m1 gf km js fw))))&&((((m1 gx ro qj fo)&&(m1 gb jn jm fo))&&(m1 ic rn qe jw))&&((m1 ib tm sg gi)&&(m1 ji xi wk fo))))&&((((m1 gz rm qi fr)&&((m1 b7 ir jr fs)&&(m1 gr s2 mu fx)))&&(m1 ja wr wt fr))&&((m1 jp yn mu jf)&&(m1 gq oa oc gh))))=true:=by decide +kernel
lemma f0:((((((((((b6 gy 2080 2273 8 To)&&(b6 gy 32 32 8 Tq))&&(b6 gy 32 32 8 Ts))&&(b6 gy 2080 2273 8 Tt))&&((((b6 gc gu 0x238e3 8 Jn)&&(b6 fv gn 0x21863921 10 Jo))&&(b6 fv 32 32 10 Jv))&&(b6 fv 32 34 10 Jw)))&&((((b6 fv 32 34 10 Jx)&&(b6 gc gw 0x864923 9 Jy))&&(b6 fv 32 32 10 Jz))&&(b6 gc 2080 2083 8 Kb)))&&((((b6 fv gv 0x248639218a3 10 Ke)&&(b6 fv 2080 2338 10 Kf))&&(b6 fv 2080 2081 10 Kj))&&(b6 fv gv 0x21863924965 10 Kk)))&&(((((((b6 gj 32 32 9 Km)&&(b6 gj 32 32 9 Kn))&&(b6 gj 32 33 9 Kp))&&(b6 gj 32 33 9 Kq))&&((((b6 gj gw 0x8e2924 9 Kr)&&(b6 gj gn 0x219248a4 9 Ku))&&(b6 gj gu 0x23822 9 Kx))&&(b6 gj gu wy 9 Kz)))&&((((b6 gj nr 0x8638e38e2863 9 La)&&(b6 gc 2080 2275 8 Lc))&&(b6 iw gv 0x218a18a28a2 8 Lh))&&(b6 iw nr 0x9218a38e38e4 9 Lj)))&&((((b6 gg gu 0x238a2 9 Lq)&&(b6 gg gu 0x22922 9 Lr))&&(b6 gg 32 33 9 Lt))&&(b6 gg gu wx 9 Lu))))&&(((((((b6 gg gw 0x9238a4 9 Lv)&&(b6 il 32 33 9 Lx))&&(b6 il 32 32 9 Lz))&&(b6 il 32 32 9 Ma))&&((((b6 il gu 0x238a1 9 Mb)&&(b6 gm 2080 2080 10 Mc))&&(b6 gm 2080 2144 10 Md))&&(b6 gg 32 33 9 Me)))&&((((b6 gg 32 33 9 Mf)&&(b6 gg gu wx 9 Mg))&&(b6 gg gw 0x8e38a2 9 Mh))&&(b6 ig 32 32 9 Mj)))&&((((b6 ig 32 32 9 Mk)&&(b6 ig 32 33 9 Mm))&&(b6 ig 32 33 9 Mo))&&(b6 ig 32 34 9 Mp))))&&(((((((b6 gm 2080 2080 10 Mq)&&(b6 gm 2080 2144 10 Mr))&&(b6 gm 32 33 10 Ms))&&(b6 gm 32 32 10 Mt))&&((((b6 gm 32 32 10 Mu)&&(b6 gm 32 32 10 Mv))&&(b6 gm 32 33 10 Mw))&&(b6 gg jj 0x8618a28a2 8 Mx)))&&((((b6 gm jc 0x258a2924924862 10 My)&&(b6 gl iv zl 11 Ng))&&(b6 gl 32 33 10 Hu))&&(b6 iw jc 0x248e38e4924921 9 Fz)))&&((((b6 gl 32 32 10 Hv)&&(b6 gl jc 0x20863925864924 10 Ht))&&(b6 gl iv zk 10 Hy))&&(b6 gl 2080 2145 10 Hz))))=true:=by decide +kernel
lemma f1:((((((((((b6 gl 32 33 10 Ia)&&(b6 gl oy wo 10 Ib))&&(b6 gf 32 32 11 Nm))&&(b6 gx 32 32 9 No))&&((((b6 gx gu 0x23861 9 Np)&&(b6 gx 32 32 9 Nr))&&(b6 gx gw 0x8a1921 9 Nt))&&(b6 gx gw 0x8e2921 9 Nu)))&&((((b6 gf 2080 2146 11 Nv)&&(b6 gb 32 32 9 Nw))&&(b6 gb 32 33 9 Nx))&&(b6 gb 32 32 9 Ny)))&&((((b6 gb 32 33 9 Nz)&&(b6 gb gu 0x228e3 9 Oa))&&(b6 ic 32 33 9 Oc))&&(b6 ic 32 33 9 Od)))&&(((((((b6 ic 32 33 9 Oe)&&(b6 ic 32 33 9 Of))&&(b6 ic gu 0x22924 9 Og))&&(b6 gf 2080 2080 11 Oi))&&((((b6 gb 32 32 9 Oj)&&(b6 gb 32 32 9 Ok))&&(b6 gb 32 32 9 Ol))&&(b6 gb gn 0x219248e1 9 On)))&&((((b6 gf 2080 2080 11 Ot)&&(b6 gf 2080 2081 11 Ou))&&(b6 gf 32 32 11 Ov))&&(b6 gf 32 33 11 Ow)))&&((((b6 gf 32 33 11 Ox)&&(b6 gf 32 34 11 Oy))&&(b6 gf 32 34 11 Oz))&&(b6 gb 2080 2147 8 Pa))))&&(((((((b6 gb 32 32 8 Pb)&&(b6 gb 2080 2209 8 Pc))&&(b6 gb 32 34 8 Pd))&&(b6 gb 32 32 8 Pe))&&((((b6 gb gn 0x228a38a2 8 Pf)&&(b6 gf ll 0x8a29659659228a5 11 Pg))&&(b6 ib gu 0x238a2 9 Ph))&&(b6 ib 32 33 9 Pi)))&&((((b6 ib 32 33 9 Pj)&&(b6 ib gn 0x238e48a2 9 Pk))&&(b6 ji 32 32 9 Pm))&&(b6 ji 32 32 9 Pn)))&&((((b6 gz 32 32 10 Po)&&(b6 gz 32 32 10 Pq))&&(b6 gz 32 32 10 Pr))&&(b6 gz 32 33 10 Ps))))&&(((((((b6 ji 2080 2211 8 Pt)&&(b6 gz gn 0x228a1964 10 Pu))&&(b6 b7 jc 0x248e4927962923 14 Ez))&&(b6 b7 jj 0x924924923 14 Fj))&&((((b6 gm gn 0x228a4921 11 Fl)&&(b6 gr 2080 2081 10 Fn))&&(b6 gr 2080 2144 10 Fo))&&(b6 gr 2080 2081 10 Fp)))&&((((b6 ig gw 0x8a2823 9 Fq)&&(b6 gr 2080 2080 10 Fr))&&(b6 gr gn 0x248218a2 10 Fs))&&(b6 b7 gv 0x249248e3924 14 Ft)))&&((((b6 b7 gv 0x249238e5964 14 Gb)&&(b6 ja 32 32 10 Gc))&&(b6 ja 32 32 10 Ge))&&(b6 ja 32 32 10 Gh))))=true:=by decide +kernel
lemma l6:(((((((b6 ja 32 33 10 Gi)&&((b6 ja jj 0x8618a2925 10 Gj)&&(b6 fv 32 32 10 Gn)))&&(b6 fv gv 0x258a28a4962 10 Go))&&((b6 fv 32 32 10 Gq)&&(b6 fv gn 0x248e1861 10 Gr)))&&((((b6 fv jj 0x865865961 10 Gs)&&((b6 fv 32 32 10 Gt)&&(b6 fv gw 0x8e4861 10 Gu)))&&(b6 fv jb 0x9259659618e38e4924 10 Gv))&&((b6 jp gw 0x8228e0 11 Hw)&&(b6 jp gu 0x208e0 11 Hx))))&&((((b6 jp 2080 2080 11 Hs)&&((b6 b7 ll 0x9a58a39a3922925 14 Gy)&&(b6 b7 nr 0x964924924922 14 Ha)))&&(b6 b7 gn 0x24924924 14 Hb))&&((b6 gq 32 32 11 Hd)&&(b6 gq 32 32 11 Hg))))&&((((b6 gq 2080 2145 11 Hh)&&((b6 gq 2080 2145 11 Hi)&&(b6 gq 32 33 11 Hj)))&&((b6 gq 32 33 11 Hk)&&(b6 gq 32 33 11 Hl)))&&((b6 gq iv zm 11 Hm)&&(b6 b7 iy th 14 Hn))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((a5 xu 8653825 4194416 jo 0 0 5 [] Ul Z)&&((a5 s4 332800 4726976 jo 0 0 4 [] Ty Z)&&(a5 jz xm vh gk 2080 2144 6 [] Um Z)))&&((((a5 vw 536870913 35450257440 255 0 0 4 [] Tm dn)&&(a5 xt 8585218 4726832 jo 0 0 6 [] Tn dn))&&(a5 gy xq ur gk 2080 2273 8 [] To eb))&&(a5 nd 4295230464 wf tc 0 0 7 [] Tp ee)))&&((((a5 gy xq ur gk 32 32 8 [fu] Tq em)&&(a5 kr 33817600 289931456 tc 0 0 7 [] Tr fb))&&(a5 gy xq ur gk 32 32 8 [fu,fp] Ts eu))&&(a5 gy xq ur gk 2080 2273 8 [4032,fu,fp] Tt dp)))&&((((a5 je 4907600896 qa fo 32 32 9 [] Tu dt)&&(a5 ip 4395631104 10871636352 jo 0 0 5 [] Tv Z))&&(a5 xd 4395651072 3238011328 gk 32 33 6 [] Tz dv))&&(a5 ob 537006081 16777248 255 0 0 4 [] Ua dn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((a5 iz xo 20406870464 gi 2080 2275 8 [] Ub dt)&&((a5 ol xf 53961293872 fo 32 33 8 [] Jk dw)&&(a5 sc 4932503559 37597741536 ga gw 0x8a18a2 8 [] Jm dq)))&&((((a5 im 100945920 18358272 jo 0 0 6 [] Jp ea)&&(a5 ub 36867 8200 255 0 0 4 [] Jq dn))&&(a5 ua 331779 4726800 jo 0 0 5 [] Jr dq))&&(a5 kk 4395892743 3239575552 gk 32 33 7 [] Js dn)))&&((a5 fv iq ij fr 32 32 10 [] Jv ei)&&((a5 fv iq ij fr 32 34 10 [fu] Jw ee)&&(a5 fv iq ij fr 32 34 10 [4032,fu] Jx ek))))&&((((a5 fv iq ij fr 32 32 10 [4032,fu,fl] Jz eh)&&(a5 nq 37379 8392 jo 32 33 6 [] Ka dn))&&(a5 gc tn sn ga 2080 2083 8 [] Kb dn))&&(a5 jl 35915264 s5 gk 0 0 7 [] Kc dz)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((a5 la xp we gi 2080 2211 8 [] Kd dn)&&((a5 fv iq ij fr gv 0x248639218a3 10 [] Ke dn)&&(a5 jz xm vh gk 32 32 7 [] Kg dw)))&&((((a5 lk 349189 5243216 gk 32 34 7 [] Kh ds)&&(a5 fv iq ij fr 2080 2081 10 [] Kj ds))&&(a5 gj mo mw ga 32 32 9 [] Km dx))&&(a5 gj mo mw ga 32 32 9 [] Kn ds)))&&((a5 ma yq 16785440 tc 2080 2210 7 [] Ko ep)&&((a5 gj mo mw ga 32 33 9 [] Kp ef)&&(a5 gj mo mw ga 32 33 9 [63] Kq ev))))&&((((a5 ma yq 16785440 tc 0 0 5 [] Ks Z)&&(a5 ui 612630533 290455600 ik 0 0 6 [] Kt Z))&&(a5 jh 4907597829 35451306016 gk gu 0x22861 7 [] Kv dt))&&(a5 jl 35915264 s5 gk gw 0x8618e3 8 [] Kw dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w5:(((((a5 gj mo mw ga gu 0x23822 9 [] Kx dv)&&(a5 gj mo mw ga gu wy 9 [] Kz dn))&&((a5 qy 100749319 285220880 rr 32 32 6 [] Ld Z)&&((a5 se xf 36508794912 gk 32 32 6 [] Le Z)&&(a5 ta 100717063 151003592 fo gw 0x8218a2 8 [] Lf Z))))&&((a5 ni xn wn fo 2080 2210 7 [] Lg Z)&&(a5 vk 4941303815 37599322144 fz 32 32 10 [] Lk dt)))&&((a5 vl 4941154311 37599314400 fx 32 32 10 [] Ll dt)&&((a5 sh 4395978759 20692082704 fx gn 0x208628e3 9 [] Lo Z)&&(a5 oo 49670 8584 jo 0 0 6 [] Lp ea))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 gg mg me gi gu 0x238a2 9 [] Lq ea)&&(a5 ng 33591299 151003144 jo 0 0 7 [] Ls eb))&&(a5 gg mg me gi 32 33 9 [63,fu] Lt ew))&&(a5 gg mg me gi gu wx 9 [63,fu,fp] Lu el))&&((((a5 jg 570595843 151003368 fo gn 0x228248a3 9 [] Lw dn)&&(a5 il ul ux fo 32 33 9 [63] Lx eh))&&(a5 nm 4297327109 9664725320 ik 32 35 8 [] Ly ek))&&(a5 il ul ux fo 32 32 9 [63,fp] Lz ej)))&&((((a5 il ul ux fo 32 32 9 [63,fp,fh] Ma ee)&&(a5 il ul ux fo gu 0x238a1 9 [63,4032,fp,fh] Mb dq))&&(a5 gm lh lj fz 2080 2080 10 [] Mc dy))&&(a5 gm lh lj fz 2080 2144 10 [fh] Md dr)))&&((((a5 gg mg me gi 32 33 9 [] Me em)&&(a5 gg mg me gi 32 33 9 [fp] Mf eb))&&(a5 gg mg me gi gu wx 9 [fu,fp] Mg ef))&&(a5 pc 603982853 285213040 ik 2080 2211 8 [] Mi ej)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 ig qu rd fo 32 32 9 [] Mj ee)&&(a5 ig qu rd fo 32 32 9 [fm] Mk ey))&&(a5 qr 570621954 268443696 jo 32 34 7 [] Ml eb))&&(a5 ig qu rd fo 32 33 9 [fm,ft] Mm eo))&&((((a5 ss 4294967814 10737418632 jo 0 0 7 [] Mn ed)&&(a5 ig qu rd fo 32 33 9 [fm,fk,ft] Mo ed))&&(a5 gm lh lj fz 2080 2080 10 [fu,fh] Mq dv))&&(a5 gm lh lj fz 2080 2144 10 [4032,fu,fh] Mr dn)))&&((((a5 gm lh lj fz 32 33 10 [63,4032,fu,fh] Ms dx)&&(a5 gm lh lj fz 32 32 10 [63,4032,fu,fh,ft] Mt dz))&&(a5 gm lh lj fz 32 32 10 [63,4032,fu,fh,fy,ft] Mu du))&&(a5 gm lh lj fz 32 32 10 [63,4032,fu,fh,fk,fy,ft] Mv dq)))&&((((a5 gm lh lj fz 32 33 10 [63,4032,fu,fh,fm,fk,fy,ft] Mw dp)&&(a5 jt xk wm fo gu wx 9 [] Gz dz))&&(a5 lm xg vi fw iv zn 11 [] Hq dz))&&(a5 ju 67458048 290455872 ik 2080 2211 8 [] Nb ea)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 mt 36016131 424157208 ga gn xw 9 [] Nf dp)&&(a5 yc 637751303 zf 0x3ffffffffffff 32 32 10 [] Ni ep))&&(a5 zi 2413063 1581512 fo gw 0x8e28a2 10 [] Nl ec))&&(a5 yv 102875136 408428544 ik 2080 2275 8 [] Pl eb))&&((((a5 gl ln lp fx 32 33 10 [] Hu ec)&&(a5 gl ln lp fx 32 32 10 [fy] Hv dn))&&(a5 gl ln lp fx 2080 2145 10 [63,fh,fl] Hz dw))&&(a5 gl ln lp fx 32 33 10 [63,fp,fh,fl] Ia dp)))&&((((a5 gf km js fw 32 32 11 [] Nm dt)&&(a5 rp 2412551 1581064 rr 32 32 8 [] Nn ec))&&(a5 gx ro qj fo 32 32 9 [] No ec))&&(a5 gx ro qj fo gu 0x23861 9 [fy] Np en)))&&((((a5 pm 100717056 151003584 ik 32 33 8 [] Nq ed)&&(a5 gx ro qj fo 32 32 9 [fk,fy] Nr ef))&&(a5 7987230 2211846 5775384 ik 32 32 7 [] Ns ea))&&(a5 gf km js fw 2080 2146 11 [fl] Nv dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 gb jn jm fo 32 32 9 [] Nw ei)&&(a5 gb jn jm fo 32 33 9 [fu] Nx ej))&&(a5 gb jn jm fo 32 32 9 [fu,fh] Ny eh))&&(a5 gb jn jm fo 32 33 9 [fu,fp,fh] Nz ee))&&((((a5 mq xh qa fr 32 32 10 [] Ob dw)&&(a5 ic rn qe jw 32 33 9 [] Oc ek))&&(a5 ic rn qe jw 32 33 9 [fl] Od ej))&&(a5 ic rn qe jw 32 33 9 [fh,fl] Oe eh)))&&((((a5 ic rn qe jw 32 33 9 [fp,fh,fl] Of ee)&&(a5 mm 4941155328 55051813312 fz 32 32 10 [] Oh dq))&&(a5 gf km js fw 2080 2080 11 [fh,fl] Oi dw))&&(a5 gb jn jm fo 32 32 9 [] Oj dp)))&&((((a5 gb jn jm fo 32 32 9 [fm,fq] Ok ea)&&(a5 gb jn jm fo 32 32 9 [fm,fq,fk] Ol es))&&(a5 qc xo wf ik 32 33 7 [] Om dr))&&(a5 kc 4395979776 20692083136 fz 32 32 10 [] Oo dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 xe 4395651079 3238010880 rr 0 0 5 [] Op dn)&&(a5 nh xj wl fo gu 0x20862 8 [] Oq du))&&(a5 gf km js fw 2080 2080 11 [fp,fh,fl] Ot dr))&&(a5 gf km js fw 2080 2081 11 [fu,fp,fh,fl] Ou dv))&&((((a5 gf km js fw 32 32 11 [4032,fu,fp,fh,fl] Ov dx)&&(a5 gf km js fw 32 33 11 [4032,fu,fp,fh,fl,ft] Ow ds))&&(a5 gf km js fw 32 33 11 [4032,fu,fp,fh,fl,fj,ft] Ox dq))&&(a5 gf km js fw 32 34 11 [4032,fu,fp,fh,fl,fm,fj,ft] Oy dp)))&&((((a5 gf km js fw 32 34 11 [4032,fu,fp,fh,fl,fm,fq,fj,ft] Oz du)&&(a5 gb jn jm fo 2080 2147 8 [] Pa du))&&(a5 gb jn jm fo 32 32 8 [fk] Pb ds))&&(a5 gb jn jm fo 2080 2209 8 [fk,fj] Pc dp)))&&((((a5 gb jn jm fo 32 34 8 [fq,fk,fj] Pd dy)&&(a5 gb jn jm fo 32 32 8 [fh,fq,fk,fj] Pe dq))&&(a5 gb jn jm fo gn 0x228a38a2 8 [fh,fm,fq,fk,fj] Pf Z))&&(a5 ib tm sg gi gu 0x238a2 9 [] Ph fa)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 ib tm sg gi 32 33 9 [fj] Pi en)&&(a5 ib tm sg gi 32 33 9 [fk,fj] Pj ef))&&(a5 ji xi wk fo 32 32 9 [] Pm eb))&&(a5 ji xi wk fo 32 32 9 [] Pn eg))&&((((a5 gz rm qi fr 32 32 10 [] Po eg)&&(a5 ni xn wn fo 32 32 9 [] Pp ea))&&(a5 gz rm qi fr 32 32 10 [fy] Pq ea))&&(a5 gz rm qi fr 32 32 10 [fk,fy] Pr eb)))&&((((a5 gz rm qi fr 32 33 10 [fq,fk,fy] Ps ei)&&(a5 ji xi wk fo 2080 2211 8 [] Pt dr))&&(a5 7188507 2461699 4726808 gk 0 0 7 [] Fa dn))&&(a5 sy 2463235 4727000 fo gw 0x8a18a2 9 [] Fb dn)))&&((((a5 yu 103142919 425206232 fw 32 32 12 [] Ff ds)&&(a5 kx 4303621125 52618592624 fo 32 32 9 [] Fg ds))&&(a5 vz 2360833 26847739992 gk 0 0 7 [] Fh ex))&&(a5 pb 2213382 5775768 ga gw 0x8e38a2 10 [] Fk ec)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a5 gm lh lj fz gn 0x228a4921 11 [] Fl eg)&&(a5 jt xk wm fo gn xw 10 [] Fm ed))&&(a5 gr s2 mu fx 2080 2081 10 [] Fn dv))&&(a5 gr s2 mu fx 2080 2144 10 [4032] Fo dw))&&((((a5 gr s2 mu fx 2080 2081 10 [4032,fp] Fp dy)&&(a5 ig qu rd fo gw 0x8a2823 9 [] Fq dn))&&(a5 gr s2 mu fx 2080 2080 10 [4032,fp,fh] Fr dn))&&(a5 lg yo ze fz 2080 2272 10 [fu] Hp Z)))&&((((a5 ja wr wt fr 32 32 10 [] Gc ei)&&(a5 vn 4899100677 35450257760 0x3fffffffffffff 32 32 9 [] Gd eo))&&(a5 ja wr wt fr 32 32 10 [fm] Ge eb))&&(a5 re 8604678 5775792 ga 32 32 9 [] Gg ea)))&&((((a5 ja wr wt fr 32 32 10 [fm,fq] Gh ea)&&(a5 ja wr wt fr 32 33 10 [fm,fq,fk] Gi es))&&(a5 kv xl vf fw 32 32 11 [] Gk dr))&&(a5 qg 4295021056 11811168704 gk 32 34 7 [] Gl eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 vd 579079168 55050764480 gi gu 0x21861 9 [] Gm et)&&(a5 fv iq ij fr 32 32 10 [fm,fk,fj] Gn eb))&&(a5 fv iq ij fr 32 32 10 [63,fu,fl,fm,fk,fj] Gq eu))&&(a5 fv iq ij fr 32 32 10 [63,fu,fl,fm,fq,fk,fj] Gt dv))&&((((a5 wc 4395717639 20686315984 fx 32 32 10 [] Gx dr)&&(a5 jp yn mu jf gw 0x8228e0 11 [] Hw eg))&&(a5 jp yn mu jf gu 0x208e0 11 [fy] Hx dr))&&(a5 jp yn mu jf 2080 2080 11 [fu] Hs Z)))&&((((a5 yd 646138886 274211248 fr 2080 2080 10 [] Hc dx)&&(a5 gq oa oc gh 32 32 11 [] Hd dr))&&(a5 nh xj wl fo 32 32 8 [] He dp))&&(a5 gq oa oc gh 32 32 11 [fu] Hg dw)))&&((((a5 gq oa oc gh 2080 2145 11 [fu,fp] Hh dy)&&(a5 gq oa oc gh 2080 2145 11 [fu,fp,fh] Hi dv))&&(a5 gq oa oc gh 32 33 11 [4032,fu,fp,fh] Hj dx))&&(a5 gq oa oc gh 32 33 11 [4032,fu,fp,fh,ft] Hk ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma lG:(a5 gq oa oc gh 32 33 11 [4032,fu,fp,fh,fj,ft] Hl du)=true:=by decide +kernel
lemma s0:c5 xu 5:=o3 (O (J (J j1))) a4 (O (J q6))
lemma s1:c5 my 5:=d4 (Y (O (J (J (J b4)))) (a6 s0))
lemma g5:c5 im 5:=d4 (Y (N (J (J (J b4)))) (a6 s1))
lemma K7:c5 nq 5:=d4 (Y (O (E (J (J b4)))) (a6 g5))
lemma S4:c5 mv 5:=d4 (Y (N (E (J (J b4)))) (a6 K7))
lemma t4:c5 io 5:=d4 (Y (O (H (J (J b4)))) (a6 S4))
lemma K3:c5 s4 4:=o3 (N (J (J j1))) a4 (O (N (J q6)))
lemma F2:c5 nl 4:=d4 (Y (N (H (J (J b4)))) (a6 K3))
lemma P7:c5 qd 4:=d4 (Y (O (F (J (J b4)))) (a6 F2))
lemma S5:c5 jz 6:=o3 (O (E (J j1))) (I t4 (I P7 a4)) (N (N (J q6)))
lemma Un:c5 oh 6:=d4 (Y (N (F (J (J b4)))) (a6 S5))
lemma B2:c5 oj 6:=d4 (Y (O (J (E (J b4)))) (a6 Un))
lemma R9:c5 qf 6:=d4 (Y (N (J (E (J b4)))) (a6 B2))
lemma zK:U vw dn 4:=d5 (N (E (J j1))) a4 (J (E q6))
lemma Uc:U vv dn 4:=Y (O (E (E (J b4)))) zK
lemma Cf:U zh dn 4:=Y (N (E (E (J b4)))) Uc
lemma Ud:U xt dn 6:=d5 (O (H (J j1))) a4 (E (E q6))
lemma u8:U lf dn 6:=Y (O (H (E (J b4)))) Ud
lemma S0:U jy dp 6:=Y (N (H (E (J b4)))) u8
lemma E8:U pn dp 6:=Y (O (F (E (J b4)))) u8
lemma zL:a3 gy eb 8 []:=c7 (b9 (J (J b8)) (J (J (J f0)))) (I (d8 (N (F (E (J b4)))) S0) (I (a9 3963 K3) a4)) (H (E q6))
lemma Cg:U nd ee 7:=d5 (N (H (J j1))) a4 (F (E q6))
lemma zM:U kr em 7:=Y (O (J (H (J b4)))) Cg
lemma zN:a3 gy em 8 [fu]:=c7 (b9 (J (J b8)) (E (J (J f0)))) (I zM a4) (J (H q6))
lemma Ue:U kr fb 7:=d5 (O (F (J j1))) a4 (E (H q6))
lemma zO:U kr eu 7:=Y (N (J (H (J b4)))) Ue
lemma zP:a3 gy eu 8 [fu,fp]:=c7 (b9 (J (J b8)) (H (J (J f0)))) (I zO a4) (H (H q6))
lemma Ch:U ti dq 4:=Y (O (E (H (J b4)))) Cf
lemma Ci:U uw dp 4:=Y (N (E (H (J b4)))) Ch
lemma Cj:U uq dp 4:=Y (O (H (H (J b4)))) Ci
lemma zQ:a3 gy dp 8 [4032,fu,fp]:=c7 (b9 (J (J b8)) (F (J (J f0)))) (I S0 (I Cj a4)) (F (H q6))
lemma zR:a3 gy dp 8 [fu,fp]:=c9 4032 (N (H (H (J b4)))) zP (c8 (O (F (H (J b4)))) zQ)
lemma zS:a3 gy dp 8 [fu]:=c9 fp (N (F (H (J b4)))) zN (c8 (O (J (F (J b4)))) zR)
lemma zT:a3 gy dp 8 []:=c9 fu (N (J (F (J b4)))) zL (c8 (O (E (F (J b4)))) zS)
lemma S1:U gy dp 8:=k6 zT
lemma Ck:U jl dy 8:=Y (N (E (F (J b4)))) S1
lemma Cl:U mr dt 8:=Y (O (H (F (J b4)))) Ck
lemma zU:U je dt 9:=d5 (N (F (J j1))) (I Cl a4) (J (F q6))
lemma x6:c5 ip 5:=o3 (O (J (E j1))) a4 (E (F q6))
lemma t1:c5 kn 5:=d4 (Y (N (H (F (J b4)))) (a6 x6))
lemma Cm:c5 sl 5:=d4 (Y (O (F (F (J b4)))) (a6 t1))
lemma w6:c5 ix 5:=d4 (Y (N (F (F (J b4)))) (a6 x6))
lemma K2:c5 ov 5:=d4 (Y (O (J (J (E b4)))) (a6 w6))
lemma E9:c5 iu 5:=d4 (Y (N (J (J (E b4)))) (a6 t4))
lemma B3:c5 ie 5:=d4 (Y (O (E (J (E b4)))) (a6 x6))
set_option maxHeartbeats 0 in
lemma zI:a5 ks 35914243 151519432 ik 32 33 7 [] Tw Z=true:=by decide +kernel
lemma S2:c5 ks 7:=o3 (N (J (E j1))) (I E9 a4) zI
lemma Uf:c5 vo 7:=d4 (Y (N (E (J (E b4)))) (a6 S2))
lemma F0:c5 rf 7:=d4 (Y (O (H (J (E b4)))) (a6 Uf))
lemma Ug:c5 pc 7:=d4 (Y (N (H (J (E b4)))) (a6 F0))
lemma F1:c5 kf 5:=d4 (Y (O (F (J (E b4)))) (a6 x6))
set_option maxHeartbeats 0 in
lemma zJ:a5 ry 4898950149 52898562416 fo gu wy 8 [] Tx Z=true:=by decide +kernel
lemma Uh:c5 ry 8:=o3 (O (E (E j1))) (I Cm (I K2 (I Ug a4))) zJ
lemma Cn:c5 uy 4:=d4 (Y (N (F (J (E b4)))) (a6 F2))
lemma zV:U xd dv 6:=d5 (N (E (E j1))) (I (a9 4093 Cn) a4) (H (F q6))
lemma Co:U sd dq 6:=Y (O (J (E (E b4)))) zV
lemma zW:U 20406153235 dt 6:=Y (N (J (E (E b4)))) Co
lemma Cp:U sj dw 6:=Y (O (E (E (E b4)))) zW
lemma Ui:U os dt 6:=Y (N (E (E (E b4)))) Cp
lemma Uj:c5 vg 6:=d4 (Y (O (H (E (E b4)))) (a6 S5))
lemma zX:U ob dn 4:=d5 (O (H (E j1))) a4 (F (F q6))
lemma B4:U kq dn 4:=Y (N (H (E (E b4)))) zX
lemma Cq:U tj dt 4:=Y (O (F (E (E b4)))) B4
lemma Cr:U nf dt 4:=Y (N (F (E (E b4)))) B4
lemma K4:U iz dt 8:=d5 (N (H (E j1))) (I Cq (I Cr a4)) (O (J r3))
lemma B5:U ie dq 6:=Y (O (J (H (E b4)))) E8
lemma Uk:U ix dw 6:=Y (N (J (H (E b4)))) B5
lemma mZ:U ol dw 8:=d5 (O (F (E j1))) (I Uk a4) (O (N (J r3)))
lemma Z1:U rx dt 8:=Y (O (E (H (E b4)))) mZ
lemma nA:U 41886316992 dt 8:=Y (N (E (H (E b4)))) Z1
set_option maxHeartbeats 0 in
lemma lH:a5 rv 4303838208 54766608832 fr gw 0x861861 10 [] Jl dt=true:=by decide +kernel
lemma Pv:U rv dt 10:=d5 (N (F (E j1))) (I Cl (I K4 (I nA (I Z1 a4)))) lH
lemma Pw:U 12848192 ds 4:=Y (O (H (H (E b4)))) B4
lemma P2:U tb dp 4:=Y (N (H (H (E b4)))) Pw
lemma Z2:U mf dq 4:=Y (O (F (H (E b4)))) P2
lemma Z3:c5 pe 5:=d4 (Y (N (F (H (E b4)))) (a6 s1))
lemma I2:c5 qw 5:=d4 (Y (O (J (F (E b4)))) (a6 K7))
lemma Px:U sc dq 8:=d5 (O (J (H j1))) (I (a9 4031 K2) (I (a9 4031 Z3) (I Co (I (a9 4031 I2) a4)))) (N (N (J r3)))
lemma Py:U mx dp 8:=Y (N (J (F (E b4)))) Px
lemma E0:c5 kd 5:=d4 (Y (O (E (F (E b4)))) (a6 t1))
lemma I3:c5 po 4:=d4 (Y (N (E (F (E b4)))) (a6 F2))
lemma P3:U 77843 dp 4:=Y (O (H (F (E b4)))) P2
lemma Z4:U tf dp 4:=Y (N (H (F (E b4)))) P2
set_option maxHeartbeats 0 in
lemma lI:a5 gc tn sn ga gu 0x238e3 8 [] Jn dp=true:=by decide +kernel
lemma Z5:U gc dp 8:=d5 (b9 (E (J b8)) (J (E (J f0)))) (I (a9 3967 I3) (I P3 (I Z4 a4))) lI
lemma P4:U gc dt 8:=Y (O (F (F (E b4)))) Z5
set_option maxHeartbeats 0 in
lemma lJ:a5 fv iq ij fr gn 0x21863921 10 [] Jo ez=true:=by decide +kernel
lemma nB:a3 fv ez 10 []:=c7 (b9 (H (J b8)) (E (E (J f0)))) (I (d8 (N (F (F (E b4)))) Py) (I (a9 3935 E0) (I (a9 3935 R9) (I (d8 (O (J (J (H b4)))) K4) (I (d8 (O (J (J (H b4)))) P4) a4))))) lJ
lemma Pz:U im ea 6:=d5 (N (J (H j1))) a4 (J (E r3))
lemma nC:U wz ea 6:=Y (N (J (J (H b4)))) Pz
lemma z7:U ub dn 4:=d5 (O (E (H j1))) a4 (E (E r3))
lemma w3:U jk dn 4:=Y (O (E (J (H b4)))) z7
lemma P5:U ua dq 5:=d5 (N (E (H j1))) a4 (H (E r3))
lemma Qa:U wj du 5:=Y (N (E (J (H b4)))) P5
lemma P6:U rj dn 5:=Y (O (H (J (H b4)))) Qa
lemma x5:U kk dn 7:=d5 (O (H (H j1))) (I P6 a4) (F (E r3))
lemma Qb:U wd dr 7:=Y (N (H (J (H b4)))) x5
lemma nD:U 834931776 dx 5:=Y (O (F (J (H b4)))) P5
set_option maxHeartbeats 0 in
lemma lK:a5 xz 547622400 423624768 gk 32 33 7 [] Jt dx=true:=by decide +kernel
lemma nE:U xz dx 7:=d5 (N (H (H j1))) (I nD a4) lK
lemma w4:U kl dn 7:=Y (N (F (J (H b4)))) nE
lemma Qc:U 6123543 dq 7:=Y (O (J (E (H b4)))) w4
lemma Z6:U sq du 7:=Y (N (J (E (H b4)))) Qc
lemma nF:U 24696156183 du 7:=Y (O (E (E (H b4)))) Z6
lemma kD:U nf du 4:=Y (N (E (E (H b4)))) z7
lemma Y9:c5 sk 4:=d4 (Y (O (H (E (H b4)))) (a6 F2))
lemma lL:a5 mx 4295054343 20401103312 ga gn 0x24921862 9 [] Ju ea=true:=by decide +kernel
lemma nG:U mx ea 9:=d5 (O (F (H j1))) (I nC (I (d8 (N (H (E (H b4)))) Qb) (I (d8 (O (F (E (H b4)))) nF) (I (d8 (O (F (E (H b4)))) kD) (I (a9 3835 Y9) a4))))) lL
lemma Qd:U mj ei 9:=Y (N (F (E (H b4)))) nG
lemma nH:a3 fv ei 10 []:=c7 (b9 (H (J b8)) (H (E (J f0)))) (I Qd a4) (O (H r3))
lemma nI:a3 fv ee 10 [fu]:=c7 (b9 (H (J b8)) (F (E (J f0)))) (I Cg a4) (O (N (H r3)))
lemma Z7:U nd ek 7:=Y (O (J (H (H b4)))) Cg
lemma nJ:a3 fv ek 10 [4032,fu]:=c7 (b9 (H (J b8)) (J (H (J f0)))) (I Z7 a4) (N (N (H r3)))
lemma z8:U ot dp 4:=Y (N (J (H (H b4)))) z7
lemma nK:U 12884951808 dz 4:=Y (O (E (H (H b4)))) z8
set_option maxHeartbeats 0 in
lemma lM:a5 gc tn sn ga gw 0x864923 9 [] Jy ef=true:=by decide +kernel
lemma nL:U gc ef 9:=d5 (b9 (E (J b8)) (E (H (J f0)))) (I (d8 (N (E (H (H b4)))) P6) (I (d8 (O (H (H (H b4)))) Z4) (I (d8 (O (H (H (H b4)))) P3) (I (d8 (N (E (H (H b4)))) w4) a4)))) lM
lemma nM:U gc eh 9:=Y (N (H (H (H b4)))) nL
lemma nN:a3 fv eh 10 [4032,fu,fl]:=c7 (b9 (H (J b8)) (H (H (J f0)))) (I nM a4) (J (F r3))
lemma E1:U nq dn 6:=d5 (N (F (H j1))) (I z7 a4) (E (F r3))
lemma Qe:U tg dn 6:=Y (O (F (H (H b4)))) E1
lemma P8:U gc dn 8:=d5 (b9 (E (J b8)) (F (H (J f0)))) (I (a9 4094 P7) (I w4 a4)) (H (F r3))
lemma nO:U wz dn 6:=Y (N (F (H (H b4)))) E1
lemma E2:c5 jy 5:=d4 (Y (O (J (F (H b4)))) (a6 t1))
lemma I4:c5 ow 4:=d4 (Y (N (J (F (H b4)))) (a6 Cn))
lemma Qf:U jl dz 7:=d5 (O (J (F j1))) a4 (F (F r3))
lemma nP:U la dn 8:=d5 (N (J (F j1))) (I Cf (I P6 a4)) (O (J r4))
lemma Qg:U fv dn 10:=d5 (b9 (H (J b8)) (J (F (J f0)))) (I Qe (I w4 (I P8 (I (a9 4094 t1) (I nO (I nP (I (a9 4094 E0) a4))))))) (O (N (J r4)))
lemma nQ:a3 fv er 10 [4032,fu,fp,fl]:=m5 [4032,fu,fp,fl] (d8 (O (E (F (H b4)))) Qg)
lemma nR:U 50343939 dq 4:=Y (N (E (F (H b4)))) z8
lemma P9:U wv ds 4:=Y (O (H (F (H b4)))) z8
set_option maxHeartbeats 0 in
lemma lN:a5 fv iq ij fr 2080 2338 10 [63,4032,fu,fp,fl] Kf dq=true:=by decide +kernel
lemma nS:a3 fv dq 10 [63,4032,fu,fp,fl]:=c7 (b9 (H (J b8)) (E (F (J f0)))) (I Qc (I P5 a4)) lN
lemma nT:a3 fv dq 10 [4032,fu,fp,fl]:=c9 63 (N (H (F (H b4)))) nQ (c8 (O (F (F (H b4)))) nS)
lemma nU:a3 fv dq 10 [4032,fu,fl]:=c9 fp (N (F (F (H b4)))) nN (c8 (O (J (J (F b4)))) nT)
lemma nV:a3 fv dq 10 [4032,fu]:=c9 fl (N (J (J (F b4)))) nJ (c8 (O (E (J (F b4)))) nU)
lemma nW:a3 fv dq 10 [fu]:=c9 4032 (N (E (J (F b4)))) nI (c8 (O (H (J (F b4)))) nV)
lemma nX:a3 fv dq 10 []:=c9 fu (N (H (J (F b4)))) nH (c8 (O (E (F (J b4)))) nW)
lemma Z8:U fv dq 10:=k6 nX
lemma Qh:U fv du 10:=Y (O (F (J (F b4)))) Z8
lemma nY:a3 fv fc 10 [fq]:=m5 [fq] (d8 (N (F (J (F b4)))) Qh)
lemma nZ:a3 fv ek 10 [fq,fk]:=m5 [fq,fk] (d8 (O (J (E (F b4)))) Z8)
lemma Z9:U mz ds 8:=Y (N (J (E (F b4)))) Cl
lemma Qi:U tf ds 4:=Y (O (E (E (F b4)))) Z2
lemma Q0:U pt dn 6:=Y (N (E (E (F b4)))) E1
lemma z9:U iu dp 6:=Y (O (H (E (F b4)))) Q0
lemma E3:U im dq 6:=Y (N (H (E (F b4)))) z9
lemma I5:U li ds 6:=Y (O (F (E (F b4)))) E3
lemma oA:U tg ds 6:=Y (N (F (E (F b4)))) I5
lemma I6:U px dn 6:=Y (O (J (H (F b4)))) Q0
lemma Qj:U io dw 6:=Y (N (J (H (F b4)))) I6
lemma oB:U jz dw 7:=d5 (O (E (F j1))) (I Qj a4) (N (N (J r4)))
lemma Q1:U s8 ds 7:=Y (O (E (H (F b4)))) oB
lemma oC:U oj ds 7:=Y (N (E (H (F b4)))) Q1
lemma oD:U lk ds 7:=d5 (N (E (F j1))) (I P9 a4) (J (E r4))
set_option maxHeartbeats 0 in
lemma lO:a5 mj 349191 5775824 ga jj 0x8e1862924 9 [] Ki ds=true:=by decide +kernel
lemma Aa:U mj ds 9:=d5 (O (H (F j1))) (I P9 (I Qi (I oA (I oC (I oD (I (a9 3071 t1) a4)))))) lO
lemma Qk:U fv ds 10:=d5 (b9 (H (J b8)) (H (F (J f0)))) (I Z9 (I Aa a4)) (E (E r4))
lemma oE:a3 fv fd 10 [fm,fq,fk]:=m5 [fm,fq,fk] (d8 (O (H (H (F b4)))) Qk)
lemma Q2:U rk dt 4:=Y (N (H (H (F b4)))) B4
set_option maxHeartbeats 0 in
lemma lP:a5 fv iq ij fr gv 0x21863924965 10 [fm,fq,fk,fj] Kk dt=true:=by decide +kernel
lemma oF:a3 fv dt 10 [fm,fq,fk,fj]:=c7 (b9 (H (J b8)) (F (F (J f0)))) (I Cq (I Q2 (I (a9 4063 E0) (I (a9 4063 Cm) (I (a9 4063 R9) (I K4 (I P4 a4))))))) lP
lemma oG:a3 fv dt 10 [fm,fq,fk]:=c9 fj (O (F (H (F b4)))) oE (c8 (N (F (H (F b4)))) oF)
lemma oH:a3 fv dt 10 [fq,fk]:=c9 fm (O (J (F (F b4)))) nZ (c8 (N (J (F (F b4)))) oG)
lemma oI:a3 fv dt 10 [fq]:=c9 fk (O (E (F (F b4)))) nY (c8 (N (E (F (F b4)))) oH)
lemma oJ:a3 fv dt 10 []:=c9 fq (O (H (F (F b4)))) nB (c8 (N (H (F (F b4)))) oI)
lemma Ql:U fv dt 10:=k6 oJ
lemma oK:U px dx 6:=Y (O (F (F (F b4)))) E1
lemma Qm:U kq dx 4:=Y (N (F (F (F b4)))) P9
lemma Qn:U yr dx 4:=Y (O (J (J (J a8)))) P9
lemma oL:U pe dx 6:=Y (N (J (J (J a8)))) I5
set_option maxHeartbeats 0 in
lemma lQ:a5 kp yp 17826144 gk gw 0x8638e1 8 [] Kl dx=true:=by decide +kernel
lemma Ab:U kp dx 8:=d5 (N (H (F j1))) (I oK (I Qm (I Qn (I oL a4)))) lQ
lemma Qo:U jh du 8:=Y (O (E (J (J a8)))) Ab
lemma Qp:U qv dx 8:=Y (N (E (J (J a8)))) Qo
lemma oM:U gj dx 9:=d5 (b9 (O (F (J b8))) (J (J (E f0)))) (I Qp a4) (H (E r4))
lemma oN:a3 gj dx 9 []:=m5 [] oM
lemma Qq:U og ds 8:=Y (O (H (J (J a8)))) Z9
lemma oO:U gj ds 9:=d5 (b9 (O (F (J b8))) (E (J (E f0)))) (I Qq a4) (F (E r4))
lemma oP:a3 gj ds 9 [ft]:=m5 [ft] oO
lemma Ac:U 143395 dx 4:=Y (N (H (J (J a8)))) Pw
lemma Ad:U ob dx 4:=Y (O (F (J (J a8)))) w3
lemma Q3:U ma ep 7:=d5 (O (F (F j1))) (I (d8 (N (F (J (J a8)))) Ac) (I (d8 (N (F (J (J a8)))) Ad) a4)) (O (H r4))
lemma oQ:U lz ef 7:=Y (O (J (E (J a8)))) Q3
lemma oR:a3 gj ef 9 []:=c7 (b9 (O (F (J b8))) (H (J (E f0)))) (I oQ a4) (O (N (H r4)))
lemma oS:U lz ev 7:=Y (N (J (E (J a8)))) Q3
lemma oT:a3 gj ev 9 [63]:=c7 (b9 (O (F (J b8))) (F (J (E f0)))) (I oS a4) (N (N (H r4)))
lemma oU:U su dp 6:=Y (O (E (E (J a8)))) E8
set_option maxHeartbeats 0 in
lemma lR:a5 gj mo mw ga gw 0x8e2924 9 [63,fh] Kr dp=true:=by decide +kernel
lemma oV:a3 gj dp 9 [63,fh]:=c7 (b9 (O (F (J b8))) (J (E (E f0)))) (I Cj (I z8 (I oU (I (a9 3967 t1) a4)))) lR
lemma oW:a3 gj dp 9 [63]:=c9 fh (N (E (E (J a8)))) oT (c8 (O (H (E (J a8)))) oV)
lemma oX:a3 gj dp 9 []:=c9 63 (N (H (E (J a8)))) oR (c8 (O (F (E (J a8)))) oW)
lemma Ae:U gj dp 9:=k6 oX
lemma oY:a3 gj dp 9 [fj,ft]:=m5 [fj,ft] Ae
lemma oZ:U ko dq 9:=Y (N (F (E (J a8)))) Ae
lemma Qr:U gj dq 9:=Y (O (J (H (J a8)))) oZ
lemma pA:a3 gj dq 9 [fq,fj,ft]:=m5 [fq,fj,ft] Qr
lemma Qs:U qx dy 4:=Y (N (J (H (J a8)))) w3
lemma pB:c5 ma 5:=o3 (N (F (F j1))) a4 (J (F r4))
lemma Qt:c5 ui 6:=o3 (O (J (J j2))) a4 (E (F r4))
lemma I7:c5 qq 6:=d4 (Y (O (E (H (J a8)))) (a6 Qt))
lemma Af:U uk dy 4:=Y (N (E (H (J a8)))) z8
lemma Qu:U yh dy 4:=Y (O (H (H (J a8)))) z7
lemma Ag:c5 zg 7:=d4 (Y (N (H (H (J a8)))) (a6 F0))
lemma Qv:c5 yf 7:=d4 (Y (O (F (H (J a8)))) (a6 Ag))
set_option maxHeartbeats 0 in
lemma lS:a5 gj mo mw ga gn 0x219248a4 9 [fm,fq,fj,ft] Ku dy=true:=by decide +kernel
lemma pC:a3 gj dy 9 [fm,fq,fj,ft]:=c7 (b9 (O (F (J b8))) (E (E (E f0)))) (I Qs (I (a9 4079 I7) (I Af (I Qu (I (a9 4079 Qv) a4))))) lS
lemma pD:U 838864050 dv 6:=Y (N (F (H (J a8)))) I6
lemma I8:c5 kz 5:=d4 (Y (O (J (F (J a8)))) (a6 t4))
lemma Qw:U jh dt 7:=d5 (N (J (J j2))) (I (a9 4063 I8) (I (a9 4063 t4) (I Q2 a4))) (H (F r4))
lemma Qx:U yx dp 6:=Y (N (J (F (J a8)))) E8
lemma Ah:U jl dp 8:=d5 (O (E (J j2))) (I Cj (I Ci (I Qx (I E8 a4)))) (F (F r4))
lemma Ai:U og dv 8:=Y (O (E (F (J a8)))) Ah
lemma pE:U gj dv 9:=d5 (b9 (O (F (J b8))) (H (E (E f0)))) (I pD (I Ai (I (a9 4093 s0) a4))) (O (J w5))
lemma pF:a3 gj dv 9 [fh,fm,fq,fj,ft]:=m5 [fh,fm,fq,fj,ft] pE
lemma pG:U ny dn 6:=Y (N (E (F (J a8)))) u8
lemma lT:a5 kp yp 17826144 gk gw 0x8a38e1 8 [] Ky dn=true:=by decide +kernel
lemma Q4:U kp dn 8:=d5 (N (E (J j2))) (I I6 (I B4 (I w3 (I (a9 4094 Z3) a4)))) lT
lemma pH:U qv dn 8:=Y (O (H (F (J a8)))) Q4
lemma Qy:U gj dn 9:=d5 (b9 (O (F (J b8))) (F (E (E f0)))) (I (a9 4094 I7) (I pG (I pH a4))) (N (J w5))
lemma pI:a3 gj dn 9 [4032,fh,fm,fq,fj,ft]:=m5 [4032,fh,fm,fq,fj,ft] Qy
lemma Aj:c5 xr 7:=d4 (Y (N (H (F (J a8)))) (a6 F0))
lemma Ak:c5 lz 5:=d4 (Y (O (F (F (J a8)))) (a6 pB))
lemma Q5:c5 ny 5:=d4 (Y (N (F (F (J a8)))) (a6 x6))
lemma Qz:c5 su 5:=d4 (Y (O (J (J (E a8)))) (a6 Q5))
set_option maxHeartbeats 0 in
lemma lU:a5 gj mo mw ga nr 0x8638e38e2863 9 [63,4032,fh,fm,fq,fj,ft] La Z=true:=by decide +kernel
lemma pJ:a3 gj Z 9 [63,4032,fh,fm,fq,fj,ft]:=c7 (b9 (O (F (J b8))) (J (H (E f0)))) (I (a6 I2) (I (a6 Aj) (I (a6 I7) (I (a6 t1) (I (a6 Ak) (I (a6 Q5) (I (a6 Qz) (I (a6 Qv) a4)))))))) lU
lemma pK:a3 gj Z 9 [4032,fh,fm,fq,fj,ft]:=c9 63 (N (J (J (E a8)))) pI (c8 (O (E (J (E a8)))) pJ)
lemma pL:a3 gj Z 9 [fh,fm,fq,fj,ft]:=c9 4032 (N (E (J (E a8)))) pF (c8 (O (H (J (E a8)))) pK)
lemma pM:a3 gj Z 9 [fm,fq,fj,ft]:=c9 fh (N (H (J (E a8)))) pC (c8 (O (F (J (E a8)))) pL)
lemma pN:a3 gj Z 9 [fq,fj,ft]:=c9 fm (N (F (J (E a8)))) pA (c8 (O (J (E (E a8)))) pM)
lemma pO:a3 gj Z 9 [fj,ft]:=c9 fq (N (J (E (E a8)))) oY (c8 (O (E (E (E a8)))) pN)
lemma pP:a3 gj Z 9 [ft]:=c9 fj (N (E (E (E a8)))) oP (c8 (O (H (E (E a8)))) pO)
lemma pQ:a3 gj Z 9 []:=c9 ft (N (H (E (E a8)))) oN (c8 (O (F (E (E a8)))) pP)
lemma Ra:c5 gj 9:=d4 (k6 pQ)
lemma pR:a3 gc dt 8 []:=m5 [] P4
set_option maxHeartbeats 0 in
lemma lV:a5 lq 4932655104 37597749696 ga 2080 2147 8 [] Lb dq=true:=by decide +kernel
lemma pS:U lq dq 8:=d5 (O (H (J j2))) (I Z2 (I Co a4)) lV
lemma Rb:U gc dw 8:=Y (N (F (E (E a8)))) pS
lemma pT:a3 gc dw 8 [fl]:=m5 [fl] Rb
lemma pU:U gc dr 8:=Y (O (J (H (E a8)))) P8
lemma pV:a3 gc dr 8 [fp,fl]:=m5 [fp,fl] pU
lemma pW:a3 gc dn 8 [fu,fp,fl]:=m5 [fu,fp,fl] P8
lemma pX:U gc du 8:=Y (N (J (H (E a8)))) P8
lemma pY:a3 gc du 8 [63,fu,fp,fl]:=m5 [63,fu,fp,fl] pX
set_option maxHeartbeats 0 in
lemma lW:a5 gc tn sn ga 2080 2275 8 [63,fu,fp,fl,fk] Lc Z=true:=by decide +kernel
lemma pZ:a3 gc Z 8 [63,fu,fp,fl,fk]:=c7 (b9 (E (J b8)) (E (H (E f0)))) (I (a6 I3) (I (a6 P7) a4)) lW
lemma qA:a3 gc Z 8 [63,fu,fp,fl]:=c9 fk (O (E (H (E a8)))) pY (c8 (N (E (H (E a8)))) pZ)
lemma qB:a3 gc Z 8 [fu,fp,fl]:=c9 63 (N (J (J (E a8)))) pW (c8 (O (H (H (E a8)))) qA)
lemma qC:a3 gc Z 8 [fp,fl]:=c9 fu (N (H (H (E a8)))) pV (c8 (O (F (H (E a8)))) qB)
lemma qD:a3 gc Z 8 [fl]:=c9 fp (N (F (H (E a8)))) pT (c8 (O (J (F (E a8)))) qC)
lemma qE:a3 gc Z 8 []:=c9 fl (N (J (F (E a8)))) pR (c8 (O (E (F (E a8)))) qD)
lemma Al:c5 gc 8:=d4 (k6 qE)
lemma Q6:c5 py 8:=d4 (Y (N (E (F (E a8)))) (a6 Al))
lemma Rc:U vp dt 4:=Y (O (H (F (E a8)))) B4
lemma Rd:U 13634868 dn 6:=Y (N (H (F (E a8)))) Ud
lemma Re:U ms dt 6:=Y (O (F (F (E a8)))) Rd
lemma qF:U 54539264000 dt 6:=Y (N (F (F (E a8)))) Cp
lemma qG:c5 20719939603 6:=d4 (Y (O (J (J (H a8)))) (a6 B2))
lemma Am:c5 np 6:=d4 (Y (N (J (J (H a8)))) (a6 B2))
lemma Rf:c5 vt 6:=d4 (Y (O (E (J (H a8)))) (a6 Am))
lemma An:c5 oo 5:=d4 (Y (N (E (J (H a8)))) (a6 K7))
lemma Ao:c5 tg 5:=d4 (Y (O (H (J (H a8)))) (a6 K7))
lemma Q7:c5 qy 6:=o3 (N (H (J j2))) (I S4 a4) (O (E w5))
lemma I9:c5 ra 6:=d4 (Y (N (H (J (H a8)))) (a6 Q7))
lemma Ap:c5 uu 7:=d4 (Y (O (F (J (H a8)))) (a6 S2))
lemma Rg:c5 se 6:=o3 (O (F (J j2))) (I w6 a4) (O (N (E w5)))
lemma Rh:c5 lk 6:=d4 (Y (N (F (J (H a8)))) (a6 Rg))
lemma Aq:c5 ta 8:=o3 (N (F (J j2))) (I s1 (I An (I I9 (I Ap a4)))) (N (N (E w5)))
lemma qH:c5 uc 8:=d4 (Y (O (J (E (H a8)))) (a6 Aq))
lemma Ri:c5 vu 6:=d4 (Y (N (J (E (H a8)))) (a6 B2))
lemma qI:c5 ni 7:=o3 (O (J (E j2))) (I F2 (I I3 a4)) (O (H w5))
lemma Ar:c5 si 7:=d4 (Y (O (E (E (H a8)))) (a6 qI))
lemma As:c5 sf 6:=d4 (Y (N (E (E (H a8)))) (a6 I7))
lemma Rj:c5 vq 6:=d4 (Y (O (H (E (H a8)))) (a6 As))
set_option maxHeartbeats 0 in
lemma lX:a5 iw rl vs fo gv 0x218a18a28a2 8 [] Lh Z=true:=by decide +kernel
lemma Q8:c5 iw 8:=o3 (b9 (N (F (J b8))) (H (H (E f0)))) (I t4 (I w6 (I I8 (I B3 (I Rg (I Ak (I Rj a4))))))) lX
lemma Rk:c5 vc 6:=d4 (Y (N (H (E (H a8)))) (a6 S5))
lemma qJ:c5 ol 7:=d4 (Y (O (F (E (H a8)))) (a6 Ar))
set_option maxHeartbeats 0 in
lemma lY:a5 va rl 55051812912 fr ll 0x8628a39218a28e0 9 [] Li Z=true:=by decide +kernel
lemma qK:c5 va 9:=o3 (N (J (E j2))) (I Q8 (I B3 (I Qt (I I7 (I Ar (I I4 (I w6 (I S5 (I Rk (I qJ a4)))))))))) lY
set_option maxHeartbeats 0 in
lemma lZ:a5 iw rl vs fo nr 0x9218a38e38e4 9 [] Lj dt=true:=by decide +kernel
lemma At:U iw dt 9:=d5 (b9 (N (F (J b8))) (F (H (E f0)))) (I Q2 (I (a9 4063 w6) (I (a9 4063 I8) (I (a9 4063 t4) (I (a9 4063 B3) (I (a9 4063 Rj) (I Qw (I (a9 4063 I4) a4)))))))) lZ
lemma qL:U vk dt 10:=d5 (O (E (E j2))) (I At a4) (N (H w5))
lemma qM:U vl dt 10:=d5 (N (E (E j2))) (I At a4) (O (F w5))
lemma qN:c5 23991420288 5:=d4 (Y (N (F (E (H a8)))) (a6 x6))
set_option maxHeartbeats 0 in
lemma mA:a5 vb 4941106176 53961302400 fx gv 0x218e3964961 10 [] Lm dt=true:=by decide +kernel
lemma qO:U vb dt 10:=d5 (O (H (E j2))) (I (a9 4063 Q6) (I Cr (I (a9 4063 qN) (I Rc (I Ui (I Re (I Z1 a4))))))) mA
lemma J0:c5 jv 5:=d4 (Y (O (J (H (H a8)))) (a6 t4))
lemma J1:c5 ox 5:=d4 (Y (N (J (H (H a8)))) (a6 t4))
lemma J2:c5 lc 5:=d4 (Y (O (E (H (H a8)))) (a6 B3))
lemma Au:c5 ld 6:=d4 (Y (N (E (H (H a8)))) (a6 Am))
set_option maxHeartbeats 0 in
lemma mB:a5 ke 4397989895 11963727880 ga gv 0x218a28a28a2 8 [] Ln Z=true:=by decide +kernel
lemma J3:c5 ke 8:=o3 (N (H (E j2))) (I J0 (I E9 (I B3 (I J1 (I F1 (I J2 (I Au a4))))))) mB
lemma J4:c5 ky 8:=d4 (Y (O (H (H (H a8)))) (a6 J3))
lemma Rl:c5 ou 8:=d4 (Y (N (H (H (H a8)))) (a6 J4))
lemma Av:c5 lq 8:=d4 (Y (O (F (H (H a8)))) (a6 Q6))
lemma qP:a3 sh Z 9 []:=c7 (O (F (E j2))) (I (a6 g5) (I (a6 E2) (I (a6 Q7) (I (a6 Ar) (I (a6 Al) a4))))) (O (N (F w5)))
lemma qQ:c5 sh 9:=d4 (k6 qP)
lemma qR:U oo ea 6:=d5 (N (F (E j2))) a4 (N (N (F w5)))
lemma Rm:U ml ea 6:=Y (N (F (H (H a8)))) qR
lemma Aw:U ml dn 6:=Y (O (J (F (H a8)))) Q0
lemma J5:c5 rb 5:=d4 (Y (N (J (F (H a8)))) (a6 g5))
lemma qS:a3 gg ea 9 []:=c7 (b9 (J (E b8)) (J (F (E f0)))) (I Rm (I Pz (I (a9 3835 J5) a4))) (J (J p5))
lemma Rn:U 85196805 du 4:=Y (O (E (F (H a8)))) z8
lemma Ax:U jv du 6:=Y (N (E (F (H a8)))) z9
lemma mC:a5 gg mg me gi gu 0x22922 9 [fu] Lr en=true:=by decide +kernel
lemma qT:a3 gg en 9 [fu]:=c7 (b9 (J (E b8)) (E (F (E f0)))) (I (d8 (O (H (F (H a8)))) Aw) (I (d8 (N (H (F (H a8)))) Rn) (I (d8 (N (H (F (H a8)))) Ax) a4))) mC
lemma Ro:U ng eb 7:=d5 (O (J (H j2))) a4 (E (J p5))
lemma Ay:U nq ec 7:=Y (O (F (F (H a8)))) Ro
lemma Q9:U oo ec 7:=Y (N (F (F (H a8)))) Ay
lemma qU:U jv ew 7:=Y (O (J (J (F a8)))) Q9
lemma qV:a3 gg ew 9 [63,fu]:=c7 (b9 (J (E b8)) (H (F (E f0)))) (I qU a4) (H (J p5))
lemma qW:U im dy 6:=Y (N (J (J (F a8)))) E3
lemma qX:a3 gg el 9 [63,fu,fp]:=c7 (b9 (J (E b8)) (F (F (E f0)))) (I (d8 (O (E (J (F a8)))) Ax) (I (d8 (N (E (J (F a8)))) qW) (I (a9 3823 I9) a4))) (F (J p5))
lemma R0:U tz du 4:=Y (O (H (J (F a8)))) z8
set_option maxHeartbeats 0 in
lemma mD:a5 gg mg me gi gw 0x9238a4 9 [63,fu,fp,fh] Lv du=true:=by decide +kernel
lemma qY:a3 gg du 9 [63,fu,fp,fh]:=c7 (b9 (J (E b8)) (J (J (H f0)))) (I Rn (I Ax (I (a9 3839 J5) (I R0 a4)))) mD
lemma qZ:a3 gg du 9 [63,fu,fp]:=c9 fh (N (H (J (F a8)))) qX (c8 (O (F (J (F a8)))) qY)
lemma rA:a3 gg du 9 [63,fu]:=c9 fp (N (F (J (F a8)))) qV (c8 (O (J (E (F a8)))) qZ)
lemma rB:a3 gg du 9 [fu]:=c9 63 (N (J (E (F a8)))) qT (c8 (O (E (E (F a8)))) rA)
lemma rC:a3 gg du 9 []:=c9 fu (N (E (E (F a8)))) qS (c8 (O (E (F (J b4)))) rB)
lemma B1:U gg du 9:=k6 rC
lemma rD:U ii dy 9:=Y (O (H (E (F a8)))) B1
lemma Rp:c5 yl 5:=d4 (Y (N (H (E (F a8)))) (a6 S4))
lemma Az:U pf dn 8:=Y (O (F (E (F a8)))) Q4
lemma Rq:U qs dn 6:=Y (N (F (E (F a8)))) u8
lemma Rr:U jg dn 9:=d5 (N (J (H j2))) (I (a9 4094 Rp) (I E1 (I z7 (I Az (I Rq a4))))) (J (E p5))
lemma rE:U il dn 9:=Y (O (J (H (F a8)))) Rr
lemma rF:a3 il er 9 []:=m5 [] (d8 (O (E (F (H b4)))) rE)
lemma rG:U lz eh 7:=Y (N (J (H (F a8)))) Q3
lemma rH:a3 il eh 9 [63]:=c7 (b9 (O (E (E b8))) (E (J (H f0)))) (I rG a4) (E (E p5))
lemma Rs:U nm ek 8:=d5 (O (E (H j2))) (I (d8 (O (E (H (F a8)))) Q2) a4) (H (E p5))
lemma rI:U ks ej 8:=Y (N (E (H (F a8)))) Rs
lemma rJ:a3 il ej 9 [63,fp]:=c7 (b9 (O (E (E b8))) (H (J (H f0)))) (I rI a4) (F (E p5))
lemma rK:U ks ee 8:=Y (O (H (H (F a8)))) Rs
lemma rL:a3 il ee 9 [63,fp,fh]:=c7 (b9 (O (E (E b8))) (F (J (H f0)))) (I rK a4) (J (H p5))
lemma rM:U qs dq 6:=Y (N (H (H (F a8)))) B5
lemma rN:a3 il dq 9 [63,4032,fp,fh]:=c7 (b9 (O (E (E b8))) (J (E (H f0)))) (I (a9 4031 S2) (I rM (I (a9 4031 I2) a4))) (E (H p5))
lemma rO:a3 il dq 9 [63,fp,fh]:=c9 4032 (N (E (J (F b4)))) rL (c8 (O (F (H (F a8)))) rN)
lemma rP:a3 il dq 9 [63,fp]:=c9 fh (N (F (H (F a8)))) rJ (c8 (O (J (F (F a8)))) rO)
lemma rQ:a3 il dq 9 [63]:=c9 fp (N (F (F (H b4)))) rH (c8 (N (J (F (F a8)))) rP)
lemma rR:a3 il dq 9 []:=c9 63 (N (H (F (H b4)))) rF (c8 (O (F (E (J a8)))) rQ)
lemma rS:U il dq 9:=k6 rR
lemma Rt:U jg dq 9:=Y (O (E (F (F a8)))) rS
lemma rT:U jg dy 9:=Y (N (E (F (F a8)))) Rt
lemma rU:a3 gm dy 10 []:=c7 (b9 (N (E (E b8))) (E (E (H f0)))) (I rD (I rT a4)) (H (H p5))
lemma Ba:U ii dr 9:=Y (O (H (F (F a8)))) B1
lemma J6:U ly dr 8:=Y (N (H (F (F a8)))) Ab
lemma rV:a3 gm dr 10 [fh]:=c7 (b9 (N (E (E b8))) (H (E (H f0)))) (I Ba (I J6 a4)) (F (H p5))
lemma rW:U iu em 7:=Y (O (F (F (F a8)))) Q9
lemma rX:a3 gg em 9 []:=c7 (b9 (J (E b8)) (F (E (H f0)))) (I rW a4) (J (F p5))
lemma rY:a3 gg eb 9 [fp]:=c7 (b9 (J (E b8)) (J (H (H f0)))) (I Ro a4) (E (F p5))
lemma Bb:U ng dp 6:=Y (N (F (F (F a8)))) z9
lemma rZ:a3 gg ef 9 [fu,fp]:=c7 (b9 (J (E b8)) (E (H (H f0)))) (I (d8 (O (H (H (H b4)))) Bb) (I (d8 (O (H (H (H b4)))) z9) (I (d8 (N (E (H (H b4)))) Aw) a4))) (H (F p5))
set_option maxHeartbeats 0 in
lemma mE:a5 gg mg me gi gw 0x8e38a2 9 [63,fu,fp] Mh dp=true:=by decide +kernel
lemma sA:a3 gg dp 9 [63,fu,fp]:=c7 (b9 (J (E b8)) (H (H (H f0)))) (I Bb (I z9 (I (a9 3967 g5) (I (a9 3967 J5) a4)))) mE
lemma sB:a3 gg dp 9 [fu,fp]:=c9 63 (N (H (E (J a8)))) rZ (c8 (O (J (J (J c4)))) sA)
lemma sC:a3 gg dp 9 [fp]:=c9 fu (N (J (F (J b4)))) rY (c8 (N (J (J (J c4)))) sB)
lemma sD:a3 gg dp 9 []:=c9 fp (N (F (H (J b4)))) rX (c8 (O (E (J (J c4)))) sC)
lemma J7:U gg dp 9:=k6 sD
lemma Bc:U ii dn 9:=Y (N (E (J (J c4)))) J7
lemma Ru:U ii dv 9:=Y (O (H (J (J c4)))) Bc
lemma Sg:U jk dy 4:=Y (N (H (J (J c4)))) w3
lemma sE:U pc ej 8:=d5 (N (E (H j2))) (I (d8 (O (F (J (J c4)))) Sg) (I (a9 4015 Q5) a4)) (F (F p5))
lemma sF:U 221512525 ee 8:=Y (N (F (J (J c4)))) sE
lemma sG:a3 ig ee 9 []:=c7 (b9 (H (E b8)) (F (H (H f0)))) (I sF a4) (J (J p6))
lemma sH:a3 ig ey 9 [fm]:=c7 (b9 (H (E b8)) (J (F (H f0)))) (I (d8 (O (J (E (J c4)))) Ab) a4) (E (J p6))
lemma Sq:U yg dr 4:=Y (N (J (E (J c4)))) w3
lemma sI:U qr eb 7:=d5 (O (H (H j2))) (I (d8 (O (E (E (J c4)))) Sq) a4) (H (J p6))
lemma sJ:U 738200364 eo 7:=Y (N (E (E (J c4)))) sI
lemma sK:a3 ig eo 9 [fm,ft]:=c7 (b9 (H (E b8)) (E (F (H f0)))) (I sJ a4) (F (J p6))
lemma Rv:U ss ed 7:=d5 (N (H (H j2))) a4 (J (E p6))
lemma Bd:U nn ed 7:=Y (O (H (E (J c4)))) Rv
lemma J8:U md ed 7:=Y (N (H (E (J c4)))) Bd
lemma Rw:U rc ed 7:=Y (O (F (E (J c4)))) J8
lemma sL:a3 ig ed 9 [fm,fk,ft]:=c7 (b9 (H (E b8)) (H (F (H f0)))) (I Rw a4) (E (E p6))
lemma sM:U rc dv 6:=Y (N (F (E (J c4)))) Rd
set_option maxHeartbeats 0 in
lemma mF:a5 ig qu rd fo 32 34 9 [fm,fk,fy,ft] Mp dv=true:=by decide +kernel
lemma sN:a3 ig dv 9 [fm,fk,fy,ft]:=c7 (b9 (H (E b8)) (F (F (H f0)))) (I sM a4) mF
lemma sO:a3 ig dv 9 [fm,fk,ft]:=c9 fy (O (J (H (J c4)))) sL (c8 (N (J (H (J c4)))) sN)
lemma sP:a3 ig dv 9 [fm,ft]:=c9 fk (O (E (H (J c4)))) sK (c8 (N (E (H (J c4)))) sO)
lemma sQ:a3 ig dv 9 [fm]:=c9 ft (O (H (H (J c4)))) sH (c8 (N (H (H (J c4)))) sP)
lemma sR:a3 ig dv 9 []:=c9 fm (O (F (H (J c4)))) sG (c8 (N (F (H (J c4)))) sQ)
lemma Rx:U ig dv 9:=k6 sR
lemma sS:U jg dz 9:=Y (O (J (F (J c4)))) Rx
lemma Ry:U jg dv 9:=Y (N (J (F (J c4)))) sS
lemma sT:a3 gm dv 10 [fu,fh]:=c7 (b9 (N (E (E b8))) (J (J (F f0)))) (I Ru (I Ry a4)) (H (E p6))
lemma sU:a3 gm dn 10 [4032,fu,fh]:=c7 (b9 (N (E (E b8))) (E (J (F f0)))) (I Bc (I Az a4)) (F (E p6))
lemma sV:U pf dx 8:=Y (O (E (F (J c4)))) Qo
lemma sW:a3 gm dx 10 [63,4032,fu,fh]:=c7 (b9 (N (E (E b8))) (H (J (F f0)))) (I sV a4) (J (H p6))
lemma Be:U it ds 9:=Y (N (E (F (J c4)))) J7
lemma Rz:U ii dz 9:=Y (O (H (F (J c4)))) Be
lemma sX:a3 gm dz 10 [63,4032,fu,fh,ft]:=c7 (b9 (N (E (E b8))) (F (J (F f0)))) (I Rz a4) (E (H p6))
lemma sY:U ii du 9:=Y (N (H (F (J c4)))) B1
lemma sZ:a3 gm du 10 [63,4032,fu,fh,fy,ft]:=c7 (b9 (N (E (E b8))) (J (E (F f0)))) (I sY a4) (H (H p6))
lemma tA:a3 gm dq 10 [63,4032,fu,fh,fk,fy,ft]:=c7 (b9 (N (E (E b8))) (E (E (F f0)))) (I Rt a4) (F (H p6))
lemma Sa:U ly dp 8:=Y (O (F (F (J c4)))) Az
lemma tB:a3 gm dp 10 [63,4032,fu,fh,fm,fk,fy,ft]:=c7 (b9 (N (E (E b8))) (H (E (F f0)))) (I Sa a4) (J (F p6))
lemma Sb:c5 yk 7:=d4 (Y (N (F (F (J c4)))) (a6 Ag))
lemma Bf:c5 rp 6:=d4 (Y (O (J (J (E c4)))) (a6 I9))
set_option maxHeartbeats 0 in
lemma mG:a5 gg mg me gi jj 0x8618a28a2 8 [] Mx Z=true:=by decide +kernel
lemma Sc:c5 gg 8:=o3 (b9 (J (E b8)) (F (E (F f0)))) (I J5 (I J0 (I E9 (I g5 (I I9 (I Bf a4)))))) mG
lemma Bg:c5 lx 8:=d4 (Y (N (J (J (E c4)))) (a6 Sc))
lemma Sd:c5 ii 8:=d4 (Y (O (E (J (E c4)))) (a6 Bg))
lemma Se:c5 145635 5:=d4 (Y (N (E (J (E c4)))) (a6 K7))
lemma Bh:c5 uv 5:=d4 (Y (O (H (J (E c4)))) (a6 t1))
lemma Sf:c5 yj 7:=d4 (Y (N (H (J (E c4)))) (a6 F0))
lemma Sh:U 155686 dr 4:=Y (O (F (J (E c4)))) w3
lemma R1:U mf dr 4:=Y (N (F (J (E c4)))) nR
set_option maxHeartbeats 0 in
lemma mH:a5 gm lh lj fz jc 0x258a2924924862 10 [63,4032,fu,fh,fm,fq,fk,fy,ft] My Z=true:=by decide +kernel
lemma tC:a3 gm Z 10 [63,4032,fu,fh,fm,fq,fk,fy,ft]:=c7 (b9 (N (E (E b8))) (J (H (F f0)))) (I (a6 Sb) (I (a6 Sd) (I (a6 An) (I (a6 Rp) (I (a6 Se) (I (a6 Bh) (I (a6 Sf) (I (a6 Ap) (I (a6 Cn) a4))))))))) mH
lemma tD:a3 gm Z 10 [63,4032,fu,fh,fm,fk,fy,ft]:=c9 fq (N (J (E (E a8)))) tB (c8 (O (J (E (E c4)))) tC)
lemma tE:a3 gm Z 10 [63,4032,fu,fh,fk,fy,ft]:=c9 fm (N (F (J (E a8)))) tA (c8 (N (J (E (E c4)))) tD)
lemma tF:a3 gm Z 10 [63,4032,fu,fh,fy,ft]:=c9 fk (O (E (H (E a8)))) sZ (c8 (O (E (E (E c4)))) tE)
lemma tG:a3 gm Z 10 [63,4032,fu,fh,ft]:=c9 fy (N (E (E (E c4)))) sX (c8 (O (H (E (E c4)))) tF)
lemma tH:a3 gm Z 10 [63,4032,fu,fh]:=c9 ft (N (H (E (E a8)))) sW (c8 (N (H (E (E c4)))) tG)
lemma tI:a3 gm Z 10 [4032,fu,fh]:=c9 63 (N (J (J (E a8)))) sU (c8 (O (F (E (E c4)))) tH)
lemma tJ:a3 gm Z 10 [fu,fh]:=c9 4032 (N (E (J (E a8)))) sT (c8 (N (F (E (E c4)))) tI)
lemma tK:a3 gm Z 10 [fh]:=c9 fu (N (H (H (E a8)))) rV (c8 (O (J (H (E c4)))) tJ)
lemma tL:a3 gm Z 10 []:=c9 fh (N (H (J (E a8)))) rU (c8 (N (J (H (E c4)))) tK)
lemma J9:c5 gm 10:=d4 (k6 tL)
lemma Bi:c5 sv 6:=d4 (Y (O (E (H (E c4)))) (a6 Am))
lemma Si:c5 vj 6:=d4 (Y (N (E (H (E c4)))) (a6 Uj))
lemma Sj:c5 vr 6:=d4 (Y (O (H (H (E c4)))) (a6 B2))
lemma tM:c5 16110060495 8:=d4 (Y (N (H (H (E c4)))) (a6 Uh))
lemma Bj:c5 rz 8:=d4 (Y (O (F (H (E c4)))) (a6 tM))
set_option maxHeartbeats 0 in
lemma mI:a5 sp 4395684359 11962163656 fx gu 0x208a3 9 [] Mz Z=true:=by decide +kernel
lemma Sk:c5 sp 9:=o3 (O (F (H j2))) (I x6 (I Bi (I Aq a4))) mI
lemma Ih:U md dz 6:=Y (N (F (H (E c4)))) E8
lemma iX:U ip dz 6:=Y (O (J (F (E c4)))) B5
lemma iW:U nn dz 6:=Y (N (J (F (E c4)))) E8
lemma Jg:U jt dz 9:=d5 (N (F (H j2))) (I Ih (I iX (I iW a4))) (E (F p6))
lemma kK:a3 lm dz 11 []:=c7 (O (J (F j2))) (I (a9 3583 Rl) (I (a9 3583 Av) (I (a9 3583 K2) (I (a9 3583 x6) (I (a9 3583 J9) (I (a9 3583 As) (I (a9 3583 Bi) (I (a9 3583 Si) (I (a9 3583 Sj) (I (a9 3583 Ri) (I (a9 3583 Bj) (I (a9 3583 Sk) (I Jg a4))))))))))))) (H (F p6))
set_option maxHeartbeats 0 in
lemma bT:a5 lm xg vi fw jb 0x8629249249209658a2 11 [fy] Hr Z=true:=by decide +kernel
lemma kL:a3 lm Z 11 [fy]:=c7 (N (J (F j2))) (I (a6 Rl) (I (a6 Av) (I (a6 K2) (I (a6 x6) (I (a6 J9) (I (a6 As) (I (a6 Bi) (I (a6 Si) (I (a6 Sj) (I (a6 Ri) (I (a6 Bj) (I (a6 Sk) a4)))))))))))) bT
lemma kM:a3 lm Z 11 []:=c9 fy (N (E (E (E c4)))) kK (c8 (O (E (F (E c4)))) kL)
lemma tN:c5 lm 11:=d4 (k6 kM)
lemma tO:c5 59978776055 11:=d4 (Y (N (E (F (E c4)))) (a6 tN))
lemma E4:c5 pk 5:=d4 (Y (O (H (F (E c4)))) (a6 E2))
lemma R2:c5 s9 7:=d4 (Y (N (H (F (E c4)))) (a6 Ap))
abbrev lC:=j9 jd tk Na dt
abbrev lD:=u7 jd tk ve gp ia
abbrev Z0:=q9 gp ia rt 13 [] jd lC
abbrev H9:=Z0.flatMap (fun s=>s7 jd gp ia 12 (true,s))
abbrev H4:=W9 jd tk ve gp ia 12
set_option maxHeartbeats 0 in
lemma Zn:(H9.take 28).all (H4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zo:((H9.drop 28).take 7).all (H4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zp:((H9.drop 35).take 19).all (H4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zq:(H9.drop 54).all (H4)=true:=by decide +kernel
lemma bX:H9.all (H4)=true:=S3 Zn (K6 Zo (K6 Zp Zq))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mJ:Z0.all (lD 13)=true:=T3 jd tk ve gp ia 10 Z0 (by decide +kernel) bX
lemma E5:U jd dt 13:=d5 (O (E (F j2))) (I (a9 4063 R9) (I zU (I (a9 4063 Uh) (I Ui (I (a9 4063 Uj) (I Pv (I Ql (I (a9 4063 K2) (I (a9 4063 w6) (I (a9 4063 Ra) (I (a9 4063 Q6) (I K4 (I P4 (I Cq (I Cr (I Rc (I Re (I qF (I Qw (I (a9 4063 qG) (I (a9 4063 Rf) (I (a9 4063 qK) (I qL (I qM (I qO (I (a9 4063 tO) a4)))))))))))))))))))))))))) mJ
lemma tP:a3 b7 et 14 et:=h9 h8 i0 (O (F (F (E c4)))) (d8 (N (F (F (E c4)))) E5)
lemma R3:U wu dr 5:=Y (O (J (J (H c4)))) P5
lemma R4:U ju ea 8:=d5 (N (E (F j2))) (I (d8 (O (F (E (H b4)))) R0) (I (d8 (N (H (E (H b4)))) R3) a4)) (F (F p6))
set_option maxHeartbeats 0 in
lemma mK:a5 mb 69521920 152043840 gk 32 35 8 [] Nc ea=true:=by decide +kernel
lemma Bk:U mb ea 8:=d5 (O (H (F j2))) (I (d8 (O (F (E (H b4)))) R0) a4) mK
lemma tQ:U 477218560 ea 8:=Y (N (J (J (H c4)))) Bk
set_option maxHeartbeats 0 in
lemma mL:a5 um 69588480 424673600 fo gu 0x21861 10 [] Nd ea=true:=by decide +kernel
lemma Sl:U um ea 10:=d5 (N (H (F j2))) (I R4 (I tQ (I Bk a4))) mL
lemma tR:U 869219520 fg 10:=Y (O (E (J (H c4)))) Sl
lemma tS:a3 b7 fg 14 fg:=h9 h8 i0 (N (E (J (H c4)))) tR
lemma Sm:U yi dw 8:=Y (O (H (J (H c4)))) J6
lemma tT:U ie dw 6:=Y (N (H (J (H c4)))) B5
lemma tU:U kz dw 6:=Y (O (F (J (H c4)))) Q0
lemma tV:U kf dw 6:=Y (N (F (J (H c4)))) B5
lemma tW:U lc dw 6:=Y (O (J (E (H c4)))) B5
lemma Sn:U pd dw 8:=Y (N (J (E (H c4)))) J6
lemma So:U jh dw 8:=Y (O (E (E (H c4)))) Q4
lemma Sp:U mv dp 6:=Y (N (E (E (H c4)))) z9
lemma tX:U 6922266 dp 6:=Y (O (H (E (H c4)))) u8
lemma Bl:U mt dp 9:=d5 (O (F (F j2))) (I Bb (I S0 (I Sp (I tX (I z9 a4))))) (J (J p7))
lemma tY:U ke dw 9:=Y (N (H (E (H c4)))) Bl
lemma tZ:U ky dw 9:=Y (O (F (E (H c4)))) Bl
lemma R5:c5 qb 5:=d4 (Y (N (F (E (H c4)))) (a6 t4))
set_option maxHeartbeats 0 in
lemma mM:a5 gl ln lp fx iv zl 11 [] Ng dw=true:=by decide +kernel
lemma Bm:U gl dw 11:=d5 (b9 (O (F (E b8))) (E (H (F f0)))) (I Sm (I Qj (I tT (I tU (I Uk (I tV (I tW (I Sn (I So (I tY (I tZ (I (a9 4087 J1) (I (a9 4087 R5) a4))))))))))))) mM
lemma uA:a3 b7 (B 2039) 14 (B 2039):=h9 h8 i0 (O (J (H (H c4)))) (d8 (N (J (H (H c4)))) Bm)
lemma uB:U qr dr 6:=Y (O (E (H (H c4)))) I5
set_option maxHeartbeats 0 in
lemma mN:a5 ye 570626051 zf gk gn 0x24864922 9 [] Nh ep=true:=by decide +kernel
lemma uC:U ye ep 9:=d5 (N (F (F j2))) (I (d8 (N (E (H (H c4)))) uB) (I (d8 (N (E (H (H c4)))) Sq) (I (d8 (N (F (J (J a8)))) Ad) (I Q3 (I (d8 (N (F (J (J a8)))) Ac) a4))))) mN
lemma uD:U yc ep 10:=d5 (O (J (J j3))) (I uC a4) (E (J p7))
lemma uE:a3 b7 ep 14 ep:=h9 h8 i0 (O (H (H (H c4)))) uD
lemma uF:U nz du 6:=Y (N (H (H (H c4)))) I6
lemma uG:U 477103872 el 7:=Y (O (F (H (H c4)))) J8
lemma Sr:U oo dz 6:=Y (N (F (H (H c4)))) E3
lemma mO:a5 sr 4295016966 10737426824 ik 2080 2147 8 [] Nj eg=true:=by decide +kernel
lemma Ss:U sr eg 8:=d5 (N (J (J j3))) (I (d8 (O (J (F (H c4)))) nK) (I (d8 (O (J (F (H c4)))) Sr) a4)) mO
lemma uH:U 886050100 el 8:=Y (N (J (F (H c4)))) Ss
set_option maxHeartbeats 0 in
lemma mP:a5 oi 614469124 407896376 ga gu 0x218a3 10 [] Nk el=true:=by decide +kernel
lemma uI:U oi el 10:=d5 (O (E (J j3))) (I (d8 (O (E (J (F a8)))) uF) (I uG (I uH a4))) mP
lemma Su:U pl el 10:=Y (O (E (F (H c4)))) uI
lemma uJ:U ou ey 10:=Y (N (E (F (H c4)))) Su
lemma uK:a3 b7 ey 14 ey:=h9 h8 i0 (O (H (F (H c4)))) uJ
lemma Bn:U ml ec 7:=Y (N (H (F (H c4)))) Ay
lemma uL:U ww ec 7:=Y (O (F (F (H c4)))) Ay
lemma Ij:U 2884299 dz 6:=Y (N (F (F (H c4)))) z9
lemma Sv:U zi ec 10:=d5 (N (E (J j3))) (I Bn (I uL (I Q9 (I (d8 (O (J (J (F c4)))) Ij) a4)))) (H (J p7))
lemma uM:U mi ff 10:=Y (N (J (J (F c4)))) Sv
lemma uN:a3 b7 ff 14 ff:=h9 h8 i0 (O (E (J (F c4)))) uM
lemma R6:c5 nz 5:=d4 (Y (N (E (J (F c4)))) (a6 t4))
lemma Bo:c5 uj 5:=d4 (Y (O (H (J (F c4)))) (a6 t4))
lemma Bu:U ph dr 4:=Y (N (H (J (F c4)))) w3
lemma yP:U yv eb 8:=d5 (O (H (J j3))) (I (d8 (O (E (E (J c4)))) Bu) (I (d8 (N (F (E (J b4)))) P2) a4)) (F (J p7))
lemma Bz:U nj ec 8:=Y (O (F (J (F c4)))) yP
lemma kS:a3 gl ec 10 []:=c7 (b9 (O (F (E b8))) (H (H (F f0)))) (I Bz a4) (J (E p7))
lemma fG:U qx dn 4:=Y (N (F (J (F c4)))) w3
set_option maxHeartbeats 0 in
lemma aY:a5 iw rl vs fo jc 0x248e38e4924921 9 [] Fz dn=true:=by decide +kernel
lemma Iw:U iw dn 9:=d5 (b9 (N (F (J b8))) (F (H (F f0)))) (I x5 (I fG (I w3 (I B4 (I Uc (I (a9 4094 t4) (I P6 (I (a9 4094 w6) (I (a9 4094 I4) a4))))))))) aY
lemma kT:a3 gl dn 10 [fy]:=c7 (b9 (O (F (E b8))) (J (F (F f0)))) (I Iw a4) (E (E p7))
lemma kE:a3 gl dn 10 []:=c9 fy (O (J (E (F c4)))) kS (c8 (O (E (F (E c4)))) kT)
set_option maxHeartbeats 0 in
lemma bU:a5 gl ln lp fx jc 0x20863925864924 10 [63] Ht dt=true:=by decide +kernel
lemma kQ:a3 gl dt 10 [63]:=c7 (b9 (O (F (E b8))) (E (F (F f0)))) (I (a9 4063 R5) (I (a9 4063 J2) (I (a9 4063 F1) (I (a9 4063 J4) (I (a9 4063 I4) (I (a9 4063 J1) (I (a9 4063 Au) (I (a9 4063 J3) (I At a4))))))))) bU
set_option maxHeartbeats 0 in
lemma bV:a5 gl ln lp fx iv zk 10 [63,fl] Hy dy=true:=by decide +kernel
lemma kW:a3 gl dy 10 [63,fl]:=c7 (b9 (O (F (E b8))) (H (F (F f0)))) (I (a9 4079 Q8) (I (a9 4079 R5) (I (a9 4079 I8) (I (a9 4079 J2) (I (a9 4079 R6) (I (a9 4079 Bo) (I (a9 4079 J4) (I (a9 4079 J0) (I (a9 4079 E9) (I (a9 4079 J3) (I Qs (I Af (I Sg a4))))))))))))) bV
lemma kY:a3 gl dw 10 [63,fh,fl]:=c7 (b9 (O (F (E b8))) (F (F (F f0)))) (I Sn (I So a4)) (H (E p7))
lemma Iq:U pd dp 8:=Y (N (J (E (F c4)))) Sa
lemma lA:a3 gl dp 10 [63,fp,fh,fl]:=c7 (b9 (O (F (E b8))) (J (J (J f1)))) (I Iq a4) (F (E p7))
abbrev Zw:=j9 gl ln Ib Z
abbrev X8:=u7 gl ln lp fx oy
abbrev Y2:=q9 fx oy wo 10 [63,fp,fh,fl,fq] gl Zw
set_option maxHeartbeats 0 in
lemma Zg:(Y2.take 4).all (X8 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zh:(Y2.drop 4).all (X8 10)=true:=by decide +kernel
lemma bW:Y2.all (X8 10)=true:=S3 Zg Zh
lemma lB:a3 gl Z 10 [63,fp,fh,fl,fq]:=c7 (b9 (O (F (E b8))) (E (J (J f1)))) (I (a6 Q8) (I (a6 R5) (I (a6 w6) (I (a6 I8) (I (a6 t4) (I (a6 J2) (I (a6 F1) (I (a6 B3) (I (a6 R6) (I (a6 Bo) (I (a6 J4) (I (a6 Ak) (I (a6 J0) (I (a6 E9) (I (a6 I4) (I (a6 J1) (I (a6 Au) (I (a6 J3) a4)))))))))))))))))) bW
lemma kZ:a3 gl Z 10 [63,fp,fh,fl]:=c9 fq (N (J (E (E a8)))) lA (c8 (O (E (E (F c4)))) lB)
lemma kX:a3 gl Z 10 [63,fh,fl]:=c9 fp (N (F (H (E a8)))) kY (c8 (N (E (E (F c4)))) kZ)
lemma kR:a3 gl Z 10 [63,fl]:=c9 fh (N (H (J (E a8)))) kW (c8 (O (H (E (F c4)))) kX)
lemma kF:a3 gl Z 10 [63]:=c9 fl (N (J (F (E a8)))) kQ (c8 (N (H (E (F c4)))) kR)
lemma kG:a3 gl Z 10 []:=c9 63 (N (J (J (E a8)))) kE (c8 (O (F (E (J a8)))) kF)
lemma Bp:c5 gl 10:=d4 (k6 kG)
lemma A0:c5 ko 9:=d4 (Y (O (F (E (F c4)))) (a6 Ra))
lemma uO:a3 gf dt 11 []:=c7 (b9 (N (F (E b8))) (H (J (J f1)))) (I Pv a4) (J (H p7))
lemma Bq:U gy dy 8:=Y (N (F (E (F c4)))) Ai
lemma uQ:U rp ec 8:=d5 (N (H (J j3))) (I Bn a4) (E (H p7))
lemma uR:a3 gx ec 9 []:=c7 (b9 (J (H b8)) (F (J (J f1)))) (I uQ a4) (H (H p7))
lemma uS:a3 gx en 9 [fy]:=c7 (b9 (J (H b8)) (J (E (J f1)))) (I (d8 (O (H (F (H a8)))) w4) (I (d8 (N (H (F (H a8)))) Z6) (I (a9 3838 J1) a4))) (F (H p7))
lemma Sw:U my dz 6:=Y (O (J (H (F c4)))) E3
lemma Sx:U pm ed 8:=d5 (O (F (J j3))) (I (d8 (N (J (H (F c4)))) Sw) a4) (J (F p7))
lemma uT:U 15036112910 ef 8:=Y (O (E (H (F c4)))) Sx
lemma uU:a3 gx ef 9 [fk,fy]:=c7 (b9 (J (H b8)) (E (E (J f1)))) (I uT a4) (E (F p7))
lemma uV:U 7987230 ea 7:=d5 (N (F (J j3))) (I Rm a4) (H (F p7))
lemma uW:U nj er 7:=Y (N (E (H (F c4)))) uV
lemma mQ:a5 gx ro qj fo gw 0x8a1921 9 [fq,fk,fy] Nt er=true:=by decide +kernel
lemma uX:a3 gx er 9 [fq,fk,fy]:=c7 (b9 (J (H b8)) (H (E (J f1)))) (I (d8 (O (E (F (H b4)))) w4) (I (d8 (O (E (F (H b4)))) z7) (I uW (I (a9 4030 Bf) a4)))) mQ
set_option maxHeartbeats 0 in
lemma mR:a5 gx ro qj fo gw 0x8e2921 9 [fm,fq,fk,fy] Nu dn=true:=by decide +kernel
lemma uY:a3 gx dn 9 [fm,fq,fk,fy]:=c7 (b9 (J (H b8)) (F (E (J f1)))) (I w4 (I z7 (I Aw (I (a9 4094 F1) a4)))) mR
lemma uZ:a3 gx dn 9 [fq,fk,fy]:=c9 fm (O (H (H (F c4)))) uX (c8 (N (H (H (F c4)))) uY)
lemma vA:a3 gx dn 9 [fk,fy]:=c9 fq (O (F (H (F c4)))) uU (c8 (N (F (H (F c4)))) uZ)
lemma vB:a3 gx dn 9 [fy]:=c9 fk (O (J (F (F c4)))) uS (c8 (N (J (F (F c4)))) vA)
lemma vC:a3 gx dn 9 []:=c9 fy (O (J (E (F c4)))) uR (c8 (O (E (F (E c4)))) vB)
lemma Br:U gx dn 9:=k6 vC
lemma R7:U oe dq 9:=Y (O (E (F (F c4)))) Br
lemma vD:U 42540625920 dy 9:=Y (N (E (F (F c4)))) R7
lemma vE:a3 gf dy 11 [fl]:=c7 (b9 (N (F (E b8))) (J (H (J f1)))) (I Bq (I vD a4)) (F (F p7))
lemma vF:U ju ei 8:=Y (O (H (F (F c4)))) R4
lemma Sy:a3 gb ei 9 []:=c7 (b9 (E (H b8)) (E (H (J f1)))) (I vF a4) (J (J p8))
lemma Sz:U kr ej 7:=Y (N (H (F (F c4)))) Z7
lemma vG:a3 gb ej 9 [fu]:=c7 (b9 (E (H b8)) (H (H (J f1)))) (I Sz a4) (E (J p8))
lemma vH:U 391999488 eh 8:=Y (O (F (F (F c4)))) Sx
lemma vI:a3 gb eh 9 [fu,fh]:=c7 (b9 (E (H b8)) (F (H (J f1)))) (I vH a4) (H (J p8))
lemma Ta:U kr ee 7:=Y (N (F (F (F c4)))) Ue
lemma vJ:a3 gb ee 9 [fu,fp,fh]:=c7 (b9 (E (H b8)) (J (F (J f1)))) (I Ta a4) (F (J p8))
set_option maxHeartbeats 0 in
lemma mS:a5 gb jn jm fo gu 0x228e3 9 [4032,fu,fp,fh] Oa dq=true:=by decide +kernel
lemma vK:a3 gb dq 9 [4032,fu,fp,fh]:=c7 (b9 (E (H b8)) (E (F (J f1)))) (I (a9 4031 E2) (I (a9 4031 E4) (I E3 a4))) mS
lemma vL:a3 gb dq 9 [fu,fp,fh]:=c9 4032 (N (E (J (F b4)))) vJ (c8 (O (J (J (J c0)))) vK)
lemma vM:a3 gb dq 9 [fu,fh]:=c9 fp (N (F (F (H b4)))) vI (c8 (N (J (J (J c0)))) vL)
lemma vN:a3 gb dq 9 [fu]:=c9 fh (N (F (H (F a8)))) vG (c8 (O (E (J (J c0)))) vM)
lemma vO:a3 gb dq 9 []:=c9 fu (N (H (J (F b4)))) Sy (c8 (O (E (F (J b4)))) vN)
lemma R8:U gb dq 9:=k6 vO
lemma Tb:U je dv 9:=Y (N (E (J (J c0)))) R8
lemma vQ:U je dw 9:=Y (O (H (J (J c0)))) Tb
lemma vR:U mq dw 10:=d5 (O (J (E j3))) (I vQ a4) (J (E p8))
lemma vS:a3 ic ek 9 []:=c7 (b9 (H (H b8)) (H (F (J f1)))) (I Z7 a4) (E (E p8))
lemma vT:a3 ic ej 9 [fl]:=c7 (b9 (H (H b8)) (F (F (J f1)))) (I Sz a4) (H (E p8))
lemma Tc:U ip ed 7:=Y (N (H (J (J c0)))) Bd
lemma vU:U ie eh 7:=Y (O (F (J (J c0)))) Tc
lemma vV:a3 ic eh 9 [fh,fl]:=c7 (b9 (H (H b8)) (J (J (E f1)))) (I vU a4) (F (E p8))
lemma vW:a3 ic ee 9 [fp,fh,fl]:=c7 (b9 (H (H b8)) (E (J (E f1)))) (I Ta a4) (J (H p8))
lemma Td:U yz dq 4:=Y (N (F (J (J c0)))) Ch
set_option maxHeartbeats 0 in
lemma mT:a5 ic rn qe jw gu 0x22924 9 [4032,fp,fh,fl] Og dq=true:=by decide +kernel
lemma vX:a3 ic dq 9 [4032,fp,fh,fl]:=c7 (b9 (H (H b8)) (H (J (E f1)))) (I Td (I Ch (I B5 a4))) mT
lemma vY:a3 ic dq 9 [fp,fh,fl]:=c9 4032 (N (E (J (F b4)))) vW (c8 (O (J (E (J c0)))) vX)
lemma vZ:a3 ic dq 9 [fh,fl]:=c9 fp (N (F (F (H b4)))) vV (c8 (N (J (E (J c0)))) vY)
lemma wA:a3 ic dq 9 [fl]:=c9 fh (N (F (H (F a8)))) vT (c8 (O (E (E (J c0)))) vZ)
lemma wB:a3 ic dq 9 []:=c9 fl (N (J (J (F b4)))) vS (c8 (O (E (F (E a8)))) wA)
lemma wC:U ic dq 9:=k6 wB
lemma Te:U mm dq 10:=d5 (N (J (E j3))) (I wC a4) (E (H p8))
lemma wD:U kc dw 10:=Y (N (E (E (J c0)))) Te
lemma wE:a3 gf dw 11 [fh,fl]:=c7 (b9 (N (F (E b8))) (F (J (E f1)))) (I vR (I wD a4)) (H (H p8))
lemma wF:U gb dp 9:=d5 (b9 (E (H b8)) (J (E (E f1)))) (I S1 a4) (F (H p8))
lemma wG:a3 gb eb 9 [fm]:=m5 [fm] (d8 (N (F (E (J b4)))) wF)
lemma wH:a3 gb ea 9 [fm,fq]:=c7 (b9 (E (H b8)) (E (E (E f1)))) (I R4 a4) (J (F p8))
lemma wI:U ju es 8:=Y (O (H (E (J c0)))) R4
lemma wJ:a3 gb es 9 [fm,fq,fk]:=c7 (b9 (E (H b8)) (H (E (E f1)))) (I wI a4) (E (F p8))
lemma Bs:U qc dr 7:=d5 (O (E (E j3))) (I R3 a4) (H (F p8))
lemma Bt:U ju dr 7:=Y (N (H (E (J c0)))) Bs
lemma Tf:U gy dr 7:=Y (O (F (E (J c0)))) Qf
set_option maxHeartbeats 0 in
lemma mU:a5 gb jn jm fo gn 0x219248e1 9 [fm,fq,fk,fj] On dr=true:=by decide +kernel
lemma wK:a3 gb dr 9 [fm,fq,fk,fj]:=c7 (b9 (E (H b8)) (F (E (E f1)))) (I Bt (I R3 (I Bu (I R1 (I Tf a4))))) mU
lemma wL:a3 gb dr 9 [fm,fq,fk]:=c9 fj (N (F (E (J c0)))) wJ (c8 (N (F (H (F b4)))) wK)
lemma wM:a3 gb dr 9 [fm,fq]:=c9 fk (O (J (H (J c0)))) wH (c8 (N (J (H (J c0)))) wL)
lemma wN:a3 gb dr 9 [fm]:=c9 fq (O (E (H (J c0)))) wG (c8 (N (E (H (J c0)))) wM)
lemma wO:a3 gb dr 9 []:=c9 fm (O (H (H (J c0)))) Sy (c8 (N (F (H (J c4)))) wN)
lemma wP:U gb dr 9:=k6 wO
lemma Tg:U kc dr 10:=d5 (N (E (E j3))) (I wP a4) (F (F p8))
lemma wQ:U 39738300736 dr 7:=Y (N (H (H (J c0)))) x5
lemma wR:U 56720834560 dr 7:=Y (O (F (H (J c0)))) w4
lemma wS:U xe dn 5:=d5 (O (H (E j3))) a4 (J (J p9))
lemma wT:U 835132480 dr 5:=Y (N (F (H (J c0)))) wS
lemma Th:c5 vm 6:=d4 (Y (O (J (F (J c0)))) (a6 Q7))
lemma wU:U nh du 8:=d5 (N (H (E j3))) (I Qa (I (a9 3839 I9) (I Z6 a4))) (E (J p9))
lemma wV:U 56922427445 dr 8:=Y (N (J (F (J c0)))) wU
lemma wW:U 57797729600 dr 8:=Y (O (E (F (J c0)))) wV
set_option maxHeartbeats 0 in
lemma mV:a5 mq xh qa fr gv 0x218e48a28a2 10 [] Os dr=true:=by decide +kernel
lemma wX:U mq dr 10:=d5 (O (F (E j3))) (I Bs (I Bt (I wQ (I wR (I wT (I (a9 4091 Th) (I wW a4))))))) mV
lemma wY:a3 gf dr 11 [fp,fh,fl]:=c7 (b9 (N (F (E b8))) (J (H (E f1)))) (I Tg (I wX a4)) (H (J p9))
lemma wZ:U kc dv 10:=Y (N (E (F (J c0)))) Te
lemma xA:a3 gf dv 11 [fu,fp,fh,fl]:=c7 (b9 (N (F (E b8))) (E (H (E f1)))) (I Tb (I wZ a4)) (F (J p9))
lemma xB:U mm dx 10:=Y (O (H (F (J c0)))) Tg
lemma xC:a3 gf dx 11 [4032,fu,fp,fh,fl]:=c7 (b9 (N (F (E b8))) (H (H (E f1)))) (I xB a4) (J (E p9))
lemma Ti:U gb ds 9:=Y (N (H (F (J c0)))) R8
lemma xD:a3 gf ds 11 [4032,fu,fp,fh,fl,ft]:=c7 (b9 (N (F (E b8))) (F (H (E f1)))) (I Ti a4) (E (E p9))
lemma xE:a3 gf dq 11 [4032,fu,fp,fh,fl,fj,ft]:=c7 (b9 (N (F (E b8))) (J (F (E f1)))) (I R8 a4) (H (E p9))
lemma xF:a3 gf dp 11 [4032,fu,fp,fh,fl,fm,fj,ft]:=c7 (b9 (N (F (E b8))) (E (F (E f1)))) (I S1 a4) (F (E p9))
lemma xG:U mr du 8:=Y (O (F (F (J c0)))) Ah
lemma xH:a3 gf du 11 [4032,fu,fp,fh,fl,fm,fq,fj,ft]:=c7 (b9 (N (F (E b8))) (H (F (E f1)))) (I xG a4) (J (H p9))
lemma Bv:c5 li 5:=d4 (Y (N (F (F (J c0)))) (a6 s1))
lemma xI:a3 gb du 8 []:=c7 (b9 (E (H b8)) (F (F (E f1)))) (I R0 (I (a9 3839 Un) a4)) (E (H p9))
lemma xJ:a3 gb ds 8 [fk]:=c7 (b9 (E (H b8)) (J (J (H f1)))) (I Q1 a4) (H (H p9))
lemma xK:a3 gb dp 8 [fk,fj]:=c7 (b9 (E (H b8)) (E (J (H f1)))) (I S0 (I (a9 3967 E4) a4)) (F (H p9))
lemma xL:a3 gb dy 8 [fq,fk,fj]:=c7 (b9 (E (H b8)) (H (J (H f1)))) (I (a9 4079 E2) a4) (J (F p9))
lemma Bw:U oh dq 7:=Y (O (J (J (E c0)))) Q1
lemma xM:a3 gb dq 8 [fh,fq,fk,fj]:=c7 (b9 (E (H b8)) (F (J (H f1)))) (I Bw a4) (E (F p9))
lemma xN:a3 gb Z 8 [fh,fm,fq,fk,fj]:=c7 (b9 (E (H b8)) (J (E (H f1)))) (I (a6 E2) (I (a6 Bv) (I (a6 K3) (I (a6 g5) (I (a6 E4) a4))))) (H (F p9))
lemma xO:a3 gb Z 8 [fh,fq,fk,fj]:=c9 fm (N (F (J (E a8)))) xM (c8 (N (J (J (E c0)))) xN)
lemma xP:a3 gb Z 8 [fq,fk,fj]:=c9 fh (N (H (J (E a8)))) xL (c8 (O (E (J (E c0)))) xO)
lemma xQ:a3 gb Z 8 [fk,fj]:=c9 fq (N (J (E (E a8)))) xK (c8 (N (E (J (E c0)))) xP)
lemma xR:a3 gb Z 8 [fk]:=c9 fj (N (E (E (E a8)))) xJ (c8 (O (H (J (E c0)))) xQ)
lemma xS:a3 gb Z 8 []:=c9 fk (O (E (H (E a8)))) xI (c8 (N (H (J (E c0)))) xR)
lemma Tj:c5 gb 8:=d4 (k6 xS)
lemma xT:c5 je 8:=d4 (Y (O (F (J (E c0)))) (a6 Tj))
lemma Tk:c5 ms 5:=d4 (Y (N (F (J (E c0)))) (a6 Q5))
set_option maxHeartbeats 0 in
lemma mW:a5 gf km js fw ll 0x8a29659659228a5 11 [4032,fu,fp,fh,fl,fm,fq,fk,fj,ft] Pg Z=true:=by decide +kernel
lemma xU:a3 gf Z 11 [4032,fu,fp,fh,fl,fm,fq,fk,fj,ft]:=c7 (b9 (N (F (E b8))) (E (E (H f1)))) (I (a6 Bv) (I (a6 xT) (I (a6 Tj) (I (a6 Th) (I (a6 g5) (I (a6 E4) (I (a6 Tk) (I (a6 E2) (I (a6 Q6) (I (a6 Av) a4)))))))))) mW
lemma xV:a3 gf Z 11 [4032,fu,fp,fh,fl,fm,fq,fj,ft]:=c9 fk (O (E (H (E a8)))) xH (c8 (O (J (E (E c0)))) xU)
lemma xW:a3 gf Z 11 [4032,fu,fp,fh,fl,fm,fj,ft]:=c9 fq (N (J (E (E a8)))) xF (c8 (N (J (E (E c0)))) xV)
lemma xX:a3 gf Z 11 [4032,fu,fp,fh,fl,fj,ft]:=c9 fm (N (F (J (E a8)))) xE (c8 (O (E (E (E c0)))) xW)
lemma xY:a3 gf Z 11 [4032,fu,fp,fh,fl,ft]:=c9 fj (N (E (E (E a8)))) xD (c8 (N (E (E (E c0)))) xX)
lemma xZ:a3 gf Z 11 [4032,fu,fp,fh,fl]:=c9 ft (N (H (E (E a8)))) xC (c8 (O (H (E (E c0)))) xY)
lemma yA:a3 gf Z 11 [fu,fp,fh,fl]:=c9 4032 (N (E (J (E a8)))) xA (c8 (N (H (E (E c0)))) xZ)
lemma yB:a3 gf Z 11 [fp,fh,fl]:=c9 fu (N (H (H (E a8)))) wY (c8 (O (F (E (E c0)))) yA)
lemma yC:a3 gf Z 11 [fh,fl]:=c9 fp (N (F (H (E a8)))) wE (c8 (N (J (E (J c0)))) yB)
lemma yD:a3 gf Z 11 [fl]:=c9 fh (N (H (J (E a8)))) vE (c8 (O (E (E (J c0)))) yC)
lemma yE:a3 gf Z 11 []:=c9 fl (N (J (F (E a8)))) uO (c8 (O (E (F (E a8)))) yD)
lemma Bx:c5 gf 11:=d4 (k6 yE)
lemma By:U sx dn 6:=Y (N (F (E (E c0)))) u8
lemma yF:a3 ib fa 9 []:=c7 (b9 (O (F (H b8))) (H (E (H f1)))) (I (d8 (O (J (H (E c0)))) u8) (I (d8 (O (J (H (E c0)))) By) (I (a9 3070 E0) a4))) (F (F p9))
lemma yG:U sx en 7:=Y (N (J (H (E c0)))) J8
lemma yH:a3 ib en 9 [fj]:=c7 (b9 (O (F (H b8))) (F (E (H f1)))) (I yG a4) (J (J q0))
lemma yI:U lf ef 7:=Y (O (E (H (E c0)))) J8
lemma yJ:a3 ib ef 9 [fk,fj]:=c7 (b9 (O (F (H b8))) (J (H (H f1)))) (I yI a4) (E (J q0))
set_option maxHeartbeats 0 in
lemma mX:a5 ib tm sg gi gn 0x238e48a2 9 [fq,fk,fj] Pk dn=true:=by decide +kernel
lemma yK:a3 ib dn 9 [fq,fk,fj]:=c7 (b9 (O (F (H b8))) (E (H (H f1)))) (I By (I u8 (I Cf (I (a9 4094 E0) (I (a9 4094 F1) a4))))) mX
lemma yL:a3 ib dn 9 [fk,fj]:=c9 fq (O (F (H (F c4)))) yJ (c8 (N (E (J (E c0)))) yK)
lemma yM:a3 ib dn 9 [fj]:=c9 fk (O (J (F (F c4)))) yH (c8 (N (E (H (E c0)))) yL)
lemma yN:a3 ib dn 9 []:=c9 fj (O (H (H (E c0)))) yF (c8 (N (H (H (E c0)))) yM)
lemma yO:U ib dn 9:=k6 yN
lemma yQ:U pm eb 8:=Y (O (F (H (E c0)))) Bz
lemma yR:U ji eb 9:=d5 (b9 (N (F (H b8))) (H (H (H f1)))) (I yQ a4) (H (J q0))
lemma Ca:U so dz 9:=Y (N (F (H (E c0)))) yO
lemma Cb:U ld dp 7:=Y (O (J (F (E c0)))) Bw
lemma yS:U 11995754507 dp 7:=Y (N (J (F (E c0)))) Cb
lemma Tl:U wi eg 8:=Y (O (E (F (E c0)))) Ss
lemma yT:U ji eg 9:=d5 (b9 (N (F (H b8))) (F (H (H f1)))) (I Tl a4) (F (J q0))
lemma yU:a3 gz eg 10 []:=c7 (b9 (J (F b8)) (J (F (H f1)))) (I yT a4) (J (E q0))
lemma Cc:U ut eg 8:=Y (N (E (F (E c0)))) Bk
lemma yV:U qh ea 8:=Y (O (H (F (E c0)))) Cc
lemma yW:U ni ea 9:=d5 (N (F (E j3))) (I yV a4) (E (E q0))
lemma yX:a3 gz ea 10 [fy]:=c7 (b9 (J (F b8)) (E (F (H f1)))) (I yW a4) (H (E q0))
lemma yY:a3 gz eb 10 [fk,fy]:=c7 (b9 (J (F b8)) (H (F (H f1)))) (I yR a4) (F (E q0))
lemma yZ:U 7635496960 ei 8:=Y (N (H (F (E c0)))) Tl
lemma zA:a3 gz ei 10 [fq,fk,fy]:=c7 (b9 (J (F b8)) (F (F (H f1)))) (I yZ a4) (J (H q0))
lemma zB:U ji dr 8:=d5 (b9 (N (F (H b8))) (J (J (F f1)))) (I R1 (I (a9 4091 Bh) a4)) (E (H q0))
lemma Cd:U mb dr 7:=Y (O (F (F (E c0)))) x5
lemma zC:U qh dr 7:=Y (N (F (F (E c0)))) x5
set_option maxHeartbeats 0 in
lemma mY:a5 gz rm qi fr gn 0x228a1964 10 [fm,fq,fk,fy] Pu dr=true:=by decide +kernel
lemma zD:a3 gz dr 10 [fm,fq,fk,fy]:=c7 (b9 (J (F b8)) (E (J (F f1)))) (I (a9 4091 Bh) (I R1 (I zB (I Cd (I zC a4))))) mY
lemma zE:a3 gz dr 10 [fq,fk,fy]:=c9 fm (O (H (H (J c0)))) zA (c8 (N (H (H (F c4)))) zD)
lemma zF:a3 gz dr 10 [fk,fy]:=c9 fq (O (E (H (J c0)))) yY (c8 (N (F (H (F c4)))) zE)
lemma zG:a3 gz dr 10 [fy]:=c9 fk (O (J (H (J c0)))) yX (c8 (N (J (F (F c4)))) zF)
lemma cF:a3 gz dr 10 []:=c9 fy (O (J (J (H c0)))) yU (c8 (O (E (F (E c4)))) zG)
lemma Ic:U gz dr 10:=k6 cF
lemma cG:U 51266718656 dx 10:=Y (N (J (J (H c0)))) Ic
lemma Id:U oq dx 9:=Y (O (E (J (H c0)))) Ca
lemma cH:U oq dv 9:=Y (N (E (J (H c0)))) Id
lemma cI:U sw dp 9:=Y (O (H (J (H c0)))) Bl
lemma cJ:c5 sw 8:=d4 (Y (N (H (J (H c0)))) (a6 J4))
lemma Ie:c5 pl 8:=d4 (Y (O (F (J (H c0)))) (a6 J3))
lemma H8:c5 pb 8:=d4 (Y (N (F (J (H c0)))) (a6 Ie))
lemma Y3:c5 ru 8:=d4 (Y (O (J (E (H c0)))) (a6 H8))
lemma If:c5 oi 8:=d4 (Y (N (J (E (H c0)))) (a6 Y3))
lemma cK:U 9177315 dx 6:=Y (O (E (E (H c0)))) E3
lemma Y4:U uh dx 9:=Y (N (E (E (H c0)))) R7
lemma Ig:U it dx 9:=Y (O (H (E (H c0)))) B1
lemma Ii:U 6815770 dz 4:=Y (N (H (E (H c0)))) Ci
set_option maxHeartbeats 0 in
lemma aJ:a5 uo 35915267 424149208 fo gn 0x22923862 9 [] Ey dz=true:=by decide +kernel
lemma Ik:U uo dz 9:=d5 (O (J (H j3))) (I Ih (I Qf (I (a9 3583 E9) (I Ii (I Ij a4))))) aJ
lemma cL:U kx dx 9:=Y (O (F (E (H c0)))) Ik
abbrev Er:=j9 b7 ir Ez dx
abbrev Zy:=u7 b7 ir jr fs jc
abbrev bY:List g7:=[⟨0,Nat.sub 0x248e4927962923 (f6 Er),Er⟩]
set_option maxHeartbeats 0 in
lemma aK:bY.all (Zy 14)=true:=by decide +kernel
lemma cM:a3 b7 dx 14 dx:=x8 (b9 (O (E (F b8))) (H (J (F f1)))) (I (a9 2047 Bp) (I (a9 2047 A0) (I (a9 2047 Bx) (I Qp (I cK (I Y4 (I Ig (I cG (I cL a4))))))))) aK
lemma cN:a3 b7 fd 14 fd:=h9 h8 i0 (N (F (E (H c0)))) (d8 (O (J (H (H c0)))) E5)
lemma cO:U wz ds 6:=Y (N (J (H (H c0)))) I5
lemma cP:U ph ds 4:=Y (O (E (H (H c0)))) Z2
lemma cQ:U 7188507 dn 7:=d5 (N (J (H j3))) a4 (H (H q0))
lemma Il:U sy dn 9:=d5 (O (E (H j3))) (I u8 (I E1 (I cQ (I Qe a4)))) (F (H q0))
lemma cR:U pg ds 9:=Y (N (E (H (H c0)))) Il
set_option maxHeartbeats 0 in
lemma aL:a5 xv 581176832 s5 rg gu 0x24920 9 [] Fc dy=true:=by decide +kernel
lemma cS:U xv dy 9:=d5 (N (E (H j3))) (I Ck (I Qu (I Af a4))) aL
lemma cT:U 357913941 ds 9:=Y (O (H (H (H c0)))) cS
lemma aM:a5 qz 33887235 289939664 rg gn 0x208a48e4 9 [] Fd dp=true:=by decide +kernel
lemma cU:U qz dp 9:=d5 (O (H (H j3))) (I P3 (I (a9 3967 t1) (I z8 (I Sp (I S1 a4))))) aM
lemma cV:U qz ds 9:=Y (N (H (H (H c0)))) cU
set_option maxHeartbeats 0 in
lemma aO:a5 od 101012487 290988496 fx pa 0x218618618e29a68e4 11 [] Fe ds=true:=by decide +kernel
lemma D6:U od ds 11:=d5 (N (H (H j3))) (I cO (I (a9 3071 R2) (I Qi (I cP (I Qq (I Q1 (I cR (I Aa (I cT (I cV (I Ti a4))))))))))) aO
lemma cW:a3 b7 (B 3055) 14 (B 3055):=h9 h8 i0 (O (F (H (H c0)))) (d8 (N (F (H (H c0)))) D6)
lemma cX:a3 b7 fb 14 fb:=h9 h8 i0 (O (J (F (H c0)))) (d8 (N (J (F (H c0)))) D6)
lemma cY:a3 b7 es 14 es:=h9 h8 i0 (O (E (F (H c0)))) (d8 (N (E (F (H c0)))) D6)
lemma cZ:a3 b7 (B 3069) 14 (B 3069):=h9 h8 i0 (O (H (F (H c0)))) (d8 (N (H (F (H c0)))) D6)
lemma dB:a3 b7 fa 14 fa:=h9 h8 i0 (O (F (F (H c0)))) (d8 (N (F (F (H c0)))) D6)
lemma dC:U yu ds 12:=d5 (O (F (H j3))) (I D6 a4) (J (F q0))
lemma dD:a3 b7 ds 14 ds:=h9 h8 i0 (O (J (J (F c0)))) dC
lemma Im:U ib dz 9:=Y (N (J (J (F c0)))) Id
lemma In:U wh dz 9:=Y (O (E (J (F c0)))) Aa
lemma dE:U kx ds 9:=d5 (N (F (H j3))) (I Z9 a4) (E (F q0))
lemma dF:U 31146116957 dt 9:=Y (N (E (J (F c0)))) dE
lemma dG:U np dz 7:=Y (O (H (J (F c0)))) Cb
lemma dH:U vz ex 7:=d5 (O (J (F j3))) a4 (H (F q0))
set_option maxHeartbeats 0 in
lemma aP:a5 vy 2360835 28995748056 gi gu 0x21921 9 [] Fi ex=true:=by decide +kernel
lemma dI:U vy ex 9:=d5 (N (J (F j3))) (I (d8 (N (H (J (F c0)))) dG) (I (d8 (N (H (J (F c0)))) Ii) (I dH a4))) aP
abbrev Es:=j9 b7 ir Fj ex
abbrev Zz:=u7 b7 ir jr fs jj
abbrev bZ:List g7:=[⟨0,Nat.sub 0x924924923 (f6 Es),Es⟩]
lemma aQ:bZ.all (Zz 14)=true:=by decide +kernel
lemma dJ:a3 b7 ex 14 ex:=x8 (b9 (O (E (F b8))) (F (J (F f1)))) (I (a9 3551 Bp) (I (d8 (N (H (J (F c0)))) Im) (I (d8 (N (H (J (F c0)))) Ca) (I (d8 (N (H (J (F c0)))) In) (I (d8 (O (F (J (F c0)))) dF) (I dI a4)))))) aQ
lemma dK:U pb ec 10:=d5 (O (E (F j3))) (I Bn (I Q9 (I (d8 (N (F (J (F c0)))) u8) (I (d8 (N (F (J (F c0)))) By) a4)))) (F (F q0))
lemma Io:U mt eb 10:=Y (O (J (E (F c0)))) dK
lemma dL:U s3 fe 10:=Y (N (J (E (F c0)))) Io
lemma dM:a3 b7 fe 14 fe:=h9 h8 i0 (O (E (E (F c0)))) dL
lemma dN:a3 b7 (B 3575) 14 (B 3575):=h9 h8 i0 (N (E (E (F c0)))) (d8 (O (H (E (F c0)))) Bm)
lemma dP:U gm eg 11:=d5 (b9 (N (E (E b8))) (J (E (F f1)))) (I (d8 (N (H (E (F c0)))) Ba) (I (d8 (O (J (F (H c4)))) Sw) (I (d8 (O (J (F (H c4)))) Sr) (I (d8 (N (H (E (F c0)))) J6) (I Cc a4))))) (J (J p0))
lemma dQ:a3 b7 eg 14 eg:=h9 h8 i0 (O (F (E (F c0)))) dP
lemma dR:U jt ed 10:=d5 (N (E (F j3))) (I J8 (I Tc (I Bd (I Rw (I Rv a4))))) (E (J p0))
lemma dS:a3 b7 ed 14 ed:=h9 h8 i0 (N (F (E (F c0)))) dR
lemma dT:a3 b7 ec 14 ec:=h9 h8 i0 (O (J (H (F c0)))) Sv
lemma dU:U 357827925 dv 8:=Y (N (J (H (F c0)))) Bq
lemma dV:a3 gr dv 10 []:=c7 (b9 (N (E (F b8))) (E (E (F f1)))) (I dU (I Rx a4)) (H (J p0))
lemma dW:a3 gr dw 10 [4032]:=c7 (b9 (N (E (F b8))) (H (E (F f1)))) (I (a9 4087 A0) (I Sm a4)) (F (J p0))
lemma Ip:U yw dy 8:=Y (O (E (H (F c0)))) Ck
lemma dX:a3 gr dy 10 [4032,fp]:=c7 (b9 (N (E (F b8))) (F (E (F f1)))) (I Ip (I (a9 4079 A0) a4)) (J (E p0))
lemma dY:U ww dn 6:=Y (N (E (H (F c0)))) I6
lemma dZ:U ig dn 9:=d5 (b9 (H (E b8)) (J (H (F f1)))) (I (a9 4094 R6) (I Q4 (I Rq (I dY a4)))) (E (E p0))
lemma eA:a3 gr dn 10 [4032,fp,fh]:=c7 (b9 (N (E (F b8))) (E (H (F f1)))) (I dZ (I (a9 4094 A0) a4)) (H (E p0))
lemma eB:c5 7604061 7:=d4 (Y (O (H (H (F c0)))) (a6 F0))
set_option maxHeartbeats 0 in
lemma aR:a5 gr s2 mu fx gn 0x248218a2 10 [63,4032,fp,fh] Fs Z=true:=by decide +kernel
lemma eC:a3 gr Z 10 [63,4032,fp,fh]:=c7 (b9 (N (E (F b8))) (H (H (F f1)))) (I (a6 Sf) (I (a6 eB) (I (a6 If) (I (a6 A0) (I (a6 J0) a4))))) aR
lemma eD:a3 gr Z 10 [4032,fp,fh]:=c9 63 (N (J (J (E a8)))) eA (c8 (N (H (H (F c0)))) eC)
lemma eE:a3 gr Z 10 [4032,fp]:=c9 fh (N (H (J (E a8)))) dX (c8 (O (F (H (F c0)))) eD)
lemma eF:a3 gr Z 10 [4032]:=c9 fp (N (F (H (E a8)))) dW (c8 (N (F (H (F c0)))) eE)
lemma eG:a3 gr Z 10 []:=c9 4032 (N (E (J (E a8)))) dV (c8 (O (J (F (F c0)))) eF)
lemma D7:c5 gr 10:=d4 (k6 eG)
lemma Y5:c5 jq 10:=d4 (Y (N (J (F (F c0)))) (a6 D7))
lemma eH:U gg dz 9:=Y (O (E (F (F c0)))) J7
abbrev Et:=j9 b7 ir Ft dz
abbrev aA:=u7 b7 ir jr fs gv
abbrev cA:List g7:=[⟨0,Nat.sub 0x249248e3924 (f6 Et),Et⟩]
lemma aS:cA.all (aA 14)=true:=by decide +kernel
lemma eI:a3 b7 dz 14 dz:=x8 (b9 (O (E (F b8))) (F (H (F f1)))) (I Ca (I Rz (I (a9 3583 D7) (I (a9 3583 Y5) (I Im (I eH (I In a4))))))) aS
lemma eJ:a3 b7 fc 14 fc:=h9 h8 i0 (N (E (F (F c0)))) (d8 (O (H (F (F c0)))) E5)
lemma eK:a3 b7 el 14 el:=h9 h8 i0 (N (H (F (F c0)))) Su
lemma eL:U il dp 9:=Y (O (F (F (F c0)))) Rr
set_option maxHeartbeats 0 in
lemma aT:a5 jq 581176835 424149240 fx jc 0x258618a2923863 11 [] Fu dp=true:=by decide +kernel
lemma D8:U jq dp 11:=d5 (O (H (F j3))) (I (a9 3967 Ag) (I Ae (I (a9 3967 Sb) (I Qx (I Ah (I Iq (I cI (I eL (I (a9 3967 Bo) a4))))))))) aT
lemma O6:U gr du 11:=Y (N (F (F (F c0)))) D8
lemma eM:a3 b7 ew 14 ew:=h9 h8 i0 (J (J (J d7))) (d8 (E (J (J d7))) O6)
lemma eN:a3 b7 ea 14 ea:=h9 h8 i0 (H (J (J d7))) Sl
lemma eO:a3 b7 eo 14 eo:=h9 h8 i0 (O (F (J (J d7)))) (d8 (N (F (J (J d7)))) O6)
lemma eP:a3 b7 en 14 en:=h9 h8 i0 (J (E (J d7))) (d8 (N (H (F (H a8)))) O6)
lemma eQ:a3 b7 du 14 du:=h9 h8 i0 (O (E (E (J d7)))) O6
lemma eR:a3 b7 ez 14 ez:=h9 h8 i0 (N (E (E (J d7)))) (d8 (O (J (J (H b4)))) E5)
lemma eS:a3 b7 ev 14 ev:=h9 h8 i0 (H (E (J d7))) (d8 (O (F (E (J d7)))) D8)
lemma eT:a3 b7 em 14 em:=h9 h8 i0 (N (F (E (J d7)))) (d8 (J (H (J d7))) D8)
lemma eU:a3 b7 eb 14 eb:=h9 h8 i0 (O (E (H (J d7)))) Io
lemma eV:a3 b7 eu 14 eu:=h9 h8 i0 (N (E (H (J d7)))) (d8 (H (H (J d7))) D8)
lemma eW:a3 b7 ef 14 ef:=h9 h8 i0 (O (F (H (J d7)))) (d8 (O (H (H (H b4)))) D8)
lemma eX:a3 b7 dp 14 dp:=h9 h8 i0 (N (F (H (J d7)))) D8
lemma eY:a3 b7 ek 14 ek:=h9 h8 i0 (J (F (J d7))) (d8 (O (E (H (F a8)))) E5)
lemma Ir:c5 ya 10:=d4 (Y (O (E (F (J d7)))) (a6 J9))
lemma Y6:U lk dr 7:=Y (N (E (F (J d7)))) x5
lemma Jj:U yy dr 7:=Y (H (F (J d7))) w4
lemma Iu:U zd dr 7:=Y (O (F (F (J d7)))) x5
lemma iT:U 822287473 dr 7:=Y (N (F (F (J d7)))) x5
lemma Iz:U pp dr 7:=Y (J (J (E d7))) x5
set_option maxHeartbeats 0 in
lemma bS:a5 lg yo ze fz gv 0x228a28a28a0 10 [] Ho dr=true:=by decide +kernel
lemma kH:a3 lg dr 10 []:=c7 (N (H (F j3))) (I (a9 4091 A0) (I Y6 (I Jj (I Iu (I iT (I Bt (I Iz a4))))))) bS
lemma kI:a3 lg Z 10 [fu]:=c7 (O (F (F j3))) (I (a6 A0) (I (a6 Rh) a4)) (F (E p0))
lemma kJ:a3 lg Z 10 []:=c9 fu (N (H (H (E a8)))) kH (c8 (O (E (F (J b4)))) kI)
lemma O7:c5 lg 10:=d4 (k6 kJ)
set_option maxHeartbeats 0 in
lemma aU:a5 mi 8804359 1581536 fo 32 35 8 [] Fv dr=true:=by decide +kernel
lemma Is:U mi dr 8:=d5 (N (F (F j3))) (I Sh a4) aU
lemma It:U mi dq 8:=Y (E (J (E d7))) Is
lemma eZ:U tf dr 4:=Y (H (J (E d7))) w3
set_option maxHeartbeats 0 in
lemma aV:a5 pg 100750343 285221328 fo gv 0x22864923921 9 [] Fw dr=true:=by decide +kernel
lemma Iv:U pg dr 9:=d5 (J (J p4)) (I (a9 4091 R2) (I Bu (I (a9 4091 E4) (I R1 (I eZ (I Iu (I (a9 4091 Q7) a4))))))) aV
lemma fB:U uc dq 9:=Y (O (F (J (E d7)))) Iv
lemma fC:U pt dx 6:=Y (N (F (J (E d7)))) I5
set_option maxHeartbeats 0 in
lemma aW:a5 qt 646336519 18358304 jw gn 0x24922924 9 [] Fx dx=true:=by decide +kernel
lemma fD:U qt dx 9:=d5 (E (J p4)) (I Qm (I Qn (I fC (I Ad (I Ac a4))))) aW
lemma fE:U qt dq 9:=Y (J (E (E d7))) fD
lemma aX:a5 ym 646338567 18358752 fz gn 0x20921922 10 [] Fy dq=true:=by decide +kernel
lemma fF:U ym dq 10:=d5 (H (J p4)) (I Bw (I (a9 4031 Z3) (I It (I (a9 4031 I2) (I fE a4))))) aX
lemma fH:U 869216307 dq 9:=Y (O (E (E (E d7)))) Iw
set_option maxHeartbeats 0 in
lemma aZ:a5 nx 646405127 290988528 gh wq wp 12 [] Ga dq=true:=by decide +kernel
lemma D9:U nx dq 12:=d5 (F (J p4)) (I Qr (I R8 (I (a9 4031 S4) (I (a9 4031 I2) (I (a9 4031 Ir) (I (a9 4031 O7) (I (a9 4031 R2) (I (a9 4031 t1) (I (a9 4031 Se) (I (a9 4031 Ao) (I (a9 4031 E4) (I Td (I It (I fB (I R7 (I fF (I fH a4))))))))))))))))) aZ
lemma fI:a3 b7 ej 14 ej:=h9 h8 i0 (N (E (E (E d7)))) (d8 (H (E (E d7))) D9)
lemma fJ:a3 b7 eh 14 eh:=h9 h8 i0 (O (F (E (E d7)))) (d8 (N (F (E (E d7)))) D9)
lemma fK:a3 b7 ei 14 ei:=h9 h8 i0 (J (H (E d7))) (d8 (O (E (H (E d7)))) D9)
lemma fL:a3 b7 ee 14 ee:=h9 h8 i0 (N (E (H (E d7)))) (d8 (H (H (E d7))) D9)
lemma fM:a3 b7 er 14 er:=h9 h8 i0 (O (F (H (E d7)))) (d8 (N (F (H (E d7)))) D9)
lemma fN:a3 b7 dq 14 dq:=h9 h8 i0 (J (F (E d7))) D9
lemma fP:a3 b7 dt 14 dt:=h9 h8 i0 (O (E (F (E d7)))) E5
lemma Ix:U it dy 9:=Y (N (E (F (E d7)))) B1
lemma fQ:U 50176122880 dy 9:=Y (H (F (E d7))) Br
lemma fR:U gg dy 9:=Y (O (F (F (E d7)))) J7
abbrev Eu:=j9 b7 ir Gb dy
abbrev aB:=u7 b7 ir jr fs gv
abbrev cB:List g7:=[⟨0,Nat.sub 0x249238e5964 (f6 Eu),Eu⟩]
set_option maxHeartbeats 0 in
lemma bA:cB.all (aB 14)=true:=by decide +kernel
lemma fS:a3 b7 dy 14 dy:=x8 (b9 (O (E (F b8))) (J (F (F f1)))) (I Ix (I Ip (I Bq (I (a9 4079 Y5) (I (a9 4079 J9) (I fQ (I fR a4))))))) bA
lemma fT:a3 b7 dw 14 dw:=h9 h8 i0 (N (F (F (E d7)))) Bm
lemma fU:a3 ja ei 10 []:=c7 (b9 (H (F b8)) (E (F (F f1)))) (I Qd a4) (J (H p0))
lemma fV:U 40349206885 eo 8:=Y (J (J (H d7))) Bz
lemma fW:U vn eo 9:=d5 (J (E p4)) (I fV a4) (E (H p0))
lemma fX:U 14643255 eb 9:=Y (E (J (H d7))) fW
lemma fY:a3 ja eb 10 [fm]:=c7 (b9 (H (F b8)) (H (F (F f1)))) (I fX a4) (H (H p0))
set_option maxHeartbeats 0 in
lemma bB:a5 pp 8604676 5243184 gk 0 0 8 [] Gf ea=true:=by decide +kernel
lemma Iy:U pp ea 8:=d5 (E (E p4)) a4 bB
lemma fZ:U re ea 9:=d5 (H (E p4)) (I Iy a4) (F (H p0))
lemma gA:a3 ja ea 10 [fm,fq]:=c7 (b9 (H (F b8)) (F (F (F f1)))) (I fZ a4) (J (F p0))
lemma gB:U lk es 8:=Y (H (J (H d7))) Iy
lemma gC:a3 ja es 10 [fm,fq,fk]:=c7 (b9 (H (F b8)) (J (J l6))) (I gB a4) (E (F p0))
set_option maxHeartbeats 0 in
lemma bC:a5 ja wr wt fr jj 0x8618a2925 10 [fm,fq,fk,fj] Gj dr=true:=by decide +kernel
lemma gD:a3 ja dr 10 [fm,fq,fk,fj]:=c7 (b9 (H (F b8)) (O (E (J l6)))) (I Sh (I R3 (I Iz (I Y6 (I (a9 4091 qH) (I Is a4)))))) bC
lemma gE:a3 ja dr 10 [fm,fq,fk]:=c9 fj (N (F (E (J c0)))) gC (c8 (N (F (H (F b4)))) gD)
lemma gF:a3 ja dr 10 [fm,fq]:=c9 fk (O (J (H (J c0)))) gA (c8 (N (J (H (J c0)))) gE)
lemma gG:a3 ja dr 10 [fm]:=c9 fq (O (E (H (J c0)))) fY (c8 (N (E (H (J c0)))) gF)
lemma gH:a3 ja dr 10 []:=c9 fm (O (H (H (J c0)))) fU (c8 (N (F (H (J c4)))) gG)
lemma gI:U ja dr 10:=k6 gH
lemma gJ:a3 kv dr 11 []:=c7 (F (E p4)) (I gI a4) (H (F p0))
lemma Ja:c5 re 8:=d4 (Y (O (F (J (H d7)))) (a6 H8))
lemma gK:c5 40802191782 5:=d4 (Y (N (F (J (H d7)))) (a6 w6))
lemma gL:c5 59070443575 9:=d4 (Y (J (E (H d7))) (a6 qQ))
lemma gM:a3 fv ds 10 []:=m5 [] Qk
lemma gN:a3 fv du 10 [fj]:=m5 [fj] Qh
lemma gO:a3 fv dq 10 [fk,fj]:=m5 [fk,fj] Z8
lemma Y7:U qg eb 7:=d5 (J (H p4)) (I (a9 3963 F2) a4) (F (F p0))
lemma gP:U 38177343680 et 7:=Y (O (E (E (H d7)))) Y7
lemma gQ:U 53448281152 et 7:=Y (N (E (E (H d7)))) Y7
lemma gR:U os et 7:=Y (H (E (H d7))) Y7
lemma gS:U vd et 9:=d5 (E (H p4)) (I gP (I gQ (I gR a4))) (J (J p3))
lemma gT:U iz eb 9:=Y (O (F (E (H d7)))) gS
lemma gU:a3 fv eb 10 [fm,fk,fj]:=c7 (b9 (H (J b8)) (N (E (J l6)))) (I gT a4) (E (J p3))
lemma gV:U 22554169365 dr 7:=Y (N (F (E (H d7)))) w4
set_option maxHeartbeats 0 in
lemma bD:a5 fv iq ij fr gv 0x258a28a4962 10 [fm,fq,fk,fj] Go dr=true:=by decide +kernel
lemma gW:a3 fv dr 10 [fm,fq,fk,fj]:=c7 (b9 (H (J b8)) (H (J l6))) (I Y6 (I (a9 4091 K3) (I (a9 4091 Ao) (I gV (I Qb (I Bs (I (a9 4091 Y9) a4))))))) bD
lemma gX:a3 fv dr 10 [fm,fk,fj]:=c9 fq (O (E (H (J c0)))) gU (c8 (J (H (H d7))) gW)
lemma gY:a3 fv dn 10 [fu,fm,fk,fj]:=m5 [fu,fm,fk,fj] Qg
lemma gZ:a3 fv dt 10 [63,fu,fm,fk,fj]:=m5 [63,fu,fm,fk,fj] Ql
lemma hE:U kn dv 6:=Y (O (E (H (H d7)))) u8
lemma hH:U kd dv 6:=Y (N (E (H (H d7)))) u8
lemma hJ:U mz dv 8:=Y (H (H (H d7))) Ai
lemma bE:a5 la xp we gi gu wy 9 [] Gp dv=true:=by decide +kernel
lemma Y8:U la dv 9:=d5 (H (H p4)) (I hE (I hH (I hJ a4))) bE
lemma hQ:a3 fv eu 10 [63,fu,fl,fm,fk,fj]:=c7 (b9 (H (J b8)) (O (F (J l6)))) (I (d8 (O (F (H (H d7)))) Y8) a4) (H (J p3))
lemma Jb:U mj dp 8:=Y (N (F (H (H d7)))) Px
lemma Jc:U iz dw 8:=Y (J (F (H d7))) K4
set_option maxHeartbeats 0 in
lemma bF:a5 fv iq ij fr gn 0x248e1861 10 [63,4032,fu,fl,fm,fk,fj] Gr em=true:=by decide +kernel
lemma hU:a3 fv em 10 [63,4032,fu,fl,fm,fk,fj]:=c7 (b9 (H (J b8)) (N (F (J l6)))) (I (d8 (J (H (J d7))) Jb) (I (d8 (O (E (F (H d7)))) Jc) (I (d8 (J (H (J d7))) Z5) (I (d8 (O (E (F (H d7)))) Cp) (I (a9 3959 t1) a4))))) bF
set_option maxHeartbeats 0 in
lemma bG:a5 fv iq ij fr jj 0x865865961 10 [63,4032,fu,fp,fl,fm,fk,fj] Gs dp=true:=by decide +kernel
lemma hV:a3 fv dp 10 [63,4032,fu,fp,fl,fm,fk,fj]:=c7 (b9 (H (J b8)) (J (E l6))) (I Jb (I P3 (I Z4 (I Z5 (I (a9 3967 I3) (I Py a4)))))) bG
lemma hW:a3 fv dp 10 [63,4032,fu,fl,fm,fk,fj]:=c9 fp (N (F (H (J b4)))) hU (c8 (N (E (F (H d7)))) hV)
lemma hX:a3 fv dp 10 [63,fu,fl,fm,fk,fj]:=c9 4032 (N (H (H (J b4)))) hQ (c8 (H (F (H d7))) hW)
lemma hY:a3 fv dv 10 [63,fu,fl,fm,fq,fk,fj]:=c7 (b9 (H (J b8)) (O (E (E l6)))) (I Y8 a4) (F (J p3))
set_option maxHeartbeats 0 in
lemma bH:a5 fv iq ij fr gw 0x8e4861 10 [63,4032,fu,fl,fm,fq,fk,fj] Gu dw=true:=by decide +kernel
lemma hZ:a3 fv dw 10 [63,4032,fu,fl,fm,fq,fk,fj]:=c7 (b9 (H (J b8)) (N (E (E l6)))) (I Jc (I Rb (I (a9 4087 t1) (I (a9 4087 B2) a4)))) bH
abbrev Zv:=j9 fv iq Gv Z
abbrev aC:=u7 fv iq ij fr jb
abbrev Y0:=q9 fr jb 0x9259659618e38e4924 10 [63,4032,fu,fp,fl,fm,fq,fk,fj] fv Zv
abbrev X9:=Y0.flatMap (fun s=>s7 fv fr jb 9 (true,s))
abbrev X4:=W9 fv iq ij fr jb 9
set_option maxHeartbeats 0 in
lemma Yz:(X9.take 100).all (X4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Za:(X9.drop 100).all (X4)=true:=by decide +kernel
lemma Zs:X9.all (X4)=true:=S3 Yz Za
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bI:Y0.all (aC 10)=true:=T3 fv iq ij fr jb 7 Y0 (by decide +kernel) Zs
lemma iA:a3 fv Z 10 [63,4032,fu,fp,fl,fm,fq,fk,fj]:=c7 (b9 (H (J b8)) (H (E l6))) (I (a6 Cm) (I (a6 t1) (I (a6 Ao) (I (a6 R9) (I (a6 B2) (I (a6 Rh) (I (a6 Al) (I (a6 K3) (I (a6 I3) (I (a6 P7) (I (a6 Y9) (I (a6 E0) a4)))))))))))) bI
lemma iB:a3 fv Z 10 [63,4032,fu,fl,fm,fq,fk,fj]:=c9 fp (N (F (H (E a8)))) hZ (c8 (O (F (F (H d7)))) iA)
lemma iC:a3 fv Z 10 [63,fu,fl,fm,fq,fk,fj]:=c9 4032 (N (E (J (E a8)))) hY (c8 (N (F (F (H d7)))) iB)
lemma iD:a3 fv Z 10 [63,fu,fl,fm,fk,fj]:=c9 fq (N (J (E (E a8)))) hX (c8 (J (J (F d7))) iC)
lemma iE:a3 fv Z 10 [63,fu,fm,fk,fj]:=c9 fl (N (J (F (E a8)))) gZ (c8 (O (E (J (F d7)))) iD)
lemma iH:a3 fv Z 10 [fu,fm,fk,fj]:=c9 63 (N (J (J (E a8)))) gY (c8 (N (E (J (F d7)))) iE)
lemma iI:a3 fv Z 10 [fm,fk,fj]:=c9 fu (N (H (H (E a8)))) gX (c8 (H (J (F d7))) iH)
lemma iJ:a3 fv Z 10 [fk,fj]:=c9 fm (N (F (J (E a8)))) gO (c8 (O (F (J (F d7)))) iI)
lemma iK:a3 fv Z 10 [fj]:=c9 fk (O (E (H (E a8)))) gN (c8 (N (E (H (E c0)))) iJ)
lemma iM:a3 fv Z 10 []:=c9 fj (N (E (E (E a8)))) gM (c8 (N (H (H (E c0)))) iK)
lemma iN:c5 fv 10:=d4 (k6 iM)
set_option maxHeartbeats 0 in
lemma bJ:a5 kv xl vf fw pa 0x208649659658a38e3 11 [fu] Gw Z=true:=by decide +kernel
lemma iO:a3 kv Z 11 [fu]:=c7 (F (H p4)) (I (a6 Aj) (I (a6 F0) (I (a6 Uf) (I (a6 Ja) (I (a6 Tk) (I (a6 w6) (I (a6 gK) (I (a6 Qz) (I (a6 Rf) (I (a6 gL) (I (a6 iN) a4))))))))))) bJ
lemma iP:a3 kv Z 11 []:=c9 fu (N (H (H (E a8)))) gJ (c8 (O (E (F (J b4)))) iO)
lemma Jd:c5 kv 11:=d4 (k6 iP)
lemma Je:c5 vx 11:=d4 (Y (N (F (J (F d7)))) (a6 Jd))
lemma iQ:U oe dr 9:=Y (J (E (F d7))) R7
lemma iR:U 32723560320 dr 10:=Y (O (E (E (F d7)))) Ic
lemma iS:U wc dr 10:=d5 (J (F p4)) (I Iv a4) (J (E p3))
lemma kU:a3 jp eg 11 []:=c7 (b9 (O (F (F b8))) (O (F (E l6)))) (I (a9 3579 D7) (I (d8 (N (H (E (F c0)))) Cd) (I Cc (I (a9 3579 O7) a4)))) (E (E p3))
lemma kV:a3 jp dr 11 [fy]:=c7 (b9 (O (F (F b8))) (N (F (E l6)))) (I (a9 4091 D7) (I Cd (I (a9 4091 O7) a4))) (H (E p3))
lemma kN:a3 jp dr 11 []:=c9 fy (O (J (J (H c0)))) kU (c8 (O (E (F (E c4)))) kV)
lemma kO:a3 jp Z 11 [fu]:=c7 (b9 (O (F (F b8))) (J (H l6))) (I (a6 D7) (I (a6 O7) a4)) (F (E p3))
lemma kP:a3 jp Z 11 []:=c9 fu (N (H (H (E a8)))) kN (c8 (O (E (F (J b4)))) kO)
lemma iU:c5 jp 11:=d4 (k6 kP)
lemma kC:c5 sy 8:=d4 (Y (N (E (E (F d7)))) (a6 Aq))
abbrev Ev:=j9 b7 ir Gy dr
abbrev aD:=u7 b7 ir jr fs ll
abbrev cC:List g7:=[⟨0,Nat.sub 0x9a58a39a3922925 (f6 Ev),Ev⟩]
set_option maxHeartbeats 0 in
lemma bK:cC.all (aD 14)=true:=by decide +kernel
lemma iV:a3 b7 dr 14 dr:=x8 (b9 (O (E (F b8))) (O (E (H l6)))) (I J6 (I Ba (I (a9 4091 Je) (I iQ (I iR (I Tf (I iS (I (a9 4091 iU) (I (a9 4091 kC) (I Jj a4)))))))))) bK
lemma Jf:U it dv 9:=Y (H (E (F d7))) Be
lemma iY:U jt dv 9:=Y (O (F (E (F d7)))) Jg
abbrev Ew:=j9 b7 ir Ha dv
abbrev aE:=u7 b7 ir jr fs nr
abbrev cD:List g7:=[⟨0,Nat.sub 0x964924924922 (f6 Ew),Ew⟩]
lemma bM:cD.all (aE 14)=true:=by decide +kernel
lemma iZ:a3 b7 dv 14 dv:=x8 (b9 (O (E (F b8))) (N (E (H l6)))) (I (a9 4093 Bx) (I (a9 4093 A0) (I Jf (I Ry (I Y8 (I cH (I iY (I (a9 4093 Bj) a4)))))))) bM
lemma jA:U kx dn 9:=Y (N (F (E (F d7)))) Ik
abbrev Ex:=j9 b7 ir Hb dn
abbrev aG:=u7 b7 ir jr fs gn
abbrev cE:List g7:=[⟨0,Nat.sub 0x24924924 (f6 Ex),Ex⟩]
set_option maxHeartbeats 0 in
lemma bN:cE.all (aG 14)=true:=by decide +kernel
lemma jB:a3 b7 dn 14 dn:=x8 (b9 (O (E (F b8))) (H (H l6))) (I Qy (I Bc (I jA (I Br (I Il a4))))) bN
lemma jC:c5 nm 7:=d4 (Y (J (H (F d7))) (a6 S2))
lemma Jh:c5 it 8:=d4 (Y (O (E (H (F d7)))) (a6 Bg))
lemma Ji:c5 xy 8:=d4 (Y (N (E (H (F d7)))) (a6 Y3))
lemma jD:U yd dx 10:=d5 (E (F p4)) (I Y4 (I Ig a4)) (J (H p3))
lemma jE:U rq dr 10:=Y (H (H (F d7))) jD
lemma jF:a3 gq dr 11 []:=c7 (b9 (N (F (F b8))) (O (F (H l6)))) (I jE a4) (E (H p3))
lemma jG:U nh dp 8:=d5 (H (F p4)) (I yS a4) (H (H p3))
set_option maxHeartbeats 0 in
lemma bO:a5 wg 4398043143 11963736072 fr jj 0x822864924 10 [] Hf dp=true:=by decide +kernel
lemma jH:U wg dp 10:=d5 (F (F p4)) (I (a9 3967 J2) (I (a9 3967 F1) (I (a9 3967 B3) (I jG (I Cb (I J7 a4)))))) bO
lemma jI:U rq dw 10:=Y (O (F (H (F d7)))) jH
lemma jJ:a3 gq dw 11 [fu]:=c7 (b9 (N (F (F b8))) (N (F (H l6)))) (I jI a4) (F (H p3))
lemma jK:U lx dy 9:=Y (N (F (H (F d7)))) B1
lemma jL:a3 gq dy 11 [fu,fp]:=c7 (b9 (N (F (F b8))) (J (F l6))) (I jK (I Ix a4)) (J (F p3))
lemma jM:a3 gq dv 11 [fu,fp,fh]:=c7 (b9 (N (F (F b8))) (O (E (F l6)))) (I Jf (I Ru a4)) (E (F p3))
lemma jN:a3 gq dx 11 [4032,fu,fp,fh]:=c7 (b9 (N (F (F b8))) (N (E (F l6)))) (I Y4 a4) (H (F p3))
lemma jO:a3 gq ds 11 [4032,fu,fp,fh,ft]:=c7 (b9 (N (F (F b8))) (O (H (F l6)))) (I Be a4) (F (F p3))
lemma jP:U lx du 9:=Y (J (F (F d7))) B1
lemma jQ:a3 gq du 11 [4032,fu,fp,fh,fj,ft]:=c7 (b9 (N (F (F b8))) (N (H (F l6)))) (I jP a4) lG
lemma jR:c5 s3 8:=d4 (Y (O (E (F (F d7)))) (a6 H8))
set_option maxHeartbeats 0 in
lemma bP:a5 gq oa oc gh iv zm 11 [4032,fu,fp,fh,fk,fj,ft] Hm Z=true:=by decide +kernel
lemma jS:a3 gq Z 11 [4032,fu,fp,fh,fk,fj,ft]:=c7 (b9 (N (F (F b8))) (O (F (F l6)))) (I (a6 Ji) (I (a6 Jh) (I (a6 H8) (I (a6 J5) (I (a6 An) (I (a6 Bv) (I (a6 R6) (I (a6 Ja) (I (a6 Sd) (I (a6 If) (I (a6 cJ) (I (a6 jR) (I (a6 Bg) a4))))))))))))) bP
lemma jT:a3 gq Z 11 [4032,fu,fp,fh,fj,ft]:=c9 fk (O (E (H (E a8)))) jQ (c8 (N (E (F (F d7)))) jS)
lemma jU:a3 gq Z 11 [4032,fu,fp,fh,ft]:=c9 fj (N (E (E (E a8)))) jO (c8 (H (F (F d7))) jT)
lemma jV:a3 gq Z 11 [4032,fu,fp,fh]:=c9 ft (N (H (E (E a8)))) jN (c8 (O (F (F (F d7)))) jU)
lemma jW:a3 gq Z 11 [fu,fp,fh]:=c9 4032 (N (E (J (E a8)))) jM (c8 (O (J (J (J c0)))) jV)
lemma jX:a3 gq Z 11 [fu,fp]:=c9 fh (N (H (J (E a8)))) jL (c8 (N (F (F (F d7)))) jW)
lemma jY:a3 gq Z 11 [fu]:=c9 fp (N (F (H (E a8)))) jJ (c8 (O (J (F (J b4)))) jX)
lemma jZ:a3 gq Z 11 []:=c9 fu (N (H (H (E a8)))) jF (c8 (O (E (F (J b4)))) jY)
lemma kA:c5 gq 11:=d4 (k6 jZ)
def X7:List G:=[⟨63,0xfffffffff00000000000000000003ffff,0xe00300380700180180380030018006001c00700180300300000000000100008201088008104e1c7,0xfffffffff000000000000000000031e38,0xe00300380700180180380030018006001c007001803003fffffffff001000082010880081071e38,0xe00300380700180180380030018006001c007001803003000000000001000082010880081040000,tx,0,tx,0x40040041041041040040041041041041⟩,⟨4032,0xfffffffff000000000000000000000000ffffc0000,0x3001c00c01800e00e00c001c00e0038006001800000000000180300302008100008001170e390208,0xfffffffff0000000000000000000000008f1c40000,0x3001c00c01800e00e00c001c00e00380060018fffffffff0018030030200810000800118f1c50208,0x3001c00c01800e00e00c001c00e00380060018000000000001803003020081000080011000010208,tp,0,tp,0x1041041041041001040040041041⟩,⟨0x3f000,0x7fffffffffffffffff00000000000000000000000000007ffff000000000,0x40020010000010010010000000000000000000002004004002000004000002000021122000000400,0x7fffffffffffffffff00000000000000000000000000005eedd000000000,0x400200100000100100107fffffffffffffffff00200400400200000400000200005eedd000000400,0x40020010000010010010000000000000000000002004004002000004000002000000000000000400,tv,0,tv,0x40001041000041041040040041001000⟩,⟨0xfc0000,0xfffffffff800000000000000000000000000000000000000000ffff80000000000000,0x1801c006006000000000000e003001c001800e001c01803800c00c03804010471c702040010020800,0xfffffffff8000000000000000000000000000000000000000008e3880000000000000,0x1801c0060060fffffffff80e003001c001800e001c01803800c00c0380401048e3882040010020800,0x1801c006006000000000000e003001c001800e001c01803800c00c038040104000002040010020800,zj,0,zj,0x41041041041000041041041001040001⟩,⟨0x3f000000,0x1fffffffff00000000000000000000000000000000000000000000001ffff000000000000000000,0xe000000000000e006006007000c006000e003000e00600c00700700c000ee38020804204020400010,0x1fffffffff0000000000000000000000000000000000000000000000111c7000000000000000000,0xe01fffffffff0e006006007000c006000e003000e00600c00700700c00111c7020804204020400010,0xe000000000000e006006007000c006000e003000e00600c00700700c0000000020804204020400010,tr,0,tr,0x1041000041041041041001041001040⟩,⟨0xfc0000000,0xffe000000000000000000000000000000000000000000000000000000fe0000000000000000000000,0x1e00f80780f007807807800f007801f003c00f00780f00f80780f00f90040841048408840801020,0xffe000000000000000000000000000000000000000000000000000000060000000000000000000000,0xfffe00f80780f007807807800f007801f003c00f00780f00f80780f00070040841048408840801020,0x1e00f80780f007807807800f007801f003c00f00780f00f80780f00010040841048408840801020,tu,0,tu,0x1041041000000000001001000000001⟩,⟨0x41041041,0x7ff800000000000003fff000000000000000fff000000001f8000f00000003f,0x2102040840881220a200009041420a0812200001200a014009089100008220800188000d102080038,0x7ff800000000000003fff000000000000000fff000000000700002000000007,0x2102040840881220a27ff89041420a081223fff1200a0140090891fff082208000700002102080007,0x2102040840881220a200009041420a0812200001200a0140090891000082208000000000102080000,0x40041040040000000,0,0x40041040040000000,0x41041041041041001000001001041041⟩,⟨0x82082082,0x7ff0000000000000000000000000000000000000007ff00000007f000000000000001fc0,0xe04681380002141140941028214105020c042820610c20c10700010d100047104121122204101e00,0x7ff0000000000000000000000000000000000000007ff0000000380000000000000001c0,0xe04681387ff2141140941028214105020c042820610c20c1077ff10d1000381041211222041001c0,0xe04681380002141140941028214105020c042820610c20c10700010d100000104121122204100000,ty,0,ty,0x40041041040041041040041041041000⟩,⟨0x104104104,0xffe000fff80000000000000000000001fffc000000000000fff800000fe0f8000000007000003e000,0x90000030008008008005002800a00000050008010010000006012060180208200050408230000,0xffe000fff80000000000000000000001fffc000000000000fff800000f80e0000000002000000e000,0xffe090fff830008008008005002800a1fffc050008010010fff806012f80e0020820002040820e000,0x90000030008008008005002800a00000050008010010000006012000000208200000408200000,xx,0,xx,0x41041041001041041001041041000041⟩,⟨0x208208208,0x7ff80000000007ffe0000000000000fff00000000000000007e000780000fc0000,0x402801200901440800120a20148080004404901440a41000220120240204410062000680000c42041,0x7ff80000000007ffe0000000000000fff00000000000000001c000100000380000,0x402801200901440fff920a201480fffe4404901440a41fff22012024020441001c000100000382041,0x402801200901440800120a20148080004404901440a41000220120240204410000000000000002041,tw,0,tw,0x40040001041040041041040001000001⟩,⟨0x410410410,0xfff800000000000007ff00000000000000000000000f80007f000000,0x905102441242881240a414482000250289092828910004a14482484a040882041040e800071004082,0xfff800000000000007ff00000000000000000000000100000e000000,0x905102441242881240a414482fffa50289092828917ff4a14482484a040882041040100000e004082,0x905102441242881240a414482000250289092828910004a14482484a0408820410400000000004082,tq,0,tq,0x1001041041001040041040040041040⟩,⟨jj,0x1fff000000fff8000007fff00000000000000fff80000000000000001f000f80070000f80000000,0x8000802404000401402000080140050012004000402802800400800811000880050000880008104,0x1fff000000fff8000007fff00000000000000fff80000000000000000e000700020000700000000,0x9fff802404fffc014027fff80140050012004fffc0280280040080080e000700020000700008104,0x8000802404000401402000080140050012004000402802800400800800000000000000000008104,ts,0,ts,0x1041040041041040041001040040040⟩]
set_option maxHeartbeats 0 in
lemma Zl:X7=j9 b7 ir Hn (B 4095):=by decide +kernel
abbrev aH:=u7 b7 ir jr fs iy
abbrev Y1:List g7:=[⟨0,Nat.sub th (f6 X7),X7⟩]
abbrev D4:=Y1.flatMap (fun s=>s7 b7 fs iy 13 (true,s))
abbrev D2:=W9 b7 ir jr fs iy 13
set_option maxHeartbeats 0 in
lemma Zb:(D4.take 6).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zc:((D4.drop 6).take 3).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zd:((D4.drop 9).take 9).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ze:((D4.drop 18).take 6).all (D2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zf:(D4.drop 24).all (D2)=true:=by decide +kernel
lemma Zt:D4.all (D2)=true:=S3 Zb (K6 Zc (K6 Zd (K6 Ze Zf)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bQ:Y1.all (aH 14)=true:=T3 b7 ir jr fs iy 11 Y1 (by decide +kernel) Zt
lemma kB:a3 b7 (B 4095) 14 (B 4095):=Uu Zl (b9 (O (E (F b8))) (N (F (F l6)))) (I (a9 4095 jC) (I (a9 4095 Ug) (I (a9 4095 R2) (I (a9 4095 Aj) (I (a9 4095 Sc) (I (a9 4095 Jh) (I (a9 4095 Q8) (I (a9 4095 H8) (I (a9 4095 Y3) (I (a9 4095 Ji) (I (a9 4095 Ie) (I (a9 4095 kA) (I (a9 4095 Ir) (I (a9 4095 J9) (I (a9 4095 D7) (I (a9 4095 Y5) (I (a9 4095 Je) (I (a9 4095 Jd) (I (a9 4095 Bx) (I (a9 4095 Bp) (I (a9 4095 Rk) (I (a9 4095 Bf) a4)))))))))))))))))))))) bQ
abbrev Yj:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:d0 b7 g3 jr fs 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xk:(q9 fs 0 0 14 [] b7 (j9 b7 g3 [] Z)).all (fun s=>Yj.any (fun m=>s.ws.map G.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:c5 b7 14:=Xm Yn h8 Xk (I tP (I tS (I uA (I uE (I uK (I uN (I cM (I cN (I cW (I cX (I cY (I cZ (I dB (I dD (I dJ (I dM (I dN (I dQ (I dS (I dT (I eI (I eJ (I eK (I eM (I eN (I eO (I eP (I eQ (I eR (I eS (I eT (I eU (I eV (I eW (I eX (I eY (I fI (I fJ (I fK (I fL (I fM (I fN (I fP (I fS (I fT (I iV (I iZ (I jB (I kB a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,X0 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4943502855:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j5 b7 (Ce b7) (g4 x4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Yp i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g4 x4 i=0
      . exact Or.inl hx0
      . by_cases hx1:g4 x4 i=b7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Xs Eo (Nat.le_of_not_lt h))
 have hfin:g4 (H3 C.gates x4) C.output=g3:=by
  rw [← Yo,g4,Xx,List.map_map]
  congr 1;unfold x4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N1 (nu2:=1) (Xy C.gates hF F7.1 F7.2.1 12 x4 (Ce b7) Eo Zm hinv C.output hfin) hs (by rw [Ut];exact hN)
 rw [← F7.2.2] at hb
 exact Xo hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aI (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4943502855:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124761__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def X2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,11]⟩,⟨.or,[2,8]⟩,⟨.or,[4,6]⟩,⟨.and,[1,10]⟩,⟨.or,[12,15]⟩,⟨.or,[9,16]⟩,⟨.or,[3,7]⟩,⟨.or,[1,18]⟩,⟨.not,[19]⟩,⟨.and,[13,20]⟩,⟨.and,[17,19]⟩,⟨.or,[12,18]⟩,⟨.and,[14,23]⟩,⟨.or,[21,24]⟩,⟨.or,[22,25]⟩],26⟩
theorem Zx:PEqualNP.MetaComplexity.FanInTwo X2:=by
 intro g hg
 simp only [X2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124761__k15_aux
open PEqualNP.Outside.V_meta_124761__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124761__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4943502855 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4943502855 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨X2, Zx, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => aI C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
