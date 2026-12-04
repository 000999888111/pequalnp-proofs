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
namespace PEqualNP.Outside.V_meta_124728__k15_aux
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
def m5:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m5 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m5 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m5 u (un - 1) (insert z d) av)
def Er (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q3 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Er bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i7:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q3 bop uop false s z s'/\i7 nu zs s') \/
   (0 < nu/\q3 bop uop true s z s'/\i7 (nu - 1) zs s')
variable {bop uop goal}
lemma C5 {k d nu2:ℕ} {av:ad α} (h:j9 bop uop goal k d av) (f:d<=nu2) :
  j9 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K9 {k n d nu2:ℕ} {av:ad α} (h:j9 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):j9 bop uop goal n nu2 av:=by
 have h1:j9 bop uop goal k nu2 av:=C5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F0 {k nu:ℕ} {av1 av2:ad α} (h:j9 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  j9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Y3 {u un:ℕ} {d av1 av2:ad α}
  (h:m5 bop uop u un d av1) (f:av2 ⊆ av1):m5 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ds {u un m mn:ℕ} {d av:ad α}
  (hr:m5 bop uop u un d av) (hb:j9 bop uop goal m mn av) :
  j9 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C5 (F0 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma De {u un:ℕ} {d av:ad α} (h:m5 bop uop u un d av) :
 m5 bop uop (u+1) un d av:=inl h
lemma Dg {u un:ℕ} {d av:ad α} (h:m5 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m5 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dh {u un:ℕ} {d av:ad α} (h:m5 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m5 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Dc {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m5 bop uop u un h s) (hs:q3 bop uop isU s z s') :
  m5 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Y3 (Dg hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Y3 (Dh hr ha hz) (ce z e)
lemma Dd {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i7 bop uop goal d zs s) (g:d<=nu2) :
  i7 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dq {k nu:ℕ} {av:ad α} (h:j9 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Dd i (by omega)⟩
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
lemma Cy {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  j9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F0 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F0 hb f⟩)
lemma n7 {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Sp (D:α->Prop) (hd:D goal)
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
lemma Sq (D:α->Prop) (hd:D goal)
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
lemma Y9 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=n7 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=n7 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def K5 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Er bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n0:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (K5 bop uop false ls s z s'/\n0 nu z zs s') \/
   (0 < nu/\K5 bop uop true ls s z s'/\n0 (nu - 1) z zs s')
variable {bop uop goal}
lemma n4 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n0 bop uop goal nu ls zs s) :
  i7 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Sx {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n0 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n0 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=n7 (n4 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=n7 (n4 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Ua {k j:ac} {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:q3 bop uop k s0 z1 s1) (h2:q3 bop uop j s1 z2 s2)
  (v:¬ K5 bop uop j z1 s1 z2 s2) :
  (∃ s' ⊆ s0,q3 bop uop k s' z1 s2) \/
  (z2 < z1/\∃ sm,q3 bop uop j s0 z2 sm/\q3 bop uop k sm z1 s2):=by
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
def F8:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F8 xs ys)
 | _,_=>False
lemma Sw (d:W ℕ) {xs ys:W ℕ} (h:F8 xs ys) :
  F8 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Um:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F8 ys xs:=by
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
def q9 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q3 bop uop false s0 z sm/\q9 bop uop un zs sm s) \/
   (0 < un/\q3 bop uop true s0 z sm/\q9 bop uop (un - 1) zs sm s)
lemma Tk {u1 u2:ℕ} {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:q9 bop uop u1 p s0 s1) (h2:q9 bop uop u2 q s1 s2) :
  q9 bop uop (u1+u2) (p++q) s0 s2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Ub {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:q9 bop uop un p s0 s1) (h2:q3 bop uop isU s1 z s2) :
  q9 bop uop (un+isU.toNat) (p++[z]) s0 s2:=by
 apply Tk h1
 cases isU with
 | false=>exact ⟨s2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨s2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Sh {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:q9 bop uop u1 p s0 s1) (h2:i7 bop uop goal u2 q s1) :
  i7 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Ss {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:q9 bop uop un p s0 s) :
  m5 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 s2:ad ℕ),
   m5 bop uop u un0 e s1->q9 bop uop un1 p s1 s2 ->
   m5 bop uop (u+p.length) (un0+un1) e s2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Dc hr i;have d:=ih (u+1) un0 un1 sm s2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Dc hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm s2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Sk:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  q9 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\q9 bop uop d L f e/\q3 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Ti {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i7 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i7 bop uop goal m ys s')->¬ F8 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   q9 bop uop h l s0 s ->
   i7 bop uop goal f k s ->
   n0 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q3 bop uop n s z2 d ->
    i7 bop uop goal i k d ->
    K5 bop uop n (l.getLastD 0) s z2 d /\
    n0 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:K5 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Sk prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Ua zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:m5 bop uop prev_rev.reverse.length zf ze s' :=
        Y3 (Ss hs0 u) hs'sub
       have w:i7 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:j9 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Cy w
       have zi:j9 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C5 (Ds zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Dq zi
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
        Dd (Sh u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:F8 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Sw prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':q9 bop uop (h+n.toNat) (l++[z2]) s0 d:=Ub x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Ue {k nu:ℕ} {g:ad ℕ} (h:j9 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n0 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Dq h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i7 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Um t (fun xs=>∃ s ⊆ g,i7 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Ti hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Vv {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Wf {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma wI {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Vv L f c h1 h2
lemma Q0 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Wf L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Vx {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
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
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i5 (a b:ℕ):lor a b=a|||b:=rfl
lemma r0 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S8 (x l:ℕ):c6 x l=(x/64^l) % 64:=by
 unfold c6;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o6 (x:ℕ):c6 x 0=x % 64:=by rw[S8];simp
lemma o5 (x l:ℕ):c6 x (l+1)=c6 (x/64) l:=by
 rw[S8,S8,Nat.div_div_eq_div_mul,cn,co]
lemma t7 (x y l:ℕ):c6 (x&&&y) l=c6 x l&&&c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o7 (x y l:ℕ):c6 (x|||y) l=c6 x l|||c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Y6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c6 x l+c6 y l < 64) ->
  x+y < 64^L/\∀ l < L,c6 (x+y) l=c6 x l+c6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o6] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c6 (x/64) l+c6 (y/64) l < 64:=fun l hl=>by
   simpa[o5] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o6,o6,o6,g]
    | succ l=>rw[o5,o5,o5,h];exact f l (dc hl)
lemma l5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c6 y l<=c6 x l) ->
  x - y < 64^L/\∀ l < L,c6 (x - y) l=c6 x l - c6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o6] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c6 (y/64) l<=c6 (x/64) l:=fun l hl=>by
   simpa[o5] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c6 b l<=c6 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o6] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o5] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o6,o6,o6,f]
  | succ l=>rw[o5,o5,o5,i];exact e l (dc hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f6 L
def k7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k7 K rest
lemma t5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f6 L=f6 L<->∀ l < L,32<=c6 x l):=by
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
    | zero=>rw[o6];exact h0
    | succ l=>rw[o5];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o6] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o5] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma R1 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  k7 K d < 64^d.length /\
  ∀ l < d.length,c6 (k7 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k7;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o6];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o5];have g:((32+K - p.2)+64*k7 K e)/64=k7 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ar {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma T2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Us {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Tr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Ud {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Ut {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Uy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n1 n
lemma Z6 (L:ℕ):n1 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n1;rw[cn,co];omega
lemma J8 (L l:ℕ) (hl:l < L):c6 (n1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n1
  cases l with
  | zero=>rw[o6];omega
  | succ l =>
   rw[o5];have d:(1+64*n1 L)/64=n1 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Sj (L:ℕ):f6 L=32*n1 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f6 n1;rw[ih];omega
lemma Tv (L:ℕ):shiftRight (f6 L) 5=n1 L:=by
 change (f6 L)>>>5=n1 L;rw[Nat.shiftRight_eq_div_pow,Sj];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma L4 (x y l:ℕ):c6 (x^^^y) l=c6 x l^^^c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Dz {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dm:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c6 x l=c6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o6] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o5] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Uz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Vg {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Z9 (a b:ℕ):a<=a|||b:=by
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
lemma Z5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z9 (a&&&b) a
lemma Dn (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Z5 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g1 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j4 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ej (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma q8 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma K6 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Di {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j4 M' av (a&&&M')) (hb:j4 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j4 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q8];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Dj {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j4 M' av (a&&&M')) (hz:z ∈ g1 M a) :
  j4 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g1 M' a'):=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[K6 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g0 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma t6 (M' w:ℕ):g0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g0;simp
lemma Cw {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i7 (e7 M) (g1 M) f nu zs s ->
   (∀ w ∈ s,j4 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g0 M' w=true)).card<=zs.length /\
    j9 (e7 M') (g1 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g0 M' f=false:=by
   cases h:g0 M' f
   . rfl
   . rcases (t6 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,j4 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[t6] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g0 M' a=true\/g0 M' b=true\/g0 M' z=true
    . have i:j4 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (t6 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q8,h0];left;simp
           . rw[r9,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q8,h1,bo,bn,cm];exact p
           . rw[r9,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (t6 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q8,h0];left;simp
           . rw[r9,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q8,h1,bn,cm];exact k
           . rw[r9,h1,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (t6 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j4 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g0 M' a<;>cases l:g0 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g0 M' a=false:=df.mpr j;have hfb':g0 M' b=false:=df.mpr l;have hfz':g0 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Di av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j4 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j4 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j4 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g0 M' z=g0 M' a:=by
     rw[zb,Bool.eq_iff_iff,t6,t6,K6 z2];constructor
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
    . have i:j4 M' av (z&&&M'):=by
       rcases (t6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j4 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C5 hb' (by omega)⟩
    . rcases Dj z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j4 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j4 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w5:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w5 l
lemma Ak (l:W ac) (i:ℕ):(w5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w5]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w5,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w5];cases b
   . simp
   . simp;omega
lemma T9 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma hV (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w5 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[T9,ih,bL,w5];cases w.testBit pq.1<;>simp
lemma hU (d:W (ℕ×ℕ)) (w:ℕ):q6 d w=w5 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q6 tl w))) (Nat.mul 2 (q6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[T9,ih,bL,w5];cases w.testBit pq.2<;>simp
lemma Dx {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r8 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[hV,Ak,Dx]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[hU,Ak,Dx]
lemma Wn (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r8,r8,r8];split_ifs<;>simp
lemma Xb (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r8,r8,r8];split_ifs<;>simp
lemma Wl (d:W (ℕ×ℕ)) (a b:ℕ):q6 d (a&&&b)=q6 d a&&&q6 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma Wt (d:W (ℕ×ℕ)) (a b:ℕ):q6 d (a|||b)=q6 d a|||q6 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma Wo {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r8,r8]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Wm {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q6 d (M^^^a)=(2^d.length - 1)^^^q6 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def L6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def An (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>An (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!An (p,q)).map fun q=>(p,q))
lemma Z4 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t0 M d cells<->pq ∈ L6 M d cells:=by
 simp only[t0,L6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:An (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Af (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t0 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Z4] at e;simp only[L6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i2 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n3 where
 | nil:n3
 | cons:J->ℕ->n3->n3
inductive e4 where
 | nil:e4
 | cons:J->ℕ->ℕ->e4->e4
inductive d0 where
 | nil:d0
 | cons:J->ac->ℕ->d0->d0
section FastEval
def h8 (n:ℕ) (f:ℕ->ac):ac:=f n
def P9 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f2 (n:ℕ) (f:ℕ->ac):h8 n f=f n:=rfl
lemma Bb {α:Type} (n:ℕ) (f:ℕ->α):P9 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A8 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f8 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f9 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i0 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def B1 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Wp (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i0 ls a b s=true:=by
 unfold i0;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Wa (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B1 ls a s=true:=by
 unfold B1;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma n8 (ls a b s:ℕ):i0 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i0;simp only[g3]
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
def e5 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c9 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e5 d w) ih) ws
lemma A5 (d:ac):c9 d []=0:=rfl
lemma n5 (d:ac) (w:J) (ws:W J):c9 d (w::ws)=(e5 d w)|||c9 d ws:=rfl
lemma z9 (d:ac) (l1 l2:W J):c9 d (l1++l2)=c9 d l1|||c9 d l2:=by
 induction l1 with
 | nil=>simp[A5]
 | cons x xs ih=>simp[n5,ih,bk]
lemma Ac (d:ac) (l:W J):c9 d l.reverse=c9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z9,ih,n5,n5,A5,cs,bl]
lemma l6 (d:ac) (ws:W J) (r:ℕ) :
  (c9 d ws).testBit r=ws.any (fun w=>(e5 d w).testBit r):=by
 induction ws with
 | nil=>simp[A5]
 | cons w ws ih=>simp[n5,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b9 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G0 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G0 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,s2::_=>lor (e5 d w2) s2::e
  | _,[]=>[0]
lemma Vk (d:ac):∀ ws:W J,
  G0 d ws=match ws with | []=>[] | _::tl=>c9 d tl::G0 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G0
   simp only[ih];rfl
lemma l9 (ws:W J):b4 ws=c9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (c9 false ws);rw[ih]
lemma j3 (ws:W J):b9 ws=c9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b9 ws)=lor w.s1 (c9 true ws);rw[ih]
def q5:W J->n3
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q5 tl)
def f3:W J->e4
 | []=>.nil
 | w::tl=>.cons w (b9 tl) (b4 tl) (f3 tl)
def F7 (l:n3):W J:=n3.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l4 (l:e4):W J:=e4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Z3 (ws:W J):F7 (q5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F7 (q5 tl)=w::tl;rw[ih]
lemma j0 (ws:W J):l4 (f3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l4 (f3 tl)=w::tl;rw[ih]
def Ba (ws:W J) (k:ℕ->e4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma T4 (ws:W J) (k:ℕ->e4->ac) :
  Ba ws k=k (b4 ws) (f3 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (b9 l) (f3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f4 (ck:J->ac):W J->d0
 | []=>.nil
 | w::tl=>.cons w (ck w) (b9 tl) (f4 ck tl)
def k5 (l:d0):W J:=d0.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m0 (ck:J->ac) (ws:W J):k5 (f4 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k5 (f4 ck tl)=w::tl;rw[ih]
def Ax (pz h:ℕ) (ws:W J) (k:ℕ->d0->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S9 (pz d:ℕ) (ws:W J) (k:ℕ->d0->ac) :
  Ax pz d ws k=k (b4 ws) (f4 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d0->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (b9 l) (f4 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f4]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Am (ws:W J) (k:ℕ->d0->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Ea (ws:W J) (k:ℕ->d0->ac) :
  Am ws k=k (b4 ws) (f4 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d0->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (b9 l) (f4 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def T7 (ws:W J) (k:ℕ->n3->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n3->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma T3 (ws:W J):∀ k,T7 ws k=k (b4 ws) (q5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change T7 tl _=_;rw[ih];rfl
def f5:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f5 tl
def d8:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f5 tl)|||d8 tl
lemma L2 (l1 l2:W J):f5 (l1++l2)=f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih,bk]
lemma S5 (l1 l2:W J):d8 (l1++l2)=(f5 l1&&&f5 l2)|||d8 l1|||d8 l2:=by
 induction l1 with
 | nil=>simp[f5,d8]
 | cons w tl ih =>
  simp only[ci,d8,f5,L2,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f5 tl).testBit r<;>cases (f5 l2).testBit r<;>cases (d8 tl).testBit r<;>cases (d8 l2).testBit r<;>rfl
lemma S1 (l:W J):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,L2,ih];simp[f5,bl]
lemma Ah (l:W J):d8 l.reverse=d8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,S5,S1,ih];simp only[f5,d8,cs,Nat.and_zero];rw[bo,bl]
lemma Ai (ws:W J) (r:ℕ) :
  (f5 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih]
lemma J9 (ws:W J) (r:ℕ) :
  (d8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d8,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[Ai,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[Ai,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def s5 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma t8 (ws:W J):∀ s d k,
  s5 ws s d k=k (s|||f5 ws) (d|||(s&&&f5 ws)|||d8 ws):=by
 induction ws with
 | nil=>intro s d k;simp[s5,f5,d8]
 | cons w tl ih =>
  intro s d k;change s5 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f5,i5,bk]
  . simp only[f5,d8,i5,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f5 tl).testBit r<;>cases (d8 tl).testBit r<;>rfl
def Ek (ws:e4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Vb (ws:e4):∀ s d k,Ek ws s d k=s5 (l4 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m2 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n2 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w9 d w|||n2 d tl
lemma R8 (d:ℕ) (l1 l2:W J) :
  n2 d (l1++l2)=n2 d l1|||n2 d l2:=by
 induction l1 with
 | nil=>simp[n2]
 | cons w tl ih=>simp[n2,ih,bk]
lemma Z2 (d:ℕ) (l:W J):n2 d l.reverse=n2 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,R8,ih];simp[n2,bl]
lemma Uh (d:ℕ) (ws:W J) (r:ℕ) :
  (n2 d ws).testBit r=ws.any (fun w=>(w9 d w).testBit r):=by
 induction ws with
 | nil=>simp[n2]
 | cons w tl ih=>simp[n2,ih]
def n6 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma S4 (d:ℕ) (ws:W J):∀ e k,
  n6 d ws e k=(ws.all (m2 d)&&k (e|||n2 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n6,n2]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (n6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (n6 d tl (lor e w.a0) k) (n6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m2,w9,n2,i5,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def M0 (d:ℕ) (ws:e4) (e:ℕ) (k:ℕ->ac):ac:=e4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Va (d:ℕ) (ws:e4):∀ e k,M0 d ws e k=n6 d (l4 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (M0 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (M0 d tl (lor e w.a0) k) (M0 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def k8 (f:ℕ) (ws:W J):ac:=s5 ws 0 0 fun _ d=>let e:=xor f d;n6 e ws 0 fun g=>beq g f
lemma L1 (d:ℕ) (ws:W J) :
  k8 d ws=(ws.all (m2 (d^^^d8 ws))&&beq (n2 (d^^^d8 ws) ws) d):=by
 unfold k8;rw[t8,S4];simp
def Z7 (k h g f:ℕ) (i j:W J) (e:e4):ac :=
 s5 i g 0 fun s1 d1 =>
 s5 j s1 d1 fun s2 d2 =>
 Ek e s2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n6 d i l fun c1 =>
    n6 d j c1 fun c2 =>
    M0 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def B2 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e0 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma R0 (g:ℕ) (nw:J) (e f:W J) (d:e4) :
  Z7 g nw.s0 nw.s1 nw.a0 e f d =
   k8 g (nw::e0 e f (l4 d)):=by
 unfold Z7;rw[t8,t8,Vb,t8,L1]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||d8 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||d8 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (l4 d))|||d8 (l4 d))) =
   d8 (nw::e0 e f (l4 d)):=by
  simp only[e0,d8,S5,L2,Ah,S1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (d8 f).testBit r <;>
  cases (f5 (l4 d)).testBit r<;>cases (d8 (l4 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (nw::e0 e f (l4 d)) from congrArg (g^^^·) i]
 set h:=g^^^d8 (nw::e0 e f (l4 d))
 simp only[g3,Va,S4,e0,all_cons,all_append,all_reverse,
  m2,w9,n2,R8,Z2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Al (ws:d0) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d0.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Dw (ws:d0):∀ s d k,Al ws s d k=s5 (k5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A4 (d:ℕ) (ws:d0) (e:ℕ) (k:ℕ->ac):ac:=d0.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Dv (d:ℕ) (ws:d0):∀ e k,A4 d ws e k=n6 d (k5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (A4 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (A4 d tl (lor e w.a0) k) (A4 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def Q6 (j m k l:ℕ) (e:J) (h i:W J) (f:d0):ac :=
 s5 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 s5 i s1 d1 fun s2 d2 =>
 Al f s2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (n6 d h (lor g e.s0) fun c1 =>
      n6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (n6 d h (lor g e.a0) fun c1 =>
      n6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (n6 d h (lor g e.s1) fun c1 =>
      n6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma z6 (i:ℕ) (nw d:J) (f g:W J) (e:d0) :
  Q6 i nw.s0 nw.s1 nw.a0 d f g e =
   k8 i (nw::d::e0 f g (k5 e)):=by
 unfold Q6;rw[t8,t8,Dw,t8,L1]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f5 f)|||d8 f) |||
    ((lor nw.s1 d.s1|||f5 f)&&&f5 g)|||d8 g) |||
    (((lor nw.s1 d.s1|||f5 f)|||f5 g)&&&f5 (k5 e))|||d8 (k5 e))) =
   d8 (nw::d::e0 f g (k5 e)):=by
  simp only[e0,d8,f5,S5,L2,Ah,S1,h9,i5];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f5 f).testBit r <;>
  cases (d8 f).testBit r<;>cases (f5 g).testBit r<;>cases (d8 g).testBit r <;>
  cases (f5 (k5 e)).testBit r<;>cases (d8 (k5 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d8 (nw::d::e0 f g (k5 e)) from congrArg (i^^^·) j]
 set h:=i^^^d8 (nw::d::e0 f g (k5 e))
 simp only[g3,Dv,S4,e0,all_cons,all_append,all_reverse,
  m2,w9,n2,R8,Z2,i5,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def Q5 (k h g f:ℕ) (i j:W J) (e:d0):ac :=
 s5 i g 0 fun s1 d1 =>
 s5 j s1 d1 fun s2 d2 =>
 Al e s2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n6 d i l fun c1 =>
   n6 d j c1 fun c2 =>
   A4 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma Q2 (g:ℕ) (nw:J) (e f:W J) (d:d0) :
  Q5 g nw.s0 nw.s1 nw.a0 e f d =
   k8 g (nw::e0 e f (k5 d)):=by
 unfold Q5;rw[t8,t8,Dw,t8,L1]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||d8 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||d8 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (k5 d))|||d8 (k5 d))) =
   d8 (nw::e0 e f (k5 d)):=by
  simp only[e0,d8,S5,L2,Ah,S1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (d8 f).testBit r <;>
  cases (f5 (k5 d)).testBit r<;>cases (d8 (k5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (nw::e0 e f (k5 d)) from congrArg (g^^^·) i]
 set h:=g^^^d8 (nw::e0 e f (k5 d))
 simp only[g3,Dv,S4,e0,all_cons,all_append,all_reverse,
  m2,w9,n2,R8,Z2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def As (d:ℕ) (ws:W J)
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
lemma Eb (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  As d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m2 d w) with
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
   match f++l.filter (fun w=>!m2 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m2 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold As;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C9 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Xc (z:ℕ) (ws:W J):C9 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C9 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def s6 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C9 z ws)) false (beq z d)) false (beq z 0)
def m8 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C9 z ws)) false (beq z 0)
def m9 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C9 z ws)) false (beq z d)
lemma Dy {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  s6 d z ws=true:=by
 unfold s6;simp only[g3,Xc]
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
lemma Su {d z:ℕ} {ws:W J} (h:s6 d z ws=true) :
  m8 z ws=true:=by
 unfold s6 at h;unfold m8;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C9 z ws<;>simp_all
lemma Td {d z:ℕ} {ws:W J} (h:s6 d z ws=true) :
  m9 d z ws=true:=by
 unfold s6 at h;unfold m9;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C9 z ws<;>simp_all
def i4 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma j8 (xs:W J):∀ d k,i4 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i4 xs (x::d) k=_;rw[ih];simp
def u0 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Eh (d:ℕ) (ws:W J):u0 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u0];rfl
  | cons _ _=>simp[u0]
def u4 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def y5 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g9 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma v6 (ws:W J):g9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g9 _+1=_+1;rw[ih]
def i8 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def i9 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def At (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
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
       i4 l j fun r =>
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
     (s6 k tt ws))
    (beq (land f d) d))
  (B1 ls a.tt tt)
def C8 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (At k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def K4 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n3) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i8 d tt i j h g o a b fun nw=>i4 s (F7 l) fun m=>i4 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (m8 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def K7 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n3) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;i9 d tt i j h g p a b fun nw=>i4 t (F7 l) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (m9 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K8 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n3) (f:W J) (e:ℕ):ac :=
 n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (K7 o n g d pz j ws a b k h f l i tt) (i0 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (K4 n g d pz j ws a b k h f l i tt) (i0 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F5 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n3) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i8 e tt o v n l x a b fun nw =>
       i4 z0 (F7 t) fun m=>i4 z m fun r=>k nw r)
      (i9 e tt o v n l x a b fun nw =>
       i4 z0 (F7 t) fun m=>i4 z m fun r=>k nw r)
      u)
    (Bool.rec (m8 tt ws) (m9 z1 tt ws) u)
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
def S6 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n3) (i:W J) (g:ℕ):ac:=n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F5 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i0 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F5 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i0 ls a.tt b.tt tt))) r [] g)) t i g
def A6 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac)
  (l2:e4):ac :=
 let q (a:J) (f:W J) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e4.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v0 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d0->ℕ->ac)
  (l1:d0):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d0.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def L5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d0) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i8 d tt f i h e l a b fun nw=>i4 o (k5 j) fun m=>i4 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (m8 tt ws)
def L9 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d0) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;i9 d tt f i h e n a b fun nw=>i4 p (k5 j) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (m9 l tt ws)
def C6 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d0) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i8 e tt n t h g l a b fun nw=>i4 q (k5 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (m8 tt ws)) (Q6 s h g l d o q k)) (B2 s j h l d.s0 d.a0)) (beq (land i f) f)
def C7 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d0) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n u h g l a b fun nw=>i4 q (k5 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (m9 t tt ws)) (Q6 s h g l d o q k)) (B2 s j h l d.s0 d.a0)) (beq (land i f) f)
def Ag (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d0) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i8 e tt i n h g o a b fun nw=>i4 s (k5 j) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (m8 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Aj (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d0) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;i9 e tt i o h g p a b fun nw=>i4 t (k5 j) fun m=>i4 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (m9 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E6 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d0) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (L5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def E9 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d0) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (L9 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def R5 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d0) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C6 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (L5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def R6 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d0) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (L9 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o3 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d0) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Ag j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C6 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C6 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (L5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o4 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d0) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Aj j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (L9 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Av (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d0) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E6 l e d pz h ws a b j f i k g tt)
       (R5 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (R5 l e d pz h ws a b a j f i k g tt)
       (o3 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Az (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d0) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E9 i m e d pz h ws a b k f j l g tt)
       (R6 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (R6 i m e d pz h ws a b a k f j l g tt)
       (o4 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Aa (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d0):ac :=
 let dA:=E6 s o k pz r ws
 let dO:=E9 v s o k pz r ws
 let m (a:J) (e:W J) (l:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d0) (d:ℕ):ac :=
  d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d0.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G1 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d0):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E6 m h e pz l ws
   let drO:=E9 n m h e pz l ws
   let doA:=Av m h e pz l ws
   let doO:=Az n m h e pz l ws
   s5 ws 0 0 fun _ d =>
   As (xor m d) ws
    (Ax pz h ws fun _ p=>v0 ls doA doO p)
    (fun v1 =>
     v0 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v0 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Aa n m h e ls pz l ws l1d))
  (Ax pz h ws fun _ p =>
   v0 ls (o3 m h e pz true l ws) (o4 n m h e pz true l ws) p)
  (beq o m)
def K1 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d0) (tt:ℕ):ac :=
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
        i4 t (k5 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (m8 tt ws))
      (Q5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def K3 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d0) (tt:ℕ):ac :=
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
        i4 t (k5 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (m9 u tt ws))
      (Q5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Aq (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e4):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e4) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i8 g tt x z1 j i q a b fun nw=>i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
     (i9 g tt x z1 j i q a b fun nw=>i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
     z0)
    (Bool.rec (m8 tt ws) (m9 zc tt ws) z0)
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
       (Z7 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A6 ls za zb l2
def M5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d0):ac :=
 Bool.rec
  (v0 ls (fun a _ b _=>K1 h e d pz f ws a b)
          (fun a _ b _=>K3 i h e d pz f ws a b) j)
  (Ba ws fun _ l2=>Aq i h e d ls pz f ws l2)
  (beq g h)
def M6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e4):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e4) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i8 g tt h l x q z0 a b fun nw =>
         i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
        (i9 g tt h l x q z0 a b fun nw =>
         i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
        w)
     (Bool.rec (m8 tt ws) (m9 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (k8 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 A6 ls y za l2
def T0 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g9 ws;let d:=succ nk;Bool.rec (Bool.rec false (T7 ws fun h l0=>Bool.rec false (Bool.rec (S6 j k g e d sz ls pz f ws l0 [] 0) (K8 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u0 i ws)
def T5 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g9 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Ba ws fun d l2=>Bool.rec (C8 h j g d ls pz true i ws ws []) true (M6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Am ws fun d l1d=>Bool.rec (C8 h j g d ls pz true i ws ws []) true (G1 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Am ws fun d m=>Bool.rec (C8 h j g d ls pz false i ws ws []) true (M5 h j g f d ls pz k ws m)) (beq sz e)) (T7 ws fun d l0=>Bool.rec false (K8 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u0 l ws)
def u9 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u0 d ws,fun _ _ ws=>u0 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u4 false d f ws,fun _ _ ws=>u4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y5 false h d f ws,fun _ _ ws=>y5 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(T0 h d i g e (succ (succ k2)) ih0,T5 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j6 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (u9 g d e h f k).2 ls pz ws else (u9 g d e h f k).1 ls pz ws
lemma R3 (f e g h d k:ℕ) :
  u9 f e g h d (k+3) =
   (T0 f e h d (shiftRight d 5) (k+2)
    (u9 f e g h d (k+2)).1,
    T5 f e h d (shiftRight d 5) (k+2)
    (u9 f e g h d (k+2)).1
    (u9 f e g h d (k+2)).2):=by
 rfl
def A9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i2:=if chkT then (if beq (c9 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k8 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j5 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i2 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i0 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then m9 v tt ws else m8 tt ws) then [] else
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
 let other:=lor pmCut (c9 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A9 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B2 g other j n a.s0 a.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B2 g other j n b.s0 b.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j7 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i2
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e5 d b
  let r:=e0 j k g
  j5 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j5 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j7 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i3 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i2
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e5 d a
  j7 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i3 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F4 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i2 :=
 let tt:=xor h a.tt
 if !B1 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !s6 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c9 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def u5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i2
 | [],_,_=>[]
 | a::post,h,d =>
  F4 g i f e sz ls pz ws a d (h.reverse++post) post ++
  u5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def v5 (f g e nk:ℕ) (p:ac×i2):W (ac×i2) :=
 let sz:=g9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c9 false p.2.ws) g then
   (i3 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i3 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma l7 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma l8 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i2->ac) :
  (A9 d chkT chkS ls pz c).any f =
   if chkT then (beq (c9 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (k8 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A9;cases chkT<;>cases chkS<;>cases beq (c9 false c) d<;>cases k8 d c<;>simp
lemma Q7 (nw a b:J) (e f d:W J) :
  c9 false (nw::a::b::e0 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e0,l9,n5,z9,Ac,e5,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma z7 (nw a:J) (e f d:W J) :
  c9 false (nw::a::e0 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e0,l9,n5,z9,Ac,e5,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma Uc (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (K4 l e (shiftRight e 5) pz j ws a b k (b4 f) m n (q5 f) (land a.tt b.tt))
   (i0 ls a.tt b.tt (land a.tt b.tt))) =
  (j5 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e0 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold K4 i8 j5 e0;simp only[g3,j8,Z3,l9,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i0 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c9 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases m8 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m8 (land a.tt b.tt) ws<;>simp[i,g,l8]
lemma Uj (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (K7 g m e (shiftRight e 5) pz k ws a b l (b4 f) n o (q5 f) (lor a.tt b.tt))
   (i0 ls a.tt b.tt (lor a.tt b.tt))) =
  (j5 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e0 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold K7 i9 j5 e0;simp only[g3,j8,Z3,l9,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i0 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c9 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases m9 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m9 g (lor a.tt b.tt) ws<;>simp[j,i,l8]
lemma R7 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K8 i l d (shiftRight d 5) ls pz f ws (q5 m) g n =
    (i3 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h8 (lor a.tt b.tt) fun tt=>Bool.rec false (K7 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i0 ls a.tt b.tt tt))) true (h8 (land a.tt b.tt) fun tt=>Bool.rec false (K4 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i0 ls a.tt b.tt tt)))
    (q5 m) k j =
   (j7 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h8 (lor a.tt b.tt) fun tt=>Bool.rec false (K7 i l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q5 h) tt) (i0 ls a.tt b.tt tt))) true (h8 (land a.tt b.tt) fun tt=>Bool.rec false (K4 l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q5 h) tt) (i0 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[j7,e5,aq];rw[Bool.or_assoc];congr 1
   . rw[f2];simpa only[e0,bd] using Uc i l d e ls pz f ws a b j g k h
   . congr 1;rw[f2];simpa only[e0,bd] using Uj i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K8
  change Bool.rec (motive:=fun _=>ac) (K8 i l d (shiftRight d 5) ls pz f ws (q5 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i3,e5,aq];congr 1;exact o a g q [] n
lemma Du (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   S6 h o d (shiftRight d 5) e sz ls pz l ws (q5 r) i n =
    (i3 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (h8 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (h8 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h8 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F5 h o d (shiftRight d 5) e sz pz l ws g a b j (b4 f) i k (q5 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i0 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j5 h o d false e sz ls pz ws a b a.s0 b.s0 j (e0 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F5 i8 i9 j5 e0
  simp only[f2,g3,A8,j8,Z3,l9,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i0 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases m8 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l7,l8,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i0 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases m9 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l7,l8,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold S6
  change Bool.rec (motive:=fun _=>ac) (S6 h o d (shiftRight d 5) e sz ls pz l ws (q5 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i3,e5,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n3.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h8 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (h8 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (h8 (lor a.lo b.lo) fun p=>h8 (lor a.hi b.hi) fun q =>
            F5 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i0 ls a.tt b.tt tt))) true (h8 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (h8 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (h8 (land a.lo b.lo) fun p=>h8 (land a.hi b.hi) fun q =>
            F5 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i0 ls a.tt b.tt tt)))
     (q5 rem2) k j =
    (j7 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h8 (lor a.tt b.tt) _)) true (h8 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[j7,e5,aq,bd];congr 1
    . rw[f2];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e0] at hF;exact hF
    . congr 1;rw[f2];have hT:=v true a b j i k f;simp only[↓reduceIte,e0] at hT;exact hT
  exact z u [] n
lemma Ae (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C8 i l e j ls pz d k ws o g=true ->
    (u5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C8 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[u5,aq,af];rcases h with h1 | h2
  . left;unfold F4;simp only[At,g3,j8,l9] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B1 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:s6 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A8,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             l7,List.any_cons,bc,bq,p,ak,
             <- u,l9,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c9 false g) (c9 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c9 false g) (c9 false m)) a.a0) a.s0) l=true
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
abbrev J0 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (a:J) (pre:W J) (l:e4) (mid:W J) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h8 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h8 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev P7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (a:J) (pre:W J) (l:e4) (mid:W J) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (h8 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (h8 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h8 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev P6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (a:J) (pre:W J) (l:e4) (mid:W J) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h8 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (h8 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h8 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (a:J) (pre:W J) (l:e4) (mid:W J) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h8 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev M7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (a:J) (pre:W J) (l:e4) (mid:W J) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h8 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (h8 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev U0 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (l:e4) (pre:W J) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (J0 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev U1 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (l:e4) (pre:W J) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (P6 ls doAnd doOr a pre rest [] pre1 pre0) (P7 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (J0 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev U2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac) (l:e4) (pre:W J) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (M7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma S0 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i0 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) (land a.tt b.tt)=true ->
   (j5 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e0 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i0 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) (lor a.tt b.tt)=true ->
   (j5 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e0 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A6 ls p u (f3 ws)=true ->
   (i3 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (b9 xs) x.s1=b9 (x::xs):=fun x xs=>by
  change b9 xs|||x.s1=x.s1|||b9 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b9 d) (b9 e)) b.s1=lor (b9 d) (b9 (b::e)):=fun d e b=>by
  change (b9 d|||b9 e)|||b.s1=b9 d|||(b.s1|||b9 e);rw[bk,bl (b9 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A6;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   J0 p u a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true ->
   (j7 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h8 (lor a.tt b.tt) fun tt=>u a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) tt)) true (h8 (land a.tt b.tt) fun tt=>p a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) tt)=true at h;rw[e8,e8,f2,f2,af,af] at h;simp only[j7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (n8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (n8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   P7 ls p u a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true ->
   (j7 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j7,e5,aq,af];rcases h with h1 | h2
   . simp only[f2,g3,A8] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   P6 ls p u a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true ->
   (j7 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z9 a.tt b.tt);exact zf a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M8 ls u a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true ->
   (j7 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j7,e5,aq,af];rcases h with h1 | h2
   . simp only[f2,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   M7 ls p u a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true ->
   (j7 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z9 a.tt b.tt);exact zf a b d e f l (n8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   U0 p u (f3 g) d (b9 d) (b4 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i3,e5,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   U1 ls p u (f3 g) d (b9 d) (b4 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i3,e5,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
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
   U2 ls p u (f3 g) d (b9 d) (b4 d)=true ->
   (i3 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i3,e5,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i3,e5,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma R2 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j5 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e0 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j5 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e0 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) (lor a.tt b.tt)=true) :
  (i3 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A6 ls q w (f3 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (b9 xs) x.s1=b9 (x::xs):=fun x xs=>by
  change b9 xs|||x.s1=x.s1|||b9 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b9 d) (b9 e)) b.s1=lor (b9 d) (b9 (b::e)):=fun d e b=>by
  change (b9 d|||b9 e)|||b.s1=b9 d|||(b.s1|||b9 e);rw[bk,bl (b9 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A6;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   J0 q w a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h8 (lor a.tt b.tt) fun tt=>w a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) tt)) true (h8 (land a.tt b.tt) fun tt=>q a b (lor (b9 d) (b9 e)) (b9 f) (lor (b4 d) (b4 e)) (b4 f) d e (f3 f) tt)=true;rw[e8,e8,f2,f2,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P7 ls q w a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g3,A8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(n8 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Z5 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f2,g3,A8];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(n8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P6 ls q w a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(n8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dn a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M8 ls w a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(n8 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Z5 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f2,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(n8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M7 ls q w a d (f3 g) e (lor (b9 d) (b9 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(n8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dn a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i3 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U0 q w (f3 g) d (b9 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i3,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i3 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U1 ls q w (f3 g) d (b9 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i3,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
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
   (i3 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U2 ls q w (f3 g) d (b9 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i3,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i3,e5,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:b9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma R4 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d0->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e4->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b9 h) d e (f4 ck h) tt =
   fAnd a b f (b9 h) (lor (b4 d) (b4 e)) (b4 h) d e (f3 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b9 h) d e (f4 ck h) tt =
   fOr a b f (b9 h) (lor (b4 d) (b4 e)) (b4 h) d e (f3 h) tt)
  (ws:W J) :
  v0 ls n o (f4 ck ws)=A6 ls fAnd fOr (f3 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d0):=d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d0):=d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d0):=d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d0):=d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d0):=d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f4 ck g) e f=J0 fAnd fOr a d (f3 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f4,f3,J0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f4 ck g) e f=P7 ls fAnd fOr a d (f3 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f4,f3,P7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f4 ck g) e f=P6 ls fAnd fOr a d (f3 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f4,f3,P6] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f4 ck g) e f=M8 ls fOr a d (f3 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f4,f3,M8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f4 ck g) e f=M7 ls fAnd fOr a d (f3 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f4,f3,M7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f4 ck g) d i=U0 fAnd fOr (f3 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,U0];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f4 ck g) d i=U1 ls fAnd fOr (f3 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,U1];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d0.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f4 ck g) d i=U2 ls fAnd fOr (f3 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f4,f3,U2];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v0 A6;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma C2 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d0) (tt:ℕ) :
  E6 j e d pz h ws a b i f k l g tt =
  o3 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E6 o3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma C3 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d0) (tt:ℕ) :
  E9 i k e d pz h ws a b j f l m g tt =
  o4 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold E9 o4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma F1 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d0) (tt:ℕ) :
  Av l e d pz h ws a ka b kb j f i k g tt =
  o3 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Av
 cases ka<;>cases kb
 . exact C2 ..
 . simp[R5,o3,g3]
 . simp[R5,o3,g3]
 . rfl
lemma F3 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d0) (tt:ℕ) :
  Az i m e d pz h ws a ka b kb k f j l g tt =
  o4 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Az
 cases ka<;>cases kb
 . exact C3 ..
 . simp[R6,o4,g3]
 . simp[R6,o4,g3]
 . rfl
lemma Dk (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d0) :
  Aa g h e d ls pz f ws l1 =
  v0 ls (fun a _ b _=>E6 h e d pz f ws a b)
         (fun a _ b _=>E9 g h e d pz f ws a b) l1:=by
 unfold Aa v0;rfl
lemma Y4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d0} {tt:ℕ} :
  o3 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o3 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma Y5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d0} {tt:ℕ} :
  o4 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o4 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d7 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev A3 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 h8 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (h8 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h8 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h8 (xor zlo zhi) fun zs1 =>
    h8 (lor (lor (lor (b9 pre) (b9 mid)) (b9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (h8 (land zlo zs1) fun zs0=>h8 (xor zs1 zs0) fun za0=>Bool.rec (i8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l4 (f3 post)) fun m=>i4 pre m fun r=>k nw r) (i9 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l4 (f3 post)) fun m=>i4 pre m fun r=>k nw r) isOr) (Bool.rec (m8 tt ws) (m9 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (h8 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (k8 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (h8 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (h8 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Wc (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G1 m j d (shiftRight d 5) (b4 ws) ls pz l ws (f4 (fun _=>false) ws)=true ->
   (i3 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i0 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o4 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (f4 ck' f) (lor a.tt b.tt)
    else o3 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (f4 ck' f) (land a.tt b.tt))=true ->
   (j5 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) (e0 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o3,o4,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f8 h;rw[e8,e8,e8,af,af,af] at h;unfold j5
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j3]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1
     first | unfold L5 at h1 | unfold L9 at h1
     obtain ⟨hf,h1⟩:=f8 h1;simp only[j3] at hb
     (first | unfold i8 at h1 | unfold i9 at h1)
     simp only[j8,m0] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f8 h2;obtain ⟨hb,h2⟩:=f8 h2;simp only[j3] at hb
     first | unfold C6 at h2 | unfold C7 at h2
     obtain ⟨zh,h2⟩:=f8 h2;obtain ⟨u,h2⟩:=f8 h2;simp only[j3] at u;obtain ⟨r,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     (first | unfold i8 at h2 | unfold i9 at h2);simp only[j8,m0] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af]
     first
     | (have hd:=z6 j (d7 d false a b) a g i (f4 ck' f);simp only[d7,ae,↓reduceIte,m0] at hd;rw[hd] at r)
     | (have hd:=z6 j (d7 d true a b) a g i (f4 ck' f);simp only[d7,↓reduceIte,m0] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f8 h3;obtain ⟨hb,h3⟩:=f8 h3;simp only[j3] at hb
     first | unfold C6 at h3 | unfold C7 at h3
     obtain ⟨zg,h3⟩:=f8 h3;obtain ⟨u,h3⟩:=f8 h3;simp only[j3] at u;obtain ⟨r,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     (first | unfold i8 at h3 | unfold i9 at h3);simp only[j8,m0] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af]
     first
     | (have hd:=z6 j (d7 d false a b) b g i (f4 ck' f);simp only[d7,ae,↓reduceIte,m0] at hd;rw[hd] at r)
     | (have hd:=z6 j (d7 d true a b) b g i (f4 ck' f);simp only[d7,↓reduceIte,m0] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f8 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Ag at h4 | unfold Aj at h4
     obtain ⟨z0,h4⟩:=f8 h4;obtain ⟨y,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i8 at h4 | unfold i9 at h4);simp only[j8,m0] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af]
     first
     | (have hc:=(Q7 (d7 d false a b) a b g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(Q7 (d7 d true a b) a b g i f).symm;simp only[d7,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d0->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o3 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o4 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v0 ls fA fO (f4 ck' ws)=true ->
    (i3 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[R4 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f4 ck' (l4 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f4 ck' (l4 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j0])
   (fun _ _ _ _ _ _ _=>by simp only[j0]) ws] at z
  exact S0 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j0,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j0,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G1
 cases n:beq (b4 ws) j
 . rw[t8];dsimp only;rw[Eb]
   cases ws.filter (fun w=>!m2 (xor j (0|||(0&&&f5 ws)|||d8 ws)) w) with
   | nil =>
    rw[S9];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F3];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F1] at h;exact h) | (rw[C2] at h;exact Y4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[C3] at h;exact Y5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F1] at h;exact h) | (rw[C2] at h;exact Y4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[C3] at h;exact Y5 h))
     | cons u3 tl3 =>
      rw[Dk];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C2] at h;exact Y4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C3] at h;exact Y5 h)
 . rw[S9];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Wb (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  M5 l j e (shiftRight e 5) (b4 ws) ls pz k ws (f4 (fun _=>false) ws)=true ->
   (i3 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold M5
 cases beq (b4 ws) j
 . intro x
   rw[R4 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>K1 j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (l4 f)) tt)
    (fun a b y p _ _ g i f tt=>K3 l j e (shiftRight e 5) pz k ws a b y p g i (f4 (fun _=>false) (l4 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j0])
    (fun _ _ _ _ _ _ _=>by simp only[j0]) ws] at x
   refine S0 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[K1,K3] at h;simp only[j0] at h;obtain ⟨hb,h⟩:=f8 h;obtain ⟨z,h⟩:=f8 h;obtain ⟨m,h⟩:=f8 h;obtain ⟨n,h⟩:=f8 h;obtain ⟨hf,h⟩:=f8 h;simp only[j3] at hb m;rw[e8] at m
    (first | unfold i8 at h | unfold i9 at h);simp only[j8,m0] at h
    unfold j5
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j3,aq,bc,l7,l8,af,bq]
    first
    | (have hd:=Q2 j (d7 e false a b) g i (f4 (fun _=>false) f);simp only[d7,ae,↓reduceIte,m0] at hd;rw[hd] at n)
    | (have hd:=Q2 j (d7 e true a b) g i (f4 (fun _=>false) f);simp only[d7,↓reduceIte,m0] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[T4];unfold Aq;refine S0 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f8 h;rw[e8,af] at h;unfold j5
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j3]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f8 h1;simp only[j3] at hb;obtain ⟨m,h1⟩:=f8 h1;simp only[j3] at m;obtain ⟨n,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
      (first | unfold i8 at h1 | unfold i9 at h1);simp only[j8,j0] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq]
      first
      | (have hd:=R0 j (d7 e false a b) g i (f3 f);simp only[d7,ae,↓reduceIte,j0] at hd;rw[hd] at n)
      | (have hd:=R0 j (d7 e true a b) g i (f3 f);simp only[d7,↓reduceIte,j0] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f8 h2;obtain ⟨z1,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
        (first | unfold i8 at h2 | unfold i9 at h2);simp only[j8,j0] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq]
        first
        | (have hc:=(z7 (d7 e false a b) a g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z7 (d7 e true a b) a g i f).symm;simp only[d7,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f8 h3;obtain ⟨z0,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
        (first | unfold i8 at h3 | unfold i9 at h3);simp only[j8,j0] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq]
        first
        | (have hc:=(z7 (d7 e false a b) b g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z7 (d7 e true a b) b g i f).symm;simp only[d7,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Wd (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  M6 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f3 ws)=true ->
   (i3 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i0 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   A3 m n f d sz pz k ws l a b i j e=true ->
   (j5 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b9 i) (b9 j)) (e0 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[A3,ae,↓reduceIte] at g h;rw[f2] at h;obtain ⟨z,h⟩:=f8 h;rw[f2,f2,f2,f2,e8,e8,e8,af,af,af] at h;unfold j5
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j3]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1;simp only[j3] at hb;rw[f2,f2] at h1;(first | unfold i8 at h1 | unfold i9 at h1);simp only[j8,j0] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f8 h2;simp only[j3] at hb;rw[f2] at h2;obtain ⟨y,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2;rw[f2,f2] at h2;(first | unfold i8 at h2 | unfold i9 at h2);simp only[j8,j0] at h2;simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f8 h3;simp only[j3] at hb;rw[f2] at h3;obtain ⟨x,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3;rw[f2,f2] at h3;(first | unfold i8 at h3 | unfold i9 at h3);simp only[j8,j0] at h3;simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f2] at h4;obtain ⟨q,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4;rw[f2,f2] at h4;(first | unfold i8 at h4 | unfold i9 at h4);simp only[j8,j0] at h4;simp only[hf,ai,ae,↓reduceIte,aq,l7,l8,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f8 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold M6
 exact S0 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[A3,f2,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[A3,f2,↓reduceIte] using h))
lemma Vr (f i m g e k2:ℕ) (p:ac×i2) :
  j6 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u0 i p.2.ws||(v5 f g e (succ (succ k2)) p).any
    (fun q=>j6 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j6 v5;simp only[s,ae,↓reduceIte,aj,an,R3];unfold T0;simp only[e8,T3,l9,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Du f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[R7 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j6 v5;simp only[s,↓reduceIte,ai,ao,R3];unfold T5;simp only[e8,T3,T4,Ea,l9,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;have hle_all:g9 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g9 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g9 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g9 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g9 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g9 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact Wd f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Ae f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Wc f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[l9] using hb)
           . right;exact Ae f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Wb f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[l9] using hb)
         . right
           have y:false=ble (succ (g9 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Ae f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[R7 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Sy (f d g i e k2:ℕ) (ps:W (ac×i2))
  (k:ps.all (fun p=>!u0 d p.2.ws)=true)
  (j:(ps.flatMap (v5 f i e (succ (succ k2)))).all
   (fun q=>!j6 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u0 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Vr f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (v5 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Tg (g d f h e k2:ℕ) (rs:W i2)
  (j:rs.all (fun s=>!u0 d s.ws)=true)
  (i:(rs.flatMap (fun s=>v5 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j6 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j6 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Sy g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x0 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c9 (!beq l.length (k+1)) l) f&&(if beq l.length k then k8 f l else true)
end FastEval
section Soundness
def M1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c6 x l<=1/\(c6 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q7 pairs w.tt
 hhi:w.hi=q6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:M1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:M1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n1 lanes.length^^^w.c
lemma m7 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  M1 w.c d.length (fun l=>g0 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o7];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ar i g;refine ⟨h1,fun he=>(t6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r8,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m3 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r8,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma u7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r8,r7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Ux {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Wr {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n1 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Wn]
 . rw[ha.hhi,hb.hhi,Wl]
 . refine ⟨r6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ar u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q8];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t4 ha.hb.1,fun l hl=>?_⟩;rw[t7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q8,uP (h2 he).1,vP (h2 he).2,cm]
lemma Xe {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n1 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Xb]
 . rw[ha.hhi,hb.hhi,Wt]
 . refine ⟨t4 ha.ha.1,fun l hl=>?_⟩;rw[t7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ar u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r9];rcases h2 he with h | h
   . rw[uP h,bl,z8 (by rw[bn,cm])]
   . rw[vP h,z8 (by rw[bn,cm])]
lemma Ws {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Wo (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Wm (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,r8,r7]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[K6 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[K6 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Vi {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c6 pz l)
  (v:∀ l < e.length,c6 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c6 w.a l=1/\c6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Dz (Z6 _) (m7 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Dz (Z6 _) (m7 hb).1;have x:a.c < 64^e.length:=(m7 ha).1;have hbc_lt:b.c < 64^e.length:=(m7 hb).1
 have j:=Y6 e.length pz (a.c&&&b.c) m (t4 x) (fun l hl=>by
  rw[t7];have:=v l hl;have:=((m7 ha).2 l hl).1;have:=((m7 hb).2 l hl).1;have:=(T2 (by omega:c6 a.c l<=1) (by omega:c6 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=r6 (t4 ha.ha.1) (t4 hb.ha.1);have k:zc < 64^e.length:=r6 (r6 ha.ha.1 hb.ha.1) (t4 ha.hb.1)
   have f:∀ l < e.length,c6 d l<=1/\c6 d l+c6 (a.c&&&b.c) l=c6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Uz h1 h2 h3 h4 h5 h6
    have t:c6 a.nc l=1^^^(c6 a.a l|||c6 a.b l):=by
     rw[ha.hnc,ha.hc,L4,J8 _ _ hl,o7]
    have s:c6 b.nc l=1^^^(c6 b.a l|||c6 b.b l):=by
     rw[hb.hnc,hb.hc,L4,J8 _ _ hl,o7]
    have z:c6 a.c l=c6 a.a l|||c6 a.b l:=by rw[ha.hc,o7]
    have y:c6 b.c l=c6 b.a l|||c6 b.b l:=by rw[hb.hc,o7]
    simpa[d,zc,o7,t7,t,s,z,y] using u
   have i:=l5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dm e.length _ _ i.1 h.1 (fun l hl=>by
    change c6 (pz - d) l=c6 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=r6 (t4 ha.hb.1) (t4 hb.hb.1);have k:zc < 64^e.length:=r6 (t4 ha.ha.1) (r6 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c6 d l<=1/\c6 d l+c6 (a.c&&&b.c) l=c6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Vg h1 h2 h3 h4 h5 h6
    have t:c6 a.nc l=1^^^(c6 a.a l|||c6 a.b l):=by
     rw[ha.hnc,ha.hc,L4,J8 _ _ hl,o7]
    have s:c6 b.nc l=1^^^(c6 b.a l|||c6 b.b l):=by
     rw[hb.hnc,hb.hc,L4,J8 _ _ hl,o7]
    have z:c6 a.c l=c6 a.a l|||c6 a.b l:=by rw[ha.hc,o7]
    have y:c6 b.c l=c6 b.a l|||c6 b.b l:=by rw[hb.hc,o7]
    simpa[d,zc,o7,t7,t,s,z,y] using u
   have i:=l5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dm e.length _ _ i.1 h.1 (fun l hl=>by
    change c6 (pz - d) l=c6 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Tb {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c6 (a.c&&&b.c) l<=c6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,t7,o7]
 . exact Tr h1 h2 h3 h4
 . exact Ud h1 h2 h3 h4
lemma Wh (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Wq (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F6 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Vy (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E5 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:i7 (e7 M) (g1 M) f nu zs (ws.map J.tt).toFinset) :
  c9 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l6,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Sp (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Wh M e[r].1 e[r].2) (Wq M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m3 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m3 (k w hw)] at j;simp[hr] at j
lemma Z0 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:i7 (e7 M) (g1 M) e 0 zs (ws.map J.tt).toFinset) :
  c9 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l6,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Sq (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F6 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m6 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m6 (i w hw)] at g;simp[hr] at g
lemma C4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i7 (e7 M) (g1 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c9 false ws=2^d.length - 1:=by
 have f:=n7 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l6,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Y9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F6 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m6 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m6 (l w hw)] at i;simp[hr] at i
lemma Y1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i7 (e7 M) (g1 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=n7 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Y9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F6 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F6 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F6 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Vy M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=n7 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Y9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F6 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Df {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  k8 (2^e.length - 1) ws=true:=by
 rw[L1,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d8 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m6 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m3 (h w hw)];simp[hr,l.1,l.2]
  have k:(d8 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m3 (h w' hw')];simp[hr,g,i]
    have p:=J9 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m3 (h w' hw')];simp[hr,g,i]
    have p:=J9 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[u7 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m3 (h w hw)];simp[hr,m.1,m.2]
  have k:(d8 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m3 (h w' hw')];simp[hr,g,i]
    have p:=J9 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m3 (h w' hw')];simp[hr,g,i]
    have p:=J9 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m2;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Uh,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m3 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m3 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[u7 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w9 at n;split_ifs at n
       . rw[m3 (h w hw)] at n;simp[hr] at n
       . rw[u7 (h w hw)] at n;simp[hr] at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
lemma Y7 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i7 (e7 M) (g1 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  k8 (2^f.length - 1) ws=true:=by
 have g:=n7 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C4 hp m j h (Nat.le_refl _) (by omega);refine Df ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l6,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m6 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Y1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Df ws j R S hR hS n q
lemma Ui {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i7 (e7 M) (g1 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c9 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c9 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=n7 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=C4 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l6,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m6 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Y1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[l6];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m3 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m6 e];simp[hi,m,l]
       . left;rw[l6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m3 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m3 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m6 e];simp[hi]
 . right;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m3 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[u7 e];simp[hi,m,l]
       . left;rw[l6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m3 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[u7 e];simp[hi]
lemma Dt {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i7 (e7 M) (g1 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  B2 (2^d.length - 1) (c9 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=n7 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=C4 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l6,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m6 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Y1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[l6];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m3 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c9 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i5,i5,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m6 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m6 f];simp[hi,p,o]
        . left;left;rw[l6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m3 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[u7 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[u7 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m3 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[u7 e,u7 f];simp[hi]
    . rw[u7 e,m6 f];simp[hi]
    . rw[m6 e,u7 f];simp[hi]
    . rw[m6 e,m6 f];simp[hi]
 unfold B2;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Z1 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i7 (e7 M) (g1 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  u4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q9 j h;simp[u4,ha]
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
     simp only[e7,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[u4,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[u4,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[u4,e8,af,beq_eq,i5];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q9 j hs';simp only[g1,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[u4,e8,hx,t]
lemma Do {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (qf:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i7 (e7 M) (g1 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  y5 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Z1 qf h h1
   cases ws with
   | nil=>simp[u4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y5,u4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[u4,e8,af,beq_eq] at zw;simp only[y5,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[u4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=n7 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 s2,
      za.toNat+o.toNat<=nb.toNat /\
      q3 (e7 M) (g1 M) za (ws.map J.tt).toFinset z1 s1 /\
      q3 (e7 M) (g1 M) o s1 z2 s2/\s2={e}:=by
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
       simp only[y5,e8,af,beq_eq,h9,i5];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[y5,e8,af,beq_eq,h9,i5,r0];rcases zn with he | he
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
        simp only[y5,e8,af,beq_eq,h9,i5,r0];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[y5,e8,af,beq_eq,h9,i5]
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
def h7 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c6 w.c l).sum
lemma Tj {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h7 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[h7]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m7 g).2 l hl;simp only[h7,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g0 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold h7 at iht;omega
  . have n:c6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q4 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c6 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m5 (e7 e) (g1 e) u un (f e) av /\
   (∀ w ∈ ws,j4 e av (w.tt&&&e)) /\
   c6 pz l+lb_l+h7 ws l=32+u+k
lemma Tu {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q4 d e k nu2 pz ws) (hle:f<=nu2) :
  q4 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E7 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q4 avM_fn d k nu pz ws)
  (z0:i7 (e7 M) (g1 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 d.length=f6 d.length:=by
 rw[t5 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j4 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Cw f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ds r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K9 g (by omega) z)
 have hfc:=Tj z2 y hl;omega
lemma Te {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i2),
   (c ∈ j5 k m i d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor e (c9 d l1)) (e0 l (l1.reverse++j) f) f false \/
    c ∈ j5 k m i d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor e (c9 d l1)) (e0 l (l1.reverse++j) f) f true) ->
   c ∈ j7 k m i d g sz ls pz ws a (e5 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j7,bp,List.reverse_nil,A5,i5,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j7,bp];right;apply ih (y::j) (lor e (e5 d y)) f c;simpa[be,bd,n5,i5,bk] using hc
lemma Tf {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i2),
   (c ∈ j5 j k h d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e0 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j5 j k h d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e0 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i3 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i3,bp,List.reverse_nil,A5,i5,cs] at hc ⊢;left;exact Te l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i3,bp];right;apply ih (y::i) (lor e (e5 d y)) l1 f c;simpa[be,bd,n5,i5,bk] using hc
lemma Un {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i2),
   c ∈ F4 i j g f sz ls pz ws a (lor d (c9 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ u5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,u5,bp,List.reverse_nil,A5,i5,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,u5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n5,e5,i5,bk] using hc
lemma Ec {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):h7 l1 l=h7 l2 l :=
 (hp.map _).sum_eq
lemma So {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q4 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c6 pz l)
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
  q4 y e k nu pz' qd /\
  (z0 < 64^e.length/\∀ l < e.length,c6 z0 l<=62 /\
   c6 z0 l+c6 nw.c l=c6 pz l+c6 (a.c&&&b.c) l):=by
 have g:=m7 j;have h:=m7 n;have zn:a.c&&&b.c < 64^e.length:=t4 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r6 (r6 j.ha.1 n.ha.1) (t4 j.hb.1)
  . exact r6 (t4 j.ha.1) (r6 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c6 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,t7,o7]
  . exact Ut h1 h2 h3 h4
  . exact Uy h1 h2 h3 h4
 have zg:∀ l < e.length,c6 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[t7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (T2 h1 h2).1
 have zm:=Y6 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l5 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Tb j n m
 have d:∀ l < e.length,c6 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c6 ((pz+(a.c&&&b.c)) - nw.c) l+c6 nw.c l=c6 pz l+c6 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c6 (a.c&&&b.c) l<=c6 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m5 (e7 zo) (g1 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j4 zo av' (w.tt&&&zo)) /\
    c6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h7 ws l=c6 a.c l+c6 b.c l+h7 r l:=by
   rw[Ec v l];simp only[h7,bL,da];omega
  have hsum_nwr:h7 (nw::r) l=c6 nw.c l+h7 r l:=by
   simp only[h7,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c6 a.c l=0/\c6 b.c l=0
  . rcases Di av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,De zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:c6 (a.c&&&b.c) l=0:=by rw[t7,t.1,t.2];rfl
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
      . have qa:c6 (a.c&&&b.c) l=0:=by rw[t7,t.1,t.2];rfl
        omega
  . have zs:c6 a.c l=1\/c6 b.c l=1:=by omega
    have za:j4 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (t6 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q8,h0];left;simp
         . rw[r9,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q8,h1,bo,bn,cm];exact f b p
         . rw[r9,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
     . rcases (t6 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q8,h0];left;simp
         . rw[r9,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q8,h1,bn,cm];exact f a q
         . rw[r9,h1,z8 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Us zz zy).2 zs;rw[t7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l5 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h7 (nw::b::r) l=c6 b.c l+h7 (nw::r) l:=by
    simp only[h7,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h7 (nw::a::r) l=c6 a.c l+h7 (nw::r) l:=by
    simp only[h7,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l5 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h7 (nw::a::b::r) l=c6 a.c l+c6 b.c l+h7 (nw::r) l:=by
    simp only[h7,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Sv {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g1 M a.tt)
  (v:ws.Perm (a::r))
  (n:q4 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c6 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q4 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c6 z l<=62/\c6 z l=c6 pz l - c6 a.c l):=by
 have g:=m7 zd
 have e:=l5 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m5 (e7 z1) (g1 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j4 z1 av' (w.tt&&&z1)) /\
    c6 (pz - a.c) l+lb_l+h7 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h7 ws l=c6 a.c l+h7 r l:=by
   rw[Ec v l];simp only[h7,bL,da]
  have hsum_nwr:h7 (nw::r) l=c6 a.c l+h7 r l:=by
   simp only[h7,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c6 a.c l=0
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
  . have hca1':c6 a.c l=1:=by omega
    have q:j4 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,K6 (y _ zb)];rcases (t6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l5 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:h7 (nw::a::r) l=c6 a.c l+h7 (nw::r) l:=by
    simp only[h7,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Y8 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (u5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C8 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[u5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C8 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold F4 at h1
    cases hp':B1 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':s6 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,l7,List.any_cons,bc,bq,z,ak,<- ze,l9,af] at h1;simp only[At,g3,A8,j8,l9]
    have p:beq (lor (c9 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c9 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l6,m3 o]
      have h1:ws.any (fun w=>(e5 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m6 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c9 false f) (c9 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c9 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i5,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i5,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c9 false ws|||a.s1=((c9 false f|||c9 false m)|||a.a0)|||a.s0:=by
         rw[y,z9,Ac,n5,<- Ux o];apply aw;intro j;simp only[au,e5]
         cases (c9 false f).testBit j<;>cases (c9 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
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
lemma Q3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c6 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c6 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c6 c l<=1)
  (h1:beq (land (sub pz δ) (f6 L)) (f6 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f6 L)) (f6 L)=true) :
  beq (land (sub pz c) (f6 L)) (f6 L)=true:=by
 have d:=l5 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c6 (pz - δ) l :=
  (t5 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=l5 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c6 (pz - δ - c) l :=
  (t5 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=l5 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t5 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dl {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c6 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c6 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c6 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c6 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c6 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i5,h9,o7,t7];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma T1 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c6 w.nc l<=1:=by
 have hc:=m7 hw;have h1:n1 d.length < 64^d.length:=Z6 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[L4,J8 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c6 w.c l<;>decide
lemma Db {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i5,h9,r0,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[l9,l6,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[l9,l6,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i5,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Uq {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i5,r0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Ur {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i5,r0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R9 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e0 e f d):w ∈ ws:=by
 rw[g];unfold e0 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Q8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c9 false (d7 guard isOr a b::k::e0 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[l9];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l6]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c9 false (d7 guard isOr a b::k::e0 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l6,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Uq ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R9 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m6 (l w hw)];simp[hr]
lemma Si (ws:W J) (r:ℕ) :
  (d8 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d8,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d8,au,ar,af,ah,Ai,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E4 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e0 k l d)
  (v:m2 ((2^e.length - 1)^^^d8 ws) w=false) :
  k8 (2^e.length - 1) (d7 n p a b::i::e0 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R9 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e0 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e0 k l d) ws:=by
   rw[z];unfold e0;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e0 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d7 n p a b::i::e0 k l d
 have za:∀ r,w.s1.testBit r=true->(d8 ws).testBit r=false->(d8 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d8 g).testBit r=true:=by cases h:(d8 g).testBit r<;>simp_all
  rw[Si] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J9 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d7 n p a b).s1.testBit r=false:=by
   cases h:(d7 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Ur ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d7 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e0 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R9 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R9 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m2 (o^^^d8 g) w=false:=by
  unfold m2 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d8 ws) f) 0=false->beq (land (o^^^d8 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d8 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d8 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d8 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m3 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d8 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d8 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[L1]
 have zf:g.all (m2 (o^^^d8 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma E8 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e0 e f d:=by
 rw[g] at hw;unfold e0;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Cx {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Tt {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e0 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E8 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E8 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Cx g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Cx g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Ts {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e0 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E8 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E8 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,E8 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Uv {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c6 pz l)
  (qm:succ sz=j) :
  (i3 M (2^zd.length - 1) (f6 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G1 M (2^zd.length - 1) (f6 n.length) (shiftRight (f6 n.length) 5) (b4 ws) ls pz t ws (f4 (fun _=>false) ws)=true:=by
 let e:=f6 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((k8 k (d7 e m a b::a::e0 g i d)=true \/
    k8 k (d7 e m a b::b::e0 g i d)=true)->f a b=true) ->
   (j5 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) (e0 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o4 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (f4 ck' d) (lor a.tt b.tt)
    else o3 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (f4 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c6 a.c l<=1:=⟨(m7 q).1,fun l hl=>((m7 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c6 b.c l<=1:=⟨(m7 p).1,fun l hl=>((m7 p).2 l hl).1⟩;have hδ_and:=Dl ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (T1 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (T1 q);have hδ_or:=Dl ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (T1 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (T1 q)
  cases m<;>(
   unfold j5 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j3] at h
   first
   | (
    cases u:i0 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:m8 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l7,l8,af] at h)
   | (
    cases u:i0 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:m9 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l7,l8,af] at h)
   refine ⟨u,?_⟩;simp only[o3,o4,ae,↓reduceIte];apply f9 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j3] at hb;apply f9 hb
     first | unfold L5 | unfold L9
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,m0];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[d7] using zg))
     have qo:ck a=true:=by
      first
      | exact Q3 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact Q3 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f9 (by simp[qi,qo]);simp only[<- j3] at hb;apply f9 hb
     first | unfold C6 | unfold C7
     apply f9 zx;simp only[<- j3] at zq;apply f9 zq
     first
     | (have hd:=z6 k (d7 e false a b) a g i (f4 ck' d);simp only[d7,ae,↓reduceIte,m0] at hd;rw[<- hd] at zg)
     | (have hd:=z6 k (d7 e true a b) a g i (f4 ck' d);simp only[d7,↓reduceIte,m0] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,m0];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[d7] using zg))
     have qn:ck b=true:=by
      first
      | exact Q3 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact Q3 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f9 (by simp[qi,qn]);simp only[<- j3] at hb;apply f9 hb
     first | unfold C6 | unfold C7
     apply f9 zv;simp only[<- j3] at zq;apply f9 zq
     first
     | (have hd:=z6 k (d7 e false a b) b g i (f4 ck' d);simp only[d7,ae,↓reduceIte,m0] at hd;rw[<- hd] at zg)
     | (have hd:=z6 k (d7 e true a b) b g i (f4 ck' d);simp only[d7,↓reduceIte,m0] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,m0];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(Q7 (d7 e false a b) a b g i d).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Db false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold Ag;apply f9 zw;rw[y] at zl;apply f9 zl)
     | (have hc:=(Q7 (d7 e true a b) a b g i d).symm;simp only[d7,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Db true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold Aj;apply f9 zw;rw[y] at zl;apply f9 zl)
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,m0];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d0->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (k8 k (d7 e m a b::a::e0 g i d)=true \/
     k8 k (d7 e m a b::b::e0 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o3 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o4 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i3 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v0 ls fA fO (f4 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[R4 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f4 ck' (l4 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f4 ck' (l4 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j0])
   (fun _ _ _ _ _ _ _=>by simp only[j0]) ws]
  exact R2 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j0,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j0,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G1 M k e (shiftRight e 5) (b4 ws) ls pz t ws (f4 (fun _=>false) ws)=true;unfold G1
 cases zb:beq (b4 ws) k
 . rw[t8];simp only[Nat.zero_or,Nat.zero_and,r0];rw[Eb]
   cases hf:ws.filter (fun w=>!m2 (k^^^d8 ws) w) with
   | nil =>
    rw[S9];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F3];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (k8 k (d7 e m a b::a::e0 g i d)=true \/
        k8 k (d7 e m a b::b::e0 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m2 (k^^^d8 ws) w):=by rw[hf];simp
      have zs:=E8 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m2 (k^^^d8 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E4 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E4 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F1,C2];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F3,C3];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k8 k (d7 e m a b::a::e0 g i d)=true \/
         k8 k (d7 e m a b::b::e0 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Tt ze o (fun w=>!m2 (k^^^d8 ws) w) hf qj;have zh:m2 (k^^^d8 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E4 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F1,C2];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F3,C3];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k8 k (d7 e m a b::a::e0 g i d)=true \/
         k8 k (d7 e m a b::b::e0 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Ts ze o (fun w=>!m2 (k^^^d8 ws) w) hf;have zh:m2 (k^^^d8 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E4 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Dk];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C3];exact id) v
 . rw[S9];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Uu {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i3 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   M5 M (2^n.length - 1) guard (shiftRight guard 5) (b4 ws) ls pz m ws (f4 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold M5
 cases z1:beq (b4 ws) l
 . rw[R4 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>K1 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (l4 f)) tt)
    (fun a b z2 q _ _ i j f tt=>K3 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f4 (fun _=>false) (l4 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j0])
    (fun _ _ _ _ _ _ _=>by simp only[j0]) ws]
   refine R2 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j5 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j3] at h
    first
    | (
     cases e:i0 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:m8 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq] at h)
    | (
     cases e:i0 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:m9 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold K1 | unfold K3
    simp only[j0];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j3] at hb;apply f9 hb;apply f9 g;simp only[<- j3] at o;rw[<- e8] at o;apply f9 o
      first
      | (have hd:=Q2 l (d7 guard false a b) i j (f4 (fun _=>false) f);simp only[d7,ae,↓reduceIte,m0] at hd;rw[<- hd] at p)
      | (have hd:=Q2 l (d7 guard true a b) i j (f4 (fun _=>false) f);simp only[d7,↓reduceIte,m0] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,m0];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact Q8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
       | exact Q8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact Q8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
       | exact Q8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[T4];unfold Aq;refine R2 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j5 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j3] at h
    first
    | (
     cases e:i0 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:m8 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq] at h)
    | (
     cases e:i0 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:m9 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l7,l8,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f9 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j3] at hb;apply f9 hb;simp only[<- j3] at o;rw[<- e8] at o;apply f9 o
      first
      | (have hd:=R0 l (d7 guard false a b) i j (f3 f);simp only[d7,ae,↓reduceIte,j0] at hd;rw[<- hd] at p)
      | (have hd:=R0 l (d7 guard true a b) i j (f3 f);simp only[d7,↓reduceIte,j0] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,j0];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z7 (d7 guard false a b) a i j f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z7 (d7 guard true a b) a i j f).symm;simp only[d7,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zd;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,j0];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z7 (d7 guard false a b) b i j f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z7 (d7 guard true a b) b i j f).symm;simp only[d7,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zc;apply f9 hf;(first | unfold i8 | unfold i9);simp only[j8,j0];exact hn)
lemma Uw (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i3 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   M6 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f3 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j5 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b9 j) (b9 k)) (e0 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   A3 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j5 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j3] at h
   first
   | (
    cases f:i0 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:m8 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l7,l8,af] at h)
   | (
    cases f:i0 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:m9 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l7,l8,af] at h)
   refine ⟨f,?_⟩;simp only[A3,ae,↓reduceIte];rw[f2];apply f9 n;rw[f2,f2,f2,f2,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j3] at hb;apply f9 hb;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[j8,j0];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j3] at hb;apply f9 hb;rw[f2];apply f9 z;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[j8,j0];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j3] at hb;apply f9 hb;rw[f2];apply f9 y;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[j8,j0];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f2];apply f9 r;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[j8,j0]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f9 z1 hn)
 unfold M6
 exact R2 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[A3,f2,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[A3,f2,↓reduceIte] using hd⟩)
lemma Up {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i2)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c6 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u0 target st0.ws||(v5 M (2^pairs.length - 1) (f6 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j6 M target f (2^pairs.length - 1) (f6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j6 M target f (2^pairs.length - 1) (f6 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g9 st0.ws) (succ (succ (k+2)))=true:=by
  rw[v6];exact ble_eq.mpr t
 cases nb
 . unfold j6 v5;simp only[ae,↓reduceIte,aj,an,R3];unfold T0;simp only[g3,A8,T3,l9,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g9 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g9 st0.ws<=succ (k+2):=by
          rw[v6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Du M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[R7 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j6 v5;simp only[↓reduceIte,ai,ao,R3];unfold T5;simp only[g3,A8,T3,T4,Ea,l9,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g9 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[v6] at s
       cases j:beq (g9 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[v6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g9 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[v6,beq_eq.mpr he] at i;cases i
           have x:succ (g9 st0.ws) < succ (k+2):=by rw[v6];omega
           rcases d with hb | hu
           . left;exact Uw M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- l9];exact Y8 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v6];omega) (ble_eq.mpr (by rw[v6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g9 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- l9];exact Uv (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- l9];exact Y8 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v6];omega) (ble_eq.mpr (by rw[v6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g9 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- l9];exact Uu (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g9 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- l9];exact Y8 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[R7 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Vl {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xh:(ws.map J.tt).Nodup) (xd:∀ w ∈ ws,d6 M n f w)
  (qz:q4 qj f (k+3) nb.toNat pz ws)
  (yh:n0 (e7 M) (g1 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map J.tt≠[y]) :
  ∃ (c:i2) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c9 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i3 M (2^n.length - 1) (f6 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i3 M (2^n.length - 1) (f6 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ u5 M (2^n.length - 1) (f6 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q4 qj f (k+2) nb'.toNat c.pz c.ws /\
    n0 (e7 M) (g1 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have u3:=n4 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q9 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f6 f.length
  have qx:∀ l < f.length,32<=c6 pz l :=
   (t5 f.length pz qz.1).mp (E7 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i7 (e7 M) (g1 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A9 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Y7 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=n4 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=n7 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n0 (e7 M) (g1 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c9 d m=z0) ->
      ∃ c ∈ i3 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q4 qj f (k+2) nu_out c.pz c.ws /\
        n0 (e7 M) (g1 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=n4 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map J.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d6 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d6 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:s6 M z ws=true :=
      Dy z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:i0 ls a.tt b.tt z=true:=Wp ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n1 f.length^^^zc;let nw:J:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Wr zg qe
      . subst zw;exact Xe zg qe
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xm:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=So (nw:=nw) e zg qe zw rfl hz' ze (Tu qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map J.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yd ▸ by simp[he])
      have ya:z≠b.tt:=fun he=>qq (yd ▸ by simp[he])
      cases qa:o<;>cases xw:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,ya,qc],bf.mpr ⟨xn,qf⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,ya,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xn,qf⟩⟩⟩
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
         rw[<- cb J.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':q4 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E7 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[t5 f.length zd zn];intro l hl;have xs:=(t5 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c6 zi l<=c6 zd l:=by
       rw[zq];have zt:=m7 zg;have qs:=m7 qe
       have yx:∀ j < f.length,31<=c6 zd j:=by
        intro j hj;have hq:c6 zd j+c6 nw.c j=c6 pz j+c6 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(m7 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l5 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yx j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(l5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ye:=l5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)
         have ui:=l5 f.length (zd - a.c) b.c ye.1 qs.1 (fun j hj=>by
          rw[ye.2 j hj];have:=yx j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ui.2 l hl,ye.2 l hl];omega
      omega
     have yk:c9 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)=c9 d r:=by
      simp[r,z9,bk]
     have yz:⟨z,zi,m⟩ ∈ j5 M z0 gd d (k+3) ws.length ls pz ws a b (e5 d a) (e5 d b)
       (lor (lor 0 (c9 d l0)) (c9 d l1)) r t e:=by
      unfold j5
      have hpor':i0 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i5,<- zw] using yq
      have hfr':(if e then m9 M z ws else m8 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Su yt
       . exact Td yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Vi ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)) (if d then xg else xt) =
        e5 d nw|||c9 d r:=by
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
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have uh:gd>>>5=n1 f.length:=Tv f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xu,xz,xg,xt,uf,za,zb,zc,znc,uh]
      have u2:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have y1:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have y2:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xy:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e5 d nw|||c9 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,h9,i5,r0] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e5 d nw|||c9 d r) z0=true:=by simpa[beq_eq,n5] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (c9 d r) nw.s0) z0||beq (lor (c9 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Ui hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 d nw|||c9 d r) (e5 d b)) z0=true:=by
         rw[beq_eq,i5,<- yk,n5,n5];apply aw;intro i;simp only[au]
         cases (e5 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e5 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||B2 z0 (c9 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Dt hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 d nw|||c9 d r) (e5 d a)) z0=true:=by
         rw[beq_eq,i5,<- yk,n5,n5];apply aw;intro i;simp only[au]
         cases (e5 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e5 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||B2 z0 (c9 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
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
     have xv:⟨z,zi,m⟩ ∈ i3 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ i3 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Tf l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:e0 (l0.reverse++[]) l1.reverse t=r:=by simp[e0,r]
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
    . have xf:c9 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact Z0 hp xd u3
         | true=>simp at hnb0
       . exact C4 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n0 (e7 M) (g1 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Sx zl ud
      have qr:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c9 false m=z0:=fun m _ u zh =>
       Z0 hp u (zh ▸ n4 zk)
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
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>E5 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Ej M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E5 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n0 (e7 M) (g1 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=n4 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=n7 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:s6 M z ws=true :=
      Dy z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:B1 ls a.tt z=true:=Wa ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map J.tt:=(bf.mp xr).1;have qf:(r.map J.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=xd a ym;have qd:∀ w ∈ r,d6 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst qy;exact Ws (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xm:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xm,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have ys:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact ⟨hr,ys⟩
      . rintro ⟨hv,ys⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xi:=Sv (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map J.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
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
      rw[<- cb J.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=E7 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[t5 f.length (pz - a.c) zn];intro l hl;have xs:=(t5 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=m7 zg
        have ye:=l5 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:c9 false m=z0:=Z0 hp u (zh ▸ qu)
     have zz:lor (lor 0 (c9 false l0)) (c9 false t)=c9 false r:=by
      simp[r,z9]
     have um:⟨z,zi,m⟩ ∈ F4 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c9 false l0)) r t:=by
      unfold F4;have hpor':B1 ls a.tt (xor M a.tt)=true:=by simpa[r0,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':s6 M (xor M a.tt) ws=true:=by simpa[r0,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (c9 false l0)) (c9 false t)) a.a0 =
        e5 false nw|||c9 false r:=by
       rw[zz,i5,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e5 false nw|||c9 false r) z0=true:=by simpa[beq_eq,n5] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 false nw|||c9 false r) a.s0) z0=true:=by
         rw[beq_eq,i5,<- xk,n5,n5];apply aw;intro i;simp only[au]
         change ((e5 false nw).testBit i||(c9 false r).testBit i||(e5 false a).testBit i) =
             ((e5 false nw).testBit i||((e5 false a).testBit i||(c9 false r).testBit i))
         cases (e5 false nw).testBit i<;>cases (c9 false r).testBit i<;>cases (e5 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ u5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ u5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Un l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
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
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q4 avM_fn lanes k nb.toNat pz ws ->
   n0 (e7 M) (g1 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j6 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q9 e d
  cases nb<;>simp[j6,u9,Eh,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j6 u9;simp only[ae,↓reduceIte];exact Z1 e (n4 d) f
   . unfold j6 u9;simp only[↓reduceIte];exact Z1 e (n4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j6 u9;simp only[ae,↓reduceIte];exact Do e (fun w hw=>(m w hw).sub) z y (n4 d) f
    . unfold j6 u9;simp only[↓reduceIte];exact Do e (fun w hw=>(m w hw).sub) z y (n4 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=n7 (n4 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c6 pz l :=
     (t5 lanes.length pz j.1).mp (E7 t e m j (n4 d) f)
    apply Up (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Eh,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Vl hp t e m j d f hg;unfold v5;simp only[v6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c9 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y0 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y0 tt rest
def y3 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*y3 tt rest
lemma Tm (tt:ℕ) (d:W (ℕ×ℕ)) :
  M1 (y0 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y0],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y0;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o6];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*y0 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o5]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*y0 tt e)/64 =
       y0 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Tn (tt:ℕ) (d:W (ℕ×ℕ)) :
  M1 (y3 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y3;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o6];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*y3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o5]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*y3 tt e)/64 =
       y3 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma L8 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c6 (f7 ws) l=h7 ws l/\h7 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,h7,S8],by simp[h7]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=m7 k
  have j:=Y6 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c6 (w.c+f7 e) l=c6 w.c l+h7 e l /\
   c6 w.c l+h7 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i6:ℕ:=36
def c8:ℕ:=68719476735
def g5:ℕ:=3552076457
lemma Vz:c8=2^i6 - 1:=by decide +kernel
lemma A0 (r:ℕ):c8.testBit r=decide (r < i6):=by
 rw[Vz,ax]
def En:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Xj (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y6:W (W ac):=En.map Xj
def Z:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Cn (M:ℕ):ad ℕ:=(Z.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ j9 (e7 M) (g1 M) (g5&&&M) k 1 (Cn M)
def F9 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q7 e w.tt)&&beq w.hi (q6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y0 w.tt d)&&beq w.b (y3 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n1 d.length) w.c)
def I9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q7 e w
 let hi:=q6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y0 w d
 let b:=y3 w d
 let c:=lor a b
 let nc:=xor (n1 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then t9 xs d else t9 xs (x::d)
lemma S7 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:F9 M e d w=true):d6 M e d w:=by
 unfold F9 at h;simp only[ah,cj,beq_eq,h9,i5,r0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Tm w.tt d
 . rw[hb];exact Tn w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g6 (J:W (W ac)) (i:ℕ):ℕ:=w5 (J.map fun w=>w.getD i false)
lemma Vc (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma u8 (J:W (W ac)) (i r:ℕ) :
  (g6 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g6,Ak,Vc]
lemma Ap {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ao {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Ve {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Vd {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Ef (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Au {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g6 (J.map (fun w=>step w g)) i=g6 J i:=by
 apply aw;intro r;rw[u8,u8,Ef]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Ve (by rw[hl _ (Ap h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ao (cy h)]
lemma Vn {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g6 J i=0:=by
 apply aw;intro r;rw[u8,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Ap h)];exact hi)
 . rw[Ao (cy h)];rfl
lemma Wg {J:W (W ac)} (hN:J.length=i6) (i r:ℕ) (hr:i6<=r) :
  (g6 J i).testBit r=false:=by
 rw[u8,Ao (by omega)];rfl
lemma El {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x&&&c8=x:=by
 apply aw;intro r;rw[ar,A0]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
lemma Eo {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x|||c8=c8:=by
 apply aw;intro r;rw[au,A0]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
def Aw (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y4 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i6<=r->z.testBit r=false)) :
  g6 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[u8,Ef]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Vd (w:=J.getD r []) (g:=g);rw[hl _ (Ap h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Eq:GateOp->ac
 | GateOp.not=>true
 | _=>false
def v3 (gs:W Gate):ℕ:=(gs.filter fun g=>Eq g.op).length
lemma Sl (C:Circuit):v3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Vp {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i6) (av:ad ℕ) (d:∀ i,j4 c8 av (g6 J i))
  (g:Gate) (hg:Aw g) :
  ∃ z,(j4 c8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 c8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g1 c8 a)) /\
   g6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Wg hN;have m:∀ r,i6<=r->c8.testBit r=false:=fun r hr=>by rw[A0];simp;omega
 have hmk':∀ r,r < i6->c8.testBit r=true:=fun r hr=>by rw[A0];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c8,inl (inr (inl rfl)),y4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c8,inl (inr (inl rfl)),y4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i,inl (d i),y4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u8,GateOp.eval],hi i r⟩
  . refine ⟨g6 J i,inl (d i),y4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[u8,GateOp.eval],hi i r⟩
  . refine ⟨c8^^^g6 J i,?_,y4 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g6 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i&&&g6 J j,?_,y4 hl hN _ _ ?_⟩
    . by_cases f:g6 J i&&&g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i&&&g6 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,El (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,El (hi i)];exact d i
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u8,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g6 J i|||g6 J j,?_,y4 hl hN _ _ ?_⟩
    . by_cases f:g6 J i|||g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i|||g6 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Eo (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Eo (hi i)] at e;exact absurd rfl e
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[u8,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c8^^^g6 J i,?_,y4 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g6 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,u8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def M2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma Vs (gs:W Gate) :
  ∀ J,M2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[M2]
 | cons g gs ih=>intro J;show M2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Vt (gs:W Gate) (hg:∀ g ∈ gs,Aw g)
  (m:g5≠0) (l:g5≠c8) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i6 ->
   (∀ i,j4 c8 av (g6 J i))->∀ o,g6 (M2 gs J) o=g5 ->
   j9 (e7 c8) (g1 c8) g5 gs.length (v3 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Vp hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i6:=by simp[hN]
  have e:v3 gs<=v3 (g::gs):=by
   unfold v3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j4 c8 av (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Au hl g hi];exact d i
    exact inl (C5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j4 c8 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Au hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j4 c8 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Au hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:v3 (g::gs)=v3 gs+1:=by
     unfold v3;rw[List.filter_cons,ite_eq_left (by simp[Eq,j])];simp
    have h:v3 (g::gs) - 1=v3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Xg:y6.length=i6:=by decide +kernel
lemma Ep:∀ w ∈ y6,w.length=12:=by decide +kernel
lemma K2:g5≠0/\g5≠c8/\g5&&&c8=g5:=by decide +kernel
lemma Wk:(List.range 12).all (fun i =>
 let x:=g6 y6 i
 beq x 0||beq x c8||(Z.map (fun u=>land u c8)).contains x)=true:=by decide +kernel
lemma Wj:w5 (En.map (fun p=>(3552076457:ℕ).testBit (6*p.1.val+p.2.val)))=g5:=by decide +kernel
def S3 (i j w:Nat):Nat:=P9 (Nat.pow 2 i) fun pi=>P9 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma vJ (i j w:Nat):S3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold S3;rw[Bb,Bb,T9,T9];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Tz (i j w k:Nat) :
  (S3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[vJ]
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
def m4:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S3 i j (m4 xs w)
def Ad:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Ad xs)
lemma K0 (xs:W (Nat×Nat)) (w k:Nat) :
  (m4 xs w).testBit k=w.testBit (Ad xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Tz i j _ k).trans (ih _)
lemma Tx (xs:W (Nat×Nat)):Function.Injective (m4 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Ad xs).surjective k;simpa only[K0] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Tw (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a&&&b)=m4 xs a&&&m4 xs b:=by
 apply aw;intro j;simp only[K0,ar]
lemma Uf (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a|||b)=m4 xs a|||m4 xs b:=by
 apply aw;intro j;simp only[K0,au]
lemma Ty (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a^^^b)=m4 xs a^^^m4 xs b:=by
 apply aw;intro j;simp only[K0,ay]
lemma To (xs:W (Nat×Nat)):m4 xs 0=0:=by
 apply aw;intro j;simp[K0]
lemma Sz (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  j9 (e7 m) (g1 m) g k nu s ->
  j9 (e7 (m4 xs m)) (g1 (m4 xs m))
   (m4 xs g) k nu (s.image (m4 xs)):=by
 let f:=m4 xs;have fi:Function.Injective f:=Tx xs;have z0:f 0=0:=To xs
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
      . exact bh.mpr (inl (Tw xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Uf xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Ty xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def k9 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ j9 (e7 M) (g1 M) (g5&&&M) k 1 (k9 M A)
def A7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A7 xs (am/2) else A7 xs (am/2)
def B (am:ℕ):W ℕ:=A7 Z am
lemma Tq {M k:ℕ} (h:d4 M k):V M Z k:=h
lemma Dp {M k:ℕ} (h:V M Z k):d4 M k:=h
lemma Vw {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):k9 M A ⊆ k9 M A':=by
 intro x hx;simp only[k9,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Da {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (F0 hb (Vw h))
lemma Th {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Da (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma S2 (L:W ℕ):∀ (am a:ℕ),a ∈ A7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Sn (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k :=
 Da (fun a ha=>S2 Z am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ k9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n0 (e7 M) (g1 M) (g5&&&M) 1 0 zs S
lemma Y0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Ue hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Uo (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[k9,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def M4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m1 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t0 M d (List.range i6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t9 raw []).map (I9 e f)
def x9 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t0 M d (List.range i6)
 beq (land M c8) M &&
 beq d (land g5 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f6 e.length) &&
 beq j (k7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g5 p.1) 0&&!beq (land g5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (F9 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t0 M d (List.range i6)
 beq (land M c8) M &&
 beq d (land g5 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f6 e.length) &&
 beq i (k7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g5 p.1) 0&&!beq (land g5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k6 (M d f g:ℕ):ac :=
 let e:=t0 M d (List.range i6)
 beq (land M c8) M &&
 beq d (land g5 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b6 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f6 d.length) &&
 beq f (k7 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g5 p.1) 0&&!beq (land g5 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b8 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:k6 M d e i=true)
  (hl:b6 M g h K f=true) :
  d5 M d e i g h K f=true:=by
 unfold d5;unfold k6 at hb;unfold b6 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Uk (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x9 M d g j h i K f e A =
   (d5 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (F9 M (t0 M d (List.range i6)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ee:∀ (xs d:W ℕ) (y:ℕ),y ∈ t9 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[t9]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[t9,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[t9,ite_eq_right hc,ih,aN,aN];tauto
lemma Ul:∀ (xs d:W ℕ),d.Nodup->(t9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[t9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[t9,ite_eq_left hc];exact ih d h
  . rw[t9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Xh (d e:W (ℕ×ℕ)) (w:ℕ):(I9 d e w).tt=w:=rfl
lemma Vq (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I9 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Xh]
lemma Ei (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m1 M d e A).map J.tt =
   t9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Vq _ _ _
lemma Vo {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  F9 M d e (I9 d e y)=true:=by
 unfold F9 I9;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Eg {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ m1 M d e A) :
  ∃ x ∈ A,w=I9 (t0 M d (List.range i6)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[m1,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ee _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ab {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d5 M d f j g i K e=true) :
  x9 M d f j g i K e (m1 M d e A) A=true:=by
 rw[Uk,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ei];exact Ul _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Eg hw;exact Vo (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m1 M d e A).map J.tt).contains (land x M))=true
   rw[Ei]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ee _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Eg hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma G {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Vx ha hl
lemma Sr {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (K9 hb d (le_refl 1))
lemma Tp {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Sg {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (F0 (K9 (Cy (n4 d)) f (le_refl 1)) hS)
lemma Ed {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x9 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>M4 M zu l&&x0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n0 (e7 M) (g1 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x9 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r0,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=t0 M d (List.range i6)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Af M d (List.range i6)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g5&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have ql:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  S7 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[k9,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n0 (e7 M) (g1 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ qe;have htr':=n4 hpor'
 have zt:l.length<=K+1:=by
  have:=n7 htr';rw[bR za,cb] at this;omega
 have qp:=R1 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=L8 j (by omega)
 have zb:=l5 e.length (k7 K e) (f7 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q4 (fun M'=>k9 M' A) e K 1 (o - f7 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,k9 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f7 l)&&&m=m:=by
  rw[qa];exact E7 (avM_fn:=fun M'=>k9 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E5 v j htr';rw[hl,A5] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A0] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,Z4,L6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:x0 zv m o K l=true:=by
  unfold x0;simp only[xj,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact E5 v j htr'
    . simp only[ai];exact C4 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact Y7 v za j htr' t h
    . rfl
 have zw:M4 M zu l=true:=by
  simp only[M4,bt,h9,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>M4 M zu l&&x0 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Ta {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x9 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:x0 zn o j K f=true ->
   !j6 M d ze zn o K true 0 (sub j (f7 f)) f=true) :
  U M A K A:=by
 unfold x9 at zt
 simp only[ah,cj,beq_eq,ble_eq,h9,r0,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=t0 M d (List.range i6)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Af M d (List.range i6)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g5&&&p.1:=by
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
 have m:∀ w ∈ f,d6 M s e w:=fun w hw=>S7 (zm w hw)
 have qg:(f.map J.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[k9,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n0 (e7 M) (g1 M) d 1 0 zs (f.map J.tt).toFinset:=qg ▸ qa;have htr':=n4 hpor'
 have zu:f.length<=K+1:=by
  have:=n7 htr';rw[bR g,cb] at this;omega
 have qj:=R1 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=L8 m (by omega)
 have zc:=l5 e.length (k7 K e) (f7 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q4 (fun M'=>k9 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have xe:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,k9 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xe.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f7 f)&&&o=o:=by
  rw[zj];exact E7 (avM_fn:=fun M'=>k9 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=E5 r m htr';rw[hl,A5] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A0] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,Z4,L6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:x0 zn o j K f=true:=by
  unfold x0;simp only[xd,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact E5 r m htr'
    . simp only[ai];exact C4 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact Y7 r g m htr' z h
    . rfl
 have h1:=Dr (avM_fn:=fun M'=>k9 M' A) qo qn r v K true 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j6 M d ze zn o K true 0 (j - f7 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Q4 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (m1 M d e A)),m1 M d e A⟩]:W i2).all
   (fun s=>!j6 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Ta (Ab k) hL (fun _=>by simpa using i)
lemma Tc {K m:ℕ}
  (d:Z.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (h:U c8 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n0 (e7 c8) (g1 c8) g5 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp d x (S2 Z m x hx);simpa[ah,h9,and_assoc] using hp
 have ht:g5&&&c8=g5:=K2.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma Y {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Th h h'
lemma X (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k:=Sn am h
lemma Sc {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Sr d h
lemma c5 {M k:ℕ} (h:d4 M k):V M Z k:=h
lemma d9 {M k:ℕ} (h:V M Z k):d4 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Uo w hA h1 h2
lemma c0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Tp e h
lemma n9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Sg d h
lemma i1 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=Y0 h
lemma N {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def T6 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cv {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ T6 M A<->x ∈ k9 M A:=by
 simp only[T6,k9,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def a7 (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::a7 (n/4096)
def a6 (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m4 xs M) M'&&beq (m4 xs (land g5 M)) (land g5 M')&&(T6 M A).all (fun x=>(T6 M' A').contains (m4 xs x))
lemma a8 {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:a6 xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold a6 at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Sz xs M (g5&&&M) k 1 (k9 M A) hb;rw[hM,hT] at hb';apply h;apply F0 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cv.mp (e x (Cv.mpr hx))
lemma Z8:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (S2 xs (m/2) x e),Z8 xs (m/2) d.2⟩
  . exact Z8 xs (m/2) d.2
def g2 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c8) M_sub&&!beq (land g5 M_sub) 0&&!beq (land g5 M_sub) M_sub&&ble K ((A.filter (fun u=>g0 M_sub u)).length+K_sub)
lemma g7 {M_sub K_sub K m:ℕ}
  (p:Z.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (z1:Z.Nodup)
  (d:g2 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c8 (B m) K (B m):=by
 unfold g2 at d;simp only[ah,cj,beq_eq,ble_eq,h9] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g5&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g5&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g5&&&c8=g5:=K2.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp p x (S2 Z m x hx);simpa[ah,h9,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[k9,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n4 k
 have g:∀ t ∈ (B m).toFinset,j4 M_sub (k9 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Cw j z0 z zs 1 (B m).toFinset (k9 M_sub (B m)) y g;have q:(B m).Nodup:=Z8 Z m z1
 have f:((B m).toFinset.filter (fun w=>g0 M_sub w=true)) =
   ((B m).filter (fun w=>g0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g0 M_sub w=true)).card =
   ((B m).filter (fun w=>g0 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (K9 z2 e (le_refl 1))
def F2 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i2
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W i2) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W i2) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (k8 e l) (beq len K))
       (beq (c9 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W i2) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W i2)
       (Bool.rec (motive:=fun _=>W i2) []
        (F2 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W i2) []
       (P9 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W i2) []
         (P9 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W i2) []
           (F2 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def v4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i2:=F2 h e K g M d (G0 true d) 0 f 0 []
lemma Vm (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma Vu {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r8,r7];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Y2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c9 d ws).testBit r=false:=by
 rw[l6];simp only[List.any_eq_false];intro w hw;have h1:=Vu (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Cz {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:c9 false ws=2^d.length - 1) :
  c9 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l6,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l6,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Y2 g r i,ax];simp[hr]
lemma Ct {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c9 true (l1++l2)=2^d.length - 1) :
  lor (c9 true l1) (c9 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c9 true l1)|||(c9 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z9,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l6,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c9 true ws).testBit r=true:=by
      rw[l6,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[Y2 h r j,Y2 g r j,ax];simp[hr]
lemma Tl {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k7 K d - f7 (p++q))&&&f6 d.length=f6 d.length) :
  (k7 K d - f7 p)&&&f6 d.length=f6 d.length:=by
 have u:=R1 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=L8 n (by omega);have j:=L8 m (by simp at t;omega)
 have i:=l5 d.length (k7 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l5 d.length (k7 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t5 d.length _ i.1] at hg;rw[t5 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h7 p f<=h7 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h7]
  | cons w ws ih=>simp only[ci,h7];exact Nat.add_le_add_left ih _
 omega
lemma Cu {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   M4 M zb (d.reverse++l2)=true ->
   x0 (2^e.length - 1) (f6 lanes.length) (k7 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k7 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:i2) ∈
    F2 (2^e.length - 1) (f6 lanes.length) K zb M ws (G0 true ws)
     d.length (k7 K lanes - f7 d.reverse) (c9 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x0 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c9 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cz o hnc
  unfold F2
  have zi:(!d.isEmpty&&beq (c9 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (k8 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c9 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k7 K lanes - f7 d.reverse,d.reverse⟩:i2) ∈
   Bool.rec (motive:=fun _=>W i2) [] [⟨0,k7 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (k8 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c9 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x0 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c9 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cz zm hnc
  rw[Vk true (w::ws)];unfold F2;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c9 true d.reverse) (c9 true ws)=2^e.length - 1 :=
    Ct hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d6 M e lanes x:=fun x hx=>by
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
    rw[be,Vm];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (k7 K lanes - f7 d.reverse) w.c =
     k7 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k7 K lanes - f7 (w::d).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Tl zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c9 true d.reverse) w.s1=c9 true (w::d).reverse:=by
    rw[be,z9];change (c9 true d.reverse)|||w.s1=(c9 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c9 true (w::d).reverse) (c9 true ws)=2^e.length - 1:=by
    apply Ct hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Bb,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Ug {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x9 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(v4 zf k g K zr M m).all
   (fun s=>!j6 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x9 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r0,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=t0 M e (List.range i6)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Af M e (List.range i6)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ j9 (e7 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=g5&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>S7 (zd w hw);apply Ed zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:i2) ∈ v4 zf k g K zr M m:=by
  unfold v4;rw[zi,r,t]
  have h1:=Cu qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c9] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n4 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n7 htr';rw[bR zj,cb] at this;omega
 have qa:=R1 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=L8 zg (by omega)
 have y:=l5 d.length (k7 K d) (f7 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q4 (fun M'=>k9 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,k9 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Dr (avM_fn:=fun M'=>k9 M' A) qg qf zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j6 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(v4 j f h K k M (m1 M d e A)).all
   (fun s=>!j6 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Ug (Ab l) hL i
lemma e6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(v4 j f h K [] M (m1 M d e A)).all
   (fun s=>!j6 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 Y0 (b5 k hL i)
lemma x8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,d4 p.1 (p.2 - 1))
  (i:(v4 j f h K [] M (m1 M d e Z)).all
   (fun s=>!j6 M d g j f K true s.ls s.pz s.ws)=true) :
  d4 M K :=
 Dp (e6 k (fun p hp=>Tq (hL p hp)) i)
lemma Sm {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=m1 M d e A)
  (l:d5 M d f k h i K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f7 g),g⟩]:W i2).all
   (fun s=>!j6 M d f k h K true s.ls s.pz s.ws)=true) :
  U M A K A:=by
 subst hI;exact Q4 l hL j
abbrev M3 (cell target ngoal m60 guard k:ℕ) (s:i2):ac :=
 !j6 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Xd (cell target ngoal m60 guard k:ℕ) (q:ac×i2):ac :=
 !j6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (v4 M60 GD BI K req M (m1 M T L A)).all (M3 M T NG M60 GD K)
lemma Vh {K u t:ℕ} {masks:W ℕ}
  (z1:d5 c8 g5 t u 0 0 K []=true)
  (v:Z.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (z0:(v4 u 0 0 K [] c8 (m1 c8 g5 [] Z)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c8 (B m) K (B m)) :
  d4 c8 K:=by
 have d:=Ab (A:=Z) z1;have z:=d;unfold x9 at d
 simp only[ah,cj,beq_eq,ble_eq,h9,r0,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t0 c8 g5 (List.range i6)
 have k:∀ w ∈ m1 c8 g5 [] Z,d6 c8 r [] w :=
  fun w hw=>S7 (g w hw)
 apply Dp;apply Y0;apply Ed z a3;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m1 c8 g5 [] Z):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:i2) ∈
   v4 u 0 0 K [] c8 (m1 c8 g5 [] Z):=by
  unfold v4
  have h1:=Cu (lanes:=[]) z2 (fun _ h=>by cases h)
   (m1 c8 g5 [] Z) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f6,k7] using y)
  rw[q];simpa[f7,c9,f6,k7] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Tc v (every m hm) zs hz hp
abbrev dg:=[(460062747,9),(255651855,10),(477216768,6),(2928651,6),(503439390,9),(419430425,5),(443023386,7),(460173339,10),(511303710,10),(494260253,10),(436314138,6)]
abbrev dh:=[(221512512,6),(184550091,6),(119275527,6),(1835463,6),(251659215,7)]
abbrev di:=[(402751512,5),(436314138,7),(234938382,7),(469876764,8)]
abbrev dj:=[(402751512,5),(436314138,7),(234938382,7)]
abbrev dk:=[(469878528,8)]
abbrev dl:=[(187432971,8)]
abbrev dm:=[(29444015835,10)]
abbrev dn:=[(1022611260,12)]
abbrev dp:=[(255651855,10)]
abbrev dq:=[(503441280,9)]
abbrev dr:=[(251659215,9)]
abbrev ds:=[(221565760,9)]
abbrev dt:=B 4094
abbrev du:=B 4093
abbrev dv:=B 4031
abbrev dw:=B 3839
abbrev dx:=B 4091
abbrev dy:=B 3583
abbrev dz:=B 3071
abbrev ea:=B 4079
abbrev eb:=B 4087
abbrev ec:=B 3967
abbrev ed:=B 2047
abbrev ee:=B 4063
abbrev ef:=B 3070
abbrev eg:=B 3837
abbrev eh:=B 3835
abbrev ei:=B 2045
abbrev ej:=B 4030
abbrev ek:=B 4015
abbrev el:=B 3838
abbrev em:=B 4029
abbrev en:=B 3579
abbrev eo:=B 3055
abbrev ep:=B 4027
abbrev er:=B 3999
abbrev es:=B 3069
abbrev et:=B 3575
abbrev eu:=B 3965
abbrev ev:=B 3582
abbrev ew:=B 3039
abbrev ex:=B 3963
abbrev ey:=B 3581
abbrev ez:=B 3951
abbrev fa:=B 3567
abbrev fb:=B 2015
abbrev fc:=B 3551
abbrev fd:=B 3067
abbrev fe:=B 3823
abbrev ff:=B 3966
abbrev fg:=B 4023
abbrev fh:=B 3831
abbrev fj:=B 3807
abbrev fk:=B 2046
abbrev fl:=B 2039
abbrev fm:=B 2031
abbrev fo:=B 2043
abbrev fp:=4363141380
abbrev fq:=17452565520
abbrev fr:=8726282760
abbrev fs:=1090785345
abbrev ft:=1056964608
abbrev fu:=34905131040
abbrev fv:=2181570690
abbrev fw:=67645734912
abbrev fx:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fy:=0x7fffffffffffffff
abbrev fz:=258048
abbrev ga:=16515072
abbrev gb:=0x7ffffffffffffffffffffffff
abbrev gc:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gf:=0xfffffffffffffffffffffffff
abbrev gg:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gh:=251720655
abbrev gi:=1039654781
abbrev gj:=503441310
abbrev gk:=33814343711
abbrev gl:=255591375
abbrev gm:=0xffffffffffffffff
abbrev gn:=0xffffffffffffffffffffffff
abbrev gp:=64356093691
abbrev gq:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gr:=255651855
abbrev gu:=664697319
abbrev gv:=66537905984
abbrev gw:=1040445374
abbrev gx:=0xffffffffffffffffffffffffffffffffff
abbrev gy:=0x820820820820820820
abbrev gz:=0xfffffffffffffff
abbrev ia:=31632656192
abbrev ib:=29444015835
abbrev ic:=33806219231
abbrev ie:=31625172800
abbrev ig:=0x820820820
abbrev ii:=0x20820820
abbrev ij:=0x820820
abbrev ik:=0x7ffffffff
abbrev il:=0x20820820820
abbrev im:=0x20820820820820820
abbrev io:=16110121935
abbrev ip:=0x20820
abbrev iq:=939527736
abbrev ir:=654473703
abbrev it:=528347167
abbrev iu:=503439390
abbrev iv:=0x20820820820820820820820820820820820820820820
abbrev iw:=486659933
abbrev ix:=255652815
abbrev iy:=0xfffffffff
abbrev iz:=62174531136
abbrev ja:=27262977600
abbrev jb:=0x7987d981a85b89c8dd
abbrev jc:=117469191
abbrev jd:=0x20820820820820
abbrev je:=494260253
abbrev jf:=218157069
abbrev jg:=954207744
abbrev jh:=1023663997
abbrev ji:=221512512
abbrev jj:=1022611260
abbrev jk:=64340627195
abbrev jl:=55629840435
abbrev jm:=29127
abbrev jn:=218157901
abbrev jo:=0xffffffffffffff
abbrev jp:=732695275
abbrev jq:=419430425
abbrev jr:=187432971
abbrev js:=30270656534
abbrev jt:=10385895
abbrev ju:=742890836
abbrev jv:=620908581
abbrev jw:=469876764
abbrev jx:=436314138
abbrev jy:=296763945
abbrev jz:=234938382
abbrev kc:=22906404864
abbrev kd:=11811160779
abbrev ke:=0x820820820820
abbrev kf:=664694823
abbrev kg:=494141469
abbrev kh:=0x820820820820820820820
abbrev kk:=3543687177
abbrev kl:=60805090386
abbrev km:=29451091995
abbrev kn:=28353495066
abbrev ko:=13962052416
abbrev kp:=971247225
abbrev kq:=596379875
abbrev kr:=251659215
abbrev ks:=201589062
abbrev kt:=184595147
abbrev ku:=184550091
abbrev kv:=1006882620
abbrev kx:=0xc06c664768860970a74b3cc6126536946d57167576d885e
abbrev ky:=352407573
abbrev kz:=302015112
abbrev la:=201426198
abbrev lc:=44034165312
abbrev ld:=33814216735
abbrev lf:=3551003305
abbrev lg:=604379462
abbrev lh:=54002313
abbrev li:=494143325
abbrev lj:=436209306
abbrev lk:=251719695
abbrev ll:=119275527
abbrev lm:=0x3803c13023434044452062475125536986d981e85f
abbrev ln:=65167400256
abbrev lp:=30266201408
abbrev lq:=22900985856
abbrev lr:=3552076457
abbrev lu:=0x7006c17426036446852862472c828958c54d5ce48f4d05116526136947156d675789e85f8e08a1
abbrev lv:=886259712
abbrev lw:=732871403
abbrev lx:=221564941
abbrev ly:=201363782
abbrev lz:=187478027
abbrev ma:=0x820820820820820
abbrev mb:=0x4813026031847856065473c86c96ca84b50d68f6908116556567d77987d981a75b85c8dd8e2
abbrev md:=0x3011826034847853063473486494ca7cb38d68f5108116126936546d56d685771b89d81f8a1
abbrev me:=60317857
abbrev mf:=50331843
abbrev mg:=33806219200
abbrev mh:=33294125023
abbrev mi:=13962105664
abbrev mj:=1370505728
abbrev ml:=0x1432c944f5d575b8e1
abbrev mm:=738430230
abbrev mo:=698616384
abbrev mq:=486541149
abbrev mr:=477216796
abbrev ms:=302015144
abbrev mt:=255590415
abbrev mu:=201625606
abbrev mv:=0x7fffffffffffff
abbrev mw:=0x7ffffffffffffffffffffff
abbrev mx:=0x20820820820820820820820
abbrev my:=50356873
abbrev mz:=45771
abbrev nd:=0x4d91df10259a40e2a07148881405d844c2de7528c614375b44f8e15d52c95dd2e3
abbrev nf:=0xfffff
abbrev ng:=664537575
abbrev nh:=65167400278
abbrev ni:=54093
abbrev nj:=511303710
abbrev nl:=453097179
abbrev nm:=41876090919
abbrev nn:=33286125535
abbrev np:=16110060495
abbrev nq:=16106189775
abbrev nr:=13962104845
abbrev nt:=13958697792
abbrev nv:=0x5406c12423c484548660748854930a78b58c70d58e8915126938176987dd81e
abbrev nx:=54026249
abbrev ny:=1835463
abbrev nz:=158118
abbrev oa:=0x20820820820820820820
abbrev ob:=0xc03c66cc55225885e34764d10240870e59429a8a06c96cf70a71044b751
abbrev oc:=0xc06c664768860970a74b3cc55285e
abbrev od:=989859579
abbrev oe:=9663713856
abbrev og:=9663677001
abbrev oh:=922972215
abbrev oi:=822083633
abbrev oj:=630607909
abbrev ol:=630607872
abbrev oo:=5370020160
abbrev oq:=477216768
abbrev os:=460062747
abbrev ot:=402751512
abbrev ou:=112347
abbrev ov:=1022365500
abbrev ow:=0x218a28a2
abbrev ox:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev oy:=9177315
abbrev oz:=64356093632
abbrev pa:=30270555456
abbrev pb:=30266201430
abbrev pc:=16110120975
abbrev pd:=0x9668628a48a4924921
abbrev pe:=0x8e18618a49a69a6863
abbrev pf:=0x72265f61e7636e16a07166536127576d569470a64760674b6c9688
abbrev pg:=183084
abbrev ph:=0x258618649a2965862
abbrev pk:=973082298
abbrev pl:=903086133
abbrev pm:=528222175
abbrev pn:=486658077
abbrev po:=477218560
abbrev pp:=477103872
abbrev pt:=221565760
abbrev pu:=184550080
abbrev pv:=3540017801
abbrev pw:=1362100736
abbrev px:=0x8467898cb80888a7c73cc7928558d78148967d30c085e6d8
abbrev py:=0xc06c63cc25255885e6476536886945496d570a71674b757
abbrev qa:=63250108090
abbrev qb:=62415
abbrev qc:=58254
abbrev qd:=46182173419
abbrev qe:=40802344998
abbrev qf:=28991031003
abbrev qg:=27269529600
abbrev qh:=25904022610
abbrev qi:=24696156183
abbrev qj:=20401095891
abbrev qk:=16110121920
abbrev ql:=10740039690
abbrev qm:=0x48130260318478558740870988b50d68f8116557d785d
abbrev qn:=0x28a28a288a28e38e29238e59259659659669a69a6a28
abbrev qo:=0x1041040040000000000041040000000000041000040
abbrev qp:=0x1041040000000000000040000000000000000000040
abbrev qq:=0x1041000000000001000000001041041041040000040
abbrev qr:=0x1001041040040040040001000001000041041040000
abbrev qs:=0x1001001000000001000000001040041041000000040
abbrev qt:=0x1000001000041000041000040001001040001041041
abbrev qu:=937390135
abbrev qv:=886046772
abbrev qw:=654471207
abbrev qx:=587345955
abbrev qy:=503441280
abbrev qz:=436209280
abbrev ra:=402753024
abbrev rb:=369188886
abbrev rc:=221511693
abbrev rd:=201625926
abbrev re:=117469184
abbrev rf:=0x38020608c51269881e3c12470cd5536d985f404445
abbrev rg:=0x3401c604c4d26587de3c22480ce5546da860404445
abbrev rh:=0x40041001000000041001001001000000001000000
abbrev ri:=0x40041001000000000000001040000000041001001
abbrev rj:=0x40000000041000000000000040000000040001001
abbrev rk:=9666072576
abbrev rl:=3539993225
abbrev rm:=1358971392
abbrev rn:=0x1040000000040000000000000040001000040001
abbrev ro:=0x1000001000001000040000001000000041041
abbrev rp:=54026889
abbrev rq:=48318569280
abbrev rr:=31625172829
abbrev rt:=31625170973
abbrev ru:=31146115101
abbrev rv:=31138633536
abbrev rx:=28998107163
abbrev ry:=12885201222
abbrev rz:=11451115
abbrev sc:=0x24b6dd5578633d10c5
abbrev sd:=9853285
abbrev se:=956305017
abbrev sf:=889409589
abbrev sg:=886259764
abbrev sh:=872631604
abbrev si:=869010675
abbrev sj:=835129393
abbrev sk:=771943342
abbrev sl:=721423083
abbrev sn:=637689894
abbrev so:=630610277
abbrev sp:=604117318
abbrev sq:=452986587
abbrev sr:=322461705
abbrev ss:=285229577
abbrev su:=234881934
abbrev sv:=205885462
abbrev sw:=201430356
abbrev sx:=117440967
abbrev sy:=0x3ffff
abbrev s3:=0x249259658e2
abbrev s4:=3224920713
abbrev s7:=3221225667
abbrev s8:=50356385
abbrev s9:=2928651
abbrev ta:=0x10228860c64d70e6cf6907515948a0
abbrev tb:=0x40040001000000040001000041001
abbrev tc:=906190902
abbrev td:=766958445
abbrev te:=742624532
abbrev tf:=698616425
abbrev tg:=469878528
abbrev th:=469876736
abbrev ti:=460173339
abbrev tj:=443023386
abbrev tk:=385971671
abbrev tm:=302014472
abbrev tn:=279986728
abbrev tp:=251720640
abbrev tq:=201424918
abbrev tr:=67628437438
abbrev ts:=62174764608
abbrev tu:=60805090368
abbrev tv:=60800633938
abbrev tw:=59993193975
abbrev tx:=59993190455
abbrev ty:=59992968695
abbrev tz:=59978772535
abbrev ua:=40812306470
abbrev ub:=39738298405
abbrev uc:=37590138915
abbrev ud:=37590138880
abbrev ue:=33294123039
abbrev uf:=32723558430
abbrev ug:=32715694110
abbrev uh:=31632654365
abbrev ui:=30069228886
abbrev uj:=29444124699
abbrev uk:=29444015808
abbrev ul:=28353496730
abbrev um:=21815623680
abbrev uo:=16110059535
abbrev uq:=16106189760
abbrev ur:=13958696973
abbrev ut:=7720989
abbrev uu:=3407885
abbrev uv:=0x238e2
abbrev uw:=3540017792
abbrev ux:=3539993257
abbrev uy:=3224896137
abbrev uz:=1369440768
abbrev va:=11983680
abbrev vb:=11274987
abbrev vc:=1056698302
abbrev vd:=1006636860
abbrev ve:=1005567739
abbrev vf:=1005326075
abbrev vg:=0xffffffff
abbrev vh:=0x8649259659659659628a28e3
abbrev vi:=0x820820820820820820820820
abbrev vj:=0x259658e29269a69a49218a2
abbrev vk:=0x259269a28618649a2965862
abbrev vl:=906194358
abbrev vm:=738434388
abbrev vn:=671520834
abbrev vo:=671352898
abbrev vp:=671091794
abbrev vq:=604180502
abbrev vr:=604127268
abbrev vs:=596520995
abbrev vt:=58240
abbrev vu:=443023360
abbrev vv:=436315802
abbrev vw:=41610
abbrev vx:=318791713
abbrev vy:=318775945
abbrev vz:=318767785
abbrev wc:=288374793
abbrev wd:=288358921
abbrev we:=285229609
abbrev wf:=268451848
abbrev wg:=255652800
abbrev wh:=221565773
abbrev wi:=221564928
abbrev wj:=205885460
abbrev wk:=205784404
abbrev wl:=201424916
abbrev wm:=201363780
abbrev wn:=187432960
abbrev wo:=184594443
abbrev wp:=167772810
abbrev wq:=134321234
abbrev wr:=0xfffffffffffffffffffff
abbrev wt:=0x9659629269a69a49218a2
abbrev wu:=0x9638a49a69a69248e18a2
abbrev wv:=0x8679a28a59a79e79e38a2
abbrev ww:=0x259238618649a2965862
abbrev wx:=0x248e38618649a2965862
abbrev wy:=(jq,5)
abbrev wz:=(gh,10)
abbrev wJ:=(ni,6)
abbrev wK:=(ky,6)
abbrev wL:=(ny,6)
abbrev wM:=(ll,6)
abbrev wN:=(kv,10)
abbrev wO:=(jz,6)
abbrev wP:=(jg,7)
abbrev wQ:=(gj,10)
abbrev wR:=(oy,6)
abbrev wS:=(lv,6)
abbrev wT:=(ji,6)
abbrev wU:=(jf,7)
abbrev wV:=(jc,7)
abbrev wW:=(iq,6)
abbrev wX:=(mq,7)
abbrev wY:=(mo,6)
abbrev wZ:=(jx,6)
abbrev xd:=(ib,10)
abbrev xe:=(nz,6)
abbrev xf:=(kr,7)
abbrev xg:=(kp,9)
abbrev xh:=(ko,7)
abbrev xi:=(kg,8)
abbrev xj:=(jv,6)
abbrev xk:=(jm,6)
abbrev xl:=(nq,10)
abbrev xm:=(np,10)
abbrev xn:=(kf,10)
abbrev xo:=(je,10)
abbrev xp:=(ie,10)
abbrev xq:=(pg,6)
abbrev xr:=(ot,5)
abbrev xt:=(oq,6)
abbrev xu:=(ol,6)
abbrev xv:=(oj,8)
abbrev xw:=(mr,9)
abbrev xx:=(lx,8)
abbrev xy:=(ku,6)
abbrev xz:=(jm,7)
abbrev xA:=(ja,7)
lemma g4:Z.all (fun x=>(Nat.land x c8==x)&&(x != 0)&&(x != c8))=true:=by decide +kernel
lemma g8:Z.Nodup:=by decide +kernel
abbrev Sd:List (ℕ×ℕ):=[]
abbrev Se:List (ℕ×ℕ):=[]
abbrev Sf:List (ℕ×ℕ):=[]
abbrev Ra:List (ℕ×ℕ):=[]
abbrev Rb:=[wy]
abbrev Rc:=[xA]
abbrev Rd:List (ℕ×ℕ):=[]
abbrev Re:=[(lj,7),(kn,7)]
abbrev Rf:List (ℕ×ℕ):=[]
abbrev Kv:=[(149796,5)]
abbrev Gq:=[(jf,8),(ni,7)]
abbrev Gr:=[wU,wJ]
abbrev Rg:=[wO,wZ,xw]
abbrev Rh:=[(pn,9),(lq,7),(ur,7)]
abbrev Ri:=[(nj,10),(ug,10)]
abbrev Rj:=[(ud,5),(nm,9),(ub,9),(55629840384,8),(54539059250,8),(58902405174,11)]
abbrev Rk:=[(tx,13)]
abbrev Rl:=[(wo,7),(mz,7),(vw,5),(715,5)]
abbrev Rm:=[(lx,9)]
abbrev Rn:List (ℕ×ℕ):=[]
abbrev Ro:=dl
abbrev Rp:=dl
abbrev Rq:=[(lk,9)]
abbrev Rr:List (ℕ×ℕ):=[]
abbrev Jk:=[(mz,6),xk,(qc,6),wJ]
abbrev Jl:=[wM,(lk,8)]
abbrev Jm:=[(qc,7)]
abbrev Jp:=[wR]
abbrev Gs:=[(kt,9),(jx,7),(ou,8),wy,xr,(lj,6),(sq,8)]
abbrev Gt:=[(kt,9),(jx,7),(ou,8),wy,xr,(lj,6)]
abbrev Jn:List (ℕ×ℕ):=[]
abbrev Ky:List (ℕ×ℕ):=[]
abbrev Fs:=di
abbrev Kt:List (ℕ×ℕ):=[]
abbrev Hg:=di
abbrev Hy:=dj
abbrev Hz:=dj
abbrev Fx:=[xi,wy,xr,(uu,5),wK,xx,(ut,8),xw,(jw,8)]
abbrev Hh:=[xi,wy,xr,(uu,5),(jw,8),wK,xx,(ut,8),wU]
abbrev Hi:=[xi,wy,xr,(uu,5),wK,xx,(ut,8)]
abbrev Fl:=[(os,9),(gr,10),xt,(s9,6),(iu,9),wy,(tj,7),(ti,10),(nj,10),xo,(jw,8),wU,wZ]
abbrev Ke:=[(715,5)]
abbrev Hd:=[(os,9),(gr,10),xt,(s9,6),(iu,9),wy,(tj,7),(ti,10),(nj,10),xo,(mt,9),(vu,5),(wn,5),(rc,7),wZ]
abbrev Hx:=[(os,9),(gr,10),xt,(s9,6),(iu,9),wy,(tj,7),(ti,10),(nj,10),xo,(ut,8),(jr,8),(jx,7)]
abbrev Id:=dg
abbrev Ie:=dg
abbrev Jo:=[wK,xz]
abbrev Jq:=[(kq,8),wY]
abbrev Jr:=[(jp,10)]
abbrev Js:=[(lc,7),(qg,6),wP]
abbrev Jt:=[(iz,10)]
abbrev Ju:=[(vl,10),(46182349547,11),(ts,11),(jp,10),xq,wW,(pk,8)]
abbrev Jv:=dl
abbrev Jw:List (ℕ×ℕ):=[]
abbrev Jx:=dr
abbrev Jy:=dl
abbrev Jz:=[(iq,7),(oi,5),wy]
abbrev Ka:=[(119275975,9)]
abbrev Kb:List (ℕ×ℕ):=[]
abbrev Kc:=[xy]
abbrev Kd:=[xf,wM,wL]
abbrev Kf:=[(mt,9)]
abbrev Kg:=dr
abbrev Kh:=dr
abbrev Ki:List (ℕ×ℕ):=[]
abbrev Kj:=[wT,wM,wL,xf,(su,5),(mt,8)]
abbrev Kk:=[(mz,6)]
abbrev Gm:=[wT,wX,(pp,7),xi]
abbrev Gn:=[wT,wX,xi]
abbrev Kl:=[(iq,7),wP,(pp,7),(qv,7)]
abbrev Km:=[wP,(kn,6),(qa,9),(58902183990,9),(32723435550,9),(ov,10)]
abbrev Kn:=[(iz,10),xd,(jl,10),(rx,9),(tr,12)]
abbrev Ko:List (ℕ×ℕ):=[]
abbrev Kp:=[(kc,7),xi,(ru,8),(um,5),(rc,7),(qg,6)]
abbrev Kq:=[(jx,7),(wo,7),wy,xr,(28991139867,8)]
abbrev Go:=[(oi,5),wy,wW,(lj,6),(sl,9),(se,9)]
abbrev Gp:=[(oi,5),wy,wW,(lj,6),(sl,9)]
abbrev Kr:=[(uo,9),(ru,8)]
abbrev Ks:=[xi,(vu,5),(um,5),(wn,5),(kc,7),(ru,8),(mt,9),(km,10),(uh,10),(25087967255,10),(528220191,10),(ue,10)]
abbrev Ku:=dk
abbrev Kw:=[(ja,8)]
abbrev Kx:=[(nt,8)]
abbrev Kz:=dk
abbrev La:List (ℕ×ℕ):=[]
abbrev Lb:=[xA,(ra,5),(oe,5),(rv,7)]
abbrev Ff:=[(pn,9),(jn,9),wN,wU,wX,(th,5),(86037,5),(180268,5),(54080,5),(ni,7),(sf,9),(tg,8),xq,xj,wK]
abbrev Gz:=[(pn,9),(jn,9),wN,(jv,8),wU,wX,(th,5),(86037,5),(180268,5),(54080,5),(ni,7),(sf,9),(pg,8),wK]
abbrev Ha:=[(pn,9),(jn,9),wN,wU,wX,(th,5),(86037,5),(180268,5),(54080,5),(ni,7),(sf,9),xq,xj,wK]
abbrev Lc:List (ℕ×ℕ):=[]
abbrev Ld:=[(qc,8)]
abbrev Le:=[(lk,9)]
abbrev Lf:=[(ku,8)]
abbrev Gb:=[(mz,6),wJ,wV,xz,(re,5),(455,5),(mf,5),(kt,9)]
abbrev Gc:=[(mz,6),wJ,wV,xz,(re,5),(455,5),(mf,5)]
abbrev Lg:=[(jn,9)]
abbrev Lh:=[(kt,9)]
abbrev Li:=[wJ,xf,(qb,8),(pu,5),(vt,5)]
abbrev Lj:=[wK,wy]
abbrev Lk:=[wU]
abbrev Ll:=[(ra,5),wJ,wX]
abbrev Lm:=[wX]
abbrev Ln:=[wJ,wK,wX]
abbrev Lo:=dk
abbrev Lp:=[(116480,5),(lj,7),(iu,9),(qc,6)]
abbrev Lq:=dk
abbrev Lr:List (ℕ×ℕ):=[]
abbrev Ls:=dq
abbrev Lt:=[(vt,5),(su,5),(qz,5),(ra,5)]
abbrev Gg:=[(qz,5),(vt,5),xp,(qy,9)]
abbrev Gh:=[(qz,5),(vt,5),xp]
abbrev Fm:=[xh,(oo,5),(og,5),(qj,5),xm,(rx,9)]
abbrev Fn:=[xh,(oo,5),(og,5),(qj,5),xm]
abbrev Lu:=[wV,(qc,7),(jn,9)]
abbrev Lv:=[xf,(jz,7),xz,(kt,9)]
abbrev Fj:=[xf,(qb,8),xy,(lk,8),wJ,(mz,6),xk,wO,(sx,5),(su,5),(vt,5),(pu,5)]
abbrev Fk:=[xf,(qb,8),xy,(lk,8),wJ,(mz,6),xk,wO,(sx,5),(su,5)]
abbrev Lw:=[(qb,8),(ou,7)]
abbrev Lx:=[(s7,5),(ou,7),(rv,7),(oe,5),xl,(128991,9)]
abbrev Fd:=[wz,(iw,9),(pu,5),wJ,xd,xz,(nt,8),(mf,5)]
abbrev Gw:=[xp,(qz,5),(ou,7),xA,wQ,xd,(rv,7),(nn,11),(sq,8)]
abbrev Hs:=[wz,(pu,5),wQ,xd,(s7,5),(mg,11),(nn,11)]
abbrev Ic:=[xp,wz,wX,wQ,xk,(33806092255,11),(nn,11),(lq,7)]
abbrev Ih:=[xp,wz,(pu,5),wQ,xd,(nn,11),(lj,7)]
abbrev Ii:=[xp,wz,(iw,9),(oe,5),(qz,5),(ra,5),(pu,5),wJ,xA,wQ,xd,xk,(s7,5),(nn,11)]
abbrev Ly:=[(qe,6)]
abbrev Fg:=[wN,(pp,7),(iq,7),wP,(qv,7),(sg,9),(sh,7),(po,9),xw,(ov,10),xr,wS]
abbrev Gy:=[wN,(pp,7),(iq,8),wP,(qv,7),(sg,9),(sh,7),(po,9),xw,(ov,10),wS]
abbrev Hv:=[wN,(pp,7),(iq,7),wP,(qv,7),(sg,9),(sh,7),(po,9),xw,(ov,10),(ra,5),wS]
abbrev Hw:=[wN,(pp,7),(iq,7),wP,(qv,7),(sg,9),(sh,7),(po,9),xw,(ov,10),wS]
abbrev Lz:=dn
abbrev Ma:=ds
abbrev Fe:=[(nr,8),xl,(og,5),(oo,5),(ql,5),(rk,5),xh,(mi,9),xm,(pc,10),(qk,10),(nt,8)]
abbrev Gx:=[(nr,8),xl,(og,5),(oo,5),(ql,5),(rk,5),xh,(mi,9),xm,(pc,10),(qk,10),(kd,8)]
abbrev Ht:=[(nr,8),xl,(ur,7),(og,5),(oo,5),(ql,5),(rk,5),xh,(mi,9),xm,(pc,10),(qk,10)]
abbrev Hu:=[(nr,8),xl,(og,5),(oo,5),(ql,5),(rk,5),xh,(mi,9),xm,(pc,10),(qk,10)]
abbrev Mb:List (ℕ×ℕ):=[]
abbrev Mc:=[(715,5),wR]
abbrev Md:=[(mz,7),(vb,8),(9318435,7),(s9,6)]
abbrev Me:=[(kq,9),(lz,9),(kt,9),(mf,5),(wp,5),(vs,9),(174762,7),(587204835,7),(732695232,8),(715655850,8),(rz,10)]
abbrev Mf:=[(lw,12)]
abbrev Mg:=[(kd,8)]
abbrev Mh:=[(27262977625,9)]
abbrev Mi:=[(kd,8)]
abbrev Fv:=[(mf,5),(ku,8)]
abbrev Fw:=[(mf,5)]
abbrev Mj:=[(jz,7),(uu,5),wM,(lz,9)]
abbrev Ga:=[wR,wL,xk,(nz,7),(sd,7)]
abbrev Hl:=[wR,wL,xz,xe,(sd,7)]
abbrev Hm:=[wR,wL,xk,xe,(sd,7)]
abbrev Mk:=[(nm,8),(lq,6),wK,(qw,8)]
abbrev Hb:=dn
abbrev Hc:=[xv,wS,(sj,7),(jn,9),(149796,5)]
abbrev Gu:=dn
abbrev Hq:=[xg,(li,9),(iw,9),wW,xq,wT,(td,10),xo,(116480,5)]
abbrev Gi:=[(qx,7),(oi,5),wK,xj,(tc,9),wV,(28679,5)]
abbrev Gj:=[(qx,7),(oi,5),wK,xj,(tc,9)]
abbrev Ib:=[(wh,10)]
abbrev In:=[xo]
abbrev Io:=ds
abbrev Eu:=[wW,wY,(jg,6)]
abbrev Ip:=[(kp,10)]
abbrev It:=[xv,wW,xq,(oi,5),(14110773,8),(vr,5),(tf,8)]
abbrev Ix:=[(pl,8),xj,wW,(sj,7),(so,9),wP]
abbrev Iz:=[xg,xv,wS,(jg,6),wY,(11717420,7),(va,7)]
abbrev Ja:=[(pl,8),xg,xv,wS,xj,wW,(sd,7),(so,9)]
abbrev Iq:=[xo]
abbrev Is:=ds
abbrev Iv:=[xg,xv,wS,xu,wT,(rc,7),(va,7)]
abbrev Iw:=[(pl,8),xx,xg,(li,9),(iw,9),wS,xu,(jg,6),wY,xj,wW,xq,wJ,(sd,7),(sj,7),(td,10)]
abbrev Gf:=[wT,xy,wM,wL,xf,(mt,8)]
abbrev Hp:=dh
abbrev Ia:=dh
abbrev If:=[wT,xy,wM,wL,xf,(mt,9),(rc,7)]
abbrev Ig:=dh
abbrev He:=[(rx,9)]
abbrev Hf:=[(pc,10)]
abbrev Gv:=[xw]
abbrev Hr:=[(lz,9)]
abbrev Ik:=[(ld,12)]
abbrev Il:=[(rt,10)]
abbrev Ex:=[(jf,8)]
abbrev Fy:=[wV,wO,wU,(lz,9)]
abbrev Hj:=[wV,wO,wU,(lk,9),(re,5)]
abbrev Hk:=[wV,wO,wU]
abbrev Ij:=dp
abbrev Im:=dp
abbrev Ir:=[(ld,12)]
abbrev Iu:=dp
abbrev Iy:=[(it,12)]
abbrev Jb:=[(nr,8),(km,9),wV,(wi,7)]
abbrev Jc:=[(nr,8),(lk,8),(km,9),(qg,6),(kn,6),xt,wZ,wO,xi,wM,(kc,6),(rb,5)]
abbrev Ml:=[(iq,8)]
abbrev Mm:=[(31146116928,9)]
abbrev Mn:=[(ji,7),(kc,7),(qg,6)]
abbrev Mo:=[(ji,7),xA]
abbrev Mp:=[(ji,8)]
abbrev Mq:=[(ji,7),xh]
abbrev Mr:=[xd,xl,xn,(ng,10),(gi,12),(gk,12),(mi,9),(jl,10)]
abbrev Ms:=[(59992965175,12)]
abbrev Gk:=[wR,wY,xy,(kq,8)]
abbrev Gl:=[wR,wY,xy]
abbrev Mt:=[wT,xA]
abbrev Mu:=[(57811619840,9),(iz,9)]
abbrev Mv:=[xA,(31632773120,9)]
abbrev Mw:=[(lq,7),(ia,9)]
abbrev Mx:=[(wi,7),xh]
abbrev My:=[(iz,9)]
abbrev Mz:=[wP]
abbrev Na:=[wP,wS]
abbrev Gd:=[wY,(lc,6),(lq,6),xt,xu,(ia,9)]
abbrev Ge:=[wY,(lc,6),(lq,6),xt,xu]
abbrev Nb:=[wz,(gr,10)]
abbrev Nc:=[(wh,10)]
abbrev Nd:=[wz,(lz,9)]
abbrev Nf:=[wz,(pt,9)]
abbrev Ft:=[xx,wM,(gl,10),wT,wz,(rc,7)]
abbrev Fu:=[xx,wM,(gl,9),wT,wz]
abbrev Ng:=[(qa,9),(qd,9),(jl,9),(iz,9),(ud,5),(si,10)]
abbrev Nh:=[wL,(kq,8)]
abbrev Ni:=[(pk,8),wP,xg,(os,8),(sq,8),(si,9)]
abbrev Nj:=dm
abbrev Nk:=[(vf,11),(jk,11)]
abbrev Nl:=[(iz,10)]
abbrev Nm:=[(os,9),(oz,11)]
abbrev Nn:=dm
abbrev No:=[(iz,10),(jk,11)]
abbrev Np:=[(qa,9),(jl,9),(km,9),(lc,7)]
abbrev Nq:=[(869007411,9)]
abbrev Nr:=[(km,10)]
abbrev Ns:=dm
abbrev Nt:=[(37590141155,9)]
abbrev Fo:=[(jl,9),(qd,9),(km,9),(jp,9),(pk,8),(lc,6),(uc,6),(kd,6),xg,(jk,12)]
abbrev Fp:=[(jl,9),(qd,9),(km,9),(jp,9),(pk,8),(lc,6),(uc,6),(kd,6),xg]
abbrev Nu:=dq
abbrev Nv:=[(nt,8)]
abbrev Nw:=dq
abbrev Nx:=[(jw,8)]
abbrev Ny:=[(lj,6)]
abbrev Nz:=[(234939278,9)]
abbrev Oa:=[(qc,7),wZ,wO]
abbrev Ob:=[(nz,7),(sn,6)]
abbrev Oc:=[wV,xe]
abbrev Od:=[(jv,8)]
abbrev Oe:=[(jc,8)]
abbrev Of:=[wV,xe,xj]
abbrev Og:=[wQ,(973319866,10)]
abbrev Oh:=[wQ,(sk,10)]
abbrev Oi:=[(iu,9),(tc,9)]
abbrev Oj:=[(vl,10)]
abbrev Ok:=[wQ]
abbrev Ol:=[wN]
abbrev Om:=[wN]
abbrev On:=[wQ]
abbrev Fz:=[(rb,5),wO,wZ,(124830,8)]
abbrev Hn:=[(rb,5),wO,wZ,(iu,9)]
abbrev Ho:=[(rb,5),wO,wZ]
abbrev Oo:=[(gj,9)]
abbrev Op:=[(pk,8),(191406,8),wZ,xq,xe,(qc,6),(sn,6),(rb,5),(lj,6),wW,(sk,9),(gj,9)]
abbrev Fq:=[(nz,7),xn,(so,9),(kq,8)]
abbrev Fr:=[(nz,7),xn,(so,9)]
abbrev Es:=[xn,(ng,10)]
abbrev Et:=[(kq,9),(vs,9)]
abbrev Ev:=[(jt,10)]
abbrev Ew:=[wR,xe,wL,xu,(kq,8),(ng,9),(ir,9),(jt,9),(sd,7)]
abbrev Ey:=[xn]
abbrev Ez:=[(664535079,9)]
abbrev Fa:=[xn]
abbrev Fb:=[(ir,10)]
abbrev Fh:=[(qw,8),(jt,9),xu,(sn,6),xe,wM,wL,xz,xv,(qx,7),wR]
abbrev Fi:=[(qw,8),(jt,9),xu,(sn,6),wR,xe,wM,wL,xk,xv]
abbrev Fc:=[(qe,6),(lc,6),(nm,8),(191406,8),xx,(pl,8),(pk,8),(jp,9),(qd,9),(qa,9),(gl,9),(jl,9),(km,9),(48330365805,10),(iw,9),(gv,11),(io,11),wz,(gp,12),(gw,11),(41886317031,11),(gu,11),(gk,12),(gi,12),(s9,6),xt,(jg,6),(kc,6),wY]
lemma a9:(((((((((((a6 (a7 0x1408c12c25c34447458c67c77c84c934a64b74c78d8ce48f7506116528137d47d58d669769885981a7db85c7dd81e89f8e1) ud vw ed dt)&&(a6 (a7 0x14010110214374670764860968a6cb6cc68d70e74f6506116126536946d571675775871971a75b8de89f8a08e1) oi 715 dt dt))&&((a6 (a7 0xc01028467c788878980a8cb6cc64d70e60f6907517927d38148558968d785e8a0) kn jm Z Z)&&(a6 (a7 0x61979f18701348130d69b82120909550338f11669d82320b517085391094) kc kn Z Z)))&&((a6 (a7 0x5935305f01831201e2ca15c4567625d08c409a3940a08dd1630db3d50e1) jv kc Z Z)&&(a6 (a7 0x35939f3c741330144d31b0a10c911500314f15c22200a0161842d045869e30615244074c39d82308b21768581109a520388) jm kn dt dy)))&&((a6 (a7 0xc50c16dd6d93d13cd55755386385f24b247) jq oi dt dt)&&(ef.all (fun a=>dt.contains a))))&&(((((a6 (a7 0x1402c14425c38c47452c63484c97ca64b5cc4cd3ce54f8506d16d255481669775879c8de860) ub kg fb ef)&&(a6 (a7 0x30278560448118341a89d59929b81150d20f7d71d52e1) nm ub fb fb))&&((a6 (a7 0x2401812821c32042c58467878887c980a8cb6cc60d70e64f6907517927d38948558168d76586d985e85f) ja jm du dt)&&(a6 (a7 0x6c63cb54884a0c774c5ce8d014d6928160936407c471e) ja ja dy du)))&&((a6 (a7 0x4c775b8e15c92d514344f58a486508) 55629840384 uk ed dy)&&(a6 (a7 md) jc mz dv dt)))&&((a6 (a7 ob) lj jc dy dv)&&(a6 (a7 0x4c775b8e15c92d514344f58a7588de2c65d214044c5cb508) 54539059250 ul ed dy))))&&(((((a6 (a7 kx) jz jm Z Z)&&(a6 (a7 0x35f3473533e13c93d542240a41631e30631246344b4573a0388394) jx kn Z Z))&&((a6 (a7 0x1c03426434c47c530860948a78b68f5108116126536946d56d685771b89d8a1) mf 715 ec dt)&&(a6 (a7 lm) qc mz dx dt)))&&((a6 (a7 0x18161930d79f4930072022432842c5) 455 455 dv ec)&&(a6 (a7 0x8604c0d211815e3873d341945f25429a2e059b5e1762) 20805 455 dt dv)))&&((a6 (a7 0x3800816822035048053c62076c854a84b38d60e4907916126936546d56967d771a89d81f8a0) jf jm dw dt)&&(a6 (a7 0x78185980d8938c73023da4144480d81121467157495ca) jf jf dx dw))))&&(((((a6 (a7 0x2401cc2122982de8412c77cd8138998df3c22c88ce8d441a46084f85511b1611442ca4508d68dc5e25d18dd) oe 455 du dv)&&(a6 (a7 0x44638930b3c840a3475d25158c08037858428847c175869b) 149796 oe dx du))&&((eh.all (fun a=>dx.contains a))&&(a6 (a7 0x7d94df35385b5613d579c4a218a31600461081851e20639208068c8dd5e345739a3a0394) iq pg eo eh)))&&((a6 (a7 0x4010114210314464670774860968a6cb70c68d6ce64f7506114d25935d45955d669875971b7de89f8e08a18e2) jf iq eh eo)&&(a6 (a7 0x30118248360478538750968a80b4cf6507d16d685789d) jm jm dv dt)))&&((a6 (a7 rf) ni jm dw dv)&&(eh.all (fun a=>dw.contains a)))))&&((((((((a6 (a7 lm) ni jm Z Z)&&(dx.all (fun a=>a==fp||eh.contains a)))&&(([fp].all (fun r=>(fp::[]).contains r))&&(a6 (a7 0x6001813026034847856c62473c860954a84b68c3cd68f5108116526136946d56167d77186d989d89e85f8a1) pn jn dw dx)))&&((a6 (a7 ml) sf pn dw dw)&&(a6 (a7 0x2191932df28d2415185de58c54039c4623c47606c224b6dd5571633d10c50e1) mr sf ea dw)))&&((a6 (a7 0x814865074c854958a5cb48c4cd50e54f5905d151369981f) uu 715 dt dt)&&(a6 (a7 0x28058140270388548730860978b50d68f8116557d785d) nj nj dy ea)))&&(((((a6 (a7 0x6417d968281a60079870389b40f12159528988489c7458dd) lq jf dw dw)&&(a6 (a7 0x7d981a79885b89c8dd) ur jf dw dw))&&((a6 (a7 0x38068608c21251881e40170710d29359989f3c26c80ce25455a8603c358a71644574b757) th 455 dw dv)&&(a6 (a7 rg) ug rt dy dw)))&&((a6 (a7 ml) 58902405174 uf ed dy)&&(fb.all (fun a=>ed.contains a))))&&((g2 tw 13 14 fb)&&(a6 (a7 kx) wo mz dt dt))))&&(((((a6 (a7 nv) os kt dy dt)&&(a6 (a7 0xc02413c25436c48452463484c964a7cb6cc64d40e58f7108915926537147156968177186da79d85e8a08a1) lx kg fa ef))&&((a6 (a7 0x5404815024c35845c52462473cc3cd6d261369465571675785e85f) jr jr ez et)&&(a6 (a7 0xc02463cc6d265369461571675785e) jr jr ek et)))&&((a6 (a7 0x6407016c26036847451c62872482894cc58d54e48f5105d17126936146556d67576d86d971a71b7de89f8608a1) lk kg fe ef)&&(a6 (a7 0x3803013c23434044456866076c864970a74b3cc38d6d26936546157167576586d96da81e81f860) jc mz Z Z)))&&((a6 (a7 0x48c4cd50e54f5905d1) ll jc Z Z)&&(a6 (a7 lm) qc mz Z Z))))&&(((((a6 (a7 0x8c678984b80888a7c744c44f8528d57978148967d314014375875b) nm qb Z Z)&&(a6 (a7 pf) qw nm Z Z))&&((a6 (a7 0xc50c46dd6dc3d13d055755686386224b24a) lk qw Z Z)&&(ea.all (fun a=>a==fp||fe.contains a))))&&(([fs,fv,fp,fr].all (fun r=>(fp::[fs,fv,fr]).contains r))&&(ea.all (fun a=>a==fs||ek.contains a))))&&(([fs,fv,fr].all (fun r=>(fs::[fv,fr]).contains r))&&(ea.all (fun a=>a==fv||ez.contains a))))))&&(((((((([fv,fr].all (fun r=>(fv::[fr]).contains r))&&(ea.all (fun a=>a==fr||fa.contains a)))&&(([fr].all (fun r=>(fr::[]).contains r))&&(a6 (a7 0x1431442c92ca44f4505d55d675b75c8e18e2) kf gr ea ea)))&&((a6 (a7 0x30260578448118345a8dc5d92db81050d20f7d61d52a1) kf kf ed ea)&&(a6 (a7 sc) gr kf dy ed)))&&((a6 (a7 0x68109950d81f2133876c20da54e8602543c870011858c89e2924066c32902967455d12d7) oq jm Z Z)&&(a6 (a7 0x4864c750854958a5cb) s9 mz Z Z)))&&(((((a6 (a7 rg) iu pn dy dw)&&(a6 (a7 0x761949379f30d18110a08814b0c9) mf mf dv ec))&&((a6 (a7 0x64004634c4d21d87de6c10c73cd55325985f0c22483ce5546da8606c36c970470a74574b) wp mf ec dv)&&(a6 (a7 md) re vw dv dt)))&&((a6 (a7 0x2406c13c254484560730848a78b48c70d40e54f5908916126537146d56567d769981d81f8a0) jq vw dy dt)&&(a6 (a7 0xc02466cc3d255885e64d65310228870e41459a8a054f6d5590716751757) tj jc dy dv)))&&((a6 (a7 0xc01023c634740830938a44b6cc64d70e60f6907516d265371461569675785e8a0) jx jm dt dt)&&(a6 (a7 px) qi 124830 dx dx))))&&(((((a6 (a7 0x11014d08c0510cf00e5a25df51e4e35614a02c7206759698) 14110773 qi dt dx)&&(a6 (a7 0x420c565a6dd34e3d11d41922572962132d522019e2e32a21df2611c824b) ou 14110773 dt dt))&&((a6 (a7 0xc00c11023c630740834938a44b6cc60d70e64f6907516126537146d56967576d86d985e85f8a0) ot 20805 dt dt)&&(a6 (a7 ob) lj jc Z Z)))&&((a6 (a7 0x1431444864c75085c954a58b48c4cd50e58f5d055175b75c8e18e2) oy mz Z Z)&&(a6 (a7 0x48118230378460550738980a68b78c58d80e40f8907115957d66577987d981a89b85c89d8e2) mt kq dw du)))&&((a6 (a7 0x1d91d310229a40e8a07145880c02583cc85e6d254655b25559c2962dd2d7) sq mt dz dw)&&(ef.all (fun a=>dz.contains a)))))&&(((((dt.all (fun a=>a==fq||ef.contains a))&&([fq].all (fun r=>(fq::[]).contains r)))&&((a6 (a7 nv) ti nl dy dt)&&(a6 (a7 0x6826007056447416c365d65c50e48c5914d05cd54f4d74d68a37e228b1ca) pl qw Z Z)))&&((a6 (a7 sc) kg pl Z Z)&&(a6 (a7 0x6826007057446416c34115978a328b) ky jv Z Z)))&&((a6 (a7 0x6004813026031847856c65473c860960a84b68c50d68f6908116526556567d771889d89e8a1) lx qb Z Z)&&(a6 (a7 0x814865074c854958a5cb38d69981f) ut ou dt dt)))))&&((((((((a6 (a7 kx) jz jm dt dt)&&(el.all (fun a=>dt.contains a)))&&((ev.all (fun a=>dt.contains a))&&(dt.all (fun a=>a==fr||ev.contains a))))&&(([fp,fr,fq].all (fun r=>(fr::[fp,fq]).contains r))&&([fp,fq].all (fun r=>(fq::[fp]).contains r))))&&((dt.all (fun a=>a==fp||el.contains a))&&(a6 (a7 0x4813026031847854864c73486494ca7cb50d68f51081159371589771985d89f) pt iu dv dt)))&&(((((a6 (a7 0x28671859289e40c100) po pt dz dv)&&(a6 (a7 0x470c910a00614b088) mr po dz dz))&&((el.all (fun a=>dw.contains a))&&([fp,fq].all (fun r=>(fp::[fq]).contains r))))&&((a6 (a7 0x5402416c23c48454c664834a7cb58c70e89161479781d) je je dy dt)&&(a6 (a7 0x20900c08f1510ce11004d51582169b) jw jw en el)))&&((en.all (fun a=>dy.contains a))&&(en.all (fun a=>dx.contains a)))))&&(((((a6 (a7 0x4c01c26437c43454864c748860978a30b50c4cd48e68f8104915927d379471589681771871a85c85d81e8e2) lz sl ec dt)&&(a6 (a7 0x1d32141922552962d7) kt lz ec ec))&&((a6 (a7 0x48648c4c74cd50850e1435c92cf45575b8e114444a5d02d675c8e2) kq kt ec ec)&&(a6 (a7 0x5074d955359f5cd48180659885289e8cc88020a51c2562222d080468855a6d46e074e24224b85d0d76e31515458490db3d5) uo kq eb ec)))&&((a6 (a7 0x61e6e17636a072265f) mt uo eb eb)&&(a6 (a7 0x2402011821c32842c53c638730834940a44b38c3cd3ce5525135546d86996da85e81f860) vt 715 du dt)))&&((a6 (a7 0x4865495cb58850a4c760c6cf75170e69064d6006c374568270464161e6e17637206a265f) vu vt eb du)&&(a6 (a7 0x5404815024c35845c56c660768864970a74b4cc54d50e48f5905d16526d36946157167576586d985e85f) wn 715 eb dt))))&&(((((a6 (a7 0x14600910b08804a0c75cc48f59150e4d054d1121550570940d60137406037056826446c161e6e17636a072265f75875b71d65c) rc qc eb dx)&&(et.all (fun a=>dy.contains a)))&&((et.all (fun a=>eb.contains a))&&(a6 (a7 0x4c04815025435845c51c634c6587de) jr jr ev et)))&&((ev.all (fun a=>dy.contains a))&&(fa.all (fun a=>dy.contains a))))&&((dy.all (fun a=>a==ft||fa.contains a))&&([63,fz,ga,ft].all (fun r=>(ft::[63,fz,ga]).contains r))))))=true:=by decide +kernel
lemma b3:(((((((((((dy.all (fun a=>a==63||ev.contains a))&&([63,fz,ga].all (fun r=>(63::[fz,ga]).contains r)))&&((dy.all (fun a=>a==ga||et.contains a))&&([fz,ga].all (fun r=>(ga::[fz]).contains r))))&&((dy.all (fun a=>a==fz||en.contains a))&&([fz].all (fun r=>(fz::[]).contains r))))&&((a6 (a7 ml) qu it ed dy)&&(g2 qu 11 14 fm)))&&(((((fm.all (fun a=>ed.contains a))&&(g2 qu 11 14 fl))&&((fl.all (fun a=>ed.contains a))&&(g2 qu 11 14 fo)))&&((fo.all (fun a=>ed.contains a))&&(a6 (a7 0x1df75b2e18c95d514344f2a27588de2c65d214044c2e3220) vl ug ed dy)))&&((a6 (a7 0x7c74d98465586d225e3cc0c08ca5dc7562e24501442486da5548603ce0c284955b) mo kc Z Z)&&(ei.all (fun a=>du.contains a)))))&&(((((a6 (a7 jb) 46182349547 lw ei ei)&&(a6 (a7 0x84678980b8888ca7c73cc39140e0d20150971141560536c06036857027446418a38a06d8) lc ja ee du))&&((a6 (a7 0x61979f18701348130d0d5116157094) qg kn Z Z)&&(a6 (a7 0x70028658c11241889e6c124754d0d33d985f7422c85ce15445a8e040328910f71559b8a1445757) jg jm dz dv)))&&((ew.all (fun a=>ee.contains a))&&(ew.all (fun a=>dz.contains a))))&&((a6 (a7 0x4d91df49b1a178961500330f5dc2e28ca75614445051a220) iz iz ei ew)&&(a6 (a7 0x2c644c5d21408de758) pg ni Z Z))))&&(((((a6 (a7 0x2c628874c6cf61170e69064d6126d575769471665314010275e6e16237206a265f) iq ni Z Z)&&(a6 (a7 0x48761901379f30d18100601258a1165c875a1548e044e2c254b6dd0d78633d1245) pk pl Z Z))&&((ei.all (fun a=>ed.contains a))&&(g2 qu 11 14 fk)))&&((fk.all (fun a=>ed.contains a))&&(g2 qu 11 14 ed)))&&((a6 (a7 0x10228840e5947987d989a85b81c8dd) kr qf el ef)&&(a6 (a7 0x6406c16826037047451c624734c3cd6d26136946557167577de85f) jr jr ej et))))&&((((((((a6 (a7 0x10670940b58888700c60f01148e11078d0926950978130406437858028847c17617e365865d) iq ja dz du)&&(a6 (a7 0x6403417c24c33441c56863878085097ca80b6cc3cd84e54f4d05117128945957d76d979a71b79d89f8e08a1) 119275975 se ff ef))&&((a6 (a7 0x48c4cd50e54f5905d1) ny jm Z Z)&&(dt.all (fun a=>a==fv||ff.contains a))))&&(([fs,fv,fp,fr].all (fun r=>(fv::[fs,fp,fr]).contains r))&&(dt.all (fun a=>a==fs||ej.contains a))))&&(([fs,fp,fr].all (fun r=>(fs::[fp,fr]).contains r))&&([fp,fr].all (fun r=>(fp::[fr]).contains r))))&&(((((a6 (a7 0x6006c16826437047452473cd55385f) gl gl ea dt)&&(fe.all (fun a=>ea.contains a)))&&((a6 (a7 0x1c03426434c47c530860948a78b78c7cd44e74f5d08d17927d38d46958d681775a75c85d8e2) 587204835 mz ec dt)&&(fh.all (fun a=>eb.contains a))))&&((a6 (a7 0x1c01812822432042c534c40e4d25947d879989a85b81c8dd) kr qf eg ef)&&(a6 (a7 0x6006c168264370474524748c54d50e4cf5905d16126536946d571675785f) ji jm Z Z)))&&((a6 (a7 0x4d97d349879220a51c8166a239008481a8145dd8d755b855) sx qj Z Z)&&(a6 (a7 0xc06c63cc55225885e64768870a74b) su sx Z Z))))&&(((((dw.all (fun a=>a==63||el.contains a))&&([63,4032,ga,ft].all (fun r=>(63::[4032,ga,ft]).contains r)))&&((dw.all (fun a=>a==4032||eg.contains a))&&([4032,ga,ft].all (fun r=>(4032::[ga,ft]).contains r))))&&((dw.all (fun a=>a==ga||fh.contains a))&&([ga,ft].all (fun r=>(ga::[ft]).contains r))))&&((dw.all (fun a=>a==ft||fe.contains a))&&([ft].all (fun r=>(ft::[]).contains r)))))&&(((((a6 (a7 nd) jl gl dz dw)&&(a6 (a7 0x3d10c58632961d31922572d52146dd) ib jl dz dz))&&((a6 (a7 0x7808418027c38848c54865475084c958a5cb48c4cd50e54f5905d15536d9) rx qf ew ef)&&(a6 (a7 0x5c07412c21434448c54866074885c930a78b58c70d58e44f8914d26536147557167d769979b81d81e81f8e1) sj ou Z Z)))&&((a6 (a7 0x3026051844817833da7986dd25c55985b3d121050d80f2141922572962938958632e225f1ca) mq sj Z Z)&&(a6 (a7 0x18731901379f60d48120a39c0968226905042c845a1548e074e5c245d1573db0d5) qe kc Z Z)))&&((a6 (a7 0x70028658c11241889e6c124754d0d33d985f68250e69440328910f71559b8a17455d1757) pp jm dz dv)&&(Z.all (fun a=>a==fq||dz.contains a))))))&&((((((((a6 (a7 0x2401812821c32c42058467878887c98ca80b3cc3cd40e4506d26137146557566977987d981a85b89c8dd7de85f8e08e2) qa li Z Z)&&(a6 (a7 0x8d05cd74c2cf14e8845817008c52838827a249f61e7631a17201965536d22d725529470a70768674b2096086dc619) 58902183990 tk dz dt))&&((a6 (a7 0x85054d6cc3d124f0ce8845817008452838827a249f61e6e31a17206d65d37522572d519470a18768670b20960875c61969b) 32723435550 tk dz dt)&&(a6 (a7 0x70010658c29241889e7411475cd2d34598df68268850e69440370928f11559b8a144474a2d01565dc8e2) qv jm dz dv)))&&((a6 (a7 0x10101910d09f0d314740231a10e1203d444870070c71e6d274688371b40f1211158c95848905ca5c55d15e3) 822284337 sx Z Z)&&(a6 (a7 0x8109900d0df11314768260e6e07147486003de4124466c38958c97045ca745) vr 455 dt ec)))&&((a6 (a7 0x5824805055c44c154389a79881d8dc7d985b8ce78c8918107cd84f5d459728828b) um vr eb dt)&&(a6 (a7 0x48650954b5c858a4c748c5cf51154e5904cd08308582182369b69d) kc ja eb du)))&&(((((a6 (a7 0x5004814c25435845c54c650748854958a5cb80c78d7ce84f8908d17d881979a85b89c8dd) ru ou eb dt)&&(a6 (a7 0x1d94df4c719b4a178961500330f2dc5e28ca75614445079848621d52380b69708539151a220508) ib gl du ea))&&((a6 (a7 0x4865495cb50858a4c748c54f5d150e5904cd) km ib eb du)&&(a6 (a7 0xc08467c780878988a8cb3cc7927d38148558968d78587d981a79b89c8dd) 28991139867 ou dt dt)))&&((a6 (a7 0x4c04815425035845c51c624848c4cd50e54f5905d14d25546586da7de860) 25087967255 uj eb dt)&&(a6 (a7 0x4c04815c25435845054864c750854958a5cb4cc48d5ce54f59051165875a7de8e0) 528220191 od eb dt)))&&((a6 (a7 0xc01023c634740830938a44b84c7cd88e78f8108d16d265371461569675785e8a0) pm ld ea eb)&&(g2 pm 11 14 eo))))&&(((((eo.all (fun a=>ea.contains a))&&(g2 ld 11 14 (B 3063)))&&(((B 3063).all (fun a=>eb.contains a))&&(a6 (a7 0x50020668c09239881e4c164d5436cf5847105c5751) jn pt dw dv)))&&((a6 (a7 0x1801c12022432842c5) tg jw es ef)&&(a6 (a7 0x6406817426036c47057c68078c878984a88b68c74d70e64f6106d17527136d46956566178188d989a7db79c85d) ja iq ey eo)))&&((a6 (a7 0x1c02812022431842c528628734c40d4d25937d889981a85b79c8dd89e89f) nt jw em ef)&&(a6 (a7 0x4865495cb50858a4c70120d5157094116053) tg jw eg el))))&&(((((a6 (a7 0x28628b28840c41140e59259759410010510271e6e16237606a265f69871d) ra oe du du)&&(a6 (a7 0x28b4115971058a371d) rv rq du du))&&((du.all (fun a=>a==fp||eg.contains a))&&([fs,fp,fr,fq].all (fun r=>(fp::[fs,fr,fq]).contains r))))&&((du.all (fun a=>a==fs||em.contains a))&&([fs,fr,fq].all (fun r=>(fs::[fr,fq]).contains r))))&&((du.all (fun a=>a==fr||ey.contains a))&&([fr,fq].all (fun r=>(fr::[fq]).contains r))))))&&((((((((du.all (fun a=>a==fq||es.contains a))&&(a6 (a7 0x48160230318478560650768838968a80b60c58d70e40f6908916545956567d76da85d8608a1) kv ie dw du))&&((a6 (a7 0x8169980d51f21338710271a88e5a029440878c49e19210371b28f4218955898d15e32d7) 86037 455 dw ec)&&(a6 (a7 0x38020608c51269881e3c12470cd5536d985f4422c814e5d475a8e04432c914f5d575b8e14442ca1505d675c8e2) 180268 28679 dw dv)))&&((a6 (a7 rf) 54080 455 dw dv)&&(a6 (a7 0x40670928b10858a88744c74f59114e5d08cd5926150147937406c37056c260484171e6a16236e07626df65b) sh rq dz du)))&&((eg.all (fun a=>dw.contains a))&&(a6 (a7 0x400c11026466c770860968a74b6cc60d68e64f7107514d255359471a7de85f8a0) jv iq eh eo)))&&(((((dw.all (fun a=>a==fz||eh.contains a))&&([4032,fz].all (fun r=>(fz::[4032]).contains r)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(a6 (a7 qm) rr jh dx dw)))&&((g2 rr 11 14 fd)&&(fd.all (fun a=>dx.contains a))))&&((a6 (a7 py) lk qb ep en)&&(a6 (a7 0xc03c634738830940a44b54c4cd50e48f5905d18527d38147958968d77987d981a85b89c8dd85e) kd jr er et))))&&(((((a6 (a7 0x7d985b89c7988dd81a) ku kd ek er)&&(ej.all (fun a=>dv.contains a)))&&((ej.all (fun a=>dt.contains a))&&(dv.all (fun a=>a==63||ej.contains a))))&&(([63,fz,ft].all (fun r=>(63::[fz,ft]).contains r))&&(dv.all (fun a=>a==ft||ek.contains a))))&&(([fz,ft].all (fun r=>(ft::[fz]).contains r))&&(dv.all (fun a=>a==fz||ep.contains a)))))&&(((((a6 (a7 oc) gh gh dy dv)&&(ey.all (fun a=>dy.contains a)))&&((eu.all (fun a=>ec.contains a))&&(em.all (fun a=>dv.contains a))))&&((a6 (a7 0x24020c2921d82de6c168d71375f0c22480ce1146da1603c34154614045e2445) pu mf du dv)&&([fs,fv,fp,fr].all (fun r=>(fs::[fv,fp,fr]).contains r))))&&((du.all (fun a=>a==fv||eu.contains a))&&([fv,fp,fr].all (fun r=>(fv::[fp,fr]).contains r))))))=true:=by decide +kernel
lemma a4:(((((((((((Z.all (fun a=>a==ft||ea.contains a))&&([63,4032,fz,ft].all (fun r=>(ft::[63,4032,fz]).contains r)))&&((Z.all (fun a=>a==4032||du.contains a))&&([63,4032,fz].all (fun r=>(4032::[63,fz]).contains r))))&&((Z.all (fun a=>a==fz||dx.contains a))&&([63,fz].all (fun r=>(fz::[63]).contains r))))&&((Z.all (fun a=>a==63||dt.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&(((((a6 (a7 0x25919f2d328120d62175570368f61c7a218a8d678481075849e2c65d28c050c157091520094) qz wp du ec)&&(a6 (a7 0x2403c60cc5526d885e20138708d51369981f28240810e59471a8a03c33c92c544b) 116480 455 dy dv))&&((a6 (a7 0xc01036c664768870960a74b3cc40f55259571871b85e8a1) qy tp eu ez)&&([fv,fp,fr,fq].all (fun r=>(fv::[fp,fr,fq]).contains r))))&&(([fp,fr,fq].all (fun r=>(fp::[fr,fq]).contains r))&&(a6 (a7 0x20024624c2921d82de8018472cd8937d98df0c80ce11481a1603c94152db46140a89c5e28dd) s7 re du dv)))&&((eu.all (fun a=>du.contains a))&&([fv].all (fun r=>(fv::[]).contains r)))))&&(((((a6 (a7 0x8467898cb88880a7c73cc40e0d20151571140960536c06037457026846416d871a) ko ja ee du)&&(a6 (a7 0x7807c18028438848c548c4cd50e54f5905d17927d38148558968d77987d981a85b89c8dd) oo 20805 ee dt))&&((a6 (a7 0x7c080684c8927988de0870cd1137d915f24e29481a2e041585b46189c5e28dd) og re ee dv)&&(a6 (a7 0x3803013c23434044458067878487c988a8cb3cc38d8528137d47958968d77d885979a81b89c8dd) qi ou Z Z)))&&((a6 (a7 0x7d985b89c7988dd81a) np gl ee ea)&&(a6 (a7 0x3023403854044413c361a65865d34e44c4944d24d77a07de7e31881c61cb) rb 822284337 Z Z)))&&((ee.all (fun a=>a==fq||ew.contains a))&&(a6 (a7 0x4d91df49b1a178961500330f51c22280a6960843905dd2e3) 33806092255 mh du ee))))&&(((((a6 (a7 oc) gh gh ea du)&&(a6 (a7 0x1401431447466476886096ca70b44c44f4507126536947556166d76d871b75c8de8e18e2) qx mz dt dt))&&((a6 (a7 0x4423403854043013c375a6585d44d28e07de2c81c6) jc qx dx dt)&&([63,4032,fz,ft,fs,fv,fp,fr].all (fun r=>(4032::[63,fz,ft,fs,fv,fp,fr]).contains r))))&&(([63,fz,ft,fs,fv,fp,fr].all (fun r=>(63::[fz,ft,fs,fv,fp,fr]).contains r))&&([fz,ft,fs,fv,fp,fr].all (fun r=>(fz::[ft,fs,fv,fp,fr]).contains r))))&&(([ft,fs,fv,fp,fr].all (fun r=>(ft::[fs,fv,fp,fr]).contains r))&&(Z.all (fun a=>a==fs||dv.contains a)))))&&((((((((Z.all (fun a=>a==fv||ec.contains a))&&(Z.all (fun a=>a==fp||dw.contains a)))&&((Z.all (fun a=>a==fr||dy.contains a))&&(a6 (a7 jb) nq gh Z Z)))&&((em.all (fun a=>du.contains a))&&(es.all (fun a=>du.contains a))))&&((es.all (fun a=>dz.contains a))&&(eg.all (fun a=>du.contains a))))&&(((((ey.all (fun a=>du.contains a))&&([fs,fv,fp,fr,fq].all (fun r=>(fr::[fs,fv,fp,fq]).contains r)))&&(([fs,fv,fp,fq].all (fun r=>(fp::[fs,fv,fq]).contains r))&&([fs,fv,fq].all (fun r=>(fv::[fs,fq]).contains r))))&&(([fs,fq].all (fun r=>(fq::[fs]).contains r))&&([fs].all (fun r=>(fs::[]).contains r))))&&((g2 ic 12 14 es)&&(a6 (a7 0x1c01812c22432842053463074483c940a38b4cc48d5ce54f59051165875a7de8e0) jk ld dt eb))))&&(((((g2 jk 11 14 ef)&&(a6 (a7 0x2a21df19e2e32612202961d31922d7255214) nz qe Z Z))&&((a6 (a7 qm) kv ie dz du)&&(a6 (a7 0x4775b8e11495d52c344f10a7588de2c65d214044c14b088) sg po dz dz)))&&((a6 (a7 0x5825005c54844c154341a39845d31c3593db30e40c4945928a089e288286) lv jv Z Z)&&(eo.all (fun a=>dz.contains a))))&&((dz.all (fun a=>a==4032||es.contains a))&&([63,4032,ft].all (fun r=>(4032::[63,ft]).contains r)))))&&(((((dz.all (fun a=>a==ft||eo.contains a))&&([63,ft].all (fun r=>(ft::[63]).contains r)))&&((dz.all (fun a=>a==63||ef.contains a))&&(g2 vc 12 14 dz)))&&((a6 (a7 0x7804813027831846058465473c878978a6cb80c50d80f8106917d27d57d66578987d981a85b79c79d8de8a1) nr qb Z Z)&&(a6 (a7 0x7808418027c38848c54865475084c958a5cb78c7cd80e84f8908d179885981a7db89c8dd) ql vw ee dt)))&&((a6 (a7 px) rk oe ee du)&&(a6 (a7 0x5004c14825435845c520680c7cd78e84f8908d17987d981a85b89c8dd81e) mi jn ee dx)))))&&((((((((a6 (a7 jb) pc gr ee ea)&&(a6 (a7 0x5004c14825435845c520668c64d60e6cf71075181e) pt jn ea dx))&&((a6 (a7 jb) qk wg ee ea)&&(a6 (a7 0x7c11d91d380221a21488029840c11e71258610359b40f8a12957098848c52dd2d7) nt jw fc ef)))&&((fc.all (fun a=>ee.contains a))&&(er.all (fun a=>ee.contains a))))&&((fj.all (fun a=>dw.contains a))&&(fj.all (fun a=>ee.contains a))))&&(((((ee.all (fun a=>a==fp||fj.contains a))&&([fs,fp,fr].all (fun r=>(fp::[fs,fr]).contains r)))&&((ee.all (fun a=>a==fs||er.contains a))&&([fs,fr].all (fun r=>(fs::[fr]).contains r))))&&((ee.all (fun a=>a==fr||fc.contains a))&&(g2 io 11 14 fc)))&&((g2 pm 11 14 fa)&&(fa.all (fun a=>ea.contains a)))))&&(((((g2 it 11 14 et)&&(g2 it 11 14 en))&&((g2 ic 12 14 ey)&&(g2 it 11 14 ev)))&&((g2 it 11 14 dy)&&(g2 io 11 14 fj)))&&((g2 pm 11 14 fe)&&(g2 ld 11 14 fh))))&&(((((g2 jh 11 14 eh)&&(g2 jh 11 14 eg))&&((g2 jh 11 14 el)&&(g2 jh 11 14 dw)))&&((g2 io 11 14 (B 3935))&&((B 3935).all (fun a=>ee.contains a))))&&((g2 pm 11 14 ez)&&(ez.all (fun a=>ea.contains a))))))&&((((((((a6 (a7 0x14375b44f8e15d52c914475c4508e25d62ca) vs lz ec ec)&&(a6 (a7 0x3404c604c6521d87de3c15470cd6d325985f4425c814e7542da8e03c314474a4502d65dc8e2445) 174762 jc ec dv))&&((a6 (a7 0x6403424c37c41c57464485c98ca68c50f8106d285679c) 732695232 tf ec dt)&&(a6 (a7 0x6403424c37c41c57464485c98ca60c64d60e48f7907516d26d485669881c81e) 715655850 vb ec dt)))&&((a6 (a7 0x14051a5d849d59c4d955b44c8de2c6) 9318435 qx dt dt)&&(a6 (a7 0x3406424c37c41c54467485c98ca60e48f7906d485681c) rz rz ec dt)))&&((g2 lw 11 14 (B 3959))&&((B 3959).all (fun a=>ec.contains a))))&&(((((g2 lw 11 14 ex)&&(ex.all (fun a=>ec.contains a)))&&((g2 lw 11 14 eu)&&(g2 lw 11 14 ff)))&&((ff.all (fun a=>ec.contains a))&&(g2 ve 12 14 ec)))&&((g2 io 11 14 er)&&(g2 pm 11 14 ek))))&&(((((ek.all (fun a=>ea.contains a))&&(g2 ld 11 14 fg))&&((fg.all (fun a=>eb.contains a))&&(g2 rr 11 14 ep)))&&((ep.all (fun a=>dx.contains a))&&(g2 ic 12 14 em)))&&((g2 jk 11 14 ej)&&(a6 (a7 0x30148260318478540758870988b4ce64f7d169581785d) 27262977625 se em ef))))&&(((((a6 (a7 0x7c08418027838848c53463c738830940a44b4cc54d50e48f5905d18527938147d58968d785879981a7db89c8dd) kd jr ej et)&&(ek.all (fun a=>dv.contains a)))&&(([63,4032,ft,fw].all (fun r=>(ft::[63,4032,fw]).contains r))&&([63,4032,fw].all (fun r=>(63::[4032,fw]).contains r))))&&((dv.all (fun a=>a==4032||em.contains a))&&([4032,fw].all (fun r=>(4032::[fw]).contains r))))&&((dv.all (fun a=>a==fw||er.contains a))&&([fw].all (fun r=>(fw::[]).contains r))))))=true:=by decide +kernel
lemma c7:(((((((((((a6 (a7 0x4864c750854958a5cb) lz kt dt dt)&&(a6 (a7 mb) kf gr dv dt))&&((a6 (a7 0x6004813026031847857465c74487892ca8cb68c50d68f4508116d255369461579685765885c7dd85e85f8e2) ng nl dv dt)&&(a6 (a7 0x4814d950d5df55358730251a4603d440849815e0d210655b76170959c2e25dd) sd qi Z Z)))&&((a6 (a7 0x1402c644c5d27588de1432c944f5d575b8e11442ca4505d675c8e2) nz jm ed dv)&&([fs,fu].all (fun r=>(fs::[fu]).contains r))))&&((Z.all (fun a=>a==fu||ed.contains a))&&([fu].all (fun r=>(fu::[]).contains r))))&&(((((a6 (a7 0x7006c17426436846052862472c82ca58c54d5ce4cf5104916926536146d575671789e85f8e08e2) kp jt Z Z)&&(a6 (a7 0x4465c97488ca14748f60e79000d6d48560d36006c374568280468172071f65a) oj qb Z Z))&&((a6 (a7 0x4825005c55844c154331a39845d41c3593db7a0188) ol jv Z Z)&&(a6 (a7 lu) jg jm Z Z)))&&((a6 (a7 0x1100cd04c09100f14e0010c02a225f1de2231a12e05535525171872466d96d869d) 11717420 ua Z Z)&&(a6 (a7 0x3533124163944573d5) lq kc Z Z)))&&((a6 (a7 0x470d911315f00d0811065585925de58c50008a25c0962e21102040c86da25476054e6c224b3dd0d74636d154554985b0cf) td tz Z Z)&&(fd.all (fun a=>dz.contains a)))))&&(((((dx.all (fun a=>a==fq||fd.contains a))&&(a6 (a7 ml) tc iu dt dt))&&((a6 (a7 0x6825003852046818036da5583dd25c81985b54e48c49119050d78f7945d22d65538d52602de1a32a221f2a12481ca) wh oh dw dt)&&([63,fz,fp,fr,fq].all (fun r=>(63::[fz,fp,fr,fq]).contains r))))&&((fk.all (fun a=>dt.contains a))&&(a6 (a7 0x6004813026031847857465c74487892ca8cb68c50d68f4508116526555d67d76d879c85d8e2) so 128991 ed du)))&&((a6 (a7 lu) jg jm ea dt)&&(fm.all (fun a=>ea.contains a)))))&&(((((fl.all (fun a=>eb.contains a))&&(ed.all (fun a=>a==ga||fl.contains a)))&&(([63,4032,fz,ga,ft,fs,fp,fr,fq].all (fun r=>(ga::[63,4032,fz,ft,fs,fp,fr,fq]).contains r))&&(ed.all (fun a=>a==ft||fm.contains a))))&&(([63,4032,fz,ft,fs,fp,fr,fq].all (fun r=>(ft::[63,4032,fz,fs,fp,fr,fq]).contains r))&&(ed.all (fun a=>a==63||fk.contains a))))&&(([63,4032,fz,fs,fp,fr,fq].all (fun r=>(63::[4032,fz,fs,fp,fr,fq]).contains r))&&(ed.all (fun a=>a==4032||ei.contains a)))))&&(((((((([4032,fz,fs,fp,fr,fq].all (fun r=>(4032::[fz,fs,fp,fr,fq]).contains r))&&(Z.all (fun a=>a==ga||eb.contains a)))&&(([63,fz,ga,ft,fs,fp,fr,fq,fu].all (fun r=>(ga::[63,fz,ft,fs,fp,fr,fq,fu]).contains r))&&([63,fz,ft,fs,fp,fr,fq,fu].all (fun r=>(ft::[63,fz,fs,fp,fr,fq,fu]).contains r))))&&(([63,fz,fs,fp,fr,fq,fu].all (fun r=>(63::[fz,fs,fp,fr,fq,fu]).contains r))&&([fz,fs,fp,fr,fq,fu].all (fun r=>(fu::[fz,fs,fp,fr,fq]).contains r))))&&(([fz,fs,fp,fr,fq].all (fun r=>(fs::[fz,fp,fr,fq]).contains r))&&([fz,fp,fr,fq].all (fun r=>(fp::[fz,fr,fq]).contains r))))&&((((([fz,fr,fq].all (fun r=>(fr::[fz,fq]).contains r))&&([fz,fq].all (fun r=>(fq::[fz]).contains r)))&&((a6 (a7 jb) kd ku Z Z)&&(a6 (a7 0x4865c954b50858a4c748c54f5d150e5904cd5d51438e175b) uc kd Z Z)))&&(([63,ga,ft,fp].all (fun r=>(ga::[63,ft,fp]).contains r))&&([63,ft,fp].all (fun r=>(ft::[63,fp]).contains r))))&&(([63,fp].all (fun r=>(63::[fp]).contains r))&&(a6 (a7 nd) jl gl Z Z))))&&(((((a6 (a7 sc) km jl Z Z)&&([ga,fw,fv,fq].all (fun r=>(ga::[fw,fv,fq]).contains r)))&&((ex.all (fun a=>dx.contains a))&&(ep.all (fun a=>dv.contains a))))&&((dx.all (fun a=>a==fs||ep.contains a))&&(dx.all (fun a=>a==fv||ex.contains a))))&&((dx.all (fun a=>a==fr||en.contains a))&&(a6 (a7 0x4c13594df48231a60e02079418878049e5433db56158441c5a25c545d5e3) wi jf dv dw))))&&((((([63,fz,ga,ft,fw,fs,fv,fp,fr,fq].all (fun r=>(fs::[63,fz,ga,ft,fw,fv,fp,fr,fq]).contains r))&&([63,fz,ga,ft,fw,fv,fp,fr,fq].all (fun r=>(fr::[63,fz,ga,ft,fw,fv,fp,fq]).contains r)))&&(([63,fz,ga,ft,fw,fv,fp,fq].all (fun r=>(63::[fz,ga,ft,fw,fv,fp,fq]).contains r))&&([fz,ga,ft,fw,fv,fp,fq].all (fun r=>(ga::[fz,ft,fw,fv,fp,fq]).contains r))))&&(([fz,ft,fw,fv,fp,fq].all (fun r=>(ft::[fz,fw,fv,fp,fq]).contains r))&&([fz,fw,fv,fp,fq].all (fun r=>(fz::[fw,fv,fp,fq]).contains r))))&&(([fw,fv,fp,fq].all (fun r=>(fp::[fw,fv,fq]).contains r))&&([fw,fv,fq].all (fun r=>(fv::[fw,fq]).contains r))))))&&(((((((([fw,fq].all (fun r=>(fq::[fw]).contains r))&&(Z.all (fun a=>a==fw||ee.contains a)))&&((a6 (a7 jb) mi pt dv dv)&&(a6 (a7 0x4c01c604c3527d865e5c12c714d4538d975f58228810e41489a72054354f85b1442ca4505d68dc7624455d18dd) 31146116928 vd er eo)))&&((a6 (a7 0x60048c6126c124754d0d33d985f68250e6943c36d57045907167455d1757) ji jm dv dv)&&(fg.all (fun a=>dv.contains a))))&&((a6 (a7 0x4c01c604c3526587de58128710d41371989f5c22c814e45475a8e054354f4455d1) ji iq ek eo)&&(a6 (a7 0x78048c79279884124754d0d33d96df80250e81481a6c36cf85585b88459089689c8c55d18d78dd) ko jm dv dv)))&&((((([4032,ga,ft,fw].all (fun r=>(ft::[4032,ga,fw]).contains r))&&([4032,ga,fw].all (fun r=>(4032::[ga,fw]).contains r)))&&((dv.all (fun a=>a==ga||fg.contains a))&&([ga,fw].all (fun r=>(ga::[fw]).contains r))))&&((a6 (a7 0x1434864c75085c958a54b48c4cd50e54f5905d15d575b8e1) jl ib dv dv)&&(g2 io 11 14 ee)))&&((g2 pm 11 14 ea)&&(a6 (a7 ml) 59992965175 ld eb eb))))&&(((((g2 ty 12 14 eb)&&(g2 rr 11 14 dx))&&((g2 ic 12 14 du)&&(g2 jk 11 14 dt)))&&((a6 (a7 0x8410d954d6df3d32478c215a5ce7604542c878079848c6c385b7448dc4501625d62ca5d1) lc jm Z Z)&&(a6 (a7 0x2c644c5d21408de758) 191406 qb Z Z)))&&((a6 (a7 jb) qd jp Z Z)&&(a6 (a7 jb) 48330365805 td Z Z))))&&(((((a6 (a7 0x6401c24c37c434568650980a38b74c5cf8d06d285679c) ia ia dw du)&&(a6 (a7 0x1cd14275a2ce8e05d444818c14375b44f8e15d52c92902d1) 57811619840 ia ed dw))&&((a6 (a7 0x1422c844e5d475a8e0) iz ia ed dw)&&(a6 (a7 0x6403424c37c41c56c64c73c854984a54b74c4cd44e5cf8d055169255481675a75b79c8e08e1) 31632773120 ia dy du)))&&((a6 (a7 0xc01021448467c78887898ca80b3cc40e4506d265371461575669775a75c8e08e2) iz ia ee du)&&([4032,ft,fw,fs,fp,fr,fq,fu].all (fun r=>(4032::[ft,fw,fs,fp,fr,fq,fu]).contains r))))&&(([ft,fw,fs,fp,fr,fq,fu].all (fun r=>(fq::[ft,fw,fs,fp,fr,fu]).contains r))&&([ft,fw,fs,fp,fr,fu].all (fun r=>(ft::[fw,fs,fp,fr,fu]).contains r))))))&&(((((((([fw,fs,fp,fr,fu].all (fun r=>(fw::[fs,fp,fr,fu]).contains r))&&([fs,fp,fr,fu].all (fun r=>(fs::[fp,fr,fu]).contains r)))&&(([fp,fr,fu].all (fun r=>(fp::[fr,fu]).contains r))&&([fr,fu].all (fun r=>(fr::[fu]).contains r))))&&(([ga,fs,fv,fp,fr].all (fun r=>(ga::[fs,fv,fp,fr]).contains r))&&(a6 (a7 jb) io ix Z Z)))&&((a6 (a7 0x4d910259a40e8a07142881405d844c8de7522c610371b40f8a159528959c) si ng ed dv)&&(a6 (a7 0x4c754958a4865cb508) os sq dz dz)))&&(((((a6 (a7 0x1407412c24438c45c58c670728840988a58b58c68d88e88f8105117526537146957d66576588da7db79c8a1) si ng dz du)&&(a6 (a7 0x1422c844e5d475a8e0) iz ia dv dv))&&((a6 (a7 0x4503cc1440c02e21df25e2a31a12207566536d2717615694) oz oz dy dv)&&(a6 (a7 0x70761369f6cd74158651e54c5c02222502c484e8c20d1) 869007411 kq ea ec)))&&((a6 (a7 0x48648c7984c74cd7d950850e81a1435c92cf4558db76114444a5d02d675c8e28dd) 37590141155 kt ec ec)&&([63,4032,ga,ft,fw,fs,fv,fr,fq,fu].all (fun r=>(63::[4032,ga,ft,fw,fs,fv,fr,fq,fu]).contains r))))&&(([4032,ga,ft,fw,fs,fv,fr,fq,fu].all (fun r=>(fv::[4032,ga,ft,fw,fs,fr,fq,fu]).contains r))&&([4032,ga,ft,fw,fs,fr,fq,fu].all (fun r=>(4032::[ga,ft,fw,fs,fr,fq,fu]).contains r)))))&&((((([ga,ft,fw,fs,fr,fq,fu].all (fun r=>(ga::[ft,fw,fs,fr,fq,fu]).contains r))&&([ft,fw,fs,fr,fq,fu].all (fun r=>(ft::[fw,fs,fr,fq,fu]).contains r)))&&(([fw,fs,fr,fq,fu].all (fun r=>(fw::[fs,fr,fq,fu]).contains r))&&([fs,fr,fq,fu].all (fun r=>(fs::[fr,fq,fu]).contains r))))&&(([fr,fq,fu].all (fun r=>(fr::[fq,fu]).contains r))&&([fq,fu].all (fun r=>(fq::[fu]).contains r))))&&((a6 (a7 0x8020668c51239881e64d10228870e59441a8a06cf710751) qy tp ex ez)&&(a6 (a7 0x68670960b6c874a6476cc74f69170e61064d51259551759408010308510271e6216e37606a265f75869b71d71a) qy uq fd fc))))&&(((((a6 (a7 ta) 234939278 vv eh eo)&&([fv,fp,fr,fq].all (fun r=>(fp::[fv,fr,fq]).contains r)))&&(([fv,fr,fq].all (fun r=>(fr::[fv,fq]).contains r))&&([fv,fq].all (fun r=>(fq::[fv]).contains r))))&&((a6 (a7 ta) gj gj ea dx)&&(a6 (a7 pf) sn qe Z Z)))&&((a6 (a7 py) jc qc ep en)&&([fs,fv,fp,fu].all (fun r=>(fs::[fv,fp,fu]).contains r))))))=true:=by decide +kernel
lemma k4:((((((([fv,fp,fu].all (fun r=>(fp::[fv,fu]).contains r))&&(([fv,fu].all (fun r=>(fv::[fu]).contains r))&&(dx.all (fun a=>a==fu||fo.contains a))))&&((a6 (a7 0xc01023c634740830938a44b6cc64d70e60f6907515525946d871a85e8a0) 973319866 ir ea dx)&&(a6 (a7 oc) sk ir dx dx)))&&(([63,4032,fz,ft].all (fun r=>(63::[4032,fz,ft]).contains r))&&([4032,fz,ft].all (fun r=>(fz::[4032,ft]).contains r))))&&(((([4032,ft].all (fun r=>(4032::[ft]).contains r))&&((a6 (a7 0x2401812021c32c42856c660768864974a70b54c48d50e4cf5d05914d255375c85e85f8e2) sk li Z Z)&&([63,4032,fz,ft,fv,fp,fr,fq,fu].all (fun r=>(fv::[63,4032,fz,ft,fp,fr,fq,fu]).contains r))))&&(([63,4032,fz,ft,fp,fr,fq,fu].all (fun r=>(fr::[63,4032,fz,ft,fp,fq,fu]).contains r))&&([63,4032,fz,ft,fp,fq,fu].all (fun r=>(fp::[63,4032,fz,ft,fq,fu]).contains r))))&&(([63,4032,fz,ft,fq,fu].all (fun r=>(fq::[63,4032,fz,ft,fu]).contains r))&&([63,4032,fz,ft,fu].all (fun r=>(4032::[63,fz,ft,fu]).contains r)))))&&(((([63,fz,ft,fu].all (fun r=>(fu::[63,fz,ft]).contains r))&&(([fz,ft].all (fun r=>(fz::[ft]).contains r))&&(a6 (a7 0x5410d96cd85f3d324758211a70e8a04142885c015874c8de4522c63c355b4445dc1508e27562ca) jt kp eg ei)))&&((a6 (a7 0x6006c16826437447052472ca48c54d50e4cf5d059185f8e2) ir li Z Z)&&([fs,fv,fp,fu].all (fun r=>(fp::[fs,fv,fu]).contains r))))&&((a6 (a7 mb) kf gr dw dx)&&(a6 (a7 0x4815d950d55f58730245a3e04081580de10614375b44f7615d57091448dc4507625d674a2dd) 664535079 lz eb ec))))&&((((([63,4032,fz,ga,ft,fs,fv,fp,fu].all (fun r=>(63::[4032,fz,ga,ft,fs,fv,fp,fu]).contains r))&&([4032,fz,ga,ft,fs,fv,fp,fu].all (fun r=>(fz::[4032,ga,ft,fs,fv,fp,fu]).contains r)))&&(([4032,ga,ft,fs,fv,fp,fu].all (fun r=>(ft::[4032,ga,fs,fv,fp,fu]).contains r))&&([4032,ga,fs,fv,fp,fu].all (fun r=>(ga::[4032,fs,fv,fp,fu]).contains r))))&&(([4032,fs,fv,fp,fu].all (fun r=>(fp::[4032,fs,fv,fu]).contains r))&&([4032,fs,fv,fu].all (fun r=>(4032::[fs,fv,fu]).contains r))))&&(([fs,fv,fu].all (fun r=>(fv::[fs,fu]).contains r))&&(a6 (a7 jb) 41886317031 gu Z Z))))=true:=by decide +kernel
lemma j1:((((((((d5 vw 8840 32770 255 0 0 4 Sd)&&(d5 715 649 66 255 0 0 4 Se))&&((d5 jm 24705 4422 nf 0 0 5 Sf)&&(d5 kn 2449473544 25904021522 nf 0 0 6 Ra)))&&((d5 kg 288358409 205783060 iy 32 35 8 Rb)&&(d5 uk 3539993216 25904022592 ik 32 32 7 Rc)))&&((d5 mz 8841 36930 nf 0 0 6 Rd)&&(d5 ul 2449474184 25904022546 iy 2080 2080 7 Re)))&&(((((d5 455 129 326 255 0 0 4 Rf)&&(d5 pg 16936 166148 nf 32 34 7 Kv))&&((d5 jn 16794121 wm ik 2080 2144 8 Gq)&&(d5 jn 16794121 wm ik 2080 2209 8 Gr)))&&((d5 nj 305684488 205619222 gm ip 0x208e3 9 Rg)&&(d5 rt 1358970889 30266200084 gz ip 0x228a0 9 Rh)))&&((d5 uf 2453168136 30270390294 gb 2080 2080 10 Ri)&&(d5 tx 3549978657 56443211798 fx ig 0x8649238e7 12 Rj))))&&(((((d5 tw 3549978785 56443215190 ox 32 32 13 Rk)&&(d5 kt 50340489 134254658 ik ij 0x8e3861 8 Rl))&&((d5 jr 52953097 134479874 sy 0 0 7 Rn)&&(d5 mz 8841 36930 nf 0 0 5 Rr)))&&((d5 qb 25225 37190 iy ij 0x861861 7 Jk)&&(d5 124830 25224 99606 ik 32 32 7 Jm)))&&((d5 kq 59244705 537135170 ik 32 33 7 Jp)&&(d5 nl vy wq gm il 0x218e49218a0 9 Gs))))&&(((((d5 nl vy wq gm ig 0x8e49218a0 9 Gt)&&(d5 28679 24577 4102 511 0 0 4 Jn))&&((d5 jw wf wl sy 0 0 7 Ky)&&(d5 jw wf wl sy 0 0 7 Kt)))&&((d5 sl 50332329 671090754 ik 32 35 8 Ke)&&(d5 tk 318791809 67179862 fy 2080 2146 8 Jo)))&&((d5 lw 61350569 vn gb 32 32 10 Jr)&&(d5 iz uz tu gz ip 0x228e2 9 Js))))=true:=by decide +kernel
lemma j2:((((((((d5 ts uz 60805323840 wr 32 32 10 Jt)&&(d5 qf 3221226121 25769804882 iy 0 0 8 Jw))&&((d5 se 285213225 671091792 iy ip 0x238e1 8 Jz)&&(d5 ku 50332297 134217794 sy 0 0 5 Kb)))&&((d5 kr 50332297 201326918 iy 32 32 6 Kc)&&(d5 qj 3221225601 17179870290 nf 0 0 4 Ki)))&&((d5 ou 8841 103506 ik 32 32 6 Kk)&&(d5 li wd wk fy ij 0x821862 8 Gm)))&&(((((d5 li wd wk fy ip 0x20862 8 Gn)&&(d5 ov 279970344 742395156 fy ij 0x8a28a2 9 Kl))&&((d5 tr 2461532840 65166904598 gq ig 0x8628a2964 11 Km)&&(d5 va 11551232 432448 ik 0 0 6 Ko)))&&((d5 uh 1362100233 30270554132 fy ig 0x8e2921862 9 Kp)&&(d5 uj 3540000777 25904123922 gm ii 0x219248a2 9 Kq)))&&((d5 od vz vp jo ig 0x8208e3924 9 Go)&&(d5 od vz vp jo ii 0x208e3924 9 Gp))))&&(((((d5 ue 3224895497 30069227542 jo 2080 2144 9 Kr)&&(d5 ld 3543662601 30270554134 gf gy 0x8618618628e49a69a3 11 Ks))&&((d5 rq 1073758720 47244810560 0x7ffffff 0 0 6 La)&&(d5 qc 25224 33030 nf 0 0 7 Lc)))&&((d5 qb 25225 37190 iy 32 32 8 Ld)&&(d5 tp 50356864 201363776 iy 0 0 8 Lr)))&&((d5 mg uw lp gb ij 0x860965 10 Gg)&&(d5 mg uw lp gb ip 0x20965 10 Gh))))&&(((((d5 mh uy ui gb ig 0x860965963 10 Fm)&&(d5 mh uy ui gb ii 0x20965963 10 Fn))&&((d5 128991 25225 103766 0x3fffffffffffff 2080 2144 8 Lw)&&(d5 nn 3221250697 30064874838 gn ig 0x8609638e5 10 Lx)))&&((d5 ua 2157469728 38654836742 ik 32 32 6 Ly)&&(d5 vc 314073768 742624534 fx 32 32 12 Lz)))&&((d5 wg 54026880 201625920 fy 32 32 9 Ma)&&(d5 tf 27263529 671352896 ik 0 0 7 Mb))))=true:=by decide +kernel
lemma o2:(((((((d5 vb 11010729 264258 vg 2080 2146 7 Mc)&&(d5 rz 11018921 432194 fy ij 0x8e2862 9 Md))&&(d5 lw 61350569 vn gb im 0x218e39248a69a28a2 11 Me))&&(d5 ve 329786025 675781714 fx 32 32 12 Mf))&&((((d5 tz 3540017185 56438755350 gb ij 0x8638e1 9 Mk)&&(d5 oh vx vq jo il 0x248a08e3922 9 Gi))&&(d5 oh vx vq jo ii 0x208e3922 9 Gj))&&(d5 kp 295698985 675548240 gm ip 0x238e3 9 Eu)))&&((((d5 vd 268436008 738200852 vg 32 32 8 Ml)&&(d5 ty 3549954209 56443014486 gq 32 32 12 Ms))&&(d5 ng 60293281 604244294 gm 2080 2082 8 Nh))&&(d5 vf 329777833 675548242 gb ig 0x8628a18e2 10 Ni)))&&((((d5 jk ux tv gf 32 32 10 Nj)&&(d5 oz 3551003264 tu gf 32 32 10 Nl))&&(d5 jk ux tv gf 32 32 10 Nn))&&((d5 uq 3221250688 12884939072 iy 32 32 8 Nv)&&(d5 vv 301998728 134317074 iy 32 34 8 Ny))))=true:=by decide +kernel
lemma b7:(((((((k6 gr nx mu fy)&&((k6 iu tm tq ik)&&(k6 je wc wj fy)))&&(k6 it sr sv gf))&&((k6 jp 61342377 vo gz)&&(k6 c8 lr nh gc)))&&((((k6 gl lh ks fy)&&((k6 ie rm lp mv)&&(k6 jh we vm mw)))&&((k6 gh my ly gm)&&(k6 iw ss sw gz)))&&((k6 gj kz la fy)&&(k6 ic pv pb gq))))&&((((k6 jj tn te gn)&&((k6 io s4 ry gb)&&(k6 ib rl qh fy)))&&(k6 jt 9986209 399686 gm))&&((k6 gi jy ju gg)&&(k6 gk kk js fx))))&&((((k6 ia pw pa gz)&&((k6 gv mj ln gx)&&(k6 ix rp rd gb)))&&((k6 gp lf kl fx)&&(k6 ir s8 sp fy)))&&((k6 gw ms mm gn)&&(k6 gu me lg gf))))=true:=by decide +kernel
lemma e9:((((((((((b6 gr 32 32 9 Rm)&&(b6 gr 32 33 9 Ro))&&(b6 gr 32 33 9 Rp))&&(b6 gr 32 32 9 Rq))&&((((b6 gr 2080 2147 9 Jl)&&(b6 iu ij 0x821863 8 Fs))&&(b6 iu ij 0x821863 8 Hg))&&(b6 iu ip 0x21863 8 Hy)))&&((((b6 iu ip 0x21863 8 Hz)&&(b6 je jd 0x21821863924921 9 Fx))&&(b6 je jd 0x228618e1924921 9 Hh))&&(b6 je il 0x21863924921 9 Hi)))&&((((b6 it oa ww 11 Fl)&&(b6 it mx vk 11 Hd))&&(b6 it oa wx 11 Hx))&&(b6 it im ph 11 Id)))&&(((((((b6 it im ph 11 Ie)&&(b6 jp 2080 2273 9 Jq))&&(b6 c8 il 0x26a289238e4 14 Ju))&&(b6 gl 32 33 9 Jv))&&((((b6 gl 32 32 9 Jx)&&(b6 gl 32 33 9 Jy))&&(b6 gl 32 32 9 Ka))&&(b6 gl ip uv 9 Kd)))&&((((b6 gl 32 32 9 Kf)&&(b6 gl 32 32 9 Kg))&&(b6 gl 32 32 9 Kh))&&(b6 gl ig 0x8648a38e3 9 Kj)))&&((((b6 c8 ii 0x22964924 14 Kn)&&(b6 ie 32 33 9 Ku))&&(b6 ie 32 33 9 Kw))&&(b6 ie 32 33 9 Kx))))&&(((((((b6 ie 32 33 9 Kz)&&(b6 ie ij 0x8a4922 9 Lb))&&(b6 jh mx vj 11 Ff))&&(b6 jh kh wu 11 Gz))&&((((b6 jh kh wt 11 Ha)&&(b6 gh 32 32 9 Le))&&(b6 gh 32 33 9 Lf))&&(b6 gh ke 0x8249248a28e3 9 Gb)))&&((((b6 gh il 0x249248a28e3 9 Gc)&&(b6 gh 32 32 9 Lg))&&(b6 gh 32 32 9 Lh))&&(b6 gh ii 0x249218a3 9 Li)))&&((((b6 iw 2080 2274 8 Lj)&&(b6 iw 32 33 8 Lk))&&(b6 iw ip 0x218a3 8 Ll))&&(b6 iw 32 33 8 Lm))))&&(((((((b6 iw ip 0x218a2 8 Ln)&&(b6 gj 32 33 9 Lo))&&(b6 gj ij 0x8e08a4 9 Lp))&&(b6 gj 32 33 9 Lq))&&((((b6 gj 32 32 9 Ls)&&(b6 gj ij 0x924924 9 Lt))&&(b6 gh ip 0x208a2 9 Lu))&&(b6 gh ij 0x8228a2 9 Lv)))&&((((b6 gh gy 0x9249248e38e3863862 9 Fj)&&(b6 gh ma 0x9248e38e3863862 9 Fk))&&(b6 ic ke 0x9e49629a78e2 12 Fd))&&(b6 ic jd 0x248658a29659e2 12 Gw)))&&((((b6 ic il 0x218678a29e2 12 Hs)&&(b6 ic ke 0x9618668a58a2 12 Ic))&&(b6 ic il 0x258628a78a2 12 Ih))&&(b6 ic kh wv 12 Ii))))=true:=by decide +kernel
lemma f0:((((((((((b6 jj gy pd 11 Fg)&&(b6 jj im 0x258628a48a4923921 11 Gy))&&(b6 jj gy pd 11 Hv))&&(b6 jj im 0x258628a48a4924921 11 Hw))&&((((b6 io gy pe 11 Fe)&&(b6 io gy pe 11 Gx))&&(b6 io gy 0x8618629269a69a4863 11 Ht))&&(b6 io im 0x218618a49a69a6863 11 Hu)))&&((((b6 ib 32 33 9 Mg)&&(b6 ib 32 32 9 Mh))&&(b6 ib 32 33 9 Mi))&&(b6 ib 2080 2148 9 Fv)))&&((((b6 ib 32 36 9 Fw)&&(b6 gr ij 0x823922 9 Mj))&&(b6 jt ii 0x218628a2 8 Ga))&&(b6 jt ii 0x218a18a2 8 Hl)))&&(((((((b6 jt ii ow 8 Hm)&&(b6 gi 32 31 11 Hb))&&(b6 gi ii 0x268a4963 11 Hc))&&(b6 gi 32 31 11 Gu))&&((((b6 gi jd 0x268619659628a2 11 Hq)&&(b6 gi 32 33 11 Ib))&&(b6 gi 32 33 11 In))&&(b6 gi 32 34 11 Io)))&&((((b6 gi 32 33 11 Ip)&&(b6 gi il 0x239a39a5963 11 It))&&(b6 gi ig 0x922925963 11 Ix))&&(b6 gi il s3 11 Iz)))&&((((b6 gi ke 0x8a49659638a3 11 Ja)&&(b6 gi 32 33 11 Iq))&&(b6 gi 32 34 11 Is))&&(b6 gi il s3 11 Iv))))&&(((((((b6 gi vi vh 11 Iw)&&(b6 gl ig 0x8218a28a2 8 Gf))&&(b6 gl ii ow 8 Hp))&&(b6 gl ii ow 8 Ia))&&((((b6 gl il 0x217e18a28a2 8 If)&&(b6 gl ii ow 8 Ig))&&(b6 gk 32 34 11 He))&&(b6 gk 32 33 11 Hf)))&&((((b6 gk 32 34 11 Gv)&&(b6 gk 32 34 11 Hr))&&(b6 gk 32 31 11 Ik))&&(b6 gk 32 33 11 Il)))&&((((b6 gr 32 33 9 Ex)&&(b6 gr ij 0x8228e2 9 Fy))&&(b6 gr ii 0x248228e2 9 Hj))&&(b6 gr ip 0x228e2 9 Hk))))&&(((((((b6 gk 32 33 11 Ij)&&(b6 gk 32 33 11 Im))&&(b6 gk 32 31 11 Ir))&&(b6 gk 32 33 11 Iu))&&((((b6 gk 32 31 11 Iy)&&(b6 gk ij 0x9248a3 11 Jb))&&(b6 gk gy 0x9a59639659659628e3 11 Jc))&&(b6 ia 32 32 9 Mm)))&&((((b6 ia ip 0x238a2 9 Mn)&&(b6 ia 2080 2210 9 Mo))&&(b6 ia 32 33 9 Mp))&&(b6 ia 2080 2210 9 Mq)))&&((((b6 c8 ke 0x9258a2924924 14 Mr)&&(b6 jp ij 0x8228a2 8 Gk))&&(b6 jp ip 0x228a2 8 Gl))&&(b6 ia 2080 2146 8 Mt))))=true:=by decide +kernel
lemma f1:((((((((b6 gv 2080 2145 10 Mu)&&((b6 gv 2080 2147 10 Mv)&&(b6 gv 2080 2147 10 Mw)))&&((((b6 gv 2080 2275 10 Mx)&&(b6 gv 32 33 10 My))&&(b6 gv 32 35 10 Mz))&&(b6 gv 2080 2339 10 Na)))&&((((b6 gv ig 0x864924924 10 Gd)&&(b6 gv ii 0x24924924 10 Ge))&&(b6 ix 2080 2080 10 Nb))&&(b6 ix 32 32 10 Nc)))&&((((b6 ix 2080 2144 10 Nd)&&(b6 ix 2080 2144 10 Nf))&&(b6 ix ig 0x8e0920922 10 Ft))&&(b6 ix ii 0x20921922 10 Fu)))&&(((((((b6 gp ig 0x8668a28a2 11 Ng)&&(b6 gp 2080 2080 11 Nk))&&(b6 gp 2080 2082 11 Nm))&&(b6 gp 2080 2081 11 No))&&((((b6 gp ij 0x9228a2 11 Np)&&(b6 gp 32 34 11 Nq))&&(b6 gp 32 33 11 Nr))&&(b6 gp 32 33 11 Ns)))&&((((b6 gp 32 34 11 Nt)&&(b6 gp ma 0x7e29659638a28a2 11 Fo))&&(b6 gp jd 0x229659638a28a2 11 Fp))&&(b6 gj 32 32 9 Nu)))&&((((b6 gj 32 32 9 Nw)&&(b6 gj 32 33 9 Nx))&&(b6 gj 32 32 9 Nz))&&(b6 gj ip uv 9 Oa))))&&(((((b6 ir 2080 2274 9 Ob)&&((b6 ir 2080 2274 9 Oc)&&(b6 ir 32 33 9 Od)))&&((((b6 ir 32 33 9 Oe)&&(b6 ir ip uv 9 Of))&&(b6 gw 2080 2080 10 Og))&&(b6 gw 2080 2080 10 Oh)))&&((((b6 gw 2080 2145 10 Oi)&&(b6 gw 32 32 10 Oj))&&(b6 gw 32 32 10 Ok))&&(b6 gw 32 32 10 Ol)))&&((((b6 gw 32 32 10 Om)&&(b6 gw 32 32 10 On))&&(b6 gj ij 0x8228a3 8 Fz))&&(b6 gj ij 0x7e28a3 8 Hn))))&&(((((((b6 gj ip 0x228a3 8 Ho)&&(b6 gw 32 33 10 Oo))&&(b6 gw gy 0x8619249649249248a2 10 Op))&&(b6 gu ij 0x8a1823 10 Fq))&&((((b6 gu ip 0x21823 10 Fr)&&(b6 gu 2080 2080 10 Es))&&(b6 gu 2080 2145 10 Et))&&(b6 gu 32 32 10 Ev)))&&((((b6 gu jd 0x23861862924924 10 Ew)&&(b6 gu 32 32 10 Ey))&&(b6 gu 32 33 10 Ez))&&(b6 gu 32 32 10 Fa)))&&((((b6 gu 32 32 10 Fb)&&(b6 gu im 0x248e28e4924924862 10 Fh))&&(b6 gu ma 0x8a4924924924862 10 Fi))&&(b6 c8 iv qn 14 Fc))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a5 vw 8840 32770 255 0 0 4 [] Sd dt)&&(a5 715 649 66 255 0 0 4 [] Se dt))&&(a5 jm 24705 4422 nf 0 0 5 [] Sf Z))&&(a5 kn 2449473544 25904021522 nf 0 0 6 [] Ra dy))&&((((a5 kg 288358409 205783060 iy 32 35 8 [] Rb ef)&&(a5 uk 3539993216 25904022592 ik 32 32 7 [] Rc dy))&&(a5 mz 8841 36930 nf 0 0 6 [] Rd dt))&&(a5 ul 2449474184 25904022546 iy 2080 2080 7 [] Re dy)))&&((((a5 455 129 326 255 0 0 4 [] Rf ec)&&(a5 pg 16936 166148 nf 32 34 7 [] Kv eh))&&(a5 jn 16794121 wm ik 2080 2144 8 [] Gq eh))&&(a5 uf 2453168136 30270390294 gb 2080 2080 10 [] Ri dy)))&&((((a5 tw 3549978785 56443215190 ox 32 32 13 [] Rk fb)&&(a5 kt 50340489 134254658 ik ij 0x8e3861 8 [] Rl dt))&&(a5 gr nx mu fy 32 32 9 [] Rm fa))&&(a5 jr 52953097 134479874 sy 0 0 7 [] Rn et)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 gr nx mu fy 32 33 9 [fr] Ro ez)&&(a5 gr nx mu fy 32 33 9 [fv,fr] Rp ek))&&(a5 gr nx mu fy 32 32 9 [fs,fv,fr] Rq fe))&&(a5 mz 8841 36930 nf 0 0 5 [] Rr Z))&&((((a5 qb 25225 37190 iy ij 0x861861 7 [] Jk Z)&&(a5 124830 25224 99606 ik 32 32 7 [] Jm dx))&&(a5 kq 59244705 537135170 ik 32 33 7 [] Jp du))&&(a5 nl vy wq gm il 0x218e49218a0 9 [] Gs ef)))&&((((a5 nl vy wq gm ig 0x8e49218a0 9 [fq] Gt dt)&&(a5 28679 24577 4102 511 0 0 4 [] Jn dv))&&(a5 jw wf wl sy 0 0 7 [] Ky el))&&(a5 iu tm tq ik ij 0x821863 8 [] Fs el)))&&((((a5 jw wf wl sy 0 0 7 [] Kt ef)&&(a5 iu tm tq ik ij 0x821863 8 [fp] Hg ef))&&(a5 iu tm tq ik ip 0x21863 8 [fp,fq] Hy ev))&&(a5 iu tm tq ik ip 0x21863 8 [fp,fr,fq] Hz dt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 je wc wj fy jd 0x21821863924921 9 [] Fx ef)&&(a5 je wc wj fy jd 0x228618e1924921 9 [fq] Hh el))&&(a5 it sr sv gf mx vk 11 [fz] Hd et))&&(a5 it sr sv gf oa wx 11 [fz,ga] Hx ev))&&((((a5 it sr sv gf im ph 11 [63,fz,ga] Id fa)&&(a5 tk 318791809 67179862 fy 2080 2146 8 [] Jo dt))&&(a5 lw 61350569 vn gb 32 32 10 [] Jr ei))&&(a5 ts uz 60805323840 wr 32 32 10 [] Jt ei)))&&((((a5 gl lh ks fy 32 33 9 [] Jv ev)&&(a5 gl lh ks fy 32 32 9 [fr] Jx el))&&(a5 gl lh ks fy 32 33 9 [fp,fr] Jy ej))&&(a5 se 285213225 671091792 iy ip 0x238e1 8 [] Jz ef)))&&((((a5 gl lh ks fy 32 32 9 [fs,fp,fr] Ka ff)&&(a5 ku 50332297 134217794 sy 0 0 5 [] Kb Z))&&(a5 kr 50332297 201326918 iy 32 32 6 [] Kc Z))&&(a5 gl lh ks fy 32 32 9 [] Kf eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 gl lh ks fy 32 32 9 [ga,ft] Kg eg)&&(a5 gl lh ks fy 32 32 9 [4032,ga,ft] Kh el))&&(a5 qj 3221225601 17179870290 nf 0 0 4 [] Ki Z))&&(a5 ou 8841 103506 ik 32 32 6 [] Kk Z))&&((((a5 li wd wk fy ij 0x821862 8 [] Gm dz)&&(a5 li wd wk fy ip 0x20862 8 [fq] Gn Z))&&(a5 ov 279970344 742395156 fy ij 0x8a28a2 9 [] Kl dz))&&(a5 va 11551232 432448 ik 0 0 6 [] Ko eb)))&&((((a5 uh 1362100233 30270554132 fy ig 0x8e2921862 9 [] Kp eb)&&(a5 od vz vp jo ig 0x8208e3924 9 [] Go ef))&&(a5 od vz vp jo ii 0x208e3924 9 [fq] Gp dt))&&(a5 ie rm lp mv 32 33 9 [] Ku es)))&&((((a5 ie rm lp mv 32 33 9 [fq] Kw ey)&&(a5 ie rm lp mv 32 33 9 [fr,fq] Kx em))&&(a5 ie rm lp mv 32 33 9 [fs,fr,fq] Kz eg))&&(a5 rq 1073758720 47244810560 0x7ffffff 0 0 6 [] La du)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 qc 25224 33030 nf 0 0 7 [] Lc en)&&(a5 qb 25225 37190 iy 32 32 8 [] Ld en))&&(a5 gh my ly gm 32 32 9 [] Le ep))&&(a5 gh my ly gm 32 33 9 [fz] Lf ek))&&((((a5 gh my ly gm ke 0x8249248a28e3 9 [fz,ft] Gb ej)&&(a5 gh my ly gm 32 32 9 [] Lg dw))&&(a5 gh my ly gm 32 32 9 [] Lh ec))&&(a5 iw ss sw gz 2080 2274 8 [] Lj dt)))&&((((a5 iw ss sw gz 32 33 8 [63] Lk dx)&&(a5 iw ss sw gz ip 0x218a3 8 [63,fz] Ll du))&&(a5 iw ss sw gz ip 0x218a2 8 [63,4032,fz,ft] Ln Z))&&(a5 gj kz la fy 32 33 9 [] Lo es)))&&((((a5 gj kz la fy 32 33 9 [fr,fq] Lq eg)&&(a5 gj kz la fy 32 32 9 [fp,fr,fq] Ls eu))&&(a5 mg uw lp gb ij 0x860965 10 [] Gg eu))&&(a5 mg uw lp gb ip 0x20965 10 [fv] Gh du)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 mh uy ui gb ig 0x860965963 10 [] Fm ew)&&(a5 mh uy ui gb ii 0x20965963 10 [fq] Fn ee))&&(a5 gh my ly gm ip 0x208a2 9 [] Lu dx))&&(a5 gh my ly gm ij 0x8228a2 9 [] Lv dt))&&((((a5 128991 25225 103766 0x3fffffffffffff 2080 2144 8 [] Lw du)&&(a5 ic pv pb gq il 0x258628a78a2 12 [fs,fv,fp,fq] Ih ey))&&(a5 ua 2157469728 38654836742 ik 32 32 6 [] Ly Z))&&(a5 jj tn te gn im 0x258628a48a4923921 11 [63] Gy eo)))&&((((a5 vc 314073768 742624534 fx 32 32 12 [] Lz dz)&&(a5 io s4 ry gb gy pe 11 [fr] Gx er))&&(a5 vb 11010729 264258 vg 2080 2146 7 [] Mc dt))&&(a5 ve 329786025 675781714 fx 32 32 12 [] Mf ec)))&&((((a5 ib rl qh fy 32 33 9 [] Mg er)&&(a5 ib rl qh fy 32 32 9 [fw] Mh em))&&(a5 ib rl qh fy 32 33 9 [4032,fw] Mi ej))&&(a5 ib rl qh fy 2080 2148 9 [63,4032,fw] Fv ek)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 gr nx mu fy ij 0x823922 9 [] Mj dt)&&(a5 jt 9986209 399686 gm ii 0x218628a2 8 [] Ga ed))&&(a5 jt 9986209 399686 gm ii 0x218a18a2 8 [fu] Hl dv))&&(a5 gi jy ju gg 32 31 11 [] Hb fd))&&((((a5 gi jy ju gg 32 31 11 [fz] Gu dz)&&(a5 oh vx vq jo il 0x248a08e3922 9 [] Gi ej))&&(a5 oh vx vq jo ii 0x208e3922 9 [fs] Gj dt))&&(a5 gi jy ju gg 32 33 11 [fz,fr,fq] Ib dw)))&&((((a5 gi jy ju gg 32 33 11 [fz,fp,fr,fq] In ej)&&(a5 gi jy ju gg 32 34 11 [63,fz,fp,fr,fq] Io dv))&&(a5 gi jy ju gg 32 33 11 [fz,fs,fp,fr,fq] Ip ei))&&(a5 gi jy ju gg il 0x239a39a5963 11 [4032,fz,fs,fp,fr,fq] It fk)))&&((((a5 gi jy ju gg ig 0x922925963 11 [63,4032,fz,fs,fp,fr,fq] Ix fm)&&(a5 gi jy ju gg 32 33 11 [fz,fs,fp,fr,fq,fu] Iq dt))&&(a5 gi jy ju gg 32 34 11 [63,fz,fs,fp,fr,fq,fu] Is ea))&&(a5 gl lh ks fy ig 0x8218a28a2 8 [] Gf dw)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 gl lh ks fy ii ow 8 [fp] Hp dt)&&(a5 gl lh ks fy ii ow 8 [63,fp] Ia ea))&&(a5 gl lh ks fy il 0x217e18a28a2 8 [63,ft,fp] If eb))&&(a5 gl lh ks fy ii ow 8 [63,ga,ft,fp] Ig Z))&&((((a5 gk kk js fx 32 34 11 [] He ew)&&(a5 gk kk js fx 32 33 11 [fq] Hf ee))&&(a5 gk kk js fx 32 34 11 [fw] Gv dz))&&(a5 gk kk js fx 32 34 11 [fw,fq] Hr ec)))&&((((a5 gk kk js fx 32 31 11 [fw,fv,fq] Ik fh)&&(a5 gk kk js fx 32 33 11 [ga,fw,fv,fq] Il dw))&&(a5 gr nx mu fy 32 33 9 [fr] Ex eh))&&(a5 gr nx mu fy ij 0x8228e2 9 [fp,fr] Fy ex)))&&((((a5 gr nx mu fy ii 0x248228e2 9 [fv,fp,fr] Hj ep)&&(a5 gk kk js fx 32 33 11 [fw,fv,fp,fq] Ij dx))&&(a5 gk kk js fx 32 33 11 [fz,fw,fv,fp,fq] Im ea))&&(a5 gk kk js fx 32 31 11 [fz,ft,fw,fv,fp,fq] Ir eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 gk kk js fx 32 33 11 [fz,ga,ft,fw,fv,fp,fq] Iu dt)&&(a5 gk kk js fx 32 31 11 [63,fz,ga,ft,fw,fv,fp,fq] Iy dy))&&(a5 gk kk js fx ij 0x9248a3 11 [63,fz,ga,ft,fw,fv,fp,fr,fq] Jb dv))&&(a5 vd 268436008 738200852 vg 32 32 8 [] Ml eo))&&((((a5 ia pw pa gz 32 32 9 [] Mm er)&&(a5 ia pw pa gz ip 0x238a2 9 [fw] Mn fg))&&(a5 ia pw pa gz 2080 2210 9 [ga,fw] Mo em))&&(a5 ia pw pa gz 32 33 9 [4032,ga,fw] Mp ek)))&&((((a5 ty 3549954209 56443014486 gq 32 32 12 [] Ms eb)&&(a5 jp 61342377 vo gz ij 0x8228a2 8 [] Gk du))&&(a5 ia pw pa gz 2080 2146 8 [] Mt du))&&(a5 gv mj ln gx 2080 2145 10 [] Mu ed)))&&((((a5 gv mj ln gx 2080 2147 10 [fu] Mv dy)&&(a5 gv mj ln gx 2080 2147 10 [fr,fu] Mw dw))&&(a5 gv mj ln gx 2080 2275 10 [fp,fr,fu] Mx dv))&&(a5 gv mj ln gx 32 33 10 [fs,fp,fr,fu] My ee)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 gv mj ln gx 32 35 10 [fw,fs,fp,fr,fu] Mz ea)&&(a5 gv mj ln gx 2080 2339 10 [ft,fw,fs,fp,fr,fu] Na dz))&&(a5 gv mj ln gx ig 0x864924924 10 [ft,fw,fs,fp,fr,fq,fu] Gd du))&&(a5 ix rp rd gb 2080 2080 10 [] Nb dy))&&((((a5 ix rp rd gb 32 32 10 [fr] Nc dw)&&(a5 ix rp rd gb 2080 2144 10 [fp,fr] Nd ec))&&(a5 ix rp rd gb 2080 2144 10 [fv,fp,fr] Nf dv))&&(a5 ix rp rd gb ig 0x8e0920922 10 [fs,fv,fp,fr] Ft eb)))&&((((a5 ix rp rd gb ii 0x20921922 10 [ga,fs,fv,fp,fr] Fu Z)&&(a5 gp lf kl fx ig 0x8668a28a2 11 [] Ng ed))&&(a5 ng 60293281 604244294 gm 2080 2082 8 [] Nh du))&&(a5 jk ux tv gf 32 32 10 [] Nj dz)))&&((((a5 gp lf kl fx 2080 2080 11 [fu] Nk dz)&&(a5 oz 3551003264 tu gf 32 32 10 [] Nl dv))&&(a5 gp lf kl fx 2080 2082 11 [fq,fu] Nm dy))&&(a5 jk ux tv gf 32 32 10 [] Nn dv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o8:(((((((a5 gp lf kl fx 2080 2081 11 [fr,fq,fu] No dv)&&(a5 gp lf kl fx 32 34 11 [fw,fs,fr,fq,fu] Nq ea))&&(a5 gp lf kl fx 32 33 11 [ft,fw,fs,fr,fq,fu] Nr eb))&&(a5 gp lf kl fx 32 33 11 [ga,ft,fw,fs,fr,fq,fu] Ns du))&&((((a5 gp lf kl fx 32 34 11 [4032,ga,ft,fw,fs,fr,fq,fu] Nt ec)&&(a5 gp lf kl fx ma 0x7e29659638a28a2 11 [4032,ga,ft,fw,fs,fv,fr,fq,fu] Fo dt))&&(a5 gj kz la fy 32 32 9 [] Nu ex))&&(a5 uq 3221250688 12884939072 iy 32 32 8 [] Nv fc)))&&((((a5 gj kz la fy 32 32 9 [fv] Nw fd)&&(a5 gj kz la fy 32 33 9 [fv,fq] Nx en))&&(a5 gj kz la fy 32 32 9 [fv,fr,fq] Nz eh))&&(a5 ir s8 sp fy 2080 2274 9 [fu] Oc ex)))&&((((a5 ir s8 sp fy 32 33 9 [fv,fu] Od eh)&&(a5 ir s8 sp fy 32 33 9 [fv,fp,fu] Oe ep))&&(a5 gw ms mm gn 2080 2080 10 [] Og ea))&&(a5 gw ms mm gn 2080 2080 10 [ft] Oh dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o9:(((((((a5 gw ms mm gn 2080 2145 10 [fz,ft] Oi dt)&&(a5 gw ms mm gn 32 32 10 [63,fz,ft] Oj ed))&&(a5 gw ms mm gn 32 32 10 [63,fz,ft,fu] Ok du))&&(a5 gw ms mm gn 32 32 10 [63,4032,fz,ft,fu] Ol dz))&&((((a5 gw ms mm gn 32 32 10 [63,4032,fz,ft,fq,fu] Om dw)&&(a5 gw ms mm gn 32 32 10 [63,4032,fz,ft,fp,fq,fu] On dy))&&(a5 gj kz la fy ij 0x8228a3 8 [4032,ft] Fz dx))&&(a5 gj kz la fy ij 0x7e28a3 8 [4032,fz,ft] Hn dt)))&&((((a5 gj kz la fy ip 0x228a3 8 [63,4032,fz,ft] Ho Z)&&(a5 gu me lg gf ip 0x21823 10 [4032] Fr ed))&&(a5 gu me lg gf 2080 2080 10 [fu] Es dv))&&(a5 gu me lg gf 2080 2145 10 [fs,fu] Et ec)))&&((((a5 gu me lg gf 32 32 10 [fs,fv,fu] Ev eg)&&(a5 gu me lg gf 32 32 10 [4032,fs,fv,fu] Ey dw))&&(a5 gu me lg gf 32 33 10 [4032,fs,fv,fp,fu] Ez eb))&&(a5 gu me lg gf 32 32 10 [4032,ga,fs,fv,fp,fu] Fa ea)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Oq:((a5 gu me lg gf 32 32 10 [4032,ga,ft,fs,fv,fp,fu] Fb dx)&&(a5 gu me lg gf im 0x248e28e4924924862 10 [4032,fz,ga,ft,fs,fv,fp,fu] Fh dt))=true:=by decide +kernel
lemma s0:V vw dt 4:=e6 (N (F (F j1))) a3 (F (F p0))
lemma s1:V ud ed 4:=a8 (N (F (F (F a9)))) s0
lemma C1:V 715 dt 4:=e6 (O (F (F j1))) a3 (I (F p0))
lemma E3:V oi dt 4:=a8 (O (F (F (F a9)))) C1
lemma q2:d4 jm 5:=x8 (N (I (F j1))) a3 (H (F p0))
lemma Q1:d4 kn 5:=d9 (a8 (N (I (F (F a9)))) (c5 q2))
lemma J7:d4 kc 5:=d9 (a8 (O (I (F (F a9)))) (c5 Q1))
lemma w6:d4 jv 5:=d9 (a8 (N (H (F (F a9)))) (c5 J7))
lemma Rs:V kn dy 6:=e6 (O (I (F j1))) a3 (E (F p0))
lemma z5:V jm dt 6:=a8 (O (H (F (F a9)))) Rs
lemma v7:V jq dt 4:=a8 (N (E (F (F a9)))) E3
lemma Co:V kg ef 8:=e6 (N (H (F j1))) (G (Y (O (E (F (F a9)))) v7) a3) (F (I p0))
lemma Rt:V ub fb 8:=a8 (N (F (I (F a9)))) Co
lemma vN:V nm fb 8:=a8 (O (F (I (F a9)))) Rt
lemma x6:V ja du 6:=a8 (N (I (I (F a9)))) z5
lemma Ru:V ja dy 6:=a8 (O (I (I (F a9)))) x6
lemma vO:V uk dy 7:=e6 (O (H (F j1))) (G Ru a3) (I (I p0))
lemma vQ:V 55629840384 ed 7:=a8 (N (H (I (F a9)))) vO
lemma E0:V mz dt 6:=e6 (N (E (F j1))) a3 (H (I p0))
lemma E1:V jc dv 6:=a8 (O (H (I (F a9)))) E0
lemma Cp:V lj dy 6:=a8 (N (E (I (F a9)))) E1
lemma vR:V ul dy 7:=e6 (O (E (F j1))) (G Cp (G Rs a3)) (E (I p0))
lemma vS:V 54539059250 ed 7:=a8 (O (E (I (F a9)))) vR
lemma w7:d4 jz 5:=d9 (a8 (N (F (H (F a9)))) (c5 q2))
lemma w8:d4 jx 5:=d9 (a8 (O (F (H (F a9)))) (c5 Q1))
lemma Rv:V mf ec 4:=a8 (N (I (H (F a9)))) C1
lemma X7:V qc dx 6:=a8 (O (I (H (F a9)))) E0
lemma Cq:V 455 ec 4:=e6 (N (F (I j1))) a3 (F (H p0))
lemma E2:V 455 dv 4:=a8 (N (H (H (F a9)))) Cq
lemma Rw:V 20805 dt 4:=a8 (O (H (H (F a9)))) E2
lemma C0:V jf dw 6:=a8 (N (E (H (F a9)))) z5
lemma J1:V jf dx 6:=a8 (O (E (H (F a9)))) C0
lemma H0:V oe du 4:=a8 (N (F (E (F a9)))) E2
lemma Pq:V 149796 dx 4:=a8 (O (F (E (F a9)))) H0
lemma Pr:V pg eh 7:=e6 (O (F (I j1))) (G (Y (N (I (E (F a9)))) Pq) a3) (I (H p0))
lemma H3:V iq eo 7:=a8 (O (I (E (F a9)))) Pr
lemma Je:V jf eh 7:=a8 (N (H (E (F a9)))) H3
lemma v9:V jm dv 6:=a8 (O (H (E (F a9)))) z5
lemma V9:V ni dw 6:=a8 (N (E (E (F a9)))) v9
lemma dE:U jn eh 8 []:=b5 (N (I (I j1))) (G Je (G (Y (O (E (E (F a9)))) V9) a3)) (H (H p0))
lemma r3:d4 ni 5:=d9 (a8 (N (F (F (I a9)))) (c5 q2))
lemma Ye:a5 jn 16794121 wm ik 2080 2209 8 [fp] Gr dx=true:=by decide +kernel
lemma dF:U jn dx 8 [fp]:=b5 (O (I (I j1))) (G J1 (G (X 4091 r3) a3)) Ye
lemma dG:U jn dx 8 []:=c4 fp (O (F (F (I a9)))) dE (c0 (N (I (F (I a9)))) dF)
lemma P8:V jn dx 8:=i1 dG
lemma J2:V pn dw 8:=a8 (O (I (F (I a9)))) P8
lemma X8:V sf dw 8:=a8 (N (H (F (I a9)))) J2
lemma vT:V mr ea 8:=a8 (O (H (F (I a9)))) X8
lemma X9:V uu dt 4:=a8 (N (E (F (I a9)))) C1
set_option maxHeartbeats 0 in
lemma vK:a5 nj 305684488 205619222 gm ip 0x208e3 9 [] Rg ea=true:=by decide +kernel
lemma vU:V nj ea 9:=e6 (N (H (I j1))) (G (X 4079 w7) (G (X 4079 w8) (G vT a3))) vK
lemma J3:V nj dy 9:=a8 (O (E (F (I a9)))) vU
lemma Cr:V lq dw 6:=a8 (N (F (I (I a9)))) C0
lemma Rx:V ur dw 6:=a8 (O (F (I (I a9)))) C0
lemma Cs:V th dw 4:=a8 (N (I (I (I a9)))) E2
set_option maxHeartbeats 0 in
lemma vL:a5 rt 1358970889 30266200084 gz ip 0x228a0 9 [] Rh dw=true:=by decide +kernel
lemma Ry:V rt dw 9:=e6 (O (H (I j1))) (G J2 (G Cr (G Rx a3))) vL
lemma Rz:V ug dy 9:=a8 (O (I (I (I a9)))) Ry
lemma vV:V uf dy 10:=e6 (N (E (I j1))) (G J3 (G Rz a3)) (E (H p0))
lemma vW:V 58902405174 ed 10:=a8 (N (H (I (I a9)))) vV
set_option maxHeartbeats 0 in
lemma vM:a5 tx 3549978657 56443211798 fx ig 0x8649238e7 12 [] Rj fb=true:=by decide +kernel
lemma vX:V tx fb 12:=e6 (O (E (I j1))) (G (Y (O (H (I (I a9)))) s1) (G vN (G Rt (G (Y (O (H (I (I a9)))) vQ) (G (Y (O (H (I (I a9)))) vS) (G (Y (O (H (I (I a9)))) vW) a3)))))) vM
lemma vY:V tw fb 13:=e6 (N (F (H j1))) (G vX a3) (F (E p0))
lemma vZ:U c8 fb 14 fb:=g7 g4 g8 (N (E (I (I a9)))) vY
lemma Sa:V wo dt 6:=a8 (O (E (I (I a9)))) E0
lemma J4:V kt dt 8:=e6 (O (F (H j1))) (G Sa (G E0 (G s0 (G C1 a3)))) (I (E p0))
lemma J5:V os dy 8:=a8 (N (F (H (I a9)))) J4
lemma wA:V lx fa 8:=a8 (O (F (H (I a9)))) Co
lemma wB:U gr fa 9 []:=b5 (b8 (F (F b7)) (F (F (F e9)))) (G wA a3) (H (E p0))
lemma J6:V jr et 7:=e6 (N (I (H j1))) a3 (E (E p0))
lemma wC:V jr ez 7:=a8 (N (I (H (I a9)))) J6
lemma wD:U gr ez 9 [fr]:=b5 (b8 (F (F b7)) (I (F (F e9)))) (G wC a3) (F (F p3))
lemma wE:V jr ek 7:=a8 (O (I (H (I a9)))) J6
lemma wF:U gr ek 9 [fv,fr]:=b5 (b8 (F (F b7)) (H (F (F e9)))) (G wE a3) (I (F p3))
lemma wG:V lk fe 8:=a8 (N (H (H (I a9)))) Co
lemma wH:U gr fe 9 [fs,fv,fr]:=b5 (b8 (F (F b7)) (E (F (F e9)))) (G wG a3) (H (F p3))
lemma x7:d4 mz 5:=x8 (O (I (H j1))) a3 (E (F p3))
lemma Sb:d4 jc 5:=d9 (a8 (O (H (H (I a9)))) (c5 x7))
lemma r5:d4 ll 5:=d9 (a8 (N (E (H (I a9)))) (c5 Sb))
lemma Be:d4 qc 5:=d9 (a8 (O (E (H (I a9)))) (c5 x7))
lemma y7:d4 qb 7:=x8 (N (H (H j1))) (G x7 (G q2 (G Be (G r3 a3)))) (F (I p3))
lemma Bf:d4 nm 7:=d9 (a8 (N (F (E (I a9)))) (c5 y7))
lemma M9:d4 qw 7:=d9 (a8 (O (F (E (I a9)))) (c5 Bf))
lemma U3:d4 lk 7:=d9 (a8 (N (I (E (I a9)))) (c5 M9))
set_option maxHeartbeats 0 in
lemma hW:a5 gr nx mu fy 2080 2147 9 [fs,fv,fp,fr] Jl ea=true:=by decide +kernel
lemma jL:U gr ea 9 [fs,fv,fp,fr]:=b5 (b8 (F (F b7)) (F (I (F e9)))) (G (X 4079 r5) (G (X 4079 U3) a3)) hW
lemma jM:U gr ea 9 [fs,fv,fr]:=c4 fp (O (I (E (I a9)))) wH (c0 (N (H (E (I a9)))) jL)
lemma jN:U gr ea 9 [fv,fr]:=c4 fs (O (H (E (I a9)))) wF (c0 (N (E (E (I a9)))) jM)
lemma jO:U gr ea 9 [fr]:=c4 fv (O (E (E (I a9)))) wD (c0 (N (F (F (H a9)))) jN)
lemma jP:U gr ea 9 []:=c4 fr (O (F (F (H a9)))) wB (c0 (N (I (F (H a9)))) jO)
lemma Bg:V gr ea 9:=i1 jP
lemma Os:V kf ea 9:=a8 (O (I (F (H a9)))) Bg
lemma Bh:V kf ed 9:=a8 (N (H (F (H a9)))) Os
lemma D0:V gr dy 9:=a8 (O (H (F (H a9)))) Bh
lemma y8:d4 oq 5:=d9 (a8 (N (E (F (H a9)))) (c5 q2))
lemma D1:d4 s9 5:=d9 (a8 (O (E (F (H a9)))) (c5 x7))
lemma G2:V iu dy 8:=a8 (N (F (I (H a9)))) J2
lemma D2:V mf dv 4:=a8 (O (F (I (H a9)))) Rv
lemma Ot:V wp ec 4:=a8 (N (I (I (H a9)))) D2
lemma N0:V re dv 4:=a8 (O (I (I (H a9)))) s0
lemma N1:V jq dy 4:=a8 (N (H (I (H a9)))) s0
lemma N2:V tj dy 6:=a8 (O (H (I (H a9)))) E1
lemma B4:V jx dt 6:=a8 (N (E (I (H a9)))) z5
lemma Ou:V 124830 dx 7:=e6 (O (H (H j1))) (G X7 a3) (I (I p3))
lemma jQ:V qi dx 7:=a8 (O (E (I (H a9)))) Ou
lemma Ov:V 14110773 dt 7:=a8 (N (F (H (H a9)))) jQ
lemma N3:V ou dt 7:=a8 (O (F (H (H a9)))) Ov
lemma v8:V ot dt 4:=a8 (N (I (H (H a9)))) Rw
lemma G8:d4 lj 5:=d9 (a8 (O (I (H (H a9)))) (c5 Sb))
lemma x3:d4 oy 5:=d9 (a8 (N (H (H (H a9)))) (c5 x7))
lemma G6:V kq du 7:=e6 (N (E (H j1))) (G (X 4093 x3) a3) (H (I p3))
lemma Bj:V mt dw 7:=a8 (O (H (H (H a9)))) G6
lemma U5:V sq dz 7:=a8 (N (E (H (H a9)))) Bj
lemma dH:U nl ef 9 []:=b5 (O (E (H j1))) (G (Y (O (E (F (F a9)))) J4) (G (Y (O (E (F (F a9)))) B4) (G (Y (O (E (F (F a9)))) N3) (G (Y (O (E (F (F a9)))) v7) (G (Y (O (E (F (F a9)))) v8) (G (X 3070 G8) (G (Y (O (E (H (H a9)))) U5) a3))))))) (E (I p3))
lemma dI:U nl dt 9 [fq]:=b5 (N (F (E j1))) (G J4 (G B4 (G N3 (G v7 (G v8 (G (X 4094 G8) a3)))))) (F (H p3))
lemma dJ:U nl dt 9 []:=c4 fq (N (F (E (H a9)))) dH (c0 (O (F (E (H a9)))) dI)
lemma Ow:V nl dt 9:=i1 dJ
lemma N4:V ti dy 9:=a8 (N (I (E (H a9)))) Ow
lemma G3:d4 pl 7:=d9 (a8 (O (I (E (H a9)))) (c5 M9))
lemma B5:d4 kg 7:=d9 (a8 (N (H (E (H a9)))) (c5 G3))
lemma Ox:V 28679 dv 4:=e6 (O (F (E j1))) a3 (I (H p3))
lemma u6:d4 ky 5:=d9 (a8 (O (H (E (H a9)))) (c5 w6))
lemma D3:d4 lx 7:=d9 (a8 (N (E (E (H a9)))) (c5 y7))
lemma U4:V ut dt 7:=a8 (O (E (E (H a9)))) N3
lemma H2:V jz dt 6:=a8 (N (F (F (E a9)))) z5
lemma V7:V jw el 7:=e6 (N (I (E j1))) a3 (H (H p3))
lemma bP:U iu el 8 []:=b5 (b8 (N (I (F b7))) (I (I (F e9)))) (G (Y (O (F (F (E a9)))) v8) (G (Y (O (F (F (E a9)))) B4) (G (Y (O (F (F (E a9)))) H2) (G V7 a3)))) (E (H p3))
lemma O3:V jw ef 7:=e6 (O (I (E j1))) a3 (F (E p3))
lemma eD:U iu ef 8 [fp]:=b5 (b8 (N (I (F b7))) (H (I (F e9)))) (G (Y (O (E (F (F a9)))) v8) (G (Y (O (E (F (F a9)))) B4) (G (Y (O (E (F (F a9)))) H2) (G O3 a3)))) (I (E p3))
lemma fC:U iu ev 8 [fp,fq]:=b5 (b8 (N (I (F b7))) (E (I (F e9)))) (G (Y (N (I (F (E a9)))) v8) (G (Y (N (I (F (E a9)))) B4) (G (Y (N (I (F (E a9)))) H2) a3))) (H (E p3))
lemma fD:U iu dt 8 [fp,fr,fq]:=b5 (b8 (N (I (F b7))) (F (H (F e9)))) (G v8 (G B4 (G H2 a3))) (E (E p3))
lemma eE:U iu dt 8 [fp,fq]:=c4 fr (O (I (F (E a9)))) fC (c0 (N (H (F (E a9)))) fD)
lemma bQ:U iu dt 8 [fp]:=c4 fq (N (F (E (H a9)))) eD (c0 (O (H (F (E a9)))) eE)
lemma bS:U iu dt 8 []:=c4 fp (N (E (F (E a9)))) bP (c0 (N (I (F (I a9)))) bQ)
lemma V5:V iu dt 8:=i1 bS
lemma O2:V pt dv 8:=a8 (O (E (F (E a9)))) V5
lemma I2:V po dz 8:=a8 (N (F (I (E a9)))) O2
lemma I3:V mr dz 8:=a8 (O (F (I (E a9)))) I2
lemma bX:U je ef 9 []:=b5 (b8 (O (I (F b7))) (I (H (F e9)))) (G (X 3070 B5) (G (Y (O (E (F (F a9)))) v7) (G (Y (O (E (F (F a9)))) v8) (G (Y (O (E (F (F a9)))) X9) (G (X 3070 u6) (G (X 3070 D3) (G (Y (O (E (F (F a9)))) U4) (G (Y (O (E (H (H a9)))) I3) (G O3 a3))))))))) (F (F p4))
lemma eF:U je el 9 [fq]:=b5 (b8 (O (I (F b7))) (H (H (F e9)))) (G (X 3838 B5) (G (Y (O (F (F (E a9)))) v7) (G (Y (O (F (F (E a9)))) v8) (G (Y (O (F (F (E a9)))) X9) (G V7 (G (X 3838 u6) (G (X 3838 D3) (G (Y (O (F (F (E a9)))) U4) (G (Y (N (I (I (E a9)))) C0) a3))))))))) (I (F p4))
set_option maxHeartbeats 0 in
lemma Yj:a5 je wc wj fy il 0x21863924921 9 [fp,fq] Hi dt=true:=by decide +kernel
lemma eG:U je dt 9 [fp,fq]:=b5 (b8 (O (I (F b7))) (E (H (F e9)))) (G (X 4094 B5) (G v7 (G v8 (G X9 (G (X 4094 u6) (G (X 4094 D3) (G U4 a3))))))) Yj
lemma bY:U je dt 9 [fq]:=c4 fp (N (E (F (E a9)))) eF (c0 (O (I (I (E a9)))) eG)
lemma bZ:U je dt 9 []:=c4 fq (N (F (E (H a9)))) bX (c0 (O (F (E (H a9)))) bY)
lemma Bi:V je dt 9:=i1 bZ
lemma G4:V je dy 9:=a8 (N (H (I (E a9)))) Bi
lemma Qv:V jw en 7:=a8 (O (H (I (E a9)))) V7
set_option maxHeartbeats 0 in
lemma Xx:a5 it sr sv gf oa ww 11 [] Fl en=true:=by decide +kernel
lemma bE:U it en 11 []:=b5 (b8 (H (F b7)) (F (E (F e9)))) (G (Y (N (E (I (E a9)))) J5) (G (Y (N (E (I (E a9)))) D0) (G (X 3579 y8) (G (X 3579 D1) (G (Y (N (E (I (E a9)))) G2) (G (Y (N (E (I (E a9)))) N1) (G (Y (N (E (I (E a9)))) N2) (G (Y (N (E (I (E a9)))) N4) (G (Y (N (E (I (E a9)))) J3) (G (Y (N (E (I (E a9)))) G4) (G Qv (G (Y (O (E (I (E a9)))) J1) (G (X 3579 w8) a3))))))))))))) Xx
set_option maxHeartbeats 0 in
lemma iC:a5 sl 50332329 671090754 ik 32 35 8 [] Ke dt=true:=by decide +kernel
lemma Bn:V sl dt 8:=e6 (N (H (E j1))) (G C1 a3) iC
lemma D4:V lz ec 8:=a8 (N (F (H (E a9)))) Bn
lemma U7:V kt ec 8:=a8 (O (F (H (E a9)))) D4
lemma U8:V kq ec 8:=a8 (N (I (H (E a9)))) U7
lemma Pf:V uo eb 8:=a8 (O (I (H (E a9)))) U8
lemma U9:V mt eb 8:=a8 (N (H (H (E a9)))) Pf
lemma G7:V vt du 4:=a8 (O (H (H (E a9)))) C1
lemma Pj:V vu eb 4:=a8 (N (E (H (E a9)))) G7
lemma Pn:V wn eb 4:=a8 (O (E (H (E a9)))) C1
lemma O1:V rc eb 6:=a8 (N (F (E (E a9)))) X7
lemma dZ:U it et 11 [fz]:=b5 (b8 (H (F b7)) (I (E (F e9)))) (G (Y (O (F (E (E a9)))) J5) (G (Y (O (F (E (E a9)))) D0) (G (X 3575 y8) (G (X 3575 D1) (G (Y (O (F (E (E a9)))) G2) (G (Y (O (F (E (E a9)))) N1) (G (Y (O (F (E (E a9)))) N2) (G (Y (O (F (E (E a9)))) N4) (G (Y (O (F (E (E a9)))) J3) (G (Y (O (F (E (E a9)))) G4) (G (Y (N (I (E (E a9)))) U9) (G (Y (N (I (E (E a9)))) Pj) (G (Y (N (I (E (E a9)))) Pn) (G (Y (N (I (E (E a9)))) O1) (G (X 3575 w8) a3))))))))))))))) (H (F p4))
lemma Pd:V jr ev 7:=a8 (O (I (E (E a9)))) J6
lemma eZ:U it ev 11 [fz,ga]:=b5 (b8 (H (F b7)) (H (E (F e9)))) (G (Y (N (H (E (E a9)))) J5) (G (Y (N (H (E (E a9)))) D0) (G (X 3582 y8) (G (X 3582 D1) (G (Y (N (H (E (E a9)))) G2) (G (Y (N (H (E (E a9)))) N1) (G (Y (N (H (E (E a9)))) N2) (G (Y (N (H (E (E a9)))) N4) (G (Y (N (H (E (E a9)))) J3) (G (Y (N (H (E (E a9)))) G4) (G (Y (N (I (F (E a9)))) U4) (G Pd (G (Y (N (I (F (E a9)))) B4) a3))))))))))))) (E (F p4))
lemma fM:U it fa 11 [63,fz,ga]:=b5 (b8 (H (F b7)) (E (E (F e9)))) (G (Y (O (H (E (E a9)))) J5) (G (Y (O (H (E (E a9)))) D0) (G (X 3567 y8) (G (X 3567 D1) (G (Y (O (H (E (E a9)))) G2) (G (Y (O (H (E (E a9)))) N1) (G (Y (O (H (E (E a9)))) N2) (G (Y (O (H (E (E a9)))) N4) (G (Y (O (H (E (E a9)))) J3) (G (Y (O (H (E (E a9)))) G4) (G (X 3567 w8) a3))))))))))) (F (I p4))
set_option maxHeartbeats 0 in
lemma Yt:a5 it sr sv gf im ph 11 [63,fz,ga,ft] Ie dy=true:=by decide +kernel
lemma fN:U it dy 11 [63,fz,ga,ft]:=b5 (b8 (H (F b7)) (F (F (I e9)))) (G J5 (G D0 (G (X 3583 y8) (G (X 3583 D1) (G G2 (G N1 (G N2 (G N4 (G J3 (G G4 (G (X 3583 w8) a3))))))))))) Yt
lemma fB:U it dy 11 [63,fz,ga]:=c4 ft (N (E (E (E a9)))) fM (c0 (O (E (E (E a9)))) fN)
lemma eA:U it dy 11 [fz,ga]:=c4 63 (N (F (F (F b3)))) eZ (c0 (O (F (F (F b3)))) fB)
lemma bF:U it dy 11 [fz]:=c4 ga (N (I (F (F b3)))) dZ (c0 (O (I (F (F b3)))) eA)
lemma bG:U it dy 11 []:=c4 fz (N (H (F (F b3)))) bE (c0 (O (H (F (F b3)))) bF)
lemma G5:V it dy 11:=i1 bG
lemma N5:V qu ed 11:=a8 (N (E (F (F b3)))) G5
lemma jR:U c8 fm 14 fm:=g7 g4 g8 (O (E (F (F b3)))) (Y (N (F (I (F b3)))) N5)
lemma jS:U c8 fl 14 fl:=g7 g4 g8 (O (F (I (F b3)))) (Y (N (I (I (F b3)))) N5)
lemma jT:U c8 fo 14 fo:=g7 g4 g8 (O (I (I (F b3)))) (Y (N (H (I (F b3)))) N5)
lemma Oy:V vl ed 9:=a8 (O (H (I (F b3)))) Rz
lemma Oz:V tk dt 8:=e6 (O (H (E j1))) (G (X 4094 u6) (G z5 a3)) (I (I p4))
lemma y9:d4 mo 5:=d9 (a8 (N (E (I (F b3)))) (c5 J7))
set_option maxHeartbeats 0 in
lemma hX:a5 jp 61342377 vo gz 2080 2273 9 [] Jq ei=true:=by decide +kernel
lemma Pa:V jp ei 9:=e6 (b8 (N (E (F b7))) (I (F (I e9)))) (G (Y (O (E (I (F b3)))) G6) (G (X 2045 y9) a3)) hX
lemma jU:V lw ei 10:=e6 (N (E (E j1))) (G Pa a3) (H (I p4))
lemma jV:V 46182349547 ei 10:=a8 (N (F (H (F b3)))) jU
lemma Pb:V lc ee 6:=a8 (O (F (H (F b3)))) x6
lemma U6:d4 qg 5:=d9 (a8 (N (I (H (F b3)))) (c5 Q1))
lemma z3:V jg dz 6:=a8 (O (I (H (F b3)))) v9
set_option maxHeartbeats 0 in
lemma hY:a5 iz uz tu gz ip 0x228e2 9 [] Js ew=true:=by decide +kernel
lemma Pc:V iz ew 9:=e6 (O (E (E j1))) (G (Y (N (H (H (F b3)))) Pb) (G (X 3039 U6) (G (Y (O (H (H (F b3)))) z3) a3))) hY
lemma jW:V iz ei 9:=a8 (N (E (H (F b3)))) Pc
lemma jX:V ts ei 10:=e6 (N (F (F j2))) (G jW a3) (E (I p4))
lemma D9:d4 pg 5:=d9 (a8 (O (E (H (F b3)))) (c5 r3))
lemma x4:d4 iq 5:=d9 (a8 (N (F (E (F b3)))) (c5 r3))
lemma I8:d4 pk 7:=d9 (a8 (O (F (E (F b3)))) (c5 G3))
abbrev Jh:=m1 c8 lr Ju ei
abbrev hH:=M3 c8 lr nh gc il
abbrev jI:List i2:=[⟨0,Nat.sub 0x26a289238e4 (f7 Jh),Jh⟩]
set_option maxHeartbeats 0 in
lemma hZ:jI.all (hH 14)=true:=by decide +kernel
lemma jY:U c8 ei 14 ei:=Q4 (b8 (O (E (F b7))) (H (F (I e9)))) (G (Y (N (I (E (F b3)))) Oy) (G jV (G jX (G Pa (G (X 2045 D9) (G (X 2045 x4) (G (X 2045 I8) a3))))))) hZ
lemma jZ:U c8 fk 14 fk:=g7 g4 g8 (O (I (E (F b3)))) (Y (N (H (E (F b3)))) N5)
lemma kA:U c8 ed 14 ed:=g7 g4 g8 (O (H (E (F b3)))) N5
lemma kB:U gl ev 9 []:=b5 (b8 (F (I b7)) (E (F (I e9)))) (G Pd a3) (F (H p4))
set_option maxHeartbeats 0 in
lemma iA:a5 qf 3221226121 25769804882 iy 0 0 8 [] Jw ef=true:=by decide +kernel
lemma Bk:V qf ef 8:=e6 (O (F (F j2))) a3 iA
lemma Pe:V kr el 8:=a8 (N (E (E (F b3)))) Bk
lemma kC:U gl el 9 [fr]:=b5 (b8 (F (I b7)) (F (I (I e9)))) (G Pe a3) (I (H p4))
lemma kD:V jr ej 7:=a8 (O (E (E (F b3)))) J6
lemma kE:U gl ej 9 [fp,fr]:=b5 (b8 (F (I b7)) (I (I (I e9)))) (G kD a3) (H (H p4))
lemma N6:V iq dz 6:=a8 (N (F (F (I b3)))) x6
lemma Bl:V se ef 8:=e6 (N (I (F j2))) (G (Y (O (E (H (H a9)))) N6) (G (Y (O (E (F (F a9)))) E3) (G (Y (O (E (F (F a9)))) v7) a3))) (E (H p4))
lemma kF:V 119275975 ff 8:=a8 (O (F (F (I b3)))) Bl
lemma kG:U gl ff 9 [fs,fp,fr]:=b5 (b8 (F (I b7)) (H (I (I e9)))) (G kF a3) (F (E p4))
lemma w3:d4 ku 5:=x8 (O (I (F j2))) a3 (I (E p4))
lemma w4:d4 kr 6:=x8 (N (H (F j2))) (G w3 a3) (H (E p4))
lemma r4:d4 ny 5:=d9 (a8 (N (I (F (I b3)))) (c5 q2))
set_option maxHeartbeats 0 in
lemma iB:a5 gl lh ks fy ip uv 9 [fs,fv,fp,fr] Kd dt=true:=by decide +kernel
lemma kH:U gl dt 9 [fs,fv,fp,fr]:=b5 (b8 (F (I b7)) (E (I (I e9)))) (G (X 4094 w4) (G (X 4094 r5) (G (X 4094 r4) a3))) iB
lemma kI:U gl dt 9 [fs,fp,fr]:=c4 fv (O (I (F (I b3)))) kG (c0 (N (H (F (I b3)))) kH)
lemma kJ:U gl dt 9 [fp,fr]:=c4 fs (O (H (F (I b3)))) kE (c0 (N (E (F (I b3)))) kI)
lemma kK:U gl dt 9 [fr]:=c4 fp (N (E (F (E a9)))) kC (c0 (O (E (F (I b3)))) kJ)
lemma kL:U gl dt 9 []:=c4 fr (O (I (F (E a9)))) kB (c0 (N (I (F (H a9)))) kK)
lemma kM:V gl dt 9:=i1 kL
lemma Bm:V gl ea 9:=a8 (N (F (I (I b3)))) kM
lemma kN:U gl fe 9 []:=n9 [] (Y (O (F (I (I b3)))) Bm)
lemma kO:V 587204835 ec 6:=a8 (N (I (I (I b3)))) E0
lemma Pg:V gl eb 9:=e6 (b8 (F (I b7)) (F (H (I e9)))) (G U9 a3) (E (E p4))
lemma kP:U gl fh 9 [ft]:=n9 [ft] (Y (O (I (I (I b3)))) Pg)
lemma kQ:V kr eg 8:=a8 (N (H (I (I b3)))) Bk
lemma kR:U gl eg 9 [ga,ft]:=b5 (b8 (F (I b7)) (I (H (I e9)))) (G kQ a3) (F (F p5))
lemma kS:U gl el 9 [4032,ga,ft]:=b5 (b8 (F (I b7)) (H (H (I e9)))) (G Pe a3) (I (F p5))
lemma t1:d4 ji 5:=d9 (a8 (O (H (I (I b3)))) (c5 q2))
lemma Bo:d4 qj 4:=x8 (O (H (F j2))) a3 (H (F p5))
lemma V0:d4 sx 4:=d9 (a8 (N (E (I (I b3)))) (c5 Bo))
lemma V1:d4 su 4:=d9 (a8 (O (E (I (I b3)))) (c5 V0))
set_option maxHeartbeats 0 in
lemma iD:a5 gl lh ks fy ig 0x8648a38e3 9 [63,4032,ga,ft] Kj dw=true:=by decide +kernel
lemma kT:U gl dw 9 [63,4032,ga,ft]:=b5 (b8 (F (I b7)) (E (H (I e9)))) (G (X 3839 t1) (G (X 3839 r5) (G (X 3839 r4) (G (X 3839 w4) (G (X 3839 V1) (G Bj a3)))))) iD
lemma kU:U gl dw 9 [4032,ga,ft]:=c4 63 (N (F (H (I b3)))) kS (c0 (O (F (H (I b3)))) kT)
lemma kV:U gl dw 9 [ga,ft]:=c4 4032 (N (I (H (I b3)))) kR (c0 (O (I (H (I b3)))) kU)
lemma kW:U gl dw 9 [ft]:=c4 ga (N (H (H (I b3)))) kP (c0 (O (H (H (I b3)))) kV)
lemma kX:U gl dw 9 []:=c4 ft (N (E (H (I b3)))) kN (c0 (O (E (H (I b3)))) kW)
lemma kY:V gl dw 9:=i1 kX
lemma Ph:V jl dz 9:=a8 (N (F (E (I b3)))) kY
lemma Pi:V ib dz 9:=a8 (O (F (E (I b3)))) Ph
lemma Bp:V rx ew 8:=a8 (N (I (E (I b3)))) Bk
lemma N7:d4 ou 6:=x8 (N (E (F j2))) (G x7 a3) (E (F p5))
lemma V2:d4 sj 6:=d9 (a8 (O (I (E (I b3)))) (c5 N7))
lemma z4:d4 mq 6:=d9 (a8 (N (H (E (I b3)))) (c5 V2))
lemma V3:d4 qe 5:=d9 (a8 (O (H (E (I b3)))) (c5 J7))
lemma G9:V pp dz 6:=a8 (N (E (E (I b3)))) v9
lemma cX:U li dz 8 []:=b5 (O (E (F j2))) (G (X 3071 t1) (G (X 3071 z4) (G G9 (G (X 3071 B5) a3)))) (F (I p5))
lemma cY:U li Z 8 [fq]:=b5 (N (F (I j2))) (G (c5 t1) (G (c5 z4) (G (c5 B5) a3))) (I (I p5))
lemma cZ:U li Z 8 []:=c4 fq (O (E (E (I b3)))) cX (c0 (O (F (E (H a9)))) cY)
lemma N8:d4 li 8:=d9 (i1 cZ)
lemma V4:d4 qa 8:=d9 (a8 (N (F (F (H b3)))) (c5 N8))
lemma kZ:V 58902183990 dz 8:=a8 (O (F (F (H b3)))) Oz
lemma lA:V 32723435550 dz 8:=a8 (N (I (F (H b3)))) Oz
lemma N9:V qv dz 6:=a8 (O (I (F (H b3)))) v9
lemma O0:V ov dz 9:=e6 (O (F (I j2))) (G N6 (G z3 (G G9 (G N9 a3)))) (H (I p5))
lemma lB:d4 822284337 4:=d9 (a8 (N (H (F (H b3)))) (c5 V0))
set_option maxHeartbeats 0 in
lemma iE:a5 tr 2461532840 65166904598 gq ig 0x8628a2964 11 [] Km dz=true:=by decide +kernel
lemma lC:V tr dz 11:=e6 (N (I (I j2))) (G z3 (G (X 3071 Q1) (G (X 3071 V4) (G kZ (G lA (G O0 a3)))))) iE
abbrev Ji:=m1 c8 lr Kn ew
abbrev hJ:=M3 c8 lr nh gc ii
abbrev jJ:List i2:=[⟨0,Nat.sub 0x22964924 (f7 Ji),Ji⟩]
set_option maxHeartbeats 0 in
lemma iH:jJ.all (hJ 14)=true:=by decide +kernel
lemma lD:U c8 ew 14 ew:=Q4 (b8 (O (E (F b7))) (F (E (I e9)))) (G Pc (G (Y (O (H (H (F b3)))) Pi) (G (Y (O (H (H (F b3)))) Ph) (G Bp (G (Y (O (H (H (F b3)))) lC) a3))))) iH
lemma Pk:V va eb 6:=e6 (O (I (I j2))) a3 (E (I p5))
lemma Pl:V vr dt 4:=a8 (O (H (F (H b3)))) Cq
lemma Pm:V um eb 4:=a8 (N (E (F (H b3)))) Pl
lemma Bq:V kc eb 6:=a8 (O (E (F (H b3)))) x6
lemma Br:V ru eb 7:=a8 (N (F (I (H b3)))) N3
lemma D5:V ib du 9:=a8 (O (F (I (H b3)))) Bm
lemma Po:V km eb 9:=a8 (N (I (I (H b3)))) D5
lemma lE:V uh eb 9:=e6 (N (H (I j2))) (G Bq (G (X 4087 B5) (G Br (G Pm (G O1 (G (X 4087 U6) a3)))))) (F (H p5))
lemma lF:V 28991139867 dt 7:=a8 (O (I (I (H b3)))) N3
set_option maxHeartbeats 0 in
lemma iI:a5 uj 3540000777 25904123922 gm ii 0x219248a2 9 [] Kq dt=true:=by decide +kernel
lemma lG:V uj dt 9:=e6 (O (H (I j2))) (G B4 (G Sa (G v7 (G v8 (G lF a3))))) iI
lemma lH:V 25087967255 eb 9:=a8 (N (H (I (H b3)))) lG
lemma dB:U od ef 9 []:=b5 (N (E (I j2))) (G (Y (O (E (F (F a9)))) E3) (G (Y (O (E (F (F a9)))) v7) (G (X 3070 x4) (G (X 3070 G8) (G (Y (O (E (F (F a9)))) Bn) (G Bl a3)))))) (I (H p5))
lemma dC:U od dt 9 [fq]:=b5 (O (E (I j2))) (G E3 (G v7 (G (X 4094 x4) (G (X 4094 G8) (G Bn a3))))) (H (H p5))
lemma dD:U od dt 9 []:=c4 fq (N (F (E (H a9)))) dB (c0 (O (F (E (H a9)))) dC)
lemma lI:V od dt 9:=i1 dD
lemma lJ:V 528220191 eb 9:=a8 (O (H (I (H b3)))) lI
set_option maxHeartbeats 0 in
lemma iJ:a5 ue 3224895497 30069227542 jo 2080 2144 9 [] Kr eb=true:=by decide +kernel
lemma lK:V ue eb 9:=e6 (N (F (H j2))) (G Pf (G Br a3)) iJ
set_option maxHeartbeats 0 in
lemma iK:a5 ld 3543662601 30270554134 gf gy 0x8618618628e49a69a3 11 [] Ks eb=true:=by decide +kernel
lemma B6:V ld eb 11:=e6 (O (F (H j2))) (G (X 4087 B5) (G Pj (G Pm (G Pn (G Bq (G Br (G U9 (G Po (G lE (G lH (G lJ (G lK a3)))))))))))) iK
lemma H1:V pm ea 11:=a8 (N (E (I (H b3)))) B6
lemma lL:U c8 eo 14 eo:=g7 g4 g8 (O (E (I (H b3)))) (Y (N (F (H (H b3)))) H1)
lemma lM:U c8 (B 3063) 14 (B 3063):=g7 g4 g8 (O (F (H (H b3)))) (Y (N (I (H (H b3)))) B6)
lemma V6:V jn dw 8:=a8 (O (I (H (H b3)))) O2
lemma Pp:V tg es 7:=a8 (N (H (H (H b3)))) O3
lemma lN:U ie es 9 []:=b5 (b8 (N (I (I b7))) (I (E (I e9)))) (G Pp a3) (E (H p5))
lemma lO:V ja ey 7:=a8 (O (H (H (H b3)))) H3
lemma lP:U ie ey 9 [fq]:=b5 (b8 (N (I (I b7))) (H (E (I e9)))) (G lO a3) (F (E p5))
lemma Ps:V nt em 7:=a8 (N (E (H (H b3)))) O3
lemma lQ:U ie em 9 [fr,fq]:=b5 (b8 (N (I (I b7))) (E (E (I e9)))) (G Ps a3) (I (E p5))
lemma Bs:V tg eg 7:=a8 (O (E (H (H b3)))) V7
lemma lR:U ie eg 9 [fs,fr,fq]:=b5 (b8 (N (I (I b7))) (F (F (H e9)))) (G Bs a3) (H (E p5))
lemma O4:V ra du 4:=a8 (N (F (E (H b3)))) H0
lemma Pt:V rq du 6:=e6 (N (I (H j2))) a3 (E (E p5))
lemma Bt:V rv du 6:=a8 (O (F (E (H b3)))) Pt
set_option maxHeartbeats 0 in
lemma iM:a5 ie rm lp mv ij 0x8a4922 9 [fs,fp,fr,fq] Lb du=true:=by decide +kernel
lemma lS:U ie du 9 [fs,fp,fr,fq]:=b5 (b8 (N (I (I b7))) (I (F (H e9)))) (G x6 (G O4 (G H0 (G Bt a3)))) iM
lemma lT:U ie du 9 [fs,fr,fq]:=c4 fp (N (I (E (H b3)))) lR (c0 (O (I (E (H b3)))) lS)
lemma lU:U ie du 9 [fr,fq]:=c4 fs (N (H (E (H b3)))) lQ (c0 (O (H (E (H b3)))) lT)
lemma lV:U ie du 9 [fq]:=c4 fr (N (E (E (H b3)))) lP (c0 (O (E (E (H b3)))) lU)
lemma lW:U ie du 9 []:=c4 fq (N (F (F (E b3)))) lN (c0 (O (F (E (H a9)))) lV)
lemma B7:V ie du 9:=i1 lW
lemma V8:V kv dw 9:=a8 (O (F (F (E b3)))) B7
lemma Bu:V 86037 dw 4:=a8 (N (I (F (E b3)))) Cq
lemma Bv:V 180268 dw 4:=a8 (O (I (F (E b3)))) Ox
lemma Bw:V 54080 dw 4:=a8 (N (H (F (E b3)))) E2
lemma W0:V sh dz 6:=a8 (O (H (F (E b3)))) Pt
set_option maxHeartbeats 0 in
lemma Xs:a5 jh we vm mw mx vj 11 [] Ff eg=true:=by decide +kernel
lemma aU:U jh eg 11 []:=b5 (b8 (O (I (I b7))) (H (F (H e9)))) (G (Y (N (E (F (E b3)))) J2) (G (Y (N (E (F (E b3)))) V6) (G (Y (N (E (F (E b3)))) V8) (G (Y (N (E (F (E b3)))) C0) (G (X 3837 z4) (G (Y (N (E (F (E b3)))) Cs) (G (Y (N (E (F (E b3)))) Bu) (G (Y (N (E (F (E b3)))) Bv) (G (Y (N (E (F (E b3)))) Bw) (G (Y (N (E (F (E b3)))) V9) (G (Y (N (E (F (E b3)))) X8) (G Bs (G (X 3837 D9) (G (X 3837 w6) (G (X 3837 u6) a3))))))))))))))) Xs
lemma Qy:V jv eh 7:=a8 (O (E (F (E b3)))) H3
set_option maxHeartbeats 0 in
lemma Yg:a5 jh we vm mw kh wu 11 [4032] Gz eh=true:=by decide +kernel
lemma dV:U jh eh 11 [4032]:=b5 (b8 (O (I (I b7))) (E (F (H e9)))) (G (Y (O (E (E (F a9)))) J2) (G (Y (O (E (E (F a9)))) V6) (G (Y (O (E (E (F a9)))) V8) (G Qy (G (Y (O (E (E (F a9)))) C0) (G (X 3835 z4) (G (Y (O (E (E (F a9)))) Cs) (G (Y (O (E (E (F a9)))) Bu) (G (Y (O (E (E (F a9)))) Bv) (G (Y (O (E (E (F a9)))) Bw) (G (Y (O (E (E (F a9)))) V9) (G (Y (O (E (E (F a9)))) X8) (G Pr (G (X 3835 u6) a3)))))))))))))) Yg
set_option maxHeartbeats 0 in
lemma Yh:a5 jh we vm mw kh wt 11 [4032,fz] Ha dw=true:=by decide +kernel
lemma dW:U jh dw 11 [4032,fz]:=b5 (b8 (O (I (I b7))) (F (I (H e9)))) (G J2 (G V6 (G V8 (G C0 (G (X 3839 z4) (G Cs (G Bu (G Bv (G Bw (G V9 (G X8 (G (X 3839 D9) (G (X 3839 w6) (G (X 3839 u6) a3)))))))))))))) Yh
lemma aV:U jh dw 11 [4032]:=c4 fz (N (F (I (E b3)))) dV (c0 (O (F (I (E b3)))) dW)
lemma aW:U jh dw 11 []:=c4 4032 (N (I (H (I b3)))) aU (c0 (N (I (I (E b3)))) aV)
lemma O5:V jh dw 11:=i1 aW
lemma Bx:V rr dx 11:=a8 (O (I (I (E b3)))) O5
lemma lX:U c8 fd 14 fd:=g7 g4 g8 (N (H (I (E b3)))) (Y (O (H (I (E b3)))) Bx)
lemma Pu:V qc en 7:=e6 (O (I (H j2))) a3 (F (F p6))
lemma lY:V qb en 8:=e6 (N (H (H j2))) (G Pu a3) (I (F p6))
lemma Pv:V lk ep 8:=a8 (N (E (I (E b3)))) lY
lemma lZ:U gh ep 9 []:=b5 (b8 (N (H (I b7))) (I (I (H e9)))) (G Pv a3) (H (F p6))
lemma By:V kd er 7:=a8 (O (E (I (E b3)))) J6
lemma Pw:V ku ek 7:=a8 (N (F (H (E b3)))) By
lemma mA:U gh ek 9 [fz]:=b5 (b8 (N (H (I b7))) (H (I (H e9)))) (G Pw a3) (E (F p6))
lemma cH:U gh ej 9 [fz,ft]:=b5 (b8 (N (H (I b7))) (E (I (H e9)))) (G (X 4030 x7) (G (X 4030 r3) (G (Y (O (F (H (E b3)))) E1) (G (Y (O (F (H (E b3)))) v9) (G (Y (O (F (H (E b3)))) N0) (G (Y (O (F (H (E b3)))) E2) (G (Y (O (F (H (E b3)))) D2) (G (Y (N (I (H (E b3)))) J4) a3)))))))) (F (I p6))
set_option maxHeartbeats 0 in
lemma Yb:a5 gh my ly gm il 0x249248a28e3 9 [63,fz,ft] Gc dv=true:=by decide +kernel
lemma cI:U gh dv 9 [63,fz,ft]:=b5 (b8 (N (H (I b7))) (F (H (H e9)))) (G (X 4031 x7) (G (X 4031 r3) (G E1 (G v9 (G N0 (G E2 (G D2 a3))))))) Yb
lemma mB:U gh dv 9 [fz,ft]:=c4 63 (O (I (H (E b3)))) cH (c0 (N (H (H (E b3)))) cI)
lemma mC:U gh dv 9 [fz]:=c4 ft (O (H (H (E b3)))) mA (c0 (N (E (H (E b3)))) mB)
lemma mD:U gh dv 9 []:=c4 fz (O (E (H (E b3)))) lZ (c0 (O (H (F (F b3)))) mC)
lemma W1:V gh dv 9:=i1 mD
lemma Bz:V gh dy 9:=a8 (N (F (E (E b3)))) W1
lemma mE:U gh ey 9 []:=n9 [] (Y (O (F (E (E b3)))) Bz)
lemma Px:V gh dw 9:=e6 (b8 (N (H (I b7))) (I (H (H e9)))) (G V6 a3) (I (I p6))
lemma mF:U gh eg 9 [fr]:=n9 [fr] (Y (N (E (F (E b3)))) Px)
lemma Ca:V gh ec 9:=e6 (b8 (N (H (I b7))) (H (H (H e9)))) (G U7 a3) (H (I p6))
lemma mG:U gh eu 9 [fp,fr]:=n9 [fp,fr] (Y (N (I (E (E b3)))) Ca)
lemma mH:U gh em 9 [fv,fp,fr]:=n9 [fv,fp,fr] (Y (O (I (E (E b3)))) W1)
lemma H4:V pu du 4:=a8 (N (H (E (E b3)))) D2
set_option maxHeartbeats 0 in
lemma iN:a5 gh my ly gm ii 0x249218a3 9 [fs,fv,fp,fr] Li du=true:=by decide +kernel
lemma mI:U gh du 9 [fs,fv,fp,fr]:=b5 (b8 (N (H (I b7))) (E (H (H e9)))) (G (X 4093 r3) (G (X 4093 w4) (G (X 4093 y7) (G H4 (G G7 a3))))) iN
lemma mJ:U gh du 9 [fv,fp,fr]:=c4 fs (N (H (E (H b3)))) mH (c0 (O (H (E (E b3)))) mI)
lemma mK:U gh du 9 [fp,fr]:=c4 fv (N (E (E (E b3)))) mG (c0 (O (E (E (E b3)))) mJ)
lemma mL:U gh du 9 [fr]:=c4 fp (N (I (E (H b3)))) mF (c0 (O (E (F (I b3)))) mK)
lemma mM:U gh du 9 []:=c4 fr (N (E (E (H b3)))) mE (c0 (N (I (F (H a9)))) mL)
lemma H5:V gh du 9:=i1 mM
lemma mN:U iw dt 8 []:=b5 (b8 (O (H (I b7))) (F (E (H e9)))) (G (X 4094 u6) (G v7 a3)) (E (I p6))
lemma mO:U iw dx 8 [63]:=b5 (b8 (O (H (I b7))) (I (E (H e9)))) (G J1 a3) (F (H p6))
lemma mP:U iw du 8 [63,fz]:=b5 (b8 (O (H (I b7))) (H (E (H e9)))) (G O4 (G (X 4093 r3) (G (X 4093 z4) a3))) (I (H p6))
lemma iO:a5 iw ss sw gz 32 33 8 [63,4032,fz] Lm ea=true:=by decide +kernel
lemma mQ:U iw ea 8 [63,4032,fz]:=b5 (b8 (O (H (I b7))) (E (E (H e9)))) (G (X 4079 z4) a3) iO
lemma mR:U iw Z 8 [63,4032,fz,ft]:=b5 (b8 (O (H (I b7))) (F (F (E e9)))) (G (c5 r3) (G (c5 u6) (G (c5 z4) a3))) (H (H p6))
lemma mS:U iw Z 8 [63,4032,fz]:=c4 ft (N (F (F (F a4)))) mQ (c0 (O (F (F (F a4)))) mR)
lemma mT:U iw Z 8 [63,fz]:=c4 4032 (N (I (F (F a4)))) mP (c0 (O (I (F (F a4)))) mS)
lemma mU:U iw Z 8 [63]:=c4 fz (N (H (F (F a4)))) mO (c0 (O (H (F (F a4)))) mT)
lemma mV:U iw Z 8 []:=c4 63 (N (E (F (F a4)))) mN (c0 (O (E (F (F a4)))) mU)
lemma O6:d4 iw 8:=d9 (i1 mV)
lemma O7:V qz du 4:=a8 (N (F (I (F a4)))) Ot
lemma mW:U gj es 9 []:=b5 (b8 (N (E (I b7))) (I (F (E e9)))) (G Pp a3) (E (H p6))
lemma Py:V 116480 dy 4:=a8 (O (F (I (F a4)))) E2
set_option maxHeartbeats 0 in
lemma iP:a5 gj kz la fy ij 0x8e08a4 9 [] Lp dy=true:=by decide +kernel
lemma Pz:V gj dy 9:=e6 (b8 (N (E (I b7))) (H (F (E e9)))) (G Py (G Cp (G G2 (G (X 3583 Be) a3)))) iP
lemma mX:U gj ey 9 [fq]:=n9 [fq] (Y (O (F (E (E b3)))) Pz)
lemma mY:U gj eg 9 [fr,fq]:=b5 (b8 (N (E (I b7))) (E (F (E e9)))) (G Bs a3) (F (E p6))
lemma iQ:a5 tp 50356864 201363776 iy 0 0 8 [] Lr ez=true:=by decide +kernel
lemma Qa:V tp ez 8:=e6 (O (H (H j2))) a3 iQ
lemma Qb:V qy eu 8:=a8 (N (I (I (F a4)))) Qa
lemma mZ:U gj eu 9 [fp,fr,fq]:=b5 (b8 (N (E (I b7))) (F (I (E e9)))) (G Qb a3) (I (E p6))
set_option maxHeartbeats 0 in
lemma iR:a5 gj kz la fy ij 0x924924 9 [fv,fp,fr,fq] Lt du=true:=by decide +kernel
lemma nA:U gj du 9 [fv,fp,fr,fq]:=b5 (b8 (N (E (I b7))) (I (I (E e9)))) (G G7 (G (X 4093 V1) (G O7 (G O4 a3)))) iR
lemma nB:U gj du 9 [fp,fr,fq]:=c4 fv (N (E (E (E b3)))) mZ (c0 (O (I (I (F a4)))) nA)
lemma nC:U gj du 9 [fr,fq]:=c4 fp (N (I (E (H b3)))) mY (c0 (N (H (I (F a4)))) nB)
lemma nD:U gj du 9 [fq]:=c4 fr (N (E (E (H b3)))) mX (c0 (O (E (E (H b3)))) nC)
lemma nE:U gj du 9 []:=c4 fq (N (F (F (E b3)))) mW (c0 (O (F (E (H a9)))) nD)
lemma D6:V gj du 9:=i1 nE
lemma Cb:V s7 du 4:=a8 (O (H (I (F a4)))) N0
lemma cO:U mg eu 10 []:=b5 (N (E (H j2))) (G (Y (N (E (I (F a4)))) O7) (G (Y (N (E (I (F a4)))) G7) (G (Y (N (E (I (F a4)))) B7) (G Qb a3)))) (H (E p6))
lemma cP:U mg du 10 [fv]:=b5 (O (E (H j2))) (G O7 (G G7 (G B7 a3))) (E (E p6))
lemma cQ:U mg du 10 []:=c4 fv (N (E (E (E b3)))) cO (c0 (O (E (I (F a4)))) cP)
lemma nF:V mg du 10:=i1 cQ
lemma H6:V ko ee 6:=a8 (N (F (H (F a4)))) x6
lemma H7:V oo ee 4:=a8 (O (F (H (F a4)))) Rw
lemma H8:V og ee 4:=a8 (N (I (H (F a4)))) N0
lemma nG:d4 qi 6:=d9 (a8 (O (I (H (F a4)))) (c5 N7))
lemma H9:V np ee 9:=a8 (N (H (H (F a4)))) Bm
lemma O8:d4 rb 4:=d9 (a8 (O (H (H (F a4)))) (c5 lB))
lemma bH:U mh ew 10 []:=b5 (N (F (E j2))) (G (Y (N (H (H (F b3)))) H6) (G (Y (N (H (H (F b3)))) H7) (G (Y (N (H (H (F b3)))) H8) (G (X 3039 Bo) (G (Y (N (H (H (F b3)))) H9) (G Bp a3)))))) (F (F p7))
lemma bI:U mh ee 10 [fq]:=b5 (O (F (E j2))) (G H6 (G H7 (G H8 (G (X 4063 Bo) (G H9 a3))))) (I (F p7))
lemma bJ:U mh ee 10 []:=c4 fq (N (E (H (F a4)))) bH (c0 (O (F (E (H a9)))) bI)
lemma nH:V mh ee 10:=i1 bJ
lemma nI:V 33806092255 du 10:=a8 (O (E (H (F a4)))) nH
lemma nJ:U gh dy 9 []:=n9 [] Bz
lemma nK:U gh dw 9 [fr]:=n9 [fr] Px
lemma nL:U gh ec 9 [fp,fr]:=n9 [fp,fr] Ca
lemma nM:U gh dv 9 [fv,fp,fr]:=n9 [fv,fp,fr] W1
lemma nN:V gh ea 9:=a8 (N (F (E (F a4)))) H5
lemma nO:U gh ea 9 [fs,fv,fp,fr]:=n9 [fs,fv,fp,fr] nN
lemma O9:V qx dt 6:=a8 (O (F (E (F a4)))) E0
lemma I0:V jc dx 6:=a8 (N (I (E (F a4)))) O9
lemma nP:V gh dx 9:=e6 (b8 (N (H (I b7))) (H (I (E e9)))) (G I0 (G X7 (G P8 a3))) (H (F p7))
lemma nQ:U gh dx 9 [ft,fs,fv,fp,fr]:=n9 [ft,fs,fv,fp,fr] nP
lemma nR:V gh dt 9:=e6 (b8 (N (H (I b7))) (E (I (E e9)))) (G (X 4094 w4) (G H2 (G z5 (G J4 a3)))) (E (F p7))
lemma nS:U gh dt 9 [fz,ft,fs,fv,fp,fr]:=n9 [fz,ft,fs,fv,fp,fr] nR
set_option maxHeartbeats 0 in
lemma Xv:a5 gh my ly gm gy 0x9249248e38e3863862 9 [63,fz,ft,fs,fv,fp,fr] Fj du=true:=by decide +kernel
lemma bC:U gh du 9 [63,fz,ft,fs,fv,fp,fr]:=b5 (b8 (N (H (I b7))) (F (H (E e9)))) (G (X 4093 w4) (G (X 4093 y7) (G (X 4093 w3) (G (X 4093 U3) (G (X 4093 r3) (G (X 4093 x7) (G (X 4093 q2) (G (X 4093 w7) (G (X 4093 V0) (G (X 4093 V1) (G G7 (G H4 a3)))))))))))) Xv
set_option maxHeartbeats 0 in
lemma Xw:a5 gh my ly gm ma 0x9248e38e3863862 9 [63,4032,fz,ft,fs,fv,fp,fr] Fk Z=true:=by decide +kernel
lemma bD:U gh Z 9 [63,4032,fz,ft,fs,fv,fp,fr]:=b5 (b8 (N (H (I b7))) (I (H (E e9)))) (G (c5 w4) (G (c5 y7) (G (c5 w3) (G (c5 U3) (G (c5 r3) (G (c5 x7) (G (c5 q2) (G (c5 w7) (G (c5 V0) (G (c5 V1) a3)))))))))) Xw
lemma nT:U gh Z 9 [63,fz,ft,fs,fv,fp,fr]:=c4 4032 (N (I (F (F a4)))) bC (c0 (O (I (E (F a4)))) bD)
lemma nU:U gh Z 9 [fz,ft,fs,fv,fp,fr]:=c4 63 (N (E (F (F a4)))) nS (c0 (N (H (E (F a4)))) nT)
lemma nV:U gh Z 9 [ft,fs,fv,fp,fr]:=c4 fz (N (H (F (F a4)))) nQ (c0 (O (H (E (F a4)))) nU)
lemma nW:U gh Z 9 [fs,fv,fp,fr]:=c4 ft (N (F (F (F a4)))) nO (c0 (N (E (E (F a4)))) nV)
lemma nX:U gh Z 9 [fv,fp,fr]:=c4 fs (O (E (E (F a4)))) nM (c0 (O (H (E (E b3)))) nW)
lemma nY:U gh Z 9 [fp,fr]:=c4 fv (N (F (F (I a4)))) nL (c0 (O (E (E (E b3)))) nX)
lemma nZ:U gh Z 9 [fr]:=c4 fp (O (F (F (I a4)))) nK (c0 (O (E (F (I b3)))) nY)
lemma oA:U gh Z 9 []:=c4 fr (N (I (F (I a4)))) nJ (c0 (N (I (F (H a9)))) nZ)
lemma W2:d4 gh 9:=d9 (i1 oA)
lemma I1:d4 nq 9:=d9 (a8 (O (I (F (I a4)))) (c5 W2))
lemma Qc:V 128991 du 8:=e6 (N (I (E j2))) (G (X 4093 y7) (G (X 4093 N7) a3)) (F (I p7))
set_option maxHeartbeats 0 in
lemma iS:a5 nn 3221250697 30064874838 gn ig 0x8609638e5 10 [] Lx du=true:=by decide +kernel
lemma P0:V nn du 10:=e6 (O (I (E j2))) (G Cb (G (X 4093 N7) (G Bt (G H0 (G (X 4093 I1) (G Qc a3)))))) iS
lemma Xq:a5 ic pv pb gq ke 0x9e49629a78e2 12 [] Fd em=true:=by decide +kernel
lemma aO:U ic em 12 []:=b5 (b8 (O (E (I b7))) (H (H (E e9)))) (G (Y (N (H (F (I a4)))) H5) (G (X 4029 O6) (G (Y (N (H (F (I a4)))) H4) (G (X 4029 r3) (G (Y (N (H (F (I a4)))) D5) (G (Y (O (I (E (E b3)))) v9) (G Ps (G (Y (O (I (E (E b3)))) D2) a3)))))))) Xq
set_option maxHeartbeats 0 in
lemma Yf:a5 ic pv pb gq jd 0x248658a29659e2 12 [fs] Gw es=true:=by decide +kernel
lemma dP:U ic es 12 [fs]:=b5 (b8 (O (E (I b7))) (E (H (E e9)))) (G (Y (O (H (F (I a4)))) B7) (G (Y (O (H (F (I a4)))) O7) (G (X 3069 N7) (G (Y (O (H (F (I a4)))) x6) (G (Y (O (H (F (I a4)))) D6) (G (Y (O (H (F (I a4)))) D5) (G (Y (O (H (F (I a4)))) Bt) (G (Y (O (H (F (I a4)))) P0) (G (Y (N (E (F (I a4)))) U5) a3))))))))) Yf
set_option maxHeartbeats 0 in
lemma Yn:a5 ic pv pb gq il 0x218678a29e2 12 [fs,fq] Hs eu=true:=by decide +kernel
lemma eT:U ic eu 12 [fs,fq]:=b5 (b8 (O (E (I b7))) (F (E (E e9)))) (G (Y (N (E (I (F a4)))) H5) (G (Y (N (E (I (F a4)))) H4) (G (Y (N (E (I (F a4)))) D6) (G (Y (N (E (I (F a4)))) D5) (G (Y (N (E (I (F a4)))) Cb) (G (Y (N (E (I (F a4)))) nF) (G (Y (N (E (I (F a4)))) P0) a3))))))) Yn
set_option maxHeartbeats 0 in
lemma Ys:a5 ic pv pb gq ke 0x9618668a58a2 12 [fs,fv,fq] Ic eg=true:=by decide +kernel
lemma fK:U ic eg 12 [fs,fv,fq]:=b5 (b8 (O (E (I b7))) (I (E (E e9)))) (G (Y (O (E (F (I a4)))) B7) (G (Y (O (E (F (I a4)))) H5) (G (X 3837 z4) (G (Y (O (E (F (I a4)))) D6) (G (X 3837 q2) (G (Y (O (E (F (I a4)))) nI) (G (Y (O (E (F (I a4)))) P0) (G (Y (N (E (F (E b3)))) Cr) a3)))))))) Ys
lemma fT:U ic ey 12 [fs,fv,fp,fq]:=b5 (b8 (O (E (I b7))) (H (E (E e9)))) (G (Y (N (F (I (I a4)))) B7) (G (Y (N (F (I (I a4)))) H5) (G (Y (N (F (I (I a4)))) H4) (G (Y (N (F (I (I a4)))) D6) (G (Y (N (F (I (I a4)))) D5) (G (Y (N (F (I (I a4)))) P0) (G (Y (O (F (E (E b3)))) Cp) a3))))))) (I (I p7))
set_option maxHeartbeats 0 in
lemma Yu:a5 ic pv pb gq kh wv 12 [fs,fv,fp,fr,fq] Ii du=true:=by decide +kernel
lemma fU:U ic du 12 [fs,fv,fp,fr,fq]:=b5 (b8 (O (E (I b7))) (E (E (E e9)))) (G B7 (G H5 (G (X 4093 O6) (G H0 (G O7 (G O4 (G H4 (G (X 4093 r3) (G x6 (G D6 (G D5 (G (X 4093 q2) (G Cb (G P0 a3)))))))))))))) Yu
lemma fL:U ic du 12 [fs,fv,fp,fq]:=c4 fr (N (E (E (H b3)))) fT (c0 (O (F (I (I a4)))) fU)
lemma eU:U ic du 12 [fs,fv,fq]:=c4 fp (N (I (E (H b3)))) fK (c0 (N (I (I (I a4)))) fL)
lemma dQ:U ic du 12 [fs,fq]:=c4 fv (N (E (E (E b3)))) eT (c0 (O (I (I (I a4)))) eU)
lemma aP:U ic du 12 [fs]:=c4 fq (N (F (F (E b3)))) dP (c0 (N (H (I (I a4)))) dQ)
lemma aQ:U ic du 12 []:=c4 fs (N (H (E (H b3)))) aO (c0 (O (H (I (I a4)))) aP)
lemma W3:V ic du 12:=i1 aQ
lemma oB:U c8 es 14 es:=g7 g4 g8 (N (E (I (I a4)))) (Y (O (H (F (I a4)))) W3)
lemma W4:V jk dt 11:=a8 (O (E (I (I a4)))) B6
lemma oC:U c8 ef 14 ef:=g7 g4 g8 (N (F (H (I a4)))) (Y (O (E (F (F a9)))) W4)
lemma oD:d4 ua 6:=x8 (N (H (E j2))) (G V3 a3) (H (I p7))
lemma B8:d4 nz 5:=d9 (a8 (O (F (H (I a4)))) (c5 V3))
lemma P1:V kv dz 9:=a8 (N (I (H (I a4)))) B7
lemma W5:V sg dz 8:=a8 (O (I (H (I a4)))) I2
lemma x5:d4 lv 5:=d9 (a8 (N (H (H (I a4)))) (c5 w6))
set_option maxHeartbeats 0 in
lemma Xt:a5 jj tn te gn gy pd 11 [] Fg ef=true:=by decide +kernel
lemma aX:U jj ef 11 []:=b5 (b8 (F (H b7)) (F (F (F f0)))) (G (Y (O (E (H (H a9)))) P1) (G (Y (O (E (H (H a9)))) G9) (G (Y (O (E (H (H a9)))) N6) (G (Y (O (E (H (H a9)))) z3) (G (Y (O (E (H (H a9)))) N9) (G (Y (O (E (H (H a9)))) W5) (G (Y (O (E (H (H a9)))) W0) (G (Y (O (E (H (H a9)))) I2) (G (Y (O (E (H (H a9)))) I3) (G (Y (O (E (H (H a9)))) O0) (G (Y (O (E (F (F a9)))) v8) (G (X 3070 x5) a3)))))))))))) Xt
lemma dT:U jj eo 11 [63]:=b5 (b8 (F (H b7)) (I (F (F f0)))) (G (Y (O (H (H (I a4)))) P1) (G (Y (O (H (H (I a4)))) G9) (G H3 (G (Y (O (H (H (I a4)))) z3) (G (Y (O (H (H (I a4)))) N9) (G (Y (O (H (H (I a4)))) W5) (G (Y (O (H (H (I a4)))) W0) (G (Y (O (H (H (I a4)))) I2) (G (Y (O (H (H (I a4)))) I3) (G (Y (O (H (H (I a4)))) O0) (G (X 3055 x5) a3))))))))))) (E (I p7))
set_option maxHeartbeats 0 in
lemma Yq:a5 jj tn te gn gy pd 11 [63,ft] Hv es=true:=by decide +kernel
lemma eX:U jj es 11 [63,ft]:=b5 (b8 (F (H b7)) (H (F (F f0)))) (G (Y (N (E (F (I a4)))) P1) (G (Y (N (E (F (I a4)))) G9) (G (Y (N (E (F (I a4)))) N6) (G (Y (N (E (F (I a4)))) z3) (G (Y (N (E (F (I a4)))) N9) (G (Y (N (E (F (I a4)))) W5) (G (Y (N (E (F (I a4)))) W0) (G (Y (N (E (F (I a4)))) I2) (G (Y (N (E (F (I a4)))) I3) (G (Y (N (E (F (I a4)))) O0) (G (Y (O (H (F (I a4)))) O4) (G (X 3069 x5) a3)))))))))))) Yq
set_option maxHeartbeats 0 in
lemma Yr:a5 jj tn te gn im 0x258628a48a4924921 11 [63,4032,ft] Hw dz=true:=by decide +kernel
lemma eY:U jj dz 11 [63,4032,ft]:=b5 (b8 (F (H b7)) (E (F (F f0)))) (G P1 (G G9 (G N6 (G z3 (G N9 (G W5 (G W0 (G I2 (G I3 (G O0 (G (X 3071 x5) a3))))))))))) Yr
lemma dU:U jj dz 11 [63,ft]:=c4 4032 (N (E (H (I a4)))) eX (c0 (O (E (H (I a4)))) eY)
lemma aY:U jj dz 11 [63]:=c4 ft (N (F (E (I a4)))) dT (c0 (O (F (E (I a4)))) dU)
lemma aZ:U jj dz 11 []:=c4 63 (N (I (E (I a4)))) aX (c0 (O (E (F (F a4)))) aY)
lemma Cc:V jj dz 11:=i1 aZ
lemma oE:V vc dz 12:=e6 (O (H (E j2))) (G Cc a3) (F (H p7))
lemma oF:U c8 dz 14 dz:=g7 g4 g8 (O (I (E (I a4)))) oE
lemma I4:d4 nr 7:=d9 (a8 (N (H (E (I a4)))) (c5 y7))
lemma W6:V ql ee 4:=a8 (O (H (E (I a4)))) s0
lemma W7:V rk ee 4:=a8 (N (E (E (I a4)))) H0
lemma W8:V mi ee 8:=a8 (O (E (E (I a4)))) P8
lemma P2:V pc ee 9:=a8 (N (F (F (H a4)))) Bg
lemma Qd:V pt ea 8:=a8 (O (F (F (H a4)))) P8
set_option maxHeartbeats 0 in
lemma iT:a5 wg 54026880 201625920 fy 32 32 9 [] Ma ea=true:=by decide +kernel
lemma oG:V wg ea 9:=e6 (N (E (E j2))) (G Qd a3) iT
lemma W9:V qk ee 9:=a8 (N (I (F (H a4)))) oG
lemma Qu:V nt fc 7:=a8 (O (I (F (H a4)))) O3
set_option maxHeartbeats 0 in
lemma Xr:a5 io s4 ry gb gy pe 11 [] Fe fc=true:=by decide +kernel
lemma aR:U io fc 11 []:=b5 (b8 (N (I (H b7))) (F (I (F f0)))) (G (X 3551 I4) (G (X 3551 I1) (G (Y (N (H (F (H a4)))) H8) (G (Y (N (H (F (H a4)))) H7) (G (Y (N (H (F (H a4)))) W6) (G (Y (N (H (F (H a4)))) W7) (G (Y (N (H (F (H a4)))) H6) (G (Y (N (H (F (H a4)))) W8) (G (Y (N (H (F (H a4)))) H9) (G (Y (N (H (F (H a4)))) P2) (G (Y (N (H (F (H a4)))) W9) (G Qu a3)))))))))))) Xr
lemma dR:U io er 11 [fr]:=b5 (b8 (N (I (H b7))) (I (I (F f0)))) (G (X 3999 I4) (G (X 3999 I1) (G (Y (O (H (F (H a4)))) H8) (G (Y (O (H (F (H a4)))) H7) (G (Y (O (H (F (H a4)))) W6) (G (Y (O (H (F (H a4)))) W7) (G (Y (O (H (F (H a4)))) H6) (G (Y (O (H (F (H a4)))) W8) (G (Y (O (H (F (H a4)))) H9) (G (Y (O (H (F (H a4)))) P2) (G (Y (O (H (F (H a4)))) W9) (G By a3)))))))))))) (I (H p7))
set_option maxHeartbeats 0 in
lemma Yo:a5 io s4 ry gb gy 0x8618629269a69a4863 11 [fs,fr] Ht fj=true:=by decide +kernel
lemma eV:U io fj 11 [fs,fr]:=b5 (b8 (N (I (H b7))) (H (I (F f0)))) (G (X 3807 I4) (G (X 3807 I1) (G (Y (N (E (F (H a4)))) Rx) (G (Y (O (E (F (H a4)))) H8) (G (Y (O (E (F (H a4)))) H7) (G (Y (O (E (F (H a4)))) W6) (G (Y (O (E (F (H a4)))) W7) (G (Y (O (E (F (H a4)))) H6) (G (Y (O (E (F (H a4)))) W8) (G (Y (O (E (F (H a4)))) H9) (G (Y (O (E (F (H a4)))) P2) (G (Y (O (E (F (H a4)))) W9) a3)))))))))))) Yo
set_option maxHeartbeats 0 in
lemma Yp:a5 io s4 ry gb im 0x218618a49a69a6863 11 [fs,fp,fr] Hu ee=true:=by decide +kernel
lemma eW:U io ee 11 [fs,fp,fr]:=b5 (b8 (N (I (H b7))) (E (I (F f0)))) (G (X 4063 I4) (G (X 4063 I1) (G H8 (G H7 (G W6 (G W7 (G H6 (G W8 (G H9 (G P2 (G W9 a3))))))))))) Yp
lemma dS:U io ee 11 [fs,fr]:=c4 fp (N (F (I (H a4)))) eV (c0 (O (F (I (H a4)))) eW)
lemma aS:U io ee 11 [fr]:=c4 fs (N (I (I (H a4)))) dR (c0 (O (I (I (H a4)))) dS)
lemma aT:U io ee 11 []:=c4 fr (N (H (I (H a4)))) aR (c0 (N (I (F (H a9)))) aS)
lemma P3:V io ee 11:=i1 aT
lemma oH:U c8 fc 14 fc:=g7 g4 g8 (O (H (I (H a4)))) (Y (N (H (F (H a4)))) P3)
lemma oI:U c8 fa 14 fa:=g7 g4 g8 (N (E (I (H a4)))) (Y (O (E (I (H a4)))) H1)
lemma oJ:U c8 et 14 et:=g7 g4 g8 (N (F (H (H a4)))) (Y (O (F (E (E a9)))) G5)
lemma oK:U c8 en 14 en:=g7 g4 g8 (O (F (H (H a4)))) (Y (N (E (I (E a9)))) G5)
lemma oL:U c8 ey 14 ey:=g7 g4 g8 (N (I (H (H a4)))) (Y (N (F (I (I a4)))) W3)
lemma oM:U c8 ev 14 ev:=g7 g4 g8 (O (I (H (H a4)))) (Y (N (H (E (E a9)))) G5)
lemma oN:U c8 dy 14 dy:=g7 g4 g8 (N (H (H (H a4)))) G5
lemma oO:U c8 fj 14 fj:=g7 g4 g8 (O (H (H (H a4)))) (Y (O (E (F (H a4)))) P3)
lemma oP:U c8 fe 14 fe:=g7 g4 g8 (N (E (H (H a4)))) (Y (O (F (I (I b3)))) H1)
lemma oQ:U c8 fh 14 fh:=g7 g4 g8 (O (E (H (H a4)))) (Y (O (I (I (I b3)))) B6)
lemma oR:U c8 eh 14 eh:=g7 g4 g8 (N (F (E (H a4)))) (Y (O (E (E (F a9)))) O5)
lemma oS:U c8 eg 14 eg:=g7 g4 g8 (O (F (E (H a4)))) (Y (N (E (F (E b3)))) O5)
lemma oT:U c8 el 14 el:=g7 g4 g8 (N (I (E (H a4)))) (Y (N (I (I (E a9)))) O5)
lemma oU:U c8 dw 14 dw:=g7 g4 g8 (O (I (E (H a4)))) O5
lemma oV:U c8 (B 3935) 14 (B 3935):=g7 g4 g8 (N (H (E (H a4)))) (Y (O (H (E (H a4)))) P3)
lemma oW:U c8 ez 14 ez:=g7 g4 g8 (N (E (E (H a4)))) (Y (O (E (E (H a4)))) H1)
lemma Qe:V vs ec 8:=a8 (N (F (F (E a4)))) D4
lemma oX:V 174762 ec 6:=a8 (O (F (F (E a4)))) E1
set_option maxHeartbeats 0 in
lemma iU:a5 tf 27263529 671352896 ik 0 0 7 [] Mb dt=true:=by decide +kernel
lemma Qf:V tf dt 7:=e6 (O (E (E j2))) a3 iU
lemma oY:V 732695232 ec 7:=a8 (N (I (F (E a4)))) Qf
lemma Qg:V vb dt 7:=e6 (F (F o2)) (G C1 (G (X 4094 x3) a3)) (H (H p7))
lemma oZ:V 715655850 ec 7:=a8 (O (I (F (E a4)))) Qg
lemma pA:V 9318435 dt 6:=a8 (N (H (F (E a4)))) O9
set_option maxHeartbeats 0 in
lemma iV:a5 rz 11018921 432194 fy ij 0x8e2862 9 [] Md dt=true:=by decide +kernel
lemma pB:V rz dt 9:=e6 (I (F o2)) (G E0 (G Qg (G pA (G (X 4094 D1) a3)))) iV
lemma pC:V rz ec 9:=a8 (O (H (F (E a4)))) pB
set_option maxHeartbeats 0 in
lemma iW:a5 lw 61350569 vn gb im 0x218e39248a69a28a2 11 [] Me ec=true:=by decide +kernel
lemma P4:V lw ec 11:=e6 (H (F o2)) (G U8 (G D4 (G U7 (G Rv (G Ot (G Qe (G oX (G kO (G oY (G oZ (G pC a3))))))))))) iW
lemma pD:U c8 (B 3959) 14 (B 3959):=g7 g4 g8 (N (E (F (E a4)))) (Y (O (E (F (E a4)))) P4)
lemma pE:U c8 ex 14 ex:=g7 g4 g8 (N (F (I (E a4)))) (Y (O (F (I (E a4)))) P4)
lemma pF:U c8 eu 14 eu:=g7 g4 g8 (N (I (I (E a4)))) (Y (N (I (E (E b3)))) P4)
lemma pG:U c8 ff 14 ff:=g7 g4 g8 (O (I (I (E a4)))) (Y (N (H (I (E a4)))) P4)
lemma pH:V ve ec 12:=e6 (E (F o2)) (G P4 a3) (E (H p7))
lemma pI:U c8 ec 14 ec:=g7 g4 g8 (O (H (I (E a4)))) pH
lemma pJ:U c8 er 14 er:=g7 g4 g8 (N (E (I (E a4)))) (Y (O (H (F (H a4)))) P3)
lemma pK:U c8 ek 14 ek:=g7 g4 g8 (O (E (I (E a4)))) (Y (N (F (H (E a4)))) H1)
lemma pL:U c8 fg 14 fg:=g7 g4 g8 (O (F (H (E a4)))) (Y (N (I (H (E a4)))) B6)
lemma pM:U c8 ep 14 ep:=g7 g4 g8 (O (I (H (E a4)))) (Y (N (H (H (E a4)))) Bx)
lemma pN:U c8 em 14 em:=g7 g4 g8 (O (H (H (E a4)))) (Y (N (H (F (I a4)))) W3)
lemma pO:U c8 ej 14 ej:=g7 g4 g8 (N (E (H (E a4)))) (Y (N (I (H (E b3)))) W4)
lemma pP:U ib er 9 []:=b5 (b8 (O (I (H b7))) (F (H (F f0)))) (G By a3) (F (E p7))
lemma pQ:V 27262977625 em 8:=a8 (O (E (H (E a4)))) Bl
lemma pR:U ib em 9 [fw]:=b5 (b8 (O (I (H b7))) (I (H (F f0)))) (G pQ a3) (I (E p7))
lemma pS:V kd ej 7:=a8 (N (F (E (E a4)))) J6
lemma pT:U ib ej 9 [4032,fw]:=b5 (b8 (O (I (H b7))) (H (H (F f0)))) (G pS a3) (H (E p7))
lemma bV:U ib ek 9 [63,4032,fw]:=b5 (b8 (O (I (H b7))) (E (H (F f0)))) (G (Y (O (F (E (E a4)))) D2) (G Pw a3)) (E (E p7))
set_option maxHeartbeats 0 in
lemma Ya:a5 ib rl qh fy 32 36 9 [63,4032,ft,fw] Fw dv=true:=by decide +kernel
lemma bW:U ib dv 9 [63,4032,ft,fw]:=b5 (b8 (O (I (H b7))) (F (E (F f0)))) (G D2 a3) Ya
lemma pU:U ib dv 9 [63,4032,fw]:=c4 ft (O (H (H (E b3)))) bV (c0 (N (I (E (E a4)))) bW)
lemma pV:U ib dv 9 [4032,fw]:=c4 63 (O (I (H (E b3)))) pT (c0 (O (I (E (E a4)))) pU)
lemma pW:U ib dv 9 [fw]:=c4 4032 (N (H (E (E a4)))) pR (c0 (O (H (E (E a4)))) pV)
lemma pX:U ib dv 9 []:=c4 fw (N (E (E (E a4)))) pP (c0 (O (E (E (E a4)))) pW)
lemma Cd:V ib dv 9:=i1 pX
lemma pY:V lz dt 8:=a8 (N (F (F (F c7)))) J4
lemma Qh:V gr dt 9:=e6 (b8 (F (F b7)) (I (E (F f0)))) (G H2 (G X9 (G (X 4094 r5) (G pY a3)))) (F (F p8))
lemma Qi:V kf dv 9:=a8 (O (F (F (F c7)))) Qh
lemma Ce:V ng dv 9:=a8 (N (I (F (F c7)))) Ow
lemma I5:d4 sd 6:=d9 (a8 (O (I (F (F c7)))) (c5 nG))
lemma X5:V nz ed 6:=a8 (N (H (F (F c7)))) v9
lemma cE:U jt ed 8 []:=b5 (b8 (H (H b7)) (H (E (F f0)))) (G (X 2047 x3) (G (X 2047 r4) (G (X 2047 q2) (G X5 (G (X 2047 I5) a3))))) (I (F p8))
lemma eJ:U jt dv 8 [fu]:=b5 (b8 (H (H b7)) (E (E (F f0)))) (G (X 4031 x3) (G (X 4031 r4) (G v9 (G (X 4031 B8) (G (X 4031 I5) a3))))) (H (F p8))
set_option maxHeartbeats 0 in
lemma Yl:a5 jt 9986209 399686 gm ii ow 8 [fs,fu] Hm Z=true:=by decide +kernel
lemma eK:U jt Z 8 [fs,fu]:=b5 (b8 (H (H b7)) (F (F (I f0)))) (G (c5 x3) (G (c5 r4) (G (c5 q2) (G (c5 B8) (G (c5 I5) a3))))) Yl
lemma cF:U jt Z 8 [fu]:=c4 fs (O (E (E (F a4)))) eJ (c0 (O (H (F (F c7)))) eK)
lemma cG:U jt Z 8 []:=c4 fu (N (E (F (F c7)))) cE (c0 (O (E (F (F c7)))) cF)
lemma X0:d4 jt 8:=d9 (i1 cG)
lemma B9:d4 kp 8:=d9 (a8 (N (F (I (F c7)))) (c5 X0))
lemma D7:d4 oj 7:=d9 (a8 (O (F (I (F c7)))) (c5 y7))
lemma D8:d4 ol 5:=d9 (a8 (N (I (I (F c7)))) (c5 w6))
lemma X1:d4 jg 5:=d9 (a8 (O (I (I (F c7)))) (c5 q2))
lemma pZ:d4 11717420 6:=d9 (a8 (N (H (I (F c7)))) (c5 oD))
lemma Cf:d4 lq 5:=d9 (a8 (O (H (I (F c7)))) (c5 J7))
set_option maxHeartbeats 0 in
lemma iX:a5 tz 3540017185 56438755350 gb ij 0x8638e1 9 [] Mk Z=true:=by decide +kernel
lemma qA:d4 tz 9:=x8 (F (I o2)) (G Bf (G Cf (G u6 (G M9 a3)))) iX
lemma Cg:d4 td 9:=d9 (a8 (N (E (I (F c7)))) (c5 qA))
lemma dX:U gi fd 11 []:=b5 (b8 (N (E (H b7))) (I (F (I f0)))) (G (Y (O (E (I (F c7)))) Cc) a3) (E (F p8))
set_option maxHeartbeats 0 in
lemma Yi:a5 gi jy ju gg ii 0x268a4963 11 [fq] Hc dx=true:=by decide +kernel
lemma dY:U gi dx 11 [fq]:=b5 (b8 (N (E (H b7))) (H (F (I f0)))) (G (X 4091 D7) (G (X 4091 x5) (G (X 4091 V2) (G P8 (G Pq a3))))) Yi
lemma aH:U gi dx 11 []:=c4 fq (N (F (H (F c7)))) dX (c0 (O (F (E (H a9)))) dY)
lemma dK:U gi dz 11 [fz]:=b5 (b8 (N (E (H b7))) (E (F (I f0)))) (G Cc a3) (F (I p8))
set_option maxHeartbeats 0 in
lemma Ym:a5 gi jy ju gg jd 0x268619659628a2 11 [fz,fq] Hq dy=true:=by decide +kernel
lemma eP:U gi dy 11 [fz,fq]:=b5 (b8 (N (E (H b7))) (F (I (I f0)))) (G (X 3583 B9) (G (X 3583 N8) (G (X 3583 O6) (G (X 3583 x4) (G (X 3583 D9) (G (X 3583 t1) (G (X 3583 Cg) (G G4 (G Py a3))))))))) Ym
lemma Cl:V tc dt 8:=a8 (O (F (H (F c7)))) V5
lemma cR:U oh ej 9 []:=b5 (I (I o2)) (G (Y (N (I (H (E b3)))) O9) (G (Y (N (I (H (E b3)))) E3) (G (X 4030 u6) (G (X 4030 w6) (G (Y (N (I (H (E b3)))) Cl) (G (Y (O (F (H (E b3)))) E1) (G (Y (O (F (H (E b3)))) Ox) a3))))))) (I (I p8))
lemma cS:U oh dt 9 [fs]:=b5 (H (I o2)) (G O9 (G E3 (G (X 4094 u6) (G (X 4094 w6) (G Cl a3))))) (H (I p8))
lemma cT:U oh dt 9 []:=c4 fs (O (H (F (I b3)))) cR (c0 (O (H (I (I a4)))) cS)
lemma rU:V oh dt 9:=i1 cT
lemma Qr:V wh dw 9:=a8 (N (I (H (F c7)))) rU
lemma fG:U gi dw 11 [fz,fr,fq]:=b5 (b8 (N (E (H b7))) (I (I (I f0)))) (G Qr a3) (E (I p8))
lemma gD:U gi ej 11 [fz,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (H (I (I f0)))) (G (Y (N (I (H (E b3)))) Bi) a3) (F (H p8))
lemma gE:U gi dv 11 [63,fz,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (E (I (I f0)))) (G O2 a3) (I (H p8))
lemma fR:U gi dv 11 [fz,fp,fr,fq]:=c4 63 (O (I (H (E b3)))) gD (c0 (O (I (H (F c7)))) gE)
set_option maxHeartbeats 0 in
lemma Xn:a5 kp 295698985 675548240 gm ip 0x238e3 9 [] Eu ei=true:=by decide +kernel
lemma Jd:V kp ei 9:=e6 (E (I o2)) (G (X 2045 x4) (G (X 2045 y9) (G (X 2045 X1) a3))) Xn
lemma gF:U gi ei 11 [fz,fs,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (F (H (I f0)))) (G Jd a3) (H (H p8))
lemma gN:U gi fk 11 [4032,fz,fs,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (I (H (I f0)))) (G (X 2046 D7) (G (X 2046 x4) (G (X 2046 D9) (G (Y (N (H (H (F c7)))) E3) (G (Y (N (H (H (F c7)))) Ov) (G (Y (N (H (H (F c7)))) Pl) (G (Y (N (H (H (F c7)))) Qf) a3))))))) (E (H p8))
lemma T8:V so ed 8:=a8 (O (H (H (F c7)))) Qc
lemma Qq:V jg ea 6:=a8 (N (E (H (F c7)))) z5
lemma gT:U gi fm 11 [63,4032,fz,fs,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (H (H (I f0)))) (G (X 2031 G3) (G (X 2031 w6) (G (X 2031 x4) (G (X 2031 V2) (G (Y (N (F (I (F b3)))) T8) (G (Y (O (E (H (F c7)))) Qq) a3)))))) (F (E p8))
set_option maxHeartbeats 0 in
lemma Yx:a5 gi jy ju gg il s3 11 [63,4032,fz,ft,fs,fp,fr,fq] Iz fl=true:=by decide +kernel
lemma gX:U gi fl 11 [63,4032,fz,ft,fs,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (E (H (I f0)))) (G (X 2039 B9) (G (X 2039 D7) (G (X 2039 x5) (G (X 2039 X1) (G (X 2039 y9) (G (X 2039 pZ) (G (Y (N (F (E (F c7)))) Pk) a3))))))) Yx
set_option maxHeartbeats 0 in
lemma Yy:a5 gi jy ju gg ke 0x8a49659638a3 11 [63,4032,fz,ga,ft,fs,fp,fr,fq] Ja ed=true:=by decide +kernel
lemma gY:U gi ed 11 [63,4032,fz,ga,ft,fs,fp,fr,fq]:=b5 (b8 (N (E (H b7))) (F (E (I f0)))) (G (X 2047 G3) (G (X 2047 B9) (G (X 2047 D7) (G (X 2047 x5) (G (X 2047 w6) (G (X 2047 x4) (G (X 2047 I5) (G T8 a3)))))))) Yy
lemma gU:U gi ed 11 [63,4032,fz,ft,fs,fp,fr,fq]:=c4 ga (O (F (E (F c7)))) gX (c0 (N (I (E (F c7)))) gY)
lemma gO:U gi ed 11 [63,4032,fz,fs,fp,fr,fq]:=c4 ft (O (I (E (F c7)))) gT (c0 (N (H (E (F c7)))) gU)
lemma gG:U gi ed 11 [4032,fz,fs,fp,fr,fq]:=c4 63 (O (H (E (F c7)))) gN (c0 (N (E (E (F c7)))) gO)
lemma fZ:U gi ed 11 [fz,fs,fp,fr,fq]:=c4 4032 (O (E (E (F c7)))) gF (c0 (N (F (F (I c7)))) gG)
lemma gH:U gi dt 11 [fz,fs,fp,fr,fq,fu]:=b5 (b8 (N (E (H b7))) (I (E (I f0)))) (G Bi a3) (I (E p8))
lemma gL:U gi ea 11 [63,fz,fs,fp,fr,fq,fu]:=b5 (b8 (N (E (H b7))) (H (E (I f0)))) (G Qd a3) (H (E p8))
set_option maxHeartbeats 0 in
lemma Yv:a5 gi jy ju gg il s3 11 [63,fz,ft,fs,fp,fr,fq,fu] Iv eb=true:=by decide +kernel
lemma gR:U gi eb 11 [63,fz,ft,fs,fp,fr,fq,fu]:=b5 (b8 (N (E (H b7))) (E (E (I f0)))) (G (X 4087 B9) (G (X 4087 D7) (G (X 4087 x5) (G (X 4087 D8) (G (X 4087 t1) (G O1 (G Pk a3))))))) Yv
set_option maxHeartbeats 0 in
lemma Yw:a5 gi jy ju gg vi vh 11 [63,fz,ga,ft,fs,fp,fr,fq,fu] Iw Z=true:=by decide +kernel
lemma gS:U gi Z 11 [63,fz,ga,ft,fs,fp,fr,fq,fu]:=b5 (b8 (N (E (H b7))) (F (F (H f0)))) (G (c5 G3) (G (c5 D3) (G (c5 B9) (G (c5 N8) (G (c5 O6) (G (c5 x5) (G (c5 D8) (G (c5 X1) (G (c5 y9) (G (c5 w6) (G (c5 x4) (G (c5 D9) (G (c5 r3) (G (c5 I5) (G (c5 V2) (G (c5 Cg) a3)))))))))))))))) Yw
lemma gM:U gi Z 11 [63,fz,ft,fs,fp,fr,fq,fu]:=c4 ga (O (F (F (I c7)))) gR (c0 (N (I (F (I c7)))) gS)
lemma gI:U gi Z 11 [63,fz,fs,fp,fr,fq,fu]:=c4 ft (N (F (F (F a4)))) gL (c0 (O (I (F (I c7)))) gM)
lemma gA:U gi Z 11 [fz,fs,fp,fr,fq,fu]:=c4 63 (N (E (F (F a4)))) gH (c0 (N (H (F (I c7)))) gI)
lemma fS:U gi Z 11 [fz,fs,fp,fr,fq]:=c4 fu (N (E (F (F c7)))) fZ (c0 (O (H (F (I c7)))) gA)
lemma fH:U gi Z 11 [fz,fp,fr,fq]:=c4 fs (O (E (E (F a4)))) fR (c0 (N (E (F (I c7)))) fS)
lemma eQ:U gi Z 11 [fz,fr,fq]:=c4 fp (O (F (F (I a4)))) fG (c0 (O (E (F (I c7)))) fH)
lemma dL:U gi Z 11 [fz,fq]:=c4 fr (N (I (F (I a4)))) eP (c0 (N (F (I (I c7)))) eQ)
lemma aI:U gi Z 11 [fz]:=c4 fq (O (E (E (I b3)))) dK (c0 (O (F (I (I c7)))) dL)
lemma aJ:U gi Z 11 []:=c4 fz (N (H (F (F a4)))) aH (c0 (O (H (F (F b3)))) aI)
lemma Qj:d4 gi 11:=d9 (i1 aJ)
lemma Ch:d4 kd 5:=d9 (a8 (N (I (I (I c7)))) (c5 w3))
lemma Qk:d4 uc 5:=d9 (a8 (O (I (I (I c7)))) (c5 Ch))
lemma cL:U gl dw 8 []:=b5 (b8 (F (I b7)) (I (F (H f0)))) (G (X 3839 t1) (G (X 3839 w3) (G (X 3839 r5) (G (X 3839 r4) (G (X 3839 w4) (G Bj a3)))))) (E (E p8))
lemma eN:U gl dt 8 [fp]:=b5 (b8 (F (I b7)) (H (F (H f0)))) (G (X 4094 t1) (G (X 4094 w3) (G (X 4094 r5) (G (X 4094 r4) (G (X 4094 w4) a3))))) (F (F p9))
lemma fE:U gl ea 8 [63,fp]:=b5 (b8 (F (I b7)) (E (F (H f0)))) (G (X 4079 t1) (G (X 4079 w3) (G (X 4079 r5) (G (X 4079 r4) (G (X 4079 w4) a3))))) (I (F p9))
lemma fP:U gl eb 8 [63,ft,fp]:=b5 (b8 (F (I b7)) (F (I (H f0)))) (G (X 4087 t1) (G (X 4087 w3) (G (X 4087 r5) (G (X 4087 r4) (G (X 4087 w4) (G U9 (G O1 a3))))))) (H (F p9))
lemma fQ:U gl Z 8 [63,ga,ft,fp]:=b5 (b8 (F (I b7)) (I (I (H f0)))) (G (c5 t1) (G (c5 w3) (G (c5 r5) (G (c5 r4) (G (c5 w4) a3))))) (E (F p9))
lemma fF:U gl Z 8 [63,ft,fp]:=c4 ga (O (F (F (I c7)))) fP (c0 (N (H (I (I c7)))) fQ)
lemma eO:U gl Z 8 [63,fp]:=c4 ft (N (F (F (F a4)))) fE (c0 (O (H (I (I c7)))) fF)
lemma cM:U gl Z 8 [fp]:=c4 63 (N (E (F (F a4)))) eN (c0 (N (E (I (I c7)))) eO)
lemma cN:U gl Z 8 []:=c4 fp (O (F (F (I a4)))) cL (c0 (N (I (F (I a9)))) cM)
lemma Ci:d4 gl 8:=d9 (i1 cN)
lemma I6:d4 jl 8:=d9 (a8 (O (E (I (I c7)))) (c5 Ci))
lemma I7:d4 km 8:=d9 (a8 (N (F (H (I c7)))) (c5 I6))
lemma eB:U gk ew 11 []:=b5 (b8 (O (E (H b7))) (H (I (H f0)))) (G Bp a3) (F (I p9))
lemma eC:U gk ee 11 [fq]:=b5 (b8 (O (E (H b7))) (E (I (H f0)))) (G P2 a3) (I (I p9))
lemma aK:U gk ee 11 []:=c4 fq (N (E (H (F a4)))) eB (c0 (O (F (E (H a9)))) eC)
lemma dM:U gk dz 11 [fw]:=b5 (b8 (O (E (H b7))) (F (H (H f0)))) (G I3 a3) (H (I p9))
lemma eR:U gk ec 11 [fw,fq]:=b5 (b8 (O (E (H b7))) (I (H (H f0)))) (G D4 a3) (E (I p9))
lemma fX:U gk fh 11 [fw,fv,fq]:=b5 (b8 (O (E (H b7))) (H (H (H f0)))) (G (Y (O (I (I (I b3)))) B6) a3) (F (H p9))
lemma fY:U gk dw 11 [ga,fw,fv,fq]:=b5 (b8 (O (E (H b7))) (E (H (H f0)))) (G Ry a3) (I (H p9))
lemma fI:U gk dw 11 [fw,fv,fq]:=c4 ga (N (H (H (I b3)))) fX (c0 (O (F (H (I c7)))) fY)
lemma Zk:U gr en 9 []:=n9 [] (Y (N (E (I (E a9)))) D0)
lemma Zl:U gr eh 9 [fr]:=b5 (b8 (F (F b7)) (F (E (H f0)))) (G Je a3) (H (H p9))
lemma cA:U gr ex 9 [fp,fr]:=b5 (b8 (F (F b7)) (I (E (H f0)))) (G (Y (N (I (H (I c7)))) I0) (G (X 3963 w7) (G (Y (N (I (H (I c7)))) J1) (G (Y (O (F (I (E a4)))) D4) a3)))) (E (H p9))
lemma eH:U gr ep 9 [fv,fp,fr]:=b5 (b8 (F (F b7)) (H (E (H f0)))) (G (Y (N (H (H (E a4)))) I0) (G (X 4027 w7) (G (Y (N (H (H (E a4)))) J1) (G Pv (G (Y (O (I (H (I c7)))) N0) a3))))) (F (E p9))
set_option maxHeartbeats 0 in
lemma Yk:a5 gr nx mu fy ip 0x228e2 9 [fs,fv,fp,fr] Hk dx=true:=by decide +kernel
lemma eI:U gr dx 9 [fs,fv,fp,fr]:=b5 (b8 (F (F b7)) (E (E (H f0)))) (G I0 (G (X 4091 w7) (G J1 a3))) Yk
lemma cB:U gr dx 9 [fv,fp,fr]:=c4 fs (N (H (H (I c7)))) eH (c0 (O (H (E (E b3)))) eI)
lemma Zm:U gr dx 9 [fp,fr]:=c4 fv (O (H (H (I c7)))) cA (c0 (O (E (E (E b3)))) cB)
lemma Zn:U gr dx 9 [fr]:=c4 fp (O (F (F (I a9)))) Zl (c0 (O (E (F (I b3)))) Zm)
lemma Zo:U gr dx 9 []:=c4 fr (N (E (H (I c7)))) Zk (c0 (N (I (F (H a9)))) Zn)
lemma Jf:V gr dx 9:=i1 Zo
lemma fV:U gk dx 11 [fw,fv,fp,fq]:=b5 (b8 (O (E (H b7))) (F (F (E f0)))) (G Jf a3) (I (E p9))
lemma gB:U gk ea 11 [fz,fw,fv,fp,fq]:=b5 (b8 (O (E (H b7))) (I (F (E f0)))) (G Bg a3) (H (E p9))
lemma gJ:U gk eb 11 [fz,ft,fw,fv,fp,fq]:=b5 (b8 (O (E (H b7))) (H (F (E f0)))) (G B6 a3) (E (E p9))
lemma gP:U gk dt 11 [fz,ga,ft,fw,fv,fp,fq]:=b5 (b8 (O (E (H b7))) (E (F (E f0)))) (G Qh a3) (F (F q0))
lemma gV:U gk dy 11 [63,fz,ga,ft,fw,fv,fp,fq]:=b5 (b8 (O (E (H b7))) (F (I (E f0)))) (G G5 a3) (I (F q0))
lemma Qp:V wi dv 6:=a8 (O (E (H (I c7)))) C0
lemma gZ:U gk dv 11 [63,fz,ga,ft,fw,fv,fp,fr,fq]:=b5 (b8 (O (E (H b7))) (I (I (E f0)))) (G (X 4031 I4) (G (X 4031 I7) (G E1 (G Qp a3)))) (H (F q0))
set_option maxHeartbeats 0 in
lemma Yz:a5 gk kk js fx gy 0x9a59639659659628e3 11 [63,fz,ga,ft,fw,fs,fv,fp,fr,fq] Jc Z=true:=by decide +kernel
lemma hE:U gk Z 11 [63,fz,ga,ft,fw,fs,fv,fp,fr,fq]:=b5 (b8 (O (E (H b7))) (H (I (E f0)))) (G (c5 I4) (G (c5 U3) (G (c5 I7) (G (c5 U6) (G (c5 Q1) (G (c5 y8) (G (c5 w8) (G (c5 w7) (G (c5 B5) (G (c5 r5) (G (c5 J7) (G (c5 O8) a3)))))))))))) Yz
lemma gW:U gk Z 11 [63,fz,ga,ft,fw,fv,fp,fr,fq]:=c4 fs (O (E (E (F a4)))) gZ (c0 (N (F (E (I c7)))) hE)
lemma gQ:U gk Z 11 [63,fz,ga,ft,fw,fv,fp,fq]:=c4 fr (N (I (F (I a4)))) gV (c0 (O (F (E (I c7)))) gW)
lemma gK:U gk Z 11 [fz,ga,ft,fw,fv,fp,fq]:=c4 63 (N (E (F (F a4)))) gP (c0 (N (I (E (I c7)))) gQ)
lemma gC:U gk Z 11 [fz,ft,fw,fv,fp,fq]:=c4 ga (O (F (F (I c7)))) gJ (c0 (O (I (E (I c7)))) gK)
lemma fW:U gk Z 11 [fz,fw,fv,fp,fq]:=c4 ft (N (F (F (F a4)))) gB (c0 (N (H (E (I c7)))) gC)
lemma fJ:U gk Z 11 [fw,fv,fp,fq]:=c4 fz (N (H (F (F a4)))) fV (c0 (O (H (E (I c7)))) fW)
lemma eS:U gk Z 11 [fw,fv,fq]:=c4 fp (O (F (F (I a4)))) fI (c0 (N (E (E (I c7)))) fJ)
lemma dN:U gk Z 11 [fw,fq]:=c4 fv (N (F (F (I a4)))) eR (c0 (O (E (E (I c7)))) eS)
lemma aL:U gk Z 11 [fw]:=c4 fq (O (E (E (I b3)))) dM (c0 (N (F (F (H c7)))) dN)
lemma aM:U gk Z 11 []:=c4 fw (O (F (F (H c7)))) aK (c0 (O (E (E (E a4)))) aL)
lemma Ql:d4 gk 11:=d9 (i1 aM)
lemma qB:V mi dv 8:=a8 (N (I (F (H c7)))) O2
lemma qC:V vd eo 8:=e6 (F (H o2)) (G H3 a3) (E (F q0))
lemma qD:V 31146116928 er 8:=a8 (O (I (F (H c7)))) qC
lemma qE:U ia er 9 []:=b5 (b8 (F (E b7)) (E (I (E f0)))) (G qD a3) (F (I q0))
lemma Cj:V ji dv 6:=a8 (N (H (F (H c7)))) v9
lemma qF:U ia fg 9 [fw]:=b5 (b8 (F (E b7)) (F (H (E f0)))) (G (Y (O (H (F (H c7)))) Cj) (G (Y (N (I (H (E a4)))) Bq) (G (X 4023 U6) a3))) (I (I q0))
lemma qG:U ia em 9 [ga,fw]:=b5 (b8 (F (E b7)) (I (H (E f0)))) (G (Y (O (I (E (E b3)))) Cj) (G (Y (N (H (F (I a4)))) x6) a3)) (H (I q0))
lemma qH:V ji ek 7:=a8 (N (E (F (H c7)))) H3
lemma qI:U ia ek 9 [4032,ga,fw]:=b5 (b8 (F (E b7)) (H (H (E f0)))) (G qH a3) (E (I q0))
lemma Qm:V ko dv 6:=a8 (O (E (F (H c7)))) v9
set_option maxHeartbeats 0 in
lemma iY:a5 ia pw pa gz 2080 2210 9 [4032,ga,ft,fw] Mq dv=true:=by decide +kernel
lemma qJ:U ia dv 9 [4032,ga,ft,fw]:=b5 (b8 (F (E b7)) (E (H (E f0)))) (G Cj (G Qm a3)) iY
lemma qK:U ia dv 9 [4032,ga,fw]:=c4 ft (O (H (H (E b3)))) qI (c0 (N (F (I (H c7)))) qJ)
lemma qL:U ia dv 9 [ga,fw]:=c4 4032 (N (H (E (E a4)))) qG (c0 (O (F (I (H c7)))) qK)
lemma qM:U ia dv 9 [fw]:=c4 ga (N (I (I (H c7)))) qF (c0 (O (I (I (H c7)))) qL)
lemma qN:U ia dv 9 []:=c4 fw (N (E (E (E a4)))) qE (c0 (O (E (E (E a4)))) qM)
lemma qO:V ia dv 9:=i1 qN
lemma qP:V jl dv 9:=a8 (N (H (I (H c7)))) Cd
abbrev Jj:=m1 c8 lr Mr dv
abbrev hQ:=M3 c8 lr nh gc ke
abbrev jK:List i2:=[⟨0,Nat.sub 0x9258a2924924 (f7 Jj),Jj⟩]
lemma iZ:jK.all (hQ 14)=true:=by decide +kernel
lemma qQ:U c8 dv 14 dv:=Q4 (b8 (O (E (F b7))) (F (E (E f0)))) (G Cd (G (X 4031 I1) (G Qi (G Ce (G (X 4031 Qj) (G (X 4031 Ql) (G qB (G qP a3)))))))) iZ
lemma qR:U c8 ee 14 ee:=g7 g4 g8 (O (H (I (H c7)))) P3
lemma qS:U c8 ea 14 ea:=g7 g4 g8 (N (E (I (H c7)))) H1
lemma qT:V 59992965175 eb 11:=a8 (O (E (I (H c7)))) B6
lemma qU:V ty eb 12:=e6 (I (H o2)) (G qT a3) (F (H q0))
lemma qV:U c8 eb 14 eb:=g7 g4 g8 (N (F (H (H c7)))) qU
lemma qW:U c8 dx 14 dx:=g7 g4 g8 (O (F (H (H c7)))) Bx
lemma qX:U c8 du 14 du:=g7 g4 g8 (N (I (H (H c7)))) W3
lemma qY:U c8 dt 14 dt:=g7 g4 g8 (O (I (H (H c7)))) W4
lemma P5:d4 lc 5:=d9 (a8 (N (H (H (H c7)))) (c5 q2))
lemma Qn:d4 191406 7:=d9 (a8 (O (H (H (H c7)))) (c5 y7))
lemma cU:U jp du 8 []:=b5 (b8 (N (E (F b7))) (I (E (E f0)))) (G (X 4093 x3) (G (X 4093 y9) (G (X 4093 w3) (G G6 a3)))) (I (H q0))
set_option maxHeartbeats 0 in
lemma Yd:a5 jp 61342377 vo gz ip 0x228a2 8 [4032] Gl Z=true:=by decide +kernel
lemma cV:U jp Z 8 [4032]:=b5 (b8 (N (E (F b7))) (H (E (E f0)))) (G (c5 x3) (G (c5 y9) (G (c5 w3) a3))) Yd
lemma cW:U jp Z 8 []:=c4 4032 (N (I (F (F a4)))) cU (c0 (N (I (I (E b3)))) cV)
lemma X2:d4 jp 8:=d9 (i1 cW)
lemma X3:d4 qd 8:=d9 (a8 (N (E (H (H c7)))) (c5 X2))
lemma qZ:d4 48330365805 9:=d9 (a8 (O (E (H (H c7)))) (c5 Cg))
lemma X4:V ia du 8:=e6 (b8 (F (E b7)) (E (E (E f0)))) (G (X 4093 t1) (G x6 a3)) (H (H q0))
lemma Ck:V ia dw 8:=a8 (N (F (E (H c7)))) X4
lemma rA:V 57811619840 ed 8:=a8 (O (F (E (H c7)))) Ck
lemma Qo:V iz ed 8:=a8 (N (I (E (H c7)))) Ck
lemma rB:U gv ed 10 []:=b5 (b8 (N (I (E b7))) (N (F (F f1)))) (G rA (G Qo a3)) (E (H q0))
lemma rC:V 31632773120 dy 8:=a8 (O (I (E (H c7)))) X4
lemma rD:U gv dy 10 [fu]:=b5 (b8 (N (I (E b7))) (N (O (F (F f1))))) (G Ru (G rC a3)) (F (E q0))
lemma rE:U gv dw 10 [fr,fu]:=b5 (b8 (N (I (E b7))) (O (O (F (F f1))))) (G Cr (G Ck a3)) (I (E q0))
lemma rF:U gv dv 10 [fp,fr,fu]:=b5 (b8 (N (I (E b7))) (F (I (F f1)))) (G Qp (G Qm a3)) (H (E q0))
lemma rG:V iz ee 8:=a8 (N (H (E (H c7)))) X4
lemma rH:U gv ee 10 [fs,fp,fr,fu]:=b5 (b8 (N (I (E b7))) (I (I (F f1)))) (G rG a3) (E (E q0))
lemma rI:U gv ea 10 [fw,fs,fp,fr,fu]:=b5 (b8 (N (I (E b7))) (H (I (F f1)))) (G Qq a3) (F (F q1))
lemma rJ:U gv dz 10 [ft,fw,fs,fp,fr,fu]:=b5 (b8 (N (I (E b7))) (E (I (F f1)))) (G z3 (G (X 3071 x5) a3)) (I (F q1))
lemma cJ:U gv du 10 [ft,fw,fs,fp,fr,fq,fu]:=b5 (b8 (N (I (E b7))) (F (H (F f1)))) (G (X 4093 y9) (G (X 4093 P5) (G (X 4093 Cf) (G (X 4093 y8) (G (X 4093 D8) (G X4 a3)))))) (H (F q1))
set_option maxHeartbeats 0 in
lemma Yc:a5 gv mj ln gx ii 0x24924924 10 [4032,ft,fw,fs,fp,fr,fq,fu] Ge Z=true:=by decide +kernel
lemma cK:U gv Z 10 [4032,ft,fw,fs,fp,fr,fq,fu]:=b5 (b8 (N (I (E b7))) (I (H (F f1)))) (G (c5 y9) (G (c5 P5) (G (c5 Cf) (G (c5 y8) (G (c5 D8) a3))))) Yc
lemma rK:U gv Z 10 [ft,fw,fs,fp,fr,fq,fu]:=c4 4032 (N (I (F (F a4)))) cJ (c0 (O (H (E (H c7)))) cK)
lemma rL:U gv Z 10 [ft,fw,fs,fp,fr,fu]:=c4 fq (O (E (E (I b3)))) rJ (c0 (N (E (E (H c7)))) rK)
lemma rM:U gv Z 10 [fw,fs,fp,fr,fu]:=c4 ft (N (F (F (F a4)))) rI (c0 (O (E (E (H c7)))) rL)
lemma rN:U gv Z 10 [fs,fp,fr,fu]:=c4 fw (O (F (F (H c7)))) rH (c0 (N (F (F (E c7)))) rM)
lemma rO:U gv Z 10 [fp,fr,fu]:=c4 fs (O (E (E (F a4)))) rF (c0 (O (F (F (E c7)))) rN)
lemma rP:U gv Z 10 [fr,fu]:=c4 fp (O (F (F (I a4)))) rE (c0 (N (I (F (E c7)))) rO)
lemma rQ:U gv Z 10 [fu]:=c4 fr (N (I (F (I a4)))) rD (c0 (O (I (F (E c7)))) rP)
lemma rR:U gv Z 10 []:=c4 fu (N (E (F (F c7)))) rB (c0 (O (E (F (F c7)))) rQ)
lemma rS:d4 gv 10:=d9 (i1 rR)
lemma rT:U ix dy 10 []:=b5 (b8 (O (I (E b7))) (H (H (F f1)))) (G Bz (G D0 a3)) (E (F q1))
lemma rV:U ix dw 10 [fr]:=b5 (b8 (O (I (E b7))) (E (H (F f1)))) (G Qr a3) (F (I q1))
lemma rW:U ix ec 10 [fp,fr]:=b5 (b8 (O (I (E b7))) (F (E (F f1)))) (G Ca (G D4 a3)) (I (I q1))
lemma rX:U ix dv 10 [fv,fp,fr]:=b5 (b8 (O (I (E b7))) (I (E (F f1)))) (G W1 (G O2 a3)) (H (I q1))
lemma bT:U ix eb 10 [fs,fv,fp,fr]:=b5 (b8 (O (I (E b7))) (H (E (F f1)))) (G (X 4087 D3) (G (X 4087 r5) (G Pg (G (X 4087 t1) (G (X 4087 W2) (G O1 a3)))))) (E (I q1))
lemma bU:U ix Z 10 [ga,fs,fv,fp,fr]:=b5 (b8 (O (I (E b7))) (E (E (F f1)))) (G (c5 D3) (G (c5 r5) (G (c5 Ci) (G (c5 t1) (G (c5 W2) a3))))) (F (H q1))
lemma rY:U ix Z 10 [fs,fv,fp,fr]:=c4 ga (O (F (F (I c7)))) bT (c0 (N (H (F (E c7)))) bU)
lemma rZ:U ix Z 10 [fv,fp,fr]:=c4 fs (O (E (E (F a4)))) rX (c0 (O (H (E (E b3)))) rY)
lemma sA:U ix Z 10 [fp,fr]:=c4 fv (N (F (F (I a4)))) rW (c0 (O (E (E (E b3)))) rZ)
lemma sB:U ix Z 10 [fr]:=c4 fp (O (F (F (I a4)))) rV (c0 (O (E (F (I b3)))) sA)
lemma sC:U ix Z 10 []:=c4 fr (N (I (F (I a4)))) rT (c0 (N (I (F (H a9)))) sB)
lemma sD:d4 ix 10:=d9 (i1 sC)
lemma sE:d4 io 10:=d9 (a8 (O (H (F (E c7)))) (c5 sD))
lemma sF:V si ed 9:=a8 (N (E (F (E c7)))) Ce
lemma sG:U gp ed 11 []:=b5 (b8 (N (H (E b7))) (F (F (I f1)))) (G (X 2047 V4) (G (X 2047 X3) (G (X 2047 I6) (G Qo (G s1 (G sF a3)))))) (I (H q1))
lemma sH:V os dz 7:=a8 (O (E (F (E c7)))) U5
lemma Qs:V ng du 8:=e6 (H (H o2)) (G (X 4093 r4) (G G6 a3)) (H (H q1))
lemma sI:V si dz 8:=a8 (N (F (I (E c7)))) Qs
set_option maxHeartbeats 0 in
lemma jA:a5 vf 329777833 675548242 gb ig 0x8628a18e2 10 [] Ni dz=true:=by decide +kernel
lemma sJ:V vf dz 10:=e6 (E (H o2)) (G (X 3071 I8) (G z3 (G (X 3071 B9) (G sH (G U5 (G sI a3)))))) jA
lemma sK:U jk dz 10 []:=b5 (F (E o2)) (G Pi a3) (E (H q1))
lemma sL:V jk dz 10:=i1 sK
lemma sM:U gp dz 11 [fu]:=b5 (b8 (N (H (E b7))) (I (F (I f1)))) (G sJ (G sL a3)) (F (E q1))
lemma Qt:V iz dv 9:=a8 (O (F (I (E c7)))) qO
lemma sN:V oz dv 10:=e6 (I (E o2)) (G Qt a3) (I (E q1))
lemma sO:V oz dy 10:=a8 (N (I (I (E c7)))) sN
lemma sP:U gp dy 11 [fq,fu]:=b5 (b8 (N (H (E b7))) (H (F (I f1)))) (G J5 (G sO a3)) (H (E q1))
lemma sQ:V jk dv 10:=e6 (H (E o2)) (G Cd a3) (E (E q1))
lemma sR:U gp dv 11 [fr,fq,fu]:=b5 (b8 (N (H (E b7))) (E (F (I f1)))) (G Qt (G sQ a3)) (F (F o8))
set_option maxHeartbeats 0 in
lemma jB:a5 gp lf kl fx ij 0x9228a2 11 [fs,fr,fq,fu] Np ee=true:=by decide +kernel
lemma sS:U gp ee 11 [fs,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (F (I (I f1)))) (G (X 4063 V4) (G (X 4063 I6) (G (X 4063 I7) (G Pb a3)))) jB
lemma sT:V 869007411 ea 8:=a8 (O (I (I (E c7)))) U8
lemma sU:U gp ea 11 [fw,fs,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (I (I (I f1)))) (G sT a3) (I (F o8))
lemma sV:U gp eb 11 [ft,fw,fs,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (H (I (I f1)))) (G Po a3) (H (F o8))
lemma sW:U gp du 11 [ga,ft,fw,fs,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (E (I (I f1)))) (G D5 a3) (E (F o8))
lemma sX:V 37590141155 ec 8:=a8 (N (H (I (E c7)))) U7
lemma sY:U gp ec 11 [4032,ga,ft,fw,fs,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (F (H (I f1)))) (G sX a3) (F (I o8))
lemma bK:U gp dt 11 [4032,ga,ft,fw,fs,fv,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (I (H (I f1)))) (G (X 4094 I6) (G (X 4094 X3) (G (X 4094 I7) (G (X 4094 X2) (G (X 4094 I8) (G (X 4094 P5) (G (X 4094 Qk) (G (X 4094 Ch) (G (X 4094 B9) (G W4 a3)))))))))) (I (I o8))
set_option maxHeartbeats 0 in
lemma Xy:a5 gp lf kl fx jd 0x229659638a28a2 11 [63,4032,ga,ft,fw,fs,fv,fr,fq,fu] Fp Z=true:=by decide +kernel
lemma bM:U gp Z 11 [63,4032,ga,ft,fw,fs,fv,fr,fq,fu]:=b5 (b8 (N (H (E b7))) (H (H (I f1)))) (G (c5 I6) (G (c5 X3) (G (c5 I7) (G (c5 X2) (G (c5 I8) (G (c5 P5) (G (c5 Qk) (G (c5 Ch) (G (c5 B9) a3))))))))) Xy
lemma sZ:U gp Z 11 [4032,ga,ft,fw,fs,fv,fr,fq,fu]:=c4 63 (N (E (F (F a4)))) bK (c0 (O (H (I (E c7)))) bM)
lemma tA:U gp Z 11 [4032,ga,ft,fw,fs,fr,fq,fu]:=c4 fv (N (F (F (I a4)))) sY (c0 (N (E (I (E c7)))) sZ)
lemma tB:U gp Z 11 [ga,ft,fw,fs,fr,fq,fu]:=c4 4032 (N (I (F (F a4)))) sW (c0 (O (E (I (E c7)))) tA)
lemma tC:U gp Z 11 [ft,fw,fs,fr,fq,fu]:=c4 ga (O (F (F (I c7)))) sV (c0 (N (F (H (E c7)))) tB)
lemma tD:U gp Z 11 [fw,fs,fr,fq,fu]:=c4 ft (N (F (F (F a4)))) sU (c0 (O (F (H (E c7)))) tC)
lemma tE:U gp Z 11 [fs,fr,fq,fu]:=c4 fw (O (F (F (H c7)))) sS (c0 (N (I (H (E c7)))) tD)
lemma tF:U gp Z 11 [fr,fq,fu]:=c4 fs (O (E (E (F a4)))) sR (c0 (O (I (H (E c7)))) tE)
lemma tG:U gp Z 11 [fq,fu]:=c4 fr (N (I (F (I a4)))) sP (c0 (N (H (H (E c7)))) tF)
lemma tH:U gp Z 11 [fu]:=c4 fq (O (E (E (I b3)))) sM (c0 (O (H (H (E c7)))) tG)
lemma tI:U gp Z 11 []:=c4 fu (N (E (F (F c7)))) sG (c0 (O (E (F (F c7)))) tH)
lemma tJ:d4 gp 11:=d9 (i1 tI)
lemma tK:V qy ex 8:=a8 (N (E (H (E c7)))) Qa
lemma tL:U gj ex 9 []:=b5 (b8 (N (E (I b7))) (E (H (I f1)))) (G tK a3) (H (I o8))
lemma tM:V uq fc 8:=e6 (N (E (E o2))) (G Qu a3) (E (I o8))
lemma tN:V qy fd 8:=a8 (O (E (H (E c7)))) tM
lemma tO:U gj fd 9 [fv]:=b5 (b8 (N (E (I b7))) (F (E (I f1)))) (G tN a3) (F (H o8))
lemma tP:U gj en 9 [fv,fq]:=b5 (b8 (N (E (I b7))) (I (E (I f1)))) (G Qv a3) (I (H o8))
lemma jC:a5 vv 301998728 134317074 iy 32 34 8 [] Ny eo=true:=by decide +kernel
lemma tQ:V vv eo 8:=e6 (O (E (E o2))) (G (X 3055 G8) a3) jC
lemma tR:V 234939278 eh 8:=a8 (N (F (E (E c7)))) tQ
lemma tS:U gj eh 9 [fv,fr,fq]:=b5 (b8 (N (E (I b7))) (H (E (I f1)))) (G tR a3) (H (H o8))
set_option maxHeartbeats 0 in
lemma jD:a5 gj kz la fy ip uv 9 [fv,fp,fr,fq] Oa dx=true:=by decide +kernel
lemma tT:U gj dx 9 [fv,fp,fr,fq]:=b5 (b8 (N (E (I b7))) (E (E (I f1)))) (G X7 (G (X 4091 w8) (G (X 4091 w7) a3))) jD
lemma tU:U gj dx 9 [fv,fr,fq]:=c4 fp (O (F (F (I a9)))) tS (c0 (O (F (E (E c7)))) tT)
lemma tV:U gj dx 9 [fv,fq]:=c4 fr (N (E (H (I c7)))) tP (c0 (N (I (E (E c7)))) tU)
lemma tW:U gj dx 9 [fv]:=c4 fq (N (F (H (F c7)))) tO (c0 (O (I (E (E c7)))) tV)
lemma tX:U gj dx 9 []:=c4 fv (O (H (H (I c7)))) tL (c0 (O (E (I (F a4)))) tW)
lemma Qw:V gj dx 9:=i1 tX
lemma Qx:V gj ea 9:=a8 (N (H (E (E c7)))) Qw
lemma X6:d4 sn 5:=d9 (a8 (O (H (E (E c7)))) (c5 V3))
set_option maxHeartbeats 0 in
lemma jE:a5 ir s8 sp fy 2080 2274 9 [] Ob fo=true:=by decide +kernel
lemma tY:U ir fo 9 []:=b5 (b8 (O (H (E b7))) (N (F (H f1)))) (G (Y (N (H (I (F b3)))) X5) (G (X 2043 X6) a3)) jE
lemma tZ:U ir ex 9 [fu]:=b5 (b8 (O (H (E b7))) (N (O (F (H f1))))) (G (Y (N (I (H (I c7)))) I0) (G (X 3963 B8) a3)) (E (H o8))
lemma uA:U ir eh 9 [fv,fu]:=b5 (b8 (O (H (E b7))) (O (O (F (H f1))))) (G Qy a3) (F (E o8))
lemma uB:V jc ep 7:=a8 (N (E (E (E c7)))) Pu
lemma uC:U ir ep 9 [fv,fp,fu]:=b5 (b8 (O (H (E b7))) (F (I (H f1)))) (G uB a3) (I (E o8))
set_option maxHeartbeats 0 in
lemma jF:a5 ir s8 sp fy ip uv 9 [fs,fv,fp,fu] Of dx=true:=by decide +kernel
lemma uD:U ir dx 9 [fs,fv,fp,fu]:=b5 (b8 (O (H (E b7))) (I (I (H f1)))) (G I0 (G (X 4091 B8) (G (X 4091 w6) a3))) jF
lemma uE:U ir dx 9 [fv,fp,fu]:=c4 fs (N (H (H (I c7)))) uC (c0 (O (E (E (E c7)))) uD)
lemma uF:U ir dx 9 [fv,fu]:=c4 fp (O (F (F (I a9)))) uA (c0 (F (F k4)) uE)
lemma uG:U ir dx 9 [fu]:=c4 fv (O (H (H (I c7)))) tZ (c0 (N (I (F k4))) uF)
lemma uH:U ir dx 9 []:=c4 fu (O (I (F k4))) tY (c0 (O (E (F (F c7)))) uG)
lemma Cm:V ir dx 9:=i1 uH
lemma uI:V 973319866 ea 9:=a8 (N (H (F k4))) Cm
lemma uJ:U gw ea 10 []:=b5 (b8 (N (E (E b7))) (H (I (H f1)))) (G Qx (G uI a3)) (H (E o8))
lemma uK:V sk dx 9:=a8 (O (H (F k4))) Cm
lemma uL:U gw dx 10 [ft]:=b5 (b8 (N (E (E b7))) (E (I (H f1)))) (G Qw (G uK a3)) (E (E o8))
lemma uM:U gw dt 10 [fz,ft]:=b5 (b8 (N (E (E b7))) (F (H (H f1)))) (G V5 (G Cl a3)) (F (F o9))
lemma uN:U gw ed 10 [63,fz,ft]:=b5 (b8 (N (E (E b7))) (I (H (H f1)))) (G Oy a3) (I (F o9))
lemma uO:U gw du 10 [63,fz,ft,fu]:=b5 (b8 (N (E (E b7))) (H (H (H f1)))) (G D6 a3) (H (F o9))
lemma uQ:U gw dz 10 [63,4032,fz,ft,fu]:=b5 (b8 (N (E (E b7))) (E (H (H f1)))) (G P1 a3) (E (F o9))
lemma uR:U gw dw 10 [63,4032,fz,ft,fq,fu]:=b5 (b8 (N (E (E b7))) (F (E (H f1)))) (G V8 a3) (F (I o9))
lemma uS:U gw dy 10 [63,4032,fz,ft,fp,fq,fu]:=b5 (b8 (N (E (E b7))) (I (E (H f1)))) (G Pz a3) (I (I o9))
lemma uV:U gj ea 8 []:=n9 [] (Sc (by decide) (Qx))
lemma uW:U gj du 8 [ft]:=n9 [ft] (Sc (by decide) (D6))
lemma cC:U gj dx 8 [4032,ft]:=b5 (b8 (N (E (I b7))) (H (E (H f1)))) (G (X 4091 O8) (G (X 4091 w7) (G (X 4091 w8) (G Ou a3)))) (H (I o9))
lemma eL:U gj dt 8 [4032,fz,ft]:=b5 (b8 (N (E (I b7))) (E (E (H f1)))) (G (X 4094 O8) (G (X 4094 w7) (G (X 4094 w8) (G V5 a3)))) (E (I o9))
lemma eM:U gj Z 8 [63,4032,fz,ft]:=b5 (b8 (N (E (I b7))) (F (F (E f1)))) (G (c5 O8) (G (c5 w7) (G (c5 w8) a3))) (F (H o9))
lemma cD:U gj Z 8 [4032,fz,ft]:=c4 63 (N (E (F (F a4)))) eL (c0 (N (E (F k4))) eM)
lemma uX:U gj Z 8 [4032,ft]:=c4 fz (N (H (F (F a4)))) cC (c0 (O (E (F k4))) cD)
lemma uY:U gj Z 8 [ft]:=c4 4032 (N (I (F (F a4)))) uW (c0 (F (I k4)) uX)
lemma uZ:U gj Z 8 []:=c4 ft (N (F (F (F a4)))) uV (c0 (O (E (H (I b3)))) uY)
lemma Qz:d4 gj 8:=d9 (i1 uZ)
set_option maxHeartbeats 0 in
lemma jG:a5 gw ms mm gn 32 33 10 [63,4032,fz,ft,fp,fr,fq,fu] Oo ec=true:=by decide +kernel
lemma uT:U gw ec 10 [63,4032,fz,ft,fp,fr,fq,fu]:=b5 (b8 (N (E (E b7))) (I (F (E f1)))) (G (X 3967 Qz) a3) jG
lemma uU:d4 sk 8:=d9 (a8 (N (I (I k4))) (c5 N8))
set_option maxHeartbeats 0 in
lemma jH:a5 gw ms mm gn gy 0x8619249649249248a2 10 [63,4032,fz,ft,fv,fp,fr,fq,fu] Op Z=true:=by decide +kernel
lemma vA:U gw Z 10 [63,4032,fz,ft,fv,fp,fr,fq,fu]:=b5 (b8 (N (E (E b7))) (H (F (E f1)))) (G (c5 I8) (G (c5 Qn) (G (c5 w8) (G (c5 D9) (G (c5 B8) (G (c5 Be) (G (c5 X6) (G (c5 O8) (G (c5 G8) (G (c5 x4) (G (c5 uU) (G (c5 Qz) a3)))))))))))) jH
lemma vB:U gw Z 10 [63,4032,fz,ft,fp,fr,fq,fu]:=c4 fv (N (F (F (I a4)))) uT (c0 (O (I (I k4))) vA)
lemma vC:U gw Z 10 [63,4032,fz,ft,fp,fq,fu]:=c4 fr (N (I (F (I a4)))) uS (c0 (N (H (I k4))) vB)
lemma vD:U gw Z 10 [63,4032,fz,ft,fq,fu]:=c4 fp (O (F (F (I a4)))) uR (c0 (O (H (I k4))) vC)
lemma vE:U gw Z 10 [63,4032,fz,ft,fu]:=c4 fq (O (E (E (I b3)))) uQ (c0 (N (E (I k4))) vD)
lemma vF:U gw Z 10 [63,fz,ft,fu]:=c4 4032 (N (I (F (F a4)))) uO (c0 (O (E (I k4))) vE)
lemma vG:U gw Z 10 [63,fz,ft]:=c4 fu (N (E (F (F c7)))) uN (c0 (F (H k4)) vF)
lemma vH:U gw Z 10 [fz,ft]:=c4 63 (N (E (F (F a4)))) uM (c0 (N (H (H (E b3)))) vG)
lemma vI:U gw Z 10 [ft]:=c4 fz (N (H (F (F a4)))) uL (c0 (N (I (H k4))) vH)
lemma Za:U gw Z 10 []:=c4 ft (N (F (F (F a4)))) uJ (c0 (O (E (H (I b3)))) vI)
lemma Zb:d4 gw 10:=d9 (i1 Za)
lemma Xz:a5 gu me lg gf ij 0x8a1823 10 [] Fq ei=true:=by decide +kernel
lemma bN:U gu ei 10 []:=b5 (b8 (O (E (E b7))) (E (F (E f1)))) (G (Y (N (I (E (F b3)))) X5) (G (Y (N (I (E (F b3)))) Bh) (G (Y (N (I (E (F b3)))) T8) (G (Y (O (E (I (F b3)))) G6) a3)))) Xz
lemma bO:U gu ed 10 [4032]:=b5 (b8 (O (E (E b7))) (F (I (E f1)))) (G X5 (G Bh (G T8 a3))) (I (H o9))
lemma Zc:U gu ed 10 []:=c4 4032 (O (E (E (F c7)))) bN (c0 (N (I (I (E b3)))) bO)
lemma Zd:U gu dv 10 [fu]:=b5 (b8 (O (E (E b7))) (I (I (E f1)))) (G Qi (G Ce a3)) (H (H o9))
lemma Ze:U gu ec 10 [fs,fu]:=b5 (b8 (O (E (E b7))) (H (I (E f1)))) (G U8 (G Qe a3)) (E (H o9))
lemma Zf:V jt eg 9:=a8 (O (I (H k4))) Jd
lemma Zg:U gu eg 10 [fs,fv,fu]:=b5 (b8 (O (E (E b7))) (E (I (E f1)))) (G Zf a3) (F (E o9))
lemma Zh:d4 ir 8:=d9 (a8 (N (H (H k4))) (c5 N8))
set_option maxHeartbeats 0 in
lemma Xo:a5 gu me lg gf jd 0x23861862924924 10 [fs,fv,fp,fu] Ew du=true:=by decide +kernel
lemma Zi:U gu du 10 [fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (F (H (E f1)))) (G (X 4093 x3) (G (X 4093 B8) (G (X 4093 r4) (G (X 4093 D8) (G G6 (G Qs (G (X 4093 Zh) (G (X 4093 X0) (G (X 4093 I5) a3))))))))) Xo
lemma Zj:U gu du 10 [fs,fv,fu]:=c4 fp (N (I (E (H b3)))) Zg (c0 (O (H (H k4))) Zi)
lemma Zp:V kf dw 9:=a8 (N (E (H k4))) Jf
lemma Zq:U gu dw 10 [4032,fs,fv,fu]:=b5 (b8 (O (E (E b7))) (I (H (E f1)))) (G Zp a3) (I (E o9))
lemma Zr:V 664535079 eb 8:=a8 (O (E (H k4))) D4
lemma Zs:U gu eb 10 [4032,fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (H (H (E f1)))) (G Zr a3) (H (E o9))
lemma Zt:U gu ea 10 [4032,ga,fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (E (H (E f1)))) (G Os a3) (E (E o9))
lemma Zu:U gu dx 10 [4032,ga,ft,fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (F (E (E f1)))) (G Cm a3) (N Oq)
lemma bA:U gu dt 10 [4032,fz,ga,ft,fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (I (E (E f1)))) (G (X 4094 M9) (G (X 4094 X0) (G (X 4094 D8) (G (X 4094 X6) (G (X 4094 B8) (G (X 4094 r5) (G (X 4094 r4) (G z5 (G (X 4094 D7) (G O9 (G (X 4094 x3) a3))))))))))) (O Oq)
set_option maxHeartbeats 0 in
lemma Xu:a5 gu me lg gf ma 0x8a4924924924862 10 [63,4032,fz,ga,ft,fs,fv,fp,fu] Fi Z=true:=by decide +kernel
lemma bB:U gu Z 10 [63,4032,fz,ga,ft,fs,fv,fp,fu]:=b5 (b8 (O (E (E b7))) (H (E (E f1)))) (G (c5 M9) (G (c5 X0) (G (c5 D8) (G (c5 X6) (G (c5 x3) (G (c5 B8) (G (c5 r5) (G (c5 r4) (G (c5 q2) (G (c5 D7) a3)))))))))) Xu
lemma Zv:U gu Z 10 [4032,fz,ga,ft,fs,fv,fp,fu]:=c4 63 (N (E (F (F a4)))) bA (c0 (N (F (E k4))) bB)
lemma Zw:U gu Z 10 [4032,ga,ft,fs,fv,fp,fu]:=c4 fz (N (H (F (F a4)))) Zu (c0 (O (F (E k4))) Zv)
lemma Zx:U gu Z 10 [4032,ga,fs,fv,fp,fu]:=c4 ft (N (F (F (F a4)))) Zt (c0 (N (I (E k4))) Zw)
lemma Zy:U gu Z 10 [4032,fs,fv,fp,fu]:=c4 ga (O (F (F (I c7)))) Zs (c0 (O (I (E k4))) Zx)
lemma Zz:U gu Z 10 [4032,fs,fv,fu]:=c4 fp (O (F (F (I a4)))) Zq (c0 (N (H (E k4))) Zy)
lemma aA:U gu Z 10 [fs,fv,fu]:=c4 4032 (N (I (F (F a4)))) Zj (c0 (O (H (E k4))) Zz)
lemma aB:U gu Z 10 [fs,fu]:=c4 fv (N (F (F (I a4)))) Ze (c0 (N (E (E k4))) aA)
lemma aC:U gu Z 10 [fu]:=c4 fs (O (E (E (F a4)))) Zd (c0 (O (H (F (F c7)))) aB)
lemma aD:U gu Z 10 []:=c4 fu (N (E (F (F c7)))) Zc (c0 (O (E (F (F c7)))) aC)
lemma Jg:d4 gu 10:=d9 (i1 aD)
lemma aE:d4 41886317031 10:=d9 (a8 (O (E (E k4))) (c5 Jg))
def Bc:List J:=[⟨63,0x7fffffffffc0000000000000000007ffff,0x60070030003001c007000e0018000c00c001801c00180000000000200044000009010800871c7,0x7fffffffffc00000000000000000078e38,0x60070030003001c007000e0018000c00c001801c001ffffffffffc200044000009010800f8e38,0x60070030003001c007000e0018000c00c001801c0018000000000020004400000901080080000,qp,0,qp,0x1041041041041001041041041041041041001⟩,⟨4032,0x7ffffff800000000000000000000000007ff80000,0x7803801c003c00e003800f000e000f007001e0000000001c00f001c0040801040100200ff08008,0x7ffffff8000000000000000000000000070080000,0x7803801c003c00e003800f000e000f007001e7ffffff801c00f001c00408010401002070088008,0x7803801c003c00e003800f000e000f007001e0000000001c00f001c00408010401002000008008,ri,0,ri,0x1001000040041041041041040001041041000040040⟩,⟨0x3f000,0x3ffffff800000000000000000000000000000fff80000000,0x7801c00e003c007001c007000f000f0000000000e001e00e007000e00081002082003cf10010210,0x3ffffff800000000000000000000000000000c3080000000,0x7801c00e003c007001c007000f000f03ffffff80e001e00e007000e0008100208200c3090010210,0x7801c00e003c007001c007000f000f0000000000e001e00e007000e000810020820000010010210,qq,0,qq,0x41041041040041041040000000000001041001⟩,⟨0xfc0000,0x3ffffffffffffffc0000000000000000000000000000000fffff00000000000,0x18002001000c000800000000000000000180060030006003001800100010200430c6600000000020,0x3ffffffffffffffc0000000000000000000000000000000cf39900000000000,0x18002001000c000803ffffffffffffffc1800600300060030018001000102004cf39900000000020,0x18002001000c00080000000000000000018006003000600300180010001020040000000000000020,tb,0,tb,0x1041041041041001001040041041001040041000040⟩,⟨0x3f000000,0xffffffffffc000000000000000000000000000000000000000003ffff0000000000000000,0xe001c00000000000006001800300070006003800c003800c006000e00001c3b84108040020020400,0xffffffffffc0000000000000000000000000000000000000000023c470000000000000000,0xe001c00ffffffffffc6001800300070006003800c003800c006000e000023c474108040020020400,0xe001c00000000000006001800300070006003800c003800c006000e0000000004108040020020400,ro,0,ro,0x1041040041040041040041001041040041041000000⟩,⟨0xfc0000000,0xfffffff00000000000000000000000000000000000000000000000003ffc00000000000000000000,0xe00f000f003800e001c0078003803c007003c007003800f003de200008210080040040800,0xfffffff0000000000000000000000000000000000000000000000000021c00000000000000000000,0xfffffffe00f000f003800e001c0078003803c007003c007003800f00021e00008210080040040800,0xe00f000f003800e001c0078003803c007003c007003800f00000200008210080040040800,qr,0,qr,0x40000001001001001040041040041000000001041⟩,⟨0x41041041,0x1fff0000000fffc00000000000000000000000000000000000fffc1fc003f000000000000003f,0x8880001240444000004801100120011009002201200220124091000001c00071042204101100038,0x1fff0000000fffc00000000000000000000000000000000000fffc1e000380000000000000007,0x889fff1240444fffc04801100120011009002201200220124091fffc1e000381042204101100007,0x8880001240444000004801100120011009002201200220124091000000000001042204101100000,rn,0,rn,0x1040001041041001041041041041001040041001040⟩,⟨0x82082082,0xfffe000000ffff000000000000007fffc003fff8003fff80000000003e0003c00000700f80f80000,0x10010000000400100020008000000400000040000000000000020000400000100080081041,0xfffe000000ffff000000000000007fffc003fff8003fff80000000003c0003800000600f00f00000,0xfffe001001ffff00040010002000ffffc007fff8007fff80000000003c0003800000600f00f01041,0x10010000000400100020008000000400000040000000000000000000000000000000001041,qo,0,qo,0x1001041041041000001041041041000041001⟩,⟨0x104104104,0x1fff80003ffc0000000000000000000000000000001f8ff000000000,0x201240a20a10091028a1228240000902400048494084809408a021204420408800198c3002202082,0x1fff80003ffc0000000000000000000000000000000603c000000000,0x201240a20a10091028a122825fff89027ffc48494084809408a0212044204088000603c002202082,0x201240a20a10091028a1228240000902400048494084809408a02120442040880000000002202082,qs,0,qs,0x40040041041040041041040001000000041041001⟩,⟨0x208208208,0xfffe000000000000007ffc0000003fff0000000000003e000007f000fc0,0x410084044020802101480000052012200a0090000009042840000242084081100320008270000e00,0xfffe000000000000007ffc0000003fff0000000000000c000000f0001c0,0x410084044020802101480fffe52012200a009007ffc9042843fff2420840811000c000820f0001c0,0x410084044020802101480000052012200a0090000009042840000242084081100000008200000000,rj,0,rj,0x1001041041000041041041041001041041001040040⟩,⟨0x410410410,0xfff00000000000000000000000000000000000000000000000003fc000000000000000000,0x122429400049124a521244248845204491290492251049429112441490823c002084410404404104,0xfff00000000000000000000000000000000000000000000000001c0000000000000000000,0x1224294fff49124a52124424884520449129049225104942911244149081c0002084410404404104,0x122429400049124a5212442488452044912904922510494291124414908000002084410404404104,qt,0,qt,0x41040041000041000041001040040001040000000⟩,⟨ig,0x3fff00000000000000000000000007ffc00000000000000fc0000000007f000,0x8441120890822084800009481288448824422104882210000244888921010220cc00020808878000,0x3fff00000000000000000000000007ffc000000000000003000000000007000,0x844112089082208483fff94812884488244221048822107ffe448889210102203000020808807000,0x84411208908220848000094812884488244221048822100002448889210102200000020808800000,rh,0,rh,0x1001000040041041000040040040041041040041041⟩]
set_option maxHeartbeats 0 in
lemma Xf:Bc=m1 c8 lr Fc (B 4095):=by decide +kernel
abbrev Xl:=M3 c8 lr nh gc iv
abbrev Bd:List i2:=[⟨0,Nat.sub qn (f7 Bc),Bc⟩]
abbrev B3:=Bd.flatMap (fun s=>v5 c8 gc iv 13 (true,s))
abbrev B0:=Xd c8 lr nh gc iv 13
set_option maxHeartbeats 0 in
lemma Wu:(B3.take 3).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wv:((B3.drop 3).take 7).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ww:((B3.drop 10).take 9).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:((B3.drop 19).take 6).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wy:((B3.drop 25).take 5).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wz:((B3.drop 30).take 6).all (B0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xa:(B3.drop 36).all (B0)=true:=by decide +kernel
lemma Xi:B3.all (B0)=true:=wI Wu (Q0 Wv (Q0 Ww (Q0 Wx (Q0 Wy (Q0 Wz Xa)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Bd.all (Xl 14)=true:=Tg c8 lr nh gc iv 11 Bd (by decide +kernel) Xi
lemma aG:U c8 (B 4095) 14 (B 4095):=Sm Xf (b8 (O (E (F b7))) (E (E (E f1)))) (G (X 4095 V3) (G (X 4095 P5) (G (X 4095 Bf) (G (X 4095 Qn) (G (X 4095 D3) (G (X 4095 G3) (G (X 4095 I8) (G (X 4095 X2) (G (X 4095 X3) (G (X 4095 V4) (G (X 4095 Ci) (G (X 4095 I6) (G (X 4095 I7) (G (X 4095 qZ) (G (X 4095 O6) (G (X 4095 rS) (G (X 4095 sE) (G (X 4095 W2) (G (X 4095 tJ) (G (X 4095 Zb) (G (X 4095 aE) (G (X 4095 Jg) (G (X 4095 Ql) (G (X 4095 Qj) (G (X 4095 D1) (G (X 4095 y8) (G (X 4095 X1) (G (X 4095 J7) (G (X 4095 y9) a3))))))))))))))))))))))))))))) Xp
abbrev We:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wi:d5 c8 g5 nh gc 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vf:(v4 gc 0 0 14 [] c8 (m1 c8 g5 [] Z)).all (fun s=>We.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vj:d4 c8 14:=Vh Wi g4 Vf (G vZ (G jR (G jS (G jT (G jY (G jZ (G kA (G lD (G lL (G lM (G lX (G oB (G oC (G oF (G oH (G oI (G oJ (G oK (G oL (G oM (G oN (G oO (G oP (G oQ (G oR (G oS (G oT (G oU (G oV (G oW (G pD (G pE (G pF (G pG (G pI (G pJ (G pK (G pL (G pM (G pN (G pO (G qQ (G qR (G qS (G qV (G qW (G qX (G qY (G aG a3)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Aw g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(3552076457:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j4 c8 (Cn c8) (g6 y6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Wk i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g6 y6 i=0
      . exact Or.inl hx0
      . by_cases hx1:g6 y6 i=c8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Vn Ep (Nat.le_of_not_lt h))
 have hfin:g6 (M2 C.gates y6) C.output=g5:=by
  rw [← Wj,g6,Vs,List.map_map]
  congr 1;unfold y6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K9 (nu2:=1) (Vt C.gates hF K2.1 K2.2.1 12 y6 (Cn c8) Ep Xg hinv C.output hfin) hs (by rw [Sl];exact hN)
 rw [← K2.2.2] at hb
 exact Vj hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Xm (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (3552076457:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124728__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ay:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,11]⟩,⟨.or,[0,5]⟩,⟨.or,[6,10]⟩,⟨.or,[0,14]⟩,⟨.or,[3,7]⟩,⟨.or,[1,15]⟩,⟨.and,[12,13]⟩,⟨.or,[9,18]⟩,⟨.and,[2,8]⟩,⟨.or,[4,19]⟩,⟨.not,[15]⟩,⟨.and,[17,21]⟩,⟨.and,[16,22]⟩,⟨.or,[20,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem Xk:PEqualNP.MetaComplexity.FanInTwo Ay:=by
 intro g hg
 simp only [Ay,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124728__k15_aux
open PEqualNP.Outside.V_meta_124728__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124728__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ay, Xk, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Xm C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
