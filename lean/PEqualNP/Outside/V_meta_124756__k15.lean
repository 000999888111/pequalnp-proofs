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
namespace PEqualNP.Outside.V_meta_124756__k15_aux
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
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def Fy (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q5 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fy bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q5 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q5 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma B9 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K1 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B9 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F2 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma X3 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ez {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B9 (F2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma En {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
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
lemma Eo {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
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
lemma Ei {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m8 bop uop u un h s) (hs:q5 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using X3 (En hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using X3 (Eo hr ha hz) (ce z e)
lemma Ej {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ex {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ej i (by omega)⟩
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
lemma Ed {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F2 hb f⟩)
lemma o3 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Wy (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Wz (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Y0 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J7 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fy bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J7 bop uop false ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\J7 bop uop true ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n8 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Xf {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Yf {k j:ac} {s0 s1 i2:ad ℕ} {z1 z2:ℕ}
  (h1:q5 bop uop k s0 z1 s1) (h2:q5 bop uop j s1 z2 i2)
  (v:¬ J7 bop uop j z1 s1 z2 i2) :
  (∃ s' ⊆ s0,q5 bop uop k s' z1 i2) \/
  (z2 < z1/\∃ sm,q5 bop uop j s0 z2 sm/\q5 bop uop k sm z1 i2):=by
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
def G0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G0 xs ys)
 | _,_=>False
lemma Xe (d:W ℕ) {xs ys:W ℕ} (h:G0 xs ys) :
  G0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Yr:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G0 ys xs:=by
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
def r4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q5 bop uop false s0 z sm/\r4 bop uop un zs sm s) \/
   (0 < un/\q5 bop uop true s0 z sm/\r4 bop uop (un - 1) zs sm s)
lemma Xp {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i2:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:r4 bop uop u2 q s1 i2) :
  r4 bop uop (u1+u2) (p++q) s0 i2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yg {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i2:ad ℕ} {z:ℕ}
  (h1:r4 bop uop un p s0 s1) (h2:q5 bop uop isU s1 z i2) :
  r4 bop uop (un+isU.toNat) (p++[z]) s0 i2:=by
 apply Xp h1
 cases isU with
 | false=>exact ⟨i2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wq {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xb {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r4 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i2:ad ℕ),
   m8 bop uop u un0 e s1->r4 bop uop un1 p s1 i2 ->
   m8 bop uop (u+p.length) (un0+un1) e i2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ei hr i;have d:=ih (u+1) un0 un1 sm i2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ei hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Wt:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r4 bop uop d L f e/\q5 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Xn {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ G0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r4 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q5 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    J7 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J7 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Wt prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Yf zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        X3 (Xb hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ed w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B9 (Ez zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ex zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Ej (Wq u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:G0 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Xe prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r4 bop uop (h+n.toNat) (l++[z2]) s0 d:=Yg x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Yj {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ex h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Yr t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Xn hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aE {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aS {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma I9 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 aE L f c h1 h2
lemma n7 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 aS L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aH {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ft {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S0 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o8 (x:ℕ):c7 x 0=x % 64:=by rw[S0];simp
lemma o7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[S0,S0,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o8,o8,o8,g]
    | succ l=>rw[o7,o7,o7,h];exact f l (dc hl)
lemma l8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o8] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[o7] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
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
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma u6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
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
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o8];exact h0
    | succ l=>rw[o7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma Q2 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,c7 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o8];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o7];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ah {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n4 n
lemma Y7 (L:ℕ):n4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma J0 (L l:ℕ) (hl:l < L):c7 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[o8];omega
  | succ l =>
   rw[o7];have d:(1+64*n4 L)/64=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ws (L:ℕ):f8 L=32*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n4;rw[ih];omega
lemma Ya (L:ℕ):shiftRight (f8 L) 5=n4 L:=by
 change (f8 L)>>>5=n4 L;rw[Nat.shiftRight_eq_div_pow,Ws];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K4 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fg {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Et:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Ze {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Z0 (a b:ℕ):a<=a|||b:=by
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
lemma Y6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z0 (a&&&b) a
lemma Eu (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Y6 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fq (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma r3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J8 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ep {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Eq {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J8 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Eb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e7 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e7 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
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
     intro j l;rw[u7] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bo,bn,cm];exact p
           . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bn,cm];exact k
           . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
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
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ep av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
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
     rw[zb,Bool.eq_iff_iff,u7,u7,J8 z2];constructor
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
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
    . rcases Eq z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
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
def w6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w6 l
lemma Aa (l:W ac) (i:ℕ):(w6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w6,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w6];cases b
   . simp
   . simp;omega
lemma T1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma dJ (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.1<;>simp
lemma dI (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=w6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.2<;>simp
lemma Fe {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[dJ,Aa,Fe]
lemma t1 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dI,Aa,Fe]
lemma bA (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma bK (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma aY (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t1,t1,t1];split_ifs<;>simp
lemma bG (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t1,t1,t1];split_ifs<;>simp
lemma bB {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma aZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t1,t1]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ad (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ad (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ad (p,q)).map fun q=>(p,q))
lemma Y5 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t8 M d cells<->pq ∈ K6 M d cells:=by
 simp only[t8,K6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Ad (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Z5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t8 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Y5] at e;simp only[K6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
 ws:W J
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:J->ℕ->n6->n6
inductive e5 where
 | nil:e5
 | cons:J->ℕ->ℕ->e5->e5
inductive d4 where
 | nil:d4
 | cons:J->ac->ℕ->d4->d4
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def P0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Av {α:Type} (n:ℕ) (f:ℕ->α):P0 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i1 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A6 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma bC (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aM (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A6 ls a s=true:=by
 unfold A6;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only[g3]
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
def e6 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z9 (d:ac):c8 d []=0:=rfl
lemma n9 (d:ac) (w:J) (ws:W J):c8 d (w::ws)=(e6 d w)|||c8 d ws:=rfl
lemma z5 (d:ac) (l1 l2:W J):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z9]
 | cons x xs ih=>simp[n9,ih,bk]
lemma Z2 (d:ac) (l:W J):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z5,ih,n9,n9,z9,cs,bl]
lemma l9 (d:ac) (ws:W J) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[z9]
 | cons w ws ih=>simp[n9,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c0 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i2::_=>lor (e6 d w2) i2::e
  | _,[]=>[0]
lemma Zp (d:ac):∀ ws:W J,
  G3 d ws=match ws with | []=>[] | _::tl=>c8 d tl::G3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G3
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=c8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (c8 false ws);rw[ih]
lemma j7 (ws:W J):c0 ws=c8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c0 ws)=lor w.s1 (c8 true ws);rw[ih]
def q8:W J->n6
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q8 tl)
def f4:W J->e5
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (b4 tl) (f4 tl)
def F9 (l:n6):W J:=n6.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Y4 (ws:W J):F9 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F9 (q8 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Au (ws:W J) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma S6 (ws:W J) (k:ℕ->e5->ac) :
  Au ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c0 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d4
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f5 ck tl)
def k8 (l:d4):W J:=d4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k8 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (f5 ck tl)=w::tl;rw[ih]
def Ar (pz h:ℕ) (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S1 (pz d:ℕ) (ws:W J) (k:ℕ->d4->ac) :
  Ar pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c0 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ac (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fh (ws:W J) (k:ℕ->d4->ac) :
  Ac ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c0 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def S9 (ws:W J) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma S5 (ws:W J):∀ k,S9 ws k=k (b4 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change S9 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||d9 tl
lemma K3 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma R7 (l1 l2:W J):d9 (l1++l2)=(f6 l1&&&f6 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f6,d9]
 | cons w tl ih =>
  simp only[ci,d9,f6,K3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma R3 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,K3,ih];simp[f6,bl]
lemma Z7 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,R7,R3,ih];simp only[f6,d9,cs,Nat.and_zero];rw[bo,bl]
lemma Z8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma J1 (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W J):∀ s d k,
  t6 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t6,f6,d9]
 | cons w tl ih =>
  intro s d k;change t6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,d9,i7,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Fr (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Zg (ws:e5):∀ s d k,Fr ws s d k=t6 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m5 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w8 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w8 d w|||n5 d tl
lemma Q9 (d:ℕ) (l1 l2:W J) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Y3 (d:ℕ) (l:W J):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q9,ih];simp[n5,bl]
lemma Ym (d:ℕ) (ws:W J) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(w8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def o2 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma R6 (d:ℕ) (ws:W J):∀ e k,
  o2 d ws e k=(ws.all (m5 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o2,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o2 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o2 d tl (lor e w.a0) k) (o2 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m5,w8,n5,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K9 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Zf (d:ℕ) (ws:e5):∀ e k,K9 d ws e k=o2 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (K9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (K9 d tl (lor e w.a0) k) (K9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=t6 ws 0 0 fun _ d=>let e:=xor f d;o2 e ws 0 fun g=>beq g f
lemma K2 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m5 (d^^^d9 ws))&&beq (n5 (d^^^d9 ws) ws) d):=by
 unfold l5;rw[u9,R6];simp
def Y8 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Fr e i2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o2 d i l fun c1 =>
    o2 d j c1 fun c2 =>
    K9 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A7 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q1 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  Y8 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (l7 d)):=by
 unfold Y8;rw[u9,u9,Zg,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l7 d))|||d9 (l7 d))) =
   d9 (nw::e4 e f (l7 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (l7 d)).testBit r<;>cases (d9 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (l7 d))
 simp only[g3,Zf,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ab (ws:d4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Fd (ws:d4):∀ s d k,Ab ws s d k=t6 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (d:ℕ) (ws:d4) (e:ℕ) (k:ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Fc (d:ℕ) (ws:d4):∀ e k,z8 d ws e k=o2 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z8 d tl (lor e w.a0) k) (z8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def P6 (j m k l:ℕ) (e:J) (h i:W J) (f:d4):ac :=
 t6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t6 i s1 d1 fun i2 d2 =>
 Ab f i2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o2 d h (lor g e.s0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o2 d h (lor g e.a0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (o2 d h (lor g e.s1) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:J) (f g:W J) (e:d4) :
  P6 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e4 f g (k8 e)):=by
 unfold P6;rw[u9,u9,Fd,u9,K2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k8 e))|||d9 (k8 e))) =
   d9 (nw::d::e4 f g (k8 e)):=by
  simp only[e4,d9,f6,R7,K3,Z7,R3,h9,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f6 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f6 (k8 e)).testBit r<;>cases (d9 (k8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e4 f g (k8 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e4 f g (k8 e))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def P5 (k h g f:ℕ) (i j:W J) (e:d4):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Ab e i2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o2 d i l fun c1 =>
   o2 d j c1 fun c2 =>
   z8 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma P2 (g:ℕ) (nw:J) (e f:W J) (d:d4) :
  P5 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (k8 d)):=by
 unfold P5;rw[u9,u9,Fd,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k8 d))|||d9 (k8 d))) =
   d9 (nw::e4 e f (k8 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (k8 d)).testBit r<;>cases (d9 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (k8 d))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Ak (d:ℕ) (ws:W J)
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
lemma Fi (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ak d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m5 d w) with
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
   match f++l.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m5 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ak;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma bM (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t7 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)) false (beq z 0)
def n1 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z 0)
def n2 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)
lemma Ff {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t7 d z ws=true:=by
 unfold t7;simp only[g3,bM]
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
lemma Xc {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n1 z ws=true:=by
 unfold t7 at h;unfold n1;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Xj {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n2 d z ws=true:=by
 unfold t7 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fo (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x8 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:W J):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Al (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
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
       i6 l j fun r =>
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
     (t7 k tt ws))
    (beq (land f d) d))
  (A6 ls a.tt tt)
def C2 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Al k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J6 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (F9 l) fun m=>i6 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J9 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (F9 l) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K0 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n6) (f:W J) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (J9 o n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (J6 n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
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
def R8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n6) (i:W J) (g:ℕ):ac:=n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) r [] g)) t i g
def A0 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (l2:e5):ac :=
 let q (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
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
     (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v9 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (l1:d4):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (k8 j) fun m=>i6 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def K8 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (k8 j) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 l tt ws)
def C0 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def C1 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 t tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def Z6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d4) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (k8 j) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Z9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d4) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (k8 j) fun m=>i6 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E8 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (K5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def F1 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (K8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def Q6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d4) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (K5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def Q7 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C1 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (K8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (K5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d4) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (K8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def An (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E8 l e d pz h ws a b j f i k g tt)
       (Q6 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (Q6 l e d pz h ws a b a j f i k g tt)
       (o5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def At (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (F1 i m e d pz h ws a b k f j l g tt)
       (Q7 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (Q7 i m e d pz h ws a b a k f j l g tt)
       (o6 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Z1 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4):ac :=
 let dA:=E8 s o k pz r ws
 let dO:=F1 v s o k pz r ws
 let m (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G5 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d4):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E8 m h e pz l ws
   let drO:=F1 n m h e pz l ws
   let doA:=An m h e pz l ws
   let doO:=At n m h e pz l ws
   t6 ws 0 0 fun _ d =>
   Ak (xor m d) ws
    (Ar pz h ws fun _ p=>v9 ls doA doO p)
    (fun v1 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Z1 n m h e ls pz l ws l1d))
  (Ar pz h ws fun _ p =>
   v9 ls (o5 m h e pz true l ws) (o6 n m h e pz true l ws) p)
  (beq o m)
def J3 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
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
       (j0 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J5 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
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
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 u tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ag (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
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
       (Y8 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A0 ls za zb l2
def L6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d4):ac :=
 Bool.rec
  (v9 ls (fun a _ b _=>J3 h e d pz f ws a b)
          (fun a _ b _=>J5 i h e d pz f ws a b) j)
  (Au ws fun _ l2=>Ag i h e d ls pz f ws l2)
  (beq g h)
def L8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (Bool.rec (n1 tt ws) (n2 zb tt ws) w)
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
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 A0 ls y za l2
def S2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let d:=succ nk;Bool.rec (Bool.rec false (S9 ws fun h l0=>Bool.rec false (Bool.rec (R8 j k g e d sz ls pz f ws l0 [] 0) (K0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v3 i ws)
def S7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Au ws fun d l2=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (L8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Ac ws fun d l1d=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (G5 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Ac ws fun d m=>Bool.rec (C2 h j g d ls pz false i ws ws []) true (L6 h j g f d ls pz k ws m)) (beq sz e)) (S9 ws fun d l0=>Bool.rec false (K0 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v3 l ws)
def v8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 false d f ws,fun _ _ ws=>v4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x8 false h d f ws,fun _ _ ws=>x8 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S2 h d i g e (succ (succ k2)) ih0,S7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (v8 g d e h f k).2 ls pz ws else (v8 g d e h f k).1 ls pz ws
lemma Q4 (f e g h d k:ℕ) :
  v8 f e g h d (k+3) =
   (S2 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1,
    S7 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1
    (v8 f e g h d (k+2)).2):=by
 rfl
def A5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W h7:=if chkT then (if beq (c8 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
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
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n a.s0 a.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n b.s0 b.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W h7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W h7 :=
 let tt:=xor h a.tt
 if !A6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::post,h,d =>
  F6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p0 (f g e nk:ℕ) (p:ac×h7):W (ac×h7) :=
 let sz:=g7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 false p.2.ws) g then
   (i5 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m0 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m1 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:h7->ac) :
  (A5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases chkT<;>cases chkS<;>cases beq (c8 false c) d<;>cases l5 d c<;>simp
lemma P7 (nw a b:J) (e f d:W J) :
  c8 false (nw::a::b::e4 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma z3 (nw a:J) (e f d:W J) :
  c8 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma Yh (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (J6 l e (shiftRight e 5) pz j ws a b k (b4 f) m n (q8 f) (land a.tt b.tt))
   (i1 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J6 j0 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c8 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n1 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[i,g,m1]
lemma Yo (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (J9 g m e (shiftRight e 5) pz k ws a b l (b4 f) n o (q8 f) (lor a.tt b.tt))
   (i1 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J9 j1 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c8 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n2 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (lor a.tt b.tt) ws<;>simp[j,i,m1]
lemma Q8 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K0 i l d (shiftRight d 5) ls pz f ws (q8 m) g n =
    (i5 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[k5,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e4,bd] using Yh i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e4,bd] using Yo i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K0
  change Bool.rec (motive:=fun _=>ac) (K0 i l d (shiftRight d 5) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;exact o a g q [] n
lemma Fb (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 r) i n =
    (i5 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F7 h o d (shiftRight d 5) e sz pz l ws g a b j (b4 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i1 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F7 j0 j1 k4 e4
  simp only[f3,g3,A4,k6,Y4,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold R8
  change Bool.rec (motive:=fun _=>ac) (R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[k5,e6,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma Z4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C2 i l e j ls pz d k ws o g=true ->
    (v5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C2 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold F6;simp only[Al,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A6 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t7 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m0,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c8 false g) (c8 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c8 false g) (c8 false m)) a.a0) a.s0) l=true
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
abbrev I3 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M0 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev L9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev T2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (I3 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev T3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (O2 ls doAnd doOr a pre rest [] pre1 pre0) (O3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (I3 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev T4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (L9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A0 ls p u (f4 ws)=true ->
   (i5 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A0;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   I3 p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e8,e8,f3,f3,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O3 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A4] at h1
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
   O2 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M0 ls u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L9 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   T2 p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   T3 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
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
   T4 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q3 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i5 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A0 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A0;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I3 q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e8,e8,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O3 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O2 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M0 ls w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L9 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T2 q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T3 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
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
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T4 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i5,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma Q5 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fAnd a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fOr a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  v9 ls n o (f5 ck ws)=A0 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=I3 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,I3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=O3 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,O3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=O2 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,O2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=M0 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,M0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=L9 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,L9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=T2 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=T3 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=T4 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,T4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v9 A0;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B6 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d4) (tt:ℕ) :
  E8 j e d pz h ws a b i f k l g tt =
  o5 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E8 o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B7 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d4) (tt:ℕ) :
  F1 i k e d pz h ws a b j f l m g tt =
  o6 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold F1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma F3 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ) :
  An l e d pz h ws a ka b kb j f i k g tt =
  o5 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold An
 cases ka<;>cases kb
 . exact B6 ..
 . simp[Q6,o5,g3]
 . simp[Q6,o5,g3]
 . rfl
lemma F5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ) :
  At i m e d pz h ws a ka b kb k f j l g tt =
  o6 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold At
 cases ka<;>cases kb
 . exact B7 ..
 . simp[Q7,o6,g3]
 . simp[Q7,o6,g3]
 . rfl
lemma Er (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4) :
  Z1 g h e d ls pz f ws l1 =
  v9 ls (fun a _ b _=>E8 h e d pz f ws a b)
         (fun a _ b _=>F1 g h e d pz f ws a b) l1:=by
 unfold Z1 v9;rfl
lemma X4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d4} {tt:ℕ} :
  o5 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o5 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma X5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d4} {tt:ℕ} :
  o6 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o6 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev z7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c0 pre) (c0 mid)) (c0 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (Bool.rec (n1 tt ws) (n2 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aP (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G5 m j d (shiftRight d 5) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i1 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o5,o6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold K5 at h1 | unfold K8 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb
     first | unfold C0 at h2 | unfold C1 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) a g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) a g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb
     first | unfold C0 at h3 | unfold C1 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) b g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) b g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Z6 at h4 | unfold Z9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hc:=(P7 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(P7 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v9 ls fA fO (f5 ck' ws)=true ->
    (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[Q5 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact R2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G5
 cases n:beq (b4 ws) j
 . rw[u9];dsimp only;rw[Fi]
   cases ws.filter (fun w=>!m5 (xor j (0|||(0&&&f6 ws)|||d9 ws)) w) with
   | nil =>
    rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
     | cons u3 tl3 =>
      rw[Er];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact X4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact X5 h)
 . rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aO (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  L6 l j e (shiftRight e 5) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i5 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold L6
 cases beq (b4 ws) j
 . intro x
   rw[Q5 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>J3 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>J5 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine R2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[J3,J5] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j7] at hb m;rw[e8] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m0,m1,af,bq]
    first
    | (have hd:=P2 j (d8 e false a b) g i (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=P2 j (d8 e true a b) g i (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[S6];unfold Ag;refine R2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e8,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
      first
      | (have hd:=Q1 j (d8 e false a b) g i (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=Q1 j (d8 e true a b) g i (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aQ (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i5 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i1 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z7 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c0 i) (c0 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z7,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L8
 exact R2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z7,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z7,f3,↓reduceIte] using h))
lemma aA (f i m g e k2:ℕ) (p:ac×h7) :
  j8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v3 i p.2.ws||(p0 f g e (succ (succ k2)) p).any
    (fun q=>j8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j8 p0;simp only[s,ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[e8,S5,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Fb f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j8 p0;simp only[s,↓reduceIte,ai,ao,Q4];unfold S7;simp only[e8,S5,S6,Fh,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g7 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g7 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g7 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g7 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g7 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact aQ f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aP f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aO f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma X6 (f d g i e k2:ℕ) (ps:W (ac×h7))
  (k:ps.all (fun p=>!v3 d p.2.ws)=true)
  (j:(ps.flatMap (p0 f i e (succ (succ k2)))).all
   (fun q=>!j8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aA f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p0 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma P9 (g d f h e k2:ℕ) (rs:W h7)
  (j:rs.all (fun s=>!v3 d s.ws)=true)
  (i:(rs.flatMap (fun s=>p0 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=X6 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def q7 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def L1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:L1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  L1 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Zc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bA]
 . rw[ha.hhi,hb.hhi,aY]
 . refine ⟨t0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3,uP (h2 he).1,vP (h2 he).2,cm]
lemma bN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bK]
 . rw[ha.hhi,hb.hhi,bG]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5];rcases h2 he with h | h
   . rw[uP h,bl,z4 (by rw[bn,cm])]
   . rw[vP h,z4 (by rw[bn,cm])]
lemma bF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bB (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,aZ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t4,t1]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zn {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Fg (Y7 _) (n0 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Fg (Y7 _) (n0 hb).1;have x:a.c < 64^e.length:=(n0 ha).1;have hbc_lt:b.c < 64^e.length:=(n0 hb).1
 have j:=X7 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(S4 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t0 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 64^e.length:=t0 (t0 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Ze h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t0 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 64^e.length:=t0 (u5 ha.ha.1) (t0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zl h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,o9]
 . exact Xw h1 h2 h3 h4
 . exact Yi h1 h2 h3 h4
lemma aU (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bD (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F8 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aI (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:i9 (e7 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c8 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Wy (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (aU M e[r].1 e[r].2) (bD M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m6 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m6 (k w hw)] at j;simp[hr] at j
lemma Y1 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:i9 (e7 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c8 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wz (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma B8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 false ws=2^d.length - 1:=by
 have f:=o3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma X1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e7 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases aI M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma El {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[K2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m5;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Ym,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w8 at n;split_ifs at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
       . rw[v6 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma X8 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i9 (e7 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B8 hp m j h (Nat.le_refl _) (by omega);refine El ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l9,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    X1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact El ws j R S hR hS n q
lemma Yn {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l9,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v6 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v6 e];simp[hi]
lemma Fa {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A7 (2^d.length - 1) (c8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l9,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v6 e,v6 f];simp[hi]
    . rw[v6 e,m9 f];simp[hi]
    . rw[m9 e,v6 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold A7;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Y2 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e7 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q0 j h;simp[v4,ha]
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
     . rcases hz.1 with he | he<;>simp[v4,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[v4,e8,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q0 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v4,e8,hx,t]
lemma Ev {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e7 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x8 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Y2 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x8,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,e8,af,beq_eq] at zw;simp only[x8,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i2,
      za.toNat+o.toNat<=nb.toNat /\
      q5 (e7 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q5 (e7 M) (g2 M) o s1 z2 i2/\i2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i2,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i2,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i2,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       have zb:=j a (xs ▸ zu x (by simp));simp only[e7,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e7,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[x8,e8,af,beq_eq,h9,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e7,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x8,e8,af,beq_eq,h9,i7]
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
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma Xo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e7 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+g8 ws l=32+u+k
lemma Xz {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q6 d e k nu2 pz ws) (hle:f<=nu2) :
  q6 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q6 avM_fn d k nu pz ws)
  (z0:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Eb f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ez r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K1 g (by omega) z)
 have hfc:=Xo z2 y hl;omega
lemma Xk {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:h7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,n9,i7,bk] using hc
lemma Xl {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:h7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact Xk l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,n9,i7,bk] using hc
lemma Ys {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:h7),
   c ∈ F6 i j g f sz ls pz ws a (lor d (c8 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n9,e6,i7,bk] using hc
lemma Fj {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Wx {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q6 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c7 pz l)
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
  q6 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 64^e.length:=u5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t0 (t0 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t0 (u5 j.ha.1) (t0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,o9]
  . exact Yy h1 h2 h3 h4
  . exact Zd h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S4 h1 h2).1
 have zm:=X7 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l8 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Xh j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e7 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+c7 b.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c7 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Ep av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ek zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,En zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bo,bn,cm];exact f b p
         . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bn,cm];exact f a q
         . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Yx zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l8 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xd {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q6 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q6 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=n0 zd
 have e:=l8 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e7 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c7 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Eq (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ek t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Eo t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c7 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J8 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l8 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma X9 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold F6 at h1
    cases hp':A6 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m0,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Al,g3,A4,k6,m3]
    have p:beq (lor (c8 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l9,m6 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c8 false f) (c8 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c8 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c8 false ws|||a.s1=((c8 false f|||c8 false m)|||a.a0)|||a.s0:=by
         rw[y,z5,Z2,n9,<- Zc o];apply aw;intro j;simp only[au,e6]
         cases (c8 false f).testBit j<;>cases (c8 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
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
lemma P3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l8 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=l8 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=l8 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Es {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,h9,o9,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 64^d.length:=Y7 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K4,J0 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Eh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,h9,r6,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 false (d8 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l9]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 false (d8 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l9,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Yv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R0 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr]
lemma Wr (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,Z8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m5 ((2^e.length - 1)^^^d9 ws) w=false) :
  l5 (2^e.length - 1) (d8 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R0 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e4 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e4 k l d) ws:=by
   rw[z];unfold e4;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e4 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e4 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[Wr] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J1 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Yw ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R0 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R0 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m5 (o^^^d9 g) w=false:=by
  unfold m5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m6 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[K2]
 have zf:g.all (m5 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma F0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e4 e f d:=by
 rw[g] at hw;unfold e4;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ec {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Xy {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e4 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ec g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ec g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Xx {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e4 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,F0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Za {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i5 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G5 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (d8 e m a b::a::e4 g i d)=true \/
    l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Es ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S3 q);have hδ_or:=Es ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S3 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i1 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases u:i1 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨u,?_⟩;simp only[o5,o6,ae,↓reduceIte];apply g0 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb
     first | unfold K5 | unfold K8
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d8] using zg))
     have xm:ck a=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zx;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) a g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) a g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d8] using zg))
     have xl:ck b=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zv;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) b g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) b g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(P7 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(P7 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (d8 e m a b::a::e4 g i d)=true \/
     l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i5 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v9 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[Q5 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact Q3 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G5 M k e (shiftRight e 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold G5
 cases zb:beq (b4 ws) k
 . rw[u9];simp only[Nat.zero_or,Nat.zero_and,r6];rw[Fi]
   cases hf:ws.filter (fun w=>!m5 (k^^^d9 ws) w) with
   | nil =>
    rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F5];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (d8 e m a b::a::e4 g i d)=true \/
        l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m5 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=F0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m5 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E5 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E5 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F3,B6];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F5,B7];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Xy ze o (fun w=>!m5 (k^^^d9 ws) w) hf xh;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F3,B6];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F5,B7];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Xx ze o (fun w=>!m5 (k^^^d9 ws) w) hf;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Er];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) v
 . rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Yz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i5 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   L6 M (2^n.length - 1) guard (shiftRight guard 5) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold L6
 cases z1:beq (b4 ws) l
 . rw[Q5 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>J3 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J5 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold J3 | unfold J5
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;apply g0 g;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=P2 l (d8 guard false a b) i j (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (d8 guard true a b) i j (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[S6];unfold Ag;refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=Q1 l (d8 guard false a b) i j (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=Q1 l (d8 guard true a b) i j (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn)
lemma Zb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i5 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   L8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c0 j) (c0 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z7 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases f:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨f,?_⟩;simp only[z7,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold L8
 exact Q3 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z7,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z7,f3,↓reduceIte] using hd⟩)
lemma Yu {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:h7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(p0 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w4];exact ble_eq.mpr t
 cases nb
 . unfold j8 p0;simp only[ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[g3,A4,S5,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=succ (k+2):=by
          rw[w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Fb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j8 p0;simp only[↓reduceIte,ai,ao,Q4];unfold S7;simp only[g3,A4,S5,S6,Fh,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w4] at s
       cases j:beq (g7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at i;cases i
           have x:succ (g7 st0.ws) < succ (k+2):=by rw[w4];omega
           rcases d with hb | hu
           . left;exact Zb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact Za (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact Yz (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Zq {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d6 M n f w)
  (xx:q6 xh f (k+3) nb.toNat pz ws)
  (ue:n3 (e7 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:h7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i5 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i5 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v5 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q6 xh f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e7 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n8 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q0 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (u6 f.length pz xx.1).mp (E9 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e7 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=X8 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B8 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n8 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e7 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q6 xh f (k+2) nu_out c.pz c.ws /\
        n3 (e7 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n8 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d6 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i1 ls a.tt b.tt z=true:=bC ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n4 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bE zg xc
      . subst zw;exact bN zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Wx (nw:=nw) e zg xc zw rfl hz' ze (Xz xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q6 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E9 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have yq:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=n0 zg;have xq:=n0 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l8 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l8 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c8 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,z5,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k4
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i7,<- zw] using un
      have hfr':(if e then n2 M z ws else n1 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xc uq
       . exact Xj uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zn vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then ye else yr) =
        e6 d nw|||c8 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=n4 f.length:=Ya f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c8 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,h9,i7,r6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c8 d r) z0=true:=by simpa[beq_eq,n9] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Yn hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Xl l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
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
    . have yd:c8 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Y1 hp yb uz
         | true=>simp at hnb0
       . exact B8 hp yf yb uz va (beq_eq.mp xz)
      have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Xf zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c8 false m=z0:=fun m _ u zh =>
       Y1 hp u (zh ▸ n8 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n8 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A6 ls a.tt z=true:=aM ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a uj;have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst xw;exact bF (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=Xd (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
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
     have zf:zi&&&gd=gd:=E9 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have yq:=(u6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n0 zg
        have ub:=l8 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c8 false m=z0:=Y1 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c8 false l0)) (c8 false t)=c8 false r:=by
      simp[r,z5]
     have vk:⟨z,zi,m⟩ ∈ F6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 false l0)) r t:=by
      unfold F6;have hpor':A6 ls a.tt (xor M a.tt)=true:=by simpa[r6,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t7 M (xor M a.tt) ws=true:=by simpa[r6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c8 false l0)) (c8 false t)) a.a0 =
        e6 false nw|||c8 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e6 false nw|||c8 false r) z0=true:=by simpa[beq_eq,n9] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c8 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,n9,n9];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c8 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c8 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c8 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Ys l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ey {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q0 e d
  cases nb<;>simp[j8,v8,Fo,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j8 v8;simp only[ae,↓reduceIte];exact Y2 e (n8 d) f
   . unfold j8 v8;simp only[↓reduceIte];exact Y2 e (n8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j8 v8;simp only[ae,↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
    . unfold j8 v8;simp only[↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o3 (n8 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (u6 lanes.length pz j.1).mp (E9 t e m j (n8 d) f)
    apply Yu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fo,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zq hp t e m j d f hg;unfold p0;simp only[w4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x5 tt rest
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x6 tt rest
lemma Xr (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e)/64 =
       x5 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Xs (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e)/64 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma K7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c7 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,S0],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=X7 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+f7 e) l=c7 w.c l+g8 e l /\
   c7 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c6:ℕ:=68719476735
def g4:ℕ:=4801809954
lemma aJ:c6=2^i8 - 1:=by decide +kernel
lemma z6 (r:ℕ):c6.testBit r=decide (r < i8):=by
 rw[aJ,ax]
def Fu:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cP (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x9:W (W ac):=Fu.map cP
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Df (M:ℕ):ad ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (Df M)
def G2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x5 w.tt d)&&beq w.b (x6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def I2 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x5 w d
 let b:=x6 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma R9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G2 M e d w=true):d6 M e d w:=by
 unfold G2 at h;simp only[ah,cj,beq_eq,h9,i7,r6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Xr w.tt d
 . rw[hb];exact Xs w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w6 (J.map fun w=>w.getD i false)
lemma Zh (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v7 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Aa,Zh]
lemma Af {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ae {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Zj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Zi {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fm (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Am {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v7,v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Zj (by rw[hl _ (Af h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ae (cy h)]
lemma Zs {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v7,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Af h)];exact hi)
 . rw[Ae (cy h)];rfl
lemma aT {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=false:=by
 rw[v7,Ae (by omega)];rfl
lemma Fs {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&c6=x:=by
 apply aw;intro r;rw[ar,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Fv {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||c6=c6:=by
 apply aw;intro r;rw[au,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Aq (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x7 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Zi (w:=J.getD r []) (g:=g);rw[hl _ (Af h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fx:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w3 (gs:W Gate):ℕ:=(gs.filter fun g=>Fx g.op).length
lemma Wu (C:Circuit):w3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Zu {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j9 c6 av (g5 J i))
  (g:Gate) (hg:Aq g) :
  ∃ z,(j9 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c6 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aT hN;have m:∀ r,i8<=r->c6.testBit r=false:=fun r hr=>by rw[z6];simp;omega
 have hmk':∀ r,r < i8->c6.testBit r=true:=fun r hr=>by rw[z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fs (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fs (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fv (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fv (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def L2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma aB (gs:W Gate) :
  ∀ J,L2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[L2]
 | cons g gs ih=>intro J;show L2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aC (gs:W Gate) (hg:∀ g ∈ gs,Aq g)
  (m:g4≠0) (l:g4≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j9 c6 av (g5 J i))->∀ o,g5 (L2 gs J) o=g4 ->
   k7 (e7 c6) (g2 c6) g4 gs.length (w3 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Zu hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:w3 gs<=w3 (g::gs):=by
   unfold w3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c6 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Am hl g hi];exact d i
    exact inl (B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w3 (g::gs)=w3 gs+1:=by
     unfold w3;rw[List.filter_cons,ite_eq_left (by simp[Fx,j])];simp
    have h:w3 (g::gs) - 1=w3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bO:x9.length=i8:=by decide +kernel
lemma Fw:∀ w ∈ x9,w.length=12:=by decide +kernel
lemma J4:g4≠0/\g4≠c6/\g4&&&c6=g4:=by decide +kernel
lemma aX:(List.range 12).all (fun i =>
 let x:=g5 x9 i
 beq x 0||beq x c6||(a6.map (fun u=>land u c6)).contains x)=true:=by decide +kernel
lemma aW:w6 (Fu.map (fun p=>(4801809954:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def R5 (i j w:Nat):Nat:=P0 (Nat.pow 2 i) fun pi=>P0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1u (i j w:Nat):R5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold R5;rw[Av,Av,T1,T1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ye (i j w k:Nat) :
  (R5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1u]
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
 | (i,j)::xs,w=>R5 i j (m7 xs w)
def Z3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Z3 xs)
lemma J2 (xs:W (Nat×Nat)) (w k:Nat) :
  (m7 xs w).testBit k=w.testBit (Z3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ye i j _ k).trans (ih _)
lemma Yc (xs:W (Nat×Nat)):Function.Injective (m7 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Z3 xs).surjective k;simpa only[J2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Yb (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a&&&b)=m7 xs a&&&m7 xs b:=by
 apply aw;intro j;simp only[J2,ar]
lemma Yk (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a|||b)=m7 xs a|||m7 xs b:=by
 apply aw;intro j;simp only[J2,au]
lemma Yd (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a^^^b)=m7 xs a^^^m7 xs b:=by
 apply aw;intro j;simp only[J2,ay]
lemma Xt (xs:W (Nat×Nat)):m7 xs 0=0:=by
 apply aw;intro j;simp[J2]
lemma Xg (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e7 m) (g2 m) g k nu s ->
  k7 (e7 (m7 xs m)) (g2 (m7 xs m))
   (m7 xs g) k nu (s.image (m7 xs)):=by
 let f:=m7 xs;have fi:Function.Injective f:=Yc xs;have z0:f 0=0:=Xt xs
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
      . exact bh.mpr (inl (Yb xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Yk xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Yd xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (l6 M A)
def A3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A3 xs (am/2) else A3 xs (am/2)
def B (am:ℕ):W ℕ:=A3 a6 am
lemma Xv {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma Ew {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma aG {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Eg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (F2 hb (aG h))
lemma Xm {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Eg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R4 (L:W ℕ):∀ (am a:ℕ),a ∈ A3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Ww (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k :=
 Eg (fun a ha=>R4 a6 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e7 M) (g2 M) (g4&&&M) 1 0 zs S
lemma X0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Yj hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Yt (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def L4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def j4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t8 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (I2 e f)
def x4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:b5 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold j2 at hb;unfold b5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Yp (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x4 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G2 M (t8 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fl:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[v0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v0,ite_eq_right hc,ih,aN,aN];tauto
lemma Yq:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cO (d e:W (ℕ×ℕ)) (w:ℕ):(I2 d e w).tt=w:=rfl
lemma Zz (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I2 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cO]
lemma Fp (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j4 M d e A).map J.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Zz _ _ _
lemma Zt {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  G2 M d e (I2 d e y)=true:=by
 unfold G2 I2;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fn {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ j4 M d e A) :
  ∃ x ∈ A,w=I2 (t8 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fl _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  x4 M d f j g i K e (j4 M d e A) A=true:=by
 rw[Yp,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fp];exact Yq _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fn hw;exact Zt (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j4 M d e A).map J.tt).contains (land x M))=true
   rw[Fp]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fl _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fn hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aH ha hl
lemma Xa {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (K1 hb d (le_refl 1))
lemma Xu {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Wp {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (F2 (K1 (Ed (n8 d)) f (le_refl 1)) hS)
lemma Fk {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x4 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x4 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t8 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z5 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  R9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n8 hpor'
 have zt:l.length<=K+1:=by
  have:=o3 htr';rw[bR za,cb] at this;omega
 have xn:=Q2 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K7 j (by omega)
 have zb:=l8 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q6 (fun M'=>l6 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l6 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact E9 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E7 v j htr';rw[hl,z9] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Y5,K6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:q7 zv m o K l=true:=by
  unfold q7;simp only[yh,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E7 v j htr'
    . simp only[ai];exact B8 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact X8 v za j htr' t h
    . rfl
 have zw:L4 M zu l=true:=by
  simp only[L4,bt,h9,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Ef {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x4 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:q7 zn o j K f=true ->
   !j8 M d ze zn o K true 0 (sub j (f7 f)) f=true) :
  U M A K A:=by
 unfold x4 at zt
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t8 M d (List.range i8)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z5 M d (List.range i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g4&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xc,?_⟩
  . rw[zb];intro he;simp[he] at xk
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xo x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xf:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xn:=xo u z1;rw[zf] at xn;exact decide_eq_true xn
 have m:∀ w ∈ f,d6 M s e w:=fun w hw=>R9 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l6,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n3 (e7 M) (g2 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=n8 hpor'
 have zu:f.length<=K+1:=by
  have:=o3 htr';rw[bR g,cb] at this;omega
 have xh:=Q2 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=K7 m (by omega)
 have zc:=l8 e.length (l4 K e) (f7 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q6 (fun M'=>l6 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l6 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f7 f)&&&o=o:=by
  rw[zj];exact E9 (avM_fn:=fun M'=>l6 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=E7 r m htr';rw[hl,z9] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i8
      . by_cases za:M.testBit b=true
        . have xw:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Y5,K6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:q7 zn o j K f=true:=by
  unfold q7;simp only[yb,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact E7 r m htr'
    . simp only[ai];exact B8 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact X8 r g m htr' z h
    . rfl
 have h1:=Ey (avM_fn:=fun M'=>l6 M' A) xm xl r v K true 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !j8 M d ze zn o K true 0 (j - f7 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma P4 {M e j k g i K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ}
  (l:d0 M e j k g i K d=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (f:!q7 k g i K (j4 M e d A)=true) :
  U M A K A :=
 Ef (R1 l) hL (fun h=>by rw[h] at f;exact Bool.noConfusion f)
lemma E6 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (j4 M d e A)),j4 M d e A⟩]:W h7).all
   (fun s=>!j8 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Ef (R1 k) hL (fun _=>by simpa using i)
lemma Xi {K m:ℕ}
  (d:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (h:U c6 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n3 (e7 c6) (g2 c6) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp d x (R4 a6 m x hx);simpa[ah,h9,and_assoc] using hp
 have ht:g4&&&c6=g4:=J4.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Xm h h'
lemma a5 (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k:=Ww am h
lemma Dw {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Xa d h
lemma c9 {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma e0 {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Yt w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Xu e h
lemma k9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Wp d h
lemma g6 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=X0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def S8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ea {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ S8 M A<->x ∈ l6 M A:=by
 simp only[S8,l6,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m7 xs M) M'&&beq (m7 xs (land g4 M)) (land g4 M')&&(S8 M A).all (fun x=>(S8 M' A').contains (m7 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Xg xs M (g4&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply F2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ea.mp (e x (Ea.mpr hx))
lemma Y9:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A3
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (R4 xs (m/2) x e),Y9 xs (m/2) d.2⟩
  . exact Y9 xs (m/2) d.2
def h8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c6) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma i3 {M_sub K_sub K m:ℕ}
  (p:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (z1:a6.Nodup)
  (d:h8 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c6 (B m) K (B m):=by
 unfold h8 at d;simp only[ah,cj,beq_eq,ble_eq,h9] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&c6=g4:=J4.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp p x (R4 a6 m x hx);simpa[ah,h9,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l6,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n8 k
 have g:∀ t ∈ (B m).toFinset,j9 M_sub (l6 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Eb j z0 z zs 1 (B m).toFinset (l6 M_sub (B m)) y g;have q:(B m).Nodup:=Y9 a6 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=true)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=true)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (K1 z2 e (le_refl 1))
def F4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W h7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W h7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (c8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W h7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W h7)
       (Bool.rec (motive:=fun _=>W h7) []
        (F4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W h7) []
       (P0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W h7) []
         (P0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W h7) []
           (F4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W h7:=F4 h e K g M d (G3 true d) 0 f 0 []
lemma Zr (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma aD {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma X2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=false:=by
 rw[l9];simp only[List.any_eq_false];intro w hw;have h1:=aD (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Ee {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:c8 false ws=2^d.length - 1) :
  c8 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l9,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l9,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[X2 g r i,ax];simp[hr]
lemma Dy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c8 true (l1++l2)=2^d.length - 1) :
  lor (c8 true l1) (c8 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 true l1)|||(c8 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z5,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l9,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 true ws).testBit r=true:=by
      rw[l9,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[X2 h r j,X2 g r j,ax];simp[hr]
lemma Xq {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=Q2 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K7 n (by omega);have j:=K7 m (by simp at t;omega)
 have i:=l8 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l8 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   L4 M zb (d.reverse++l2)=true ->
   q7 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:h7) ∈
    F4 (2^e.length - 1) (f8 lanes.length) K zb M ws (G3 true ws)
     d.length (l4 K lanes - f7 d.reverse) (c8 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold q7 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee o hnc
  unfold F4
  have zi:(!d.isEmpty&&beq (c8 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>W h7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold q7 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c8 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee zm hnc
  rw[Zp true (w::ws)];unfold F4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c8 true d.reverse) (c8 true ws)=2^e.length - 1 :=
    Dy hsub' h j l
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
    rw[be,Zr];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Xq zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 true d.reverse) w.s1=c8 true (w::d).reverse:=by
    rw[be,z5];change (c8 true d.reverse)|||w.s1=(c8 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 true (w::d).reverse) (c8 true ws)=2^e.length - 1:=by
    apply Dy hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Av,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Yl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x4 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(r5 zf k g K zr M m).all
   (fun s=>!j8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x4 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t8 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Z5 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>R9 (zd w hw);apply Fk zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:h7) ∈ r5 zf k g K zr M m:=by
  unfold r5;rw[zi,r,t]
  have h1:=Dz xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c8] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o3 htr';rw[bR zj,cb] at this;omega
 have x1:=Q2 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K7 zg (by omega)
 have y:=l8 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q6 (fun M'=>l6 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l6 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun M'=>l6 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K k M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Yl (R1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 X0 (b9 k hL i)
lemma x3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,d5 p.1 (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e a6)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  d5 M K :=
 Ew (d7 k (fun p hp=>Xv (hL p hp)) i)
lemma Wv {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=j4 M d e A)
  (l:d0 M d f k h i K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f7 g),g⟩]:W h7).all
   (fun s=>!j8 M d f k h K true s.ls s.pz s.ws)=true) :
  U M A K A:=by
 subst hI;exact E6 l hL j
lemma Em {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W J}
  (hI:j=j4 M d e A)
  (m:d0 M d g k f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 k f h K l M j).all
   (fun s=>!j8 M d g k f K true s.ls s.pz s.ws)=true) :
  U M A K l:=by
 subst hI;exact b9 m hL i
abbrev y0 (cell target ngoal m60 guard k:ℕ) (s:h7):ac :=
 !j8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev G1 (cell target ngoal m60 guard k:ℕ) (q:ac×h7):ac :=
 !j8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (r5 M60 GD BI K req M (j4 M T L A)).all (y0 M T NG M60 GD K)
lemma Zm {K u t:ℕ} {masks:W ℕ}
  (z1:d0 c6 g4 t u 0 0 K []=true)
  (v:a6.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (z0:(r5 u 0 0 K [] c6 (j4 c6 g4 [] a6)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c6 (B m) K (B m)) :
  d5 c6 K:=by
 have d:=R1 (A:=a6) z1;have z:=d;unfold x4 at d
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t8 c6 g4 (List.range i8)
 have k:∀ w ∈ j4 c6 g4 [] a6,d6 c6 r [] w :=
  fun w hw=>R9 (g w hw)
 apply Ew;apply X0;apply Fk z a3;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (j4 c6 g4 [] a6):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:h7) ∈
   r5 u 0 0 K [] c6 (j4 c6 g4 [] a6):=by
  unfold r5
  have h1:=Dz (lanes:=[]) z2 (fun _ h=>by cases h)
   (j4 c6 g4 [] a6) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l4] using y)
  rw[q];simpa[f7,c8,f8,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Xi v (every m hm) zs hz hp
abbrev dg:=[(3250,5),(56706990132,7),(838864050,8),(41439723558,6)]
abbrev dh:=[(58888031670,10),(57982283190,10)]
abbrev di:=[(5058579,8)]
abbrev dj:=[(4981971,8)]
abbrev dk:=[(32220120990,9),(16361718735,11)]
abbrev dl:=[(16361718720,10)]
abbrev dm:=[(23991418902,6)]
abbrev dn:=[(732692523,8),(10915881,7)]
abbrev dp:=[(374867350,9)]
abbrev dq:=[(14114165,10)]
abbrev dr:=B 4094
abbrev ds:=B 4091
abbrev dt:=B 4079
abbrev du:=B 4087
abbrev dv:=B 4093
abbrev dw:=B 4063
abbrev dx:=B 3583
abbrev dy:=B 3071
abbrev dz:=B 2047
abbrev ea:=B 4031
abbrev eb:=B 3967
abbrev ec:=B 3839
abbrev ed:=B 3575
abbrev ee:=B 3807
abbrev ef:=B 3567
abbrev eg:=B 3039
abbrev eh:=B 3837
abbrev ei:=B 3579
abbrev ej:=B 3581
abbrev ek:=B 3055
abbrev el:=B 3067
abbrev em:=B 4027
abbrev en:=B 4030
abbrev eo:=B 4023
abbrev ep:=B 3069
abbrev er:=B 3551
abbrev es:=B 2031
abbrev et:=B 2043
abbrev eu:=B 3966
abbrev ev:=B 3935
abbrev ew:=B 3835
abbrev ex:=B 3951
abbrev ey:=B 2039
abbrev ez:=B 4015
abbrev fa:=B 3999
abbrev fb:=B 3963
abbrev fc:=B 3070
abbrev fd:=B 3823
abbrev fe:=B 4029
abbrev ff:=B 3959
abbrev fg:=B 2046
abbrev fh:=B 3838
abbrev fj:=B 3063
abbrev fk:=B 2015
abbrev fl:=B 3582
abbrev fm:=B 3965
abbrev fo:=B 3831
abbrev fp:=B 2045
abbrev fq:=4363141380
abbrev fr:=1090785345
abbrev fs:=2181570690
abbrev ft:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fu:=34905131040
abbrev fv:=17452565520
abbrev fw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fx:=1056964608
abbrev fy:=0x7ffffffffffffffffffffffff
abbrev fz:=16515072
abbrev ga:=0xfffffffffffffffffffffffff
abbrev gb:=8726282760
abbrev gc:=0x7fffffffffffffff
abbrev gf:=0xffffffffffffffff
abbrev gg:=67645734912
abbrev gh:=16361718735
abbrev gi:=16361718720
abbrev gj:=58888031670
abbrev gk:=51266718703
abbrev gl:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gm:=0xffffffffffffffffffffffff
abbrev gn:=51266718656
abbrev gp:=391906775
abbrev gq:=16244605
abbrev gr:=937393655
abbrev gu:=0x20820820820820820820820820820820820820820820820
abbrev gv:=33814218719
abbrev gw:=0x820820820
abbrev gx:=0x7ffffffff
abbrev gy:=57982283190
abbrev gz:=732695275
abbrev ia:=0x20820
abbrev ib:=258048
abbrev ic:=937168375
abbrev ie:=869010675
abbrev ig:=14114165
abbrev ii:=58888252854
abbrev ij:=58888249398
abbrev ik:=24702092759
abbrev il:=0x20820820
abbrev im:=0x820820820820820820820820820820820
abbrev io:=0xfffffffffffffff
abbrev ip:=0x820820
abbrev iq:=1005326075
abbrev ir:=732868651
abbrev it:=1056444350
abbrev iu:=59993190455
abbrev iv:=23991509014
abbrev iw:=4801809954
abbrev ix:=30072112896
abbrev iy:=24702186967
abbrev iz:=0x7ffffffffffffffffffffff
abbrev ja:=55834787892
abbrev jb:=23622411670
abbrev jc:=0x820820820820820820820820820820820820
abbrev jd:=0x820820820820
abbrev je:=0x70f11128d58e88c7432c15c28c025955a85819f4a0213
abbrev jf:=23622321558
abbrev jg:=15175737
abbrev jh:=0x3d00c46dc86255624a
abbrev ji:=528222175
abbrev jj:=0x20820820820820
abbrev jk:=48330365805
abbrev jl:=0xfffffffff
abbrev jm:=937393600
abbrev jn:=869219571
abbrev jo:=58888252800
abbrev jp:=15978300
abbrev jq:=63917666781
abbrev jr:=4533258786
abbrev js:=906194358
abbrev jt:=46733459917
abbrev ju:=0xffffffffffffff
abbrev jv:=0x820820820820820820
abbrev jw:=0x820820820820820820820820
abbrev jx:=664537575
abbrev jy:=187432971
abbrev jz:=0x20820820820820820
abbrev kc:=7518027783
abbrev kd:=637692288
abbrev ke:=50478189551
abbrev kf:=0x7106cf75164d68e60c
abbrev kg:=839068850
abbrev kh:=357827904
abbrev kk:=323825664
abbrev kl:=0x20820820820820820820
abbrev km:=56706990132
abbrev kn:=51539804208
abbrev ko:=46903593664
abbrev kp:=23991420310
abbrev kq:=855846963
abbrev kr:=596379875
abbrev ks:=1005322299
abbrev kt:=0x55058f5d14cd50e48c0c459c55b5dd4d951a49886255624a
abbrev ku:=905973174
abbrev kv:=596377635
abbrev kx:=323749075
abbrev ky:=50164067246
abbrev kz:=41439723558
abbrev la:=15036056462
abbrev lc:=10750569
abbrev ld:=0x5a25615e34df52049e
abbrev lf:=0xfffff
abbrev lg:=839065650
abbrev lh:=715655850
abbrev li:=323825683
abbrev lj:=14114112
abbrev lk:=54223962516
abbrev ll:=49404185518
abbrev lm:=49392315310
abbrev ln:=49392126894
abbrev lp:=33294125023
abbrev lq:=16361717775
abbrev lr:=11998593035
abbrev lu:=11998593024
abbrev lv:=11828462029
abbrev lw:=216372
abbrev lx:=12718429
abbrev ly:=10915881
abbrev lz:=664697319
abbrev ma:=460173312
abbrev mb:=374867350
abbrev md:=370410498
abbrev me:=0x820820820820820
abbrev mf:=56922427445
abbrev mg:=56706993460
abbrev mh:=50175937408
abbrev mi:=46733459904
abbrev mj:=4664069154
abbrev ml:=4533256706
abbrev mm:=39738149184
abbrev mo:=39738146853
abbrev mq:=32723437470
abbrev mr:=32220120990
abbrev ms:=29012525533
abbrev mt:=25081939415
abbrev mu:=16110060480
abbrev mv:=0x31030f30d1842832c52412021c049c59b5dd55951a4d87a27a179f1d61952d7293214252
abbrev mw:=922750455
abbrev mx:=920128950
abbrev my:=869216307
abbrev mz:=838864050
abbrev nd:=704817834
abbrev nf:=566899157
abbrev ng:=370494498
abbrev nh:=0x7fffffffffffff
abbrev ni:=21496277
abbrev nj:=15179385
abbrev nl:=13048896
abbrev nm:=3526176
abbrev nn:=4801693186
abbrev np:=4533258752
abbrev nq:=183084
abbrev nr:=937168320
abbrev nt:=664694823
abbrev nv:=664535079
abbrev nx:=64440487680
abbrev ny:=55834791168
abbrev nz:=47256174636
abbrev oa:=460064475
abbrev ob:=392000960
abbrev oc:=38177343680
abbrev od:=302063634
abbrev oe:=170134050
abbrev og:=16357786575
abbrev oh:=16106128335
abbrev oi:=15036055566
abbrev oj:=13086229248
abbrev ol:=12888048384
abbrev oo:=0x71070f11128d58e88c7447432c15c28c06dc25955a85886219f4a055621324a
abbrev oq:=0x3d06cf0d124d54e84c0c47432c15c28c06dc29959a89886219f4a055621324a
abbrev os:=0x39068f09120d50e80c0847432c15c28c069c25955a85882219f4a051629320a
abbrev ot:=6125015
abbrev ou:=5591040
abbrev ov:=14110773
abbrev ow:=13847860
abbrev ox:=0x55058f5d14cd50e48c0c46dc86224a
abbrev oy:=0x228a18a48a29659a69a2
abbrev oz:=0x1980454d71dd35164b7e325b29c21a
abbrev pa:=906194304
abbrev pb:=838860850
abbrev pc:=732695232
abbrev pd:=566755797
abbrev pe:=4664148002
abbrev pf:=370412578
abbrev pg:=119275520
abbrev ph:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev pk:=1863687
abbrev pl:=0x20820820820
abbrev pm:=59978772535
abbrev pn:=54224101780
abbrev po:=50175934510
abbrev pp:=50164067200
abbrev pt:=47244823340
abbrev pu:=47244823296
abbrev pv:=24702185495
abbrev pw:=24696063447
abbrev px:=16361717760
abbrev py:=15032386446
abbrev ra:=14176748352
abbrev rb:=11828462016
abbrev rc:=920346678
abbrev rd:=903089472
abbrev re:=869219520
abbrev rf:=869010624
abbrev rg:=834931825
abbrev rh:=704645802
abbrev ri:=637536678
abbrev rj:=562704393
abbrev rk:=562561225
abbrev rl:=391999488
abbrev rm:=170164258
abbrev rn:=4664151074
abbrev ro:=4533256704
abbrev rp:=158118
abbrev rq:=14913080
abbrev rr:=0x81088f8d17cd84e78c08408369c69b86282151651520a209
abbrev rt:=0x55058f5d14cd50e48c0c46dc5a25615e34df52049e55624a
abbrev ru:=0x26a28a28a28a279a59659659638e38a38e38e38e59669a6
abbrev rv:=0x1000041001000001000000000001000000000000001000
abbrev rx:=0x1000040000040000000000040000000040000000040001
abbrev ry:=0x1000001001040001041000000001000001040000000001
abbrev rz:=0x1000000001040041040000000001041040041041000041
abbrev sc:=64440483900
abbrev sd:=57982062006
abbrev se:=55834791220
abbrev sf:=55327731733
abbrev sg:=54224101396
abbrev sh:=53687230868
abbrev si:=49404185472
abbrev sj:=49085156160
abbrev sk:=47982840576
abbrev sl:=47244643116
abbrev sn:=45801802368
abbrev so:=44034165353
abbrev sp:=42540468672
abbrev sq:=42540466215
abbrev sr:=41439725952
abbrev ss:=3670926
abbrev su:=2884299
abbrev sv:=27922006428
abbrev sw:=23991418902
abbrev sx:=20405813717
abbrev sy:=19327353236
abbrev s2:=0x2d074f8cd14e5cc20468380150025c8595581e24de196
abbrev s3:=224694
abbrev s4:=0x41041040001040001041040040000000000040001040
abbrev s5:=0x41041000040000001040041000001040041040041001
abbrev s6:=0x41001041001040000001000040000001000000000040
abbrev s7:=0x41001041001000040001000040000001001001040040
abbrev s8:=0x41000040000000000040041000000000000001001001
abbrev s9:=0x40000041000000000000001000001000000000001040
abbrev ta:=0x1040000041041000040000000040000000001000000
abbrev tb:=988520506
abbrev tc:=988282938
abbrev td:=920350080
abbrev te:=903089525
abbrev tf:=771754926
abbrev tg:=732692523
abbrev th:=721423083
abbrev ti:=566755545
abbrev tj:=549978524
abbrev tk:=506465826
abbrev tm:=438570530
abbrev tn:=255591375
abbrev tp:=14909496
abbrev tq:=13581555
abbrev tr:=13372659
abbrev ts:=0x3fffffffffffff
abbrev tu:=0x29088421138b8050a369d5171cd7c124f84318c780
abbrev tv:=0x40040041000041001000000000000000000040000
abbrev tw:=7866270
abbrev tx:=4665458722
abbrev ty:=4664067074
abbrev tz:=4298114560
abbrev ua:=4296279042
abbrev ub:=4295052322
abbrev uc:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ud:=0x3fc12ffc24097fe1204020402f0300180088082
abbrev ue:=0x3fc00ffc00007fe0000000000fc3c01e0000000
abbrev uf:=0x3fc00ffc00007fe0000000000f0300180000000
abbrev ug:=0x303ffffffe300602020301018024e6008200400
abbrev uh:=0x300000000030060202030101801b18008200400
abbrev ui:=0x300000000030060202030101800000008200400
abbrev uj:=0x28240882412044121ff28ff94812109040e01c0
abbrev uk:=0x282408824120441200128009481210904700e00
abbrev ul:=0x282408824120441200128009481210904000000
abbrev um:=0xc0600c041ffffffe100c080400005279900210
abbrev uo:=0xc0600c0400000000100c080400004d86100210
abbrev uq:=0xc0600c0400000000100c080400004000100210
abbrev ur:=0x6128263fe841104890844aff20018482044007
abbrev ut:=0x612826000841104890844a0020026482044038
abbrev uu:=0x612826000841104890844a0020000482044000
abbrev uv:=0x301c030300e01819ffff070308082041711008
abbrev uw:=0x301c030300e0181800000703080820410ee008
abbrev ux:=0x301c030300e018180000070308082041000008
abbrev uy:=0xc0300c0e01806060e03ffff04440220801e38
abbrev uz:=0xc0300c0e01806060e030000044402208011c7
abbrev va:=0xc0300c0e01806060e03000004440220801000
abbrev vb:=0xbff40909ffa048509ff804041800c0000e104
abbrev vc:=0x8004090800204850800804042401200011104
abbrev vd:=0x8004090800204850800804040000000000104
abbrev ve:=0x3ffffffe00000000000000003ffe000000000
abbrev vf:=0x3ffffffe000000000000000024e6000000000
abbrev vg:=0x3ff00001ff8000001ff000003c01e0001f000
abbrev vh:=0x3ff00001ff8000001ff000001800c0000e000
abbrev vi:=67628687422
abbrev vj:=58888031616
abbrev vk:=56908320117
abbrev vl:=55834578228
abbrev vm:=51266911215
abbrev vn:=44031938893
abbrev vo:=41886157287
abbrev vp:=41439725990
abbrev vq:=32723437440
abbrev vr:=32220241950
abbrev vs:=23991510400
abbrev vt:=20405826005
abbrev vu:=19327361044
abbrev vv:=16110060495
abbrev vw:=15036056448
abbrev vx:=14646720
abbrev vy:=13962052416
abbrev vz:=13048945
abbrev wc:=13045809
abbrev wd:=11983725
abbrev we:=11537196
abbrev wf:=0x9a68e59659639a69a69a69e78e38e38a1865
abbrev wg:=0x12000240900012040204020c0c0060088082
abbrev wh:=0x120002409000120402040200000000088082
abbrev wi:=6123543
abbrev wj:=566899136
abbrev wk:=566898897
abbrev wl:=566755537
abbrev wm:=5592384
abbrev wn:=506725890
abbrev wo:=370494464
abbrev wp:=357826560
abbrev wq:=302320674
abbrev wr:=302255138
abbrev wt:=119275527
abbrev wu:=0x41001001001041000040041041000000001
abbrev wv:=0x41001000040000040001041000040000000
abbrev ww:=0x40040040000041041000000040000000000
abbrev wx:=0x40001001041001041001001000000000000
abbrev wy:=0x3ffff
abbrev wz:=0x1001000001040000040040000001000000
abbrev xd:=0x1000001000000000041041001040000041
abbrev xe:=0xa68a288e38a29a49649669a7965964925
abbrev xf:=6543114246
abbrev xg:=4664147970
abbrev xh:=4298426912
abbrev xi:=4296360962
abbrev xj:=1039404925
abbrev xk:=1005563963
abbrev xl:=0x40000000040041041000000000000000
abbrev xm:=0x3fe0000000000000ff0003e00000003f
abbrev xn:=0x3fe0000000000000ff00018000000007
abbrev xo:=8255455
abbrev xp:=7079643
abbrev xq:=5858710
abbrev xr:=21496285
abbrev xt:=14380470
abbrev xu:=12714268
abbrev xv:=12061614
abbrev xw:=0x7e165b2021c32412841802c54d534f
abbrev xx:=0x38f08369b5a25215e34df56049e209
abbrev xy:=0x38f08369b2a22212e31df26019e515
abbrev xz:=0x3501c42432c528120218065c7e24d6
abbrev ya:=0x1ffffffe0000000000001fff800000
abbrev yc:=0x1ffffffe0000000000001279800000
abbrev yd:=0xc26da3ce26084855419e1df2a22e3
abbrev ye:=0x40040000000000000000000040001
abbrev yf:=0x40000001001000041000001001000
abbrev yg:=971243577
abbrev yh:=937164855
abbrev yi:=869007411
abbrev yj:=834931776
abbrev yk:=800852975
abbrev yl:=766774125
abbrev ym:=704815146
abbrev yn:=664537536
abbrev yo:=596379840
abbrev yp:=570427554
abbrev yq:=537010580
abbrev yr:=460173339
abbrev yu:=369183778
abbrev yv:=255591360
abbrev yw:=216320
abbrev yx:=119275975
abbrev yy:=100687878
abbrev yz:=59993193920
abbrev zd:=59992968695
abbrev ze:=59978547255
abbrev zf:=58888028214
abbrev zg:=54525955250
abbrev zh:=54224101760
abbrev zi:=51254590447
abbrev zj:=51254397935
abbrev zk:=50478189504
abbrev zl:=50175937454
abbrev zm:=50163878830
abbrev zn:=49073359680
abbrev zo:=46903593707
abbrev zp:=46903590955
abbrev zq:=46179811789
abbrev zr:=45812812416
abbrev zt:=45801971712
abbrev zu:=42530242599
abbrev zv:=30072112924
abbrev zw:=28995748317
abbrev zx:=25773998336
abbrev zy:=25087968727
abbrev zz:=23622410262
abbrev L0:=19327361428
abbrev L3:=15270937472
abbrev L5:=15270936590
abbrev L7:=15032443790
abbrev St:=11811684800
abbrev aa0:=10737459210
abbrev aa1:=10737418890
abbrev aa2:=3264032
abbrev aa3:=0x238e3
abbrev aa4:=91542
abbrev aa5:=7633633287
abbrev aa6:=4801431042
abbrev aa7:=4664151040
abbrev aa8:=4529900066
abbrev aa9:=4298377762
abbrev ab0:=4298376706
abbrev ab1:=4298375680
abbrev ab2:=4295050242
abbrev ab3:=4294970400
abbrev ab4:=4294968322
abbrev ab5:=15978240
abbrev ab6:=12718421
abbrev ab7:=0xffffffff
abbrev ab8:=0x9a58a68e39659a59638e1865
abbrev ab9:=0x41041001001040000000000
abbrev ac0:=0x41001000040000000040000
abbrev ac1:=0x40041040000040040000001
abbrev ac2:=0x40000000040000000040041
abbrev ac3:=0x218a3965964924925963924
abbrev ac4:=0x20820820820820820820820
abbrev ac5:=0x1ffff0000000000007ff000
abbrev ac6:=0x1ffff000000000000711000
abbrev ac7:=0x1fe00ff00000000007e0fc0
abbrev ac8:=0x1fe00ff00000000000e01c0
abbrev ac9:=0x1000040000001000000001
abbrev ad0:=988286592
abbrev ad1:=971247225
abbrev ad2:=851971200
abbrev ad3:=788532207
abbrev ad4:=721599211
abbrev ad5:=630458688
abbrev ad6:=587204835
abbrev ad7:=566755353
abbrev ad8:=537010320
abbrev ad9:=443025050
abbrev ae0:=438566946
abbrev ae1:=369101858
abbrev ae2:=302058530
abbrev ae3:=301992994
abbrev ae4:=187432960
abbrev ae5:=170134016
abbrev ae6:=170131490
abbrev ae7:=167813130
abbrev ae8:=167807522
abbrev ae9:=167774754
abbrev af0:=119304192
abbrev af1:=6656000
abbrev af2:=5058579
abbrev af3:=220533
abbrev af4:=1395744
abbrev af5:=0x238a18a48a29659a69a2
abbrev af6:=0x1000000041041000000
abbrev af7:=(kk,6)
abbrev af8:=(gp,10)
abbrev af9:=(kq,7)
abbrev ag0:=(ou,5)
abbrev ag1:=(mx,10)
abbrev ag2:=(ie,10)
abbrev ag3:=(ja,6)
abbrev ag4:=(lj,8)
abbrev ag5:=(ig,10)
abbrev ag6:=(aa4,6)
abbrev ag7:=(nq,7)
abbrev ag8:=(nl,6)
abbrev ag9:=(ly,6)
abbrev ah0:=(lu,5)
abbrev ah1:=(li,9)
abbrev ah2:=(kz,6)
abbrev ah3:=(kc,6)
abbrev ah4:=(re,10)
abbrev ah5:=(gz,10)
abbrev ah6:=(pg,5)
abbrev ah7:=(od,5)
abbrev ah8:=(nv,8)
abbrev ah9:=(nt,9)
abbrev ai0:=(my,9)
abbrev ai1:=(mo,6)
abbrev ai2:=(kx,9)
abbrev ai3:=(kv,6)
abbrev ai4:=(kd,6)
abbrev ai5:=(gi,9)
abbrev ai6:=(3250,5)
lemma i0:a6.all (fun x=>(Nat.land x c6==x)&&(x != 0)&&(x != c6))=true:=by decide +kernel
lemma i4:a6.Nodup:=by decide +kernel
abbrev Wk:List (ℕ×ℕ):=[]
abbrev Wl:List (ℕ×ℕ):=[]
abbrev Wm:List (ℕ×ℕ):=[]
abbrev Wn:List (ℕ×ℕ):=[]
abbrev Uz:List (ℕ×ℕ):=[]
abbrev Va:=[(jy,6),ai3]
abbrev Vb:=[(ad5,7),(yo,8),(ri,8),ah8]
abbrev Vc:=[(ig,11)]
abbrev Vd:List (ℕ×ℕ):=[]
abbrev Ve:List (ℕ×ℕ):=[]
abbrev Vf:List (ℕ×ℕ):=[]
abbrev Vg:=[(rh,8),(ym,7),(ae7,5)]
abbrev Vh:=[(nd,10)]
abbrev Vi:=[(855850227,11)]
abbrev Vj:=[(pb,5),(ri,7)]
abbrev Vk:List (ℕ×ℕ):=[]
abbrev Vl:=[ag7,(pu,7)]
abbrev Vm:List (ℕ×ℕ):=[]
abbrev Vn:=[ag6]
abbrev Vo:List (ℕ×ℕ):=[]
abbrev Vp:List (ℕ×ℕ):=[]
abbrev Vq:=[(sw,6),(xf,5)]
abbrev Vr:=dm
abbrev Vs:=dm
abbrev Vt:=[(pu,7),(zt,5),(771943296,8)]
abbrev Vu:=[(nd,9),ag7,(ym,7),(pt,9),(aa0,5),(ae7,5),(L7,8),(pp,10)]
abbrev Vv:=[(920350134,12)]
abbrev Vw:=[(ku,10)]
abbrev Vx:=[(ix,6)]
abbrev Vy:=[af7,ai3,af9]
abbrev Vz:=[(wc,8)]
abbrev Wa:List (ℕ×ℕ):=[]
abbrev Gg:=[(24966,5),(zz,7),ag6]
abbrev Gh:=[ai6,(jb,9),(ja,7)]
abbrev Gi:=[(lj,9)]
abbrev Gj:=[(ow,9)]
abbrev Gk:=[ag4,(lw,7),(yw,5),ag0]
abbrev Gl:List (ℕ×ℕ):=[]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(ad2,5),(wp,5),(kh,7),(rf,8)]
abbrev Go:=[ag8,(wm,7),(nr,10),(pa,8)]
abbrev Gp:=dj
abbrev Gq:List (ℕ×ℕ):=[]
abbrev Gr:=[(kh,7),(mb,9)]
abbrev Gs:List (ℕ×ℕ):=[]
abbrev Gt:=[(391906752,9)]
abbrev Gu:=[(kh,7),ai2]
abbrev Gv:=[(kh,7)]
abbrev Gw:=[(tr,9)]
abbrev Gx:=[(mz,8)]
abbrev Gy:=[(mz,8)]
abbrev Gz:=dj
abbrev Ha:=[(kr,8),ai6,(12848241,6)]
abbrev Hb:=[ag6,(tq,9),ai0,(wm,7),(rf,8),(pa,8),(kg,9),ag5,(jm,11),af8,ag2,(lg,6)]
abbrev Hc:List (ℕ×ℕ):=[]
abbrev Hd:List (ℕ×ℕ):=[]
abbrev He:=[(tp,7),ag9]
abbrev Hf:=[(lw,7)]
abbrev Hg:=[ah0]
abbrev Hh:=[(45812809770,8),(lr,8),ah0]
abbrev Hi:=dn
abbrev Hj:=[(tg,8),ag9]
abbrev Hk:=[(pk,7),(9850917,7),(kr,9),(654473703,10),ah9,ah8]
abbrev Hl:=[(zz,7),(ja,7),(lg,7),(km,7),ah2]
abbrev Hm:=[af7]
abbrev Hn:=[(jy,7),(ma,8),ah1]
abbrev Ho:=[ag4,(ov,9),(wd,10),(nj,10),(lw,8)]
abbrev Hp:=[(ow,8),ag7,(we,7),(rq,8)]
abbrev Hq:=[ag4,(ov,9),ag7,(we,7),(wd,10),(nj,10),ag5,(jp,10)]
abbrev Hr:=[(tp,7),(ja,7),(nz,7)]
abbrev Hs:=[(lg,6),(km,6),(iv,8)]
abbrev Ht:List (ℕ×ℕ):=[]
abbrev Hu:=[ag3,(km,6),ah2,(iv,7),(lg,6)]
abbrev Hv:=[ag3,(lg,6),(iv,7),ah2]
abbrev Hw:=[ag3,(lg,6),(km,6),ah2,(iv,7)]
abbrev Hx:=[(sc,10),(vr,10),(65446871100,10),(po,10),(ij,10),(50164064302,10),(tb,10),(rc,9)]
abbrev Hy:=[(58254,7),(7188507,9),(tw,9),(xq,9),(xp,9),(3994575,10)]
abbrev Hz:=[(lc,7),(jy,7),(kr,9)]
abbrev Ia:=dh
abbrev Ib:=[(jf,8)]
abbrev Ic:=[(pc,9)]
abbrev Id:=[(rh,8)]
abbrev Ie:=[(th,9)]
abbrev If:=[(yo,8)]
abbrev Ig:=[(rh,8)]
abbrev Ih:=[(tg,8),ai3,(ae4,5)]
abbrev Ii:=[(gj,10),(jb,9)]
abbrev Ij:=[(lg,7),ai6]
abbrev Ik:=[(su,7),(kr,8),(lh,9)]
abbrev Il:=[(jb,9)]
abbrev Im:=[(lw,8)]
abbrev In:=[(rp,7),(jb,8),(kn,5),ag6,ag3,(lw,7)]
abbrev Io:=[(rp,7),(jb,8),(yw,5),(kn,5),ag6,ag3,(lw,7)]
abbrev Ip:=dh
abbrev Iq:=[ai6,(km,7),ah2,(vp,8)]
abbrev Ir:=[(ku,9)]
abbrev Is:=[(sd,9)]
abbrev It:=dg
abbrev Iu:=[ai6,(km,7),(jf,8),ah2,(xf,5)]
abbrev Iv:=dg
abbrev Iw:=[(mg,8)]
abbrev Ix:List (ℕ×ℕ):=[]
abbrev Iy:=[(mz,6),(km,6),(sr,6),(vp,8),(mg,8)]
abbrev Iz:=[(gj,10),(kg,9)]
abbrev Ja:=[(gy,10)]
abbrev Jb:=[(gj,10)]
abbrev Jc:=[(ky,11),(lh,9),(jg,9),(ov,9),(vr,10)]
abbrev Jd:=[(tf,10)]
abbrev Je:=[(mw,11)]
abbrev Jf:=dp
abbrev Jg:=dp
abbrev Jh:=dp
abbrev Ji:=[ai2]
abbrev Jj:=dm
abbrev Jk:=[ah6,(mb,8)]
abbrev Jl:=[(ku,9)]
abbrev Jm:=[(te,10),ag2,(jx,10),af8,(rd,8),ah8,ah6,(pb,5),(mw,10),(nr,10),(yh,10),ag1]
abbrev Jn:=[(te,10),ag2,(jx,10),af8,(rd,8),ah8,ah6,(pb,5),(mw,10),ag1,(ku,10)]
abbrev Jo:=[(te,10),ag2,(jx,10),af8,(rd,8),ah8,ah6,(pb,5),(mw,10),ag1,(rf,9)]
abbrev Jp:=[(te,10),ag2,(jx,10),af8,(rd,8),ah8,ah6,(pb,5),(mw,10),(yo,8),ag1]
abbrev Jq:=[(te,10),ag2,(jx,10),af8,(rd,8),ah8,ah6,(pb,5),(mw,10),ag1,ai3]
abbrev Jr:=[(ic,12)]
abbrev Js:=[ag3]
abbrev Jt:List (ℕ×ℕ):=[]
abbrev Ju:=[(sd,9),(kp,9),(km,6),(mg,9),(zg,9)]
abbrev Jv:=[(kh,7),(323749056,7),(rl,8),(6124992,8)]
abbrev Jw:=[(13847808,8)]
abbrev Jx:=[(ow,9)]
abbrev Jy:=[(wm,6)]
abbrev Jz:=[ag7,(ab5,8),(rq,8)]
abbrev Ka:=[(ab5,8),(ow,8),(rq,8),(lw,6)]
abbrev Kb:=[ag5,(jp,10)]
abbrev Kc:=[ag5,(nj,10)]
abbrev Kd:=[(jg,9),(ov,9)]
abbrev Ke:=[ag7,(af1,5),ag9,(tp,6),ag5,(jg,8)]
abbrev Kf:=dq
abbrev Kg:=[(vz,9)]
abbrev Kh:=dq
abbrev Ki:=[ag9,(15179328,8),(11983680,8),(jg,8)]
abbrev Kj:=dq
abbrev Kk:=[(jg,9)]
abbrev Kl:=[(ow,8),ag4,(12848241,6),ag8,(nq,6),(tp,6),(wm,6),(wd,9)]
abbrev Km:=[ag2,ah5]
abbrev Kn:=[(tr,9),ah5]
abbrev Ko:=[ah5,ag2]
abbrev Kp:=[ai3,(715653162,7),(yg,9),(yi,8),(jy,6)]
abbrev Kq:=[ai3,(yg,9)]
abbrev Kr:=[(ks,10)]
abbrev Ks:=[(rf,8),ag2]
abbrev Kt:=[(yj,6),(mz,6),ah5]
abbrev Ku:=dj
abbrev Kv:=[(jf,8)]
abbrev Kw:List (ℕ×ℕ):=[]
abbrev Kx:=[(vl,8)]
abbrev Ky:=[(24702091287,9)]
abbrev Kz:=dj
abbrev La:List (ℕ×ℕ):=[]
abbrev Lb:=[(kc,7),(pw,7)]
abbrev Lc:=[(mh,10),(xj,11),(ii,11),(iq,11),(ik,10),(xt,10),(lm,10),(sk,6)]
abbrev Ld:=[(la,9),(su,7),(kc,7),(oh,7)]
abbrev Le:=[ai1,ah3,(mm,6)]
abbrev Lf:=[(ln,9),(mm,6),ah3,ai1,(so,7),(vo,10)]
abbrev Lg:=[(ln,9),(mm,6),ah3,ai1,(so,7)]
abbrev Lh:=[(ot,9),ah1,ah4,af9,(lz,11),(wc,8),(af3,8),(af2,8)]
abbrev Li:=[(vz,9),(s3,8),(ot,9),(rg,9),ah1,ai2,ah4,af9,(lz,11),(ic,12)]
abbrev Lj:=[(vz,9),(s3,8),(ot,9),(rg,9),ah1,ai2,ah4,af9,(lz,12)]
abbrev Lk:=[(637692326,9)]
abbrev Ll:=[(s3,9)]
abbrev Lm:=[(s3,8),(kd,7),(kg,9),(pa,8)]
abbrev Ln:=[(s3,8),(kd,7)]
abbrev Lo:=[(vz,9),(s3,8),(ot,9),(rg,9),ah1,ai2,ah4,af9,(lz,11),(js,10)]
abbrev Lp:=[(vz,9),(s3,8),(ot,9),(rg,9),ah1,ai2,ah4,af9,(lz,11)]
abbrev Lq:=[(ky,12)]
abbrev Lr:=[(ix,7),(ab5,8),(ny,7)]
abbrev Ls:=[(ss,6),(tw,8),(la,8),(ix,7)]
abbrev Lt:=[(ov,9)]
abbrev Lu:=[ag3,ag0]
abbrev Lv:=[af9,(ij,9)]
abbrev Lw:=[(mf,9),ag0,(kn,5),ah7,(pk,6),af7,(pv,9),ah9,af9,ai0,(pm,10),(rc,9),(wi,9)]
abbrev Lx:=[(mf,9),ag0,(kn,5),ah7,(pk,6),af7,(pv,9),ah9,af9,ai0,(pm,10),(rc,9),ah1]
abbrev Ly:=[(mf,9),ag0,(kn,5),ah7,(pk,6),af7,(pv,9),ah9,af9,ai0,(pm,10),(rc,9),(rl,8)]
abbrev Lz:=[(mf,9),ag0,(kn,5),ah7,(pk,6),af7,(pv,9),ah9,af9,ai0,(pm,10),(rc,9)]
abbrev Ma:=[(nx,10),(lm,10),(ot,10),(gy,10),(iu,12),ag3]
abbrev Mb:=[ai4,(pa,8)]
abbrev Mc:=[(yw,5),ai4]
abbrev Md:=[ah7,(lg,6)]
abbrev Me:=[ag4]
abbrev Mf:=[(td,9),ag0,ag8,ai4,af7,ag4,(ob,9),(vx,9),ah4]
abbrev Mg:=[(td,9),ag0,ag8,ai4,af7,(lj,9),(ob,9),(vx,9)]
abbrev Mh:=[(td,9),ag0,ag8,ai4,af7,ag4,(ob,9),(vx,9),(pa,8)]
abbrev Mi:=[(td,9),(yw,5),ag0,ag8,ai4,af7,ag4,(ob,9),(vx,9)]
abbrev Mj:=[(jm,11)]
abbrev Mk:=di
abbrev Ml:=[(tq,9),ai0,ah7,ag8,af7,af9,(kg,9)]
abbrev Mm:=di
abbrev Mn:=[(wc,8)]
abbrev Mo:=[(tq,9),af7,(kg,8),ag8,ah7,ai0]
abbrev Mp:=[(ss,6),(aa1,5),(ix,7),(ik,10),(tw,8),(xp,8)]
abbrev Mq:=[(ss,6),(aa1,5),(ix,7),(ik,10)]
abbrev Mr:=di
abbrev Ms:=di
abbrev Mt:=[(ot,10)]
abbrev Mu:=[(xq,8),(pk,6),ag0,(jb,8),(pv,9)]
abbrev Mv:=[(td,9),(xt,10),ag5,(tb,9),(tq,9),ah9,ag7,(xq,8),(L7,8),(mf,9),(gy,10),(pp,9),(lm,10),(kg,8),(iu,12),(yz,12),(jn,11),(iy,11),ag3,(pk,6),ag6,(aa0,5)]
abbrev Mw:List (ℕ×ℕ):=[]
abbrev Mx:=[(vy,6)]
abbrev My:=[(L3,8),ah6,(ae4,5),(ra,5),(16357786560,7)]
abbrev Mz:=[(gi,10),ah3,(su,6),(7635468295,9),(187433675,9),(vy,6)]
abbrev Na:=[(we,8),(lc,8),(ad5,7)]
abbrev Nb:=[(gh,12)]
abbrev Nc:=[(jx,11)]
abbrev Nd:=[(yl,11)]
abbrev Nf:=[(zl,12)]
abbrev Ng:=[(yv,8),(jy,7),(ss,6),(su,6)]
abbrev Nh:=[(48330365760,10)]
abbrev Ni:=[(lc,8)]
abbrev Nj:=[(10918505,9)]
abbrev Nk:=[(vy,6),(13962105664,8),ag9,ai1,(lc,7),(nz,6)]
abbrev Nl:=[(kv,8)]
abbrev Nm:=dn
abbrev Nn:=[ag9,(jy,7)]
abbrev No:=[(jy,8)]
abbrev Np:=[ag9,(jy,7),ai3]
abbrev Nq:=[(gi,10),(yk,11),(lc,7),(kr,9),(la,8),(1573254,5),(ll,10),(49085156205,11),(sq,10),(nz,6),ai1,(wt,6)]
abbrev Nr:=[(kr,9),ah1,(tr,9),(xj,11),(gi,10),(gk,13)]
abbrev Ns:=[(ol,5),(oj,5),(px,8)]
abbrev Nt:=[(vw,5)]
abbrev Nu:=[(ol,5),(oj,5),(mu,7)]
abbrev Nv:=[(ol,5),(oj,5),ah0]
abbrev Nw:=[(sr,6)]
abbrev Nx:=[(pw,7)]
abbrev Ny:=[ai5,(zn,7),(sj,9),(ko,9),(oc,7),(mm,6)]
abbrev Nz:=[(zf,9)]
abbrev Oa:=[(zk,10)]
abbrev Ob:=[(sr,6),ai5,(si,7),(mh,9),(ko,9),(oc,7)]
abbrev Oc:=[(sp,10)]
abbrev Od:=dl
abbrev Oe:=[ai5,(sj,9),(ol,5),(oj,5),(mh,9),ah0,(zr,7)]
abbrev Of:=[(py,8)]
abbrev Og:=[(px,8),(xf,5),(oi,6)]
abbrev Oh:=[(lq,10)]
abbrev Oi:=[ai5,(lq,9),(og,9),(oh,7),ah3]
abbrev Oj:=[(yn,9),(mh,10)]
abbrev Ok:=[(og,9),ai5,(ol,5),(oj,5),(lr,7),(oi,6)]
abbrev Ol:=[(oc,7),(gn,11),(gh,11),(sj,9),(lq,9),(zu,7),(lr,7),ah3,(oh,7),(zn,7),(ln,9),(kr,9),ai1,(vo,10),(so,7),(mm,6)]
abbrev Om:=[(gz,11)]
abbrev On:=[(zj,12)]
abbrev Oo:=[(ke,12)]
abbrev Op:=[(zm,11)]
abbrev Oq:=[(zr,7),(gn,11),(gh,11),ah5,(og,9),(sj,9),(mh,9),(po,9),(ol,5),(oj,5),(mm,6),(sr,6),ah3,ai1,(oi,6),ah2,(ln,9),(so,7),(si,7),(lr,7),(sl,7),(sq,9),(sk,6),(nz,6)]
abbrev Os:=[(lp,11)]
abbrev Ot:=[(1573254,5),(kh,7),ai2,(wt,6)]
abbrev Ou:=[(oa,10),af8]
abbrev Ov:=[(mr,9),(gh,11),(kp,9)]
abbrev Ow:=dk
abbrev Ox:=[af8]
abbrev Oy:=[(L3,8)]
abbrev Oz:=[(mb,9),(kp,8),(sw,6),(ad9,8),(L5,8),(vq,9)]
abbrev Pa:=[(mb,8),(kp,8),(sw,6),(ad9,8),(L5,8),(vq,9)]
abbrev Pb:=[(zy,11),(mq,11)]
abbrev Pc:=[(ik,10),(la,9)]
abbrev Pd:=[(gi,10),(sp,10)]
abbrev Pe:=dl
abbrev Pf:=[(vv,10)]
abbrev Pg:=dl
abbrev Ph:=[(sn,5),ah0]
abbrev Pi:=[ah0,(ra,5),(yv,8)]
abbrev Pj:=[ah0,(ra,5),(vw,5)]
abbrev Pk:=[(ss,6),(jy,6),(yx,7),(aa5,5),ah0,(su,6),ah3,(wt,6),(oi,6),(ra,5),(184550091,5),(vw,5),(lr,7),(og,8),ai5]
abbrev Pl:=[(mr,9),(gh,11),af8]
abbrev Pm:=dk
abbrev Pn:=[(gk,13)]
abbrev Po:=[(zk,10),(vk,9),(gv,12),(zf,9),(vj,9),(vm,14)]
abbrev Pp:=[ag1,(783813550,10)]
abbrev Pq:=[(16256958,10)]
abbrev Pr:=[(ku,9),(tf,9)]
abbrev Ps:=[(lh,9),ag1]
abbrev Pt:=[(xv,8),(tw,8),(ad0,8),(lh,9)]
abbrev Pu:=[ag1,(ss,6),(xv,8)]
abbrev Pv:=[ag7,(ky,11),(it,11),(iq,11),(sp,10),(yk,11),(jp,10),(gq,12)]
abbrev Pw:=[(ma,8),(jg,8),ag9,(ym,7),(ks,10)]
abbrev Px:=[af8,(oa,10)]
abbrev Py:=[(yg,9)]
abbrev Pz:=[(oa,10)]
abbrev Qa:=[(15179328,8),(rq,8),(lc,7)]
abbrev Qb:=[(oa,10)]
abbrev Qc:=[(tn,10)]
abbrev Qd:=[(yv,8),(su,6),(xp,8),(tw,8),(jy,6)]
abbrev Qe:=[ah5,(gq,11),(gn,11),(nd,9),(ad0,8),(ma,8),(ll,10),(xk,11),(15711995,11),(ji,11)]
abbrev Qf:=[(gi,10),ag5,(ii,11),(ln,9),(yh,10),(nr,10),(nx,10),ah2,(gk,13)]
abbrev Qg:=[(rg,9)]
abbrev Qh:=[ag1]
abbrev Qi:=[(11274987,8),(mg,8),ag4,(tb,9),(mr,9),(ic,11),(it,11),(yk,11),(ky,11),(iq,11),(xj,11),(gv,12),(gn,11),(ii,11),(gq,11),(tq,9),(ij,9),(ot,9),ah9,(po,9),ai5,(mt,8),(iv,7),(jy,6),(sk,6),ag3,ai4,af7,ag6,(lw,6),(ko,8)]
abbrev ai7 (n:Nat):=X (Y n)
abbrev ai8 (a b:List Nat):=a.all (fun r=>b.contains r)
abbrev ai9 (a:List Nat) (k:Nat) (b:List Nat):=a.all (fun r=>r==k||b.contains r)
abbrev aj0 (a:List Nat) (k:Nat) (b:List Nat):=a.all (fun r=>(k::b).contains r)
abbrev aj1 (a b c d:Bool):=(((a&&b)&&c)&&d)
lemma a9:(aj1 (aj1 (aj1 ((ai7 0x7508cf5d15cd14e2cc6c48435458c184224089b59d59989a2985a27e14e35df4e01de4d55172121c920b207 ly rp dz ds)&&(ai7 0x2c57512dd51520368f09b38982151338108d21968781f18060c19851668421039c08a822 ad5 ly dz dz)) ((ai7 0x45044f30d30e5c45835454814c250055c5db59d51949a4d85a25615e34df52049e5d65d54934942ca2c9187188 yo jf es eg)&&(ai7 0x30060648c7983c16c754d0d385925f4427485ce1548da2e054384954f85b5c48ca1504562dc762 ri ix es eh)) ((ai7 0x6d365575661769271461c69d3df36146232339e4200c704914a00b086108310391004085 lg ix a6 a6)&&(ai7 rr kz lg a6 a6)) ((ai7 xw sk kz a6 a6)&&(ai7 0x34738b3064094483ca35945d3183db39a41c39140f05f0a301e1211600e2517595 lw sk a6 a6))) (aj1 ((ai7 0x50c48e4d15cd55058f68660864b7476ca7090800450c449e5205e34df5a25615124d7556 jy lw a6 a6)&&(ai7 0x49058f4d154d50e5cc0040030450015dc49b55d59951a4d87a27a17e379f4d65d54d749318a1891cb187 kc ja a6 a6)) ((ai7 0x35f3473a038831e30642240a3e13c946344b pk kc a6 a6)&&(ai7 0x80e0c06d884c3de2465527cd8908d1 oi pk a6 a6)) ((ai7 0x26055484e3c86da0c21df1cd3e124f2e32d119e18c2a2290 ss oi a6 a6)&&(ai7 0x74864968b6076c670a1540550970130d211600300161b61944e34f30d8e07e179f kv ss a6 a6)) ((ai7 0x38f08369b821515209 nv tg a6 a6)&&(ai8 es dz))) (aj1 ((ai7 0x32039440e3483da44219f35328d2592c14a141558f28941b5c302345711111d31288c898710 lm jx fl es)&&(ai7 0x1d034a4c40627dc65621138b5050a381d69718d30748101f79961368252018f30978362149b015 ig lm fj fl)) ((ai7 0x18c2ce2111cd29024f7808c28057c188484375a5d4 ny lw dv ds)&&(ai7 0x6ca0c88475463cb65004e84f7cd4cc7d17621608df5de11a7595981415005d3 ym ny dx dv)) ((ai7 0x3003c12470cd5536d985f0c22483ce5546da8603c3404445 ae7 yy dx eb)&&(ai8 ef dx)) ((ai7 0x21a1981412d944d8df7475d310329b40f8a1709595 855850227 ad4 ep ef)&&(ai7 0x18030660c2c144774d5d31598df44274814e5d42da8e07431492cf5d545b8e11442ca4505d675c8e22c544b751 yp yy dz eb))) (aj1 ((ai7 0x4c05d854c58651e6456d170b6a30cd10709f4093a1222 pb yp dt dz)&&(ai7 0x65070f7516cd68e60c1c42832c52412021806dc65b7e27e14d64d524a1c9 ri lw dt ds)) ((ai7 0x64a3487c94c604b69080f50c0916e255e0e359811d5c0 kg ku dy dt)&&(ai7 0x6dc5568620c424a3d0 nd kg dx dy)) ((ai7 jh nq lw ds ds)&&(ai8 ei ds)) ((ai7 0x3d03510c40456dc65d8627e35564d724a1cb aa0 kn ds ds)&&(ai7 0x39035108404569c65d2222611e32df2a019e2962552d71d321419220a1cb aa4 ja a6 a6)))) (aj1 (aj1 ((ai7 jh L7 jb ds ds)&&(ai7 0xc610c05209815e14184788d7d38198df6c870e81476028f8552e18964628d7 sw af0 dt ec)) ((ai7 0x52321780b68539109d4df1d364122021449e1926005a22967045612556c3 xf yp ec dz)&&(ai8 fd dt)) ((ai8 fd ec)&&(ai8 ek dt)) ((ai9 dt fv ek)&&(aj0 [fq,fv] fv [fq]))) (aj1 ((ai9 dt fq fd)&&(aj0 [fq] fq [])) ((ai7 0x10f89158d70e28c28400378548160218029c19b85d55919a2585a24a17e34df5601de1d54d74942d21cb188 ma iv dx dt)&&(ai7 0x8351569b38f209821 rl ma ec dx)) ((ai7 0x8a029440e58871a1021d32557a319731148b61d005 pa rl dy ec)&&(ai7 0x3d024a0c48626dc556 771943296 pa dx dy)) ((ai8 ei dx)&&(ai7 0x52049e4df10371b40f5a12898955e3 920350134 ky el ei))) (aj1 ((ai7 0x59054f4d15cd50e48c04529c25b1dd2d921a1985a25615e34df52049e4d7 lh nd ej ef)&&(ai7 0x5c25484da4a058e4d57436c965b62170f8c06067d888c5d31417471598df10d44470a45c2c5 tf lh ef ej)) ((ai7 0x10371b40f8a1289595 ku tf ek ef)&&(ai7 0x7192812c51801c420224359389f40d yj kv a6 a6)) ((ai7 0x45d3183db41c39a359 nl yj a6 a6)&&(ai7 0x5535d585f8e13cd44f70a6c774964b6066887047416436c5600682 kk nl a6 a6)) ((ai7 0x85689c8e27907c480a85b5e148f4c350981a2e018e1c28dd6116457983407d9 si zv a6 a6)&&(ai7 0x4a054e4c85da58219f24d2d92816215d56cf2c975b70302359771128b15d10560c018880110 yx si a6 a6))) (aj1 ((ai7 0x71474260865a6606ce5955c34894db72158f4124403063584de58c11314144715975f5cd2962c445c5e28c5 kq yx a6 a6)&&(ai7 oz tq my a6 a6)) ((ai7 0x51959d4d85dc49a55b4815c55005844c254320728b20659781f8a381e38d41138c kh ri du dt)&&(ai7 0x7142928971154137602de16145f60800930709b3993c1 kh kh dy du)) ((ai7 0x41c35931839a45d3db wm kh dy dy)&&(ai7 kt la jb du ds)) ((ai7 0x1161540920d70550132a22e021e2631e119f70a7486866cb64960765a6d86dd65b0c214004504344e44c3d134f kr la dr du)&&(ai7 0x4c01c23437c46455867c728840988a70b50c7cd88e88f81069159459579661771a71b8dc8a1 yi kr eb dr)))) (aj1 (aj1 ((ai7 0x601840d10729970189f59345014a2dc7448e25d60c90db08809a rf yi dy eb)&&(ai7 0x39008469c2222612e31df2a019e516 jf jf eh eg)) ((ai7 0x20c18e1d12cd29024f08004551e4a04e35df5a256149851a5dd4d959c55b5124d7 wc jf em eh)&&(ai7 0xc04e11108d1500cf1c828b7e08a365a71d4d4597 3250 yw dr ds)) ((ai7 0x5010f0910cd14e00c0c404365c65b69d1e22a122325f2e019e2561d52d729321419220b 24966 kn dr ds)&&(ai7 0xc04e09110d1500cf7867c880b8878ca8491020458a07e365a65d7194d44d7593 zz rp dr ds)) ((ai7 0xc14e09110d0500cf7868c880b8877ca84975a7195d4593 ja rp dr ds)&&(ai7 0x39068f21108d50e80c2047432c52c15c28c069c25d25955a8588221a319f4a05d62551d72d32d41922ca207 ig gy dz dr))) (aj1 ((ai8 et dz)&&(ai7 0x9038f21168d50e80c1442032c57415c28c021c51b25d51955a8588e28211a381f4a02561d75132ca1c9207 lj pt ew ei)) ((ai7 0x3d00c46dc5625a15e34df52049e24a ow pt el ei)&&(ai7 0x71959389f28110740d2021802432c5 rd nv a6 a6)) ((ai7 0x45d3183db41c39a359 lj rd a6 a6)&&(ai7 0xc01520d804c10609e3c545705d35140b3a35413533d958751f6c37096a1704416222682394 af1 yp ds dz)) ((ai7 0x38f39138d08308508169b69d69982182381f51551751320920b207 ou af1 ds ds)&&(ai9 ds fv el))) (aj1 ((aj0 [fr,fq,fv,fu] fv [fr,fq,fu])&&(ai9 ds fq ew)) ((aj0 [fr,fq,fu] fq [fr,fu])&&(ai9 ds fu et)) ((aj0 [fr,fu] fu [fr])&&(ai9 ds fr em)) ((aj0 [fr] fr [])&&(ai7 0x70f59188d28e10c60348578118255d85925a4e31e02d4 ig ig dy ds))) (aj1 ((ai7 0x28928871b71a40f40e4df5e349e5a15605224c15c5480503582544 ad2 sn a6 a6)&&(ai7 mv vy sw du dt)) ((ai7 0x49400218861a7a030e su ss a6 a6)&&(ai7 0x30d30e5845435c54814c250061961a5a25615e351f4a04de187188 4981971 jf fc eg)) ((ai7 0x4c704b4c66493487ca51909d35869b39a81c5cd15104c08f14e8d049f0234de5e10604e25410c55005c4593 mb pc ek ed)&&(ai8 ek dy)) ((ai7 0x35038f1c42032c528124218065c69b2a22612e31df22019e1d62152d7293254192 vj tc ee ed)&&(ai7 0x39050a08422269c81631148b0051a361d7974c74df80852030f7890034a161b195 391906752 vj ep ee)))) (aj1 (aj1 ((ai7 0x51068f81108d20c4c46437c51c055c85d2585a25615a34df52029e5d62d22ca wi jb eb dr)&&(ai7 0x39c35644a3e23045195c755f4810981460de7486e0263 li wi du eb)) ((ai7 0x2901cd18c24f20e2d1 kx li du du)&&(ai8 fj dy)) ((ai8 fj du)&&(ai9 dy fz fj)) ((aj0 [63,4032,fz,fx] fz [63,4032,fx])&&(ai9 dy 4032 ep))) (aj1 ((aj0 [63,4032,fx] 4032 [63,fx])&&(ai9 dy fx ek)) ((aj0 [63,fx] fx [63])&&(ai9 dy 63 fc)) ((aj0 [63] 63 [])&&(ai7 0x7595d344d2c78df141 ov wi dz eb)) ((ai7 0x29058419130b4857a361d01720d38750181f69909330e1880027a061a49424f543 tr ov ea dz)&&(ai8 en ea))) (aj1 ((ai7 0x3d034f3512441c32852c12021801dc2db25d29921a1988627e17e35564d54d72ca2c91cb mz rh eu ef)&&(ai7 0x3d044f6c474370564168260075c75b8628e15565d524a2c9 mz rh fg ef)) ((ai7 0x5d68e215004d0cf11100c08e2ca75c 12848241 nl a6 a6)&&(ai9 dr fv fc)) ((aj0 [fr,fs,fv,fu] fv [fr,fs,fu])&&(ai9 dr fu fg)) ((aj0 [fr,fs,fu] fu [fr,fs])&&(ai9 dr fs eu))) (aj1 ((aj0 [fr,fs] fs [fr])&&(ai9 dr fr en)) ((ai7 0x1802812022431c42c540d59371989f ie ie dv dr)&&(ai7 0x40888928b10758670a3147955970136164428c370570160074435a7db71980f41140d8a389f ie ie dy dv)) ((aj0 [4032,ib,fz,fx] fx [4032,ib,fz])&&(ai9 dy ib el)) ((aj0 [4032,ib,fz] ib [4032,fz])&&(aj0 [4032,fz] 4032 [fz])))))=true:=by decide +kernel
lemma b3:(aj1 (aj1 (aj1 ((aj0 [fz] fz [])&&(h8 gr 12 14 fc)) ((ai8 fc dy)&&(ai7 0x29024f2111cd2ce18c7046c3685641742600823517 kd rp dv ds)) ((ai7 0x14604b0880c910a00744c3510400455d84dd51a55b59c4994d24d78de7e3 pk kd dr dv)&&(ai7 0x1100cf09100d14e04c5845435054815c24c069d61982379f2962552171932d41d2 9850917 rp dr ds)) ((ai7 0x3ce2480c28606da554 jg ov dz dz)&&(ai8 fg dz))) (aj1 ((ai7 0x5008f0d110d14e00c14308565c69b69d7e28218231d62152572932d41922c920b tp rp dr ds)&&(ai7 0x5c015245874c2c68de5410d33d96cd24785f58441c50239a ly kv a6 a6)) ((aj0 [fr,fv,fu] fv [fr,fu])&&(aj0 [fr,fu] fr [fu])) ((aj0 [fu] fu [])&&(ai7 0x65068f75170d6ce60c1c42032c52812421802a22612e31df22019e4d65151ca209 yn jg dv dr)) ((ai7 0x830948b60778a1544557538d638368180435b7dc850 kr yn ea dv)&&(ai7 0x6d00d124d54e84c7442c15c28c029959a8985a25615e321f52051e193494188 45812809770 af3 dx ds))) (aj1 ((ai7 0x4c748b5c654950858a61d4cd5d148c54f50e5907a34c14855c0543502584 lu sn a6 a6)&&(ai8 er dx)) ((ai7 0x89010f89170d58e28c8040835856815022007dc69b7dd4da1d87a22212a31df4a019e2962951971d31942d220a189 654473703 zp en er)&&(ai9 a6 fu dz)) ((ai7 0x38f08369b821515209 nt ir a6 a6)&&(ai8 en dr)) ((h8 lz 11 14 en)&&(ai7 0x500cf11108d14e00c0840457dc85b89d8198da7984e25615a351f5e049e1d62552972132d4192 lg lw dr ds))) (aj1 ((ai7 0x8907cf8d184d80e78c2841c32c524120218089c85b8dd7d981a7987e14d5 sl rp dw ds)&&(ai7 0x1601210df06201e0a32da29b2591dc19821d0431011c92875d459559344e40f40d km sl dr dw)) ((ai7 os wd ij dz dr)&&(ai7 0x4d65544d77e28607e304a0c800610b08914765c6da65d1440453503ce351 jy kh du du)) ((ai7 0x35104529c25b1dd2d921a1982a22612e31df22019e4d71cb nj yr du du)&&(ai7 0x6017821833044856c78483ca54b70d88e5917538d47da nj nj dz du)) ((ai7 0x15010f0d104d08e00c7447036c56416826005dc59b55d4d951a4988e28e15d65d52ca2c9 ny ix eh eh)&&(ai7 tu lw ny et eh)))) (aj1 (aj1 ((ai7 0x2dc7628d044414a5d619819e18c18015d2e31512c525a6e084e3c20c85540db2610cf2431d91df1cd1c1 lc kh dz dy)&&(ai7 0x4573d535339208050c69820681e51608439069c20a822394 nq lc dz dz)) ((ai7 0x51208038c69820681e51608439069c20a822 we lc dz dz)&&(ai7 0x35130e04500229c25b1dd2d919a2182a22612e31df22019e4d74941cb188 xv tg a6 a6)) ((ai7 0x3943538a141558f28971b10345789e59240c286718100416 s3 xv a6 a6)&&(ai7 0x38c80e09120d69050f2067c804b64a4c90808c27445c381e6224a169859b512 vp s3 a6 a6)) ((ai7 0x14b89f59310728140d71908889e59228610040c71810a0c9 mg vp a6 a6)&&(ai7 0x41c5a231849e45d5e339a5203db5613594df ow mg a6 a6))) (aj1 ((ai7 0x28f71158d88e10c5841c36454c17c24c029c25b25d55985a1d822122351f51e2962d52572532142d21891cb rq ma dz du)&&(ai9 dz ib et)) ((aj0 [ib] ib [])&&(h8 gq 11 14 fg)) ((ai7 0x1600e105f12201e0a375a5c85494c758a48650b44e nz sl dr dw)&&(ai7 0x35104565d7e34d71cb vr sc dr dr)) ((ai7 kf 65446871100 sc dr dr)&&(ai7 ox po ij dr dr))) (aj1 ((ai7 jh 50164064302 ij dr dr)&&(ai7 xx tb ij dr dr)) ((ai7 kf km ja a6 a6)&&(ai9 a6 fq ec)) ((aj0 [fx,fq,fv] fq [fx,fv])&&(ai9 a6 fv dy)) ((aj0 [fx,fv] fv [fx])&&(ai9 a6 fx dt))) (aj1 ((aj0 [fx] fx [])&&(ai7 ld rc ij a6 a6)) ((h8 vi 12 14 fl)&&(ai8 fl dr)) ((ai7 0x601e16624de36311a29b59841d2035003855463cb317 58254 sl eb dw)&&(ai7 0x6da5548600c22483ce 7188507 wi eb eb)) ((ai7 0x3476da5548600c23c824e6d855285e0c02463cc40a3c944b tw wi eb eb)&&(ai7 0x64a3484c97c604b6d03ce54f4cd84c0d16228604a10236da59b11d0c25c3554 jb yn eb dv)))) (aj1 (aj1 ((ai7 0x5e34df52049e5a2561 xq jb eb eb)&&(ai7 0x3476da5548600c23c824e30640a44b xp wi eb eb)) ((ai7 0x58840910788670b54e0cd84c6d14a001f6235da1594c2 3994575 vr eb dr)&&(h8 xo 11 14 eu)) ((ai8 eu eb)&&(h8 vi 12 14 fh)) ((ai8 fh dr)&&(ai7 0x5d65548e286014a0c800610b08904711c09a01815d0db0591440c24503ce lc kh du du))) (aj1 ((ai7 0x5d60590db15c11d01809a8e22ca450 kr kx du du)&&(ai7 oq gj gz ec du)) ((ai7 s2 gy gy ec dr)&&(ai7 oo pc kp ez eg)) ((ai7 0x2021802416d93cd85f0c75532842c5 th th ex ef)&&(ai7 0x6506cf71174d68e60c7446c36457016826007e27e34d64d71ca1cb ae4 af1 dt ds)) ((ai9 dt gb ef)&&(aj0 [fr,fs,gb,fu] gb [fr,fs,fu]))) (aj1 ((ai9 dt fu es)&&(ai9 dt fs ex)) ((ai9 dt fr ez)&&(ai7 0x3d06cf2510cd54e84c2447432c52c15c28c075c65b1dd2d94da7d88627e11a319f4a05564d52172132ca1c9 gj gz eb dt)) ((ai7 0x14604b0c808910a00704c01108e0cf11014d0c25d84dd55a51b59c4994d24d78de7e3860 su kd dr dv)&&(ai7 rt lh kg dr dr)) ((ai7 oq gj gz dz dr)&&(ai8 fb eb))) (aj1 ((ai8 el ds)&&(aj0 [fs,fv,fu] fv [fs,fu])) ((aj0 [fs,fu] fu [fs])&&(ai9 ds fs fb)) ((aj0 [fs] fs [])&&(ai7 s2 gy gy dz ds)) ((ai7 0x2d02041e225c1963853633dd3178018597930da014615 sd jb dw eb)&&(ai8 eu dr)))) (aj1 (aj1 ((ai7 jh py jf er eg)&&(ai7 0x8814b65b7e10494d51c334f10a006 py py ev er)) ((ai7 0x7808017c28838448c520728938d40f51359569971b jf py fh ev)&&(ai8 fh ec)) ((ai8 fg dr)&&(aj0 [fs,fq,fu] fu [fs,fq])) ((ai9 dr fq fh)&&(aj0 [fs,fq] fq [fs]))) (aj1 ((ai7 xz gj gj dv dr)&&(ai7 0x69c21639050a8220841d37582d244c5c68de140255 kd kk a6 a6)) ((ai7 0x7cd8d178c84f80e890 sr kd a6 a6)&&(aj0 [63,4032,fx,gg,fs,fq,fv,fu] fv [63,4032,fx,gg,fs,fq,fu])) ((ai9 a6 4032 dv)&&(aj0 [63,4032,fx,gg,fs,fq,fu] 4032 [63,fx,gg,fs,fq,fu])) ((ai9 a6 gg dw)&&(aj0 [63,fx,gg,fs,fq,fu] gg [63,fx,fs,fq,fu]))) (aj1 ((aj0 [63,fx,fs,fq,fu] fx [63,fs,fq,fu])&&(ai9 a6 63 dr)) ((aj0 [63,fs,fq,fu] 63 [fs,fq,fu])&&(ai9 a6 fs eb)) ((aj0 [fs,fq] fs [fq])&&(ai9 a6 ib ds)) ((aj0 [ib,fs,fq,fv,fu] ib [fs,fq,fv,fu])&&(aj0 [fs,fq,fv,fu] fv [fs,fq,fu]))) (aj1 ((ai7 jh ky ii a6 a6)&&(ai7 0x38f38d08308169b69982181f515513209207 ov jg dr dr)) ((ai7 0x6dc0c424a5568623d0 mw ad3 ek ef)&&(ai7 kf te ig dt ds)) ((ai7 0x4507446c37056416826008e25d62ca ie ie dt dr)&&(ai7 0x7e265070d60c6cf68e75104a1070060c908814b4d6 jx ig dt ds)) ((ai7 0x3d06cf0d124d84e54c0c47432c18c25c06dc29989a5985625a15e319f7a049e21349424a188 mb pc fd ed)&&(ai7 0x8607d48ce88885a78255f5cd5875594816e174f7096037235972d128b89d18561e18c106290 mb pc ex ed)))))=true:=by decide +kernel
lemma a7:(aj1 (aj1 (aj1 ((ai7 0x1a201f3214a06232500cd54e6d110758870b093697159 kx sd ea dw)&&(ai8 ez ea)) ((ai7 0x69961d69c5014855c04c45825435875cb48650a4c854949781f7a382238d311390 pg pb dt dt)&&(ai7 ld mb kp dt dt)) ((aj0 [fr,fs,fq,fv] fr [fs,fq,fv])&&(aj0 [fs,fq,fv] fv [fs,fq])) ((ai7 0x39031108400569c61d8227a32162551971d32942d2 nr nr ec dy)&&(ai7 0x880c914b10700604a59371940d89f yh nr ec ec))) (aj1 ((ai7 ld mx gj a6 a6)&&(ai7 0x4c864904b3467ca6950973928167434408c481a71b8dd7d941889c80e88f8d17cd88c85089e ku lh ex ej)) ((ai8 ex dt)&&(ai7 0x8020638c81251869e7d37d969481a10328940f89559b72171689c8d78dd ln tr ec ea)) ((ai7 0x30e1887944a001a60241128b8975a311d70540f2895958a171b1037d305989611c rf ln ea ec)&&(ai8 ez dt)) ((ai8 es dt)&&(aj0 [fr,fs,fq,fv,fu] fu [fr,fs,fq,fv]))) (aj1 ((aj0 [fs,fq,fv] fs [fq,fv])&&(aj0 [fq,fv] fq [fv])) ((aj0 [fv] fv [])&&(h8 ic 11 14 ek)) ((h8 ic 11 14 ez)&&(h8 ic 11 14 es)) ((h8 nd 9 14 ef)&&(h8 ic 11 14 ex))) (aj1 ((h8 ic 11 14 fd)&&(h8 zd 12 14 dt)) ((h8 gr 12 14 ep)&&(ai8 ep dy)) ((ai7 kf mg se eg eg)&&(ai8 eg dw)) ((ai7 0x29028f11170d58e88c1c47030456414c27c025c29b25d29955a8581a21a17e319f4a02162154d72132ca1c9 gz gj fe eg)&&(h8 gz 10 14 fe)))) (aj1 (aj1 ((h8 gq 11 14 fp)&&(ai8 fp dz)) ((h8 lh 9 14 ej)&&(h8 xo 11 14 fm)) ((ai8 fm eb)&&(ai7 0x8d61542d245575312029e42171f00830960705a35b383 jx jx ff es)) ((ai7 0x5c255a48e5a04c88c085878c89e7c65922c12597cd29f74384f7214448908d1 ll jx eh ff)&&(h8 ll 10 14 eh))) (aj1 ((ai7 0x5505cf5914cd48e50c6c47437056416026805dc59b55d4d951a4985625e15a34df52049e5d65d549424a2c9188 323749056 rp du ds)&&(ai7 0x38f39108308569b69d82182351551720920b rl ma du du)) ((ai7 0x51054f5915cd48e4cc2042432852c11821c019c25b21d2991da2d81e22611a321f2e029e2d62551d719329421220a20b207188 6124992 af3 du ds)&&(ai7 0x1d32952161972d225471b69c61d35f4213a232345e3e03473893ca44b30640840f390103084005 mh ob dv du)) ((ai7 0xa381738b50521169d01f79330748118d61952009449e01212211640a0e10d53c9 ig gy ec dz)&&(ai7 0x8610c1520580de68770d7536df28e2d426088f8d5456 ig ig dv ec)) ((ai7 0x5e34df52049e5a2561 13847808 ny eh eh)&&(ai7 0x25028f2111cd2ce18c5445835054c15c24806dc69d5a25615e34df52049e556517 ow pt ep ei))) (aj1 ((ai7 tu nq pu ej ei)&&(ai7 0x8351569b38f20982108451669c39020a822 wt jy a6 a6)) ((ai7 0x18060c28110770d59341989f20268e10328940f59571b8a12847102c5751 wm wt a6 a6)&&(ai7 0x2161d32551972d22948227a339031108400569c61d ab5 7722816 dv du)) ((ai7 0x7e37d780b78589185d4df50748158d55952018228e25a49e10c0d85a23dc561 rq rl dv ec)&&(ai8 ej dv)) ((ai9 dv gb ej)&&(aj0 [fq,gb,fv,fu] gb [fq,fv,fu]))) (aj1 ((ai9 dv fv ep)&&(aj0 [fq,fv,fu] fv [fq,fu])) ((ai9 dv fu fp)&&(aj0 [fq,fu] fu [fq])) ((ai9 dv fq eh)&&(ai7 0x38a3043623dc45650b4854e355d80778185918225a603 ig ig du dz)) ((ai7 0x4573d535341210058c71828689e394 tp ly a6 a6)&&(ai7 0x2cc7464585c08de15224d6c73d954185f0d329070a5846cf6c975174b20e688502 jg yi dx eb)))) (aj1 (aj1 ((ai9 ds gb ei)&&(aj0 [63,4032,fz,gb] gb [63,4032,fz])) ((ai7 0x6886c96065d31417472d98df44d70a rg kx ea ea)&&(ai7 0x41c42231831e45d46339a3a03db3e135935f vz rg ea ea)) ((ai7 oz 15179328 ma dx dx)&&(ai7 0x3d024a0c486255c6d65dd30d18700179f49961351a 11983680 pa dx dy)) ((ai7 0x3d024a0c48626dc556 nq lw a6 a6)&&(ai7 os wd ij a6 a6))) (aj1 ((aj0 [63,4032,ib,fz,fr,fq,gb,fv,fu] fu [63,4032,ib,fz,fr,fq,gb,fv])&&(aj0 [63,4032,ib,fz,fr,fq,gb,fv] fv [63,4032,ib,fz,fr,fq,gb])) ((ai9 a6 gb dx)&&(aj0 [63,4032,ib,fz,fr,fq,gb] gb [63,4032,ib,fz,fr,fq])) ((aj0 [63,4032,ib,fz,fr,fq] fq [63,4032,ib,fz,fr])&&(ai9 a6 fr ea)) ((aj0 [63,4032,ib,fz,fr] fr [63,4032,ib,fz])&&(aj0 [63,4032,ib,fz] ib [63,4032,fz]))) (aj1 ((aj0 [63,4032,fz] 63 [4032,fz])&&(ai9 a6 fz du)) ((aj0 [4032,fz] fz [4032])&&(aj0 [4032] 4032 [])) ((ai7 kf xj gq a6 a6)&&(ai7 oo gz gj a6 a6)) ((ai7 0x5c059854c4c651e11d0d104b0a329924d21f10359571b70f2896a141c3a239a tr kr du ea)&&(ai7 0x590dd01811c15a09b0850c24c754b48658a5c85095175548638603d13ce 715653162 ri dr dt))) (aj1 ((ai7 kf yg jg dr dr)&&(aj0 [63,4032,fz,fx,fv] fv [63,4032,fz,fx])) ((aj0 [63,4032,fz,fx] 63 [4032,fz,fx])&&(aj0 [4032,fz,fx] fx [4032,fz])) ((ai7 0x31030d30e1842432c52811c220061c61961a2222612e319f2a01de1d62552d7213194292 4981971 jf en eg)&&(ai7 0x31039138d7848438058c17c288061c69d6997e381f1962552172d31d42921cb207 24702091287 vk eu ee)) ((ai7 0x14604b0880c910a0078cc7d180e84f89078d0400455d84dd51a55b59c4997d27978148558968d38de7e3 kc kd dr dv)&&(aj0 [fr,fs,fq,fv] fv [fr,fs,fq])))) (aj1 (aj1 ((aj0 [fr,fs,fq] fs [fr,fq])&&(aj0 [fr,fq] fq [fr])) ((ai7 xz ik ik dv dr)&&(ai7 0x29024f21118d2ce1cc5845435054815c24c069d61982379f xt ig dv ds)) ((ai7 0x2136953960978122593dc0dd85829f3e142212341e3a034a04b346310011004 ll jx dx dt)&&(ai7 0x45738531141d3cb3633d520318f29b1e135380178d899312500598416684394 lm ll dv dx)) ((h8 gr 12 14 el)&&(ai8 el dy))) (aj1 ((ai7 0x82309738b50521169d79f01330748118d61911640a0d53c9 ot tq a6 a6)&&(ai7 0x3063473883c940a44b li kx ea ea)) ((ai7 kt la jb dr dr)&&(ai7 jh oh pw dr dr)) ((ai7 0x34a4c86497c604b58e70f88c1114a062102355a0dd5c2 sp vv dz dr)&&(ai7 0x32319748b78501161d35f1d334142029458888210e71a01e3001224043e12553c3 re sp ea dz)) ((ai7 0x7e285f85e3503cd3cc04a0c710600908814b4d655355265c6d96d80c4001 ln sd dw dw)&&(ai7 0x81c6a239008450a2168d875e44c1405c62d285b5497d94c7 mm yj a6 a6))) (aj1 ((ai7 0x8df5d344d2c77591417a149530f18961b003 mo oi a6 a6)&&(ai7 rr zu kq a6 a6)) ((ai7 0x2305708b1110dd19f1d320708128d2594a021458e55a19288c8582963dc255 so zu a6 a6)&&(ai8 fa dw)) ((ai9 dw fr fa)&&(ai7 0x89070f11128d58e88c8c47432c15c28c085c25955a8587a219f4a049621318a lz ke ea dw)) ((ai7 0x24c3c66d80c055e8521cd4df2905a22cf44975b1435e18d521138b69d085523817 af2 jf em eh)&&(ai8 em ea))) (aj1 ((ai8 em ds)&&(ai7 0x5010f0910cd14e00c0c40437dc89b81d8598da7981e22a122325f2e019e4d64d551720b 637692326 se fm eg)) ((ai7 0x29070f11188d28e58c1c46430457c18824c025c65d85925a55822226122381f2a051e1964d75131942ca207 s3 se eh eg)&&(ai8 ep dv)) ((ai9 dv fs fm)&&(ai8 fe ea)) ((ai8 fe dv)&&(ai9 ea 4032 fe)))))=true:=by decide +kernel
lemma b8:(aj1 (aj1 (aj1 ((aj0 [63,4032,ib,fx] 4032 [63,ib,fx])&&(ai9 ea 63 en)) ((aj0 [63,ib,fx] 63 [ib,fx])&&(ai9 ea fx ez)) ((aj0 [ib,fx] fx [ib])&&(ai9 ea ib em)) ((h8 gr 12 14 em)&&(h8 gq 11 14 et))) (aj1 ((h8 zi 12 14 ei)&&(h8 xo 11 14 fb)) ((ai7 0x25c1a22d01c42168588cc7c08126dd8636d164524b69755a54e4c23db343359 ix kh dv dy)&&(ai7 0x5508510cd24e6cc4c47c51c264049c79d19a5e22e0294 nx nx ec dv)) ((ai7 jh lm gy ds ds)&&(ai7 0x8562546d23d70d32a071e42311f68638b08731d019345 tw la dx du)) ((ai7 0x5d054f5914cd50e48c5845435c54c15024805dc55b59d4d951a4988e22ca ix pu ed ei)&&(ai8 ed dx))) (aj1 ((ai8 ed du)&&(ai7 0x4c75cb54650958848a6d869b71a7cd8d184c80f88e7904df5e351e5a14a05620c0083102 ot mr ew ed)) ((ai7 0x41c3224503843ca35639801e14c0800c605215d0a309180584b7d709a3a06c86543db0e10cf1d535905f04d od wp ds dy)&&(ai7 0x35104565d7e34d71cb pv mf ds ds)) ((ai8 fb ds)&&(ai8 ew ds)) ((ai8 ew ec)&&(aj0 [fr,fs,fq,fu] fq [fr,fs,fu]))) (aj1 ((aj0 [fr,fs,fu] fr [fs,fu])&&(aj0 [fs,fu] fs [fu])) ((ai7 ld td jo ds ds)&&(ai7 ld xt gy ds ds)) ((ai7 0x6da5543ce2488600c2 tb rc a6 a6)&&(ai7 ld xq jb ds ds)) ((ai7 jh pp jo ds ds)&&(ai7 0x39031108400569c61d2222611a31df2a02de2962552d71d321419220a18b ob jo ds ds)))) (aj1 (aj1 ((aj0 [fr,fq,fv] fv [fr,fq])&&(ai7 0x2905845a259c2d15c55e35dd18d30748101f79961330e1886024a001a79418f30978362149b015 af2 jf fb eh)) ((ai7 0x46231f35e3e14203a339044e14a0070460c910808b0960530120d515411775c61975a001 wc jf et eg)&&(aj0 [fr,fs,fv,fu] fu [fr,fs,fv])) ((aj0 [fr,fs,fv] fs [fr,fv])&&(aj0 [fr,fv] fv [fr])) ((ai7 0x25028f1d12cd20e18c0c404529c25b2dd1d921a1988627e32562951d72d3214192 aa1 kn dv ds)&&(ai7 0x8562546d23d70d32a071e42311f70a18860630b6c900761a39d09900234530e xp la dx du))) (aj1 ((ai8 ej dx)&&(aj0 [gb] gb [])) ((ai7 0x2168126973950931a262332101f70b40910745b159343 iy lp dy dv)&&(aj0 [fr,fs,fq,fv] fq [fr,fs,fv])) ((aj0 [fr,fv] fr [fv])&&(h8 gr 12 14 fj)) ((ai7 0x5500d184d6ce24c58454358588170228051c51d8192184e24e31de5d62d22ca px vs ec dt)&&(ai7 0x6606d474e6087028538cd7878815cf48958330b405280 L3 px dt ec))) (aj1 ((ai7 0x5c644914a8c87474d835b05c7da3150167940d084e16301e0e112212005f084 ad6 ad2 a6 a6)&&(ai7 0x5909d01815c11a0db1050847c780b7868ca8888497d38977928168d4855391390 aa5 ad6 a6 a6)) ((ai7 xw ra aa5 a6 a6)&&(ai7 0x6136d571675765269479f18730d001 16357786560 mu dt du)) ((ai7 0x30d00159c55b5dd49951a4d879f187 gi gi du dt)&&(ai7 0x89058f11170d88e28c7c44c30456417021c081c51b81d69989a2188625614e351f5a025e2564951d721329419220a1c918b 7635468295 tc eo ed)) ((ai7 0x64a4c83497c604b71058e70f64d88c1116224a06210236dc55a0dd5445025834c14805055d4 187433675 vj eo ee)&&(ai8 eo du))) (aj1 ((h8 gh 11 14 eo)&&(ai7 0x1d305f75a2d41608c25c844e19201e75c5d68e21442ca4502550e12d7163 we ix ey eh)) ((ai7 0x1d305f75a2d41608c25c844e7585d28de1402c644c75c2d61628c45ca4502550e1 lc ix ey eh)&&(ai8 ey dz)) ((h8 yl 10 14 ey)&&(ai7 0x59054f5d14cd50e48c zl ky ed ei)) ((h8 zl 11 14 ed)&&(h8 jx 10 14 ff)))) (aj1 (aj1 ((ai7 0x69038f09120d50e80c7440832c15c28c06dc51b5dd25955a85886282119f4a051629324a209 yk ii a6 a6)&&(ai7 0x4805014c25435845c520748c4cd50e54f5905d151369981f 1573254 24966 du dr)) ((ai7 kt ll gy du ds)&&(ai7 yd yv px dx ec)) ((ai7 0x8c02c14425c31447457867873084898ca60b7cc78d78e4cf6106518127d37947956566978588197da79b7dc79d89e8df860 48330365760 tn fo ed)&&(ai7 0x58f11128d70e88c5c32c17428c059c55b5dd25955a8582a24e12e31df2601de2964952d71931941d2189207 10918505 tc eo ed)) ((ai7 0x3d030d0c400155c59b5dd49951a4d886279f24a187 13962105664 vs du dt)&&(ai7 0x8809a14b15d0c655285e2586c03cc6c755385f0d92413cd10a11c nz mm a6 a6))) (aj1 ((ai9 du fr eo)&&(aj0 [fr,fq,fu] fr [fq,fu])) ((ai9 du fu ey)&&(ai9 du fq fo)) ((ai7 kf 49085156205 jk du du)&&(ai7 0x45044f35130e7447036456c16026808dc89b7dd85979a8185e25a14e355f4a051e2d62951d72531942122ca2c91cb188 kv vl eo ee)) ((ai7 0x31031130d30e7848438858c17c280019c25b29d2d91da2188227a381f7a02162551972932d41d21ca20b187188 jy ix ff eh)&&(ai9 du fs ff))) (aj1 ((aj0 [fr,fs,gb,fu] fs [fr,gb,fu])&&(ai9 du gb ed)) ((aj0 [fr,gb,fu] gb [fr,fu])&&(ai7 0x89080f8d17cd84e78c08369b515209 sq ir du du)) ((h8 gk 12 14 fo)&&(ai8 fo du)) ((h8 gj 10 14 eg)&&(ai7 0x71911d89829c59a41b2812857c01c44c234328b8c65c844959359781239589f8a332140d411 oc pw eb dr))) (aj1 ((ai7 0x21468879f19330d6074990012556c97a361731148b19d00529670a oc oc ea eb)&&(ai7 0x81088f8d184d7ce78c2042832c52411c218051c59b5dd5594da4987e28211d62152d7293254192 ol od dw ds)) ((ai7 0x81c7908c47ca8562187de18c2c01c625239d7e31d11c534b3d720e2026486d465b7e134f1c30491d504d4c7 oj wp dw dy)&&(ai8 ee dw)) ((ai8 ee ec)&&(ai7 0x946820d56c30526401c64d87de34c653641116704157745 vw ra a6 a6)) ((ai8 ev dw)&&(ai8 ev eb)))) (aj1 (aj1 ((ai9 dw fs ev)&&(ai9 dw fq ee)) ((ai7 0x69468e79f61348d1873190016d56cf75775131260c716710 zn si a6 a6)&&(ai7 0x6d00d184d54e24c7046c370588158228069c55b59d81951a2182222612a379f4a019e5172932d22ca20b187 lq jo ea dw)) ((ai7 0x2309704b1110dd19f21328d2594a058e55a88c8583dc sj lq dw ea)&&(ai7 0x6d90dd85825c55a3db3c13c57c01c44c23433473cb8c63ca5c84494533578923d63d441585f86386286032140d3ce ko mt eb dr)) ((ai7 0x49961379f00118730d51a59c55b5dd ko ko ea eb)&&(ai8 fa ea))) (aj1 ((ai7 xx zf tc ee ed)&&(ai7 mv zk ze ee ee)) ((ai7 0x55058f5d14cd50e48c5845435c54c15024806dc86255624a mh jo dw dw)&&(ai8 fk dz)) ((ai7 0x2590dd8583dc55a2c18c04445c27c634a4c8812396322 gn gh dx dt)&&(ai7 0x2e025420e1c819a2828df8532cd8c77998817616d518f78961b70346319731d40519e61218c580422716290 zr mu dw eb)) ((ai9 dw gb er)&&(aj0 [fr,fs,fq,gb,fu] gb [fr,fs,fq,fu]))) (aj1 ((ai9 dw fu fk)&&(aj0 [fr,fs,fq,fu] fu [fr,fs,fq])) ((ai7 je gi gi ea dw)&&(ai7 0x3d038d8448838c58017c27806dc69955651324a207 og mt dw dr)) ((ai7 0x7808017c28438848c520738d513699 oh oh dw dr)&&(ai7 je gh gn eb dv)) ((ai7 yd lr yx a6 a6)&&(aj0 [fr,fs,fq,gb] fs [fr,fq,gb]))) (aj1 ((aj0 [fr,fq,gb] fr [fq,gb])&&(aj0 [fq,gb] fq [gb])) ((ai7 je gk gk ec du)&&(ai7 je zj zo ev fe)) ((ai7 0x31060f01118d48e78c0047432c15c28c061c25955a8587a229f5a049621318a ke lz fk en)&&(ai7 jh zm gj er eg)) ((ai7 ox po ij a6 a6)&&(ai7 0x80e84f8d17cd78c890 sq nt a6 a6)))))=true:=by decide +kernel
lemma f2:(aj1 (aj1 ((h8 gk 12 14 fa)&&((h8 ke 11 14 fk)&&(h8 zm 10 14 er))) (aj1 (h8 zj 11 14 ev) (ai7 0x29024f2d11cd20e18c2a22612e31df22019e oa yr du du) (ai7 0x1d335f3476da2543e00c284854e71829241e10088658c6dc8565620c43ca2502d746344b mr ot a6 a6) (ai9 dw fv eg)) (aj1 (aj0 [4032,fz,fv] fv [4032,fz]) (ai7 0x5d38df2902cd24f1d118c20e70a7476c964b606688141759 ad9 rq dt dv) (ai7 ox L5 iv dt dt) (ai7 je gh gn ea dw)) (aj1 (ai7 0x70f11188d58e28c7438c15c22c059c69b5dd81951a2182a22212e379f4a019e515213252187 gh gn ec dt) (ai7 0x7867c70c28483ce5546da26088a8cb gh gh dx ec) (ai7 xy gh gh dv dw) (ai7 0x6006c55570dd3d124b863641704682 184550091 ad6 a6 a6))) (aj1 ((ai7 0x970d111d04b0236951036cf71b64962121364d29919f81260c89851608469051c20a822394 mt ko a6 a6)&&((ai7 0x6dc5568620c424a3d0 og mt a6 a6)&&(ai7 0x59c4d87de34c0401c66525dd51a55b gi gi eb ea))) (aj1 (ai7 0x58f11188d70e28c5c38c17422c051b8192184e11de252 gi gi ec dt) (ai7 0x2c025221828c1de0d709d11106385381988d51b58f39c gi gi dv ea) (aj0 [4032,fz,fx,gg,fr,fs,fq,gb] gb [4032,fz,fx,gg,fr,fs,fq]) (aj0 [4032,fz,fx,gg,fr,fs,fq] 4032 [fz,fx,gg,fr,fs,fq])) (aj1 (aj0 [fz,fx,gg,fr,fs,fq] fx [fz,gg,fr,fs,fq]) (aj0 [fz,gg,fr,fs,fq] fz [gg,fr,fs,fq]) (aj0 [gg,fr,fs,fq] gg [fr,fs,fq]) (aj0 [fr,fs,fq] fr [fs,fq])) (aj1 (aj0 [63,4032,fz,fx,gg,fr,fs,fq,gb] fz [63,4032,fx,gg,fr,fs,fq,gb]) (aj0 [63,4032,fx,gg,fr,fs,fq,gb] 63 [4032,fx,gg,fr,fs,fq,gb]) (aj0 [4032,fx,gg,fr,fs,fq,gb] 4032 [fx,gg,fr,fs,fq,gb]) (aj0 [fx,gg,fr,fs,fq,gb] fx [gg,fr,fs,fq,gb]))) (aj1 ((aj0 [gg,fr,fs,fq,gb] gg [fr,fs,fq,gb])&&((aj0 [fr,fs,fq,gb] gb [fr,fs,fq])&&(aj0 [63,4032,fz,fx,gg,fv] fv [63,4032,fz,fx,gg]))) (aj1 (aj0 [63,4032,fz,fx,gg] 63 [4032,fz,fx,gg]) (aj0 [4032,fz,fx,gg] fx [4032,fz,gg]) (aj0 [4032,fz,gg] gg [4032,fz]) (h8 vm 13 14 dw)) (aj1 (h8 gr 12 14 dy) (h8 gr 12 14 ea) (ai7 rt 783813550 js dv dv) (ai7 0x44f39138d30e5845c35055414824c029c2db21d25919a1d82a22211a32df1e025e5154974934941891cb207188 16256958 ks du dr)) (aj1 (ai7 jh tf ku dt dt) (ai7 0xc26da3ce56084825414075844c5de8c62d24df4c710371b40f5a18892952e35cb ad0 px dx ec) (ai7 0x50e48c5d154f4cd590 lh nd dx dx) (aj0 [63,4032,fz,fx,gb] gb [63,4032,fz,fx]))) (aj1 (aj1 (ai7 0xc26da3ce860248554 ks yh dx ec) (ai7 oz 15711995 xk dx dx) (ai7 0x64b6066c970a74868769d65a4d74d435134e7e37e0045042 oa ad1 dr dr) (ai7 0x1962d42922172551d302216011e0a30e105f11c09a01815d0db05900414231044e lc ix ej ed)) (aj1 (ai7 0x29024f1d12cd20e18c04529c25b2dd1d921a1987e34d71cb oa nj ef ej) (ai7 xy tn lq ej ee) (ai9 dx 4032 ej) (aj0 [63,4032,fz,fx] 4032 [63,fz,fx])) (aj1 (ai9 dx fx ef) (aj0 [63,fz,fx] fx [63,fz]) (ai9 dx 63 fl) (aj0 [63,fz] 63 [fz])) (aj1 (ai9 dx fz ed) (h8 xo 11 14 eb) (ai7 0x7a049430e18861a002 11274987 xv a6 a6) (ai7 0x4c864904b7c634a6950978123967438c04448583dc88c gn gh a6 a6))))=true:=by decide +kernel
lemma j5:(aj1 (aj1 ((d0 rp 18466 139652 lf 0 0 6 Wk)&&(d0 jf ab4 sy wy 0 0 7 Wl)) ((d0 ix tz zx lf 0 0 7 Wm)&&(d0 ix tz zx lf 0 0 5 Wn)) ((d0 ja 4295049248 51539738644 lf 0 0 5 Uz)&&(d0 tg ae6 562561033 jl 2080 2145 7 Va)) ((d0 jx 101976098 562561477 gc ip 0x8a28a3 10 Vb)&&(d0 rh ae9 536871048 wy 0 0 7 Vd))) (aj1 ((d0 lw 85024 131348 lf 0 0 6 Ve)&&(d0 yy 100679682 8196 255 0 0 4 Vf)) ((d0 nd ae8 537010312 gx ia 0x248a1 9 Vg)&&(d0 ad4 ae8 553791689 gc 32 32 10 Vh)) ((d0 ku ae1 536871316 gx 2080 2147 8 Vj)&&(d0 pu 4295019008 42949804288 lf 0 0 6 Vk)) ((d0 pt 4295019040 42949804300 jl 2080 2145 8 Vl)&&(d0 kn 65568 51539738640 255 0 0 4 Vm))) (aj1 ((d0 jb ab2 L0 gx 32 33 7 Vn)&&(d0 zt 167804928 45634166784 wy 0 0 4 Vo)) ((d0 af0 101990400 17313792 lf 0 0 5 Vp)&&(d0 pp 4529900032 45634167168 gf ia 0x21922 9 Vt)) ((d0 ky aa8 45634167180 ga jd 0x8639a68a4922 11 Vu)&&(d0 zv tz 25773998364 gx 32 32 6 Vx)) ((d0 my 302317602 566898705 io ia 0x218a2 8 Vy)&&(d0 yw 84992 131328 255 0 0 4 Wa))) (aj1 ((d0 jb ab2 L0 gx ia 0x22863 8 Gg)&&(d0 sn 167774720 45634027648 lf 0 0 4 Gl)) ((d0 wp 336855040 20971520 255 0 0 4 Gm)&&(d0 nr 370412544 566755776 ju ip 0x862924 9 Gn)) ((d0 pc ae5 562561216 jl 0 0 8 Gq)&&(d0 tc 438304802 549978136 jl 0 0 8 Gs)) ((d0 af3 85024 135509 gx 32 32 7 Hf)&&(d0 lr 170131458 11828461577 gx 32 34 7 Hg))))=true:=by decide +kernel
lemma j6:(aj1 (aj1 ((d0 zp ae6 46733459465 io ia 0x24861 9 Hh)&&(d0 lz 101992482 562704837 gm gw 0x8e2862924 11 Hk)) ((d0 ma 438665216 21508096 gx 32 33 7 Hm)&&(d0 yr 438665218 21508121 gf ia 0x20862 9 Hn)) ((d0 sc 4298227744 60142256156 gc ia 0x228a2 9 Hr)&&(d0 vi 4801544226 62827143196 uc jd 0x8e28a28a28a2 12 Hx)) ((d0 xo 3524098 4731357 fy gw 0x8628a28a4 11 Hy)&&(d0 kp ty sy jl 32 32 8 Ib))) (aj1 ((d0 th ae9 553648329 jl 32 32 8 Id)&&(d0 kg ae2 ad8 gx 2080 2273 8 Ij)) ((d0 mz ae3 536871056 wy 0 0 5 Ix)&&(d0 ad3 234883618 553648589 ju 32 32 10 Jd)) ((d0 kp ty sy jl 32 33 7 Jj)&&(d0 mw ae1 553648597 ju 32 32 9 Jl)) ((d0 zd 4665379874 55327588821 gl 32 32 12 Jr)&&(d0 se 4295052320 51539738900 jl 32 34 8 Js))) (aj1 ((d0 zg ae3 54223962256 jl 0 0 8 Jt)&&(d0 ob 370492416 21508544 gf ip 0x8618a2 9 Jv)) ((d0 7722816 3524096 4198720 ab7 32 33 7 Jy)&&(d0 ks ae0 ad7 ju il 0x238608a3 9 Kp)) ((d0 ks ae0 ad7 ju 2080 2083 9 Kq)&&(d0 vl ab3 51539607828 lf 0 0 7 Kw)) ((d0 vk ab3 52613349717 ab7 32 32 8 Kx)&&(d0 pw ab4 20401095125 0x7ffffff 0 0 6 La))) (aj1 ((d0 vv 4298375682 11811684813 io ip 0x8a28a0 9 Ld)&&(d0 vo 4296280098 37589877189 io ia aa3 9 Le)) ((d0 ke aa9 zq gm gw 0x823924921 10 Lf)&&(d0 ke aa9 zq gm il 0x23924921 10 Lg)) ((d0 zi aa8 46724690381 gl 32 32 12 Lq)&&(d0 nx 4298231296 60142256384 gc ia 0x22862 9 Lr)) ((d0 mr 4298114562 sv io ip 0x8a1863 9 Ls)&&(d0 mf 4296359968 52626067477 io 2080 2274 8 Lu))))=true:=by decide +kernel
lemma m2:(aj1 (aj1 (d0 pm pe 55314624533 gm 2080 2082 9 Lv) ((d0 kg ae2 ad8 gx 2080 2146 7 Md)&&(d0 vx 1395712 13251008 ts 32 32 8 Me)) (d0 yz 4665461760 55327732160 gl 32 32 11 Mj) ((d0 lp ab0 zw iz gw 0x8a2823964 10 Mp)&&(d0 lp ab0 zw iz ip 0x823964 10 Mq))) (aj1 (d0 vs 4664148992 19327361408 gx 0 0 7 Mw) ((d0 mu ab1 St gx 32 32 6 Mx)&&(d0 yl 204737056 562037069 gf ia 0x238a2 10 Na)) (d0 tn 238289410 17301965 gf ip 0x8e38a1 9 Ng) ((d0 mu ab1 St gx 32 33 6 Nt)&&(d0 mt ty 20417872341 io 32 33 8 Nx))) (aj1 (d0 ze 4664066082 55314481173 ts 32 32 9 Nz) ((d0 lq 4533256194 11828461581 gf ia 0x23921 9 Og)&&(d0 zo oe 46733459657 gm 32 32 11 Om)) (d0 zy 4665377794 20422590933 gm 32 32 10 Ox) ((d0 vq 4801431040 27922006400 gc 32 32 8 Oy)&&(d0 mq aa6 sv ga gw 0x8628a48a1 10 Oz))) (aj1 (d0 mq aa6 sv ga gw 0x8628a48a2 10 Pa) ((d0 ko ae5 46733459648 io 2080 2210 7 Ph)&&(d0 vm 4533307938 46733603277 ph 32 32 13 Pn)) (d0 xk 438665250 566898713 fy il 0x208e48a2 10 Pw) ((d0 ad1 405016096 566231129 gf 32 32 9 Py)&&(d0 nj 2461216 12718169 gf ia 0x22861 9 Qa))))=true:=by decide +kernel
lemma b6:(aj1 (aj1 ((j2 gr ng nf fw)&&(j2 iv xg vu gx)) ((j2 ig af4 ab6 gc)&&(j2 gy ub sh gc)) ((j2 jm wo wj fy)&&(j2 gp md ni gc)) ((j2 ie wr wl gc)&&(j2 jg 2457632 12718105 gx))) (aj1 ((j2 ir rm rj gc)&&(j2 ij pe sg gf)) ((j2 gq nm lx ga)&&(j2 jp aa2 xu gc)) ((j2 gz oe rk gf)&&(j2 ii rn pn ga)) ((j2 gj mj lk gf)&&(j2 c6 iw jq ft))) (aj1 ((j2 ic pf pd fy)&&(j2 iq tm ti ga)) ((j2 ik ua sx nh)&&(j2 js yu yq gc)) ((j2 iu tx sf gl)&&(j2 jo aa7 zh gf)) ((j2 jn wq wk gm)&&(j2 iy xi vt iz))) (aj1 ((j2 gi ro rb gf)&&(j2 gh ml lv fy)) ((j2 gk jr jt fw)&&(j2 jk xh vn fy)) ((j2 gn np mi fy)&&(j2 gv nn ms fw)) ((j2 it tk tj fy)&&(j2 ji wn xr ga))))=true:=by decide +kernel
lemma e9:(aj1 (aj1 (aj1 (b5 gr 32 33 12 Vc) (b5 gr 32 33 12 Vi) (b5 iv 2080 2209 7 Vq) (b5 iv 32 33 7 Vr)) (aj1 (b5 iv 32 33 7 Vs) (b5 gr 32 32 12 Vv) (b5 gr 32 34 12 Vw) (b5 ig 32 33 9 Vz)) (aj1 (b5 gy ia 0x22824 9 Gh) (b5 ig 32 32 9 Gi) (b5 ig 32 32 9 Gj) (b5 ig ip 0x9248a1 9 Gk)) (aj1 (b5 jm ip 0x8a08e4 10 Go) (b5 gp 32 33 9 Gp) (b5 gp 2080 2082 9 Gr) (b5 gp 32 32 9 Gt))) (aj1 (aj1 (b5 gp 2080 2082 9 Gu) (b5 gp 32 34 9 Gv) (b5 ie 32 32 9 Gw) (b5 ie 32 33 9 Gx)) (aj1 (b5 ie 32 33 9 Gy) (b5 ie 32 33 9 Gz) (b5 ie ia 0x23921 9 Ha) (b5 gr jv 0x9a28a18a39249638e6 12 Hb)) (aj1 (b5 jg 0 0 8 Hc) (b5 jg 0 0 8 Hd) (b5 jg 2080 2209 8 He) (b5 ir 2080 2144 8 Hi)) (aj1 (b5 ir 2080 2208 8 Hj) (b5 ij il 0x238a28a2 9 Hl) (b5 gq il 0x238618a3 11 Ho) (b5 jp ip 0x8628a1 9 Hp))) (aj1 (aj1 (b5 gq jd 0x8618619248a3 11 Hq) (b5 ij ia 0x208a2 8 Hs) (b5 iv 0 0 6 Ht) (b5 ij il 0x228628a2 8 Hu)) (aj1 (b5 ij ip 0x8a18a2 8 Hv) (b5 ij il 0x218a28a2 8 Hw) (b5 gz ia 0x208a2 9 Hz) (b5 ii 2080 2080 10 Ia)) (aj1 (b5 gz 32 32 9 Ic) (b5 gz 32 32 9 Ie) (b5 gz 32 33 9 If) (b5 gz 32 33 9 Ig)) (aj1 (b5 gz ia 0x248e1 9 Ih) (b5 ii 2080 2144 10 Ii) (b5 gz ia 0x20862 9 Ik) (b5 gy 32 32 9 Il))) (aj1 (aj1 (b5 gy 32 33 9 Im) (b5 gy gw 0x8a38e4862 9 In) (b5 gy pl 0x228e3924862 9 Io) (b5 ii 2080 2080 10 Ip)) (aj1 (b5 gj ip 0x8638a4 9 Iq) (b5 gj 32 32 9 Ir) (b5 gj 32 32 9 Is) (b5 gj ip 0x8e18a4 9 It)) (aj1 (b5 gj il 0x248e18a4 9 Iu) (b5 gj ip 0x8e18a4 9 Iv) (b5 gj 32 33 9 Iw) (b5 gj il 0x218638e3 9 Iy)) (aj1 (b5 ii 2080 2144 10 Iz) (b5 ii 32 32 10 Ja) (b5 ii 32 32 10 Jb) (b5 c6 il 0x24965963 14 Jc))))=true:=by decide +kernel
lemma f0:(aj1 (aj1 (aj1 (b5 ic 32 32 11 Je) (b5 gp 32 32 9 Jf) (b5 gp 32 32 9 Jg) (b5 gp 32 32 9 Jh)) (aj1 (b5 gp 32 32 9 Ji) (b5 gp 2080 2148 9 Jk) (b5 ic jv 0x8618619a68e3861861 11 Jm) (b5 ic jz 0x218619a68e3861861 11 Jn)) (aj1 (b5 ic jz 0x228619a68e3861861 11 Jo) (b5 ic jz 0x218e19a68e3861861 11 Jp) (b5 ic jz 0x258619a68e3861861 11 Jq) (b5 gj il 0x21864861 10 Ju)) (aj1 (b5 jp 32 33 9 Jw) (b5 jp 32 32 9 Jx) (b5 jp ia 0x21862 9 Jz) (b5 jp ip 0x8e1861 9 Ka))) (aj1 (aj1 (b5 gq 2080 2080 10 Kb) (b5 gq 2080 2080 10 Kc) (b5 gq 2080 2145 10 Kd) (b5 gq gw 0x8a0924963 10 Ke)) (aj1 (b5 gq 32 32 10 Kf) (b5 gq 32 33 10 Kg) (b5 gq 32 32 10 Kh) (b5 gq ip 0x8a28a4 10 Ki)) (aj1 (b5 gq 32 32 10 Kj) (b5 gq 32 33 10 Kk) (b5 gq jd 0x8649249248a2 10 Kl) (b5 iq 2080 2080 10 Km)) (aj1 (b5 iq 2080 2081 10 Kn) (b5 iq 2080 2080 10 Ko) (b5 iq 32 32 10 Kr) (b5 iq 2080 2082 10 Ks))) (aj1 (aj1 (b5 iq ia 0x20924 10 Kt) (b5 ik 32 33 9 Ku) (b5 ik 32 33 9 Kv) (b5 ik 32 32 9 Ky)) (aj1 (b5 ik 32 33 9 Kz) (b5 ik 2080 2210 9 Lb) (b5 c6 jd 0xa249248e38e4 14 Lc) (b5 gr jd 0x9249219628e3 12 Lh)) (aj1 (b5 gr me 0x8219628e38e3923 12 Li) (b5 gr jj 0x209628e38e3923 12 Lj) (b5 js 32 32 9 Lk) (b5 js 32 32 9 Ll)) (aj1 (b5 js ip 0x8608a1 9 Lm) (b5 js 2080 2209 9 Ln) (b5 gr me 0x8a19628e38e3923 12 Lo) (b5 gr jj 0x219628e38e3923 12 Lp))) (aj1 (aj1 (b5 iu 32 34 11 Lt) (b5 iu kl oy 11 Lw) (b5 iu kl oy 11 Lx) (b5 iu kl af5 11 Ly)) (aj1 (b5 iu jv 0x8a18a48a29659a69a2 11 Lz) (b5 c6 gw 0xa22924924 14 Ma) (b5 jo 2080 2082 8 Mb) (b5 jo 2080 2211 8 Mc)) (aj1 (b5 jm jj 0x208618a4924961 10 Mf) (b5 jm jd 0x861864924961 10 Mg) (b5 jm jj 0x228618a4924961 10 Mh) (b5 jm jj 0x21862924925961 10 Mi)) (aj1 (b5 jn 32 34 10 Mk) (b5 jn pl 0x218e4925861 10 Ml) (b5 jn 32 34 10 Mm) (b5 jn 32 34 10 Mn))))=true:=by decide +kernel
lemma f1:(aj1 (aj1 (aj1 (b5 jn gw 0x865922921 10 Mo) (b5 iy 32 34 10 Mr) (b5 iy 32 34 10 Ms) (b5 iy 32 32 10 Mt)) (aj1 (b5 iy il 0x218a5922 10 Mu) (b5 c6 im xe 14 Mv) (b5 gi il 0x22924921 9 My) (b5 gh gw 0x9628a5961 11 Mz)) (aj1 (b5 gk 32 32 12 Nb) (b5 gk 32 33 12 Nc) (b5 gk 32 33 12 Nd) (b5 gk 32 32 12 Nf)) (aj1 (b5 jk 32 32 10 Nh) (b5 jk 32 34 10 Ni) (b5 jk 32 33 10 Nj) (b5 jk gw 0x9239248a4 10 Nk))) (aj1 (aj1 (b5 ir 32 33 9 Nl) (b5 ir 2080 2209 9 Nm) (b5 ir 2080 2211 9 Nn) (b5 ir 32 33 9 No)) (aj1 (b5 ir ia 0x238a3 9 Np) (b5 gk jv 0x9a69a28629e48e5862 12 Nq) (b5 c6 gw 0x8648e5965 14 Nr) (b5 gi ia 0x208e3 8 Ns)) (aj1 (b5 gi ia 0x218e3 8 Nu) (b5 gi ia aa3 8 Nv) (b5 jo 32 34 8 Nw) (b5 gn gw 0x9238618e1 10 Ny)) (aj1 (b5 gn 32 32 10 Oa) (b5 gn gw 0x8e1863864 10 Ob) (b5 gn 32 32 10 Oc) (b5 gh 32 32 10 Od))) (aj1 (aj1 (b5 gn pl 0x23961965861 10 Oe) (b5 gh 32 34 10 Of) (b5 gh 32 32 10 Oh) (b5 gh il 0x248e1861 10 Oi)) (aj1 (b5 gn 2080 2081 10 Oj) (b5 gh gw 0x923965861 10 Ok) (b5 gk jw ab8 12 Ol) (b5 gk 32 32 12 On)) (aj1 (b5 gk 32 32 12 Oo) (b5 gk 32 33 12 Op) (b5 gk jc wf 12 Oq) (b5 gv 32 32 11 Os)) (aj1 (b5 gp ip 0x8e08a4 9 Ot) (b5 gv 2080 2145 11 Ou) (b5 gv ia 0x22822 11 Ov) (b5 gv 2080 2082 11 Ow))) (aj1 (aj1 (b5 gv 2080 2080 11 Pb) (b5 gv 2080 2209 11 Pc) (b5 gn 2080 2080 10 Pd) (b5 gn 32 32 10 Pe)) (aj1 (b5 gh 32 32 10 Pf) (b5 gh 32 32 10 Pg) (b5 gi ia 0x208e3 8 Pi) (b5 gi ia aa3 8 Pj)) (aj1 (b5 gh ac4 ac3 10 Pk) (b5 gv ia 0x21822 11 Pl) (b5 gv 2080 2082 11 Pm) (b5 c6 gw 0x825962964 14 Po)) (aj1 (b5 it 2080 2080 10 Pp) (b5 it 32 32 10 Pq) (b5 it 2080 2145 10 Pr) (b5 it 2080 2081 10 Ps))))=true:=by decide +kernel
lemma t9:(((((b5 it ip 0x8628a2 10 Pt)&&((b5 it ia 0x22920 10 Pu)&&(b5 c6 jd 0x8a48e48e38e7 14 Pv)))&&((b5 ji 2080 2080 10 Px)&&((b5 ji 32 32 10 Pz)&&(b5 ji 32 32 10 Qb))))&&((b5 ji 32 32 10 Qc)&&((b5 ji il 0x248a2922 10 Qd)&&(b5 c6 me 0x8e38e49a69638e4 14 Qe))))&&((((b5 c6 jj 0x21a24924963924 14 Qf)&&(b5 ic 32 33 10 Qg))&&(b5 ic 32 32 10 Qh))&&(b5 c6 gu ru 14 Qi)))=true:=by decide +kernel
lemma W2:((((!q7 ft gw 0x8648e5965 14 (j4 c6 iw Nr du))&&(!q7 ft gw 0x825962964 14 (j4 c6 iw Po ee)))&&(!q7 ft jd 0x8a48e48e38e7 14 (j4 c6 iw Pv dz)))&&(!q7 ft jj 0x21a24924963924 14 (j4 c6 iw Qf ec)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(aj1 (aj1 (a4 rp 18466 139652 lf 0 0 6 [] Wk ds) (a4 jf ab4 sy wy 0 0 7 [] Wl eg) (a4 ix tz zx lf 0 0 7 [] Wm eh) (a4 ix tz zx lf 0 0 5 [] Wn a6)) (aj1 (a4 ja 4295049248 51539738644 lf 0 0 5 [] Uz a6) (a4 jx 101976098 562561477 gc ip 0x8a28a3 10 [] Vb es) (a4 gr ng nf fw 32 33 12 [] Vc fj) (a4 rh ae9 536871048 wy 0 0 7 [] Vd ef)) (aj1 (a4 lw 85024 131348 lf 0 0 6 [] Ve ds) (a4 yy 100679682 8196 255 0 0 4 [] Vf eb) (a4 ad4 ae8 553791689 gc 32 32 10 [] Vh ef) (a4 gr ng nf fw 32 33 12 [fz] Vi ep)) (aj1 (a4 pu 4295019008 42949804288 lf 0 0 6 [] Vk ei) (a4 pt 4295019040 42949804300 jl 2080 2145 8 [] Vl ei) (a4 kn 65568 51539738640 255 0 0 4 [] Vm ds) (a4 jb ab2 L0 gx 32 33 7 [] Vn ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(aj1 (aj1 (a4 zt 167804928 45634166784 wy 0 0 4 [] Vo ei) (a4 af0 101990400 17313792 lf 0 0 5 [] Vp ec) (a4 iv xg vu gx 2080 2209 7 [] Vq fd) (a4 iv xg vu gx 32 33 7 [fq] Vr ek)) (aj1 (a4 iv xg vu gx 32 33 7 [fq,fv] Vs dt) (a4 gr ng nf fw 32 32 12 [4032,fz] Vv el) (a4 gr ng nf fw 32 34 12 [4032,ib,fz] Vw ek) (a4 zv tz 25773998364 gx 32 32 6 [] Vx a6)) (aj1 (a4 ig af4 ab6 gc 32 33 9 [] Vz em) (a4 yw 84992 131328 255 0 0 4 [] Wa ds) (a4 gy ub sh gc ia 0x22824 9 [] Gh dr) (a4 ig af4 ab6 gc 32 32 9 [fr,fu] Gi ew)) (aj1 (a4 ig af4 ab6 gc 32 32 9 [fr,fq,fu] Gj el) (a4 ig af4 ab6 gc ip 0x9248a1 9 [fr,fq,fv,fu] Gk ds) (a4 sn 167774720 45634027648 lf 0 0 4 [] Gl a6) (a4 wp 336855040 20971520 255 0 0 4 [] Gm dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(aj1 ((a4 gp md ni gc 32 33 9 [] Gp fc)&&((a4 gp md ni gc 2080 2082 9 [63] Gr ek)&&(a4 gp md ni gc 32 32 9 [63,fx] Gt ep))) (aj1 (a4 gp md ni gc 2080 2082 9 [63,4032,fx] Gu fj) (a4 ie wr wl gc 32 32 9 [] Gw en) (a4 ie wr wl gc 32 33 9 [fr] Gx eu) (a4 ie wr wl gc 32 33 9 [fr,fs] Gy fg)) ((a4 ie wr wl gc 32 33 9 [fr,fs,fu] Gz fc)&&((a4 jg 2457632 12718105 gx 0 0 8 [fu] Hc en)&&(a4 jg 2457632 12718105 gx 0 0 8 [fr,fu] Hd fc))) (aj1 (a4 af3 85024 135509 gx 32 32 7 [] Hf ds) (a4 lr 170131458 11828461577 gx 32 34 7 [] Hg er) (a4 ir rm rj gc 2080 2144 8 [] Hi dz) (a4 ir rm rj gc 2080 2208 8 [fu] Hj a6)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma O1:((((a4 ij pe sg gf il 0x238a28a2 9 [] Hl dr)&&(a4 ma 438665216 21508096 gx 32 33 7 [] Hm du))&&(a4 yr 438665218 21508121 gf ia 0x20862 9 [] Hn du))&&((a4 gq nm lx ga il 0x238618a3 11 [] Ho et)&&(a4 jp aa2 xu gc ip 0x8628a1 9 [] Hp dz)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(aj1 (aj1 (a4 sc 4298227744 60142256156 gc ia 0x228a2 9 [] Hr dr) (a4 ij pe sg gf ia 0x208a2 8 [] Hs dt) (a4 iv xg vu gx 0 0 6 [] Ht a6) (a4 ij pe sg gf il 0x228628a2 8 [fx] Hu dy)) (aj1 (a4 ij pe sg gf ip 0x8a18a2 8 [fx,fv] Hv ec) (a4 vi 4801544226 62827143196 uc jd 0x8e28a28a28a2 12 [] Hx dr) (a4 gz oe rk gf ia 0x208a2 9 [] Hz du) (a4 ii rn pn ga 2080 2080 10 [] Ia ec)) (aj1 (a4 kp ty sy jl 32 32 8 [] Ib eg) (a4 gz oe rk gf 32 32 9 [] Ic ez) (a4 th ae9 553648329 jl 32 32 8 [] Id ef) (a4 gz oe rk gf 32 32 9 [fr] Ie ex)) (aj1 (a4 gz oe rk gf 32 33 9 [fr,fs] If es) (a4 gz oe rk gf 32 33 9 [fr,fs,fu] Ig ef) (a4 ii rn pn ga 2080 2144 10 [fq] Ii eb) (a4 gz oe rk gf ia 0x20862 9 [] Ik dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(aj1 (aj1 (a4 gy ub sh gc 32 32 9 [] Il fb) (a4 gy ub sh gc 32 33 9 [fs] Im et) (a4 gy ub sh gc gw 0x8a38e4862 9 [fs,fu] In el) (a4 gy ub sh gc pl 0x228e3924862 9 [fs,fv,fu] Io ds)) (aj1 (a4 ii rn pn ga 2080 2080 10 [fs,fq] Ip dz) (a4 gj mj lk gf 32 32 9 [] Ir dt) (a4 gj mj lk gf 32 32 9 [] Is dw) (a4 gj mj lk gf ip 0x8e18a4 9 [] It eu)) (aj1 (a4 gj mj lk gf il 0x248e18a4 9 [fs] Iu fh) (a4 gj mj lk gf ip 0x8e18a4 9 [fs,fq] Iv fg) (a4 mz ae3 536871056 wy 0 0 5 [] Ix a6) (a4 ii rn pn ga 2080 2144 10 [fs,fq,fu] Iz dy)) (aj1 (a4 ii rn pn ga 32 32 10 [fs,fq,fv,fu] Ja ds) (a4 ii rn pn ga 32 32 10 [ib,fs,fq,fv,fu] Jb a6) (a4 ad3 234883618 553648589 ju 32 32 10 [] Jd ef) (a4 ic pf pd fy 32 32 11 [] Je ek)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(aj1 (aj1 (a4 gp md ni gc 32 32 9 [] Jf fd) (a4 gp md ni gc 32 32 9 [fq] Jg ex) (a4 gp md ni gc 32 32 9 [fs,fq] Jh ek) (a4 gp md ni gc 32 32 9 [] Ji ea)) (aj1 (a4 kp ty sy jl 32 33 7 [] Jj dt) (a4 ic pf pd fy jv 0x8618619a68e3861861 11 [fv] Jm fd) (a4 ic pf pd fy jz 0x218619a68e3861861 11 [fq,fv] Jn ex) (a4 ic pf pd fy jz 0x228619a68e3861861 11 [fs,fq,fv] Jo ez)) (aj1 (a4 ic pf pd fy jz 0x218e19a68e3861861 11 [fr,fs,fq,fv] Jp es) (a4 zd 4665379874 55327588821 gl 32 32 12 [] Jr dt) (a4 ob 370492416 21508544 gf ip 0x8618a2 9 [] Jv du) (a4 jp aa2 xu gc 32 33 9 [] Jw eh)) (aj1 (a4 jp aa2 xu gc 32 32 9 [fq,fu] Jx ep) (a4 7722816 3524096 4198720 ab7 32 33 7 [] Jy du) (a4 jp aa2 xu gc ia 0x21862 9 [fq,fv,fu] Jz ej) (a4 gq nm lx ga 2080 2080 10 [] Kb dv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(aj1 (aj1 (a4 gq nm lx ga 2080 2080 10 [4032] Kc du) (a4 gq nm lx ga 2080 2145 10 [4032,fz] Kd dr) (a4 gq nm lx ga 32 32 10 [63,4032,fz,gb] Kf ds) (a4 gq nm lx ga 32 33 10 [63,4032,ib,fz] Kg ea)) (aj1 (a4 gq nm lx ga 32 32 10 [63,4032,ib,fz,fr] Kh ec) (a4 gq nm lx ga 32 32 10 [63,4032,ib,fz,fr,fq,gb] Kj dy) (a4 gq nm lx ga 32 33 10 [63,4032,ib,fz,fr,fq,gb,fv] Kk dz) (a4 iq tm ti ga 2080 2080 10 [] Km dv)) (aj1 (a4 iq tm ti ga 2080 2081 10 [4032] Kn du) (a4 iq tm ti ga 2080 2080 10 [4032,fz] Ko dt) (a4 ks ae0 ad7 ju il 0x238608a3 9 [] Kp eu) (a4 ks ae0 ad7 ju 2080 2083 9 [fs] Kq dr)) (aj1 (a4 iq tm ti ga 32 32 10 [4032,fz,fx] Kr dr) (a4 iq tm ti ga 2080 2082 10 [63,4032,fz,fx] Ks dy) (a4 iq tm ti ga ia 0x20924 10 [63,4032,fz,fx,fv] Kt a6) (a4 ik ua sx nh 32 33 9 [] Ku en)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(aj1 (aj1 (a4 ik ua sx nh 32 33 9 [fr] Kv fh) (a4 vl ab3 51539607828 lf 0 0 7 [] Kw ee) (a4 vk ab3 52613349717 ab7 32 32 8 [] Kx ee) (a4 ik ua sx nh 32 32 9 [fr,fq] Ky eu)) (aj1 (a4 ik ua sx nh 32 33 9 [fr,fs,fq] Kz fc) (a4 pw ab4 20401095125 0x7ffffff 0 0 6 [] La dr) (a4 vv 4298375682 11811684813 io ip 0x8a28a0 9 [] Ld dr) (a4 ke aa9 zq gm gw 0x823924921 10 [] Lf fa)) (aj1 (a4 ke aa9 zq gm il 0x23924921 10 [fr] Lg dw) (a4 gr ng nf fw jd 0x9249219628e3 12 [] Lh em) (a4 gr ng nf fw me 0x8219628e38e3923 12 [ib] Li ez) (a4 gr ng nf fw jj 0x209628e38e3923 12 [ib,fx] Lj en)) (aj1 (a4 js yu yq gc 32 32 9 [] Lk fm) (a4 js yu yq gc 32 32 9 [fs] Ll eh) (a4 js yu yq gc ip 0x8608a1 9 [fs,fq] Lm ep) (a4 gr ng nf fw me 0x8a19628e38e3923 12 [63,ib,fx] Lo fe)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w9:(((((a4 zi aa8 46724690381 gl 32 32 12 [] Lq ei)&&(a4 mr 4298114562 sv io ip 0x8a1863 9 [] Ls ed))&&((a4 iu tx sf gl 32 34 11 [] Lt et)&&((a4 mf 4296359968 52626067477 io 2080 2274 8 [] Lu ds)&&(a4 pm pe 55314624533 gm 2080 2082 9 [] Lv ds))))&&((a4 iu tx sf gl kl oy 11 [fu] Lw fb)&&(a4 iu tx sf gl kl oy 11 [fs,fu] Lx em)))&&((a4 iu tx sf gl kl af5 11 [fr,fs,fu] Ly ew)&&((a4 jo aa7 zh gf 2080 2082 8 [] Mb el)&&(a4 jo aa7 zh gf 2080 2211 8 [fv] Mc ds))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(aj1 (aj1 (a4 kg ae2 ad8 gx 2080 2146 7 [] Md ds) (a4 vx 1395712 13251008 ts 32 32 8 [] Me ds) (a4 jm wo wj fy jj 0x208618a4924961 10 [] Mf em) (a4 jm wo wj fy jd 0x861864924961 10 [fr] Mg ew)) (aj1 (a4 jm wo wj fy jj 0x228618a4924961 10 [fr,fq] Mh el) (a4 yz 4665461760 55327732160 gl 32 32 11 [] Mj ds) (a4 jn wq wk gm 32 34 10 [] Mk em) (a4 jn wq wk gm pl 0x218e4925861 10 [fr] Ml el)) (aj1 (a4 jn wq wk gm 32 34 10 [fr,fv] Mm fb) (a4 jn wq wk gm 32 34 10 [fr,fs,fv] Mn et) (a4 lp ab0 zw iz ip 0x823964 10 [gb] Mq dv) (a4 iy xi vt iz 32 34 10 [fv] Mr em)) (aj1 (a4 iy xi vt iz 32 34 10 [fr,fv] Ms fb) (a4 iy xi vt iz 32 32 10 [fr,fs,fv] Mt ew) (a4 mu ab1 St gx 32 32 6 [] Mx du) (a4 gk jr jt fw 32 32 12 [] Nb eo)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(aj1 (aj1 (a4 gk jr jt fw 32 33 12 [fr] Nc ff) (a4 gk jr jt fw 32 33 12 [fr,fs] Nd ey) (a4 gk jr jt fw 32 32 12 [fr,fs,fu] Nf ed) (a4 tn 238289410 17301965 gf ip 0x8e38a1 9 [] Ng ed)) (aj1 (a4 jk xh vn fy 32 32 10 [] Nh fo) (a4 jk xh vn fy 32 34 10 [fq] Ni ey) (a4 jk xh vn fy 32 33 10 [fq,fu] Nj eo) (a4 ir rm rj gc 32 33 9 [] Nl eo)) (aj1 (a4 ir rm rj gc 2080 2211 9 [fr,fu] Nn ed) (a4 ir rm rj gc 32 33 9 [fr,gb,fu] No ff) (a4 gi ro rb gf ia 0x208e3 8 [] Ns ee) (a4 mu ab1 St gx 32 33 6 [] Nt eb)) (aj1 (a4 ze 4664066082 55314481173 ts 32 32 9 [] Nz ee) (a4 gn np mi fy 32 32 10 [fr] Oa ee) (a4 gn np mi fy 32 32 10 [fr,fs,fq] Oc fk) (a4 gh ml lv fy 32 32 10 [] Od dt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(aj1 (aj1 (a4 gh ml lv fy 32 34 10 [] Of er) (a4 gh ml lv fy 32 32 10 [gb] Oh ee) (a4 gn np mi fy 2080 2081 10 [] Oj dv) (a4 zo oe 46733459657 gm 32 32 11 [] Om fe)) (aj1 (a4 gk jr jt fw 32 32 12 [fr,fq] On ev) (a4 gk jr jt fw 32 32 12 [fr,fs,fq] Oo fk) (a4 gk jr jt fw 32 33 12 [fr,fs,fq,fu] Op er) (a4 gv nn ms fw 32 32 11 [] Os dv)) (aj1 (a4 gv nn ms fw 2080 2145 11 [4032] Ou du) (a4 gv nn ms fw ia 0x22822 11 [4032,fz] Ov eg) (a4 gv nn ms fw 2080 2082 11 [4032,fz,fv] Ow dw) (a4 zy 4665377794 20422590933 gm 32 32 10 [] Ox dt)) (aj1 (a4 vq 4801431040 27922006400 gc 32 32 8 [] Oy dt) (a4 mq aa6 sv ga gw 0x8628a48a1 10 [] Oz ek) (a4 gv nn ms fw 2080 2080 11 [4032,fz,gg] Pb dt) (a4 gv nn ms fw 2080 2209 11 [4032,fz,fx,gg] Pc dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(aj1 (aj1 (a4 gn np mi fy 2080 2080 10 [] Pd es) (a4 gn np mi fy 32 32 10 [fu] Pe dt) (a4 gh ml lv fy 32 32 10 [4032,fx,gg,fr,fs,fq,gb] Pf dr) (a4 gh ml lv fy 32 32 10 [63,4032,fx,gg,fr,fs,fq,gb] Pg du)) (aj1 (a4 ko ae5 46733459648 io 2080 2210 7 [] Ph a6) (a4 gi ro rb gf ia 0x208e3 8 [4032,fz,fx,gg,fr,fs,fq] Pi dx) (a4 gv nn ms fw ia 0x21822 11 [63,4032,fz,fx,gg] Pl dy) (a4 gv nn ms fw 2080 2082 11 [63,4032,fz,fx,gg,fv] Pm a6)) (aj1 (a4 vm 4533307938 46733603277 ph 32 32 13 [] Pn dw) (a4 it tk tj fy 2080 2080 10 [] Pp dv) (a4 it tk tj fy 32 32 10 [4032] Pq du) (a4 it tk tj fy 2080 2145 10 [4032,fz] Pr dt)) (aj1 (a4 it tk tj fy 2080 2081 10 [4032,fz,fx] Ps dr) (a4 it tk tj fy ip 0x8628a2 10 [63,4032,fz,fx] Pt dx) (a4 it tk tj fy ia 0x22920 10 [63,4032,fz,fx,gb] Pu a6) (a4 xk 438665250 566898713 fy il 0x208e48a2 10 [] Pw dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma C6:((((a4 ji wn xr ga 2080 2080 10 [] Px du)&&((a4 ad1 405016096 566231129 gf 32 32 9 [] Py dr)&&(a4 ji wn xr ga 32 32 10 [fz] Pz fl)))&&((a4 ji wn xr ga 32 32 10 [63,fz] Qb ef)&&(a4 ji wn xr ga 32 32 10 [63,fz,fx] Qc ej)))&&((a4 ic pf pd fy 32 33 10 [] Qg ea)&&(a4 ic pf pd fy 32 32 10 [fr] Qh a6)))=true:=by decide +kernel
abbrev an4:=H j5
lemma s0:V rp ds 6:=d7 (O (H an4)) a3 (H (H p8))
abbrev am6:=H a9
abbrev av4:=H am6
lemma s1:V ly dz 6:=Z (O (H av4)) s0
lemma i2:V ad5 dz 6:=Z (N (H av4)) s1
lemma E3:V jf eg 7:=d7 (N (H an4)) a3 (G (H p8))
lemma Dx:V yo es 7:=Z (O (G av4)) E3
lemma P1:V ix eh 7:=d7 (O (G an4)) a3 (E (H p8))
lemma q1W:V ri es 7:=Z (N (G av4)) P1
lemma Wo:d5 ix 5:=x3 (N (G an4)) a3 (F (H p8))
lemma E4:d5 lg 5:=e0 (Z (O (E av4)) (c9 Wo))
lemma w7:d5 kz 5:=e0 (Z (N (E av4)) (c9 E4))
lemma W3:d5 sk 5:=e0 (Z (O (F av4)) (c9 w7))
lemma W4:d5 lw 5:=e0 (Z (N (F av4)) (c9 W3))
abbrev at2:=G am6
lemma I4:d5 jy 5:=e0 (Z (O (H at2)) (c9 W4))
lemma u0:d5 ja 5:=x3 (O (E an4)) a3 (H (G p8))
lemma y6:d5 kc 5:=e0 (Z (N (H at2)) (c9 u0))
lemma D6:d5 pk 5:=e0 (Z (O (G at2)) (c9 y6))
lemma I5:d5 oi 5:=e0 (Z (N (G at2)) (c9 D6))
lemma B2:d5 ss 5:=e0 (Z (O (E at2)) (c9 I5))
lemma y7:d5 kv 5:=e0 (Z (N (E at2)) (c9 B2))
set_option maxHeartbeats 0 in
lemma q1v:a4 tg ae6 562561033 jl 2080 2145 7 [] Va a6=true:=by decide +kernel
lemma I6:d5 tg 7:=x3 (N (E an4)) (I I4 (I y7 a3)) q1v
lemma B3:d5 nv 7:=e0 (Z (O (F at2)) (c9 I6))
lemma Wb:V jx es 10:=d7 (O (F an4)) (I (a8 (N (F at2)) i2) (I Dx (I q1W (I (a5 2031 B3) a3)))) (G (G p8))
abbrev ap2:=E am6
lemma q1B:V lm fl 10:=Z (O (H ap2)) Wb
lemma q1C:V ig fj 10:=Z (N (H ap2)) q1B
abbrev an0:=H e9
abbrev am8:=H b6
abbrev av6:=H am8
abbrev bb1:=O av6
lemma q1D:U gr fj 12 []:=b9 (b7 bb1 (H (H an0))) (I q1C a3) (E (G p8))
lemma O4:V rh ef 7:=d7 (N (F an4)) a3 (F (G p8))
abbrev am3:=G j5
lemma B4:V lw ds 6:=d7 (O (H am3)) a3 (H (E p8))
lemma Wc:V ny dv 6:=Z (O (G ap2)) B4
lemma Dg:V ym dx 6:=Z (N (G ap2)) Wc
lemma Wd:V yy eb 4:=d7 (N (H am3)) a3 (G (E p8))
lemma We:V ae7 dx 4:=Z (O (E ap2)) Wd
set_option maxHeartbeats 0 in
lemma q1w:a4 nd ae8 537010312 gx ia 0x248a1 9 [] Vg ef=true:=by decide +kernel
lemma Dh:V nd ef 9:=d7 (O (G am3)) (I O4 (I (a8 (N (E ap2)) Dg) (I (a8 (N (E ap2)) We) a3))) q1w
lemma q1E:V ad4 ef 10:=d7 (N (G am3)) (I Dh a3) (E (E p8))
lemma q1F:V 855850227 ep 10:=Z (O (F ap2)) q1E
lemma q1G:U gr ep 12 [fz]:=b9 (b7 bb1 (G (H an0))) (I q1F a3) (F (E p8))
lemma Di:V yp dz 4:=Z (N (F ap2)) Wd
abbrev ar2:=F am6
lemma D7:V pb dt 4:=Z (O (H ar2)) Di
lemma Dj:V ri dt 6:=Z (N (H ar2)) B4
set_option maxHeartbeats 0 in
lemma q1x:a4 ku ae1 536871316 gx 2080 2147 8 [] Vj dt=true:=by decide +kernel
lemma O5:V ku dt 8:=d7 (O (E am3)) (I D7 (I Dj a3)) q1x
lemma O6:V kg dy 8:=Z (O (G ar2)) O5
lemma Dk:V nd dx 8:=Z (N (G ar2)) O6
abbrev aw5:=E ar2
lemma W5:V nq ds 6:=Z (O aw5) B4
lemma W6:V pu ei 6:=d7 (N (E am3)) a3 (H (F p8))
abbrev bb6:=N aw5
lemma W7:V pt ei 8:=d7 (O (F am3)) (I (a8 bb6 W5) (I W6 a3)) (G (F p8))
lemma y8:V kn ds 4:=d7 (N (F am3)) a3 (E (F p8))
lemma Wf:V aa0 ds 4:=Z (O (F ar2)) y8
lemma D8:d5 aa4 5:=e0 (Z (N (F ar2)) (c9 u0))
abbrev ak1:=E j5
lemma I7:V jb ds 7:=d7 (O (H ak1)) (I (a5 4091 D8) a3) (F (F p8))
abbrev al5:=G a9
abbrev au7:=H al5
lemma Wg:V L7 ds 7:=Z (O (H au7)) I7
lemma q1H:V zt ei 4:=d7 (N (H ak1)) a3 (H (H p9))
lemma q1I:V af0 ec 5:=d7 (O (G ak1)) a3 (G (H p9))
lemma D9:V sw dt 5:=Z (N (H au7)) q1I
abbrev ay4:=G au7
lemma Dl:V xf ec 4:=Z (O ay4) Di
abbrev aw8:=E au7
abbrev bc6:=N ay4
lemma q1J:U iv fd 7 []:=b9 (b7 (N av6) (E (H an0))) (I (a8 bc6 D9) (I (a8 (O aw8) Dl) a3)) (E (H p9))
abbrev bb8:=N aw8
lemma q1K:U iv ek 7 [fq]:=b9 (b7 (N av6) (F (H an0))) (I (a8 bb8 D9) a3) (F (H p9))
lemma q1L:U iv dt 7 [fq,fv]:=b9 (b7 (N av6) (H (G an0))) (I D9 a3) (H (G p9))
lemma q1M:U iv dt 7 [fq]:=c5 fv (O (F au7)) q1K (c4 (N (F au7)) q1L)
abbrev as7:=G al5
abbrev az2:=H as7
abbrev bc9:=N az2
lemma q1N:U iv dt 7 []:=c5 fq (O az2) q1J (c4 bc9 q1M)
lemma Dm:V iv dt 7:=g6 q1N
lemma W8:V ma dx 7:=Z (O (G as7)) Dm
lemma Dn:V rl ec 7:=Z (N (G as7)) W8
lemma E0:V pa dy 7:=Z (O (E as7)) Dn
lemma q1O:V 771943296 dx 7:=Z (N (E as7)) E0
set_option maxHeartbeats 0 in
lemma q1y:a4 pp 4529900032 45634167168 gf ia 0x21922 9 [] Vt ei=true:=by decide +kernel
abbrev ax6:=F as7
lemma q1P:V pp ei 9:=d7 (N (G ak1)) (I W6 (I q1H (I (a8 (O ax6) q1O) a3))) q1y
set_option maxHeartbeats 0 in
lemma q1z:a4 ky aa8 45634167180 ga jd 0x8639a68a4922 11 [] Vu ei=true:=by decide +kernel
lemma Do:V ky ei 11:=d7 (O (E ak1)) (I (a8 (O ax6) Dk) (I (a8 bb6 W5) (I (a8 (O ax6) Dg) (I W7 (I (a8 bb6 Wf) (I (a8 (O ax6) We) (I (a8 bb6 Wg) (I q1P a3)))))))) q1z
lemma q1Q:V 920350134 el 11:=Z (N ax6) Do
lemma q1R:U gr el 12 [4032,fz]:=b9 (b7 bb1 (G (G an0))) (I q1Q a3) (G (G p9))
abbrev ao7:=E al5
lemma Dp:V lh ej 9:=Z (O (H ao7)) Dh
lemma Wh:V tf ef 9:=Z (N (H ao7)) Dp
lemma q1S:V ku ek 9:=Z (O (G ao7)) Wh
lemma q1T:U gr ek 12 [4032,ib,fz]:=b9 (b7 bb1 (E (G an0))) (I q1S a3) (E (G p9))
lemma Dq:d5 yj 5:=e0 (Z (N (G ao7)) (c9 y7))
lemma x0:d5 nl 5:=e0 (Z (O (E ao7)) (c9 Dq))
lemma r9:d5 kk 5:=e0 (Z (N (E ao7)) (c9 x0))
lemma q1U:d5 zv 6:=x3 (N (E ak1)) (I Wo a3) (F (G p9))
lemma W9:d5 si 6:=e0 (Z (O (F ao7)) (c9 q1U))
lemma Dr:d5 yx 6:=e0 (Z (N (F ao7)) (c9 W9))
abbrev aq7:=F al5
lemma u4:d5 kq 6:=e0 (Z (O (H aq7)) (c9 Dr))
set_option maxHeartbeats 0 in
lemma q1A:a4 my 302317602 566898705 io ia 0x218a2 8 [] Vy a6=true:=by decide +kernel
lemma B5:d5 my 8:=x3 (O (F ak1)) (I r9 (I y7 (I u4 a3))) q1A
lemma I8:d5 tq 8:=e0 (Z (N (H aq7)) (c9 B5))
lemma O7:V kh du 6:=Z (O (G aq7)) Dj
lemma E1:V kh dy 6:=Z (N (G aq7)) O7
lemma Wi:V wm dy 6:=Z (O (E aq7)) E1
lemma O8:V la du 7:=Z (N (E aq7)) I7
lemma Ds:V kr dr 7:=Z (O (F aq7)) O8
lemma Dt:V yi eb 7:=Z (N (F aq7)) Ds
abbrev aj3:=E a9
abbrev at7:=H aj3
lemma Du:V rf dy 7:=Z (O (H at7)) Dt
lemma Dv:V jf eh 7:=Z (N (H at7)) E3
lemma Wj:V wc em 7:=Z (O (G at7)) Dv
abbrev at4:=G am8
lemma q1V:U ig em 9 []:=b9 (b7 (O at4) (F (G an0))) (I Wj a3) (H (E p9))
lemma O9:V yw ds 4:=d7 (N (F ak1)) a3 (G (E p9))
lemma E2:V 3250 dr 4:=Z (N (G at7)) O9
lemma Qj:V 24966 dr 4:=Z (O (E at7)) y8
lemma Qk:V zz dr 6:=Z (N (E at7)) s0
set_option maxHeartbeats 0 in
lemma dK:a4 jb ab2 L0 gx ia 0x22863 8 [] Gg dr=true:=by decide +kernel
abbrev al2:=F j5
lemma Bb:V jb dr 8:=d7 (O (H al2)) (I Qj (I Qk (I (a5 4094 D8) a3))) dK
lemma Bc:V ja dr 6:=Z (O (F at7)) s0
lemma Ql:V gy dr 9:=d7 (b7 (N at4) (H (E an0))) (I E2 (I Bb (I Bc a3))) (E (E p9))
lemma Bd:V ig dz 9:=Z (N (F at7)) Ql
abbrev ar7:=G aj3
abbrev az1:=H ar7
abbrev bd8:=O az1
lemma gK:U ig et 9 [fr]:=k9 [fr] (a8 bd8 Bd)
lemma Qm:V lj ew 8:=Z (N az1) W7
lemma gL:U ig ew 9 [fr,fu]:=b9 (b7 (O at4) (G (E an0))) (I Qm a3) (F (E p9))
lemma gM:V ow el 8:=Z (O (G ar7)) W7
lemma gN:U ig el 9 [fr,fq,fu]:=b9 (b7 (O at4) (E (E an0))) (I gM a3) (H (F p9))
lemma G8:d5 rd 7:=e0 (Z (N (G ar7)) (c9 B3))
lemma y3:d5 lj 7:=e0 (Z (O (E ar7)) (c9 G8))
lemma Be:V af1 ds 4:=Z (N (E ar7)) Di
abbrev ax4:=F ar7
lemma w5:V ou ds 4:=Z (O ax4) Be
lemma gO:U ig ds 9 [fr,fq,fv,fu]:=b9 (b7 (O at4) (F (E an0))) (I (a5 4091 y3) (I B4 (I O9 (I w5 a3)))) (G (F p9))
abbrev an7:=E aj3
abbrev bc1:=N ax4
lemma gP:U ig ds 9 [fr,fq,fu]:=c5 fv bc1 gN (c4 (O (H an7)) gO)
lemma gQ:U ig ds 9 [fr,fu]:=c5 fq (N (H an7)) gL (c4 (O (G an7)) gP)
abbrev av8:=E an7
lemma gR:U ig ds 9 [fr]:=c5 fu (N (G an7)) gK (c4 (O av8) gQ)
abbrev aw9:=F an7
abbrev bd3:=O aw9
lemma gS:U ig ds 9 []:=c5 fr (N av8) q1V (c4 bd3 gR)
lemma C7:V ig ds 9:=g6 gS
lemma Qn:V ig dy 9:=Z (N aw9) C7
lemma Bf:d5 sn 4:=x3 (N (H al2)) a3 (E (F p9))
abbrev ap7:=F aj3
lemma Qo:d5 ad2 4:=e0 (Z (O (H ap7)) (c9 Bf))
lemma Bg:V wp dy 4:=d7 (O (G al2)) a3 (F (F p9))
set_option maxHeartbeats 0 in
lemma dL:a4 nr 370412544 566755776 ju ip 0x862924 9 [] Gn dy=true:=by decide +kernel
lemma Qp:V nr dy 9:=d7 (N (G al2)) (I (a5 3071 Qo) (I Bg (I E1 (I Du a3)))) dL
lemma Bh:V vy du 5:=Z (N (H ap7)) D9
lemma T5:d5 su 5:=e0 (Z (O (G ap7)) (c9 B2))
set_option maxHeartbeats 0 in
lemma dM:a4 jm wo wj fy ip 0x8a08e4 10 [] Go dy=true:=by decide +kernel
abbrev ap4:=E am8
lemma gT:V jm dy 10:=d7 (b7 (O ap4) (H (F an0))) (I (a5 3071 x0) (I Wi (I Qp (I E0 a3)))) dM
lemma Bi:V 4981971 fc 7:=Z (N (G ap7)) E3
abbrev az8:=N ap4
lemma gU:U gp fc 9 []:=b9 (b7 az8 (G (F an0))) (I Bi a3) (O (H r8))
lemma dN:a4 pc ae5 562561216 jl 0 0 8 [] Gq ed=true:=by decide +kernel
lemma Bj:V pc ed 8:=d7 (O (E al2)) a3 dN
lemma Bk:V mb ek 8:=Z (O (E ap7)) Bj
lemma gV:U gp ek 9 [63]:=b9 (b7 az8 (E (F an0))) (I (a8 (N (E ap7)) E1) (I Bk a3)) (O (N (H r8)))
set_option maxHeartbeats 0 in
lemma dP:a4 tc 438304802 549978136 jl 0 0 8 [] Gs ed=true:=by decide +kernel
lemma T6:V tc ed 8:=d7 (N (E al2)) a3 dP
lemma Bl:V vj ee 8:=Z (O (F ap7)) T6
lemma gW:V 391906752 ep 8:=Z (N (F ap7)) Bl
lemma gX:U gp ep 9 [63,fx]:=b9 (b7 az8 (F (F an0))) (I gW a3) (N (N (H r8)))
abbrev ak4:=F a9
abbrev au2:=H ak4
lemma G9:V wi eb 8:=Z (O (H au2)) Bb
lemma Bm:V li du 8:=Z (N (H au2)) G9
lemma Bn:V kx du 8:=Z (O (G au2)) Bm
abbrev al9:=G e9
lemma gY:U gp fj 9 [63,4032,fx]:=b9 (b7 az8 (H (H al9))) (I (a8 (N (G au2)) E1) (I (a8 (O (E au2)) Bn) a3)) (H (G r8))
set_option maxHeartbeats 0 in
lemma dQ:a4 gp md ni gc 32 34 9 [63,4032,fz,fx] Gv dy=true:=by decide +kernel
lemma gZ:U gp dy 9 [63,4032,fz,fx]:=b9 (b7 az8 (G (H al9))) (I E1 a3) dQ
lemma hE:U gp dy 9 [63,4032,fx]:=c5 fz (N (E au2)) gY (c4 (O (F au2)) gZ)
abbrev as2:=G ak4
lemma hH:U gp dy 9 [63,fx]:=c5 4032 (N (F au2)) gX (c4 (O (H as2)) hE)
lemma hJ:U gp dy 9 [63]:=c5 fx (N (H as2)) gV (c4 (O (G as2)) hH)
lemma hQ:U gp dy 9 []:=c5 63 (N (G as2)) gU (c4 (O (E as2)) hJ)
lemma Qq:V gp dy 9:=g6 hQ
lemma M1:V ov dz 8:=Z (N (E as2)) G9
abbrev ax5:=F as2
lemma Qr:V tr ea 8:=Z (O ax5) M1
abbrev ar4:=F am8
abbrev bc2:=N ax5
lemma hU:U ie en 9 []:=b9 (b7 (O ar4) (E (H al9))) (I (a8 bc2 Qr) a3) (G (G r8))
abbrev ao2:=E ak4
lemma Qs:V mz eu 7:=Z (O (H ao2)) O4
lemma hV:U ie eu 9 [fr]:=b9 (b7 (O ar4) (F (H al9))) (I Qs a3) (E (G r8))
lemma Qt:V mz fg 7:=Z (N (H ao2)) O4
lemma hW:U ie fg 9 [fr,fs]:=b9 (b7 (O ar4) (H (G al9))) (I Qt a3) (F (G r8))
lemma hX:U ie fc 9 [fr,fs,fu]:=b9 (b7 (O ar4) (G (G al9))) (I Bi a3) (O (E r8))
lemma Qu:d5 12848241 5:=e0 (Z (O (G ao2)) (c9 x0))
set_option maxHeartbeats 0 in
lemma dR:a4 ie wr wl gc ia 0x23921 9 [fr,fs,fv,fu] Ha dr=true:=by decide +kernel
lemma hY:U ie dr 9 [fr,fs,fv,fu]:=b9 (b7 (O ar4) (E (G al9))) (I Ds (I E2 (I (a5 4094 Qu) a3))) dR
lemma hZ:U ie dr 9 [fr,fs,fu]:=c5 fv (N (G ao2)) hX (c4 (O (E ao2)) hY)
abbrev ax1:=F ao2
lemma iA:U ie dr 9 [fr,fs]:=c5 fu (N (E ao2)) hW (c4 (O ax1) hZ)
abbrev aq2:=F ak4
abbrev az0:=H aq2
lemma iB:U ie dr 9 [fr]:=c5 fs (N ax1) hV (c4 (O az0) iA)
lemma iC:U ie dr 9 []:=c5 fr (N az0) hU (c4 bd3 iB)
lemma Qv:V ie dr 9:=g6 iC
lemma Qw:V ie dv 9:=Z (O (G aq2)) Qv
lemma Qx:V ie dy 9:=Z (N (G aq2)) Qw
set_option maxHeartbeats 0 in
lemma dS:a4 gr ng nf fw jv 0x9a28a18a39249638e6 12 [4032,ib,fz,fx] Hb dy=true:=by decide +kernel
lemma iD:U gr dy 12 [4032,ib,fz,fx]:=b9 (b7 bb1 (F (G al9))) (I (a5 3071 D8) (I (a5 3071 I8) (I (a5 3071 B5) (I Wi (I Du (I E0 (I O6 (I Qn (I gT (I Qq (I Qx (I (a5 3071 E4) a3)))))))))))) dS
lemma iE:U gr dy 12 [4032,ib,fz]:=c5 fx (N (H as2)) q1T (c4 (O (E aq2)) iD)
lemma iH:U gr dy 12 [4032,fz]:=c5 ib (N (E aq2)) q1R (c4 (O (F aq2)) iE)
lemma iI:U gr dy 12 [fz]:=c5 4032 (N (F au2)) q1G (c4 (N (F aq2)) iH)
abbrev am7:=H b3
abbrev av5:=H am7
lemma iJ:U gr dy 12 []:=c5 fz (N (E au2)) q1D (c4 (O (H av5)) iI)
lemma M2:V gr dy 12:=g6 iJ
lemma iK:U c6 fc 14 fc:=i3 i0 i4 (N (H av5)) (a8 (O (G av5)) M2)
lemma M3:V kd dv 6:=Z (N (G av5)) s0
lemma iM:V pk dr 6:=Z (O (E av5)) M3
lemma iN:V 9850917 dr 6:=Z (N (E av5)) s0
lemma Qy:V jg dz 8:=Z (O (F av5)) M1
lemma iO:U jg fg 8 []:=k9 [] (a8 (N (F av5)) Qy)
lemma iP:U jg en 8 [fu]:=b9 (b7 (N ar4) (H (E al9))) a3 (O (N (E r8)))
lemma iQ:U jg fc 8 [fr,fu]:=b9 (b7 (N ar4) (G (E al9))) a3 (N (N (E r8)))
abbrev at3:=G am7
lemma Qz:V tp dr 6:=Z (O (H at3)) s0
lemma y4:d5 ly 5:=e0 (Z (N (H at3)) (c9 y7))
set_option maxHeartbeats 0 in
lemma dT:a4 jg 2457632 12718105 gx 2080 2209 8 [fr,fv,fu] He dr=true:=by decide +kernel
lemma iR:U jg dr 8 [fr,fv,fu]:=b9 (b7 (N ar4) (E (E al9))) (I Qz (I (a5 4094 y4) a3)) dT
lemma iS:U jg dr 8 [fr,fu]:=c5 fv (N (G ao2)) iQ (c4 (O (G at3)) iR)
lemma iT:U jg dr 8 [fu]:=c5 fr (N az0) iP (c4 (N (G at3)) iS)
lemma iU:U jg dr 8 []:=c5 fu (N (E ao2)) iO (c4 (O (E at3)) iT)
lemma M4:V jg dr 8:=g6 iU
lemma Bo:V yn dv 8:=Z (N (E at3)) M4
lemma Bp:V kr ea 8:=Z (O (F at3)) Bo
lemma Bq:V af3 ds 7:=d7 (O (F al2)) (I B4 a3) (H (F r8))
lemma iV:V 45812809770 dx 7:=Z (N (F at3)) Bq
abbrev ap3:=E am7
lemma A8:d5 lu 4:=e0 (Z (O (H ap3)) (c9 Bf))
lemma iW:V lr er 7:=d7 (N (F al2)) (I (a5 3551 A8) a3) (G (F r8))
set_option maxHeartbeats 0 in
lemma dU:a4 zp ae6 46733459465 io ia 0x24861 9 [] Hh er=true:=by decide +kernel
abbrev an5:=H j6
lemma iX:V zp er 9:=d7 (O (H an5)) (I (a8 (N (H ap3)) iV) (I iW (I (a5 3551 A8) a3))) dU
lemma iY:V 654473703 en 9:=Z (O (G ap3)) iX
abbrev al7:=G b6
abbrev au9:=H al7
abbrev bb0:=O au9
lemma iZ:U ir dz 8 []:=b9 (b7 bb0 (F (E al9))) (I (a5 2047 I6) (I s1 a3)) (E (F r8))
lemma jA:U ir a6 8 [fu]:=b9 (b7 bb0 (H (F al9))) (I (c9 I6) (I (c9 y4) a3)) (F (F r8))
lemma jB:U ir a6 8 []:=c5 fu (N (G ap3)) iZ (c4 (O (E at3)) jA)
lemma jC:d5 ir 8:=e0 (g6 jB)
lemma A9:d5 nt 8:=e0 (Z (O (E ap3)) (c9 jC))
set_option maxHeartbeats 0 in
lemma dV:a4 lz 101992482 562704837 gm gw 0x8e2862924 11 [] Hk en=true:=by decide +kernel
lemma Br:V lz en 11:=d7 (N (H an5)) (I (a8 (N (E ap3)) iM) (I (a8 (N (E ap3)) iN) (I (a8 bc2 Bp) (I iY (I (a5 4030 A9) (I (a5 4030 B3) a3)))))) dV
lemma jD:U c6 en 14 en:=i3 i0 i4 (O (F ap3)) Br
lemma Ra:V lg dr 6:=Z (N (F ap3)) B4
abbrev ar3:=F am7
lemma T7:V sl dw 6:=Z (O (H ar3)) s0
lemma M5:V km dr 6:=Z (N (H ar3)) T7
lemma M6:V ij dr 9:=d7 (b7 (N au9) (G (F al9))) (I Qk (I Bc (I Ra (I M5 (I (a5 4094 w7) a3))))) (H O1)
lemma Rb:V wd dz 9:=Z (O (G ar3)) M6
lemma M7:V jy du 6:=Z (N (G ar3)) O7
lemma Bs:V ma du 7:=d7 (O (G an5)) (I (a5 4087 r9) a3) (G O1)
lemma Rc:V yr du 9:=d7 (N (G an5)) (I M7 (I Bs (I Bm a3))) (E O1)
lemma Rd:V nj du 9:=Z (O (E ar3)) Rc
lemma Re:V nj dz 9:=Z (N (E ar3)) Rd
lemma Rf:V ny eh 7:=Z (O (F ar3)) P1
lemma Rg:V lw et 7:=Z (N (F ar3)) Rf
abbrev as9:=G al7
abbrev ba7:=O as9
lemma jE:U gq et 11 []:=b9 (b7 ba7 (E (F al9))) (I (a5 2043 y3) (I (a8 bd8 M1) (I (a8 bd8 Rb) (I (a8 bd8 Re) (I Rg a3))))) (O (F O1))
abbrev al6:=G b3
abbrev au8:=H al6
lemma Rh:V lc dz 6:=Z (O (H au8)) E1
lemma Bt:V nq dz 6:=Z (N (H au8)) Rh
lemma Ri:V we dz 6:=Z (O (G au8)) Rh
lemma T8:d5 xv 7:=e0 (Z (N (G au8)) (c9 I6))
lemma C8:d5 s3 7:=e0 (Z (O (E au8)) (c9 T8))
lemma Bu:d5 vp 7:=e0 (Z (N (E au8)) (c9 C8))
lemma T9:d5 mg 7:=e0 (Z (O (F au8)) (c9 Bu))
lemma Bv:d5 ow 7:=e0 (Z (N (F au8)) (c9 T9))
abbrev as8:=G al6
lemma jF:V rq dz 7:=Z (O (H as8)) Bs
lemma Bw:V jp dz 9:=d7 (b7 (N as9) (F (F al9))) (I (a5 2047 Bv) (I Bt (I Ri (I jF a3)))) (N (F O1))
set_option maxHeartbeats 0 in
lemma dW:a4 gq nm lx ga jd 0x8618619248a3 11 [ib] Hq dz=true:=by decide +kernel
abbrev aj7:=E e9
lemma jG:U gq dz 11 [ib]:=b9 (b7 ba7 (H (H aj7))) (I (a5 2047 y3) (I M1 (I Bt (I Ri (I Rb (I Re (I Bd (I Bw a3)))))))) dW
lemma jH:U gq dz 11 []:=c5 ib (N (H as8)) jE (c4 (O (G as8)) jG)
lemma U0:V gq dz 11:=g6 jH
lemma jI:U c6 fg 14 fg:=i3 i0 i4 (N (G as8)) (a8 (N (F av5)) U0)
lemma jJ:V nz dr 6:=Z (O (E as8)) T7
lemma Bx:V sc dr 9:=d7 (O (E an5)) (I Qz (I Bc (I jJ a3))) (H (H q0))
lemma By:V vr dr 9:=Z (N (E as8)) Bx
lemma jK:V 65446871100 dr 9:=Z (O (F as8)) Bx
lemma jL:V po dr 9:=Z (N (F as8)) M6
abbrev ao8:=E al6
lemma jM:V 50164064302 dr 9:=Z (O (H ao8)) M6
lemma jN:V tb dr 9:=Z (N (H ao8)) M6
abbrev ay2:=G ao8
lemma M8:d5 km 5:=e0 (Z (O ay2) (c9 u0))
lemma jO:U ij dt 8 []:=b9 (b7 (N au9) (G (H aj7))) (I (a5 4079 E4) (I (a5 4079 M8) (I Dm a3))) (G (H q0))
lemma U1:d5 iv 6:=x3 (b7 (N av6) (E (H aj7))) a3 (E (H q0))
lemma jP:U ij dy 8 [fx]:=b9 (b7 (N au9) (F (H aj7))) (I (a5 3071 u0) (I (a5 3071 M8) (I (a5 3071 w7) (I (a5 3071 U1) (I (a5 3071 E4) a3))))) (F (H q0))
lemma jQ:U ij ec 8 [fx,fv]:=b9 (b7 (N au9) (H (G aj7))) (I (a5 3839 u0) (I (a5 3839 E4) (I (a5 3839 U1) (I (a5 3839 w7) a3)))) (H (G q0))
set_option maxHeartbeats 0 in
lemma dX:a4 ij pe sg gf il 0x218a28a2 8 [fx,fq,fv] Hw a6=true:=by decide +kernel
lemma jR:U ij a6 8 [fx,fq,fv]:=b9 (b7 (N au9) (G (G aj7))) (I (c9 u0) (I (c9 E4) (I (c9 M8) (I (c9 w7) (I (c9 U1) a3))))) dX
abbrev aw1:=E ao8
abbrev bc5:=N ay2
lemma jS:U ij a6 8 [fx,fv]:=c5 fq bc5 jQ (c4 (O aw1) jR)
abbrev ax2:=F ao8
abbrev bb3:=N aw1
lemma jT:U ij a6 8 [fx]:=c5 fv bb3 jP (c4 (O ax2) jS)
abbrev aq8:=F al6
abbrev bc0:=N ax2
lemma jU:U ij a6 8 []:=c5 fx bc0 jO (c4 (O (H aq8)) jT)
lemma M9:d5 ij 8:=e0 (g6 jU)
lemma H0:d5 rc 8:=e0 (Z (N (H aq8)) (c9 M9))
lemma Rj:V vi dr 12:=d7 (N (E an5)) (I Bx (I By (I jK (I jL (I M6 (I jM (I jN (I (a5 4094 H0) a3)))))))) (G (G q0))
lemma jV:U c6 fl 14 fl:=i3 i0 i4 (O (G aq8)) (a8 (N (G aq8)) Rj)
lemma jW:V 58254 eb 6:=Z (O (E aq8)) T7
lemma jX:V 7188507 eb 8:=Z (N (E aq8)) G9
lemma jY:V tw eb 8:=Z (O (F aq8)) G9
lemma U2:V jb eb 8:=Z (N (F aq8)) Bo
abbrev aj4:=E b3
abbrev at8:=H aj4
lemma jZ:V xq eb 8:=Z (O (H at8)) U2
lemma kA:V xp eb 8:=Z (N (H at8)) G9
lemma kB:V 3994575 eb 9:=Z (O (G at8)) By
set_option maxHeartbeats 0 in
lemma dY:a4 xo 3524098 4731357 fy gw 0x8628a28a4 11 [] Hy eb=true:=by decide +kernel
lemma U3:V xo eb 11:=d7 (O (F an5)) (I jW (I jX (I jY (I jZ (I kA (I kB a3)))))) dY
lemma kC:U c6 eu 14 eu:=i3 i0 i4 (N (G at8)) (a8 (O (E at8)) U3)
lemma kD:U c6 fh 14 fh:=i3 i0 i4 (N (E at8)) (a8 (O (F at8)) Rj)
lemma Bz:V lc du 6:=Z (N (F at8)) O7
abbrev ar8:=G aj4
lemma Ca:V kr du 8:=Z (O (H ar8)) Bn
abbrev ao9:=E al7
abbrev ba3:=O ao9
lemma Rk:V gz du 9:=d7 (b7 ba3 (E (G aj7))) (I Bz (I M7 (I Ca a3))) (E (G q0))
lemma Rl:V gj ec 9:=Z (N (H ar8)) Rk
lemma kE:V gy ec 9:=Z (O (G ar8)) Ql
abbrev az7:=N ao9
lemma kF:U ii ec 10 []:=b9 (b7 az7 (F (G aj7))) (I Rl (I kE a3)) (F (G q0))
lemma Cb:V kp eg 8:=d7 (N (F an5)) (I E3 a3) (H (E q0))
lemma kG:V pc ez 8:=Z (N (G ar8)) Cb
lemma kH:U gz ez 9 []:=b9 (b7 ba3 (H (E aj7))) (I kG a3) (G (E q0))
abbrev am4:=G j6
lemma kI:V th ef 8:=d7 (O (H am4)) (I O4 a3) (E (E q0))
lemma kJ:V th ex 8:=Z (O (E ar8)) kI
lemma kK:U gz ex 9 [fr]:=b9 (b7 ba3 (G (E aj7))) (I kJ a3) (F (E q0))
lemma kL:U gz es 9 [fr,fs]:=b9 (b7 ba3 (E (E aj7))) (I Dx a3) (H (F q0))
lemma kM:U gz ef 9 [fr,fs,fu]:=b9 (b7 ba3 (F (E aj7))) (I O4 a3) (G (F q0))
lemma Rm:V ae4 dt 4:=Z (N (E ar8)) Be
set_option maxHeartbeats 0 in
lemma dZ:a4 gz oe rk gf ia 0x248e1 9 [fr,fs,gb,fu] Ih dt=true:=by decide +kernel
lemma kN:U gz dt 9 [fr,fs,gb,fu]:=b9 (b7 ba3 (H (F aj7))) (I (a5 4079 I6) (I (a5 4079 y7) (I Rm a3))) dZ
lemma kO:U gz dt 9 [fr,fs,fu]:=c5 gb (O (F ar8)) kM (c4 (N (F ar8)) kN)
abbrev an8:=E aj4
abbrev ay6:=H an8
lemma kP:U gz dt 9 [fr,fs]:=c5 fu (O ay6) kL (c4 (O ax1) kO)
lemma kQ:U gz dt 9 [fr]:=c5 fs (N ay6) kK (c4 (O az0) kP)
lemma kR:U gz dt 9 []:=c5 fr (O (G an8)) kH (c4 bd3 kQ)
lemma Rn:V gz dt 9:=g6 kR
lemma Ro:V gj eb 9:=Z (N (G an8)) Rn
lemma kS:U ii eb 10 [fq]:=b9 (b7 az7 (G (F aj7))) (I Ro (I U2 a3)) (E (F q0))
lemma Rp:V su dr 6:=Z (O (E an8)) M3
set_option maxHeartbeats 0 in
lemma eA:a4 kg ae2 ad8 gx 2080 2273 8 [] Ij dr=true:=by decide +kernel
lemma kT:V kg dr 8:=d7 (N (H am4)) (I Ra (I E2 a3)) eA
lemma Cc:V lh dr 8:=Z (N (E an8)) kT
lemma kU:V gz dr 9:=d7 (b7 ba3 (E (F aj7))) (I Rp (I Ds (I Cc a3))) (F (F q0))
lemma Rq:V gj dz 9:=Z (O (F an8)) kU
lemma kV:U gy fb 9 []:=b9 (b7 (N at4) (F (F aj7))) (I (a8 (N (F an8)) U2) a3) (H (H q1))
abbrev ak8:=F e9
lemma kW:U gy et 9 [fs]:=b9 (b7 (N at4) (H (H ak8))) (I Rg a3) (G (H q1))
abbrev ap8:=F aj4
abbrev ay8:=H ap8
abbrev bd6:=O ay8
lemma kX:U gy el 9 [fs,fu]:=b9 (b7 (N at4) (G (H ak8))) (I (a8 bd6 s0) (I (a8 bd6 I7) (I (a8 bd6 y8) (I (a5 3067 D8) (I (a5 3067 u0) (I (a8 bd6 B4) a3)))))) (E (H q1))
lemma kY:U gy ds 9 [fs,fv,fu]:=b9 (b7 (N at4) (E (H ak8))) (I s0 (I I7 (I O9 (I y8 (I (a5 4091 D8) (I (a5 4091 u0) (I B4 a3))))))) (F (H q1))
lemma kZ:U gy ds 9 [fs,fu]:=c5 fv bc1 kX (c4 (N ay8) kY)
lemma lA:U gy ds 9 [fs]:=c5 fu (N (G an7)) kW (c4 (O (G ap8)) kZ)
abbrev aw3:=E ap8
lemma lB:U gy ds 9 []:=c5 fs (N (G ap8)) kV (c4 (O aw3) lA)
lemma C9:V gy ds 9:=g6 lB
lemma Rr:V gy dz 9:=Z (N aw3) C9
lemma lC:U ii dz 10 [fs,fq]:=b9 (b7 az7 (F (H ak8))) (I Rq (I Rr a3)) (H (G q1))
lemma lD:U gj ec 9 []:=k9 [] Rl
lemma lE:U gj eb 9 [fq]:=k9 [fq] Ro
lemma lF:U gj dz 9 [fs,fq]:=k9 [fs,fq] Rq
set_option maxHeartbeats 0 in
lemma eB:a4 gj mj lk gf ip 0x8638a4 9 [fs,fq,fu] Iq dr=true:=by decide +kernel
abbrev aq9:=F al7
abbrev ba5:=O aq9
lemma Rs:U gj dr 9 [fs,fq,fu]:=b9 (b7 ba5 (H (G ak8))) (I E2 (I M5 (I (a5 4094 w7) (I (a5 4094 Bu) a3)))) eB
lemma lG:V gj dt 9:=d7 (b7 ba5 (G (G ak8))) (I O5 a3) (G (G q1))
lemma lH:U gj dt 9 [63,fs,fq,fu]:=k9 [63,fs,fq,fu] lG
lemma U4:V sd dw 8:=Z (O (F ap8)) U2
lemma lI:V gj dw 9:=d7 (b7 ba5 (E (G ak8))) (I U4 a3) (E (G q1))
lemma lJ:U gj dw 9 [63,fx,fs,fq,fu]:=k9 [63,fx,fs,fq,fu] lI
lemma lK:U gj eu 9 []:=b9 (b7 ba5 (F (G ak8))) (I (a8 (N (F ap8)) E2) (I (a8 (N (F ap8)) M5) (I Qs (I (a5 3966 w7) a3)))) (F (G q1))
abbrev ak5:=F b3
abbrev au3:=H ak5
lemma Rt:V py er 7:=Z (O (H au3)) E3
lemma lL:V py ev 7:=Z (N (H au3)) Rt
lemma Ru:V jf fh 7:=Z (O (G au3)) lL
lemma lM:U gj fh 9 [fs]:=b9 (b7 ba5 (H (E ak8))) (I (a8 (O (F at8)) E2) (I (a8 (O (F at8)) M5) (I Ru (I (a5 3838 w7) (I (a8 (N (G au3)) Dl) a3))))) (H (E q1))
lemma lN:U gj fg 9 [fs,fq]:=b9 (b7 ba5 (G (E ak8))) (I (a8 (O (E au3)) E2) (I (a8 (O (E au3)) M5) (I Qt (I (a5 2046 w7) a3)))) (G (E q1))
lemma lO:U gj dr 9 [fs,fq]:=c5 fu (N (E ao2)) lN (c4 (N (E au3)) Rs)
lemma lP:U gj dr 9 [fs]:=c5 fq (O (F au3)) lM (c4 (N (F au3)) lO)
lemma lQ:U gj dr 9 []:=c5 fs (N ax1) lK (c4 (O aw3) lP)
lemma lR:V gj dr 9:=g6 lQ
abbrev as3:=G ak5
lemma lS:V gj dv 9:=Z (O (H as3)) lR
lemma lT:U gj dv 9 [63,fx,gg,fs,fq,fu]:=k9 [63,fx,gg,fs,fq,fu] lS
set_option maxHeartbeats 0 in
lemma eC:a4 gj mj lk gf 32 33 9 [63,4032,fx,gg,fs,fq,fu] Iw dy=true:=by decide +kernel
lemma lU:U gj dy 9 [63,4032,fx,gg,fs,fq,fu]:=b9 (b7 ba5 (E (E ak8))) (I (a5 3071 T9) a3) eC
lemma Rv:d5 mz 5:=x3 (O (G am4)) a3 (E (E q1))
lemma B0:d5 kd 5:=e0 (Z (N (H as3)) (c9 r9))
lemma U5:d5 sr 5:=e0 (Z (O (G as3)) (c9 B0))
set_option maxHeartbeats 0 in
lemma eD:a4 gj mj lk gf il 0x218638e3 9 [63,4032,fx,gg,fs,fq,fv,fu] Iy a6=true:=by decide +kernel
lemma lV:U gj a6 9 [63,4032,fx,gg,fs,fq,fv,fu]:=b9 (b7 ba5 (F (E ak8))) (I (c9 Rv) (I (c9 M8) (I (c9 U5) (I (c9 Bu) (I (c9 T9) a3))))) eD
lemma lW:U gj a6 9 [63,4032,fx,gg,fs,fq,fu]:=c5 fv bb3 lU (c4 (N (G as3)) lV)
abbrev aw6:=E as3
abbrev bd2:=O aw6
lemma lX:U gj a6 9 [63,fx,gg,fs,fq,fu]:=c5 4032 bd2 lT (c4 (N aw6) lW)
lemma lY:U gj a6 9 [63,fx,fs,fq,fu]:=c5 gg (O (F as3)) lJ (c4 (N (F as3)) lX)
abbrev ao3:=E ak5
abbrev ay7:=H ao3
lemma lZ:U gj a6 9 [63,fs,fq,fu]:=c5 fx bc0 lH (c4 (O ay7) lY)
abbrev bc8:=N ay7
lemma mA:U gj a6 9 [fs,fq,fu]:=c5 63 bc8 Rs (c4 (O (G ao3)) lZ)
lemma mB:U gj a6 9 [fs,fq]:=c5 fu (N (G ap3)) lF (c4 (N (E au3)) mA)
abbrev av9:=E ao3
lemma mC:U gj a6 9 [fq]:=c5 fs (N (G ao3)) lE (c4 (O av9) mB)
lemma mD:U gj a6 9 []:=c5 fq bc5 lD (c4 bc9 mC)
lemma U6:d5 gj 9:=e0 (g6 mD)
lemma mE:U ii dy 10 [fs,fq,fu]:=b9 (b7 az7 (H (F ak8))) (I (a5 3071 U6) (I O6 a3)) (F (E q1))
lemma mF:U ii ds 10 [fs,fq,fv,fu]:=b9 (b7 az7 (G (F ak8))) (I C9 a3) (H (F q1))
lemma mG:U ii a6 10 [ib,fs,fq,fv,fu]:=b9 (b7 az7 (E (F ak8))) (I (c9 U6) a3) (G (F q1))
lemma mH:U ii a6 10 [fs,fq,fv,fu]:=c5 ib (N av9) mF (c4 (O (F ao3)) mG)
lemma mI:U ii a6 10 [fs,fq,fu]:=c5 fv bb3 mE (c4 (N (F ao3)) mH)
lemma mJ:U ii a6 10 [fs,fq]:=c5 fu (N (G ap3)) lC (c4 (N (E au3)) mI)
lemma mK:U ii a6 10 [fq]:=c5 fs (N (G ao3)) kS (c4 (O av9) mJ)
lemma mL:U ii a6 10 []:=c5 fq bc5 kF (c4 bc9 mK)
lemma N0:d5 ii 10:=e0 (g6 mL)
abbrev aq3:=F ak5
lemma Cd:d5 ky 10:=e0 (Z (O (H aq3)) (c9 N0))
lemma Rw:V ov dr 8:=Z (N (H aq3)) M4
abbrev Fz:=j4 c6 iw Jc dr
abbrev cZ:=y0 c6 iw jq ft il
abbrev gG:List h7:=[⟨0,Nat.sub 0x24965963 (f7 Fz),Fz⟩]
lemma eE:gG.all (cZ 14)=true:=by decide +kernel
abbrev az9:=N aq9
lemma mM:U c6 dr 14 dr:=E6 (b7 az9 (F (F ak8))) (I (a5 4094 Cd) (I Cc (I M4 (I Rw (I By a3))))) eE
lemma mN:V ad3 ef 10:=d7 (N (G am4)) (I Wh a3) (E (F q1))
lemma mO:V mw ek 10:=Z (O (G aq3)) mN
abbrev an1:=H f0
abbrev aj5:=E b6
abbrev at9:=H aj5
abbrev ba8:=O at9
lemma mP:U ic ek 11 []:=b9 (b7 ba8 (H (H an1))) (I mO a3) (F (F q1))
lemma N1:V te dt 9:=Z (N (G aq3)) C7
lemma H1:V ie dt 9:=Z (O (E aq3)) Qv
lemma H2:V jx dt 9:=Z (N (E aq3)) C7
lemma mQ:V mb fd 8:=Z (O (F aq3)) Bj
lemma mR:U gp fd 9 []:=b9 (b7 az8 (G (H an1))) (I mQ a3) (H (H q2))
lemma mS:V mb ex 8:=Z (N (F aq3)) Bj
lemma mT:U gp ex 9 [fq]:=b9 (b7 az8 (E (H an1))) (I mS a3) (G (H q2))
lemma mU:U gp ek 9 [fs,fq]:=b9 (b7 az8 (F (H an1))) (I Bk a3) (E (H q2))
abbrev am5:=H a7
abbrev av3:=H am5
abbrev az5:=H av3
lemma D0:V kx ea 8:=Z (O az5) U4
lemma mV:V gp ea 9:=d7 (b7 az8 (H (G an1))) (I D0 a3) (F (H q2))
abbrev bd0:=N az5
lemma mW:U gp ez 9 [fs,fq,fv]:=k9 [fs,fq,fv] (a8 bd0 mV)
lemma D1:V pg dt 4:=Z (O (G av3)) D7
lemma Ce:V kp dt 7:=d7 (O (E am4)) (I D9 a3) (H (G q2))
lemma Rx:V mb dt 7:=Z (N (G av3)) Ce
set_option maxHeartbeats 0 in
lemma eF:a4 gp md ni gc 2080 2148 9 [fr,fs,fq,fv] Jk dt=true:=by decide +kernel
lemma mX:U gp dt 9 [fr,fs,fq,fv]:=b9 (b7 az8 (G (G an1))) (I D1 (I Rx a3)) eF
lemma mY:U gp dt 9 [fs,fq,fv]:=c5 fr (O (G an8)) mW (c4 (O (E av3)) mX)
lemma mZ:U gp dt 9 [fs,fq]:=c5 fv (O (F au7)) mU (c4 (N (E av3)) mY)
lemma nA:U gp dt 9 [fq]:=c5 fs (N ay6) mT (c4 (O av9) mZ)
lemma nB:U gp dt 9 []:=c5 fq (O az2) mR (c4 bc9 nA)
lemma H3:V gp dt 9:=g6 nB
set_option maxHeartbeats 0 in
lemma eG:a4 mw ae1 553648597 ju 32 32 9 [] Jl dt=true:=by decide +kernel
lemma N2:V mw dt 9:=d7 (N (E am4)) (I O5 a3) eG
lemma Cf:V nr ec 9:=Z (O (F av3)) Qp
lemma Cg:V yh ec 9:=Z (N (F av3)) Cf
abbrev at1:=G am5
lemma y5:d5 mx 9:=e0 (Z (O (H at1)) (c9 U6))
lemma nC:U ic fd 11 [fv]:=b9 (b7 ba8 (E (G an1))) (I (a8 bc6 N1) (I (a8 bc6 H1) (I (a8 bc6 H2) (I (a8 bc6 H3) (I (a5 3823 G8) (I (a5 3823 B3) (I (a8 bc6 D1) (I (a8 bc6 D7) (I (a8 bc6 N2) (I (a8 (O aw8) Cf) (I (a8 (O aw8) Cg) (I (a5 3823 y5) a3)))))))))))) (G (G q2))
lemma nD:V ku ex 9:=Z (N (H at1)) Dp
abbrev ay3:=G at1
abbrev bd5:=O ay3
lemma nE:U ic ex 11 [fq,fv]:=b9 (b7 ba8 (F (G an1))) (I (a8 bd5 N1) (I (a8 bd5 H1) (I (a8 bd5 H2) (I (a8 bd5 H3) (I (a5 3951 G8) (I (a5 3951 B3) (I (a8 bd5 D1) (I (a8 bd5 D7) (I (a8 bd5 N2) (I (a5 3951 y5) (I nD a3))))))))))) (E (G q2))
lemma Ry:V ln ec 8:=Z (N ay3) Qr
abbrev aw7:=E at1
lemma nF:V rf ea 8:=Z (O aw7) Ry
abbrev bb7:=N aw7
lemma nG:U ic ez 11 [fs,fq,fv]:=b9 (b7 ba8 (H (E an1))) (I (a8 bb7 N1) (I (a8 bb7 H1) (I (a8 bb7 H2) (I (a8 bb7 H3) (I (a5 4015 G8) (I (a5 4015 B3) (I (a8 bb7 D1) (I (a8 bb7 D7) (I (a8 bb7 N2) (I (a5 4015 y5) (I (a8 bd0 nF) a3))))))))))) (F (G q2))
abbrev ax7:=F at1
abbrev bd4:=O ax7
lemma nH:U ic es 11 [fr,fs,fq,fv]:=b9 (b7 ba8 (G (E an1))) (I (a8 bd4 N1) (I (a8 bd4 H1) (I (a8 bd4 H2) (I (a8 bd4 H3) (I (a5 2031 G8) (I (a5 2031 B3) (I (a8 bd4 D1) (I (a8 bd4 D7) (I (a8 bd4 N2) (I Dx (I (a5 2031 y5) a3))))))))))) (H (E q2))
set_option maxHeartbeats 0 in
lemma eH:a4 ic pf pd fy jz 0x258619a68e3861861 11 [fr,fs,fq,fv,fu] Jq dt=true:=by decide +kernel
lemma nI:U ic dt 11 [fr,fs,fq,fv,fu]:=b9 (b7 ba8 (E (E an1))) (I N1 (I H1 (I H2 (I H3 (I (a5 4079 G8) (I (a5 4079 B3) (I D1 (I D7 (I N2 (I (a5 4079 y5) (I (a5 4079 y7) a3))))))))))) eH
lemma nJ:U ic dt 11 [fr,fs,fq,fv]:=c5 fu (O ay6) nH (c4 (N ax7) nI)
lemma nK:U ic dt 11 [fs,fq,fv]:=c5 fr (O (G an8)) nG (c4 (O (E av3)) nJ)
abbrev ap1:=E am5
lemma nL:U ic dt 11 [fq,fv]:=c5 fs (N ay6) nE (c4 (O (H ap1)) nK)
lemma nM:U ic dt 11 [fv]:=c5 fq (O az2) nC (c4 (N (H ap1)) nL)
lemma nN:U ic dt 11 []:=c5 fv (O (F au7)) mP (c4 (O (G ap1)) nM)
lemma D2:V ic dt 11:=g6 nN
lemma nO:U c6 ek 14 ek:=i3 i0 i4 (N (G ap1)) (a8 bb8 D2)
lemma nP:U c6 ez 14 ez:=i3 i0 i4 (O (E ap1)) (a8 bb7 D2)
lemma nQ:U c6 es 14 es:=i3 i0 i4 (N (E ap1)) (a8 bd4 D2)
lemma nR:U c6 ef 14 ef:=i3 i0 i4 (O (F ap1)) Dh
lemma nS:U c6 ex 14 ex:=i3 i0 i4 (N (F ap1)) (a8 bd5 D2)
abbrev ar1:=F am5
lemma nT:U c6 fd 14 fd:=i3 i0 i4 (O (H ar1)) (a8 bc6 D2)
lemma nU:V zd dt 12:=d7 (O (F am4)) (I D2 a3) (G (E q2))
lemma nV:U c6 dt 14 dt:=i3 i0 i4 (N (H ar1)) nU
lemma nW:U c6 ep 14 ep:=i3 i0 i4 (O (G ar1)) (a8 (N (G ar1)) M2)
lemma eI:a4 se 4295052320 51539738900 jl 32 34 8 [] Js eg=true:=by decide +kernel
lemma Ch:V se eg 8:=d7 (N (F am4)) (I (a5 3039 u0) a3) eI
lemma nX:V mg eg 8:=Z (O (E ar1)) Ch
set_option maxHeartbeats 0 in
lemma eJ:a4 zg ae3 54223962256 jl 0 0 8 [] Jt eg=true:=by decide +kernel
abbrev ak2:=E j6
lemma nY:V zg eg 8:=d7 (O (H ak2)) a3 eJ
set_option maxHeartbeats 0 in
lemma eK:a4 gj mj lk gf il 0x21864861 10 [] Ju eg=true:=by decide +kernel
lemma Ci:V gj eg 10:=d7 (b7 ba5 (F (E an1))) (I (a8 (N (E ar1)) U4) (I Cb (I (a5 3039 M8) (I nX (I nY a3))))) eK
lemma Rz:V gz fe 10:=Z (O (F ar1)) Ci
lemma nZ:U c6 fe 14 fe:=i3 i0 i4 (N (F ar1)) Rz
abbrev al4:=G a7
abbrev au6:=H al4
lemma oA:U c6 fp 14 fp:=i3 i0 i4 (O (H au6)) (a8 (N (H au6)) U0)
lemma oB:U c6 ej 14 ej:=i3 i0 i4 (O (G au6)) Dp
lemma oC:U c6 fm 14 fm:=i3 i0 i4 (N (G au6)) (a8 (O (E au6)) U3)
lemma Cj:V jx ff 10:=Z (N (E au6)) Wb
lemma oD:V ll eh 10:=Z (O (F au6)) Cj
lemma oE:U c6 eh 14 eh:=i3 i0 i4 (N (F au6)) oD
abbrev as6:=G al4
lemma oF:V 323749056 du 6:=Z (O (H as6)) s0
lemma oG:V rl du 7:=Z (N (H as6)) Bs
lemma oH:V 6124992 du 7:=Z (O (G as6)) Bq
lemma oI:V ob du 9:=d7 (N (H ak2)) (I O7 (I oF (I oG (I oH a3)))) (E (E q2))
lemma Sa:V mh dv 9:=Z (N (G as6)) oI
lemma Ck:V ig ec 9:=Z (O (E as6)) Rr
lemma oJ:V ig dv 9:=Z (N (E as6)) Ck
lemma oK:V 13847808 eh 7:=Z (O (F as6)) Rf
lemma oL:U jp eh 9 []:=b9 (b7 (N as9) (H (F an1))) (I oK a3) (F (E q2))
lemma oM:U jp fp 9 [fq]:=k9 [fq] (a8 (N (H au6)) Bw)
lemma oN:V ow ep 8:=Z (N (F as6)) W7
lemma oO:U jp ep 9 [fq,fu]:=b9 (b7 (N as9) (G (F an1))) (I oN a3) (H (F q2))
abbrev ao6:=E al4
lemma oP:V nq ej 6:=Z (O (H ao6)) W6
lemma U7:d5 wt 5:=e0 (Z (N (H ao6)) (c9 I4))
lemma Sb:d5 wm 5:=e0 (Z (O (G ao6)) (c9 U7))
lemma oQ:V 7722816 du 7:=d7 (O (G ak2)) (I (a5 4087 Sb) a3) (G (F q2))
lemma Cl:V ab5 dv 7:=Z (N (G ao6)) oQ
abbrev aw0:=E ao6
lemma U8:V rq dv 7:=Z (O aw0) Dn
abbrev bb2:=N aw0
lemma oR:U jp ej 9 [fq,fv,fu]:=b9 (b7 (N as9) (E (F an1))) (I oP (I (a8 bb2 Cl) (I (a8 bb2 U8) a3))) (E (F q2))
set_option maxHeartbeats 0 in
lemma eL:a4 jp aa2 xu gc ip 0x8e1861 9 [fq,gb,fv,fu] Ka dv=true:=by decide +kernel
lemma oS:U jp dv 9 [fq,gb,fv,fu]:=b9 (b7 (N as9) (F (F an1))) (I Cl (I (a5 4093 Bv) (I U8 (I (a5 4093 W4) a3)))) eL
lemma oT:U jp dv 9 [fq,fv,fu]:=c5 gb (O (F ao6)) oR (c4 (N (F ao6)) oS)
abbrev aq6:=F al4
lemma oU:U jp dv 9 [fq,fu]:=c5 fv (O (H aq6)) oO (c4 (N (H aq6)) oT)
lemma oV:U jp dv 9 [fq]:=c5 fu (O (G aq6)) oM (c4 (N (G aq6)) oU)
lemma oW:U jp dv 9 []:=c5 fq (O (E aq6)) oL (c4 bc9 oV)
lemma oX:V jp dv 9:=g6 oW
abbrev am0:=G f0
lemma oY:U gq dv 10 []:=b9 (b7 ba7 (H (H am0))) (I oJ (I oX a3)) (F (F q2))
lemma oZ:V ig du 9:=Z (N (E aq6)) Bd
lemma pA:U gq du 10 [4032]:=b9 (b7 ba7 (G (H am0))) (I oZ (I Rd a3)) (H (H q3))
lemma pB:U gq dr 10 [4032,fz]:=b9 (b7 ba7 (E (H am0))) (I M4 (I Rw a3)) (G (H q3))
lemma Sc:d5 tp 5:=e0 (Z (O (F aq6)) (c9 y4))
lemma Cm:V jg dx 7:=Z (N (F aq6)) Dt
set_option maxHeartbeats 0 in
lemma eM:a4 gq nm lx ga gw 0x8a0924963 10 [63,4032,fz] Ke ei=true:=by decide +kernel
lemma pC:U gq ei 10 [63,4032,fz]:=b9 (b7 ba7 (F (H am0))) (I (a8 bb6 W5) (I (a8 bb6 Be) (I (a5 3579 y4) (I (a5 3579 Sc) (I (a8 bb6 C7) (I (a8 (O ax6) Cm) a3)))))) eM
lemma pD:U gq ds 10 [63,4032,fz,gb]:=b9 (b7 ba7 (H (G am0))) (I C7 a3) (E (H q3))
abbrev aj2:=E a7
abbrev at6:=H aj2
lemma pE:U gq ds 10 [63,4032,fz]:=c5 gb (O (H at6)) pC (c4 (N (H at6)) pD)
lemma H4:V rg ea 8:=Z (O (G at6)) D0
lemma N3:V vz ea 8:=Z (N (G at6)) H4
lemma pF:U gq ea 10 [63,4032,ib,fz]:=b9 (b7 ba7 (G (G am0))) (I N3 a3) (F (H q3))
lemma pG:U gq ec 10 [63,4032,ib,fz,fr]:=b9 (b7 ba7 (E (G am0))) (I Ck a3) (H (G q3))
lemma Sd:V 15179328 dx 7:=Z (O (E at6)) W8
lemma pH:V 11983680 dx 7:=Z (N (E at6)) E0
set_option maxHeartbeats 0 in
lemma eN:a4 gq nm lx ga ip 0x8a28a4 10 [63,4032,ib,fz,fr,fq] Ki dx=true:=by decide +kernel
lemma pI:U gq dx 10 [63,4032,ib,fz,fr,fq]:=b9 (b7 ba7 (F (G am0))) (I (a5 3583 y4) (I Sd (I pH (I Cm a3)))) eN
lemma pJ:U gq dy 10 [63,4032,ib,fz,fr,fq,gb]:=b9 (b7 ba7 (H (E am0))) (I Qn a3) (G (G q3))
lemma pK:U gq dz 10 [63,4032,ib,fz,fr,fq,gb,fv]:=b9 (b7 ba7 (G (E am0))) (I Qy a3) (E (G q3))
lemma pL:d5 nq 5:=e0 (Z (O (F at6)) (c9 W4))
lemma pM:d5 wd 8:=e0 (Z (N (F at6)) (c9 M9))
set_option maxHeartbeats 0 in
lemma eO:a4 gq nm lx ga jd 0x8649249248a2 10 [63,4032,ib,fz,fr,fq,gb,fv,fu] Kl a6=true:=by decide +kernel
lemma pN:U gq a6 10 [63,4032,ib,fz,fr,fq,gb,fv,fu]:=b9 (b7 ba7 (E (E am0))) (I (c9 Bv) (I (c9 y3) (I (c9 Qu) (I (c9 x0) (I (c9 pL) (I (c9 Sc) (I (c9 Sb) (I (c9 pM) a3)))))))) eO
abbrev ar6:=G aj2
lemma pO:U gq a6 10 [63,4032,ib,fz,fr,fq,gb,fv]:=c5 fu (N (G ap3)) pK (c4 (O (H ar6)) pN)
lemma pP:U gq a6 10 [63,4032,ib,fz,fr,fq,gb]:=c5 fv bb3 pJ (c4 (N (H ar6)) pO)
lemma pQ:U gq a6 10 [63,4032,ib,fz,fr,fq]:=c5 gb (O (G ar6)) pI (c4 (N (G ar6)) pP)
lemma pR:U gq a6 10 [63,4032,ib,fz,fr]:=c5 fq bc5 pG (c4 (O (E ar6)) pQ)
lemma pS:U gq a6 10 [63,4032,ib,fz]:=c5 fr (N (E ar6)) pF (c4 (O (F ar6)) pR)
lemma pT:U gq a6 10 [63,4032,fz]:=c5 ib (N av9) pE (c4 (N (F ar6)) pS)
abbrev an6:=E aj2
abbrev ay5:=H an6
lemma pU:U gq a6 10 [4032,fz]:=c5 63 bc8 pB (c4 (O ay5) pT)
abbrev ay0:=G an6
abbrev bc7:=N ay5
lemma pV:U gq a6 10 [4032]:=c5 fz bc7 pA (c4 (O ay0) pU)
lemma pW:U gq a6 10 []:=c5 4032 bd2 oY (c4 (N ay0) pV)
lemma Cn:d5 gq 10:=e0 (g6 pW)
lemma Co:d5 xj 10:=e0 (Z (O (E an6)) (c9 Cn))
lemma U9:d5 gz 9:=e0 (Z (N (E an6)) (c9 U6))
abbrev ba0:=N at9
lemma pX:U iq dv 10 []:=b9 (b7 ba0 (F (E am0))) (I Qw (I (a5 4093 U9) a3)) (F (G q3))
lemma Se:V tr du 8:=Z (O (F an6)) Bp
lemma pY:U iq du 10 [4032]:=b9 (b7 ba0 (H (F am0))) (I Se (I Rk a3)) (H (E q3))
lemma pZ:U iq dt 10 [4032,fz]:=b9 (b7 ba0 (G (F am0))) (I Rn (I H1 a3)) (G (E q3))
lemma qA:V 715653162 dr 6:=Z (N (F an6)) Dj
abbrev ap6:=F aj2
lemma Cp:V yg dr 8:=Z (O (H ap6)) M4
lemma qB:U ks eu 9 []:=b9 (N (G ak2)) (I (a5 3966 y7) (I (a8 (N (F ap8)) qA) (I (a8 (N (F ap8)) Cp) (I (a8 (O (E at8)) Dt) (I (a5 3966 I4) a3))))) (E (E q3))
lemma qC:U ks dr 9 [fs]:=b9 (O (E ak2)) (I (a5 4094 y7) (I Cp a3)) (F (E q3))
lemma qD:U ks dr 9 []:=c5 fs (N ax1) qB (c4 (O aw3) qC)
lemma Sf:V ks dr 9:=g6 qD
lemma qE:U iq dr 10 [4032,fz,fx]:=b9 (b7 ba0 (E (F am0))) (I Sf a3) (H (F q3))
lemma qF:U iq dy 10 [63,4032,fz,fx]:=b9 (b7 ba0 (F (F am0))) (I Du (I Qx a3)) (G (F q3))
abbrev aj8:=E f0
lemma qG:U iq a6 10 [63,4032,fz,fx,fv]:=b9 (b7 ba0 (H (H aj8))) (I (c9 Dq) (I (c9 Rv) (I (c9 U9) a3))) (E (F q3))
lemma qH:U iq a6 10 [63,4032,fz,fx]:=c5 fv bb3 qF (c4 (N (H ap6)) qG)
lemma qI:U iq a6 10 [4032,fz,fx]:=c5 63 bc8 qE (c4 (O (G ap6)) qH)
lemma qJ:U iq a6 10 [4032,fz]:=c5 fx bc0 pZ (c4 (N (G ap6)) qI)
lemma qK:U iq a6 10 [4032]:=c5 fz bc7 pY (c4 (O ay0) qJ)
lemma qL:U iq a6 10 []:=c5 4032 bd2 pX (c4 (N ay0) qK)
lemma Cq:d5 iq 10:=e0 (g6 qL)
lemma qM:V 4981971 en 7:=Z (O (E ap6)) E3
abbrev ar9:=G aj5
lemma qN:U ik en 9 []:=b9 (b7 (O ar9) (G (H aj8))) (I qM a3) (F (F q3))
lemma qO:U ik fh 9 [fr]:=b9 (b7 (O ar9) (E (H aj8))) (I Ru a3) (H (H q4))
lemma Sg:V vl ee 7:=d7 (N (E ak2)) a3 (G (H q4))
lemma Sh:V vk ee 8:=d7 (O (F ak2)) (I Sg a3) (E (H q4))
lemma qP:V 24702091287 eu 8:=Z (N (E ap6)) Sh
lemma qQ:U ik eu 9 [fr,fq]:=b9 (b7 (O ar9) (F (H aj8))) (I qP a3) (F (H q4))
lemma qR:U ik fc 9 [fr,fs,fq]:=b9 (b7 (O ar9) (H (G aj8))) (I Bi a3) (H (G q4))
lemma Si:V kc dr 6:=Z (O (F ap6)) M3
lemma V0:V pw dr 6:=d7 (N (F ak2)) a3 (G (G q4))
set_option maxHeartbeats 0 in
lemma eP:a4 ik ua sx nh 2080 2210 9 [fr,fs,fq,fv] Lb dr=true:=by decide +kernel
lemma qS:U ik dr 9 [fr,fs,fq,fv]:=b9 (b7 (O ar9) (G (G aj8))) (I Si (I V0 a3)) eP
lemma qT:U ik dr 9 [fr,fs,fq]:=c5 fv (N (G ao2)) qR (c4 (N (F ap6)) qS)
abbrev ak3:=F a7
abbrev au1:=H ak3
abbrev az3:=H au1
lemma qU:U ik dr 9 [fr,fq]:=c5 fs (N ax1) qQ (c4 (O az3) qT)
lemma qV:U ik dr 9 [fr]:=c5 fq (O (F au3)) qO (c4 (N az3) qU)
lemma qW:U ik dr 9 []:=c5 fr (N az0) qN (c4 bd3 qV)
lemma Sj:V ik dr 9:=g6 qW
lemma Cr:V ik dv 9:=Z (O (G au1)) Sj
lemma qX:V xt dv 9:=Z (N (G au1)) C7
lemma Sk:V ll dx 9:=Z (O (E au1)) H2
lemma qY:V lm dv 9:=Z (N (E au1)) Sk
abbrev Ga:=j4 c6 iw Lc dv
abbrev dB:=y0 c6 iw jq ft jd
abbrev gH:List h7:=[⟨0,Nat.sub 0xa249248e38e4 (f7 Ga),Ga⟩]
set_option maxHeartbeats 0 in
lemma eQ:gH.all (dB 14)=true:=by decide +kernel
lemma qZ:U c6 dv 14 dv:=E6 (b7 az9 (E (G aj8))) (I Sa (I (a5 4093 Co) (I (a5 4093 N0) (I (a5 4093 Cq) (I Cr (I qX (I qY (I (a5 4093 W3) a3)))))))) eQ
abbrev ax8:=F au1
lemma rA:U c6 el 14 el:=i3 i0 i4 (O ax8) (a8 (N ax8) M2)
abbrev as1:=G ak3
lemma D3:d5 ot 8:=e0 (Z (O (H as1)) (c9 I8))
lemma H5:V li ea 8:=Z (N (H as1)) D0
lemma Sl:V la dr 8:=Z (O (G as1)) Bb
lemma Sm:V oh dr 6:=Z (N (G as1)) V0
abbrev al3:=F j6
lemma Sn:V vv dr 9:=d7 (O (H al3)) (I Sl (I Rp (I Si (I Sm a3)))) (E (G q4))
lemma V1:V sp dz 9:=Z (O (E as1)) Sn
lemma H6:V re ea 9:=Z (N (E as1)) V1
lemma V2:V ln dw 8:=Z (O (F as1)) U4
lemma D4:d5 mm 5:=e0 (Z (N (F as1)) (c9 Dq))
abbrev ao1:=E ak3
lemma D5:d5 mo 5:=e0 (Z (O (H ao1)) (c9 I5))
lemma So:d5 zu 6:=e0 (Z (N (H ao1)) (c9 u4))
abbrev ay1:=G ao1
lemma V3:d5 so 6:=e0 (Z (O ay1) (c9 So))
set_option maxHeartbeats 0 in
lemma eR:a4 vo 4296280098 37589877189 io ia aa3 9 [] Le fa=true:=by decide +kernel
lemma Sp:V vo fa 9:=d7 (N (H al3)) (I (a5 3999 D5) (I (a5 3999 y6) (I (a5 3999 D4) a3))) eR
abbrev bc4:=N ay1
lemma rB:U ke fa 10 []:=b9 (O (G al3)) (I (a8 bc4 V2) (I (a5 3999 D4) (I (a5 3999 y6) (I (a5 3999 D5) (I (a5 3999 V3) (I Sp a3)))))) (F (G q4))
lemma rC:U ke dw 10 [fr]:=b9 (N (G al3)) (I V2 (I (a5 4063 D4) (I (a5 4063 y6) (I (a5 4063 D5) (I (a5 4063 V3) a3))))) (H (E q4))
lemma rD:U ke dw 10 []:=c5 fr (O (E ao1)) rB (c4 bd3 rC)
lemma rE:V ke dw 10:=g6 rD
lemma V4:V lz ea 10:=Z (N (E ao1)) rE
abbrev ax0:=F ao1
lemma Cs:V af2 em 7:=Z (O ax0) Dv
abbrev bb9:=N ax0
abbrev aq1:=F ak3
abbrev ay9:=H aq1
abbrev bd7:=O ay9
lemma rF:U gr em 12 []:=b9 (b7 bb1 (F (G aj8))) (I (a5 4027 D3) (I (a8 bb9 H5) (I (a8 bb9 H6) (I (a5 4027 u4) (I (a8 bb9 V4) (I Wj (I (a8 bd7 Bq) (I Cs a3)))))))) (G (E q4))
lemma rG:U gr ez 12 [ib]:=b9 (b7 bb1 (H (E aj8))) (I (a8 bd0 N3) (I (a5 4015 C8) (I (a5 4015 D3) (I (a8 bd0 H4) (I (a8 bd0 H5) (I (a8 bd0 D0) (I (a8 bd0 H6) (I (a5 4015 u4) (I (a8 bd0 V4) (I (a8 bb7 D2) a3)))))))))) (E (E q4))
lemma rH:U gr en 12 [ib,fx]:=b9 (b7 bb1 (G (E aj8))) (I (a8 bc2 N3) (I (a5 4030 C8) (I (a5 4030 D3) (I (a8 bc2 H4) (I (a8 bc2 H5) (I (a8 bc2 D0) (I (a8 bc2 H6) (I (a5 4030 u4) (I Br a3))))))))) (F (E q4))
lemma rI:V 637692326 fm 8:=Z (N ay9) Ch
lemma rJ:U js fm 9 []:=b9 (b7 (N ar9) (E (E aj8))) (I rI a3) (H (F q4))
lemma rK:V s3 eh 8:=Z (O (G aq1)) Ch
lemma rL:U js eh 9 [fs]:=b9 (b7 (N ar9) (F (E aj8))) (I rK a3) (G (F q4))
lemma rM:U js ep 9 [fs,fq]:=b9 (b7 (N ar9) (H (F aj8))) (I (a5 3069 C8) (I (a8 (N (G aq1)) M3) (I (a8 (N (G ar1)) O6) (I (a8 (N (G ar1)) E0) a3)))) (E (F q4))
set_option maxHeartbeats 0 in
lemma eS:a4 js yu yq gc 2080 2209 9 [fs,fq,fv] Ln dv=true:=by decide +kernel
lemma rN:U js dv 9 [fs,fq,fv]:=b9 (b7 (N ar9) (G (F aj8))) (I (a5 4093 C8) (I M3 a3)) eS
lemma rO:U js dv 9 [fs,fq]:=c5 fv (O (H aq6)) rM (c4 (N (E av3)) rN)
lemma rP:U js dv 9 [fs]:=c5 fq (O (E aq6)) rL (c4 (N (F au3)) rO)
abbrev aw4:=E aq1
lemma rQ:U js dv 9 []:=c5 fs (O aw4) rJ (c4 (O aw3) rP)
lemma Sq:V js dv 9:=g6 rQ
abbrev bb5:=N aw4
lemma rR:U gr fe 12 [63,ib,fx]:=b9 (b7 bb1 (E (F aj8))) (I (a8 bb5 N3) (I (a5 4029 C8) (I (a5 4029 D3) (I (a8 bb5 H4) (I (a8 bb5 H5) (I (a8 bb5 D0) (I (a8 bb5 H6) (I (a5 4029 u4) (I (a8 bb5 V4) (I (a8 (O (F aq1)) Sq) a3)))))))))) (F (F q4))
set_option maxHeartbeats 0 in
lemma eT:a4 gr ng nf fw jj 0x219628e38e3923 12 [63,4032,ib,fx] Lp ea=true:=by decide +kernel
lemma rS:U gr ea 12 [63,4032,ib,fx]:=b9 (b7 bb1 (F (F aj8))) (I N3 (I (a5 4031 C8) (I (a5 4031 D3) (I H4 (I H5 (I D0 (I H6 (I (a5 4031 u4) (I V4 a3))))))))) eT
abbrev am9:=H b8
abbrev av7:=H am9
lemma rT:U gr ea 12 [63,ib,fx]:=c5 4032 (N (F aq1)) rR (c4 (O (H av7)) rS)
lemma rU:U gr ea 12 [ib,fx]:=c5 63 (N (H av7)) rH (c4 (O (G av7)) rT)
lemma rV:U gr ea 12 [ib]:=c5 fx (N (G av7)) rG (c4 (O (E av7)) rU)
lemma rW:U gr ea 12 []:=c5 ib (N (E av7)) rF (c4 (O (G as8)) rV)
lemma Sr:V gr ea 12:=g6 rW
lemma rX:U c6 em 14 em:=i3 i0 i4 (O (F av7)) (a8 bb9 Sr)
lemma rY:U c6 et 14 et:=i3 i0 i4 (N (F av7)) (a8 bd8 U0)
lemma rZ:V zi ei 12:=d7 (O (E al3)) (I Do a3) (O (H w9))
abbrev at5:=G am9
lemma sA:U c6 ei 14 ei:=i3 i0 i4 (O (H at5)) rZ
lemma sB:U c6 fb 14 fb:=i3 i0 i4 (N (H at5)) (a8 (N (F an8)) U3)
lemma Ct:V ix dv 6:=Z (O (G at5)) E1
lemma eU:a4 nx 4298231296 60142256384 gc ia 0x22862 9 [] Lr dv=true:=by decide +kernel
lemma sC:V nx dv 9:=d7 (N (E al3)) (I Ct (I Cl (I Wc a3))) eU
lemma Ss:V nx ec 9:=Z (N (G at5)) sC
lemma Su:V lm ds 9:=Z (O (E at5)) C9
lemma V5:V tw dx 7:=Z (N (E at5)) O8
lemma Sv:V ix ed 6:=Z (O (F at5)) W6
abbrev ap5:=E am9
lemma sD:V mr ed 9:=d7 (O (F al3)) (I (a5 3575 B2) (I (a8 (N (F at5)) V5) (I (a8 (O (H ap5)) O8) (I Sv a3)))) (N (H w9))
lemma Sw:V ot ew 9:=Z (N (H ap5)) sD
abbrev ak9:=F f0
abbrev an9:=E aj5
lemma sE:U iu et 11 []:=b9 (b7 (O an9) (H (H ak9))) (I (a8 bd8 M1) a3) (O (G w9))
lemma H7:V mf ds 8:=d7 (N (F al3)) (I (a5 4091 u0) (I w5 a3)) (O (N (G w9)))
lemma B1:V od ds 4:=Z (O (G ap5)) Bg
lemma N4:V pv ds 8:=Z (N (G ap5)) H7
lemma V6:V pm ds 9:=d7 (H (H m2)) (I (a5 4091 u4) (I (a5 4091 M9) a3)) (N (N (G w9)))
abbrev aw2:=E ap5
abbrev bd1:=O aw2
lemma sF:U iu fb 11 [fu]:=b9 (b7 (O an9) (G (H ak9))) (I (a8 bd1 H7) (I (a8 bd1 w5) (I (a8 bd1 y8) (I (a8 bd1 B1) (I (a5 3963 D6) (I (a5 3963 r9) (I (a8 bd1 N4) (I (a5 3963 A9) (I (a5 3963 u4) (I (a5 3963 B5) (I (a8 bd1 V6) (I (a5 3963 H0) (I (a8 (N (F an8)) G9) a3))))))))))))) (O (E w9))
lemma sG:U iu em 11 [fs,fu]:=b9 (b7 (O an9) (E (H ak9))) (I (a8 bd7 H7) (I (a8 bd7 w5) (I (a8 bd7 y8) (I (a8 bd7 B1) (I (a5 4027 D6) (I (a5 4027 r9) (I (a8 bd7 N4) (I (a5 4027 A9) (I (a5 4027 u4) (I (a5 4027 B5) (I (a8 bd7 V6) (I (a5 4027 H0) (I (a8 bb9 H5) a3))))))))))))) (N (E w9))
abbrev bb4:=N aw2
lemma sH:U iu ew 11 [fr,fs,fu]:=b9 (b7 (O an9) (F (H ak9))) (I (a8 bb4 H7) (I (a8 bb4 w5) (I (a8 bb4 y8) (I (a8 bb4 B1) (I (a5 3835 D6) (I (a5 3835 r9) (I (a8 bb4 N4) (I (a5 3835 A9) (I (a5 3835 u4) (I (a5 3835 B5) (I (a8 bb4 V6) (I (a5 3835 H0) (I (a8 (O (F ap5)) Dn) a3))))))))))))) (O (F w9))
set_option maxHeartbeats 0 in
lemma eV:a4 iu tx sf gl jv 0x8a18a48a29659a69a2 11 [fr,fs,fq,fu] Lz ds=true:=by decide +kernel
lemma sI:U iu ds 11 [fr,fs,fq,fu]:=b9 (b7 (O an9) (H (G ak9))) (I H7 (I w5 (I y8 (I B1 (I (a5 4091 D6) (I (a5 4091 r9) (I N4 (I (a5 4091 A9) (I (a5 4091 u4) (I (a5 4091 B5) (I V6 (I (a5 4091 H0) a3)))))))))))) eV
lemma sJ:U iu ds 11 [fr,fs,fu]:=c5 fq (N (H an7)) sH (c4 (N (F ap5)) sI)
abbrev ar5:=F am9
lemma sK:U iu ds 11 [fs,fu]:=c5 fr (N av8) sG (c4 (O (H ar5)) sJ)
lemma sL:U iu ds 11 [fu]:=c5 fs (N (G ap8)) sF (c4 (N (H ar5)) sK)
lemma sM:U iu ds 11 []:=c5 fu (N (G an7)) sE (c4 (O (E at3)) sL)
lemma Sx:V iu ds 11:=g6 sM
abbrev Gb:=j4 c6 iw Ma ew
abbrev dC:=y0 c6 iw jq ft gw
abbrev gI:List h7:=[⟨0,Nat.sub 0xa22924924 (f7 Gb),Gb⟩]
lemma eW:gI.all (dC 14)=true:=by decide +kernel
lemma sN:U c6 ew 14 ew:=E6 (b7 az9 (G (G ak9))) (I (a8 (O (F ap5)) Ss) (I (a8 bb4 Su) (I Sw (I (a8 bb4 C9) (I (a8 bb4 Sx) (I (a5 3835 u0) a3)))))) eW
lemma sO:U jo el 8 []:=b9 (b7 (N an9) (E (G ak9))) (I (a5 3067 B0) (I (a8 (N ax8) E0) a3)) (O (N (F w9)))
lemma sP:U jo ds 8 [fv]:=b9 (b7 (N an9) (F (G ak9))) (I O9 (I (a5 4091 B0) a3)) (N (N (F w9)))
lemma sQ:U jo ds 8 []:=c5 fv bc1 sO (c4 (O (G ap1)) sP)
lemma Cu:V jo ds 8:=g6 sQ
lemma N5:V td ds 8:=Z (O (G ar5)) Cu
lemma sR:V xt ds 9:=Z (N (G ar5)) C9
lemma Sy:d5 tb 8:=e0 (Z (O (E ar5)) (c9 H0))
lemma Sz:V xq ds 7:=Z (N (E ar5)) I7
lemma sS:V pp ds 8:=Z (O (F ar5)) Cu
lemma Ta:V kg ds 7:=d7 (O (G (H m2))) (I B1 (I (a5 4091 E4) a3)) (H (H p4))
lemma V7:V ob ds 8:=Z (N (F ar5)) Cu
lemma V8:V vx ds 8:=d7 (N (G (H m2))) (I (a5 4091 y3) a3) (G (H p4))
lemma sT:U jm em 10 []:=b9 (b7 (O ap4) (H (E ak9))) (I (a8 bd7 N5) (I (a8 bd7 w5) (I (a5 4027 x0) (I (a5 4027 B0) (I (a5 4027 r9) (I (a5 4027 y3) (I (a8 bd7 V7) (I (a8 bd7 V8) (I (a8 bb9 H6) a3))))))))) (E (H p4))
lemma sU:U jm ew 10 [fr]:=b9 (b7 (O ap4) (G (E ak9))) (I (a8 bb4 N5) (I (a8 bb4 w5) (I (a5 3835 x0) (I (a5 3835 B0) (I (a5 3835 r9) (I Qm (I (a8 bb4 V7) (I (a8 bb4 V8) a3)))))))) (F (H p4))
lemma sV:U jm el 10 [fr,fq]:=b9 (b7 (O ap4) (E (E ak9))) (I (a8 bd6 N5) (I (a8 bd6 w5) (I (a5 3067 x0) (I (a5 3067 B0) (I (a5 3067 r9) (I (a5 3067 y3) (I (a8 bd6 V7) (I (a8 bd6 V8) (I (a8 (N ax8) E0) a3))))))))) (H (G p4))
set_option maxHeartbeats 0 in
lemma eX:a4 jm wo wj fy jj 0x21862924925961 10 [fr,fq,fv] Mi ds=true:=by decide +kernel
lemma sW:U jm ds 10 [fr,fq,fv]:=b9 (b7 (O ap4) (F (E ak9))) (I N5 (I O9 (I w5 (I (a5 4091 x0) (I (a5 4091 B0) (I (a5 4091 r9) (I (a5 4091 y3) (I V7 (I V8 a3))))))))) eX
abbrev al8:=G b8
abbrev av0:=H al8
lemma sX:U jm ds 10 [fr,fq]:=c5 fv bc1 sV (c4 (O (H av0)) sW)
lemma sY:U jm ds 10 [fr]:=c5 fq (N (H an7)) sU (c4 (N az3) sX)
lemma sZ:U jm ds 10 []:=c5 fr (N av8) sT (c4 bd3 sY)
lemma tA:V jm ds 10:=g6 sZ
lemma tB:V yz ds 11:=d7 (E (H m2)) (I tA a3) (G (G p4))
abbrev ap9:=F aj5
lemma tC:U jn em 10 []:=b9 (b7 (O ap9) (H (F ak9))) (I Cs a3) (E (G p4))
lemma tD:U jn el 10 [fr]:=b9 (b7 (O ap9) (G (F ak9))) (I (a5 3067 I8) (I (a5 3067 B5) (I (a8 bd6 B1) (I (a5 3067 x0) (I (a5 3067 r9) (I (a5 3067 u4) (I (a8 (N ax8) O6) a3))))))) (F (G p4))
lemma Tb:V af2 fb 7:=Z (N (H av0)) Dv
lemma tE:U jn fb 10 [fr,fv]:=b9 (b7 (O ap9) (E (F ak9))) (I Tb a3) (H (E p4))
lemma tF:V wc et 7:=Z (O (G av0)) E3
lemma tG:U jn et 10 [fr,fs,fv]:=b9 (b7 (O ap9) (F (F ak9))) (I tF a3) (G (E p4))
set_option maxHeartbeats 0 in
lemma eY:a4 jn wq wk gm gw 0x865922921 10 [fr,fs,fv,fu] Mo ds=true:=by decide +kernel
abbrev an2:=H f1
lemma tH:U jn ds 10 [fr,fs,fv,fu]:=b9 (b7 (O ap9) (H (H an2))) (I (a5 4091 I8) (I (a5 4091 r9) (I Ta (I (a5 4091 x0) (I B1 (I (a5 4091 B5) a3)))))) eY
lemma tI:U jn ds 10 [fr,fs,fv]:=c5 fu (N (G an7)) tG (c4 (N (G av0)) tH)
lemma tJ:U jn ds 10 [fr,fv]:=c5 fs (N (G ap8)) tE (c4 (O (E av0)) tI)
lemma tK:U jn ds 10 [fr]:=c5 fv bc1 tD (c4 (N (E av0)) tJ)
lemma tL:U jn ds 10 []:=c5 fr (N av8) tC (c4 bd3 tK)
lemma tM:V jn ds 10:=g6 tL
lemma Tc:V aa1 dv 4:=Z (O (F av0)) y8
lemma Td:V xp dx 7:=Z (N (F av0)) O8
set_option maxHeartbeats 0 in
lemma eZ:a4 lp ab0 zw iz gw 0x8a2823964 10 [] Mp ej=true:=by decide +kernel
abbrev at0:=G al8
lemma tN:U lp ej 10 []:=b9 (O (F (H m2))) (I (a5 3581 B2) (I (a8 bb2 Tc) (I (a8 bb2 Ct) (I (a8 bb2 Cr) (I (a8 (O (H at0)) V5) (I (a8 (O (H at0)) Td) a3)))))) eZ
lemma tO:U lp dv 10 [gb]:=b9 (N (F (H m2))) (I (a5 4093 B2) (I Tc (I Ct (I Cr a3)))) (E (E p4))
lemma tP:U lp dv 10 []:=c5 gb (O (F ao6)) tN (c4 (N (H at0)) tO)
lemma Te:V lp dv 10:=g6 tP
lemma tQ:V iy dy 10:=Z (O (G at0)) Te
lemma tR:U iy el 10 []:=k9 [] (a8 (N ax8) tQ)
lemma tS:U iy em 10 [fv]:=b9 (b7 (N ap9) (G (H an2))) (I Cs a3) (F (E p4))
lemma tT:U iy fb 10 [fr,fv]:=b9 (b7 (N ap9) (E (H an2))) (I Tb a3) (H (F p4))
lemma tU:U iy ew 10 [fr,fs,fv]:=b9 (b7 (N ap9) (F (H an2))) (I Sw a3) (G (F p4))
set_option maxHeartbeats 0 in
lemma fB:a4 iy xi vt iz il 0x218a5922 10 [fr,fs,fq,fv] Mu ds=true:=by decide +kernel
lemma tV:U iy ds 10 [fr,fs,fq,fv]:=b9 (b7 (N ap9) (H (G an2))) (I Sz (I (a5 4091 D6) (I w5 (I I7 (I N4 a3))))) fB
lemma tW:U iy ds 10 [fr,fs,fv]:=c5 fq (N (H an7)) tU (c4 (N (G at0)) tV)
lemma tX:U iy ds 10 [fr,fv]:=c5 fs (N (G ap8)) tT (c4 (O (E av0)) tW)
lemma tY:U iy ds 10 [fv]:=c5 fr (N av8) tS (c4 (O (E at0)) tX)
lemma tZ:U iy ds 10 []:=c5 fv bc1 tR (c4 (O (G ap1)) tY)
lemma uA:V iy ds 10:=g6 tZ
abbrev Gc:=j4 c6 iw Mv ds
abbrev dD:=y0 c6 iw jq ft im
abbrev Ax:List h7:=[⟨0,Nat.sub xe (f7 Gc),Gc⟩]
abbrev G6:=Ax.flatMap (fun s=>p0 c6 ft im 13 (true,s))
abbrev T0:=G1 c6 iw jq ft im 13
abbrev Ao:=G1 c6 iw jq ft im 12
abbrev Ai:=(G6.take 1).flatMap (p0 c6 ft im 12)
set_option maxHeartbeats 0 in
lemma Zv:(Ai.take 8).all (Ao)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zw:(Ai.drop 8).all (Ao)=true:=by decide +kernel
lemma aK:Ai.all (Ao)=true:=I9 Zv Zw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bP:(G6.take 1).all (T0)=true:=X6 c6 iw jq ft im 10 (G6.take 1) (by decide +kernel) aK
set_option maxHeartbeats 0 in
lemma bQ:((G6.drop 1).take 16).all (T0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bS:(G6.drop 17).all (T0)=true:=by decide +kernel
lemma cV:G6.all (T0)=true:=I9 bP (n7 bQ bS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:Ax.all (dD 14)=true:=P9 c6 iw jq ft im 11 Ax (by decide +kernel) cV
lemma uB:U c6 ds 14 ds:=E6 (b7 az9 (G (G an2))) (I N5 (I sR (I C7 (I (a5 4091 Sy) (I (a5 4091 I8) (I (a5 4091 A9) (I W5 (I Sz (I Wg (I H7 (I C9 (I sS (I Su (I Ta (I Sx (I tB (I tM (I uA (I (a5 4091 u0) (I (a5 4091 D6) (I (a5 4091 D8) (I Wf a3)))))))))))))))))))))) fC
lemma uC:U c6 fj 14 fj:=i3 i0 i4 (N (E at0)) (a8 (N (G au2)) M2)
set_option maxHeartbeats 0 in
lemma fD:a4 vs 4664148992 19327361408 gx 0 0 7 [] Mw dt=true:=by decide +kernel
lemma Tf:V vs dt 7:=d7 (H (G m2)) a3 fD
lemma N6:V px ec 7:=Z (O (F at0)) Tf
lemma Tg:V L3 dt 7:=Z (N (F at0)) N6
abbrev ap0:=E al8
lemma Th:d5 ad6 4:=e0 (Z (O (H ap0)) (c9 Qo))
lemma Ti:d5 aa5 4:=e0 (Z (N (H ap0)) (c9 Th))
lemma N7:d5 ra 4:=e0 (Z (O (G ap0)) (c9 Ti))
lemma uD:V mu du 6:=d7 (O (G (G m2))) (I Bh a3) (E (F p4))
lemma uE:V 16357786560 dt 6:=Z (N (G ap0)) uD
set_option maxHeartbeats 0 in
lemma fE:a4 gi ro rb gf il 0x22924921 9 [] My dt=true:=by decide +kernel
abbrev ak6:=F b6
abbrev au4:=H ak6
abbrev ba9:=O au4
lemma H8:V gi dt 9:=d7 (b7 ba9 (E (G an2))) (I Tg (I D1 (I Rm (I (a5 4079 N7) (I uE a3))))) fE
lemma N8:V gi du 9:=Z (O (E ap0)) H8
lemma uF:V 7635468295 eo 8:=Z (N (E ap0)) T6
lemma uG:V 187433675 eo 8:=Z (O (F ap0)) Bl
set_option maxHeartbeats 0 in
lemma fF:a4 gh ml lv fy gw 0x9628a5961 11 [] Mz eo=true:=by decide +kernel
abbrev ba1:=N au4
lemma Tj:V gh eo 11:=d7 (b7 ba1 (F (G an2))) (I (a8 (N (F ap0)) N8) (I (a5 4023 y6) (I (a5 4023 T5) (I uF (I uG (I (a8 (N (F ap0)) Bh) a3)))))) fF
abbrev ar0:=F al8
lemma uH:U c6 eo 14 eo:=i3 i0 i4 (O (H ar0)) Tj
lemma uI:V we ey 7:=Z (N (H ar0)) P1
lemma Tk:V lc ey 7:=Z (O (G ar0)) P1
lemma fG:a4 yl 204737056 562037069 gf ia 0x238a2 10 [] Na ey=true:=by decide +kernel
lemma Tl:V yl ey 10:=d7 (N (G (G m2))) (I uI (I Tk (I (a8 (N (G ar0)) i2) a3))) fG
lemma uJ:U c6 ey 14 ey:=i3 i0 i4 (O (E ar0)) Tl
lemma Tm:V zl ed 11:=Z (N (E ar0)) Do
lemma uK:U c6 ed 14 ed:=i3 i0 i4 (O (F ar0)) Tm
lemma uL:U c6 ff 14 ff:=i3 i0 i4 (N (F ar0)) Cj
abbrev as4:=G ak6
abbrev ba6:=O as4
lemma uM:U gk eo 12 []:=b9 (b7 ba6 (H (E an2))) (I Tj a3) (F (F p4))
lemma uN:U gk ff 12 [fr]:=b9 (b7 ba6 (G (E an2))) (I Cj a3) (H (H p5))
lemma uO:U gk ey 12 [fr,fs]:=b9 (b7 ba6 (E (E an2))) (I Tl a3) (G (H p5))
lemma uQ:U gk ed 12 [fr,fs,fu]:=b9 (b7 ba6 (F (E an2))) (I Tm a3) (E (H p5))
abbrev aj6:=E b8
abbrev au0:=H aj6
lemma Cv:d5 yk 10:=e0 (Z (O (H au0)) (c9 N0))
lemma Tn:V 1573254 du 4:=Z (N (H au0)) Qj
lemma uR:V ll du 9:=Z (O (G au0)) C9
lemma Cw:V yv dx 7:=Z (N (G au0)) N6
lemma uS:V tn ed 9:=d7 (E (G m2)) (I (a8 (N (F at5)) Cw) (I (a8 (O (H ap5)) M7) (I (a5 3575 B2) (I (a5 3575 T5) a3)))) (F (H p5))
lemma uT:V 48330365760 fo 9:=Z (O (E au0)) uS
lemma uU:U jk fo 10 []:=b9 (b7 (N as4) (H (F an2))) (I uT a3) (H (G p5))
lemma uV:U jk ey 10 [fq]:=b9 (b7 (N as4) (G (F an2))) (I Tk a3) (G (G p5))
lemma uW:V 10918505 eo 8:=Z (N (E au0)) T6
lemma uX:U jk eo 10 [fq,fu]:=b9 (b7 (N as4) (E (F an2))) (I uW a3) (E (G p5))
lemma uY:V 13962105664 du 7:=Z (O (F au0)) Tf
lemma Cx:d5 nz 5:=e0 (Z (N (F au0)) (c9 D4))
lemma fH:a4 jk xh vn fy gw 0x9239248a4 10 [fr,fq,fu] Nk du=true:=by decide +kernel
lemma uZ:U jk du 10 [fr,fq,fu]:=b9 (b7 (N as4) (F (F an2))) (I Bh (I uY (I (a5 4087 y4) (I (a5 4087 D5) (I Bz (I (a5 4087 Cx) a3)))))) fH
abbrev as0:=G aj6
lemma vA:U jk du 10 [fq,fu]:=c5 fr (O (H as0)) uX (c4 (N (H as0)) uZ)
lemma vB:U jk du 10 [fq]:=c5 fu (O (G as0)) uV (c4 (N (G aq6)) vA)
lemma vC:U jk du 10 []:=c5 fq (N (G as0)) uU (c4 bc9 vB)
lemma vD:V jk du 10:=g6 vC
lemma vE:V 49085156205 du 10:=Z (O (E as0)) vD
lemma vF:V kv eo 7:=Z (N (E as0)) Sg
abbrev am1:=G f1
lemma vG:U ir eo 9 []:=b9 (b7 bb0 (H (H am1))) (I vF a3) (F (G p5))
lemma fI:a4 ir rm rj gc 2080 2209 9 [fr] Nm ey=true:=by decide +kernel
lemma vH:U ir ey 9 [fr]:=b9 (b7 bb0 (G (H am1))) (I (a5 2039 I6) (I (a8 (N (G ar0)) s1) a3)) fI
lemma vI:U ir ed 9 [fr,fu]:=b9 (b7 bb0 (E (H am1))) (I (a5 3575 y4) (I (a8 (O (H ap5)) M7) a3)) (H (E p5))
lemma vJ:V jy ff 7:=Z (O (F as0)) P1
lemma vK:U ir ff 9 [fr,gb,fu]:=b9 (b7 bb0 (F (H am1))) (I vJ a3) (G (E p5))
set_option maxHeartbeats 0 in
lemma fJ:a4 ir rm rj gc ia 0x238a3 9 [fr,fs,gb,fu] Np du=true:=by decide +kernel
lemma vL:U ir du 9 [fr,fs,gb,fu]:=b9 (b7 bb0 (H (G am1))) (I (a5 4087 y4) (I M7 (I (a5 4087 y7) a3))) fJ
abbrev ao0:=E aj6
lemma vM:U ir du 9 [fr,gb,fu]:=c5 fs (N (F as0)) vK (c4 (O (H ao0)) vL)
lemma vN:U ir du 9 [fr,fu]:=c5 gb (N (H ao0)) vI (c4 (O (G ao0)) vM)
lemma vO:U ir du 9 [fr]:=c5 fu (O (G as0)) vH (c4 (O av8) vN)
lemma vQ:U ir du 9 []:=c5 fr (O (H as0)) vG (c4 bd3 vO)
lemma vR:V ir du 9:=g6 vQ
lemma vS:V sq du 9:=Z (N (G ao0)) vR
set_option maxHeartbeats 0 in
lemma fK:a4 gk jr jt fw jv 0x9a69a28629e48e5862 12 [fr,fs,gb,fu] Nq du=true:=by decide +kernel
lemma vT:U gk du 12 [fr,fs,gb,fu]:=b9 (b7 ba6 (G (G am1))) (I N8 (I (a5 4087 Cv) (I Bz (I Ca (I O8 (I Tn (I uR (I vE (I vS (I (a5 4087 Cx) (I (a5 4087 D5) (I (a5 4087 U7) a3)))))))))))) fK
lemma vU:U gk du 12 [fr,fs,fu]:=c5 gb (N (H ao0)) uQ (c4 (N (F ar8)) vT)
lemma vV:U gk du 12 [fr,fs]:=c5 fu (O (G as0)) uO (c4 (O ax1) vU)
lemma vW:U gk du 12 [fr]:=c5 fs (N (F as0)) uN (c4 (O az0) vV)
lemma vX:U gk du 12 []:=c5 fr (O (H as0)) uM (c4 bd3 vW)
lemma Cy:V gk du 12:=g6 vX
lemma vY:U c6 fo 14 fo:=i3 i0 i4 (O (E ao0)) (a8 (N (E ao0)) Cy)
lemma vZ:U c6 du 14 du:=P4 (b7 az9 (E (G am1))) (I Ca (I Bm (I Se (I (a5 4087 Co) (I N8 (I Cy a3)))))) (H W2)
lemma wA:U c6 eg 14 eg:=i3 i0 i4 (O (F ao0)) Ci
lemma To:V oc eb 6:=Z (N (F ao0)) V0
abbrev aq0:=F aj6
lemma Tp:V oc ea 6:=Z (O (H aq0)) To
lemma H9:V ol dw 4:=Z (N (H aq0)) B1
lemma I0:V oj dw 4:=Z (O (G aq0)) Bg
lemma wB:U gi ee 8 []:=b9 (b7 ba9 (F (G am1))) (I (a8 (N (G aq0)) H9) (I (a8 (N (G aq0)) I0) (I (a8 (O (E aq0)) N6) a3))) (E (E p5))
lemma Cz:d5 vw 4:=e0 (Z (N (E aq0)) (c9 N7))
lemma Tq:V mu eb 6:=d7 (O (F (G m2))) (I (a5 3967 Cz) a3) (F (E p5))
lemma fL:a4 gi ro rb gf ia 0x218e3 8 [fq] Nu ev=true:=by decide +kernel
abbrev ax3:=F aq0
lemma wC:U gi ev 8 [fq]:=b9 (b7 ba9 (H (E am1))) (I (a8 (O ax3) H9) (I (a8 (O ax3) I0) (I (a8 (N ax3) Tq) a3))) fL
set_option maxHeartbeats 0 in
lemma fM:a4 gi ro rb gf ia aa3 8 [fs,fq] Nv dw=true:=by decide +kernel
lemma wD:U gi dw 8 [fs,fq]:=b9 (b7 ba9 (G (E am1))) (I H9 (I I0 (I (a5 4063 A8) a3))) fM
abbrev ak7:=F b8
abbrev au5:=H ak7
abbrev az4:=H au5
lemma wE:U gi dw 8 [fq]:=c5 fs (O az4) wC (c4 (O av9) wD)
lemma wF:U gi dw 8 []:=c5 fq (N az4) wB (c4 bc9 wE)
lemma I1:V gi dw 8:=g6 wF
lemma Tr:d5 zn 6:=e0 (Z (O (G au5)) (c9 W9))
lemma fN:a4 jo aa7 zh gf 32 34 8 [] Nw dw=true:=by decide +kernel
lemma Ts:V jo dw 8:=d7 (b7 (N an9) (E (E am1))) (I (a5 4063 U5) a3) fN
lemma Da:V lq ea 8:=Z (N (G au5)) Ts
lemma V9:V sj dw 8:=Z (O (E au5)) Da
set_option maxHeartbeats 0 in
lemma fP:a4 mt ty 20417872341 io 32 33 8 [] Nx dr=true:=by decide +kernel
lemma Tt:V mt dr 8:=d7 (N (F (G m2))) (I V0 a3) fP
lemma Tu:V ko eb 8:=Z (N (E au5)) Tt
abbrev ax9:=F au5
lemma wG:V ko ea 8:=Z (O ax9) Tu
set_option maxHeartbeats 0 in
lemma fQ:a4 gn np mi fy gw 0x9238618e1 10 [] Ny fa=true:=by decide +kernel
abbrev ao4:=E ak6
abbrev ba2:=O ao4
abbrev bc3:=N ax9
lemma wH:U gn fa 10 []:=b9 (b7 ba2 (F (E am1))) (I (a8 bc4 I1) (I (a5 3999 Tr) (I (a8 bc4 V9) (I (a8 bc3 wG) (I (a8 bc3 Tp) (I (a5 3999 D4) a3)))))) fQ
abbrev as5:=G ak7
lemma Tv:V zf ee 8:=Z (O (H as5)) T6
lemma wI:V ze ee 9:=d7 (H (E m2)) (I Tv a3) (H (F p5))
lemma Tw:V zk ee 9:=Z (N (H as5)) wI
lemma wJ:U gn ee 10 [fr]:=b9 (b7 ba2 (H (F am1))) (I Tw a3) (G (F p5))
lemma Db:V mh dw 8:=Z (O (G as5)) Ts
set_option maxHeartbeats 0 in
lemma fR:a4 gn np mi fy gw 0x8e1863864 10 [fr,fq] Ob ev=true:=by decide +kernel
lemma wK:U gn ev 10 [fr,fq]:=b9 (b7 ba2 (G (F am1))) (I (a5 3935 U5) (I (a8 (O ax3) I1) (I (a5 3935 W9) (I (a8 (O ax3) Db) (I (a8 (N ax3) Tu) (I (a8 (N ax3) To) a3)))))) fR
lemma wL:U gn fk 10 [fr,fs,fq]:=b9 (b7 ba2 (E (F am1))) (I (a8 (N (G as5)) V1) a3) (E (F p5))
lemma Tx:V gh dt 10:=d7 (b7 ba1 (F (F am1))) (I H8 a3) (F (F p5))
lemma Ty:V gn dx 10:=Z (O (E as5)) Tx
lemma wM:U gn er 10 [fr,fs,fq,fu]:=k9 [fr,fs,fq,fu] (a8 (N (H ap3)) Ty)
lemma Tz:V zr dw 6:=Z (N (E as5)) Tq
set_option maxHeartbeats 0 in
lemma fS:a4 gn np mi fy pl 0x23961965861 10 [fr,fs,fq,gb,fu] Oe dw=true:=by decide +kernel
abbrev aj9:=E f1
lemma wN:U gn dw 10 [fr,fs,fq,gb,fu]:=b9 (b7 ba2 (H (H aj9))) (I I1 (I V9 (I H9 (I I0 (I Db (I (a5 4063 A8) (I Tz a3))))))) fS
lemma wO:U gn dw 10 [fr,fs,fq,fu]:=c5 gb (O (F as5)) wM (c4 (N (F as5)) wN)
abbrev ao5:=E ak7
lemma wP:U gn dw 10 [fr,fs,fq]:=c5 fu (O (H ao5)) wL (c4 (N (H ao5)) wO)
lemma wQ:U gn dw 10 [fr,fq]:=c5 fs (O az4) wK (c4 (O az3) wP)
lemma wR:U gn dw 10 [fr]:=c5 fq (N az4) wJ (c4 (N az3) wQ)
lemma wS:U gn dw 10 []:=c5 fr (O (E ao1)) wH (c4 bd3 wR)
lemma Dc:V gn dw 10:=g6 wS
lemma wT:U gh er 10 []:=b9 (b7 ba1 (G (H aj9))) (I Rt a3) (H (H p6))
set_option maxHeartbeats 0 in
lemma fT:a4 lq 4533256194 11828461581 gf ia 0x23921 9 [] Og ee=true:=by decide +kernel
lemma Ua:V lq ee 9:=d7 (O (G (E m2))) (I (a8 (O (E aq0)) N6) (I (a8 (O (E aq0)) Dl) (I (a5 3807 I5) a3))) fT
lemma wU:U gh ee 10 [gb]:=b9 (b7 ba1 (E (H aj9))) (I Ua a3) (G (H p6))
lemma W0:V gi ea 8:=Z (O (G ao5)) I1
lemma Dd:V og dw 8:=Z (N (G ao5)) Tt
lemma Ub:V oh dw 6:=Z (O (E ao5)) Sm
set_option maxHeartbeats 0 in
lemma fU:a4 gh ml lv fy il 0x248e1861 10 [fq,gb] Oi fa=true:=by decide +kernel
lemma wV:U gh fa 10 [fq,gb]:=b9 (b7 ba1 (F (H aj9))) (I (a8 bc3 W0) (I (a8 bc3 Da) (I (a8 bc4 Dd) (I (a8 bc4 Ub) (I (a5 3999 y6) a3))))) fU
lemma wW:V gn dv 10:=d7 (b7 ba2 (H (G aj9))) (I Bo (I Sa a3)) (E (H p6))
lemma Uc:V gh eb 10:=Z (N (E ao5)) wW
lemma wX:U gh ev 10 [fr,fq,gb]:=k9 [fr,fq,gb] (a8 (N ax3) Uc)
lemma W1:d5 lr 6:=e0 (Z (O (F ao5)) (c9 Dr))
set_option maxHeartbeats 0 in
lemma fV:a4 gh ml lv fy gw 0x923965861 10 [fr,fs,fq,gb] Ok dw=true:=by decide +kernel
lemma Ud:U gh dw 10 [fr,fs,fq,gb]:=b9 (b7 ba1 (G (G aj9))) (I Dd (I I1 (I H9 (I I0 (I (a5 4063 W1) (I (a5 4063 I5) a3)))))) fV
lemma wY:U gh dw 10 [fr,fq,gb]:=c5 fs (O az4) wX (c4 (N (F ao5)) Ud)
abbrev aq5:=F ak7
lemma wZ:U gh dw 10 [fq,gb]:=c5 fr (O (E ao1)) wV (c4 (O (H aq5)) wY)
lemma xA:U gh dw 10 [gb]:=c5 fq (N az4) wU (c4 (N (H aq5)) wZ)
lemma xB:U gh dw 10 []:=c5 gb (O (F as5)) wT (c4 (N (H at0)) xA)
lemma N9:V gh dw 10:=g6 xB
def Gd:List J:=[⟨47,0xffff00000000000fff,uz,0xffff00000000000e38,uy,va,ac2,0,ac2,0x1041041001041041001000⟩,⟨3008,ac5,uw,ac6,uv,ux,af6,0,af6,0x41040041041000000041041⟩,⟨0xbc0000,ya,uo,yc,um,uq,0x1041000040000000,0,0x1041000040000000,0x41041040000041001041041⟩,⟨0x2f000000,ve,uh,vf,ug,ui,ab9,0,ab9,0x40040001041041041⟩,⟨0x82080082,xm,ut,xn,ur,uu,ac0,0,ac0,0x40041001041041001041⟩,⟨0x104100104,ue,wg,uf,ud,wh,ac9,0,ac9,0x40041001041040041041040⟩,⟨0x208200208,vg,vc,vh,vb,vd,ac1,0,ac1,0x1000001041001001041040⟩,⟨0x820800820,ac7,uk,ac8,uj,ul,0x1041001001000,0,0x1041001001000,0x41041041040000040040041⟩]
set_option maxHeartbeats 0 in
lemma cR:Gd=j4 gk jr Ol fa:=by decide +kernel
abbrev dE:=y0 gk jr jt fw jw
abbrev Ay:=r5 fw jw ab8 12 [] gk Gd
abbrev G7:=Ay.flatMap (fun s=>p0 gk fw jw 11 (true,s))
abbrev G4:=G1 gk jr jt fw jw 11
set_option maxHeartbeats 0 in
lemma bT:(G7.take 3).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bU:((G7.drop 3).take 4).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bV:((G7.drop 7).take 4).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bW:((G7.drop 11).take 17).all (G4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bX:(G7.drop 28).all (G4)=true:=by decide +kernel
lemma cW:G7.all (G4)=true:=I9 bT (n7 bU (n7 bV (n7 bW bX)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:Ay.all (dE 12)=true:=P9 gk jr jt fw jw 9 Ay (by decide +kernel) cW
lemma xC:U gk fa 12 []:=Em cR (b7 ba6 (E (G aj9))) (I (a8 bc3 Tp) (I (a8 bc4 Dc) (I (a8 bc4 N9) (I (a8 bc4 V9) (I (a8 bc3 Da) (I (a5 3999 So) (I (a5 3999 W1) (I (a5 3999 y6) (I (a8 bc4 Ub) (I (a5 3999 Tr) (I (a8 bc4 V2) (I (a8 bc3 Bp) (I (a5 3999 D5) (I Sp (I (a5 3999 V3) (I (a5 3999 D4) a3)))))))))))))))) fW
lemma Ue:V gk ec 12:=Z (O (G aq5)) Cy
lemma xD:U gk ee 12 [fr]:=k9 [fr] (a8 (O (E aq0)) Ue)
lemma xE:V zo fe 11:=d7 (N (G (E m2))) (I Rz a3) (F (H p6))
lemma Uf:V zj ev 11:=Z (N (G aq5)) xE
lemma xF:U gk ev 12 [fr,fq]:=b9 (b7 ba6 (F (G aj9))) (I Uf a3) (H (G p6))
lemma Ug:V ke fk 11:=Z (O (E aq5)) Br
lemma xG:U gk fk 12 [fr,fs,fq]:=b9 (b7 ba6 (H (E aj9))) (I Ug a3) (G (G p6))
lemma Uh:V zm er 10:=Z (N (E aq5)) Ci
lemma xH:U gk er 12 [fr,fs,fq,fu]:=b9 (b7 ba6 (G (E aj9))) (I Uh a3) (E (G p6))
lemma Ui:d5 po 8:=e0 (Z (O (F aq5)) (c9 M9))
lemma xI:d5 sq 8:=e0 (Z (N (F aq5)) (c9 A9))
def Ge:List J:=[⟨47,0xffff00000000000fff,uz,0xffff00000000000e38,uy,va,xd,0,xd,0x40041040041041041000000040001041000⟩,⟨3008,ac5,uw,ac6,uv,ux,ww,0,ww,0x1001001041000000041041001041041041⟩,⟨0xbc0000,ya,uo,yc,um,uq,wz,0,wz,0x40040041040001041001001041040041041⟩,⟨0x2f000000,ve,uh,vf,ug,ui,wx,0,wx,0x1040040000040000040040041041041041⟩,⟨0x41040041,0x1fe000000000000001f800000,0x1148511492528aa006251312910908019822041,0x1fe0000000000000006000000,0x1148511492528abfe6251312910908006022041,0x1148511492528aa006251312910908000022041,wu,0,wu,0x40040040000041001000000041041040⟩,⟨0x82080082,xm,ut,xn,ur,uu,wv,0,wv,0x40041001041001040000041001041041⟩,⟨0x104100104,ue,wg,uf,ud,wh,ye,0,ye,0x41041001001041041041041041041001040⟩,⟨0x208200208,vg,vc,vh,vb,vd,xl,0,xl,0x41001041041001000000041041041041041⟩,⟨0x820800820,ac7,uk,ac8,uj,ul,yf,0,yf,0x41041001041040040041000041040040041⟩]
set_option maxHeartbeats 0 in
lemma cS:Ge=j4 gk jr Oq dw:=by decide +kernel
abbrev dF:=y0 gk jr jt fw jc
abbrev Az:=r5 fw jc wf 12 [fr,fs,fq,gb,fu] gk Ge
abbrev C4:=Az.flatMap (fun s=>p0 gk fw jc 11 (true,s))
abbrev C3:=G1 gk jr jt fw jc 11
set_option maxHeartbeats 0 in
lemma bY:(C4.take 1).all (C3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bZ:((C4.drop 1).take 3).all (C3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cA:((C4.drop 4).take 4).all (C3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cB:((C4.drop 8).take 9).all (C3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cC:((C4.drop 17).take 9).all (C3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cD:(C4.drop 26).all (C3)=true:=by decide +kernel
lemma cX:C4.all (C3)=true:=I9 bY (n7 bZ (n7 cA (n7 cB (n7 cC cD))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:Az.all (dF 12)=true:=P9 gk jr jt fw jc 9 Az (by decide +kernel) cX
lemma xJ:U gk dw 12 [fr,fs,fq,gb,fu]:=Em cS (b7 ba6 (E (E aj9))) (I Tz (I Dc (I N9 (I (a5 4063 U9) (I Dd (I V9 (I Db (I (a5 4063 Ui) (I H9 (I I0 (I (a5 4063 D4) (I (a5 4063 U5) (I (a5 4063 y6) (I (a5 4063 D5) (I (a5 4063 I5) (I (a5 4063 w7) (I V2 (I (a5 4063 V3) (I (a5 4063 W9) (I (a5 4063 W1) (I T7 (I (a5 4063 xI) (I (a5 4063 W3) (I (a5 4063 Cx) a3)))))))))))))))))))))))) fX
lemma xK:U gk dw 12 [fr,fs,fq,fu]:=c5 gb (O (F as5)) xH (c4 (N (F as5)) xJ)
lemma xL:U gk dw 12 [fr,fs,fq]:=c5 fu (O (H ao5)) xG (c4 (N (H ao5)) xK)
lemma xM:U gk dw 12 [fr,fq]:=c5 fs (O az4) xF (c4 (O az3) xL)
lemma xN:U gk dw 12 [fr]:=c5 fq (N az4) xD (c4 (N az3) xM)
lemma xO:U gk dw 12 []:=c5 fr (O (E ao1)) xC (c4 bd3 xN)
lemma Uj:V gk dw 12:=g6 xO
abbrev an3:=H f2
lemma xP:U c6 fa 14 fa:=i3 i0 i4 (O (H an3)) (a8 bc4 Uj)
lemma xQ:U c6 fk 14 fk:=i3 i0 i4 (O (N (H an3))) Ug
lemma xR:U c6 er 14 er:=i3 i0 i4 (N (N (H an3))) Uh
lemma xS:U c6 ev 14 ev:=i3 i0 i4 (H (G an3)) Uf
abbrev az6:=N ao4
lemma xT:U gv dv 11 []:=b9 (b7 az6 (F (E aj9))) (I Te a3) (F (G p6))
lemma Uk:V oa du 9:=Z (G (G an3)) Rc
set_option maxHeartbeats 0 in
lemma fY:a4 gp md ni gc ip 0x8e08a4 9 [] Ot du=true:=by decide +kernel
lemma Ul:V gp du 9:=d7 (b7 az8 (H (F aj9))) (I Tn (I O7 (I Bn (I (a5 4087 U7) a3)))) fY
lemma xU:U gv du 11 [4032]:=b9 (b7 az6 (G (F aj9))) (I Uk (I Ul a3)) (H (E p6))
lemma O0:d5 mr 8:=e0 (Z (E (G an3)) (c9 D3))
lemma xV:U gv eg 11 [4032,fz]:=b9 (b7 az6 (E (F aj9))) (I (a5 3039 O0) (I (a8 (N (E ar1)) N9) (I Cb a3))) (G (E p6))
lemma xW:U gv dw 11 [4032,fz,fv]:=b9 (b7 az6 (F (F aj9))) (I (a5 4063 O0) (I N9 a3)) (E (E p6))
lemma xX:U gv dw 11 [4032,fz]:=c5 fv (F (G an3)) xV (c4 (H (E an3)) xW)
lemma xY:V zy dt 10:=d7 (E (E m2)) (I H3 a3) (F (E p6))
lemma Um:V ad9 dt 7:=Z (G (E an3)) U8
lemma Un:V L5 dt 7:=Z (E (E an3)) Dm
lemma Uo:V vq dt 8:=d7 (O (F (E m2))) (I Tg a3) (H (F p6))
lemma xZ:U mq ek 10 []:=b9 (N (F (E m2))) (I Bk (I (a8 bb8 Ce) (I (a8 bb8 D9) (I (a8 bb8 Um) (I (a8 bb8 Un) (I (a8 bb8 Uo) a3)))))) (G (F p6))
set_option maxHeartbeats 0 in
lemma fZ:a4 mq aa6 sv ga gw 0x8628a48a2 10 [fv] Pa dt=true:=by decide +kernel
lemma yA:U mq dt 10 [fv]:=b9 (H (F m2)) (I Rx (I Ce (I D9 (I Um (I Un (I Uo a3)))))) fZ
lemma yB:U mq dt 10 []:=c5 fv (O (F au7)) xZ (c4 (O (G ap1)) yA)
lemma yC:V mq dt 10:=g6 yB
abbrev al0:=F f1
lemma yD:U gv dt 11 [4032,fz,gg]:=b9 (b7 az6 (H (H al0))) (I xY (I yC a3)) (E (F p6))
lemma yE:U gv dr 11 [4032,fz,fx,gg]:=b9 (b7 az6 (G (H al0))) (I Sj (I Sl a3)) (F (F p6))
lemma yF:V gh ea 10:=Z (F (E an3)) Dc
lemma yG:U gh ea 10 []:=k9 [] yF
lemma yH:U gn es 10 []:=b9 (b7 ba2 (E (H al0))) (I (a8 bd4 H8) (I (a8 (N (F at2)) V1) a3)) (H (H p7))
lemma yI:U gn dt 10 [fu]:=b9 (b7 ba2 (F (H al0))) (I H8 a3) (G (H p7))
lemma yJ:U gn dt 10 []:=c5 fu (O ay6) yH (c4 (O (E at3)) yI)
lemma yK:V gn dt 10:=g6 yJ
lemma Up:V gh ec 10:=Z (H (F an3)) yK
lemma yL:U gh ec 10 [fr]:=k9 [fr] Up
lemma yM:U gh eb 10 [fr,fq]:=k9 [fr,fq] Uc
lemma yN:V gh dx 10:=Z (G (F an3)) Up
lemma yO:U gh dx 10 [fr,fs,fq]:=k9 [fr,fs,fq] yN
lemma yP:U gh dt 10 [gg,fr,fs,fq,gb]:=k9 [gg,fr,fs,fq,gb] Tx
lemma yQ:V gh dv 10:=Z (E (F an3)) N9
lemma yR:U gh dv 10 [fx,gg,fr,fs,fq,gb]:=k9 [fx,gg,fr,fs,fq,gb] yQ
lemma yS:U gh dr 10 [4032,fx,gg,fr,fs,fq,gb]:=b9 (b7 ba1 (H (G al0))) (I Sn a3) (E (H p7))
lemma yT:U gh du 10 [63,4032,fx,gg,fr,fs,fq,gb]:=b9 (b7 ba1 (G (G al0))) (I N8 a3) (F (H p7))
lemma yU:d5 184550091 4:=e0 (Z (F (F an3)) (c9 Th))
lemma Uq:d5 ko 7:=x3 (O (G (F m2))) (I Bf (I A8 a3)) (H (G p7))
abbrev am2:=G f2
lemma Ur:d5 mt 7:=e0 (Z (O (H am2)) (c9 Uq))
lemma yV:d5 og 7:=e0 (Z (O (N (H am2))) (c9 Ur))
lemma yW:V gi eb 8:=Z (N (N (H am2))) W0
lemma yX:U gi eb 8 []:=k9 [] yW
lemma Us:V gi ec 9:=Z (H (G am2)) H8
lemma yY:U gi ec 8 [fs]:=k9 [fs] (Dw (by decide) (Us))
lemma yZ:U gi ea 8 [fs,fq]:=k9 [fs,fq] W0
lemma zA:U gi dw 8 [fr,fs,fq]:=k9 [fr,fs,fq] I1
lemma zB:U gi du 8 [gg,fr,fs,fq]:=k9 [gg,fr,fs,fq] (Dw (by decide) (N8))
lemma zC:U gi dt 8 [fz,gg,fr,fs,fq]:=k9 [fz,gg,fr,fs,fq] (Dw (by decide) (H8))
lemma zD:V gi dv 8:=Z (G (G am2)) W0
lemma zE:U gi dv 8 [fz,fx,gg,fr,fs,fq]:=k9 [fz,fx,gg,fr,fs,fq] zD
lemma zF:U gi dx 8 [4032,fz,fx,gg,fr,fs,fq]:=b9 (b7 ba9 (E (G al0))) (I (a5 3583 A8) (I (a5 3583 N7) (I Cw a3))) (G (G p7))
set_option maxHeartbeats 0 in
lemma gA:a4 gi ro rb gf ia aa3 8 [4032,fz,fx,gg,fr,fs,fq,gb] Pj a6=true:=by decide +kernel
lemma zG:U gi a6 8 [4032,fz,fx,gg,fr,fs,fq,gb]:=b9 (b7 ba9 (F (G al0))) (I (c9 A8) (I (c9 N7) (I (c9 Cz) a3))) gA
lemma zH:U gi a6 8 [4032,fz,fx,gg,fr,fs,fq]:=c5 gb (O (G ar6)) zF (c4 (E (G am2)) zG)
lemma zI:U gi a6 8 [fz,fx,gg,fr,fs,fq]:=c5 4032 bd2 zE (c4 (F (G am2)) zH)
lemma zJ:U gi a6 8 [fz,gg,fr,fs,fq]:=c5 fx bc0 zC (c4 (H (E am2)) zI)
lemma zK:U gi a6 8 [gg,fr,fs,fq]:=c5 fz bc7 zB (c4 (G (E am2)) zJ)
lemma zL:U gi a6 8 [fr,fs,fq]:=c5 gg (O (F as3)) zA (c4 (E (E am2)) zK)
lemma zM:U gi a6 8 [fs,fq]:=c5 fr (N (E ar6)) yZ (c4 (F (E am2)) zL)
lemma zN:U gi a6 8 [fs]:=c5 fq bc5 yY (c4 (N (F au3)) zM)
lemma zO:U gi a6 8 []:=c5 fs (N (G ao3)) yX (c4 (O aw3) zN)
lemma Ut:d5 gi 8:=e0 (g6 zO)
set_option maxHeartbeats 0 in
lemma gB:a4 gh ml lv fy ac4 ac3 10 [63,4032,fz,fx,gg,fr,fs,fq,gb] Pk a6=true:=by decide +kernel
lemma zP:U gh a6 10 [63,4032,fz,fx,gg,fr,fs,fq,gb]:=b9 (b7 ba1 (H (E al0))) (I (c9 B2) (I (c9 I4) (I (c9 Dr) (I (c9 Ti) (I (c9 A8) (I (c9 T5) (I (c9 y6) (I (c9 U7) (I (c9 I5) (I (c9 N7) (I (c9 yU) (I (c9 Cz) (I (c9 W1) (I (c9 yV) (I (c9 Ut) a3))))))))))))))) gB
lemma zQ:U gh a6 10 [63,4032,fx,gg,fr,fs,fq,gb]:=c5 fz bc7 yT (c4 (H (F am2)) zP)
lemma zR:U gh a6 10 [4032,fx,gg,fr,fs,fq,gb]:=c5 63 bc8 yS (c4 (G (F am2)) zQ)
lemma zS:U gh a6 10 [fx,gg,fr,fs,fq,gb]:=c5 4032 bd2 yR (c4 (E (F am2)) zR)
lemma zT:U gh a6 10 [gg,fr,fs,fq,gb]:=c5 fx bc0 yP (c4 (F (F am2)) zS)
abbrev ak0:=E f2
lemma zU:U gh a6 10 [fr,fs,fq,gb]:=c5 gg (O (F as3)) Ud (c4 (O (H ak0)) zT)
lemma zV:U gh a6 10 [fr,fs,fq]:=c5 gb (O (G ar6)) yO (c4 (O (N (H ak0))) zU)
lemma zW:U gh a6 10 [fr,fq]:=c5 fs (N (G ao3)) yM (c4 (O az3) zV)
lemma zX:U gh a6 10 [fr]:=c5 fq bc5 yL (c4 (N az3) zW)
lemma zY:U gh a6 10 []:=c5 fr (N (E ar6)) yG (c4 bd3 zX)
lemma De:d5 gh 10:=e0 (g6 zY)
lemma zZ:U gv dy 11 [63,4032,fz,fx,gg]:=b9 (b7 az6 (G (E al0))) (I (a5 3071 O0) (I (a5 3071 De) (I Qq a3))) (E (G p7))
lemma qa:U gv a6 11 [63,4032,fz,fx,gg,fv]:=b9 (b7 az6 (E (E al0))) (I (c9 O0) (I (c9 De) a3)) (F (G p7))
lemma qb:U gv a6 11 [63,4032,fz,fx,gg]:=c5 fv bb3 zZ (c4 (N (N (H ak0))) qa)
lemma qc:U gv a6 11 [4032,fz,fx,gg]:=c5 63 bc8 yE (c4 (H (G ak0)) qb)
lemma qd:U gv a6 11 [4032,fz,gg]:=c5 fx bc0 yD (c4 (G (G ak0)) qc)
lemma qe:U gv a6 11 [4032,fz]:=c5 gg (O (F as3)) xX (c4 (E (G ak0)) qd)
lemma qf:U gv a6 11 [4032]:=c5 fz bc7 xU (c4 (O ay0) qe)
lemma qg:U gv a6 11 []:=c5 4032 bd2 xT (c4 (N ay0) qf)
lemma Uu:d5 gv 11:=e0 (g6 qg)
lemma Uv:V vm dw 13:=d7 (N (G (F m2))) (I Uj a3) (H (E p7))
lemma qh:U c6 ee 14 ee:=P4 (b7 az9 (F (E al0))) (I Tw (I Sh (I (a5 3807 Uu) (I Tv (I Bl (I (a8 (N (G aq0)) Uv) a3)))))) (G W2)
lemma qi:U c6 dw 14 dw:=i3 i0 i4 (F (G ak0)) Uv
lemma qj:U c6 dy 14 dy:=i3 i0 i4 (H (E ak0)) M2
lemma qk:U c6 ea 14 ea:=i3 i0 i4 (G (E ak0)) Sr
lemma ql:V 783813550 dv 9:=Z (E (E ak0)) Sq
abbrev aq4:=F ak6
abbrev ba4:=O aq4
lemma qm:U it dv 10 []:=b9 (b7 ba4 (H (F al0))) (I (a5 4093 y5) (I ql a3)) (G (E p7))
lemma qn:V 16256958 du 9:=Z (F (E ak0)) Sf
lemma qo:U it du 10 [4032]:=b9 (b7 ba4 (G (F al0))) (I qn a3) (E (E p7))
lemma qp:V tf dt 8:=Z (H (F ak0)) O5
lemma qq:U it dt 10 [4032,fz]:=b9 (b7 ba4 (E (F al0))) (I O5 (I qp a3)) (F (E p7))
lemma qr:U it dr 10 [4032,fz,fx]:=b9 (b7 ba4 (F (F al0))) (I Cc (I (a5 4094 y5) a3)) (H (F p7))
lemma Uw:V ad0 dx 7:=Z (G (F ak0)) N6
lemma qs:V lh dx 8:=Z (E (F ak0)) Dk
lemma qt:U it dx 10 [63,4032,fz,fx]:=b9 (b7 ba4 (O (H t9))) (I (a5 3583 T8) (I V5 (I Uw (I qs a3)))) (G (F p7))
lemma qu:U it a6 10 [63,4032,fz,fx,gb]:=b9 (b7 ba4 (O (N (H t9)))) (I (c9 y5) (I (c9 B2) (I (c9 T8) a3))) (E (F p7))
lemma qv:U it a6 10 [63,4032,fz,fx]:=c5 gb (O (G ar6)) qt (c4 (F (F ak0)) qu)
lemma qw:U it a6 10 [4032,fz,fx]:=c5 63 bc8 qr (c4 (O (G ap6)) qv)
lemma qx:U it a6 10 [4032,fz]:=c5 fx bc0 qq (c4 (N (G ap6)) qw)
lemma qy:U it a6 10 [4032]:=c5 fz bc7 qo (c4 (O ay0) qx)
lemma qz:U it a6 10 []:=c5 4032 bd2 qm (c4 (N ay0) qy)
lemma Ux:d5 it 10:=e0 (g6 qz)
lemma q10:U c6 dz 14 dz:=P4 (b7 az9 (N (N (H t9)))) (I Bt (I (a5 2047 Cd) (I (a5 2047 Ux) (I (a5 2047 Cq) (I V1 (I (a5 2047 Cv) (I Bw (I U0 a3)))))))) (E W2)
abbrev al1:=F f2
lemma q11:V ks dx 9:=Z (H (H al1)) Cg
lemma Uy:V xk dx 10:=d7 (E (F m2)) (I W8 (I Cm (I (a5 3583 y4) (I Dg (I q11 a3))))) (F (F p7))
lemma q12:V 15711995 dx 10:=Z (G (H al1)) Uy
lemma q13:V ji du 10:=d7 (b7 (N aq4) (O (G t9))) (I Ul (I Uk a3)) (H C6)
lemma q14:U ji ed 10 []:=k9 [] (a8 (O (H ap5)) q13)
lemma q15:V ad1 dr 9:=d7 (O (F (F m2))) (I Cp a3) (O (G C6))
lemma q16:V oa dr 9:=Z (E (H al1)) q15
lemma q17:U ji fl 10 [fz]:=b9 (b7 (N aq4) (O (N (G t9)))) (I (a8 (N (G aq8)) q16) a3) (N (G C6))
lemma q18:V lc ej 6:=Z (F (H al1)) Sv
set_option maxHeartbeats 0 in
lemma gC:a4 nj 2461216 12718169 gf ia 0x22861 9 [] Qa ej=true:=by decide +kernel
lemma q19:V nj ej 9:=d7 (N (F (F m2))) (I (a8 (O (H at0)) Sd) (I (a8 bb2 U8) (I q18 a3))) gC
lemma q1a:V oa ef 9:=Z (H (G al1)) q19
lemma q1b:U ji ef 10 [63,fz]:=b9 (b7 (N aq4) (N (N (G t9)))) (I q1a a3) (O (E C6))
lemma q1c:V tn ej 9:=Z (G (G al1)) Ua
lemma q1d:U ji ej 10 [63,fz,fx]:=b9 (b7 (N aq4) (O (E t9))) (I q1c a3) (N (E C6))
set_option maxHeartbeats 0 in
lemma gD:a4 ji wn xr ga il 0x248a2922 10 [63,4032,fz,fx] Qd dx=true:=by decide +kernel
lemma q1e:U ji dx 10 [63,4032,fz,fx]:=b9 (b7 (N aq4) (O (N (E t9)))) (I Cw (I (a5 3583 T5) (I Td (I V5 (I (a5 3583 I4) a3))))) gD
lemma q1f:U ji dx 10 [63,fz,fx]:=c5 4032 (E (G al1)) q1d (c4 (F (G al1)) q1e)
lemma q1g:U ji dx 10 [63,fz]:=c5 fx (H (E al1)) q1b (c4 (G (E al1)) q1f)
lemma q1h:U ji dx 10 [fz]:=c5 63 (E (E al1)) q17 (c4 (F (E al1)) q1g)
lemma q1i:U ji dx 10 []:=c5 fz (H (F al1)) q14 (c4 (O (H av5)) q1h)
lemma q1j:V ji dx 10:=g6 q1i
abbrev Gf:=j4 c6 iw Qe dx
abbrev dG:=y0 c6 iw jq ft me
abbrev gJ:List h7:=[⟨0,Nat.sub 0x8e38e49a69638e4 (f7 Gf),Gf⟩]
set_option maxHeartbeats 0 in
lemma gE:gJ.all (dG 14)=true:=by decide +kernel
lemma q1k:U c6 dx 14 dx:=E6 (b7 az9 (N (N (E t9)))) (I (a5 3583 U9) (I (a5 3583 Cn) (I Ty (I Dk (I Uw (I W8 (I Sk (I Uy (I q12 (I q1j a3)))))))))) gE
lemma q1l:U c6 eb 14 eb:=i3 i0 i4 (G (F al1)) U3
lemma q1m:U c6 ec 14 ec:=P4 (b7 az9 (H (F t9))) (I Us (I Ck (I (a5 3839 N0) (I Ry (I Cg (I Cf (I Ss (I (a5 3839 w7) (I Ue a3))))))))) (F W2)
lemma q1n:d5 11274987 7:=e0 (Z (E (F al1)) (c9 T8))
lemma q1o:U ic ea 10 []:=b9 (b7 ba8 (G (F t9))) (I H4 a3) (O (F C6))
lemma q1p:U ic a6 10 [fr]:=b9 (b7 ba8 (E (F t9))) (I (c9 y5) a3) (N (F C6))
lemma q1q:U ic a6 10 []:=c5 fr (N (E ar6)) q1o (c4 bd3 q1p)
lemma q1r:d5 ic 10:=e0 (g6 q1q)
lemma q1s:d5 gn 10:=e0 (Z (F (F al1)) (c9 De))
def Aw:List J:=[⟨63,0x3fffffc0000000000000000000ffff,0x3800700070007003c0038007007001c0038007007800e001c00000008444008404108400210f0f,0x3fffffc0000000000000000000f0f0,0x3800700070007003c0038007007001c0038007007800e001ffffffc0844400840410840021f0f0,0x3800700070007003c0038007007001c0038007007800e001c00000008444008404108400210000,rv,0,rv,0x41000040041040041041041040041041041041040041⟩,⟨4032,0xffffffffffc000000000000000000003ffff0000,0xc00380038001800c001c001801800e001c00180000000000001c00c10008100808000839ce0010,0xffffffffffc000000000000000000003c6310000,0xc00380038001800c001c001801800e001c0018ffffffffffc01c00c10008100808000bc6310010,0xc00380038001800c001c001801800e001c00180000000000001c00c10008100808000800000010,tv,0,tv,0x1041001001000041000040041041041041041041001041⟩,⟨0x3f000,0xfffffffffff0000000000000000000000000003fffc00000000,0x7001c001c000e003000e000e006000000000000018007000e006003000000200010e77040001020,0xfffffffffff0000000000000000000000000003188c00000000,0x7001c001c000e003000e000e0060fffffffffff018007000e006003000000200013188c40001020,0x7001c001c000e003000e000e006000000000000018007000e006003000000200010000040001020,rz,0,rz,0x41041040001000001041041040000001000000041000⟩,⟨0xfc0000,0x3ffffffffff0000000000000000000000000000000000ffffc000000000000,0x38006000e0007000c00000000000003000e000e0060018007001800c0008004770e1000082002040,0x3ffffffffff000000000000000000000000000000000088f1c000000000000,0x38006000e0007000c03ffffffffff03000e000e0060018007001800c000800488f1d000082002040,0x38006000e0007000c00000000000003000e000e0060018007001800c000800400001000082002040,s6,0,s6,0x1000040000040001041040041001041040041041041001⟩,⟨0x3f000000,0x7ffffffffffffffc0000000000000000000000000000000000000007ffff00000000000000000,0xc00000000000000000030003000800c00300030008006001800200300031b1800100000100004000,0x7ffffffffffffffc0000000000000000000000000000000000000004e4e700000000000000000,0xc007ffffffffffffffc30003000800c0030003000800600180020030004e4e700100000100004000,0xc00000000000000000030003000800c0030003000800600180020030000000000100000100004000,s8,0,s8,0x1000041001041041041001000041041041041040040040⟩,⟨0xfc0000000,0xfff800000000000000000000000000000000000000000000000000003f8000000000000000000000,0x7800f000f800f003c007c00f00f003c007c00f007801e003c03c03e4202080202080204108080,0xfff80000000000000000000000000000000000000000000000000000018000000000000000000000,0xffff800f000f800f003c007c00f00f003c007c00f007801e003c03c001c202080202080204108080,0x7800f000f800f003c007c00f00f003c007c00f007801e003c03c0004202080202080204108080,s5,0,s5,0x1000000041001041040001000041040001000001000040⟩,⟨0x41041041,0xfff0000000000000000000000000000000000003fc000000000000,0x41488491049082911445248529000142450485091888a1228246245142109080031c211008420101,0xfff0000000000000000000000000000000000000e0000000000000,0x41488491049082911445248529fff142450485091888a122824624514210908000e0211008420101,0x41488491049082911445248529000142450485091888a12282462451421090800000211008420101,s7,0,s7,0x1000040000040041001040041001041040040040001001⟩,⟨0x82082082,0xfffc00000000000000000000000000000000003ffc00003f000000000000000ff,0xa8129022901150000084808501282140828083023010a041408c8000400027110204220108400f0,0xfffc00000000000000000000000000000000003ffc0000180000000000000000f,0xa8129022901150fffc84808501282140828083023010a041408cbffc4000181102042201084000f,0xa8129022901150000084808501282140828083023010a041408c800040000011020422010840000,s9,0,s9,0x1001041000041041041041040041040041041041040001⟩,⟨0x104104104,0xfff80000000ffff00000007fff00000000007fff00000000000000003f803c007c00007c00000000,0x22002200000088011000001100880110000001000400080100081800c000c00000c21080202,0xfff80000000ffff00000007fff00000000007fff00000000000000003e0030007000007000000000,0xfff80220022ffff00880117fff01100880117fff0010004000801000be0030007000007021080202,0x220022000000880110000011008801100000010004000801000800000000000000021080202,rx,0,rx,0x41001041001041041041001041041001041041001040⟩,⟨0x208208208,0xffff00000003fff80000000003fff80000000001fffc000000003c00f80000f80001f0000,0x120040000200220100001002202401000010024022008000100080080240088000088000110404,0xffff00000003fff80000000003fff80000000001fffc000000001800700000700000e0000,0x12004ffff20022013fff90022024013fff90024022009fffd000800801800700000700000e0404,0x120040000200220100001002202401000010024022008000100080080000000000000000000404,s4,0,s4,0x1000000001040001040000001001041041041001040001⟩,⟨0x410410410,0x7fff0000000000000000000000fffc00000000007ffe000000000007c00000003f00007e00000,0x10200004404420444210022004404000104220448440000821210104104c00022043100006200808,0x7fff0000000000000000000000fffc00000000007ffe000000000003000000000e00001c00000,0x1027fff4404420444210022004404fffd04220448447ffe821210104103000022040e00001c00808,0x10200004404420444210022004404000104220448440000821210104100000022040000000000808,ry,0,ry,0x41040040001040000041041040041040001041041040⟩,⟨gw,0xfff80000003ffc000000000000000003f800ff00,0xa404500890084808a0228042808c08a022804280000454114800022a2021210440808443c000f000,0xfff80000003ffc00000000000000000038000f00,0xa404500890084808a0228042808c08a022804280fffc5411483ffe2a202121044080844038000f00,0xa404500890084808a0228042808c08a022804280000454114800022a202121044080844000000000,ta,0,ta,0x1040001041000000041001041041001041041040041041⟩]
set_option maxHeartbeats 0 in
lemma cT:Aw=j4 c6 iw Qi (B 4095):=by decide +kernel
abbrev dH:=y0 c6 iw jq ft gu
abbrev Ba:List h7:=[⟨0,Nat.sub ru (f7 Aw),Aw⟩]
abbrev p3:=Ba.flatMap (fun s=>p0 c6 ft gu 13 (true,s))
abbrev r7:=G1 c6 iw jq ft gu 13
abbrev Ap:=G1 c6 iw jq ft gu 12
set_option maxHeartbeats 0 in
lemma cE:(p3.take 1).all (r7)=true:=by decide +kernel
abbrev Aj:=((p3.drop 1).take 1).flatMap (p0 c6 ft gu 12)
set_option maxHeartbeats 0 in
lemma Zx:(Aj.take 20).all (Ap)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zy:(Aj.drop 20).all (Ap)=true:=by decide +kernel
lemma aL:Aj.all (Ap)=true:=I9 Zx Zy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:((p3.drop 1).take 1).all (r7)=true:=X6 c6 iw jq ft gu 10 ((p3.drop 1).take 1) (by decide +kernel) aL
set_option maxHeartbeats 0 in
lemma cG:((p3.drop 2).take 2).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cH:((p3.drop 4).take 3).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cI:((p3.drop 7).take 1).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cJ:((p3.drop 8).take 3).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cK:((p3.drop 11).take 2).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cL:((p3.drop 13).take 2).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cM:((p3.drop 15).take 9).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cN:((p3.drop 24).take 6).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bH:((p3.drop 30).take 1).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bI:((p3.drop 31).take 5).all (r7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bJ:(p3.drop 36).all (r7)=true:=by decide +kernel
lemma cY:p3.all (r7)=true:=I9 cE (n7 cF (n7 cG (n7 cH (n7 cI (n7 cJ (n7 cK (n7 cL (n7 cM (n7 cN (n7 bH (n7 bI bJ)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:Ba.all (dH 14)=true:=P9 c6 iw jq ft gu 11 Ba (by decide +kernel) cY
lemma q1t:U c6 (B 4095) 14 (B 4095):=Wv cT (b7 az9 (F (F t9))) (I (a5 4095 q1n) (I (a5 4095 T9) (I (a5 4095 y3) (I (a5 4095 Sy) (I (a5 4095 O0) (I (a5 4095 q1r) (I (a5 4095 Ux) (I (a5 4095 Cv) (I (a5 4095 Cd) (I (a5 4095 Cq) (I (a5 4095 Co) (I (a5 4095 Uu) (I (a5 4095 q1s) (I (a5 4095 N0) (I (a5 4095 Cn) (I (a5 4095 I8) (I (a5 4095 M9) (I (a5 4095 D3) (I (a5 4095 A9) (I (a5 4095 Ui) (I (a5 4095 Ut) (I (a5 4095 Ur) (I (a5 4095 U1) (I (a5 4095 I4) (I (a5 4095 W3) (I (a5 4095 u0) (I (a5 4095 B0) (I (a5 4095 r9) (I (a5 4095 D8) (I (a5 4095 W4) (I (a5 4095 Uq) a3))))))))))))))))))))))))))))))) gF
abbrev aR:List ℕ:=[3070,4030,2046,3582,3966,3838,4094,3055,4015,2031,3567,3951,3823,4079,3069,4029,2045,3581,3965,3837,4093,3067,4027,2043,3579,3963,3835,4091,3063,4023,2039,3575,3959,3831,4087,3039,3999,2015,3551,3935,3807,4063,3071,4031,2047,3583,3967,3839,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aV:d0 c6 g4 jq ft 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:(r5 ft 0 0 14 [] c6 (j4 c6 g4 [] a6)).all (fun s=>aR.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zo:d5 c6 14:=Zm aV i0 Zk (I iK (I jD (I jI (I jV (I kC (I kD (I mM (I nO (I nP (I nQ (I nR (I nS (I nT (I nV (I nW (I nZ (I oA (I oB (I oC (I oE (I qZ (I rA (I rX (I rY (I sA (I sB (I sN (I uB (I uC (I uH (I uJ (I uK (I uL (I vY (I vZ (I wA (I xP (I xQ (I xR (I xS (I qh (I qi (I qj (I qk (I q10 (I q1k (I q1l (I q1m (I q1t a3)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Aq g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4801809954:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c6 (Df c6) (g5 x9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aX i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 x9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 x9 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zs Fw (Nat.le_of_not_lt h))
 have hfin:g5 (L2 C.gates x9) C.output=g4:=by
  rw [← aW,g5,aB,List.map_map]
  congr 1;unfold x9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K1 (nu2:=1) (aC C.gates hF J4.1 J4.2.1 12 x9 (Df c6) Fw bO hinv C.output hfin) hs (by rw [Wu];exact hN)
 rw [← J4.2.2] at hb
 exact Zo hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cU (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4801809954:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124756__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def As:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,9]⟩,⟨.or,[1,7]⟩,⟨.or,[0,9]⟩,⟨.or,[2,13]⟩,⟨.or,[4,11]⟩,⟨.or,[10,14]⟩,⟨.and,[3,12]⟩,⟨.and,[15,17]⟩,⟨.or,[18,19]⟩,⟨.or,[13,17]⟩,⟨.and,[16,21]⟩,⟨.not,[21]⟩,⟨.or,[20,22]⟩,⟨.and,[8,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem cQ:PEqualNP.MetaComplexity.FanInTwo As:=by
 intro g hg
 simp only [As,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124756__k15_aux
open PEqualNP.Outside.V_meta_124756__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124756__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4801809954 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4801809954 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨As, cQ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cU C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
