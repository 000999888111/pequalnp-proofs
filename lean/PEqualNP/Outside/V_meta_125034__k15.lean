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
namespace PEqualNP.Outside.V_meta_125034__k15_aux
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
def k9:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k9 k (nu - 1) (insert z av))
def n0:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n0 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n0 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n0 u (un - 1) (insert z d) av)
def Fb (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q5 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fb bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q5 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q5 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma B9 {k d nu2:ℕ} {av:ad α} (h:k9 bop uop goal k d av) (f:d<=nu2) :
  k9 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma N7 {k n d nu2:ℕ} {av:ad α} (h:k9 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k9 bop uop goal n nu2 av:=by
 have h1:k9 bop uop goal k nu2 av:=B9 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D6 {k nu:ℕ} {av1 av2:ad α} (h:k9 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma U5 {u un:ℕ} {d av1 av2:ad α}
  (h:n0 bop uop u un d av1) (f:av2 ⊆ av1):n0 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ec {u un m mn:ℕ} {d av:ad α}
  (hr:n0 bop uop u un d av) (hb:k9 bop uop goal m mn av) :
  k9 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B9 (D6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Dn {u un:ℕ} {d av:ad α} (h:n0 bop uop u un d av) :
 n0 bop uop (u+1) un d av:=inl h
lemma Dq {u un:ℕ} {d av:ad α} (h:n0 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n0 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dr {u un:ℕ} {d av:ad α} (h:n0 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n0 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Dl {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n0 bop uop u un h s) (hs:q5 bop uop isU s z s') :
  n0 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using U5 (Dq hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using U5 (Dr hr ha hz) (ce z e)
lemma Dm {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ea {k nu:ℕ} {av:ad α} (h:k9 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Dm i (by omega)⟩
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
lemma Dh {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D6 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D6 hb f⟩)
lemma o7 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Tq (D:α->Prop) (hd:D goal)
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
lemma Tr (D:α->Prop) (hd:D goal)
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
lemma V1 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o7 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o7 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def G8 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fb bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n5:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G8 bop uop false ls s z s'/\n5 nu z zs s') \/
   (0 < nu/\G8 bop uop true ls s z s'/\n5 (nu - 1) z zs s')
variable {bop uop goal}
lemma o4 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n5 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Tw {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n5 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n5 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o7 (o4 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o7 (o4 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Ux {k j:ac} {s0 s1 g7:ad ℕ} {z1 z2:ℕ}
  (h1:q5 bop uop k s0 z1 s1) (h2:q5 bop uop j s1 z2 g7)
  (v:¬ G8 bop uop j z1 s1 z2 g7) :
  (∃ s' ⊆ s0,q5 bop uop k s' z1 g7) \/
  (z2 < z1/\∃ sm,q5 bop uop j s0 z2 sm/\q5 bop uop k sm z1 g7):=by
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
def E4:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E4 xs ys)
 | _,_=>False
lemma Tv (d:W ℕ) {xs ys:W ℕ} (h:E4 xs ys) :
  E4 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Vj:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E4 ys xs:=by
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
def r6 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q5 bop uop false s0 z sm/\r6 bop uop un zs sm s) \/
   (0 < un/\q5 bop uop true s0 z sm/\r6 bop uop (un - 1) zs sm s)
lemma Uh {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g7:ad ℕ}
  (h1:r6 bop uop u1 p s0 s1) (h2:r6 bop uop u2 q s1 g7) :
  r6 bop uop (u1+u2) (p++q) s0 g7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Uy {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g7:ad ℕ} {z:ℕ}
  (h1:r6 bop uop un p s0 s1) (h2:q5 bop uop isU s1 z g7) :
  r6 bop uop (un+isU.toNat) (p++[z]) s0 g7:=by
 apply Uh h1
 cases isU with
 | false=>exact ⟨g7,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g7,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Ti {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r6 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Ts {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r6 bop uop un p s0 s) :
  n0 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g7:ad ℕ),
   n0 bop uop u un0 e s1->r6 bop uop un1 p s1 g7 ->
   n0 bop uop (u+p.length) (un0+un1) e g7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g7 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g7 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Dl hr i;have d:=ih (u+1) un0 un1 sm g7 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Dl hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g7 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Tl:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r6 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r6 bop uop d L f e/\q5 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Uf {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ E4 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r6 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n5 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q5 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    G8 bop uop n (l.getLastD 0) s z2 d /\
    n5 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:G8 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Tl prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Ux zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:n0 bop uop prev_rev.reverse.length zf ze s' :=
        U5 (Ts hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k9 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Dh w
       have zi:k9 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B9 (Ec zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ea zi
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
        Dm (Ti u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E4 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Tv prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r6 bop uop (h+n.toNat) (l++[z2]) s0 d:=Uy x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Vb {k nu:ℕ} {g:ad ℕ} (h:k9 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n5 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ea h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Vj t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Uf hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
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
lemma o3 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ya L f c h1 h2
lemma g0 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Yk L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Yc {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma M2 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ew {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i3 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def b8 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma O4 (x l:ℕ):b8 x l=(x/32^l) % 32:=by
 unfold b8;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p5 (x:ℕ):b8 x 0=x % 32:=by rw[O4];simp
lemma p4 (x l:ℕ):b8 x (l+1)=b8 (x/32) l:=by
 rw[O4,O4,Nat.div_div_eq_div_mul,cn,co]
lemma u4 (x y l:ℕ):b8 (x&&&y) l=b8 x l&&&b8 y l:=by
 unfold b8;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p6 (x y l:ℕ):b8 (x|||y) l=b8 x l|||b8 y l:=by
 unfold b8;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma U8:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b8 x l+b8 y l < 32) ->
  x+y < 32^L/\∀ l < L,b8 (x+y) l=b8 x l+b8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[p5] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b8 (x/32) l+b8 (y/32) l < 32:=fun l hl=>by
   simpa[p4] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p5,p5,p5,g]
    | succ l=>rw[p4,p4,p4,h];exact f l (dc hl)
lemma m1:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b8 y l<=b8 x l) ->
  x - y < 32^L/\∀ l < L,b8 (x - y) l=b8 x l - b8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[p5] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,b8 (y/32) l<=b8 (x/32) l:=fun l hl=>by
   simpa[p4] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,b8 b l<=b8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[p5] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[p4] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p5,p5,p5,f]
  | succ l=>rw[p4,p4,p4,i];exact e l (dc hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f6 L
def l5 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*l5 K rest
lemma t9:∀ (L x:ℕ),x < 32^L ->
  (x&&&f6 L=f6 L<->∀ l < L,16<=b8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f6]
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
  rw[e];unfold f6;have hm:(16+32*f6 L) % 32=16:=by omega
  have hd:(16+32*f6 L)/32=f6 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p5];exact h0
    | succ l=>rw[p4];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p5] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[p4] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma M4 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  l5 K d < 32^d.length /\
  ∀ l < d.length,b8 (l5 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold l5;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p5];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[p4];have g:((16+K - p.2)+32*l5 K e)/32=l5 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t8 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Y5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma O8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Vp {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Uo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Va {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Vq {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Vv {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r9 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n6:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n6 n
lemma V8 (L:ℕ):n6 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n6;rw[cn,co];omega
lemma G1 (L l:ℕ) (hl:l < L):b8 (n6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n6
  cases l with
  | zero=>rw[p5];omega
  | succ l =>
   rw[p4];have d:(1+32*n6 L)/32=n6 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Tk (L:ℕ):f6 L=16*n6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f6 n6;rw[ih];omega
lemma Us (L:ℕ):shiftRight (f6 L) 4=n6 L:=by
 change (f6 L)>>>4=n6 L;rw[Nat.shiftRight_eq_div_pow,Tk];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H4 (x y l:ℕ):b8 (x^^^y) l=b8 x l^^^b8 y l:=by
 unfold b8;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Ej {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dw:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b8 x l=b8 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[p5] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[p4] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Vw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Wt {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma W1 (a b:ℕ):a<=a|||b:=by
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
lemma V7 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact W1 (a&&&b) a
lemma Dx (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact V7 b a
end BitPacked
section MaskOps
def e6 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k5 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Et (M a b:ℕ):e6 M a b=e6 M b a:=by
 simp[e6,bo,bl,Finset.pair_comm]
lemma r5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma s7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G9 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ds {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k5 M' av (a&&&M')) (hb:k5 M' av (b&&&M'))
  (hz:z ∈ e6 M a b) :
  k5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e6 M' a' b'):=by
 simp only[e6,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r5];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[s7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y8 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y8 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Dt {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k5 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  k5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[G9 d];rcases ha with ha0 | ha1 | e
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
lemma Df {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e6 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,k5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k9 (e6 M') (g2 M') (f&&&M') m nu av:=by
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[u0] at j l ⊢;simp only[e6,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[s7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:k5 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u0 M' a).mp j with h0 | h1
         . simp only[e6,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r5,h0];left;simp
           . rw[s7,h0,Nat.zero_or];exact p
         . simp only[e6,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r5,h1,bo,bn,cm];exact p
           . rw[s7,h1,bl,y8 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' b).mp l with h0 | h1
         . simp only[e6,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r5,h0];left;simp
           . rw[s7,h0,cs];exact k
         . simp only[e6,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r5,h1,bn,cm];exact k
           . rw[s7,h1,y8 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ds av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u0,u0,G9 z2];constructor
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
    . have i:k5 M' av (z&&&M'):=by
       rcases (u0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
    . rcases Dt z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w4:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w4 l
lemma X2 (l:W ac) (i:ℕ):(w4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w4]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w4,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w4];cases b
   . simp
   . simp;omega
lemma P6 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma eG (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w4 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[P6,ih,bL,w4];cases w.testBit pq.1<;>simp
lemma eF (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=w4 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[P6,ih,bL,w4];cases w.testBit pq.2<;>simp
lemma Eh {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma s6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[eG,X2,Eh]
lemma s5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[eF,X2,Eh]
lemma Zn (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,s6,s6,s6];split_ifs<;>simp
lemma aH (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,s6,s6,s6];split_ifs<;>simp
lemma Yq (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,s5,s5,s5];split_ifs<;>simp
lemma Zt (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,s5,s5,s5];split_ifs<;>simp
lemma Zo {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,s6,s6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Yr {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,s5,s5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Y0 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t4 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Y0 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Y0 (p,q)).map fun q=>(p,q))
lemma V6 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t4 M d cells<->pq ∈ H6 M d cells:=by
 simp only[t4,H6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Y0 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma W7 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t4 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[V6] at e;simp only[H6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure F where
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
structure h9 where
 ls:ℕ
 pz:ℕ
 ws:W F
 deriving DecidableEq
inductive o2 where
 | nil:o2
 | cons:F->ℕ->o2->o2
inductive e4 where
 | nil:e4
 | cons:F->ℕ->ℕ->e4->e4
inductive d5 where
 | nil:d5
 | cons:F->ac->ℕ->d5->d5
section FastEval
def i0 (n:ℕ) (f:ℕ->ac):ac:=f n
def L4 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f1 (n:ℕ) (f:ℕ->ac):i0 n f=f n:=rfl
lemma Z5 {α:Type} (n:ℕ) (f:ℕ->α):L4 n f=f n:=rfl
lemma e7 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma z9 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f8 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f9 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i4 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A4 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Zp (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=true:=by
 unfold i4;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Yf (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A4 ls a s=true:=by
 unfold A4;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o8 (ls a b s:ℕ):i4 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i4;simp only[g3]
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
def e5 (d:ac) (w:F):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W F):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e5 d w) ih) ws
lemma z6 (d:ac):c8 d []=0:=rfl
lemma o5 (d:ac) (w:F) (ws:W F):c8 d (w::ws)=(e5 d w)|||c8 d ws:=rfl
lemma y9 (d:ac) (l1 l2:W F):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z6]
 | cons x xs ih=>simp[o5,ih,bk]
lemma W4 (d:ac) (l:W F):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,y9,ih,o5,o5,z6,cs,bl]
lemma m2 (d:ac) (ws:W F) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e5 d w).testBit r):=by
 induction ws with
 | nil=>simp[z6]
 | cons w ws ih=>simp[o5,ih]
def a7 (ws:W F):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a9 (ws:W F):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E6 (d:ac):W F->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g7::_=>lor (e5 d w2) g7::e
  | _,[]=>[0]
lemma Xm (d:ac):∀ ws:W F,
  E6 d ws=match ws with | []=>[] | _::tl=>c8 d tl::E6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E6
   simp only[ih];rfl
lemma m5 (ws:W F):a7 ws=c8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (c8 false ws);rw[ih]
lemma j8 (ws:W F):a9 ws=c8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a9 ws)=lor w.s1 (c8 true ws);rw[ih]
def q8:W F->o2
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (q8 tl)
def f2:W F->e4
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (a7 tl) (f2 tl)
def E3 (l:o2):W F:=o2.rec (motive:=fun _=>W F) [] (fun w _ _ ih=>w::ih) l
def l9 (l:e4):W F:=e4.rec (motive:=fun _=>W F) [] (fun w _ _ _ ih=>w::ih) l
lemma V5 (ws:W F):E3 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E3 (q8 tl)=w::tl;rw[ih]
lemma j4 (ws:W F):l9 (f2 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l9 (f2 tl)=w::tl;rw[ih]
def Z4 (ws:W F) (k:ℕ->e4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma P2 (ws:W F) (k:ℕ->e4->ac) :
  Z4 ws k=k (a7 ws) (f2 ws):=by
 have go:∀ (l:W F) (k2:ℕ->ℕ->e4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a7 l) (a9 l) (f2 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f3 (ck:F->ac):W F->d5
 | []=>.nil
 | w::tl=>.cons w (ck w) (a9 tl) (f3 ck tl)
def l4 (l:d5):W F:=d5.rec (motive:=fun _=>W F) [] (fun w _ _ _ ih=>w::ih) l
lemma m6 (ck:F->ac) (ws:W F):l4 (f3 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l4 (f3 ck tl)=w::tl;rw[ih]
def Z1 (pz h:ℕ) (ws:W F) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma O5 (pz d:ℕ) (ws:W F) (k:ℕ->d5->ac) :
  Z1 pz d ws k=k (a7 ws) (f3 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W F) (k2:ℕ->ℕ->d5->ac),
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
    l k2=k2 (a7 l) (a9 l) (f3 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f3]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def X9 (ws:W F) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Ek (ws:W F) (k:ℕ->d5->ac) :
  X9 ws k=k (a7 ws) (f3 (fun _=>false) ws):=by
 have go:∀ (l:W F) (k2:ℕ->ℕ->d5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (a7 l) (a9 l) (f3 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def P5 (ws:W F) (k:ℕ->o2->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->o2->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P1 (ws:W F):∀ k,P5 ws k=k (a7 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change P5 tl _=_;rw[ih];rfl
def f4:W F->ℕ
 | []=>0
 | w::tl=>w.s1|||f4 tl
def d9:W F->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f4 tl)|||d9 tl
lemma H3 (l1 l2:W F):f4 (l1++l2)=f4 l1|||f4 l2:=by
 induction l1 with
 | nil=>simp[f4]
 | cons w tl ih=>simp[f4,ih,bk]
lemma N9 (l1 l2:W F):d9 (l1++l2)=(f4 l1&&&f4 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f4,d9]
 | cons w tl ih =>
  simp only[ci,d9,f4,H3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f4 tl).testBit r<;>cases (f4 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma N4 (l:W F):f4 l.reverse=f4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H3,ih];simp[f4,bl]
lemma W9 (l:W F):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,N9,N4,ih];simp only[f4,d9,cs,Nat.and_zero];rw[bo,bl]
lemma X0 (ws:W F) (r:ℕ) :
  (f4 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f4]
 | cons w tl ih=>simp[f4,ih]
lemma G2 (ws:W F) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw[X0,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw[X0,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t0 (ws:W F) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u5 (ws:W F):∀ s d k,
  t0 ws s d k=k (s|||f4 ws) (d|||(s&&&f4 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t0,f4,d9]
 | cons w tl ih =>
  intro s d k;change t0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f4,i7,bk]
  . simp only[f4,d9,i7,i3];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f4 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Eu (ws:e4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Vy (ws:e4):∀ s d k,Eu ws s d k=t0 (l9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m7 (d:ℕ) (w:F):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w8 (d:ℕ) (w:F):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n8 (d:ℕ):W F->ℕ
 | []=>0
 | w::tl=>w8 d w|||n8 d tl
lemma N1 (d:ℕ) (l1 l2:W F) :
  n8 d (l1++l2)=n8 d l1|||n8 d l2:=by
 induction l1 with
 | nil=>simp[n8]
 | cons w tl ih=>simp[n8,ih,bk]
lemma V4 (d:ℕ) (l:W F):n8 d l.reverse=n8 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,N1,ih];simp[n8,bl]
lemma Ve (d:ℕ) (ws:W F) (r:ℕ) :
  (n8 d ws).testBit r=ws.any (fun w=>(w8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n8]
 | cons w tl ih=>simp[n8,ih]
def o6 (d:ℕ) (ws:W F) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma N8 (d:ℕ) (ws:W F):∀ e k,
  o6 d ws e k=(ws.all (m7 d)&&k (e|||n8 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o6,n8]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o6 d tl (lor e w.a0) k) (o6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m7,w8,n8,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def H9 (d:ℕ) (ws:e4) (e:ℕ) (k:ℕ->ac):ac:=e4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Vx (d:ℕ) (ws:e4):∀ e k,H9 d ws e k=o6 d (l9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (H9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (H9 d tl (lor e w.a0) k) (H9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l6 (f:ℕ) (ws:W F):ac:=t0 ws 0 0 fun _ d=>let e:=xor f d;o6 e ws 0 fun g=>beq g f
lemma H2 (d:ℕ) (ws:W F) :
  l6 d ws=(ws.all (m7 (d^^^d9 ws))&&beq (n8 (d^^^d9 ws) ws) d):=by
 unfold l6;rw[u5,N8];simp
def V9 (k h g f:ℕ) (i j:W F) (e:e4):ac :=
 t0 i g 0 fun s1 d1 =>
 t0 j s1 d1 fun g7 d2 =>
 Eu e g7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o6 d i l fun c1 =>
    o6 d j c1 fun c2 =>
    H9 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e0 (e f d:W F):W F:=e.reverse++(f.reverse++d)
lemma M3 (g:ℕ) (nw:F) (e f:W F) (d:e4) :
  V9 g nw.s0 nw.s1 nw.a0 e f d =
   l6 g (nw::e0 e f (l9 d)):=by
 unfold V9;rw[u5,u5,Vy,u5,H2]
 have i :
   ((((0|||(nw.s1&&&f4 e)|||d9 e) |||
    ((nw.s1|||f4 e)&&&f4 f)|||d9 f) |||
    (((nw.s1|||f4 e)|||f4 f)&&&f4 (l9 d))|||d9 (l9 d))) =
   d9 (nw::e0 e f (l9 d)):=by
  simp only[e0,d9,N9,H3,W9,N4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f4 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f4 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f4 (l9 d)).testBit r<;>cases (d9 (l9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e0 e f (l9 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e0 e f (l9 d))
 simp only[g3,Vx,N8,e0,all_cons,all_append,all_reverse,
  m7,w8,n8,N1,V4,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def X3 (ws:d5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Eg (ws:d5):∀ s d k,X3 ws s d k=t0 (l4 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z5 (d:ℕ) (ws:d5) (e:ℕ) (k:ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ef (d:ℕ) (ws:d5):∀ e k,z5 d ws e k=o6 d (l4 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z5 d tl (lor e w.a0) k) (z5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def L9 (j m k l:ℕ) (e:F) (h i:W F) (f:d5):ac :=
 t0 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t0 i s1 d1 fun g7 d2 =>
 X3 f g7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o6 d h (lor g e.s0) fun c1 =>
      o6 d i c1 fun c2 =>
      z5 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o6 d h (lor g e.a0) fun c1 =>
      o6 d i c1 fun c2 =>
      z5 d f c2 fun c3=>beq c3 j)
     (o6 d h (lor g e.s1) fun c1 =>
      o6 d i c1 fun c2 =>
      z5 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y6 (i:ℕ) (nw d:F) (f g:W F) (e:d5) :
  L9 i nw.s0 nw.s1 nw.a0 d f g e =
   l6 i (nw::d::e0 f g (l4 e)):=by
 unfold L9;rw[u5,u5,Eg,u5,H2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f4 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f4 f)&&&f4 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f4 f)|||f4 g)&&&f4 (l4 e))|||d9 (l4 e))) =
   d9 (nw::d::e0 f g (l4 e)):=by
  simp only[e0,d9,f4,N9,H3,W9,N4,i3,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f4 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f4 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f4 (l4 e)).testBit r<;>cases (d9 (l4 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e0 f g (l4 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e0 f g (l4 e))
 simp only[g3,Ef,N8,e0,all_cons,all_append,all_reverse,
  m7,w8,n8,N1,V4,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def L8 (k h g f:ℕ) (i j:W F) (e:d5):ac :=
 t0 i g 0 fun s1 d1 =>
 t0 j s1 d1 fun g7 d2 =>
 X3 e g7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o6 d i l fun c1 =>
   o6 d j c1 fun c2 =>
   z5 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma L6 (g:ℕ) (nw:F) (e f:W F) (d:d5) :
  L8 g nw.s0 nw.s1 nw.a0 e f d =
   l6 g (nw::e0 e f (l4 d)):=by
 unfold L8;rw[u5,u5,Eg,u5,H2]
 have i :
   ((((0|||(nw.s1&&&f4 e)|||d9 e) |||
    ((nw.s1|||f4 e)&&&f4 f)|||d9 f) |||
    (((nw.s1|||f4 e)|||f4 f)&&&f4 (l4 d))|||d9 (l4 d))) =
   d9 (nw::e0 e f (l4 d)):=by
  simp only[e0,d9,N9,H3,W9,N4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f4 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f4 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f4 (l4 d)).testBit r<;>cases (d9 (l4 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e0 e f (l4 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e0 e f (l4 d))
 simp only[g3,Ef,N8,e0,all_cons,all_append,all_reverse,
  m7,w8,n8,N1,V4,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Y6 (d:ℕ) (ws:W F)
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
lemma El (d:ℕ) (ws:W F) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Y6 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m7 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W F) (f:W F) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m7 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m7 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Y6;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C3 (z:ℕ) (ws:W F):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma aI (z:ℕ) (ws:W F):C3 z ws=(ws.map F.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C3 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t1 (d z:ℕ) (ws:W F):ac:=Bool.rec (Bool.rec (Bool.rec true false (C3 z ws)) false (beq z d)) false (beq z 0)
def n3 (z:ℕ) (ws:W F):ac:=Bool.rec (Bool.rec true false (C3 z ws)) false (beq z 0)
def n4 (d z:ℕ) (ws:W F):ac:=Bool.rec (Bool.rec true false (C3 z ws)) false (beq z d)
lemma Ei {d z:ℕ} {ws:W F} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map F.tt) :
  t1 d z ws=true:=by
 unfold t1;simp only[g3,aI]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map F.tt).contains z=false:=by
  cases h:(ws.map F.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Tt {d z:ℕ} {ws:W F} (h:t1 d z ws=true) :
  n3 z ws=true:=by
 unfold t1 at h;unfold n3;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C3 z ws<;>simp_all
lemma Ub {d z:ℕ} {ws:W F} (h:t1 d z ws=true) :
  n4 d z ws=true:=by
 unfold t1 at h;unfold n4;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C3 z ws<;>simp_all
def i6 (xs d:W F) (k:W F->ac):ac:=List.rec (motive:=fun _=>W F->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k8 (xs:W F):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def u7 (d:ℕ) (ws:W F):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Er (d:ℕ) (ws:W F):u7 d ws=(ws.map F.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u7];rfl
  | cons _ _=>simp[u7]
def u8 (nb:ac) (d e:ℕ) (ws:W F):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x7 (nb:ac) (f d e:ℕ) (ws:W F):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g9 (ws:W F):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma v9 (ws:W F):g9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g9 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:F) (k:F->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:F) (k:F->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Y7 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (l j:W F):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a7 l) (a7 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i6 l j fun r =>
        let nw:F:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (t1 k tt ws))
    (beq (land f d) d))
  (A4 ls a.tt tt)
def C2 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W F->ac) (ws:W F):W F->W F->ac:=fun l f=>List.rec (motive:=fun _=>W F->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Y7 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G7 (t e d pz:ℕ) (n:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (q k:ℕ) (p s:W F) (l:o2) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (E3 l) fun m=>i6 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n3 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H0 (o u e d pz:ℕ) (n:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (s k:ℕ) (q t:W F) (l:o2) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (E3 l) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n4 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H1 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F)
  (p:o2) (f:W F) (e:ℕ):ac :=
 o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H0 o n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G7 n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E1 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (u:ac) (a b:F) (z2 y:ℕ) (z z0:W F) (t:o2) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:F->W F->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (E3 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (E3 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (Bool.rec (n3 tt ws) (n4 z1 tt ws) u)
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
def O0 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (t:o2) (i:W F) (g:ℕ):ac:=o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E1 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i4 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E1 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i4 ls a.tt b.tt tt))) r [] g)) t i g
def z7 (ls:ℕ)
  (n o:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac)
  (l2:e4):ac :=
 let q (a:F) (f:W F) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:F) (f:W F) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:F) (f:W F) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:F) (f:W F) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:F) (f:W F) (p:e4) (d e:ℕ):ac :=
  e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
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
     (e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v7 (ls:ℕ)
  (k l:F->ac->F->ac->ℕ->ℕ->W F->W F->d5->ℕ->ac)
  (l1:d5):ac :=
 let n (a:F) (ka:ac) (e:W F) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:F) (ka:ac) (e:W F) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:F) (ka:ac) (e:W F) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:F) (ka:ac) (e:W F) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:F) (ka:ac) (e:W F) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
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
     (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H5 (d:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (n o:W F) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (l4 j) fun m=>i6 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 tt ws)
def H8 (l d:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (o p:W F) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (l4 j) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n4 l tt ws)
def C0 (s f e:ℕ) (p:ℕ->ℕ->W F->ac) (ws:W F) (a b d:F) (j:ℕ) (o q:W F) (k:d5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i6 q (l4 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n3 tt ws)) (L9 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def C1 (t s f e:ℕ) (p:ℕ->ℕ->W F->ac) (ws:W F) (a b d:F) (j:ℕ) (o q:W F) (k:d5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i6 q (l4 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n4 t tt ws)) (L9 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def W8 (l f e:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (q s:W F) (j:d5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (l4 j) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n3 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def X1 (n l f e:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (s t:W F) (j:d5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (l4 j) fun m=>i6 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n4 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D2 (m e d pz:ℕ) (i:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (k f:ℕ) (j l:W F) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D5 (j n e d pz:ℕ) (i:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (l f:ℕ) (k m:W F) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (H8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def M8 (l e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (a b g:F) (s p:ℕ) (q r:W F) (i:d5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def M9 (k m e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (a b g:F) (t q:ℕ) (r s:W F) (i:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C1 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (H8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p0 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W F->ac) (ws:W F) (a:F) (ka:ac) (b:F) (kb:ac) (s r:ℕ) (p q:W F) (h:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (W8 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p3 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W F->ac) (ws:W F) (a:F) (ka:ac) (b:F) (kb:ac) (t s:ℕ) (q r:W F) (h:d5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (X1 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (H8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Y9 (l e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (j f:ℕ) (i k:W F) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D2 l e d pz h ws a b j f i k g tt)
       (M8 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (M8 l e d pz h ws a b a j f i k g tt)
       (p0 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Z3 (i m e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (k f:ℕ) (j l:W F) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D5 i m e d pz h ws a b k f j l g tt)
       (M9 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (M9 i m e d pz h ws a b a k f j l g tt)
       (p3 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def W2 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W F->ac) (ws:W F) (l1:d5):ac :=
 let dA:=D2 s o k pz r ws
 let dO:=D5 v s o k pz r ws
 let m (a:F) (e:W F) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:F) (e:W F) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:F) (e:W F) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:F) (e:W F) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:F) (e:W F) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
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
     (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E7 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (l1d:d5):ac :=
 Bool.rec
  (let ck (w:F):=beq (land (sub pz w.c) h) h
   let drA:=D2 m h e pz l ws
   let drO:=D5 n m h e pz l ws
   let doA:=Y9 m h e pz l ws
   let doO:=Z3 n m h e pz l ws
   t0 ws 0 0 fun _ d =>
   Y6 (xor m d) ws
    (Z1 pz h ws fun _ p=>v7 ls doA doO p)
    (fun v1 =>
     v7 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v7 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (W2 n m h e ls pz l ws l1d))
  (Z1 pz h ws fun _ p =>
   v7 ls (p0 m h e pz true l ws) (p3 n m h e pz true l ws) p)
  (beq o m)
def G4 (j g e pz:ℕ) (s:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (u p:ℕ) (q t:W F) (k:d5) (tt:ℕ):ac :=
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
        i6 t (l4 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n3 tt ws))
      (L8 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G6 (u j g e pz:ℕ) (s:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (v p:ℕ) (q t:W F) (k:d5) (tt:ℕ):ac :=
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
        i6 t (l4 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n4 u tt ws))
      (L8 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Y4 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W F->ac) (ws:W F) (l2:e4):ac :=
 let bOneG (z0:ac) (a b:F) (t l u n:ℕ) (o p:W F) (f:e4) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:F->W F->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l9 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l9 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (Bool.rec (n3 tt ws) (n4 zc tt ws) z0)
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
       (V9 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:F) (t l u n:ℕ) (o p:W F) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:F) (t l u n:ℕ) (o p:W F) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z7 ls za zb l2
def I4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F) (j:d5):ac :=
 Bool.rec
  (v7 ls (fun a _ b _=>G4 h e d pz f ws a b)
          (fun a _ b _=>G6 i h e d pz f ws a b) j)
  (Z4 ws fun _ l2=>Y4 i h e d ls pz f ws l2)
  (beq g h)
def I5 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W F->ac) (ws:W F) (l2:e4):ac :=
 let bOneG (w:ac) (a b:F) (t i:ℕ) (o p:W F) (f:e4) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:F->W F->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l9 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l9 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (Bool.rec (n3 tt ws) (n4 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l6 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:F) (t i _ _:ℕ) (o p:W F) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:F) (t i _ _:ℕ) (o p:W F) (f:e4) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z7 ls y za l2
def O6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W F->ac) (ls pz:ℕ) (ws:W F):ac:=let sz:=g9 ws;let d:=succ nk;Bool.rec (Bool.rec false (P5 ws fun h l0=>Bool.rec false (Bool.rec (O0 j k g e d sz ls pz f ws l0 [] 0) (H1 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u7 i ws)
def P3 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W F->ac) (ls pz:ℕ) (ws:W F):ac:=let sz:=g9 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Z4 ws fun d l2=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (I5 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (X9 ws fun d l1d=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (E7 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (X9 ws fun d m=>Bool.rec (C2 h j g d ls pz false i ws ws []) true (I4 h j g f d ls pz k ws m)) (beq sz e)) (P5 ws fun d l0=>Bool.rec false (H1 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u7 l ws)
def v6 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>u7 d ws,fun _ _ ws=>u7 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>u8 false d f ws,fun _ _ ws=>u8 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>x7 false h d f ws,fun _ _ ws=>x7 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun ih0 ih1=>(O6 h d i g e (succ (succ k2)) ih0,P3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j9 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W F):ac:=if nb then (v6 g d e h f k).2 ls pz ws else (v6 g d e h f k).1 ls pz ws
lemma M6 (f e g h d k:ℕ) :
  v6 f e g h d (k+3) =
   (O6 f e h d (shiftRight d 4) (k+2)
    (v6 f e g h d (k+2)).1,
    P3 f e h d (shiftRight d 4) (k+2)
    (v6 f e g h d (k+2)).1
    (v6 f e g h d (k+2)).2):=by
 rfl
def A0 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F):W h9:=if chkT then (if beq (c8 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l6 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k6 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F)
  (a b:F) (sa sb pmCut:ℕ) (r u:W F) (h:ac):W h9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n4 v tt ws else n3 tt ws) then [] else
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
 let nw:F:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A0 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then A0 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then A0 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A0 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k7 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F) (a:F) (sa:ℕ) (j:W F) :
  W F->W F->ℕ->W h9
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e5 d b
  let r:=e0 j k g
  k6 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k6 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k7 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W h9
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e5 d a
  k7 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E0 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W F) (a:F) (f:ℕ) (r k:W F):W h9 :=
 let tt:=xor h a.tt
 if !A4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t1 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:F:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def u9 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W h9
 | [],_,_=>[]
 | a::post,h,d =>
  E0 g i f e sz ls pz ws a d (h.reverse++post) post ++
  u9 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def l7 (f g e nk:ℕ) (p:ac×h9):W (ac×h9) :=
 let sz:=g9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 false p.2.ws) g then
   (i5 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u9 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m3 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F) (f:h9->ac) :
  (A0 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l6 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A0;cases chkT<;>cases chkS<;>cases beq (c8 false c) d<;>cases l6 d c<;>simp
lemma M0 (nw a b:F) (e f d:W F) :
  c8 false (nw::a::b::e0 e f d) =
   lor (a7 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e0,m5,o5,y9,W4,e5,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma y7 (nw a:F) (e f d:W F) :
  c8 false (nw::a::e0 e f d) =
   lor (lor (lor (lor (a7 e) (a7 f)) (a7 d)) nw.s0) a.s0:=by
 simp only[e0,m5,o5,y9,W4,e5,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma Uz (o l e d ls pz:ℕ) (j:ℕ->ℕ->W F->ac)
  (ws:W F) (a b:F) (k:ℕ) (m n f:W F) :
  (Bool.rec false
   (G7 l e (shiftRight e 4) pz j ws a b k (a7 f) m n (q8 f) (land a.tt b.tt))
   (i4 ls a.tt b.tt (land a.tt b.tt))) =
  (k6 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e0 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G7 j0 k6 e0;simp only[g3,k8,V5,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c8 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n3 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 (land a.tt b.tt) ws<;>simp[i,g,m4]
lemma Vg (g m e d ls pz:ℕ) (k:ℕ->ℕ->W F->ac)
  (ws:W F) (a b:F) (l:ℕ) (n o f:W F) :
  (Bool.rec false
   (H0 g m e (shiftRight e 4) pz k ws a b l (a7 f) n o (q8 f) (lor a.tt b.tt))
   (i4 ls a.tt b.tt (lor a.tt b.tt))) =
  (k6 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e0 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H0 j1 k6 e0;simp only[g3,k8,V5,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c8 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n4 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n4 g (lor a.tt b.tt) ws<;>simp[j,i,m4]
lemma N0 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F) :
  ∀ m g n,
   H1 i l d (shiftRight d 4) ls pz f ws (q8 m) g n =
    (i5 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (i0 (lor a.tt b.tt) fun tt=>Bool.rec false (H0 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt))) true (i0 (land a.tt b.tt) fun tt=>Bool.rec false (G7 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k7 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (i0 (lor a.tt b.tt) fun tt=>Bool.rec false (H0 i l d (shiftRight d 4) pz f ws a b j (a7 h) g k (q8 h) tt) (i4 ls a.tt b.tt tt))) true (i0 (land a.tt b.tt) fun tt=>Bool.rec false (G7 l d (shiftRight d 4) pz f ws a b j (a7 h) g k (q8 h) tt) (i4 ls a.tt b.tt tt))=_;rw[e7,e7,ih];simp only[k7,e5,aq];rw[Bool.or_assoc];congr 1
   . rw[f1];simpa only[e0,bd] using Uz i l d e ls pz f ws a b j g k h
   . congr 1;rw[f1];simpa only[e0,bd] using Vg i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold H1
  change Bool.rec (motive:=fun _=>ac) (H1 i l d (shiftRight d 4) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e7,ih];simp only[i5,e5,aq];congr 1;exact o a g q [] n
lemma Ee (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (y:sz<=e) :
  ∀ r i n,
   O0 h o d (shiftRight d 4) e sz ls pz l ws (q8 r) i n =
    (i5 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:F) (j:ℕ) (i k f:W F),
   (Bool.rec false
    (i0 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (i0 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       i0 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E1 h o d (shiftRight d 4) e sz pz l ws g a b j (a7 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i4 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k6 h o d false e sz ls pz ws a b a.s0 b.s0 j (e0 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E1 j0 j1 k6 e0
  simp only[f1,g3,z9,k8,V5,m5,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i4 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n3 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i4 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n4 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold O0
  change Bool.rec (motive:=fun _=>ac) (O0 h o d (shiftRight d 4) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e7,ih];simp only[i5,e5,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o2.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (i0 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (i0 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (i0 (lor a.lo b.lo) fun p=>i0 (lor a.hi b.hi) fun q =>
            E1 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i4 ls a.tt b.tt tt))) true (i0 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (i0 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (i0 (land a.lo b.lo) fun p=>i0 (land a.hi b.hi) fun q =>
            E1 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i4 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k7 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (i0 (lor a.tt b.tt) _)) true (i0 (land a.tt b.tt) _)=_;rw[e7,e7,ih2];simp only[k7,e5,aq,bd];congr 1
    . rw[f1];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e0] at hF;exact hF
    . congr 1;rw[f1];have hT:=v true a b j i k f;simp only[↓reduceIte,e0] at hT;exact hT
  exact z u [] n
lemma W6 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W F->ac) (ws:W F)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C2 i l e j ls pz d k ws o g=true ->
    (u9 i l e f sz ls pz ws o g (a7 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C2 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e7,af] at h;simp only[u9,aq,af];rcases h with h1 | h2
  . left;unfold E0;simp only[Y7,g3,k8,m5] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A4 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t1 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,z9,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m3,List.any_cons,bc,bq,p,ak,
             <- u,m5,af]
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
    have r:a7 (a::g)=lor (a7 g) a.s0:=by
     change a.s0|||a7 g=a7 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev F5 (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (a:F) (pre:W F) (l:e4) (mid:W F) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i0 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (i0 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev K9 (ls:ℕ) (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (a:F) (pre:W F) (l:e4) (mid:W F) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (i0 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (i0 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (i0 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev K8 (ls:ℕ) (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (a:F) (pre:W F) (l:e4) (mid:W F) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i0 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (i0 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (i0 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I8 (ls:ℕ) (doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (a:F) (pre:W F) (l:e4) (mid:W F) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i0 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I7 (ls:ℕ) (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (a:F) (pre:W F) (l:e4) (mid:W F) (pm1 pm0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i0 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (i0 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev P7 (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (l:e4) (pre:W F) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F5 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev P8 (ls:ℕ) (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (l:e4) (pre:W F) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (K8 ls doAnd doOr a pre rest [] pre1 pre0) (K9 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F5 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev P9 (ls:ℕ) (doAnd doOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac) (l:e4) (pre:W F) (pre1 pre0:ℕ):ac :=
 e4.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma N3 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W F->ac) (ws:W F)
  (p u:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) (land a.tt b.tt)=true ->
   (k6 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (a9 d) (a9 e)) (e0 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) (lor a.tt b.tt)=true ->
   (k6 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (a9 d) (a9 e)) (e0 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  z7 ls p u (f2 ws)=true ->
   (i5 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:F) (xs:W F),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact bl _ _
 have t:∀ (x:F) (xs:W F),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W F) (b:F),lor (lor (a9 d) (a9 e)) b.s1=lor (a9 d) (a9 (b::e)):=fun d e b=>by
  change (a9 d|||a9 e)|||b.s1=a9 d|||(b.s1|||a9 e);rw[bk,bl (a9 e) b.s1]
 have q:∀ (d e:W F) (b:F),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z7;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   F5 p u a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true ->
   (k7 v z o true k sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (i0 (lor a.tt b.tt) fun tt=>u a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) tt)) true (i0 (land a.tt b.tt) fun tt=>p a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) tt)=true at h;rw[e7,e7,f1,f1,af,af] at h;simp only[k7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K9 ls p u a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true ->
   (k7 v z o true k sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[k7,e5,aq,af];rcases h with h1 | h2
   . simp only[f1,g3,z9] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K8 ls p u a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true ->
   (k7 v z o true k sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e7,e7,af,af] at h;simp only[k7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f1,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f1] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (W1 a.tt b.tt);exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I8 ls u a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true ->
   (k7 v z o true k sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[k7,e5,aq,af];rcases h with h1 | h2
   . simp only[f1,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I7 ls p u a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true ->
   (k7 v z o true k sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e7,e7,af,af] at h;simp only[k7,e5,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f1,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f1] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (W1 a.tt b.tt);exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   P7 p u (f2 g) d (a9 d) (a7 d)=true ->
   (i5 v z o true k sz ls pz ws g d (a9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i5,e5,aq,af];rcases h with h1 | h2
   . left;have z2:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   P8 ls p u (f2 g) d (a9 d) (a7 d)=true ->
   (i5 v z o true k sz ls pz ws g d (a9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i5,e5,aq,af];rcases h with h1 | h2
   . left;have z2:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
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
   P9 ls p u (f2 g) d (a9 d) (a7 d)=true ->
   (i5 v z o true k sz ls pz ws g d (a9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i5,e5,aq,af];rcases h with h1 | h2
   . left;have z2:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zk:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e7,af] at h;simp only[i5,e5,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma M5 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W F->ac) (ws:W F)
  (zy:(ws.map F.tt).Nodup)
  (q w:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k6 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 d) (a9 e)) (e0 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i4 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k6 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 d) (a9 e)) (e0 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i4 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) (lor a.tt b.tt)=true) :
  (i5 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   z7 ls q w (f2 ws)=true:=by
 have n:∀ (x:F) (xs:W F),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact bl _ _
 have v:∀ (x:F) (xs:W F),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have j:∀ (d e:W F) (b:F),lor (lor (a9 d) (a9 e)) b.s1=lor (a9 d) (a9 (b::e)):=fun d e b=>by
  change (a9 d|||a9 e)|||b.s1=a9 d|||(b.s1|||a9 e);rw[bk,bl (a9 e) b.s1]
 have r:∀ (d e:W F) (b:F),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z7;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   F5 q w a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (i0 (lor a.tt b.tt) fun tt=>w a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) tt)) true (i0 (land a.tt b.tt) fun tt=>q a b (lor (a9 d) (a9 e)) (a9 f) (lor (a7 d) (a7 e)) (a7 f) d e (f2 f) tt)=true;rw[e7,e7,f1,f1,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K9 ls q w a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g3,z9];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o8 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (V7 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f1,g3,z9];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K8 ls q w a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e7,e7,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dx a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I8 ls w a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o8 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (V7 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f1,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k7 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a9 d) (a9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I7 ls q w a d (f2 g) e (lor (a9 d) (a9 e)) (lor (a7 d) (a7 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k7,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e7,e7,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f1,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dx a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f1] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p true l sz ls pz ws g d (a9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P7 q w (f2 g) d (a9 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p true l sz ls pz ws g d (a9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P8 ls q w (f2 g) d (a9 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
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
   (i5 z z2 p true l sz ls pz ws g d (a9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P9 ls q w (f2 g) d (a9 d) (a7 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a9 d=lor (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     have zs:a7 d=lor (a7 d) (a7 []):=by change a7 d=a7 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e7,af];simp only[i5,e5,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:a7 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map F.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma M7 (ck:F->ac) (ls:ℕ)
  (n o:F->ac->F->ac->ℕ->ℕ->W F->W F->d5->ℕ->ac)
  (fAnd fOr:F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->e4->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (a9 h) d e (f3 ck h) tt =
   fAnd a b f (a9 h) (lor (a7 d) (a7 e)) (a7 h) d e (f2 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (a9 h) d e (f3 ck h) tt =
   fOr a b f (a9 h) (lor (a7 d) (a7 e)) (a7 h) d e (f2 h) tt)
  (ws:W F) :
  v7 ls n o (f3 ck ws)=z7 ls fAnd fOr (f2 ws):=by
 have m:∀ (x:F) (xs:W F),lor (a7 xs) x.s0=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s0=x.s0|||a7 xs;exact bl _ _
 have k:∀ (d e:W F) (b:F),lor (lor (a7 d) (a7 e)) b.s0=lor (a7 d) (a7 (b::e)):=fun d e b=>by
  change (a7 d|||a7 e)|||b.s0=a7 d|||(b.s0|||a7 e);rw[bk,bl (a7 e) b.s0]
 have w:∀ d:W F,a7 d=lor (a7 d) (a7 []):=fun d=>by change a7 d=a7 d|||0;simp
 have z0:∀ a:F,a.s0=a7 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:F) (ka:ac) (d:W F) (g:d5):=d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:F) (ka:ac) (d:W F) (g:d5):=d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:F) (ka:ac) (d:W F) (g:d5):=d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:F) (ka:ac) (d:W F) (g:d5):=d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:F) (ka:ac) (d:W F) (g:d5):=d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f3 ck g) e f=F5 fAnd fOr a d (f2 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f3,f2,F5] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f3 ck g) e f=K9 ls fAnd fOr a d (f2 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f3,f2,K9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f3 ck g) e f=K8 ls fAnd fOr a d (f2 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f3,f2,K8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f3 ck g) e f=I8 ls fOr a d (f2 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f3,f2,I8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f3 ck g) e f=I7 ls fAnd fOr a d (f2 g) e f (lor (a7 d) (a7 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f3,f2,I7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f3 ck g) d i=P7 fAnd fOr (f2 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f3,f2,P7];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f3 ck g) d i=P8 ls fAnd fOr (f2 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f3,f2,P8];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f3 ck g) d i=P9 ls fAnd fOr (f2 g) d i (a7 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f3,f2,P9];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v7 z7;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B6 (j e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (i f:ℕ) (k l:W F) (g:d5) (tt:ℕ) :
  D2 j e d pz h ws a b i f k l g tt =
  p0 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D2 p0;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B7 (i k e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (j f:ℕ) (l m:W F) (g:d5) (tt:ℕ) :
  D5 i k e d pz h ws a b j f l m g tt =
  p3 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D5 p3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma D7 (l e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (j f:ℕ) (i k:W F) (g:d5) (tt:ℕ) :
  Y9 l e d pz h ws a ka b kb j f i k g tt =
  p0 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Y9
 cases ka<;>cases kb
 . exact B6 ..
 . simp[M8,p0,g3]
 . simp[M8,p0,g3]
 . rfl
lemma D9 (i m e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (k f:ℕ) (j l:W F) (g:d5) (tt:ℕ) :
  Z3 i m e d pz h ws a ka b kb k f j l g tt =
  p3 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Z3
 cases ka<;>cases kb
 . exact B7 ..
 . simp[M9,p3,g3]
 . simp[M9,p3,g3]
 . rfl
lemma Du (g h e d ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F) (l1:d5) :
  W2 g h e d ls pz f ws l1 =
  v7 ls (fun a _ b _=>D2 h e d pz f ws a b)
         (fun a _ b _=>D5 g h e d pz f ws a b) l1:=by
 unfold W2 v7;rfl
lemma U6 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W F->ac} {ws:W F}
  {a:F} {ka:ac} {b:F} {kb:ac} {k f:ℕ} {j l:W F} {g:d5} {tt:ℕ} :
  p0 m e d pz w0 i ws a false b false k f j l g tt=true ->
  p0 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold p0;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma U7 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W F->ac} {ws:W F}
  {a:F} {ka:ac} {b:F} {kb:ac} {l f:ℕ} {k m:W F} {g:d5} {tt:ℕ} :
  p3 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  p3 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold p3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:F):F :=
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
abbrev z4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W F->ac) (ws:W F) (isOr:ac) (a b:F) (pre mid post:W F):ac :=
 i0 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (i0 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    i0 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    i0 (xor zlo zhi) fun zs1 =>
    i0 (lor (lor (lor (a9 pre) (a9 mid)) (a9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:F->W F->ac):ac :=
      Bool.rec false (i0 (land zlo zs1) fun zs0=>i0 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l9 (f2 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l9 (f2 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (Bool.rec (n3 tt ws) (n4 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (i0 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l6 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (i0 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (i0 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Yh (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (zk:succ sz=e) :
  E7 m j d (shiftRight d 4) (a7 ws) ls pz l ws (f3 (fun _=>false) ws)=true ->
   (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':F->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i4 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then p3 m j d (shiftRight d 4) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (a9 g) (a9 i)) (a9 f) g i (f3 ck' f) (lor a.tt b.tt)
    else p0 j d (shiftRight d 4) pz (beq (a7 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (a9 g) (a9 i)) (a9 f) g i (f3 ck' f) (land a.tt b.tt))=true ->
   (k6 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (a9 g) (a9 i)) (e0 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p0,p3,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f8 h;rw[e7,e7,e7,af,af,af] at h;unfold k6
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j8]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1
     first | unfold H5 at h1 | unfold H8 at h1
     obtain ⟨hf,h1⟩:=f8 h1;simp only[j8] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k8,m6] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f8 h2;obtain ⟨hb,h2⟩:=f8 h2;simp only[j8] at hb
     first | unfold C0 at h2 | unfold C1 at h2
     obtain ⟨zh,h2⟩:=f8 h2;obtain ⟨u,h2⟩:=f8 h2;simp only[j8] at u;obtain ⟨r,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k8,m6] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=y6 j (d8 d false a b) a g i (f3 ck' f);simp only[d8,ae,↓reduceIte,m6] at hd;rw[hd] at r)
     | (have hd:=y6 j (d8 d true a b) a g i (f3 ck' f);simp only[d8,↓reduceIte,m6] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f8 h3;obtain ⟨hb,h3⟩:=f8 h3;simp only[j8] at hb
     first | unfold C0 at h3 | unfold C1 at h3
     obtain ⟨zg,h3⟩:=f8 h3;obtain ⟨u,h3⟩:=f8 h3;simp only[j8] at u;obtain ⟨r,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k8,m6] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=y6 j (d8 d false a b) b g i (f3 ck' f);simp only[d8,ae,↓reduceIte,m6] at hd;rw[hd] at r)
     | (have hd:=y6 j (d8 d true a b) b g i (f3 ck' f);simp only[d8,↓reduceIte,m6] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f8 h4;have z1:a7 ws=j:=beq_eq.mp zf
     first | unfold W8 at h4 | unfold X1 at h4
     obtain ⟨z0,h4⟩:=f8 h4;obtain ⟨y,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k8,m6] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hc:=(M0 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(M0 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:F):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':F->ac) (fA fO:F->ac->F->ac->ℕ->ℕ->W F->W F->d5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->p0 j d (shiftRight d 4) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->p3 m j d (shiftRight d 4) pz (beq (a7 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v7 ls fA fO (f3 ck' ws)=true ->
    (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[M7 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f3 ck' (l9 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f3 ck' (l9 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j4])
   (fun _ _ _ _ _ _ _=>by simp only[j4]) ws] at z
  exact N3 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j4,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j4,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E7
 cases n:beq (a7 ws) j
 . rw[u5];dsimp only;rw[El]
   cases ws.filter (fun w=>!m7 (xor j (0|||(0&&&f4 ws)|||d9 ws)) w) with
   | nil =>
    rw[O5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D7];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,D9];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D7] at h;exact h) | (rw[B6] at h;exact U6 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D9] at h;exact h) | (rw[B7] at h;exact U7 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D7] at h;exact h) | (rw[B6] at h;exact U6 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D9] at h;exact h) | (rw[B7] at h;exact U7 h))
     | cons u3 tl3 =>
      rw[Du];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact U6 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact U7 h)
 . rw[O5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Yg (l j e d ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) :
  I4 l j e (shiftRight e 4) (a7 ws) ls pz k ws (f3 (fun _=>false) ws)=true ->
   (i5 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I4
 cases beq (a7 ws) j
 . intro x
   rw[M7 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G4 j e (shiftRight e 4) pz k ws a b y p g i (f3 (fun _=>false) (l9 f)) tt)
    (fun a b y p _ _ g i f tt=>G6 l j e (shiftRight e 4) pz k ws a b y p g i (f3 (fun _=>false) (l9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j4])
    (fun _ _ _ _ _ _ _=>by simp only[j4]) ws] at x
   refine N3 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G4,G6] at h;simp only[j4] at h;obtain ⟨hb,h⟩:=f8 h;obtain ⟨z,h⟩:=f8 h;obtain ⟨m,h⟩:=f8 h;obtain ⟨n,h⟩:=f8 h;obtain ⟨hf,h⟩:=f8 h;simp only[j8] at hb m;rw[e7] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k8,m6] at h
    unfold k6
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j8,aq,bc,m3,m4,af,bq]
    first
    | (have hd:=L6 j (d8 e false a b) g i (f3 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m6] at hd;rw[hd] at n)
    | (have hd:=L6 j (d8 e true a b) g i (f3 (fun _=>false) f);simp only[d8,↓reduceIte,m6] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[P2];unfold Y4;refine N3 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f8 h;rw[e7,af] at h;unfold k6
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j8]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f8 h1;simp only[j8] at hb;obtain ⟨m,h1⟩:=f8 h1;simp only[j8] at m;obtain ⟨n,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k8,j4] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
      first
      | (have hd:=M3 j (d8 e false a b) g i (f2 f);simp only[d8,ae,↓reduceIte,j4] at hd;rw[hd] at n)
      | (have hd:=M3 j (d8 e true a b) g i (f2 f);simp only[d8,↓reduceIte,j4] at hd;rw[hd] at n)
      rw[e7] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e7,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f8 h2;obtain ⟨z1,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k8,j4] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(y7 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y7 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f8 h3;obtain ⟨z0,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k8,j4] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(y7 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y7 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Yi (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F)
  (hsz:succ sz < d) :
  I5 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f2 ws)=true ->
   (i5 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i4 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z4 m n f d sz pz k ws l a b i j e=true ->
   (k6 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (a9 i) (a9 j)) (e0 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z4,ae,↓reduceIte] at g h;rw[f1] at h;obtain ⟨z,h⟩:=f8 h;rw[f1,f1,f1,f1,e7,e7,e7,af,af,af] at h;unfold k6
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j8]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1;simp only[j8] at hb;rw[f1,f1] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k8,j4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f8 h2;simp only[j8] at hb;rw[f1] at h2;obtain ⟨y,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2;rw[f1,f1] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k8,j4] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f8 h3;simp only[j8] at hb;rw[f1] at h3;obtain ⟨x,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3;rw[f1,f1] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k8,j4] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f1] at h4;obtain ⟨q,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4;rw[f1,f1] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k8,j4] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f8 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I5
 exact N3 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z4,f1,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z4,f1,↓reduceIte] using h))
lemma Xw (f i m g e k2:ℕ) (p:ac×h9) :
  j9 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u7 i p.2.ws||(l7 f g e (succ (succ k2)) p).any
    (fun q=>j9 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j9 l7;simp only[s,ae,↓reduceIte,aj,an,M6];unfold O6;simp only[e7,P1,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ee f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[N0 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j9 l7;simp only[s,↓reduceIte,ai,ao,M6];unfold P3;simp only[e7,P1,P2,Ek,m5,af];intro h;rcases h with hg | d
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
           . left;exact Yi f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact W6 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Yh f g e (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m5] using hb)
           . right;exact W6 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Yg f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m5] using hb)
         . right
           have y:false=ble (succ (g9 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact W6 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[N0 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma v3 (f d g i e k2:ℕ) (ps:W (ac×h9))
  (k:ps.all (fun p=>!u7 d p.2.ws)=true)
  (j:(ps.flatMap (l7 f i e (succ (succ k2)))).all
   (fun q=>!j9 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u7 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Xw f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (l7 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma B5 (g d f h e k2:ℕ) (rs:W h9)
  (j:rs.all (fun s=>!u7 d s.ws)=true)
  (i:(rs.flatMap (fun s=>l7 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j9 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j9 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=v3 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f5 (ws:W F):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def w9 (f d e k:ℕ) (l:W F):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f5 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l6 f l else true)
end FastEval
section Soundness
def I0 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,b8 x l<=1/\(b8 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n6 lanes.length^^^w.c
lemma n2 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (hw:d6 M e d w) :
  I0 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p6];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Y5 i g;refine ⟨h1,fun he=>(u0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n1 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,s6,s5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,s6,s5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,s6,s5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Vu {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Zr {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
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
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Zn]
 . rw[ha.hhi,hb.hhi,Yq]
 . refine ⟨r9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Y5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r5];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t8 ha.hb.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=O8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r5,uP (h2 he).1,vP (h2 he).2,cm]
lemma aJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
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
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[s7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,aH]
 . rw[ha.hhi,hb.hhi,Zt]
 . refine ⟨t8 ha.ha.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=O8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[s7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Y5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[s7];rcases h2 he with h | h
   . rw[uP h,bl,y8 (by rw[bn,cm])]
   . rw[vP h,y8 (by rw[bn,cm])]
lemma Zs {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:F}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Zo (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Yr (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,s6,s5]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G9 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G9 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Xk {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:F} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=b8 pz l)
  (v:∀ l < e.length,b8 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:F),d6 M o e w->∀ l < e.length,¬(b8 w.a l=1/\b8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Ej (V8 _) (n2 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Ej (V8 _) (n2 hb).1;have x:a.c < 32^e.length:=(n2 ha).1;have hbc_lt:b.c < 32^e.length:=(n2 hb).1
 have j:=U8 e.length pz (a.c&&&b.c) m (t8 x) (fun l hl=>by
  rw[u4];have:=v l hl;have:=((n2 ha).2 l hl).1;have:=((n2 hb).2 l hl).1;have:=(O8 (by omega:b8 a.c l<=1) (by omega:b8 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i3,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=r9 (t8 ha.ha.1) (t8 hb.ha.1);have k:zc < 32^e.length:=r9 (r9 ha.ha.1 hb.ha.1) (t8 ha.hb.1)
   have f:∀ l < e.length,b8 d l<=1/\b8 d l+b8 (a.c&&&b.c) l=b8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Vw h1 h2 h3 h4 h5 h6
    have t:b8 a.nc l=1^^^(b8 a.a l|||b8 a.b l):=by
     rw[ha.hnc,ha.hc,H4,G1 _ _ hl,p6]
    have s:b8 b.nc l=1^^^(b8 b.a l|||b8 b.b l):=by
     rw[hb.hnc,hb.hc,H4,G1 _ _ hl,p6]
    have z:b8 a.c l=b8 a.a l|||b8 a.b l:=by rw[ha.hc,p6]
    have y:b8 b.c l=b8 b.a l|||b8 b.b l:=by rw[hb.hc,p6]
    simpa[d,zc,p6,u4,t,s,z,y] using u
   have i:=m1 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m1 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dw e.length _ _ i.1 h.1 (fun l hl=>by
    change b8 (pz - d) l=b8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=r9 (t8 ha.hb.1) (t8 hb.hb.1);have k:zc < 32^e.length:=r9 (t8 ha.ha.1) (r9 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b8 d l<=1/\b8 d l+b8 (a.c&&&b.c) l=b8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Wt h1 h2 h3 h4 h5 h6
    have t:b8 a.nc l=1^^^(b8 a.a l|||b8 a.b l):=by
     rw[ha.hnc,ha.hc,H4,G1 _ _ hl,p6]
    have s:b8 b.nc l=1^^^(b8 b.a l|||b8 b.b l):=by
     rw[hb.hnc,hb.hc,H4,G1 _ _ hl,p6]
    have z:b8 a.c l=b8 a.a l|||b8 a.b l:=by rw[ha.hc,p6]
    have y:b8 b.c l=b8 b.a l|||b8 b.b l:=by rw[hb.hc,p6]
    simpa[d,zc,p6,u4,t,s,z,y] using u
   have i:=m1 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m1 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Dw e.length _ _ i.1 h.1 (fun l hl=>by
    change b8 (pz - d) l=b8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Tz {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b8 (a.c&&&b.c) l<=b8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u4,p6]
 . exact Uo h1 h2 h3 h4
 . exact Va h1 h2 h3 h4
lemma Ym (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e6,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Zq (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E2 (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e6,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yd (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e6,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D1 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W F} (k:∀ w ∈ ws,d6 M e i w)
  (h:i9 (e6 M) (g2 M) f nu zs (ws.map F.tt).toFinset) :
  c8 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Tq (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Ym M e[r].1 e[r].2) (Zq M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m8 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m8 (k w hw)] at j;simp[hr] at j
lemma V2 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W F} (i:∀ w ∈ ws,d6 M d f w)
  (h:i9 (e6 M) (g2 M) e 0 zs (ws.map F.tt).toFinset) :
  c8 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Tr (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E2 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n1 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n1 (i w hw)] at g;simp[hr] at g
lemma B8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W F} (n:(ws.map F.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i9 (e6 M) (g2 M) e nu zs (ws.map F.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 false ws=2^d.length - 1:=by
 have f:=o7 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=V1 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E2 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n1 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n1 (l w hw)] at i;simp[hr] at i
lemma U3 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e6 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o7 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=V1 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E2 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E2 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases E2 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o7 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=V1 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E2 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Do {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W F) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map F.tt).toFinset) (hS:S ⊆ (ws.map F.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l6 (2^e.length - 1) ws=true:=by
 rw[H2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n1 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m8 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=G2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=G2 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v4 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m8 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=G2 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m8 (h w' hw')];simp[hr,g,i]
    have p:=G2 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m7;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Ve,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v4 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w8 at n;split_ifs at n
       . rw[m8 (h w hw)] at n;simp[hr] at n
       . rw[v4 (h w hw)] at n;simp[hr] at n
       . rw[n1 (h w hw)] at n;simp[hr] at n
lemma U9 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W F} (m:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i9 (e6 M) (g2 M) d nu zs (ws.map F.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l6 (2^f.length - 1) ws=true:=by
 have g:=o7 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B8 hp m j h (Nat.le_refl _) (by omega);refine Do ws j (ws.map F.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m2,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n1 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    U3 hp zs nu (ws.map F.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Do ws j R S hR hS n q
lemma Vf {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:F} {r:W F} (z0:((nw::r).map F.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i9 (e6 M) (g2 M) j nu zs ((nw::r).map F.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o7 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map F.tt).toFinset/\S ⊆ ((nw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map F.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m2,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n1 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact U3 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[m2];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m8 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n1 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n1 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v4 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v4 e];simp[hi]
lemma Ed {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:F} {r:W F} (z2:((nw::kw::r).map F.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i9 (e6 M) (g2 M) j nu zs ((nw::kw::r).map F.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A5 (2^d.length - 1) (c8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o7 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map F.tt).toFinset/\S ⊆ ((nw::kw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map F.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m2,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n1 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact U3 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[m2];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m8 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n1 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n1 f];simp[hi,p,o]
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m8 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v4 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v4 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m8 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v4 e,v4 f];simp[hi]
    . rw[v4 e,n1 f];simp[hi]
    . rw[n1 e,v4 f];simp[hi]
    . rw[n1 e,n1 f];simp[hi]
 unfold A5;simp only[e7,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma V3 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (j:(ws.map F.tt).Nodup)
  (h:i9 (e6 M) (g2 M) d nb.toNat zs (ws.map F.tt).toFinset) (s:zs.length<=1) :
  u8 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=M2 j h;simp[u8,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb F.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e6,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[u8,e7,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[u8,e7,af,beq_eq,i3];left;rw[h1,h2,bo,<- he]
       . simp only[u8,e7,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=M2 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[u8,e7,hx,t]
lemma Dy {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (qf:(ws.map F.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i9 (e6 M) (g2 M) e nb.toNat zs (ws.map F.tt).toFinset) (hle:zs.length<=2) :
  x7 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=V3 qf h h1
   cases ws with
   | nil=>simp[u8] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x7,u8] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[u8,e7,af,beq_eq] at zw;simp only[x7,e7,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[u8] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o7 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 g7,
      za.toNat+o.toNat<=nb.toNat /\
      q5 (e6 M) (g2 M) za (ws.map F.tt).toFinset z1 s1 /\
      q5 (e6 M) (g2 M) o s1 z2 g7/\g7={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g7,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨g7,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,g7,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,g7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,g7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,g7,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g7,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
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
       have zb:=j a (qu ▸ zu x (by simp));simp only[e6,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e6,bi,bh,bj] at zc;rcases qh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[e6,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x7,e7,af,beq_eq,i3,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[x7,e7,af,beq_eq,i3,i7,r7];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e6,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x7,e7,af,beq_eq,i3,i7,r7];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e6,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x7,e7,af,beq_eq,i3,i7]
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
def h8 (ws:W F) (l:ℕ):ℕ:=(ws.map fun w=>b8 w.c l).sum
lemma Ug {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (k:(ws.map F.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h8 ws l<=((ws.map F.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[h8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n2 g).2 l hl;simp only[h8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map F.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold h8 at iht;omega
  . have n:b8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W F):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b8 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n0 (e6 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,k5 e av (w.tt&&&e)) /\
   b8 pz l+lb_l+h8 ws l=16+u+k
lemma Ur {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W F}
  (h:q6 d e k nu2 pz ws) (hle:f<=nu2) :
  q6 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D3 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W F}
  (z2:(ws.map F.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q6 avM_fn d k nu pz ws)
  (z0:i9 (e6 M) (g2 M) e nu zs (ws.map F.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 d.length=f6 d.length:=by
 rw[t9 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map F.tt).toFinset,k5 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Df f q o zs nu (ws.map F.tt).toFinset av z0 i;have g:=Ec r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (N7 g (by omega) z)
 have hfc:=Ug z2 y hl;omega
lemma Uc {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W F} {a b:F} :
  ∀ (l1 j:W F) (e:ℕ) (f:W F) (c:h9),
   (c ∈ k6 k m i d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor e (c8 d l1)) (e0 l (l1.reverse++j) f) f false \/
    c ∈ k6 k m i d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor e (c8 d l1)) (e0 l (l1.reverse++j) f) f true) ->
   c ∈ k7 k m i d g sz ls pz ws a (e5 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k7,bp,List.reverse_nil,z6,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k7,bp];right;apply ih (y::j) (lor e (e5 d y)) f c;simpa[be,bd,o5,i7,bk] using hc
lemma Ud {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W F} {a b:F} :
  ∀ (l0 i:W F) (e:ℕ) (l1 f:W F) (c:h9),
   (c ∈ k6 j k h d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e0 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k6 j k h d g sz ls pz ws a b (e5 d a) (e5 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e0 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,z6,i7,cs] at hc ⊢;left;exact Uc l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (lor e (e5 d y)) l1 f c;simpa[be,bd,o5,i7,bk] using hc
lemma Vk {i j g:ℕ} {f sz ls pz:ℕ} {ws:W F} {a:F} :
  ∀ (l0 h:W F) (d:ℕ) (e:W F) (c:h9),
   c ∈ E0 i j g f sz ls pz ws a (lor d (c8 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ u9 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,u9,bp,List.reverse_nil,z6,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,u9,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o5,e5,i7,bk] using hc
lemma Em {l1 l2:W F} (hp:l1.Perm l2) (l:ℕ):h8 l1 l=h8 l2 l :=
 (hp.map _).sum_eq
lemma Tp {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W F} {a b nw:F} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e6 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q6 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=b8 pz l)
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
  q6 y e k nu pz' qd /\
  (z0 < 32^e.length/\∀ l < e.length,b8 z0 l<=30 /\
   b8 z0 l+b8 nw.c l=b8 pz l+b8 (a.c&&&b.c) l):=by
 have g:=n2 j;have h:=n2 n;have zn:a.c&&&b.c < 32^e.length:=t8 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r9 (r9 j.ha.1 n.ha.1) (t8 j.hb.1)
  . exact r9 (t8 j.ha.1) (r9 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b8 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u4,p6]
  . exact Vq h1 h2 h3 h4
  . exact Vv h1 h2 h3 h4
 have zg:∀ l < e.length,b8 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u4];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (O8 h1 h2).1
 have zm:=U8 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m1 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Tz j n m
 have d:∀ l < e.length,b8 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=b8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b8 ((pz+(a.c&&&b.c)) - nw.c) l+b8 nw.c l=b8 pz l+b8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b8 (a.c&&&b.c) l<=b8 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n0 (e6 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k5 zo av' (w.tt&&&zo)) /\
    b8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h8 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=b8 a.c l+b8 b.c l+h8 r l:=by
   rw[Em v l];simp only[h8,bL,da];omega
  have hsum_nwr:h8 (nw::r) l=b8 nw.c l+h8 r l:=by
   simp only[h8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b8 a.c l=0/\b8 b.c l=0
  . rcases Ds av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Dn zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:b8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Dq zc ha' hb' hab' hz',?_,?_⟩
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
      . have qa:b8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
  . have zs:b8 a.c l=1\/b8 b.c l=1:=by omega
    have za:k5 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u0 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r5,h0];left;simp
         . rw[s7,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r5,h1,bo,bn,cm];exact f b p
         . rw[s7,h1,bl,y8 (by rw[bn,cm])];right;left;rfl
     . rcases (u0 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r5,h0];left;simp
         . rw[s7,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r5,h1,bn,cm];exact f a q
         . rw[s7,h1,y8 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Vp zz zy).2 zs;rw[u4] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::b::r) l=b8 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::a::r) l=b8 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m1 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m1 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h8 (nw::a::b::r) l=b8 a.c l+b8 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Tu {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W F} {a nw:F}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q6 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=b8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q6 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,b8 z l<=30/\b8 z l=b8 pz l - b8 a.c l):=by
 have g:=n2 zd
 have e:=m1 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n0 (e6 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k5 z1 av' (w.tt&&&z1)) /\
    b8 (pz - a.c) l+lb_l+h8 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=b8 a.c l+h8 r l:=by
   rw[Em v l];simp only[h8,bL,da]
  have hsum_nwr:h8 (nw::r) l=b8 a.c l+h8 r l:=by
   simp only[h8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b8 a.c l=0
  . rcases Dt (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dn t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Dr t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':b8 a.c l=1:=by omega
    have q:k5 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,G9 (y _ zb)];rcases (u0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m1 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:h8 (nw::a::r) l=b8 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma V0 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (u9 M (2^d.length - 1) i g sz ls pz ws n f (a7 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C2 M (2^d.length - 1) i (a7 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[u9,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C2 M (2^d.length - 1) i (a7 ws) ls pz e l ws m (a::f)) true _=true;rw[e7,af];rcases h with h1 | h2
  . left;unfold E0 at h1
    cases hp':A4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t1 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m3,List.any_cons,bc,bq,z,ak,<- ze,m5,af] at h1;simp only[Y7,g3,z9,k8,m5]
    have p:beq (lor (c8 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m2,m8 o]
      have h1:ws.any (fun w=>(e5 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n1 (z1 w hw)];simp[show ¬ r < d.length by omega]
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
         rw[y,y9,W4,o5,<- Vu o];apply aw;intro j;simp only[au,e5]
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
    have za:a7 (a::f)=lor (a7 f) a.s0:=by
     change a.s0|||a7 f=a7 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma L7 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=b8 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,b8 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,b8 c l<=1)
  (h1:beq (land (sub pz δ) (f6 L)) (f6 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f6 L)) (f6 L)=true) :
  beq (land (sub pz c) (f6 L)) (f6 L)=true:=by
 have d:=m1 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=b8 (pz - δ) l :=
  (t9 L (pz - δ) d.1).mp (by simpa[i3,beq_eq] using h1)
 have f:=m1 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=b8 (pz - δ - c) l :=
  (t9 L (pz - δ - c) f.1).mp (by simpa[i3,beq_eq] using h2)
 have e:=m1 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t9 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dv {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,b8 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,b8 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,b8 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,b8 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,b8 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,i3,p6,u4];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma O7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:F} (hw:d6 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,b8 w.nc l<=1:=by
 have hc:=n2 hw;have h1:n6 d.length < 32^d.length:=V8 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H4,G1 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b8 w.c l<;>decide
lemma Dk {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W F} {a b:F} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a7 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a7 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,i3,r7,au,ar,ay] at g;rw[<- g]
 cases d:(a7 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=true:=by
     rw[m5,m2,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=true:=by
     rw[m5,m2,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i3,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Vn {M:ℕ} {d e:W (ℕ×ℕ)} {a b:F}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i3,i7,r7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Vo {M:ℕ} {d e:W (ℕ×ℕ)} {a b:F}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i3,i7,r7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma N2 {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e0 e f d):w ∈ ws:=by
 rw[g];unfold e0 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma M1 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W F} {a b k:F} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 false (d8 guard isOr a b::k::e0 i j h)=2^d.length - 1) :
  a7 ws=2^d.length - 1:=by
 rw[m5];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m2]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 false (d8 guard isOr a b::k::e0 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m2,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Vn ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,N2 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n1 (l w hw)];simp[hr]
lemma Tj (ws:W F) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,X0,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D0 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W F} {a b i w:F} {p:ac}
  (zt:(ws.map F.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e0 k l d)
  (v:m7 ((2^e.length - 1)^^^d9 ws) w=false) :
  l6 (2^e.length - 1) (d8 n p a b::i::e0 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=N2 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e0 k l d).map F.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e0 k l d) ws:=by
   rw[z];unfold e0;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map F.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e0 k l d).map F.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e0 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[Tj] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G2 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Vo ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e0 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (N2 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (N2 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m7 (o^^^d9 g) w=false:=by
  unfold m7 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i3,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m8 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- i3,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H2]
 have zf:g.all (m7 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D4 {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e0 e f d:=by
 rw[g] at hw;unfold e0;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Dg {ws:W F} (d:(ws.map F.tt).Nodup)
  {x y:F} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Uq {ws l n j:W F} {a b u1 u2:F}
  (g:(ws.map F.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:F->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e0 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D4 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D4 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map F.tt).Nodup:=g.sublist (List.filter_sublist.map F.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Dg g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Dg g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Up {ws k l i:W F} {a b u1 u2 u3:F} {us:W F}
  (m:(ws.map F.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:F->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e0 k l i,P w=true:=by
 have d:((ws.filter P).map F.tt).Nodup:=m.sublist (List.filter_sublist.map F.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D4 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D4 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D4 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Vs {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W F->ac) (ws:W F)
  (ze:(ws.map F.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=b8 pz l)
  (qm:succ sz=j) :
  (i5 M (2^zd.length - 1) (f6 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E7 M (2^zd.length - 1) (f6 n.length) (shiftRight (f6 n.length) 4) (a7 ws) ls pz t ws (f3 (fun _=>false) ws)=true:=by
 let e:=f6 n.length;let k:=2^zd.length - 1;let ck (w:F):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':F->ac) (m:ac) (f:F->F->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l6 k (d8 e m a b::a::e0 g i d)=true \/
    l6 k (d8 e m a b::b::e0 g i d)=true)->f a b=true) ->
   (k6 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (a9 g) (a9 i)) (e0 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i4 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then p3 M k e (shiftRight e 4) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (a9 g) (a9 i)) (a9 d) g i (f3 ck' d) (lor a.tt b.tt)
    else p0 k e (shiftRight e 4) pz (beq (a7 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (a9 g) (a9 i)) (a9 d) g i (f3 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,b8 a.c l<=1:=⟨(n2 q).1,fun l hl=>((n2 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,b8 b.c l<=1:=⟨(n2 p).1,fun l hl=>((n2 p).2 l hl).1⟩;have hδ_and:=Dv ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (O7 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (O7 q);have hδ_or:=Dv ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (O7 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (O7 q)
  cases m<;>(
   unfold k6 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j8] at h
   first
   | (
    cases u:i4 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n3 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases u:i4 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n4 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨u,?_⟩;simp only[p0,p3,ae,↓reduceIte];apply f9 z;rw[e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j8] at hb;apply f9 hb
     first | unfold H5 | unfold H8
     apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,m6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[d8] using zg))
     have qo:ck a=true:=by
      first
      | exact L7 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact L7 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f9 (by simp[qi,qo]);simp only[<- j8] at hb;apply f9 hb
     first | unfold C0 | unfold C1
     apply f9 zx;simp only[<- j8] at zq;apply f9 zq
     first
     | (have hd:=y6 k (d8 e false a b) a g i (f3 ck' d);simp only[d8,ae,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     | (have hd:=y6 k (d8 e true a b) a g i (f3 ck' d);simp only[d8,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,m6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[d8] using zg))
     have qn:ck b=true:=by
      first
      | exact L7 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact L7 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f9 (by simp[qi,qn]);simp only[<- j8] at hb;apply f9 hb
     first | unfold C0 | unfold C1
     apply f9 zv;simp only[<- j8] at zq;apply f9 zq
     first
     | (have hd:=y6 k (d8 e false a b) b g i (f3 ck' d);simp only[d8,ae,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     | (have hd:=y6 k (d8 e true a b) b g i (f3 ck' d);simp only[d8,↓reduceIte,m6] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,m6];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(M0 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Dk false za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold W8;apply f9 zw;rw[y] at zl;apply f9 zl)
     | (have hc:=(M0 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Dk true za zn zm (beq_eq.mp zl);have zo:beq (a7 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold X1;apply f9 zw;rw[y] at zl;apply f9 zl)
     apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,m6];exact hn)
 have r:∀ (ck':F->ac) (f:F->F->ac)
   (fA fO:F->ac->F->ac->ℕ->ℕ->W F->W F->d5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l6 k (d8 e m a b::a::e0 g i d)=true \/
     l6 k (d8 e m a b::b::e0 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,p0 k e (shiftRight e 4) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,p3 M k e (shiftRight e 4) pz (beq (a7 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i5 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v7 ls fA fO (f3 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[M7 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f3 ck' (l9 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f3 ck' (l9 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j4])
   (fun _ _ _ _ _ _ _=>by simp only[j4]) ws]
  exact M5 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j4,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j4,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E7 M k e (shiftRight e 4) (a7 ws) ls pz t ws (f3 (fun _=>false) ws)=true;unfold E7
 cases zb:beq (a7 ws) k
 . rw[u5];simp only[Nat.zero_or,Nat.zero_and,r7];rw[El]
   cases hf:ws.filter (fun w=>!m7 (k^^^d9 ws) w) with
   | nil =>
    rw[O5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D7];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D9];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l6 k (d8 e m a b::a::e0 g i d)=true \/
        l6 k (d8 e m a b::b::e0 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m7 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=D4 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m7 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D0 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D0 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D7,B6];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D9,B7];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l6 k (d8 e m a b::a::e0 g i d)=true \/
         l6 k (d8 e m a b::b::e0 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Uq ze o (fun w=>!m7 (k^^^d9 ws) w) hf qj;have zh:m7 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D0 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D0 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D7,B6];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D9,B7];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l6 k (d8 e m a b::a::e0 g i d)=true \/
         l6 k (d8 e m a b::b::e0 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Up ze o (fun w=>!m7 (k^^^d9 ws) w) hf;have zh:m7 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D0 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D0 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Du];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) v
 . rw[O5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Vr {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W F->ac) (ws:W F)
  (ze:(ws.map F.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i5 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I4 M (2^n.length - 1) guard (shiftRight guard 4) (a7 ws) ls pz m ws (f3 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I4
 cases z1:beq (a7 ws) l
 . rw[M7 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G4 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f3 (fun _=>false) (l9 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G6 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f3 (fun _=>false) (l9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j4])
    (fun _ _ _ _ _ _ _=>by simp only[j4]) ws]
   refine M5 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j8] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n4 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G4 | unfold G6
    simp only[j4];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j8] at hb;apply f9 hb;apply f9 g;simp only[<- j8] at o;rw[<- e7] at o;apply f9 o
      first
      | (have hd:=L6 l (d8 guard false a b) i j (f3 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m6] at hd;rw[<- hd] at p)
      | (have hd:=L6 l (d8 guard true a b) i j (f3 (fun _=>false) f);simp only[d8,↓reduceIte,m6] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,m6];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a7 ws=l:=by
       first
       | exact M1 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact M1 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a7 ws=l:=by
       first
       | exact M1 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact M1 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[P2];unfold Y4;refine M5 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k6 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j8] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n4 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f9 g;rw[e7,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j8] at hb;apply f9 hb;simp only[<- j8] at o;rw[<- e7] at o;apply f9 o
      first
      | (have hd:=M3 l (d8 guard false a b) i j (f2 f);simp only[d8,ae,↓reduceIte,j4] at hd;rw[<- hd] at p)
      | (have hd:=M3 l (d8 guard true a b) i j (f2 f);simp only[d8,↓reduceIte,j4] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,j4];exact hn
    . right;rw[e7,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y7 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y7 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zd;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,j4];exact hn
    . right;rw[e7,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y7 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y7 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zc;apply f9 hf;(first | unfold j0 | unfold j1);simp only[k8,j4];exact hn)
lemma Vt (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (z0:(ws.map F.tt).Nodup) (hsz:succ sz < d) :
  (i5 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I5 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f2 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k6 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (e0 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i4 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z4 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k6 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j8] at h
   first
   | (
    cases f:i4 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n3 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases f:i4 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n4 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨f,?_⟩;simp only[z4,ae,↓reduceIte];rw[f1];apply f9 n;rw[f1,f1,f1,f1,e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j8] at hb;apply f9 hb;apply f9 hf;rw[f1,f1]
     (first | unfold j0 | unfold j1);simp only[k8,j4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j8] at hb;apply f9 hb;rw[f1];apply f9 z;apply f9 hf;rw[f1,f1]
     (first | unfold j0 | unfold j1);simp only[k8,j4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j8] at hb;apply f9 hb;rw[f1];apply f9 y;apply f9 hf;rw[f1,f1]
     (first | unfold j0 | unfold j1);simp only[k8,j4];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f1];apply f9 r;apply f9 hf;rw[f1,f1]
     (first | unfold j0 | unfold j1);simp only[k8,j4]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f9 z1 hn)
 unfold I5
 exact M5 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z4,f1,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z4,f1,↓reduceIte] using hd⟩)
lemma Vm {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:h9)
  (p:(st0.ws.map F.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=b8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u7 target st0.ws||(l7 M (2^pairs.length - 1) (f6 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j9 M target f (2^pairs.length - 1) (f6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j9 M target f (2^pairs.length - 1) (f6 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g9 st0.ws) (succ (succ (k+2)))=true:=by
  rw[v9];exact ble_eq.mpr t
 cases nb
 . unfold j9 l7;simp only[ae,↓reduceIte,aj,an,M6];unfold O6;simp only[g3,z9,P1,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g9 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g9 st0.ws<=succ (k+2):=by
          rw[v9] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ee M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[N0 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j9 l7;simp only[↓reduceIte,ai,ao,M6];unfold P3;simp only[g3,z9,P1,P2,Ek,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g9 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[v9] at s
       cases j:beq (g9 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[v9,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g9 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[v9,beq_eq.mpr he] at i;cases i
           have x:succ (g9 st0.ws) < succ (k+2):=by rw[v9];omega
           rcases d with hb | hu
           . left;exact Vt M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m5];exact V0 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v9];omega) (ble_eq.mpr (by rw[v9];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g9 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m5];exact Vs (succ (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m5];exact V0 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v9];omega) (ble_eq.mpr (by rw[v9];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g9 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m5];exact Vr (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g9 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m5];exact V0 (f6 lanes.length) (succ (k+2)) (g9 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[N0 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Xn {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (xh:(ws.map F.tt).Nodup) (xd:∀ w ∈ ws,d6 M n f w)
  (qz:q6 qj f (k+3) nb.toNat pz ws)
  (yh:n5 (e6 M) (g2 M) y nb.toNat ls zs (ws.map F.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map F.tt≠[y]) :
  ∃ (c:h9) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i5 M (2^n.length - 1) (f6 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i5 M (2^n.length - 1) (f6 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ u9 M (2^n.length - 1) (f6 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q6 qj f (k+2) nb'.toNat c.pz c.ws /\
    n5 (e6 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map F.tt).toFinset:=by
 have u3:=o4 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=M2 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f6 f.length
  have qx:∀ l < f.length,16<=b8 pz l :=
   (t9 f.length pz qz.1).mp (D3 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e6 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W F),
    (m.map F.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map F.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A0 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A0;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U9 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B8 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=o4 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o7 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg F.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:F} {l0 l1 t:W F},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n5 (e6 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W F,(m.map F.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map F.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q6 qj f (k+2) nu_out c.pz c.ws /\
        n5 (e6 M) (g2 M) y nu_out c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=o4 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map F.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map F.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map F.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d6 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d6 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:t1 M z ws=true :=
      Ei z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:i4 ls a.tt b.tt z=true:=Zp ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n6 f.length^^^zc;let nw:F:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Zr zg qe
      . subst zw;exact aJ zg qe
     have zy:∀ v,v ∈ r.map F.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xm:(ws.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by
       ext x;simp[(ze.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=Tp (nw:=nw) e zg qe zw rfl hz' ze (Ur qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map F.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map F.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map F.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yd ▸ by simp[he])
      have ya:z≠b.tt:=fun he=>qq (yd ▸ by simp[he])
      cases qa:o<;>cases xw:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::r).map F.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,ya,qc],bf.mpr ⟨xn,qf⟩⟩
        have zp:((nw::b::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::a::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::a::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,ya,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xn,qf⟩⟩⟩
        have zp:((nw::a::b::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':q6 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D3 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[t9 f.length zd zn];intro l hl;have xs:=(t9 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b8 zi l<=b8 zd l:=by
       rw[zq];have zt:=n2 zg;have qs:=n2 qe
       have yx:∀ j < f.length,15<=b8 zd j:=by
        intro j hj;have hq:b8 zd j+b8 nw.c j=b8 pz j+b8 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(n2 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m1 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yx j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(m1 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ye:=m1 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)
         have ui:=m1 f.length (zd - a.c) b.c ye.1 qs.1 (fun j hj=>by
          rw[ye.2 j hj];have:=yx j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ui.2 l hl,ye.2 l hl];omega
      omega
     have yk:c8 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,y9,bk]
     have yz:⟨z,zi,m⟩ ∈ k6 M z0 gd d (k+3) ws.length ls pz ws a b (e5 d a) (e5 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k6
      have hpor':i4 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i3,i7,<- zw] using yq
      have hfr':(if e then n4 M z ws else n3 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Tt yt
       . exact Ub yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Xk ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then xg else xt) =
        e5 d nw|||c8 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have xb:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:F)=nw:=by
       have uh:gd>>>4=n6 f.length:=Us f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xu,xz,xg,xt,uf,za,zb,zc,znc,uh]
      have u2:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have y1:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have y2:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xy:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e5 d nw|||c8 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,i3,i7,r7] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e5 d nw|||c8 d r) z0=true:=by simpa[beq_eq,o5] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Vf hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 d nw|||c8 d r) (e5 d b)) z0=true:=by
         rw[beq_eq,i7,<- yk,o5,o5];apply aw;intro i;simp only[au]
         cases (e5 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e5 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Ed hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 d nw|||c8 d r) (e5 d a)) z0=true:=by
         rw[beq_eq,i7,<- yk,o5,o5];apply aw;intro i;simp only[au]
         cases (e5 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e5 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Ed hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,qg,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xv:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Ud l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:e0 (l0.reverse++[]) l1.reverse t=r:=by simp[e0,r]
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
    . have xf:c8 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact V2 hp xd u3
         | true=>simp at hnb0
       . exact B8 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n5 (e6 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb F.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Tw zl ud
      have qr:∀ (m:W F),(m.map F.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map F.tt).toFinset=insert z g->c8 false m=z0:=fun m _ u zh =>
       V2 hp u (zh ▸ o4 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=Ew xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Et M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
    . have ul:nb=true:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst ul
      have xe:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=Ew xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>D1 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Et M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D1 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n5 (e6 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=o4 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o7 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb F.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:t1 M z ws=true :=
      Ei z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:A4 ls a.tt z=true:=Yf ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map F.tt:=(bf.mp xr).1;have qf:(r.map F.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=xd a ym;have qd:∀ w ∈ r,d6 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:F:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst qy;exact Zs (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map F.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xm:(ws.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by
       ext x;simp[(ze.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xm,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have ys:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact ⟨hr,ys⟩
      . rintro ⟨hv,ys⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xi:=Tu (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map F.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map F.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map F.tt).toFinset=insert z g:=by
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
      rw[<- cb F.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=D3 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[t9 f.length (pz - a.c) zn];intro l hl;have xs:=(t9 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=n2 zg
        have ye:=m1 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:c8 false m=z0:=V2 hp u (zh ▸ qu)
     have zz:lor (lor 0 (c8 false l0)) (c8 false t)=c8 false r:=by
      simp[r,y9]
     have um:⟨z,zi,m⟩ ∈ E0 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 false l0)) r t:=by
      unfold E0;have hpor':A4 ls a.tt (xor M a.tt)=true:=by simpa[r7,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':t1 M (xor M a.tt) ws=true:=by simpa[r7,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (c8 false l0)) (c8 false t)) a.a0 =
        e5 false nw|||c8 false r:=by
       rw[zz,i7,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e5 false nw|||c8 false r) z0=true:=by simpa[beq_eq,o5] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e5 false nw|||c8 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- xk,o5,o5];apply aw;intro i;simp only[au]
         change ((e5 false nw).testBit i||(c8 false r).testBit i||(e5 false a).testBit i) =
             ((e5 false nw).testBit i||((e5 false a).testBit i||(c8 false r).testBit i))
         cases (e5 false nw).testBit i<;>cases (c8 false r).testBit i<;>cases (e5 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ u9 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ u9 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Vk l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
      rwa [<- qk] at yc
     have yi:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[yi,yj,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Eb {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n5 (e6 M) (g2 M) target nb.toNat ls zs (ws.map F.tt).toFinset ->
   zs.length<=k ->
   j9 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=M2 e d
  cases nb<;>simp[j9,v6,Er,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j9 v6;simp only[ae,↓reduceIte];exact V3 e (o4 d) f
   . unfold j9 v6;simp only[↓reduceIte];exact V3 e (o4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j9 v6;simp only[ae,↓reduceIte];exact Dy e (fun w hw=>(m w hw).sub) z y (o4 d) f
    . unfold j9 v6;simp only[↓reduceIte];exact Dy e (fun w hw=>(m w hw).sub) z y (o4 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o7 (o4 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=b8 pz l :=
     (t9 lanes.length pz j.1).mp (D3 t e m j (o4 d) f)
    apply Vm (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map F.tt=[target]
    . left;simp[Er,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Xn hp t e m j d f hg;unfold l7;simp only[v9]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*x4 tt rest
def x5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*x5 tt rest
lemma Uj (tt:ℕ) (d:W (ℕ×ℕ)) :
  I0 (x4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x4;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p5];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*x4 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i3] using he
    | succ l =>
     rw[p4]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*x4 tt e)/32 =
       x4 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Uk (tt:ℕ) (d:W (ℕ×ℕ)) :
  I0 (x5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x5;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p5];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*x5 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i3] using he
    | succ l =>
     rw[p4]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*x5 tt e)/32 =
       x5 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma H7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=31) :
  f5 ws < 32^d.length /\
  ∀ l < d.length,b8 (f5 ws) l=h8 ws l/\h8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f5,h8,O4],by simp[h8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n2 k
  have j:=U8 d.length w.c (f5 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b8 (w.c+f5 e) l=b8 w.c l+h8 e l /\
   b8 w.c l+h8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def b4:ℕ:=68719476735
def g4:ℕ:=12425954474
lemma Ye:b4=2^i8 - 1:=by decide +kernel
lemma z3 (r:ℕ):b4.testBit r=decide (r < i8):=by
 rw[Ye,ax]
def Ex:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def bW (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x8:W (W ac):=Ex.map bW
def U:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Co (M:ℕ):ad ℕ:=(U.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c6 (M k:ℕ):Prop:=¬ k9 (e6 M) (g2 M) (g4&&&M) k 1 (Co M)
def E5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:F):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x4 w.tt d)&&beq w.b (x5 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n6 d.length) w.c)
def F4 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x4 w d
 let b:=x5 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u6:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u6 xs d else u6 xs (x::d)
lemma O1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (h:E5 M e d w=true):d6 M e d w:=by
 unfold E5 at h;simp only[ah,cj,beq_eq,i3,i7,r7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Uj w.tt d
 . rw[hb];exact Uk w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (F:W (W ac)) (i:ℕ):ℕ:=w4 (F.map fun w=>w.getD i false)
lemma Vz (F:W (W ac)) (i r:ℕ) :
  (F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases F[r]?<;>simp
lemma v5 (F:W (W ac)) (i r:ℕ) :
  (g5 F i).testBit r=(F.getD r []).getD i false:=by
 rw[g5,X2,Vz]
lemma Y3 {F:W (W ac)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Y2 {F:W (W ac)} {r:ℕ} (h:F.length<=r):F.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Wb {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Wa {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Ep (F:W (W ac)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>step w g)).getD r []=if r < F.length then step (F.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < F.length
 . simp[h]
 . simp[h]
lemma Y8 {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (F.map (fun w=>step w g)) i=g5 F i:=by
 apply aw;intro r;rw[v5,v5,Ep]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];rw[Wb (by rw[hl _ (Y3 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Y2 (cy h)]
lemma Xp {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L<=i):g5 F i=0:=by
 apply aw;intro r;rw[v5,cp]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Y3 h)];exact hi)
 . rw[Y2 (cy h)];rfl
lemma Yl {F:W (W ac)} (hN:F.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 F i).testBit r=false:=by
 rw[v5,Y2 (by omega)];rfl
lemma Ev {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&b4=x:=by
 apply aw;intro r;rw[ar,z3]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Ey {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||b4=b4:=by
 apply aw;intro r;rw[au,z3]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Z0 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x6 {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (F.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v5,Ep]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];have:=Wa (w:=F.getD r []) (g:=g);rw[hl _ (Y3 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fa:GateOp->ac
 | GateOp.not=>true
 | _=>false
def v8 (gs:W Gate):ℕ:=(gs.filter fun g=>Fa g.op).length
lemma Tm (C:Circuit):v8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Xr {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i8) (av:ad ℕ) (d:∀ i,k5 b4 av (g5 F i))
  (g:Gate) (hg:Z0 g) :
  ∃ z,(k5 b4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e6 b4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 b4 a)) /\
   g5 (F.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Yl hN;have m:∀ r,i8<=r->b4.testBit r=false:=fun r hr=>by rw[z3];simp;omega
 have hmk':∀ r,r < i8->b4.testBit r=true:=fun r hr=>by rw[z3];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b4,inl (inr (inl rfl)),x6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b4,inl (inr (inl rfl)),x6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 F i,inl (d i),x6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v5,GateOp.eval],hi i r⟩
  . refine ⟨g5 F i,inl (d i),x6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v5,GateOp.eval],hi i r⟩
  . refine ⟨b4^^^g5 F i,?_,x6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b4^^^g5 F i=0
        . exact inl (inl f)
        . by_cases e:b4^^^g5 F i=b4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 F i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 F i&&&g5 F j,?_,x6 hl hN _ _ ?_⟩
    . by_cases f:g5 F i&&&g5 F j=0
      . exact inl (inl f)
      . by_cases e:g5 F i&&&g5 F j=b4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Ev (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Ev (hi i)];exact d i
            . by_cases he:g5 F i=g5 F j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v5,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 F i|||g5 F j,?_,x6 hl hN _ _ ?_⟩
    . by_cases f:g5 F i|||g5 F j=0
      . exact inl (inl f)
      . by_cases e:g5 F i|||g5 F j=b4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Ey (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Ey (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 F i=g5 F j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v5,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b4^^^g5 F i,?_,x6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b4^^^g5 F i=0
        . exact inl (inl f)
        . by_cases e:b4^^^g5 F i=b4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 F i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I1 (gs:W Gate) (F:W (W ac)):W (W ac):=gs.foldl (fun F g=>F.map (fun w=>step w g)) F
lemma Xx (gs:W Gate) :
  ∀ F,I1 gs F=F.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro F;simp[I1]
 | cons g gs ih=>intro F;show I1 gs (F.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Xy (gs:W Gate) (hg:∀ g ∈ gs,Z0 g)
  (m:g4≠0) (l:g4≠b4) :
  ∀ (L:ℕ) (F:W (W ac)) (av:ad ℕ),(∀ w ∈ F,w.length=L)->F.length=i8 ->
   (∀ i,k5 b4 av (g5 F i))->∀ o,g5 (I1 gs F) o=g4 ->
   k9 (e6 b4) (g2 b4) g4 gs.length (v8 gs) av:=by
 induction gs with
 | nil =>
  intro L F av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L F av hl hN d o ho;obtain ⟨z,hz,f⟩:=Xr hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(F.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:v8 gs<=v8 (g::gs):=by
   unfold v8;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k5 b4 av (g5 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Y8 hl g hi];exact d i
    exact inl (B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k5 b4 (insert z av) (g5 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Y8 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k5 b4 (insert z av) (g5 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Y8 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:v8 (g::gs)=v8 gs+1:=by
     unfold v8;rw[List.filter_cons,ite_eq_left (by simp[Fa,j])];simp
    have h:v8 (g::gs) - 1=v8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma aL:x8.length=i8:=by decide +kernel
lemma Ez:∀ w ∈ x8,w.length=12:=by decide +kernel
lemma G5:g4≠0/\g4≠b4/\g4&&&b4=g4:=by decide +kernel
lemma Yp:(List.range 12).all (fun i =>
 let x:=g5 x8 i
 beq x 0||beq x b4||(U.map (fun u=>land u b4)).contains x)=true:=by decide +kernel
lemma Yo:w4 (Ex.map (fun p=>(12425954474:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def N6 (i j w:Nat):Nat:=L4 (Nat.pow 2 i) fun pi=>L4 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma wY (i j w:Nat):N6 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold N6;rw[Z5,Z5,P6,P6];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Uw (i j w k:Nat) :
  (N6 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[wY]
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
def m9:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>N6 i j (m9 xs w)
def W5:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (W5 xs)
lemma G3 (xs:W (Nat×Nat)) (w k:Nat) :
  (m9 xs w).testBit k=w.testBit (W5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Uw i j _ k).trans (ih _)
lemma Uu (xs:W (Nat×Nat)):Function.Injective (m9 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(W5 xs).surjective k;simpa only[G3] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Ut (xs:W (Nat×Nat)) (a b:Nat) :
  m9 xs (a&&&b)=m9 xs a&&&m9 xs b:=by
 apply aw;intro j;simp only[G3,ar]
lemma Vc (xs:W (Nat×Nat)) (a b:Nat) :
  m9 xs (a|||b)=m9 xs a|||m9 xs b:=by
 apply aw;intro j;simp only[G3,au]
lemma Uv (xs:W (Nat×Nat)) (a b:Nat) :
  m9 xs (a^^^b)=m9 xs a^^^m9 xs b:=by
 apply aw;intro j;simp only[G3,ay]
lemma Ul (xs:W (Nat×Nat)):m9 xs 0=0:=by
 apply aw;intro j;simp[G3]
lemma Tx (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k9 (e6 m) (g2 m) g k nu s ->
  k9 (e6 (m9 xs m)) (g2 (m9 xs m))
   (m9 xs g) k nu (s.image (m9 xs)):=by
 let f:=m9 xs;have fi:Function.Injective f:=Uu xs;have z0:f 0=0:=Ul xs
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
      . exact bh.mpr (inl (Ut xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Vc xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Uv xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l8 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Y (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k9 (e6 M) (g2 M) (g4&&&M) k 1 (l8 M A)
def z8:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z8 xs (am/2) else z8 xs (am/2)
def B (am:ℕ):W ℕ:=z8 U am
lemma Un {M k:ℕ} (h:c6 M k):Y M U k:=h
lemma Dz {M k:ℕ} (h:Y M U k):c6 M k:=h
lemma Yb {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l8 M A ⊆ l8 M A':=by
 intro x hx;simp only[l8,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Dj {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Y M A' k):Y M A k :=
 fun hb=>h' (D6 hb (Yb h))
lemma Ue {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':Y M A' k):Y M A k :=
 Dj (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma N5 (L:W ℕ):∀ (am a:ℕ),a ∈ z8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z8] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z8] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma To (am:ℕ) {M k:ℕ} (h:c6 M k):Y M (B am) k :=
 Dj (fun a ha=>N5 U am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n5 (e6 M) (g2 M) (g4&&&M) 1 0 zs S
lemma U2 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  Y M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Vb hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Vl (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l8,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I3 (M:ℕ) (d:W ℕ) (l:W F):ac:=d.all (fun r=>(l.map F.tt).contains (land r M))
def j3 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W F :=
 let e:=t4 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u6 raw []).map (F4 e f)
def x3 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W F)
  (A:W ℕ):ac :=
 let g:=t4 M d (List.range i8)
 beq (land M b4) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f6 e.length) &&
 beq j (l5 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map F.tt).Nodup &&
 f.all (E5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map F.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d7 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t4 M d (List.range i8)
 beq (land M b4) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f6 e.length) &&
 beq i (l5 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def m0 (M d f g:ℕ):ac :=
 let e:=t4 M d (List.range i8)
 beq (land M b4) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c0 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f6 d.length) &&
 beq f (l5 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma c5 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m0 M d e i=true)
  (hl:c0 M g h K f=true) :
  d7 M d e i g h K f=true:=by
 unfold d7;unfold m0 at hb;unfold c0 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Vh (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W F)
  (A:W ℕ) :
  x3 M d g j h i K f e A =
   (d7 M d g j h i K f &&
   decide (e.map F.tt).Nodup &&
   e.all (E5 M (t4 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Eo:∀ (xs d:W ℕ) (y:ℕ),y ∈ u6 xs d<->y ∈ xs\/y ∈ d:=by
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
lemma Vi:∀ (xs d:W ℕ),d.Nodup->(u6 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[u6,ite_eq_left hc];exact ih d h
  . rw[u6,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma bU (d e:W (ℕ×ℕ)) (w:ℕ):(F4 d e w).tt=w:=rfl
lemma Xv (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (F4 d e)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,bU]
lemma Es (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j3 M d e A).map F.tt =
   u6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xv _ _ _
lemma Xq {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E5 M d e (F4 d e y)=true:=by
 unfold E5 F4;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Eq {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:F}
  (hw:w ∈ j3 M d e A) :
  ∃ x ∈ A,w=F4 (t4 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j3,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Eo _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma W3 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d7 M d f j g i K e=true) :
  x3 M d f j g i K e (j3 M d e A) A=true:=by
 rw[Vh,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Es];exact Vi _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Eq hw;exact Xq (by rw[i3,i3,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j3 M d e A).map F.tt).contains (land x M))=true
   rw[Es]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Eo _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Eq hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Yc ha hl
lemma Um {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Th {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:Y M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (D6 (N7 (Dh (o4 d)) f (le_refl 1)) hS)
lemma En {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W F}
  {A zu:W ℕ}
  (zr:x3 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>I3 M zu l&&w9 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n5 (e6 M) (g2 M) d 1 0 zs (l.map F.tt).toFinset) :
  V M A K zu:=by
 unfold x3 at zr
 simp only[ah,cj,beq_eq,ble_eq,i3,r7,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=t4 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=W7 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map F.tt).Nodup:=by
  have ql:(l.map F.tt).Sublist (z.map F.tt):=List.Sublist.map F.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  O1 (zj w (ca.mp hw).1)
 have zq:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[l8,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n5 (e6 M) (g2 M) d 1 0 zs (l.map F.tt).toFinset:=zq ▸ qe;have htr':=o4 hpor'
 have zt:l.length<=K+1:=by
  have:=o7 htr';rw[bR za,cb] at this;omega
 have qp:=M4 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H7 j (by omega)
 have zb:=m1 e.length (l5 K e) (f5 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q6 (fun M'=>l8 M' A) e K 1 (o - f5 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l8 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f5 l)&&&m=m:=by
  rw[qa];exact D3 (avM_fn:=fun M'=>l8 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D1 v j htr';rw[hl,z6] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z3] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have qw:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply xb;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . have xa:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xa,z0]
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z3] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,V6,H6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:w9 zv m o K l=true:=by
  unfold w9;simp only[xj,aj,ak,ah,ble_eq,beq_eq,i3];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact D1 v j htr'
    . simp only[ai];exact B8 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact U9 v za j htr' t h
    . rfl
 have zw:I3 M zu l=true:=by
  simp only[I3,bt,i3,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>I3 M zu l&&w9 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Ty {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W F}
  {A:W ℕ}
  (zt:x3 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (zv:w9 zn o j K f=true ->
   !j9 M d ze zn o K true 0 (sub j (f5 f)) f=true) :
  V M A K A:=by
 unfold x3 at zt
 simp only[ah,cj,beq_eq,ble_eq,i3,r7,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=t4 M d (List.range i8)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=W7 M d (List.range i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g4&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,qe,?_⟩
  . rw[zb];intro he;simp[he] at qm
  . rw[zb];intro he;simp[he] at ql
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz qq qa;rw[<- t] at qa;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have qh:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have qp:=qq u z1;rw[zf] at qp;exact decide_eq_true qp
 have m:∀ w ∈ f,d6 M s e w:=fun w hw=>O1 (zm w hw)
 have qg:(f.map F.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[l8,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n5 (e6 M) (g2 M) d 1 0 zs (f.map F.tt).toFinset:=qg ▸ qa;have htr':=o4 hpor'
 have zu:f.length<=K+1:=by
  have:=o7 htr';rw[bR g,cb] at this;omega
 have qj:=M4 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=H7 m (by omega)
 have zc:=m1 e.length (l5 K e) (f5 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q6 (fun M'=>l8 M' A) e K 1 (j - f5 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have xe:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l8 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xe.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f5 f)&&&o=o:=by
  rw[zj];exact D3 (avM_fn:=fun M'=>l8 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D1 r m htr';rw[hl,z6] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z3] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have qs:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply qn;apply aw;intro b
      by_cases hb':b < i8
      . by_cases za:M.testBit b=true
        . have qy:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[qy,za]
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z3] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,V6,H6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:w9 zn o j K f=true:=by
  unfold w9;simp only[xd,aj,ak,ah,ble_eq,beq_eq,i3];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact D1 r m htr'
    . simp only[ai];exact B8 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact U9 r g m htr' z h
    . rfl
 have h1:=Eb (avM_fn:=fun M'=>l8 M' A) qo qn r v K true 0
  (j - f5 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j9 M d ze zn o K true 0 (j - f5 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma B4 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d7 M d f j g h K e=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f5 (j3 M d e A)),j3 M d e A⟩]:W h9).all
   (fun s=>!j9 M d f j g K true s.ls s.pz s.ws)=true) :
  V M A K A :=
 Ty (W3 k) hL (fun _=>by simpa using i)
lemma Ua {K m:ℕ}
  (d:U.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (h:V b4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n5 (e6 b4) (g2 b4) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=bt.mp d x (N5 U m x hx);simpa[ah,i3,and_assoc] using hp
 have ht:g4&&&b4=g4:=G5.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':Y M A' k):Y M A k:=Ue h h'
lemma b3 (am:ℕ) {M k:ℕ} (h:c6 M k):Y M (B am) k:=To am h
lemma a8 {M k:ℕ} (h:c6 M k):Y M U k:=h
lemma c9 {M k:ℕ} (h:Y M U k):c6 M k:=h
lemma d4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=Vl w hA h1 h2
lemma d0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:V M A K req'):V M A K d:=Um e h
lemma x9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:Y M A K):V M A K d:=Th d h
lemma k4 {M K:ℕ} {A:W ℕ} (h:V M A K []):Y M A K:=U2 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def P4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma De {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ P4 M A<->x ∈ l8 M A:=by
 simp only[P4,l8,ca,az,bi,aF,
  ah,cj,i3]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m9 xs M) M'&&beq (m9 xs (land g4 M)) (land g4 M')&&(P4 M A).all (fun x=>(P4 M' A').contains (m9 xs x))
lemma a3 {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:Y M' A' k):Y M A k:=by
 unfold X at d;simp only[ah,beq_eq,i3,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Tx xs M (g4&&&M) k 1 (l8 M A) hb;rw[hM,hT] at hb';apply h;apply D6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact De.mp (e x (De.mpr hx))
lemma W0:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z8
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (N5 xs (m/2) x e),W0 xs (m/2) d.2⟩
  . exact W0 xs (m/2) d.2
def g8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b4) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma i1 {M_sub K_sub K m:ℕ}
  (p:U.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (z1:U.Nodup)
  (d:g8 M_sub K_sub K (B m)=true)
  (hL:Y M_sub (B m) K_sub) :
  V b4 (B m) K (B m):=by
 unfold g8 at d;simp only[ah,cj,beq_eq,ble_eq,i3] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&b4=g4:=G5.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=bt.mp p x (N5 U m x hx);simpa[ah,i3,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l8,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o4 k
 have g:∀ t ∈ (B m).toFinset,k5 M_sub (l8 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Df j z0 z zs 1 (B m).toFinset (l8 M_sub (B m)) y g;have q:(B m).Nodup:=W0 U m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=true)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=true)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (N7 z2 e (le_refl 1))
def D8 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W F->W ℕ->ℕ->ℕ->ℕ->W F->W h9
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W h9) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W h9) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l6 e l) (beq len K))
       (beq (c8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W h9) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W h9)
       (Bool.rec (motive:=fun _=>W h9) []
        (D8 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W h9) []
       (L4 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W h9) []
         (L4 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W h9) []
           (D8 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def n7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W F):W h9:=D8 h e K g M d (E6 true d) 0 f 0 []
lemma Xo (l1 l2:W F):f5 (l1++l2)=f5 l1+f5 l2:=by
 induction l1 with
 | nil=>simp[f5]
 | cons w ws ih=>change w.c+f5 (ws++l2)=(w.c+f5 ws)+f5 l2;omega
lemma Xz {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,s6,s5];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma U4 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W F} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=false:=by
 rw[m2];simp only[List.any_eq_false];intro w hw;have h1:=Xz (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Di {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W F} (g:∀ w ∈ ws,d6 M d f w) (h:c8 false ws=2^d.length - 1) :
  c8 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m2,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m2,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[U4 g r i,ax];simp[hr]
lemma Dc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W F} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c8 true (l1++l2)=2^d.length - 1) :
  lor (c8 true l1) (c8 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 true l1)|||(c8 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,y9,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m2,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 true ws).testBit r=true:=by
      rw[m2,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[U4 h r j,U4 g r j,ax];simp[hr]
lemma Ui {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W F} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l5 K d - f5 (p++q))&&&f6 d.length=f6 d.length) :
  (l5 K d - f5 p)&&&f6 d.length=f6 d.length:=by
 have u:=M4 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H7 n (by omega);have j:=H7 m (by simp at t;omega)
 have i:=m1 d.length (l5 K d) (f5 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m1 d.length (l5 K d) (f5 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t9 d.length _ i.1] at hg;rw[t9 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h8 p f<=h8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[ci,h8];exact Nat.add_le_add_left ih _
 omega
lemma Dd {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W F),
   l2.Sublist ws ->
   ((d.reverse++ws).map F.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   I3 M zb (d.reverse++l2)=true ->
   w9 (2^e.length - 1) (f6 lanes.length) (l5 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l5 K lanes - f5 (d.reverse++l2),d.reverse++l2⟩:h9) ∈
    D8 (2^e.length - 1) (f6 lanes.length) K zb M ws (E6 true ws)
     d.length (l5 K lanes - f5 d.reverse) (c8 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold w9 at q;simp only[ah,cj,ble_eq,beq_eq,i3] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Di o hnc
  unfold D8
  have zi:(!d.isEmpty&&beq (c8 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l6 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l5 K lanes - f5 d.reverse,d.reverse⟩:h9) ∈
   Bool.rec (motive:=fun _=>W h9) [] [⟨0,l5 K lanes - f5 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l6 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold w9 at i;simp only[ah,cj,ble_eq,beq_eq,i3] at i
  have l:c8 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Di zm hnc
  rw[Xm true (w::ws)];unfold D8;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map F.tt hsub').subset za)
   have k:lor (c8 true d.reverse) (c8 true ws)=2^e.length - 1 :=
    Dc hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map F.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map F.tt)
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
   have zd:f5 (w::d).reverse=f5 d.reverse+w.c:=by
    rw[be,Xo];change f5 d.reverse+(w.c+0)=_;omega
   have zf:sub (l5 K lanes - f5 d.reverse) w.c =
     l5 K lanes - f5 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l5 K lanes - f5 (w::d).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Ui zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 true d.reverse) w.s1=c8 true (w::d).reverse:=by
    rw[be,y9];change (c8 true d.reverse)|||w.s1=(c8 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 true (w::d).reverse) (c8 true ws)=2^e.length - 1:=by
    apply Dc hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Z5,zf,i3,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map F.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Vd {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W F}
  {A zr:W ℕ}
  (zc:x3 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,Y p.1 A (p.2 - 1))
  (zq:(n7 zf k g K zr M m).all
   (fun s=>!j9 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  V M A K zr:=by
 have zz:=zc;unfold x3 at zc
 simp only[ah,cj,beq_eq,ble_eq,i3,r7,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=t4 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=W7 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (e6 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>O1 (zd w hw);apply En zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f5 l,l⟩:h9) ∈ n7 zf k g K zr M m:=by
  unfold n7;rw[zi,r,t]
  have h1:=Dd qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f5,c8] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map F.tt).Nodup:=n.sublist (j.map F.tt);have htr':=o4 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o7 htr';rw[bR zj,cb] at this;omega
 have qa:=M4 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H7 zg (by omega)
 have y:=m1 d.length (l5 K d) (f5 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q6 (fun M'=>l8 M' A) d K 1 (g - f5 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l8 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Eb (avM_fn:=fun M'=>l8 M' A) qg qf zn o K true 0
  (g - f5 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f5 l,l⟩ ze;change !j9 M e z1 zf k K true 0 (g - f5 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d7 M d g j f h K e=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:(n7 j f h K k M (j3 M d e A)).all
   (fun s=>!j9 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K k :=
 Vd (W3 l) hL i
lemma e8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d7 M d g j f h K e=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:(n7 j f h K [] M (j3 M d e A)).all
   (fun s=>!j9 M d g j f K true s.ls s.pz s.ws)=true) :
  Y M A K :=
 U2 (c7 k hL i)
lemma r4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d7 M d g j f h K e=true)
  (hL:∀ p ∈ e,c6 p.1 (p.2 - 1))
  (i:(n7 j f h K [] M (j3 M d e U)).all
   (fun s=>!j9 M d g j f K true s.ls s.pz s.ws)=true) :
  c6 M K :=
 Dz (e8 k (fun p hp=>Un (hL p hp)) i)
lemma Tn {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W F}
  (hI:g=j3 M d e A)
  (l:d7 M d f k h i K e=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f5 g),g⟩]:W h9).all
   (fun s=>!j9 M d f k h K true s.ls s.pz s.ws)=true) :
  V M A K A:=by
 subst hI;exact B4 l hL j
lemma Dp {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W F}
  (hI:j=j3 M d e A)
  (m:d7 M d g k f h K e=true)
  (hL:∀ p ∈ e,Y p.1 A (p.2 - 1))
  (i:(n7 k f h K l M j).all
   (fun s=>!j9 M d g k f K true s.ls s.pz s.ws)=true) :
  V M A K l:=by
 subst hI;exact c7 m hL i
abbrev q7 (cell target ngoal m60 guard k:ℕ) (s:h9):ac :=
 !j9 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev A3 (cell target ngoal m60 guard k:ℕ) (q:ac×h9):ac :=
 !j9 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (n7 M60 GD BI K req M (j3 M T L A)).all (q7 M T NG M60 GD K)
lemma Wu {K u t:ℕ} {masks:W ℕ}
  (z1:d7 b4 g4 t u 0 0 K []=true)
  (v:U.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (z0:(n7 u 0 0 K [] b4 (j3 b4 g4 [] U)).all
   (fun s=>masks.any (fun m=>s.ws.map F.tt==B m))=true)
  (every:∀ m ∈ masks,V b4 (B m) K (B m)) :
  c6 b4 K:=by
 have d:=W3 (A:=U) z1;have z:=d;unfold x3 at d
 simp only[ah,cj,beq_eq,ble_eq,i3,r7,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t4 b4 g4 (List.range i8)
 have k:∀ w ∈ j3 b4 g4 [] U,d6 b4 r [] w :=
  fun w hw=>O1 (g w hw)
 apply Dz;apply U2;apply En z a5;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (j3 b4 g4 [] U):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f5 l,l⟩:h9) ∈
   n7 u 0 0 K [] b4 (j3 b4 g4 [] U):=by
  unfold n7
  have h1:=Dd (lanes:=[]) z2 (fun _ h=>by cases h)
   (j3 b4 g4 [] U) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f6,l5] using y)
  rw[q];simpa[f5,c8,f6,l5] using h1
 have h:=bt.mp z0 ⟨0,0 - f5 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Ua v (every m hm) zs hz hp
abbrev dg:=[(664537575,10)]
abbrev dh:=[(50175937408,10)]
abbrev di:=[(37590141155,9)]
abbrev dj:=[(42540468672,10),(42540466215,10)]
abbrev dk:=[(54774202419,9)]
abbrev dl:=[(37590138915,8)]
abbrev dm:=[(647498112,7),(596379840,7)]
abbrev dn:=[(119275968,8)]
abbrev dp:=[(119275527,8)]
abbrev dq:=B 3967
abbrev dr:=B 4094
abbrev ds:=B 4093
abbrev dt:=B 4031
abbrev du:=B 3583
abbrev dv:=B 4087
abbrev dw:=B 3839
abbrev dx:=B 2047
abbrev dy:=B 3966
abbrev dz:=B 4079
abbrev ea:=B 4063
abbrev eb:=B 4030
abbrev ec:=B 3071
abbrev ed:=B 3959
abbrev ee:=B 3582
abbrev ef:=B 3951
abbrev eg:=B 3835
abbrev eh:=B 2046
abbrev ei:=B 4091
abbrev ej:=B 4029
abbrev ek:=B 3965
abbrev el:=B 3963
abbrev em:=B 2031
abbrev en:=B 4023
abbrev eo:=B 3838
abbrev ep:=B 3581
abbrev er:=B 3999
abbrev es:=B 3837
abbrev et:=B 3935
abbrev eu:=B 3551
abbrev ev:=B 3069
abbrev ew:=B 3823
abbrev ex:=B 2045
abbrev ey:=B 3070
abbrev ez:=B 3831
abbrev fa:=B 2039
abbrev fb:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fc:=34905131040
abbrev fd:=1090785345
abbrev fe:=2181570690
abbrev ff:=4363141380
abbrev fg:=17452565520
abbrev fh:=16515072
abbrev fj:=67645734912
abbrev fk:=0x10842108421084210842108421084210
abbrev fl:=0xffffffffffffffffffffffff
abbrev fm:=54774205683
abbrev fo:=0x7fffffffffffffff
abbrev fp:=1056964608
abbrev fq:=0xffffffffffffffffffffffffffffffffffff
abbrev fr:=0x7ffffffffffffffffffffff
abbrev fs:=8726282760
abbrev ft:=937168375
abbrev fu:=0x7ffffffffffffffffffffffff
abbrev fv:=0xffffffffffffffff
abbrev fw:=50175937454
abbrev fx:=0xfffffffffffffffffffffffff
abbrev fy:=0xfffffffffffffff
abbrev fz:=664537575
abbrev ga:=55630052544
abbrev gb:=0x21084210
abbrev gc:=0x842108421084210
abbrev gf:=67628691328
abbrev gg:=0x7ffffffff
abbrev gh:=12425954474
abbrev gi:=937390135
abbrev gj:=0x1084210
abbrev gk:=54774411315
abbrev gl:=42540468711
abbrev gm:=664537536
abbrev gn:=937393655
abbrev gp:=56293522261
abbrev gq:=46182173419
abbrev gr:=7190235
abbrev gu:=503441310
abbrev gv:=0x84210
abbrev gw:=54761045235
abbrev gx:=37590141155
abbrev gy:=0x108421084210
abbrev gz:=0x421084210
abbrev ia:=53700406450
abbrev ib:=528222175
abbrev ic:=0x842108421084210842108421084210
abbrev ie:=988286650
abbrev ig:=4981971
abbrev ii:=50175937408
abbrev ij:=3222011907
abbrev ik:=0x1411026067477086c968a64b44d40e7928d38948558167d7
abbrev il:=53700201600
abbrev im:=51544328273
abbrev io:=939527736
abbrev ip:=3229877410
abbrev iq:=612631714
abbrev ir:=391906775
abbrev it:=28998108891
abbrev iu:=11351883946
abbrev iv:=0x7fffffffffffff
abbrev iw:=647498112
abbrev ix:=324536661
abbrev iy:=58902187392
abbrev iz:=55629843648
abbrev ja:=42540468672
abbrev jb:=38824053508
abbrev jc:=0xfffffffff
abbrev jd:=0x8020638c6926536146d571675781e
abbrev je:=596379840
abbrev jf:=108186
abbrev jg:=63250108032
abbrev jh:=53700198400
abbrev ji:=37590141120
abbrev jj:=0x1432c944f5d575b8e1
abbrev jk:=1005326075
abbrev jl:=2884299
abbrev jm:=58902405174
abbrev jn:=369100182
abbrev jo:=0xffffffffffffff
abbrev jp:=0x42108421084210
abbrev jq:=258048
abbrev jr:=0x1418d35df2d944d74785525b08481652221c39068a792198
abbrev js:=6817434
abbrev jt:=9175075
abbrev ju:=54774202419
abbrev jv:=52626197617
abbrev jw:=41886154791
abbrev jx:=28991031003
abbrev jy:=0x8421084210
abbrev jz:=7079643
abbrev kc:=0xfffff
abbrev kd:=838864050
abbrev ke:=62174531193
abbrev kf:=55616474355
abbrev kg:=54774414579
abbrev kh:=50175934510
abbrev kk:=45812812458
abbrev kl:=45801802368
abbrev km:=38177341475
abbrev kn:=37590138915
abbrev ko:=37580963875
abbrev kp:=20406076608
abbrev kq:=11351950464
abbrev kr:=10740040320
abbrev ks:=7633633287
abbrev kt:=715655850
abbrev ku:=2622090
abbrev kv:=16912
abbrev kx:=62292471424
abbrev ky:=51863238720
abbrev kz:=47982837804
abbrev la:=42540466215
abbrev lc:=3766813824
abbrev ld:=36516134946
abbrev lf:=15267267456
abbrev lg:=13110450
abbrev lh:=469762076
abbrev li:=238551950
abbrev lj:=234881934
abbrev lk:=0x3fffffffffffff
abbrev ll:=9177315
abbrev lm:=2883595
abbrev ln:=3229876386
abbrev lp:=834931776
abbrev lq:=612630690
abbrev lr:=56276740864
abbrev lu:=55630049280
abbrev lv:=54774411264
abbrev lw:=54525955200
abbrev lx:=50163878830
abbrev ly:=41439723558
abbrev lz:=38177343715
abbrev ma:=33806092255
abbrev mb:=20401095891
abbrev md:=119275968
abbrev me:=2425994
abbrev mf:=12848241
abbrev mg:=0x7c178349502161b30f1898840054977a361d31118b78249402061a30e188
abbrev mh:=0x4d63a036241f3e131e4631ca39a41c3593db31845d3823444013c3300445
abbrev mi:=0x470887a100918361b30f4957a218a00461c3104967a300b18561d311497
abbrev mj:=715655808
abbrev ml:=654313959
abbrev mm:=637536678
abbrev mo:=612696098
abbrev mq:=402654744
abbrev mr:=324694037
abbrev ms:=3229876258
abbrev mt:=62174761017
abbrev mu:=62159818809
abbrev mv:=55630049331
abbrev mw:=55616683200
abbrev mx:=45108341376
abbrev my:=45108169386
abbrev mz:=41449684992
abbrev nd:=38706612549
abbrev nf:=31625054045
abbrev ng:=20406154432
abbrev nh:=15270937472
abbrev ni:=14176747533
abbrev nj:=13372659
abbrev nl:=13315200
abbrev nm:=0x2108421084210
abbrev nn:=5059776
abbrev np:=1835015
abbrev nq:=783813504
abbrev nr:=664694823
abbrev nt:=637534246
abbrev nv:=612697250
abbrev nx:=503318430
abbrev ny:=494143325
abbrev nz:=324696405
abbrev oa:=3833856162
abbrev ob:=3221292194
abbrev oc:=0x8948168d38557927d770868a7476c960664b10214140e44d
abbrev od:=0x7c184388478549702361d31118b0024947a061a30e188780
abbrev oe:=0x5df4e356149e5225a074764b6c960668a70844d390141084
abbrev og:=0x5845404834c15c55022463cc59c49855b4d95dd51a55285e
abbrev oh:=0x20008638c69251881e1c165328310940f71559b8a12c5757
abbrev oi:=6922266
abbrev oj:=63265546240
abbrev ol:=54760836339
abbrev oo:=54525952000
abbrev oq:=53700403250
abbrev os:=53687094450
abbrev ot:=51544469521
abbrev ou:=51539804208
abbrev ov:=51266718703
abbrev ow:=34360265281
abbrev ox:=32715696000
abbrev oy:=25088062912
abbrev oz:=20406153216
abbrev pa:=16361718735
abbrev pb:=11821908138
abbrev pc:=11814044363
abbrev pd:=11813520522
abbrev pe:=612630656
abbrev pf:=51906885
abbrev pg:=436265748
abbrev ph:=119275527
abbrev pk:=0x4c04815025435845c53463073883c940a44b6587de
abbrev pl:=7635468295
abbrev pm:=5059795
abbrev pn:=4764241
abbrev po:=3933135
abbrev pp:=3229941794
abbrev pt:=112347
abbrev pu:=1039404925
abbrev pv:=0x84210842108421084210
abbrev pw:=0xfffffffffffffffffffffffffffffffffffffff
abbrev px:=67175562
abbrev py:=63265312384
abbrev qa:=63250108090
abbrev qb:=62292233914
abbrev qc:=62277029562
abbrev qd:=61069069880
abbrev qe:=59993193920
abbrev qf:=54774414528
abbrev qg:=54761041971
abbrev qh:=53448281152
abbrev qi:=52626395136
abbrev qj:=52613550129
abbrev qk:=52613352561
abbrev ql:=51906880
abbrev qm:=51539753041
abbrev qn:=50176125824
abbrev qo:=45812812416
abbrev qp:=45801799680
abbrev qq:=44023414825
abbrev qr:=41449685030
abbrev qs:=37077647394
abbrev qt:=34360264769
abbrev qu:=28998219483
abbrev qv:=27924211328
abbrev qw:=27917395584
abbrev qx:=25082033600
abbrev qy:=16357786575
abbrev qz:=10226151
abbrev ra:=0xc0300ffffe700c060300601048e381020420
abbrev rb:=0xc030000000700c0603006010471c01020420
abbrev rc:=0xc030000000700c0603006010400001020420
abbrev rd:=0xa0280a018140281ffffd504104102080f1c0
abbrev re:=0xa0280a018140280000015041041020870e00
abbrev rf:=0xa0280a018140280000015041041020800000
abbrev rg:=0x7c18438848c5802780
abbrev rh:=0x493ff090481204828147ff03810408201007
abbrev ri:=0x490000904812048281440000710408201038
abbrev rj:=0x490000904812048281440000010408201000
abbrev rk:=0x380c0380c1ffffe180c01800200247190210
abbrev rl:=0x380c0380c000000180c01800200238e10210
abbrev rm:=0x380c0380c000000180c01800200200010210
abbrev rn:=0x1435d58e175b44f2c9
abbrev ro:=0x12449527fe84912914888920801c10402041
abbrev rp:=0x124495240084912914888920802390402041
abbrev rq:=0x124495240084912914888920800010402041
abbrev rr:=872628276
abbrev rt:=872418612
abbrev ru:=869216307
abbrev rv:=6923930
abbrev rx:=6555225
abbrev ry:=458752853
abbrev rz:=443025050
abbrev sc:=357912576
abbrev sd:=102236166
abbrev se:=0xc02463cc5526d885e0c22483ce5546da860
abbrev sf:=0x7038070380e039ff03c0708108104170008
abbrev sg:=0x7038070380e0380003c070810810410f008
abbrev sh:=0x7038070380e0380003c0708108104100008
abbrev si:=0x4824ffe25ffc25048220482070038008104
abbrev sj:=0x4824002240042504822048208c046008104
abbrev sk:=0x48240022400425048220482000000008104
abbrev sl:=0x3ffff
abbrev sn:=0xc0700c060180607fffff04004082080e38
abbrev so:=0xc0700c06018060700000040040820801c7
abbrev sp:=0xc0700c0601806070000004004082080000
abbrev sq:=0x3ff000000000000003ff03f0000000003f
abbrev sr:=0x3ff000000000000003ff03800000000007
abbrev ss:=2759917602
abbrev su:=0x18ce2f2acf1395273956b5ad6b5b5ad6
abbrev sv:=0xffffe000000000000000fff80000000
abbrev sw:=0xffffe0000000000000008e380000000
abbrev sx:=0xffc01ff8000000000000fc07e000000
abbrev sy:=0xffc01ff800000000000070038000000
abbrev s2:=0x1084210800100420084000042000421
abbrev s3:=0x1084200002000000004010000108400
abbrev s4:=0x1084000802000400000200800000021
abbrev s8:=0x1004210800000400004000002000021
abbrev s9:=0x1000000040000020000010040000001
abbrev ta:=0x1000000000000020000010800008001
abbrev tb:=69469322
abbrev tc:=5058579
abbrev td:=13315250
abbrev te:=13045809
abbrev tf:=0x8ce5295295adef7bdef7bdef6b4ed6
abbrev tg:=0x8c02c644c5d275815e7c1802843884
abbrev th:=0x8438028847582c68c015e44c5d27c1
abbrev ti:=0x2400c63cc5526d885e1c12022842c5
abbrev tj:=0x1570940520d501311665834c1c67de
abbrev tk:=0x80200002000001000000002108400
abbrev tm:=0x80000842000001080200002108400
abbrev tn:=0x80000040108401000000040000000
abbrev tp:=0x80000002008001000010002000000
abbrev tq:=0x3fe00000000000000003f80000000
abbrev tr:=0x3fe00000000000000001c00000000
abbrev ts:=939757112
abbrev tu:=920346678
abbrev tv:=869219520
abbrev tw:=869010675
abbrev tx:=732695275
abbrev ty:=704645802
abbrev tz:=570427554
abbrev ua:=547357866
abbrev ub:=494260253
abbrev uc:=460175067
abbrev ud:=440928784
abbrev ue:=436209306
abbrev uf:=369188886
abbrev ug:=369098774
abbrev uh:=0x4010000100000084210842008000
abbrev ui:=0x4000002000000000200840000020
abbrev uj:=0x4000000100000000210800100020
abbrev uk:=0x4000000000420084200000000000
abbrev ul:=64340627195
abbrev um:=63265549952
abbrev uo:=63265312442
abbrev uq:=62292467712
abbrev ur:=62292233856
abbrev ut:=61083749888
abbrev uu:=61069295672
abbrev uv:=61069066240
abbrev uw:=60129545784
abbrev ux:=59978550775
abbrev uy:=59056029175
abbrev uz:=57996435510
abbrev va:=56142487572
abbrev vb:=56142334208
abbrev vc:=55616474304
abbrev vd:=53700403200
abbrev ve:=51858376785
abbrev vf:=51544471633
abbrev vg:=51544467472
abbrev vh:=51539610672
abbrev vi:=51254397935
abbrev vj:=47994372096
abbrev vk:=45812981760
abbrev vl:=45108166656
abbrev vm:=42530242599
abbrev vn:=41886157287
abbrev vo:=41449687424
abbrev vp:=41439723520
abbrev vq:=40349204517
abbrev vr:=38656278533
abbrev vs:=38177343680
abbrev vt:=38168168640
abbrev vu:=37590284515
abbrev vv:=37590282275
abbrev vw:=34528037376
abbrev vx:=34360262657
abbrev vy:=33294125023
abbrev vz:=30534533120
abbrev wc:=30064772864
abbrev wd:=28991141595
abbrev we:=27924104832
abbrev wf:=25087968704
abbrev wg:=20724843712
abbrev wh:=20406153235
abbrev wi:=20406075411
abbrev wj:=17184588369
abbrev wk:=17179869777
abbrev wl:=11811161226
abbrev wm:=11284775082
abbrev wn:=0x200840100421000010000108421
abbrev wo:=0x200002008000004000000008400
abbrev wp:=0x200000108401080210802100000
abbrev wq:=0x1ffffe00000000000007ff80000
abbrev wr:=0x1ffffe000000000000047180000
abbrev wt:=0x10000000000000000842100001
abbrev wu:=4981952
abbrev wv:=7518027783
abbrev ww:=3758097570
abbrev wx:=3229942946
abbrev wy:=3222012096
abbrev wz:=2759853184
abbrev xd:=2155938978
abbrev xe:=208050
abbrev xf:=13312050
abbrev xg:=0xffffffff
abbrev xh:=0x840100020004210042008020
abbrev xi:=0x42008421084000840008421
abbrev xj:=0x2008421084200840100021
abbrev xk:=0x1ffffc000000000007ffc0
abbrev xl:=0x1ffffc000000000000f1c0
abbrev xm:=0x1ff000000000000007f000
abbrev xn:=0x1ff0000000000000070000
abbrev xo:=971247225
abbrev xp:=954207744
abbrev xq:=920128950
abbrev xr:=905973174
abbrev xt:=903303168
abbrev xu:=886259712
abbrev xv:=839068850
abbrev xw:=839068800
abbrev xx:=839065600
abbrev xy:=835129344
abbrev xz:=74898
abbrev xO:=704645760
abbrev xP:=664697319
abbrev xQ:=647498150
abbrev xR:=630458688
abbrev xS:=596379875
abbrev xT:=547620010
abbrev xU:=511305630
abbrev xV:=511305600
abbrev xW:=511182750
abbrev xX:=457706065
abbrev xY:=391905303
abbrev xZ:=357826560
abbrev ya:=324534613
abbrev yc:=255591375
abbrev yd:=234881038
abbrev ye:=221511693
abbrev yf:=19026
abbrev yg:=119275520
abbrev yh:=117440960
abbrev yi:=117440519
abbrev yj:=100687878
abbrev yk:=0x119ce72
abbrev yl:=8915106
abbrev ym:=8128479
abbrev yn:=6923904
abbrev yo:=6656025
abbrev yp:=6123543
abbrev yq:=524865
abbrev yr:=4980755
abbrev yu:=212211
abbrev yv:=0x8c634a5294a52948ca53
abbrev yw:=0xfffff00000000000fff
abbrev yx:=0xfffff00000000000e38
abbrev yy:=(1690,5)
abbrev yz:=(3250,5)
abbrev yA:=(jt,5)
abbrev yB:=(mf,6)
abbrev yC:=(nj,8)
abbrev yD:=(lm,5)
abbrev yE:=(ko,5)
abbrev yF:=(jz,8)
abbrev yG:=(ij,5)
abbrev yH:=(ft,11)
abbrev yI:=(ld,5)
abbrev yJ:=(iw,7)
abbrev yK:=(ig,6)
lemma h7:U.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true:=by decide +kernel
lemma i2:U.Nodup:=by decide +kernel
abbrev Tg:List (ℕ×ℕ):=[]
abbrev Sc:List (ℕ×ℕ):=[]
abbrev Sd:List (ℕ×ℕ):=[]
abbrev Se:List (ℕ×ℕ):=[]
abbrev Sf:List (ℕ×ℕ):=[]
abbrev Sg:List (ℕ×ℕ):=[]
abbrev Sh:List (ℕ×ℕ):=[]
abbrev Si:List (ℕ×ℕ):=[]
abbrev Sj:=[(jf,6)]
abbrev Sk:List (ℕ×ℕ):=[]
abbrev Sl:=[(oo,5)]
abbrev Sm:=[(rx,7),(yn,6),(pm,8),(jf,7)]
abbrev Sn:=[yy,(js,7),(pm,8),(jl,7)]
abbrev So:=[(rx,7),(jl,6),(pt,7),(ig,7),(nn,7)]
abbrev Sp:=[(rx,7),(yn,6),yK,yy,(js,7),(pm,8)]
abbrev Sq:=[(js,6),(jf,6),(yn,6),(oi,6)]
abbrev Sr:=[(45108169344,7)]
abbrev Gc:=[yE,(ks,6)]
abbrev Gd:=[(jz,9)]
abbrev Ge:=[(ku,5),yy]
abbrev Gf:=[(jf,7),(798723,5),(xz,5),yD,(jl,7),(js,7)]
abbrev Gg:=[yF,(jf,7),(xz,5),yy,(oi,6),yD,(yo,6)]
abbrev Gh:=[(lj,7),(369190272,6)]
abbrev Gi:=[(jf,6),(lj,6),(114716,5)]
abbrev Gj:=[(nx,8)]
abbrev Gk:=[(jn,7)]
abbrev Gl:=[(jf,7)]
abbrev Gm:=[(lj,6),(jf,6),(jn,6)]
abbrev Gn:=[yF,(po,7)]
abbrev Go:List (ℕ×ℕ):=[]
abbrev Gp:=[yD]
abbrev Gq:=[(ym,9),(gr,10),(yp,7),(3993615,7),(124830,8)]
abbrev Gr:=[(kr,5),(vz,5),(uv,5),(vj,7),(we,7),(uq,8),(kx,10),(py,10),(qn,11),(vl,5),(qw,7),(nh,8)]
abbrev Gs:=[(np,5)]
abbrev Gt:=dp
abbrev Gu:List (ℕ×ℕ):=[]
abbrev Gv:=dn
abbrev Gw:=[(ig,7),(wu,5),(yg,5),(np,5),(xZ,5)]
abbrev Gx:=[(je,7),(yh,5),yJ]
abbrev Gy:=[(wc,5),(kx,10),(ox,9),(qn,11),(ut,9),(477103872,8)]
abbrev Gz:=[(io,6)]
abbrev Ha:=[(954433536,6),(60144451584,6),(oj,9),(27924209664,6),(xp,6),(3670912,5),(7454720,5),(477102080,5),(kr,5),(wc,5),(30064885760,5),(vz,5),(43631247360,5),(60129771520,5),(uv,5),(vj,7),(we,7),(47994552320,8),(uq,8),(kx,10),(xV,10),(py,10),(ox,9),(qn,11)]
abbrev Hb:=[(qp,5),(xO,5)]
abbrev Hc:=[(ly,7),(sd,5),(nt,5),(qs,5),yI]
abbrev Hd:=[(qp,5),(ly,7),(kz,7),(kl,8),(771754926,9)]
abbrev He:=[yI,yG,yA]
abbrev Hf:=[(kn,8),(ll,7),yE,yI,yG,(yl,5),yA]
abbrev Hg:=[(lf,7),(lj,7),(ks,7),(yd,5),(ni,7)]
abbrev Hh:=dm
abbrev Hi:=dn
abbrev Hj:=dn
abbrev Hk:=[yJ,(je,7),(yh,5)]
abbrev Hl:=dm
abbrev Hm:=[(qh,9),(jv,9),(xo,10),(rx,7),(60144225792,7),(ut,9),(61203287673,9)]
abbrev Hn:=[(ir,10)]
abbrev Ho:=[(kd,6),(je,6),(lp,6),yC]
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Hq:=[(os,6),(mb,6)]
abbrev Hr:=[yE,(xz,5),yz,(xe,7),(ol,8),(qg,8)]
abbrev Hs:=[(qk,8)]
abbrev Ht:=[(ou,5),(vh,5),yE,(xz,5),yz,(xe,7)]
abbrev Hu:=[(lp,6),yB,(xq,9),(ig,7),(fz,10)]
abbrev Hv:=[(os,6),(tz,5),(mb,6),(vc,8),(ol,8),(kd,7)]
abbrev Hw:=[(oo,5),(vt,6),(os,6),(tz,5),(qs,5),(mb,6),(vc,8),(ol,8)]
abbrev Hx:=dg
abbrev Hy:=[(ku,5)]
abbrev Hz:=[(ll,8)]
abbrev Ia:=[(xQ,9)]
abbrev Ib:=dg
abbrev Ic:=[(lp,6),(tw,9),(920128896,7),(jn,7),(fz,10)]
abbrev Id:=[(gm,9),(lg,7),(kd,7),(lp,7)]
abbrev Ie:=dg
abbrev If:=[(je,7),yJ]
abbrev Ig:=[(ml,8)]
abbrev Ih:=[yA,(sd,5),(nt,5),(qz,7),(ml,7)]
abbrev Ii:List (ℕ×ℕ):=[]
abbrev Ij:=[(qz,8)]
abbrev Ik:List (ℕ×ℕ):=[]
abbrev Il:=[(je,6),(iw,6),(mm,6),(xR,5)]
abbrev Im:=[(fz,9),(rt,6),(sd,5),(nt,5),(14421495,9),(jn,7)]
abbrev In:=[yK,(jn,6),yz,(ll,7),(mm,7),(yi,5)]
abbrev Io:=[(xr,8),yB,yK,(jn,6),(fz,9),yC,(rt,6),(nt,5),yz,yA,(xY,7)]
abbrev Ip:=[(gm,9)]
abbrev Iq:=dg
abbrev Ir:=[(iw,6),(ml,7),(fz,9),(rt,6),(ug,5),(jn,7)]
abbrev Is:=[(xr,8),(je,6),(lp,6),yB,(jn,6),(qz,7),(ml,7),(fz,9),yC,(xR,5),(rt,6),(xq,9)]
abbrev It:List (ℕ×ℕ):=[]
abbrev Iu:=[(kn,6),(wv,5)]
abbrev Iv:=dl
abbrev Iw:=dk
abbrev Ix:=[(pl,9)]
abbrev Iy:=dk
abbrev Iz:=dk
abbrev Ja:=[(jv,9)]
abbrev Jb:=[(qk,8)]
abbrev Jc:=[(ig,7),(kp,7),yG,yB]
abbrev Jd:=[(gx,10)]
abbrev Je:=[yE,yA,yz,yC,yB,(ju,7)]
abbrev Jf:=[yA,(ji,7),(ll,7)]
abbrev Jg:=[(il,7),(ig,7),(jv,8),(gx,9)]
abbrev Jh:=[(kp,7),(lg,7),(jv,9)]
abbrev Ji:=dl
abbrev Jj:=[yI,(wy,5),yG,(yl,5),(ji,7),(ll,7)]
abbrev Jk:=di
abbrev Jl:=[yC,yB,(ju,7),yE,yz,yA]
abbrev Jm:=[yC,(ji,6),(kn,6),yK,yB,(wi,5),(il,6),(54774205632,8),(ju,7)]
abbrev Jn:=[(rv,8),yF,(yo,6),(nn,6),(pt,7)]
abbrev Jo:=[(fm,10),(13578291,9)]
abbrev Jp:=[(vv,7),(xf,6),(nn,6),(qi,6),(oz,6),(nl,6),(ng,8),(td,8),(gw,9),(fm,10),(qf,9),(13581555,9)]
abbrev Jq:=[yJ,(mz,7)]
abbrev Jr:=[yJ,(mz,7),(il,7)]
abbrev Js:=[yJ,(lw,6),(il,6),(23991420288,6),(vo,8)]
abbrev Jt:=[yJ,(oo,5),(vp,5),(jh,5),(23991418880,5),(mz,7)]
abbrev Ju:=[(mb,6)]
abbrev Jv:=[(jl,8)]
abbrev Kc:=[(jl,6)]
abbrev Jw:=[yG,(yr,5),(mb,6),(jx,8),(js,7)]
abbrev Jx:=[(wy,5),yG,yK,yF,(kr,5),(ku,5),(mb,6),(jx,8)]
abbrev Jy:=[(ux,11),(kg,11),(jg,9),(km,9),(xt,8),(tv,10),(kh,10),(49085153325,10),(fz,10)]
abbrev Jz:=[(xx,5),(xy,7),(839065650,7),(13578291,9)]
abbrev Ka:=[(yd,5),(ug,5),(15267266560,5),(lj,7),(lf,7),(ks,7),(nf,10),(nx,9),(32715573120,9),(qy,10),(25081939415,10)]
abbrev Kb:=[(uw,6)]
abbrev Kd:=[(qc,7),(ur,8),(uw,6),(lg,6),(js,6),(my,7)]
abbrev Ke:=[(gr,10)]
abbrev Kf:=[(gr,10)]
abbrev Kg:=[(lg,7),(kd,7)]
abbrev Kh:=[yy]
abbrev Ki:=[(kt,8)]
abbrev Kj:=[(io,6),(lg,6),(rz,7),(kt,8)]
abbrev Kk:=[(kd,6),(io,6),(mj,6),(lg,6),(xp,6),(js,6),(rz,7)]
abbrev Kl:=[yA,yD,(kt,8)]
abbrev Km:=[(jz,9)]
abbrev Kn:=[yC,yA,(io,6),yB,(tx,9),(kd,7)]
abbrev Ko:=[yC,yF,(ie,9),yA,yD,yz,yy,(ty,6),yB,(mq,5),(tx,9)]
abbrev Kp:=[(ii,10),(kh,10)]
abbrev Kq:=[(kt,8)]
abbrev Kr:=[(qo,8)]
abbrev Ks:=[(ku,5),(kz,7),(kk,9),(li,8)]
abbrev Kt:=dh
abbrev Ku:=[(nh,9),(li,9)]
abbrev Kv:=[(lw,6),(kd,7),(qd,9),(kl,6),(27917289088,5),yy]
abbrev Kw:=[(je,7),(kp,7),(il,6),(lw,6),(qh,9)]
abbrev Kx:=[(783813550,10),(ii,10)]
abbrev Ky:=dh
abbrev Kz:=dh
abbrev La:=[(nq,9)]
abbrev Lb:=[(mm,6),(lj,6),(my,7),(kh,9),(li,8),(kt,8),(45801802410,8)]
abbrev Lc:=dh
abbrev Ld:=[(qo,8),(kt,7),(mm,6),(238551054,6),(my,7),(kk,9),(kz,6),(lx,9),(kh,9)]
abbrev Le:=[(js,7)]
abbrev Lf:=[(mq,5),(lh,5)]
abbrev Lg:=[(uu,8),(qq,5),(44711280681,7),(102425,5)]
abbrev Lh:=[(qb,9),(kh,9),(uc,11),(qu,11),(vi,11),(jf,7),(uo,11),(po,8),(uu,8),(mu,10),(qq,5),(114716,5)]
abbrev Li:=[(477216768,8),(sc,8),(469876764,8)]
abbrev Lj:=[(md,8),(ph,8),(xQ,9),(tz,5),(ml,8)]
abbrev Lk:List (ℕ×ℕ):=[]
abbrev Ll:=[(nt,5),(4792338,5),(rr,6),(yj,5)]
abbrev Lm:=[(te,6),yA,(tu,9)]
abbrev Ln:=[(te,6),(nr,8),(np,5),(yg,5),(xZ,5)]
abbrev Lo:=[(ru,10)]
abbrev Lp:=[(xu,6),(nr,8),(rr,6),(ug,5)]
abbrev Lq:=dp
abbrev Lr:=[(xf,6),(nr,8),(yr,5)]
abbrev Ls:=[(xt,8)]
abbrev Lt:=[(xu,6),(te,6),(nr,8),(rr,6)]
abbrev Lu:=[(sc,8)]
abbrev Lv:=[yH]
abbrev Lw:=[yH,(ru,10)]
abbrev Lx:=[(te,6),(yu,7),(gi,10),(ir,10),(nn,7)]
abbrev Ly:=[yH,(tv,10)]
abbrev Lz:=[(td,8),(xv,8),(nn,6),(gi,10),yH,(gm,9)]
abbrev Ma:=[(td,8),(xv,8),(xw,6),(13048945,7),(gi,10),yH,(nr,8)]
abbrev Mb:=dp
abbrev Mc:=[(nx,9)]
abbrev Md:=[yD,yy,yK,(jl,7),(js,7),(nx,8),(yi,5)]
abbrev Me:=[yF,yD,yy,(xW,9),(po,8),(ku,5),(ny,9),(255590415,8)]
abbrev Mf:=[yF,(yc,9),yD,(mq,5),yy,yK,(lj,6),(jn,6),(xY,7),(ye,6),(xW,9)]
abbrev Mg:=di
abbrev Mh:=[(it,10)]
abbrev Mi:=[(kf,10)]
abbrev Mj:=[(la,10),(gn,12),(nq,9),(kx,10),(oy,11),(vn,10),(vy,11),(ul,11)]
abbrev Mk:=[(qk,8),yE,(qj,8),(yu,8)]
abbrev Ml:=[(gw,11)]
abbrev Mm:=[(vs,8),(qf,9),(lw,6),(qi,6),(lu,9),(mw,9),(tv,10)]
abbrev Mn:=[(iz,10)]
abbrev Mo:=[(ng,8),(lw,6),(nl,6),(lu,9),(iz,9),(mw,9),(xx,5),(xy,7)]
abbrev Mp:=[(wg,7),(ng,8),(nl,6),(xw,6),(lu,9),(mw,9),(oo,5),(je,7),(ji,7)]
abbrev Mq:=[(iz,10)]
abbrev Mr:=[(ng,8),(je,6),(lu,9),(ji,7),(nl,7)]
abbrev Ms:=[(lu,9),(mw,9),(iz,10),(nn,7)]
abbrev Mt:=[(wg,7),(vs,8),(ng,8),(qf,9),(ji,6),(vt,6),(lw,6),(qi,6),(oz,6),(je,6),(nl,6),(lp,6),(nn,6),(lu,9),(iz,9),(mw,9)]
abbrev Mu:=[(oq,8)]
abbrev Mv:=[(qr,9)]
abbrev Mw:=[(58888249398,9),(sd,5),(nt,5),(rr,6),(yj,5),(ou,5),(4792338,5),(54526156850,8),(tu,9),(uz,9)]
abbrev Mx:=di
abbrev My:=dg
abbrev Mz:=[(511303710,10)]
abbrev Na:=[(tc,8)]
abbrev Nb:=dl
abbrev Nc:=[(vd,8)]
abbrev Fm:=[(53687296000,5),(oz,6),yG,yI,(qg,8),(wh,8),(37590138880,5)]
abbrev Fn:=[(oz,6),(xf,6),yG,(yr,5),yI,(qg,8),(vv,7)]
abbrev Nd:=[(gk,10)]
abbrev Nf:=[(um,11),(fm,10),(jv,8),(ja,10),(57811406197,11),(vu,10),(xP,11),(oy,11),(mv,11),(pm,9)]
abbrev Ng:=[(ou,5),(xe,7),(oq,8),(lg,7)]
abbrev Nh:=[(xz,5),yz,(xe,7),(oq,8),yI,(yl,5)]
abbrev Ni:=[(xz,5),(ou,5),(vh,5),yz,(xe,7),(oq,8)]
abbrev Nj:=[(qh,9),(nq,9),(qa,10),(xo,10),(ny,10),(ia,10)]
abbrev Nk:=[(vl,5),(pc,7)]
abbrev Nl:=[(jl,6)]
abbrev Nm:=[(jl,6),yA,(qq,5),yE,(my,7)]
abbrev Nn:=di
abbrev No:=[(jl,6),(kn,6),(my,7),(pc,7)]
abbrev Np:=[(uo,11),(gq,9),yH,(jf,7),(uc,11),(qu,11),(54526160050,10),(ia,10),(gk,10),(vi,11),(66521911357,11),(jm,11)]
abbrev Fc:=[(je,7),(qs,5),(gx,9)]
abbrev Fd:=[(lz,10)]
abbrev Fe:=[(gm,9)]
abbrev Ff:=dj
abbrev Fg:=[(lz,10)]
abbrev Fh:=dj
abbrev Fi:=[(ja,10)]
abbrev Fj:=[(la,10)]
abbrev Fk:=[(gl,11),(fw,11)]
abbrev Fl:=[(50175934464,8),(49073356845,8),yF,(rv,8),(wd,9),(gq,9),(57811406144,9),(65431388220,9),(ox,9),(mu,9),(yc,9),(64356093691,12),(kg,11),(67628437376,11),(la,10),(gn,12),(ux,11),(yo,6),(ga,11),(46903590955,9),(ov,12),(po,7),(ni,6),(wi,5),(15270936576,6)]
lemma a4:(((((((((((X (Z 0x1842402832c11c520248a5465895c74cb5083103cc44d59c49855b5d94dd51a4965527a285e8df) ig io U U)&&(X (Z 0x8c07c17828038848452c62c82c984c7cd8ce78f8908115d25d45d58187d985a8db89c79d) il ig U U))&&((X (Z 0x7146166536d575269712002205f0e115e0a300814a0470c908610b61a75c14214414040e31044c) ks il U U)&&(X (Z ti) lf ks U U)))&&((X (Z 0x4314140a3063494473cb38844f44d59c4984db5d955d51a5d55d37e18df) oi io U U)&&(X (Z rg) 27924209664 oi U U)))&&((X (Z 0x10010608c0d215805e28110720d2532d911f4024083d445a4205835895db5a170414a4505d675c2e22c58dd) 1690 ij dr dt)&&(X (Z 0x3c00c16c25432448453465476484c954a7cb3cd60e48f4907916126d36946956568176d971a89d85f8a08a1) ku 1690 du dr)))&&(((((X (Z 0x8438028847807c18c5) kr ku du du)&&(X (Z 0x25b84329a70888212040e5941987801d97c12dd8c5) wc lh du du))&&((X (Z 0x11b08902104f15529a1a01ce2d46226507567cc8d2453) mq lh dr du)&&(X (Z 0x418048330160578230a1c64c934764b7c835058f71188e79c7d851b89969d81a4964d25178547e27de823) np mq dt dr)))&&((X (Z 0x4c00461cc7d235865e5c11472cd8d345975f58210828e89441a7207438c95cf45515b2e188458a89071644574b8d1757) jh np dq dt)&&(X (Z 0xc13d385f5596cd2476d53db08439682251c69020a08569782339d51120b312318) 30064885760 jh du dq)))&&((X (Z 0x8438028847807c18c5) vz lh du du)&&(X (Z 0x25b54356121a50252029c5845a219848049e2d97475c115f44d8d38c55e3) 43631247360 ku du du))))&&(((((X (Z 0x406461cc7d23584de08168720d81339951f8146c96cf85514474a2d08d645c5e244b751) vp wu dq dt)&&(X (Z 0x1df4d94cd2608480c255a6ce3d43db54f2a259c5902e35dd5d119e49848c) 11012736 vp dq dq))&&((X (Z 0x1418d35df4592cd7471435d58e12db74f44989641c2908d781439a20e79231818c) qp 11012736 dx dq)&&(X (Z 0xc13d385f5596cd2476d53db1444568e25dc7502ca75745d39439a312318) 60129771520 jh du dq)))&&((X (Z 0xc16d385f5593cd247716757694612) uv jh du dq)&&(X (Z 0x5f1630e101e1220a005915d0db01811c09a) jf qw dr ea)))&&((X (Z 0x6441c07c33454c274a2c68c934744b5c86905cc80f4cd39150e75889b69d59a5127958de823) ly jf dq dr)&&(X (Z 0x85f2475416d90cd3d350250e3c354f5845905c55d148048c) vj ly du dq))))&&(((((X (Z 0x7813024831846057867c73484c97ca64b78c88d40e58f7d07117928137d47d589669779885989a7db81c7dd8df8a1) kp jf dt dr)&&(X (Z se) we kp du dt))&&((X (Z 0x8e02c814275a44e5d48e22ca14475c4505d6) kl lf U U)&&(X (Z se) uq lv du dt)))&&((X (Z 0x5804c648c5d251855e2814cd2d321925f10228858e15411a0e04032c95cf45559b5e18842ca4508d645c5e2445757) il ig dv dt)&&(X (Z 0x2141962531d52d22970a00220df06115e1232ca2c609a15c0590db11801d0c13103cd44c) rx il ds dv)))&&((X (Z 0x3c040130238334444524628724838c3ce5525935546d87196da85e89f860) yn ig U U)&&(X (Z 0x10058640c29271889e0c15473cd2536d985f10228840e59471a8a058a5cb) js jl U U))))&&((((((((X (Z 0x1c135335f3592834155a189b70f1097164222c545746345d2023943a039a18031231e318) jf js U U)&&(X (Z 0xc10130df11914d08784379589b8cf8098c431616241c45038a78549702331d49150b78261402049a30e488192318) 798723 jh dr dq))&&((X (Z 0x10010608c0520d815e40108738d3933d945f58240850e55a5e028310940f59511b2e170459076274574b5d1) xz lm dr dt)&&(X (Z 0x1801c12022832442c540f59571b8a1) 1690 1690 ds dr)))&&((X (Z 0x1801c12022832442c548c4cd50e58f5505d171b8a1) js jf ds dr)&&(X (Z 0x6536d5716757694612) oo jh dq dq)))&&((X (Z 0x1011530df09900d1075835d55e151b48f1492842d616221c19020575752369d61108b2026a078e18061261e) li jg dr dq)&&(X (Z 0x2001c11822832442c568c64d60e70f6d07516126536946d571675769871b81e8a1) pm li ds dr)))&&(((((X (Z 0x7004032815858826463494cb7c86cc55184e49d79a8d4) jf jf ec dr)&&(ev.all (fun a=>ds.contains a)))&&((ev.all (fun a=>ec.contains a))&&(X (Z 0x3406421c34c47c53c66c854a84b60e4907916126536946d569681771a89d8a0) jl jf dq dr)))&&((ek.all (fun a=>ds.contains a))&&(ek.all (fun a=>dq.contains a))))&&((X (Z 0x30040128710d59371989f3823c3445) nn ig dt dt)&&(ej.all (fun a=>ds.contains a)))))&&(((((ej.all (fun a=>dt.contains a))&&(ds.all (fun a=>a==fd||ej.contains a)))&&(([fd,fe,fg].all (fun r=>(fd::[fe,fg]).contains r))&&(ds.all (fun a=>a==fe||ek.contains a))))&&(([fe,fg].all (fun r=>(fe::[fg]).contains r))&&(ds.all (fun a=>a==fg||ev.contains a))))&&(([fg].all (fun r=>(fg::[]).contains r))&&(X (Z 0x3407c17c21c34c46453c684784854a6cb44c8cd64e6cf5d07515d28938947177587998da81f) kx gr du ds))))&&(((((X (Z 0x3406421c34c47c53c66c854a84b60e49079171489781d) jz rv U U)&&(X (Z 0x4c050654c5985de0870cd11915f24e29a2e041b461762) jt ij dv dt))&&((X (Z 0xd71540520950131160850c26dd6da6583d13ce34c24b2481c68638607de) lm jt dr dv)&&(X (Z 0x60c7920c12476cd8533d955f10228870e89441a5a07518d7) yo ks U U)))&&((X (Z 0x4c45804835c15455025ca4c658954748b5085505cc4cf48d59150e49c5585db5994dd51a7e27de7e18df) ll jf dv dr)&&(X (Z 0x4977858028c08437c18848dd81a79885b7d989c79180e8cc84f7cd89018b) ji ll dv dv)))&&((X (Z 0x6563541d77d205541a29d89811b4488c614980c08f05f1220a016385e0e10c0) 45108169344 ji dq dv)&&(X (Z 0x14111315f09900d0c72c32952e121b18f5c45e251c49044549702339d31118b00249432031a78e188780318) pt mx dr dq)))))&&((((((((X (Z 0x860cc15211805e80784d8d389924e2d429a45541b1442ca4505d65dc8e2757) ko ij dr dt)&&(X (Z 0x800c21431448067c78488c978a88b84c7cd8ce88f8107916926536d47556167178d87d989a79b85c81d) vq rx ea ds))&&((eb.all (fun a=>dr.contains a))&&(X (Z 0xc185355f2596cd3c71438d55e12db74f44908481652221c69038a8d739a20e79219818c) jz vm eb eb)))&&((X (Z 0x65b4c90437e134f1d550858a4865cb) ku ku dq du)&&(dy.all (fun a=>dq.contains a))))&&((dy.all (fun a=>dr.contains a))&&(dr.all (fun a=>a==fe||dy.contains a))))&&((((([fd,fe].all (fun r=>(fe::[fd]).contains r))&&(dr.all (fun a=>a==fd||eb.contains a)))&&(([fd].all (fun r=>(fd::[]).contains r))&&(X (Z 0x1804811827836043052c65c73088c974a44b50d44e80f6905d25d47d56568d87d979a85b85c81d81e8e08a1) ja gr dt dr)))&&((X (Z 0x48050658c5524d85de4c168770d6d375f50228e2542e054310f1615844625c5) ii ja dv dt)&&(X (Z 0x3546567d50521d73e06e20de26344874a14641a1183824043413c338044530e) kx ii dq dv)))&&((X (Z 0xc125385f3d96cd5471442d68e245c7505ca21439a192318) py kx du dq)&&(X (Z oh) lj ig dw dt))))&&(((((X (Z 0x29e19f2601e22212e37006016c26446837451c628740c40d3ce658719592593554) io vq ds ea)&&(X (Z 0x3804013023c33444452062876927136146d565675781e89f) 369190272 ig U U))&&((X (Z 0x5f0a00e112216301e) lj lf U U)&&(X (Z 0x2446c05435413c58421ca6464c954734b7c855070c58f4cd55188e65c49b49949d79a4d65d58d47e28e18df) rz pt U U)))&&((X (Z 0x5416d30df3d924d8475c375516145b2cf8c94442d67628dc1505ca2c58d74632dd5026946a039a20e48061261e31818c) vk rz U U)&&(X (Z 0x41d10571158b8a329735b04364f4c97e11d539a508318486) 28353603200 vk U U)))&&((X (Z 0x3db3c93e141a7081022a088e59489c40a31830631e35934735f45d44b463) 114716 lh du du)&&(X (Z rg) kr ku dq dq))))&&(((((X (Z 0x4c17d35438555848965058170a369d39120b802814480792) nx jg dq dq)&&(X (Z 0x2041802832411c52c268a6067096c764b74839038f38d39165c75b69969d51651551351782282181f823) jn io dz ds))&&((X (Z jd) jn ig U U)&&(U.all (fun a=>a==fg||ec.contains a))))&&(([fp,fe,ff,fs,fg].all (fun r=>(fg::[fp,fe,ff,fs]).contains r))&&(U.all (fun a=>a==fp||dz.contains a))))&&(([fp,fe,ff,fs].all (fun r=>(fp::[fe,ff,fs]).contains r))&&(U.all (fun a=>a==fe||dq.contains a))))))&&(((((((([fe,ff,fs].all (fun r=>(fe::[ff,fs]).contains r))&&(U.all (fun a=>a==fs||du.contains a)))&&(([ff,fs].all (fun r=>(fs::[ff]).contains r))&&(U.all (fun a=>a==ff||dw.contains a))))&&(([ff].all (fun r=>(ff::[]).contains r))&&(X (Z 0x61b18978302130f4958028847c18c5) qx gu U U)))&&((X (Z 0x85e0c02463cc6d8552) ox qx U U)&&(X (Z 0x5f0631e165e4e23600c70cb6c654a3c809935d3db69851c39a00d09138c4901415c45d3512) po 28353603200 U U)))&&(((((X (Z 0x8020638c51269881e) 124830 pt dr dr)&&(X (Z 0x2405413c28436c48452c65c74488c974a84b44c50d80f6908115d27d56567d78587d981a79b85c8dd8de8a1) qn 8255455 du dr))&&((X (Z 0x8c078680c7d289885e5c17c750d59955f1428c814e5d411a0e02c38498cf29b4442ca1505d615c8e27458cb) vl ij ea dt)&&(X (Z 0x8407818027c38848c55464875084c958a5cb4cc54d50e48f5905d17d28538147958968d76d86d97de85f) pl li ea dr)))&&((X (Z 0x8a010228860c64d70e6906cf751594) wh pl ea ea)&&(X (Z 0x7a182234744b3093c638a40805915d01b0d809c11a04d1510cf00c11008e495516) nh wh ea ea)))&&((eu.all (fun a=>du.contains a))&&(eu.all (fun a=>ea.contains a)))))&&(((((X (Z 0x5844805434c15c550259048c54f4cd5d150e) xp io U U)&&(X (Z 0x60060660c68108720d51339981f3826886c36c96cf70470a71074574b751) yg np dt dt))&&((X (Z 0x60060660c68108720d51339981f70210828e59441a8a028340970f59511b8a174574b751) xZ np dt dt)&&(eb.all (fun a=>dt.contains a))))&&((X (Z 0x2db1497438e144f5d51da0486427e034e4d415c74a2c48e24505d60586461c07de34c4d27592c71418df44d5d3) xO lh dx du)&&(X (Z 0xc01430852462c920b3cc44f39159c5585db4d951d49a5d251585e8e1823) tc uf el el)))&&((X (Z 0x5004815425834c45c55465075884c948a5cb58c54d4ce48f5105d16926136d471565675781e81f8608a1) md tc ej el)&&(dt.all (fun a=>a==4032||ej.contains a)))))&&((((([63,4032].all (fun r=>(4032::[63]).contains r))&&(dt.all (fun a=>a==63||eb.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(X (Z 0x3c02460cc5526d885e40128710d59371989f382445) xV ir du dt)))&&((X (Z 0x4e33611de06266048b30900a6084d95dd45b49815c5da04d59140f00c11014e545103582517) mj vq dq ea)&&(X (Z 0x65335f1cd0836953a151b20f80908451622269c81038a7574632d169461231e18c) mz mj dq dq)))&&((X (Z 0x1df4d91a078800249a30e6147a118900361b30f4951a278a00449c3106162e35dd) je mz dq dq)&&(X (Z 0x64004634c1d24d87de68108738d21351981f2025086946c36c96d570470a71674574b757) yh np dq dt)))))=true:=by decide +kernel
lemma b6:(((((((((((X (Z 0x1df2202612a22e319e) iw mz dq dq)&&(X (Z 0xc02463cc5526d885e) nq gm dq dq))&&((X (Z jr) jg nq dx dq)&&(X (Z 0x5a349d5515054cb42131b3833498a059479a40e8827c871e70064629f281122) pm jg dv dx)))&&((X (Z 0x2141962d31d52922576a062275f66171e6e32472c939a31c45935b4183dd004141143310) jv pm ds dv)&&(X (Z 0x7046c06036417456822463cc59c55849b4d95dd51a55285e) qd jv ds ds)))&&((X (Z 0x4c15c5543480584502) ut qd ds ds)&&(X (Z 0x5c18d315f45974d2c75438553db5048160a239c69020a48579702331d61118b802814318) vd ph ed eb)))&&(((((X (Z 0x79f7a118718961961b30d30f4815c54c3540584502553495) qj vd eb ed)&&(X (Z 0x1d48561130b1a379749b78300f60932119579918148d00761f31309c50469038a22281651a80280e50819830078c486) md qj ed eb))&&((X (Z 0x3934563543174123d58198dc7da79d89885b7c778a80888b8c684931031181f081144005) 23991508992 md eg ed)&&(X (Z 0x8548968137d57928d76e072269f66161e7630c810a08704900614b3c2404381343300445) 477103872 23991508992 ep eg)))&&((ep.all (fun a=>du.contains a))&&(ep.all (fun a=>ds.contains a))))&&((X (Z 0x5844805434c15c550240a3063c934744b38859048c54f4cd5d150e) 954433536 io U U)&&(X (Z 0x5c18d315f75944d2c75438555848968c58d7502814480792) 60144451584 oi U U))))&&(((((X (Z 0x85f5472413d96cd0d38a058828241a70e1140c95438e25ca2c445c75015645d486480318) oj ox U U)&&(X (Z ti) 3670912 np du dt))&&((X (Z 0x3c00c624c5526d885e40110728d59371989f3823882433c928440a44544b) 7454720 np du dt)&&(X (Z 0x54356154f50252050e5845a259048049e48c4c14df4cd5c55e35d1) 477102080 lh du du)))&&((X (Z 0x4c165365f1d95c37551612db44f8c97442d65e28dc45014a5056970a321d39180b80281422021a48061261e198) 41439879206 mx dq dq)&&(X (Z 0x85f2475416d93cd0d35025845c5480) 47994552320 41439879206 du dq)))&&((du.all (fun a=>a==4032||ep.contains a))&&([4032,fj].all (fun r=>(4032::[fj]).contains r)))))&&(((((du.all (fun a=>a==fj||eu.contains a))&&([fj].all (fun r=>(fj::[]).contains r)))&&((X (Z 0x48155f59950d5c778389b80f8c960469074a185211302) gf gf ea du)&&(g8 gf 12 14 (B 2015))))&&(((B 2015).all (fun a=>ea.contains a))&&(X (Z 0x7576146926d565371600230e8cb7888068497c788a) ly ll dz dv)))&&((X (Z 0x7576146926556d371600204330e34f8cb7888067c984788a) kz ll dz dv)&&(em.all (fun a=>dx.contains a)))))&&((((((((X (Z 0x8020650c4cd48e54f5905d16926536146d571675769881e) sd 798723 dr dr)&&(X (Z 0x1570140520d50931167456026406c368170430e34c1881c67a07de) nt jt dr dv))&&((X (Z 0x5f0473594cd0a008839a50e1618c92c345b5cf7552e214a8c45dc75045601e00631848c) qs kr dq dq)&&(X (Z 0x5f0470a00881618c92c375b44f5d52e214a8c475c4505d601e006) ld kr dq dq)))&&((X (Z 0x7416d369f70d6075c352158f4898c451682269c81078a0a309100b00249422061a78e18818c) 771754926 qr em dy)&&(em.all (fun a=>dz.contains a))))&&((g8 lx 10 14 em)&&(X (Z 0x4c01c634c0526587de5025435845c5) ij ij dq dt)))&&(((((X (Z tj) jt jt dr dv)&&(X (Z 0x4c43401c36457c25ca4462c964774b8c849044f61178e59c4985db4d959d89a5568548628e1) ll jf dq dr))&&((X (Z 0x1435d58e175b44f2c91445d68e275c4502ca) yl ku dq dq)&&(X (Z 0x8148968d38557927d768870a7476c960664b14144d) km gx eh dy)))&&((X (Z 0x5c554361948130d18779f013584502) km km fa eh)&&(g8 km 9 14 fa)))&&((X (Z 0x7a118961b30f4c15c5483540584502) qh qd ds ds)&&(X (Z 0x8181351f21938d68785525b89629c08551782369d39120b81421a792198) lf mj dw dq))))&&(((((X (Z mh) nl il dv dv)&&(X (Z 0x6973922150938167456824402c37418c46dd21a3d825b2d985c3d118f18d7901c97ca8637e1) ks nl dw dv))&&((X (Z oh) yd wu dw dt)&&(X (Z 0x8080620c69239851e0c184724d6d33d955f0c254884e3d425a6e010388928f71541b5a18cb8d17578dd) ni ig dw dt)))&&((X (Z 0x6c060664c69271875e5416874cd5135995df24270868e71429a2e06c954f6d511b16158a71046274b5d1757) xo qy ds dw)&&(X (Z 0x2142d62531d51922978e285f75c6d91440c14503cd) 60144225792 il ds dv)))&&((X (Z 0x2412d329f21918d5435d55a151b48f2c95c41565e209c0102ca5057570a369d61120b5026a078e48061261e) iw mj ds dq)&&(X (Z 0x4c45804835415c55021ca1c61c95504cc58f48d5d150e65c65865b4965524d57e27de7e1) je io ds ds))))&&(((((ex.all (fun a=>ds.contains a))&&(X (Z 0x6006816c27036447456066c770864968a74b60c70d64e68f6d075151355459581f8608a1) md tc es el))&&(([fd,fe,ff,fc].all (fun r=>(fe::[fd,ff,fc]).contains r))&&([fd,ff,fc].all (fun r=>(fd::[ff,fc]).contains r))))&&((ds.all (fun a=>a==ff||es.contains a))&&([ff,fc].all (fun r=>(ff::[fc]).contains r))))&&((ds.all (fun a=>a==fc||ex.contains a))&&([fc].all (fun r=>(fc::[]).contains r))))))&&((((((((X (Z 0x3004014423433843c52872c82892ca48c58d5ce4cf5105517928938d47d581685779885989a8db7dc81d) 61203287673 gm ds ds)&&(X (Z 0x3063473883c940a44b) mt ke ei ds))&&((g8 mt 11 14 (B 2043))&&((B 2043).all (fun a=>ei.contains a))))&&((g8 ke 11 14 ex)&&(g8 km 9 14 eh)))&&((X (Z 0x2942162d32551921d72202a21df26119e2e370868a7476c960664b10214140e44d) iw il U U)&&(X (Z 0x7136566147576926d528718840d30e89f7a0101002) lp iw U U)))&&(((((X (Z og) mf io U U)&&(X (Z 0x2c41405c34417458c22c658940770b88844c4cf6517ce89c8d851b7d969d81a8968128157d38d77948de821) 920128896 ts U U))&&((X (Z 0x65365f1437555e18db44f2c97167228d77636946a061261e) kd js U U)&&(X (Z 0x6537166147576926d518830e7a0002) je iw U U)))&&((X (Z jj) nj jz U U)&&(X (Z jd) xq tw U U)))&&((X (Z 0x5804c650c5585de28120d2592df4023da460703761162) ig ig dv dt)&&(X (Z 0x14314140a3064493c734b38834f44d89c7988db8597dd81a8967927d58d3857814) ou mq dr dr))))&&(((((X (Z 0x1431412c92c744f44d89c7988db8597dd81a8967927d58d3857814) vh mq dr dr)&&(X (Z jj) 3250 1690 dr dr))&&((X (Z jj) xe jf dr dr)&&(X (Z jj) yu pt dr dr)))&&((X (Z 0xdf2636de3e256014774644a5c811945d3db71841c59a00d40c48e1004c2592) os ty dq dr)&&(X (Z od) mb os dq dq)))&&((X (Z 0x1c04c634c0526587de4c14c720250824354928458a2c55cb) qg lv dq dt)&&(X (Z 0x2d124f1cd29020e18c) qk qj eb eb))))&&((((([fd,fe].all (fun r=>(fd::[fe]).contains r))&&([fe].all (fun r=>(fe::[]).contains r)))&&((X (Z 0x6446007037416856c274a6066496876cb70869060c74f6cd71164e6dc69b69969d7d67928958d38178548e27e181f823) fz gw dz dr)&&(X (Z 0x5dd55b4d959c49a00230e1887a0614) fz fz dv dz)))&&((X (Z 0x7a118961b30f003495) vt kl U U)&&(X (Z 0x6947166536d5612757) lw il U U)))&&((X (Z 0x65365f1437555e18db44f2c91448d67625dc4502ca6946a061261e) tz ku dq dq)&&(X (Z 0x34957a161b30f1890024947a061a30e188) vc jg dq dq)))))&&((((((((X (Z 0x2c41802831c124520224a2c975060c70f64d6d168e6dc75b5d65d58e28e1) kd jf ds dr)&&(dq.all (fun a=>a==4032||ek.contains a)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(X (Z jr) fz kf dx dq)))&&((ed.all (fun a=>dq.contains a))&&(X (Z 0x8e11432c944f75b5d5) ll jl ed ed)))&&((X (Z jd) xQ xS ef ed)&&(X (Z 0x7046006836c174564220920738f38d65b69951551382181f) rt io U U)))&&(((((X (Z 0x6c165375f71960d6876d516111b00f0897165e249050a0856972e351d19120b22078e61219e) ml mx dz dq)&&(X (Z 0x50109369f81938d2075436e158472208551782369d39120b5026a048061e) ug jh dw dq))&&((ew.all (fun a=>dz.contains a))&&(dz.all (fun a=>a==ff||ew.contains a))))&&(([fh,fd,fe,ff,fc].all (fun r=>(ff::[fh,fd,fe,fc]).contains r))&&(dz.all (fun a=>a==fe||ef.contains a))))&&(([fh,fd,fe,fc].all (fun r=>(fe::[fh,fd,fc]).contains r))&&(dz.all (fun a=>a==fc||em.contains a)))))&&((((([fh,fd,fc].all (fun r=>(fc::[fh,fd]).contains r))&&(X (Z 0x1801c12022832c42452c92ca48c4cd50e58f5d05515d55d671b75c8a18e2) lg jf ds dr))&&((X (Z 0x6006416827437046c52c960c64d68e6cf7107515d575b8e1) lp rx ds ds)&&(eh.all (fun a=>dx.contains a))))&&((X (Z 0x8020638c69251881e6531432c944f7555db8e1716) xr jz U U)&&(X (Z 0x1432c944f5d575b8e11442ca4505d675c8e2) qz po U U)))&&((X (Z 0x1dd7c53514cb6630574db64334f0491e17d521980138d50769f09381c50439068a0a221619878048649e) 637692326 vk U U)&&(X (Z 0xd72545523d56d38562c20c04437418c41da6d835b7dc18e3cc79024680a85e) ml 637692326 U U))))&&(((((X (Z 0x5415df59950d48716111b08f0091445d68e28dc81078a0054972e379d21118b0024947a019a18e60861e18c) qz mx dv dq)&&(X (Z 0x8020638c69251881e6531432c944f7555db8e11442ca4505d675c8e2757) mm jl U U))&&((X (Z 0x5c11538df4592cd7475433db24f50409682239c21068a2dd2d121a20e48031818c) 749912064 ue U U)&&(X (Z 0x2d12c57a149561b18f30300920e20200c1801cd1c1290284) xR 749912064 U U)))&&((U.all (fun a=>a==fh||dv.contains a))&&([63,4032,fh,fp,fc].all (fun r=>(fh::[63,4032,fp,fc]).contains r))))&&((U.all (fun a=>a==fc||dx.contains a))&&([63,4032,fp,fc].all (fun r=>(fc::[63,4032,fp]).contains r))))))=true:=by decide +kernel
lemma b7:(((((((((((U.all (fun a=>a==63||dr.contains a))&&([63,4032,fp].all (fun r=>(63::[4032,fp]).contains r)))&&(([4032,fp].all (fun r=>(fp::[4032]).contains r))&&(U.all (fun a=>a==4032||ds.contains a))))&&((X (Z jj) 14421495 ym dr dr)&&(X (Z 0x8020638c69251881e6536d5716757) jn ig dw dt)))&&((eo.all (fun a=>dr.contains a))&&(eo.all (fun a=>dw.contains a))))&&(((((X (Z 0x1df2202612a22e319e) mm ly dq dq)&&(X (Z 0x6531df1cd1037152a159b88f40942229008569722351d81138b3a020e61219e18c) 234881920 jh dq dq))&&((X (Z mi) yi 234881920 dq dq)&&(X (Z 0x10228860c64d70e6cf6907515948a0) xY yp dr dr)))&&(([4032,fh,fp,fd,fe,ff,fc].all (fun r=>(fe::[4032,fh,fp,fd,ff,fc]).contains r))&&(dr.all (fun a=>a==ff||eo.contains a))))&&(([4032,fh,fp,fd,ff,fc].all (fun r=>(ff::[4032,fh,fp,fd,fc]).contains r))&&(dr.all (fun a=>a==fc||eh.contains a)))))&&((((([4032,fh,fp,fd,fc].all (fun r=>(fc::[4032,fh,fp,fd]).contains r))&&(X (Z rn) lg js U U))&&(([63,4032,fh,fp,fd,fe,ff,fc].all (fun r=>(ff::[63,4032,fh,fp,fd,fe,fc]).contains r))&&([63,4032,fh,fp,fd,fe,fc].all (fun r=>(fc::[63,4032,fh,fp,fd,fe]).contains r))))&&(([63,4032,fh,fp,fd,fe].all (fun r=>(fe::[63,4032,fh,fp,fd]).contains r))&&([63,4032,fh,fp,fd].all (fun r=>(63::[4032,fh,fp,fd]).contains r))))&&(([4032,fh,fp,fd].all (fun r=>(4032::[fh,fp,fd]).contains r))&&([fh,fp,fd].all (fun r=>(fp::[fh,fd]).contains r)))))&&((((([fh,fd].all (fun r=>(fh::[fd]).contains r))&&(U.all (fun a=>a==fd||dt.contains a)))&&((X (Z ik) ux ft U U)&&(X (Z 0x9b00904306110f15560864266070e75475c48a4c41625905d61c01de48c2d27c114d8d35d1) wv ue U U)))&&((X (Z 0x79785d8117c588b61568f6437093143424084c0586107) vv jw U U)&&(X (Z rn) xf oi U U)))&&((X (Z 0x3004013823c334444528759371989f) nn ig U U)&&(X (Z 0x5c18d315f75944d2c748379502161b30f1895848968c58d77820144a061a30e188) qi oi U U))))&&((((((((X (Z mg) oz oi U U)&&(X (Z mh) nl il U U))&&((X (Z rg) qv rv U U)&&(X (Z 0x7a118900361b30f4957a318b00561d311497) ng qv U U)))&&((X (Z rn) td rv U U)&&(X (Z 0x4e37d705d6511c534b5610db0cf2437e04d41da04e34264849e01800c18059f89311970d281407) gw fz U U)))&&((X (Z 0x7921412c744d8d37595df10228840e89471a5a010328940f59571b8a1896) ju jw eh dy)&&(X (Z 0x18060148218330478520668750848938a80b38c70d58e58f8916926536546157167d76986d985d81e85f860) nh gm dw ds)))&&(((((X (Z mi) pl nh dw dw)&&(X (Z 0x49e5df5a05225614e314110230644740838a3c934b60c74d70e6906cf65175971a) fm la ec dw))&&((ey.all (fun a=>ec.contains a))&&(X (Z 0x4c01c634c0526587de58228840e11471a8a010328940f59571b8a15845c5) ju jw en dy)))&&((X (Z 0x8c02c644c1527585de5c12c744d8d375915f88228840e11471a5a058328940f89571b121) ju jw er dy)&&([63,4032,fh,fj].all (fun r=>(63::[4032,fh,fj]).contains r))))&&(([4032,fh,fj].all (fun r=>(4032::[fh,fj]).contains r))&&(dt.all (fun a=>a==fj||er.contains a)))))&&((((([fh,fj].all (fun r=>(fj::[fh]).contains r))&&(dt.all (fun a=>a==fh||en.contains a)))&&(([fh].all (fun r=>(fh::[]).contains r))&&(X (Z 0x5948a028871a10240e) ju jw U U)))&&(([fd,fe,fg,fc].all (fun r=>(fe::[fd,fg,fc]).contains r))&&([fd,fg,fc].all (fun r=>(fd::[fg,fc]).contains r))))&&((dr.all (fun a=>a==fg||ey.contains a))&&([fg,fc].all (fun r=>(fg::[fc]).contains r)))))&&(((((X (Z tg) fm fm ea dr)&&(X (Z 0x4c050658c5585de08710d0d915f10238840e5943da4603c970f76140a2e244b) jv lv dv dt))&&((X (Z 0x8c02c614c5d245875e7c17cd7d980280e81a7432c98cf5d515b4614442ca7505d68dc162) ji jl U U)&&(X (Z 0x20024c2922d81de80184d8938d90ce11415a41545b5dc) kp kp ds dt)))&&((X (Z tg) fm fm dx dt)&&(X (Z 0x4c004634c1d26587de1c14c750250854354958458a5c55cb) wy ij dq dt)))&&((X (Z 0x404c634c1d26587de5085491445ca4502d675c8e2) ji kp dq dt)&&(dq.all (fun a=>a==63||dy.contains a))))))&&((((((((X (Z 0x10228840e59471a8a010328940f59571b8a1) wi wv U U)&&(X (Z 0x8c02c614c5d245875e7c17cd7d980280e81a7432c98cf5d515b46188489089c4457518dd) 54774205632 jz U U))&&(([63,4032,fh,fj,fd,fe,fg,fc].all (fun r=>(63::[4032,fh,fj,fd,fe,fg,fc]).contains r))&&([4032,fh,fj,fd,fe,fg,fc].all (fun r=>(fd::[4032,fh,fj,fe,fg,fc]).contains r))))&&(([4032,fh,fj,fe,fg,fc].all (fun r=>(fe::[4032,fh,fj,fg,fc]).contains r))&&([4032,fh,fj,fg,fc].all (fun r=>(fg::[4032,fh,fj,fc]).contains r))))&&(([4032,fh,fj,fc].all (fun r=>(fc::[4032,fh,fj]).contains r))&&([fh,fj].all (fun r=>(fh::[fj]).contains r))))&&(((((U.all (fun a=>a==fj||ea.contains a))&&(X (Z 0x801432062c938c44f6926536147557166d781e8e1) 906194358 gr U U))&&((X (Z 0x8c48408037817c58825ca5465094874cb5887506cc68f60d65170e4dc51859b55949d5da7d68128958537978d4) iz 906194358 U U)&&(X (Z 0x1932d62142971d225531945c39a41d3583db79f8e2001144) qf iz U U)))&&((X (Z jj) 13581555 gr U U)&&(X (Z 0x5845404834c15c550240a3c630934744b38859c49855b4d95dd51a55285e) te io U U)))&&((X (Z 0x30418360148578240a30640970758b8883d06cd55184e85c79889b69951d81a5565138d481f) 13578291 jv ec ds)&&(X (Z 0x14170a6066c974764b68871060c6cf64d75168e7598967928558d37d7814) km gx dx dq))))&&(((((X (Z 0x1402c644c5d28d875e08120738d51381969f85b89c) xt lv dx dt)&&(X (Z 0x1df2202a188910371b40f5952e319e) 23991420288 lf U U))&&((X (Z 0x6536d571608569782351d39120b612) 23991418880 jh dq dq)&&(ed.all (fun a=>dv.contains a))))&&(([4032,fh].all (fun r=>(4032::[fh]).contains r))&&(dq.all (fun a=>a==fh||ed.contains a))))&&((X (Z 0x14145375f2d98cd5c73d56e125b24f00431662219c79048a0057971a349d61130b00219432079a48e608) tv iy dx dq)&&(X (Z od) yr jh dq dq))))&&((((([63,fh].all (fun r=>(63::[fh]).contains r))&&(X (Z 0x8948168d38557d27971200a215f0e105e02370868a7476c964660b61975810240e44d44c) kh it dx dq))&&((X (Z 0x5c554361948130d18779f01361c00431018a7a2496502480) 49085153325 kh dx dx)&&(g8 gf 12 14 (B 3039))))&&(((B 3039).all (fun a=>ea.contains a))&&(X (Z 0x69d08539120b82351769c08439020a822516) 15267266560 qp dw dx)))&&((X (Z 0x89781d7917c584b29521b18f1c371460e642412340113) ny xV ds du)&&(X (Z 0x30118278360448538780968a50b7cf6504d17927d38148556d685789b89d8e1) nf ny dw ds)))))&&((((((((X (Z 0xa381769d51138520b0e10d50cf3a009401e01200c05f05304d122116110) nx jg dw dx)&&(X (Z 0x69d08539120b823517) 32715573120 jg dw dx))&&((X (Z 0x41d10529170b8a359735b0431cf6497e14d529910170d40789f59341c29039a20e31818c) xx xO ec dx)&&(X (Z 0x4441407432c15c58c240a44670940758b8883d074c6cf70d55184e75c5d85db55949d79a4965d37d48628de8e18df) xy io ec ds)))&&((X (Z 0x58111389f71928d4071035958a171b40f2895842905c52d150220e48018c) 839065650 mj ec dq)&&(X (Z 0x8048808437817c58c238a4063c930734b44869070c6cf60d65174e8dc81885b89979d7da8967928557d38d781482281e81f823) 25081939415 ru dw ec)))&&((X (Z 0x8414168a6066c974764b70839044d8167928558d37d7894) pu ma ec dw)&&(g8 pu 11 14 (B 3055))))&&((((((B 3055).all (fun a=>ec.contains a))&&(g8 pu 11 14 (B 3063)))&&(((B 3063).all (fun a=>ec.contains a))&&(g8 mt 11 14 (B 3067))))&&(((B 3067).all (fun a=>ei.contains a))&&(g8 ke 11 14 ev)))&&((g8 pu 11 14 ey)&&(g8 pu 11 14 ec))))&&(((((g8 gf 12 14 eu)&&(X (Z oc) pa ke dz ds))&&((g8 pa 11 14 (B 3567))&&((B 3567).all (fun a=>dz.contains a))))&&((g8 gf 12 14 (B 3575))&&((B 3575).all (fun a=>du.contains a))))&&((g8 mt 11 14 (B 3579))&&((B 3579).all (fun a=>ei.contains a)))))&&(((((g8 ke 11 14 ep)&&(X (Z 0x1418d35df7592cd44785524f89629081420e79218c) uw oi U U))&&((X (Z th) ur jz U U)&&(X (Z 0x8848c08437c17858022c644c7585d2) my pc U U)))&&((X (Z oe) kh qb U U)&&(X (Z 0x2c44405c31417458c21ca3464c974764b7c875074c58f64d71188e65c75849b79a4d64d25d38547e27de8df) lg jf dx dr)))&&((X (Z 0x2c44407431415c58c21ca3466495c74cb7c85d05cc70f4cd59188e4dc5d85db59949d79a4d25d58547e27de7e18df) kd jf dx dr)&&(X (Z 0x2446c05435413c58421ca6464c954734b7c855070c58f4cd55188e65c49b49949d79a7d6792515853897814862823) kt jx dq ds)))))=true:=by decide +kernel
lemma b9:(((((((((((X (Z 0x1dd04535164b4e37d725b56129c5a221a52019849e) mj kl U U)&&(X (Z 0x5c18d315f4592cd7475438553db24f5048160a239c21068a48579702331d19160b0024947a061a30e18878079219818c) 766771245 qc U U))&&((X (Z 0x1572d47521554538d60c52426c03c18443dd1da65845b3597dc25120e1cc2cf20d81024b18878a8637a07de) kt 766771245 U U)&&(X (Z 0x6c064660c69271875e0c10c76cd09311915f3c26c870e71441a4605433c940f71559b5e140470a2e25c55cb751757) kt jx dr dq)))&&(([63,fe,fc].all (fun r=>(63::[fe,fc]).contains r))&&([fe,fc].all (fun r=>(fe::[fc]).contains r))))&&((X (Z 0xc12473cd5536d985f) ni ks U U)&&(eh.all (fun a=>dr.contains a))))&&((((([fd,fc].all (fun r=>(fc::[fd]).contains r))&&(X (Z ik) vi jk dr dr))&&((X (Z 0x2405410c28436c43c52c65c73c88c974a44b3cc50d84e80f6908515d25547d56567d78587d98da79b85c81d81e8a1) ii gr dx ds)&&(X (Z 0x7920c12473cd8536d955f8148968d7) ye ks U U)))&&((X (Z tj) 238551054 ye U U)&&(X (Z 0x2400c13c28436c45452c65474488c974a5cb44c3cd80f6905115d28d379561679885981a7db85c8dd8de8a1) kz jf du dr)))&&((X (Z 0x1dd04535164b4e37d725b56121c08439068a52281619849e) ii py du du)&&(X (Z 0x85f5470c13d96cd25350839a8e25ca14445c7502d6486318) qo qv U U))))&&(((((ee.all (fun a=>du.contains a))&&(ee.all (fun a=>dr.contains a)))&&((du.all (fun a=>a==63||ee.contains a))&&([63,fc].all (fun r=>(63::[fc]).contains r))))&&((X (Z 0x18060148230378418520668750838980a48b80c70d58e40f8907916926536547157d66177d86d971a89b85c81d85e81f8e2) li gm dw ds)&&(X (Z 0x1801c12022832442c57867c780888984a8cb78c7cd80e88f8508d17927d38148558968d77987d981a89b85c8dd) 27917289088 1690 ds dr)))&&((X (Z 0x4401418c25c32c47453467477c84c974a64b44d78e48f4506116126538945957567177988d981a89b7dc81d8608e2) 783813550 qa dq ds)&&(X (Z 0x4807814823031846054c67c77883497ca64b58c88d4ce40f7d07115d28d361471565675781975a8db79c85f) ii iz dq ds))))&&(((((X (Z 0x5005414825c34c45858068477888c97ca88b78c8cd80e88f8507d16926d361475565671769871971b75c81e89f8a18e2) ii gr ea ds)&&(X (Z 0x800c220624838c3ce6926536d46157167576d86da81e860) nq gm ds ds))&&((X (Z 0x4d504365b34f8cb8087867c984788a) kz mm U U)&&(X (Z 0x1c12532df19920d28728329516101b08f10920409646231c39038a2c52d779d81180b20239449a18019218c) wd ie U U)))&&((X (Z th) 62277267130 wd U U)&&(X (Z 0x29d1c521126319789b7c380f79511908d013690616314) lx 62277267130 U U)))&&((X (Z 0x81b8c98437e188f79539a44888236040e31441c74a3446626164582c68c01de74c2d21477c18d35cb) 45801802410 jx dr dq)&&(X (Z 0x75f68770160d6d32e028218e2545e158348f162010791) ii ii dz dq))))&&(((((((([63,4032,fh,fp,fj,fe,ff,fs,fc].all (fun r=>(fp::[63,4032,fh,fj,fe,ff,fs,fc]).contains r))&&([63,4032,fh,fj,fe,ff,fs,fc].all (fun r=>(63::[4032,fh,fj,fe,ff,fs,fc]).contains r)))&&(([4032,fh,fj,fe,ff,fs,fc].all (fun r=>(4032::[fh,fj,fe,ff,fs,fc]).contains r))&&([fh,fj,fe,ff,fs,fc].all (fun r=>(fh::[fj,fe,ff,fs,fc]).contains r))))&&(([fj,fe,ff,fs,fc].all (fun r=>(fj::[fe,ff,fs,fc]).contains r))&&([fe,ff,fs,fc].all (fun r=>(fe::[ff,fs,fc]).contains r))))&&(([ff,fs,fc].all (fun r=>(ff::[fs,fc]).contains r))&&([fs,fc].all (fun r=>(fs::[fc]).contains r))))&&(((((X (Z ik) uo fw U U)&&(X (Z 0x1000c15865475084c948a5cb40c3cd7186d989e85f) po 7866270 ee dy))&&((X (Z 0x56154f52050e5a259049e48c4df4cd5e35d1) ny nf ee ee)&&(X (Z 0x930df11900d14781589b78f8c969661074a0053977a361d31130b48e48818c) uu jg dr dq)))&&((X (Z 0xdf14709910d0132602c81422da28e1948c98db88f7958e274a1442dc2d061644b317306318) qq kr dr dq)&&(X (Z 0xc16d355f3d924d8471437555e145b2cf8c90046164a231c19078a2d746345d2d100231462019a78e48819231e31818c) 44711280681 js ee dy)))&&((X (Z 0x3db3c93e141a7081022a088e59431c60a0041a279049619878631e35934735f45d44b463) 102425 lh du du)&&(g8 gf 12 14 du))))&&(((((g8 ma 11 14 (B 3807))&&((B 3807).all (fun a=>dw.contains a)))&&((g8 pa 11 14 ew)&&(X (Z 0x6006816426c37047456066476886c970a74b38d51369981f) sc tc eg el)))&&((X (Z 0x5520c06d83cc24685e) 477216768 sc eg eg)&&(X (Z 0x7046006436817456c21c920734f38d69b6994d55137e181f) 469876764 uf eg el)))&&((X (Z 0x1000c14063c738834930a44b58c54d50e4cf4905d15925537186d989e85f) ir ub ez eg)&&(g8 ir 10 14 ez))))&&(((((g8 ub 10 14 eg)&&(g8 ma 11 14 es))&&((es.all (fun a=>dw.contains a))&&(g8 ma 11 14 eo)))&&((g8 ma 11 14 dw)&&(g8 gf 12 14 et)))&&((et.all (fun a=>ea.contains a))&&(X (Z 0x4d45930421012dd1da19825b29921c2d128e18c24f20d1d07e089f) md sc ef eg)))))&&((((((((X (Z 0xc210324828960c64d6ce70f69075155459571a71b8608a1) ph tc ef el)&&(ef.all (fun a=>dq.contains a)))&&((ef.all (fun a=>dz.contains a))&&(g8 fz 10 14 ef)))&&((X (Z jd) fz fz ed ef)&&(g8 fz 10 14 ed)))&&((X (Z pk) 63265546298 ke ei ds)&&(g8 63265546298 11 14 el)))&&(((((el.all (fun a=>ei.contains a))&&(X (Z jr) ie lx ek em))&&((g8 ie 10 14 ek)&&(g8 gx 9 14 dy)))&&((X (Z oe) la fm U U)&&(X (Z 0x7576946126d5653716) xv td U U)))&&((X (Z 0x7046006836c174564240a3063893c744b34834f38d65b69951551382181f) rr io U U)&&(X (Z 0x8d18cb65b0437cf3491e14d571910188d40729f59380e80878c786) xw kl U U))))&&(((((X (Z 0x59371940734a38844b3063c989f101) xu iw U U)&&(X (Z jj) yu pt U U))&&((X (Z og) 13048945 ts U U)&&(X (Z 0x4340a3063493c744b38859c4984db5595dd51a7e1) 4792338 mq dr dr)))&&((X (Z jd) yj 798723 dr dr)&&(dq.all (fun a=>a==fp||ef.contains a))))&&(([63,fp,fd,ff,fg].all (fun r=>(fp::[63,fd,ff,fg]).contains r))&&([63,fd,fe,ff,fg,fc].all (fun r=>(fc::[63,fd,fe,ff,fg]).contains r)))))&&((((([63,fd,fe,ff,fg].all (fun r=>(fe::[63,fd,ff,fg]).contains r))&&([63,fd,ff,fg].all (fun r=>(ff::[63,fd,fg]).contains r)))&&(([63,fd,fg].all (fun r=>(fg::[63,fd]).contains r))&&([63,fd].all (fun r=>(fd::[63]).contains r))))&&((dw.all (fun a=>a==jq||eg.contains a))&&([jq].all (fun r=>(jq::[]).contains r))))&&(([fd,fe,ff,fg,fc].all (fun r=>(fe::[fd,ff,fg,fc]).contains r))&&([fd,ff,fg,fc].all (fun r=>(fc::[fd,ff,fg]).contains r))))))&&(((((((([fd,ff,fg].all (fun r=>(fd::[ff,fg]).contains r))&&([ff,fg].all (fun r=>(fg::[ff]).contains r)))&&((X (Z 0x4c45804835415c550254a4c65894875cb50849054c4cf58d5d150e65c65865b7e27de7e1) yc gu U U)&&(X (Z 0x71b88928312158f41580880250e61c78a18402249031648c7c77c14cd8cb8c55d1) wf gu U U)))&&((X (Z 0x5526d82463cc05f1220a01630de021) xW wf U U)&&(X (Z 0x2405416c23c484548760830a78b58d70e8916547d781d) 255590415 li du dr)))&&((dr.all (fun a=>a==fs||ee.contains a))&&([fd,fe,ff,fs].all (fun r=>(fs::[fd,fe,ff]).contains r))))&&((((([fd,fe,ff].all (fun r=>(fe::[fd,ff]).contains r))&&([fd,ff].all (fun r=>(ff::[fd]).contains r)))&&((X (Z 0x3444c07c31c11c564240a58688940734b7083d054c84f88d7d16ce6dc51881b81981d5567957937977e28e1) oy ib dq dr)&&(X (Z 0x34957a161b30f189) qe gf dt du)))&&((g8 qe 12 14 er)&&(er.all (fun a=>dt.contains a))))&&((g8 pa 11 14 (B 4015))&&((B 4015).all (fun a=>dz.contains a)))))&&(((((g8 qe 12 14 en)&&(en.all (fun a=>dt.contains a)))&&((g8 mt 11 14 (B 4027))&&((B 4027).all (fun a=>ei.contains a))))&&((g8 ke 11 14 ej)&&(g8 uy 11 14 eb)))&&((g8 qe 12 14 dt)&&(g8 gf 12 14 ea))))&&(((((g8 pa 11 14 dz)&&(X (Z 0x61b00330f1897a149561c00431018a7a249661a00230e1887a0494) vs qo U U))&&((X (Z 0x7de8a08e28e10401021441434c64875885ca50954b64c60d70e75068f6d175a6dc5d4556) lu qx U U)&&(X (Z 0x8e08e11421432c82c944e44f75a75b5d45d5) mw qx U U)))&&((X (Z mg) wg rz U U)&&(X (Z 0x60679214174744d8d32d95df10270840e89429a5a010328940f59571b8a170a896) iz ja dt dt)))&&((dv.all (fun a=>a==fd||en.contains a))&&([4032,fd,fe,fg,fc].all (fun r=>(fd::[4032,fe,fg,fc]).contains r))))))=true:=by decide +kernel
lemma g6:(((((((([4032,fh,fd,fe,fg,fc].all (fun r=>(fd::[4032,fh,fe,fg,fc]).contains r))&&([4032,fh,fe,fg,fc].all (fun r=>(fh::[4032,fe,fg,fc]).contains r)))&&(([4032,fe,fg,fc].all (fun r=>(fe::[4032,fg,fc]).contains r))&&(([4032,fg,fc].all (fun r=>(fg::[4032,fc]).contains r))&&([4032,fc].all (fun r=>(4032::[fc]).contains r)))))&&((X (Z 0xc02463cc6d855285e) um ga U U)&&(X (Z 0x4957a118961b00330f) ja ii dv dv)))&&((X (Z 0x50109369f81938d2075c31557618db44f2c958472208551782369d39120b48061e) 58888249398 oj U U)&&((X (Z 0x8610c0520d815e0c168770d6536d975f28e69425a2e058f6d55e1716462757) 54526156850 lv dr dt)&&(X (Z 0x1021437867c78888c980a84b78c7cd80e84f8908d15945d57987d989a8db81c85d) oq li dr dr))))&&(((((X (Z pk) 57811406197 jm dv dr)&&(X (Z 0x5844c05434815c550240a3463c930744b3886587de) 511303710 ny ei ds))&&((X (Z 0x1842402831c12c520278a8468897c78cb80849054c58f4cd5d150e61c6d8556552) oy xU dv ei)&&((X (Z 0x3533593d53db1444568e25dc7502ca75745d39439a312318) 53687296000 jh dq dq)&&(X (Z 0x85b8c978382188f7d581a74860270e6548dc2ca1847622d01d679814614c0527d95c75cd44b) 37590138880 ku ea du))))&&((et.all (fun a=>dq.contains a))&&((dq.all (fun a=>a==fj||et.contains a))&&([63,jq,fh,fj].all (fun r=>(fj::[63,jq,fh]).contains r)))))&&(([63,jq,fh].all (fun r=>(fh::[63,jq]).contains r))&&(([63,jq].all (fun r=>(63::[jq]).contains r))&&(dq.all (fun a=>a==jq||el.contains a))))))&&(((((X (Z 0x14101315f0d910d08774361576170f68944431646238a5c549702361d31150b5021941a0792) gk gk dr dq)&&(X (Z 0x48101379f61930d1875435845c5502) mv mv dv dr))&&((g8 mt 11 14 ei)&&((X (Z 0x1801c12022432c428548c4cd50e54f5d059175c8e2) ia ia ds dr)&&([63,4032,fh,fj].all (fun r=>(fh::[63,4032,fj]).contains r)))))&&(([63,4032,fj].all (fun r=>(63::[4032,fj]).contains r))&&((X (Z 0x6126536946d5716757) 54526160050 ia dr dr)&&(X (Z 0x1411026067477086c968a64b60c64d68e6cf7107517928d38948558167d775971a) 66521911357 ib dr dr))))&&((X (Z oc) 50175934464 ur U U)&&((X (Z 0xdf14711908d0132602c814229a2ce1948c989b8cf79574a75061644b317306) 49073356845 qv U U)&&(X (Z 0x8d38168947d77928552d921c29a1dd19825b44d390141084) 57811406144 wf U U)))))&&(((((X (Z 0x50109369f81938d2075c31557618db44f2c958472248061e) 65431388220 oj U U)&&(X (Z 0x48101379f61930d1875435845c50024947a061a30e188480) mu oj U U))&&((X (Z 0x1416067476886c970a64b44d7928d38148558967d7) lz lz dx dq)&&((X (Z 0x5406c12423c484550668738a80b58c70d8916137977dd) ja ja dw ds)&&([4032,fd,fe,ff,fc].all (fun r=>(4032::[fd,fe,ff,fc]).contains r)))))&&(([fd,fe,ff,fc].all (fun r=>(fd::[fe,ff,fc]).contains r))&&(([fe,ff,fc].all (fun r=>(fe::[ff,fc]).contains r))&&(X (Z ik) 64356093691 ov U U))))&&((X (Z 0x48155f59950d5c778389b80f8c960469074a1852110024947a061a00e188300) 67628437376 um U U)&&((X (Z 0x5df4e356149e5a252074764b6c960670a68844d141) 46903590955 gq U U)&&(X (Z 0x54354f50250e5845906581c64c07de04c3523414cd5c55d1) 15270936576 ni U U)))))=true:=by decide +kernel
lemma j6:((((((((d7 io 536871976 402655760 kc 0 0 5 Tg)&&(d7 ij 3221487618 524289 255 0 0 4 Sc))&&((d7 lh 67108872 402653204 255 0 0 4 Sd)&&(d7 wu 263296 4718656 511 0 0 4 Se)))&&((d7 qw 10737484928 17179910656 kc 0 0 6 Sf)&&(d7 lv 3229941760 51544469504 gg 0 0 7 Sg)))&&((d7 ig 263298 4718673 kc 0 0 6 Sh)&&(d7 jl 2359434 yq kc 0 0 5 Si)))&&(((((d7 pt 66698 45649 gg 16 16 6 Sj)&&(d7 lm 2359306 524289 255 0 0 4 Sk))&&((d7 jg 11274290304 51975817728 gg 16 18 7 Sl)&&(d7 rv 2163850 4760080 jc gv 0x8c631 7 Sq)))&&((d7 mx 10747904128 34360437248 gg 16 16 7 Sr)&&(d7 vm 3825205282 38705037317 jc 528 595 8 Gc)))&&((d7 js 2098314 4719120 kc 528 561 6 Ge)&&(d7 ym 2360458 5768021 lk 528 560 8 Gn))))&&(((((d7 yp 327682 5795861 0x7ffffff 0 0 6 Go)&&(d7 3993615 2359306 1634309 xg 16 17 6 Gp))&&((d7 8255455 me 5829461 fr gj 0x129ce11 10 Gq)&&(d7 ph 67371010 51904517 sl 16 18 7 Gs)))&&((d7 uf 67174402 302014484 sl 0 0 7 Gu)&&(d7 ts 536937512 402819600 gg 16 16 6 Gz)))&&((d7 kl 11274289280 34527513088 kc 528 594 7 Hb)&&(d7 qr 2759852066 38689832964 jc gj 0x139ce71 8 Hc))))&&(((((d7 lx 11341398186 38822480644 fv gj 0x1194e75 10 Hd)&&(d7 kn ms vx sl kv yf 7 He))&&((d7 qy 11878269066 4479517509 fo gj 0x12a4a52 9 Hg)&&(d7 ke 10211296296 51963234897 fu gz 0x4a54a4652 11 Hm)))&&((d7 tw 545522850 323487825 fo gv 0x84a52 8 Ho)&&(d7 ty 536871082 167774720 kc 0 0 5 Hp)))&&((d7 ol 3221226658 51539609681 jc 528 561 7 Hq)&&(d7 kf ww ve fo gb 0x2518ce93 9 Hv))))=true:=by decide +kernel
lemma j7:((((((((d7 kf ww ve fo jy 0x8c674a4e74 9 Hw)&&(d7 jl 2359434 yq kc 16 18 7 Hy))&&((d7 xS 545521826 50858049 jc 16 16 8 Hz)&&(d7 ue 1162 436208144 kc 0 0 4 Ik)))&&((d7 kn ms vx sl 0 0 5 It)&&(d7 jw ms vr jc 528 560 6 Iu)))&&((d7 jw ms vr jc 16 16 8 Iv)&&(d7 la 3833856034 38706610181 fv 16 16 9 Ix)))&&(((((d7 kg wx vf fu 528 560 10 Jo)&&(d7 kg wx vf fu gc 0x8c61194a94a5293 10 Jp))&&((d7 vo 2759852160 38689835264 gg 528 528 7 Jq)&&(d7 jx wl wk gg 16 17 7 Ju)))&&((d7 pc 11813519498 yq xg 16 16 6 Kc)&&(d7 ru 545587234 323629073 fy gv 0x84a54 9 Jz)))&&((d7 ma 11878270090 21927822165 fl jp 0x463294694a5ad6 11 Ka)&&(d7 qc 10737419434 51539610128 gg 16 16 6 Kb))))&&(((((d7 qb 10747905194 51544328720 fo gb 0x23294a11 8 Kd)&&(d7 uc me 457749073 fr 16 16 10 Ke))&&((d7 qu 11813586058 17184633425 fx 16 16 10 Kf)&&(d7 jx wl wk gg 16 18 7 Kh)))&&((d7 tx 547618986 185076289 fv kv 17011 8 Kl)&&(d7 kk wm vw lk 16 16 8 Kq)))&&((d7 kk wm vw lk 16 16 8 Kr)&&(d7 qa 11274290346 51975817744 fv gb 0x2949c253 9 Kv))))&&(((((d7 iz 3766748288 51863095360 fo gj 0x109ce52 9 Kw)&&(d7 7866270 2098314 5767956 gg 16 16 7 Le))&&((d7 nf 9730786312 21894267733 iv 528 627 8 Lf)&&(d7 mu 10200612904 51959205905 fy gv 0xa4a91 9 Lg)))&&((d7 ub 69533704 424726549 iv kv yf 10 Li)&&(d7 nr 612630562 52064261 fy 0 0 7 Lk)))&&((d7 tu 612433954 307912724 fy gv 0x9ca73 8 Ll)&&(d7 vn ln 38656280901 fo 16 16 9 Mg))))=true:=by decide +kernel
lemma t7:(((((d7 vy pd 21480604501 fu 16 16 10 Mh)&&((d7 ul 12348032170 51992595025 fu 16 16 10 Mi)&&(d7 uy ob 55834736981 fr 16 16 11 Ml)))&&((d7 uz 2155937826 55840497684 iv 16 16 8 Mu)&&((d7 jm ss va fr 16 17 10 Mv)&&(d7 jm ss va fr nm 0x231956b5a56b1 10 Mw))))&&((d7 vu ln 34360408129 jo 16 16 9 Mx)&&((d7 xP lq 52066629 fr 16 16 10 My)&&(d7 xU 69272714 442032916 fr 16 16 10 Mz))))&&((((d7 mv 3766812706 51863236625 fl 16 16 10 Nd)&&(d7 lz 3766747298 34410596417 jo kv 17042 9 Fc))&&(d7 ja 3833856128 38706612544 fo 16 16 9 Fe))&&(d7 ov 12425887914 38840830789 pw 528 528 11 Fk)))=true:=by decide +kernel
lemma c4:(((((((m0 gr me pn fo)&&((m0 gu px pg fy)&&(m0 gf kq lr fq)))&&(m0 ir 67372162 ya iv))&&((m0 gm pe ql gg)&&(m0 gx ln qt gg)))&&((((m0 ft iq ix fl)&&((m0 gw ob qm fo)&&(m0 fz lq pf fo)))&&(m0 fm ip im fv))&&((m0 iy wz vb fy)&&(m0 it pd wj fo))))&&((((m0 b4 gh gp fb)&&((m0 ie ua ud fv)&&(m0 jk xT xX fu)))&&(m0 fw iu jb fx))&&((m0 gi mo mr fr)&&(m0 gn nv nz fq))))&&((((m0 ib tb ry fr)&&((m0 ga lc ky fl)&&(m0 gk pp ot fo)))&&(m0 ia xd vg jo))&&((m0 gq pb ow fy)&&(m0 gl oa nd fu))))=true:=by decide +kernel
lemma e9:((((((((((c0 gr gv 0x94672 9 Sm)&&(c0 gr gv 0x94654 9 Sn))&&(c0 gr gj 0x1294a72 9 So))&&(c0 gr gb 0x232a4e72 9 Sp))&&((((c0 gr 16 16 9 Gd)&&(c0 gr gb 0x252a5292 9 Gf))&&(c0 gr gz 0x4e93a5251 9 Gg))&&(c0 gu 528 593 8 Gh)))&&((((c0 gu kv 20050 8 Gi)&&(c0 gu 16 16 8 Gj))&&(c0 gu 16 17 8 Gk))&&(c0 gu 16 17 8 Gl)))&&((((c0 gu kv yf 8 Gm)&&(c0 gf gc 0xa56f194a95adef7 12 Gr))&&(c0 ir 16 17 9 Gt))&&(c0 ir 16 17 9 Gv)))&&(((((((c0 ir gj 0x14a5292 9 Gw)&&(c0 gm kv 18033 8 Gx))&&(c0 gf gb 0x2938ce57 12 Gy))&&(c0 gf ic tf 12 Ha))&&((((c0 gx gz 0x5294a5251 9 Hf)&&(c0 gm 528 561 8 Hh))&&(c0 gm 16 16 8 Hi))&&(c0 gm 16 16 8 Hj)))&&((((c0 gm kv 20017 8 Hk)&&(c0 gm 528 561 8 Hl))&&(c0 ft 16 16 10 Hn))&&(c0 gw gb 0x23195294 9 Hr)))&&((((c0 gw 16 17 9 Hs)&&(c0 gw gb 0x254a5294 9 Ht))&&(c0 ft gj 0x109c694 10 Hu))&&(c0 ft 16 16 10 Hx))))&&(((((((c0 ft 16 17 10 Ia)&&(c0 ft 16 16 10 Ib))&&(c0 ft gj 0x109ce34 10 Ic))&&(c0 ft gv 0x9ce71 10 Id))&&((((c0 ft 16 16 10 Ie)&&(c0 fz 528 561 8 If))&&(c0 fz 16 16 8 Ig))&&(c0 fz gj 0x118ce73 8 Ih)))&&((((c0 fz 0 0 8 Ii)&&(c0 fz 16 16 8 Ij))&&(c0 fz gv 0x9ca52 8 Il))&&(c0 ft gb 0x271ad691 10 Im)))&&((((c0 ft gb 0x2b39d694 10 In)&&(c0 ft jp 0x4eb5ad251a5292 10 Io))&&(c0 ft 16 17 10 Ip))&&(c0 ft 16 16 10 Iq))))&&(((((((c0 ft gb 0x275a4674 10 Ir)&&(c0 ft gc 0x8d2b28ce74a5292 10 Is))&&(c0 fm 16 16 9 Iw))&&(c0 fm 16 16 9 Iy))&&((((c0 fm 16 16 9 Iz)&&(c0 fm 16 16 9 Ja))&&(c0 fm 16 17 9 Jb))&&(c0 fm gv 0x9d252 9 Jc)))&&((((c0 fm 16 15 9 Jd)&&(c0 fm gb 0x2538d294 9 Je))&&(c0 gx kv 17971 8 Jf))&&(c0 fm gv 0x84652 9 Jg)))&&((((c0 fm kv 16978 9 Jh)&&(c0 gx 16 16 8 Ji))&&(c0 gx gb 0x2319ce73 8 Jj))&&(c0 fm 16 16 9 Jk))))=true:=by decide +kernel
lemma f0:((((((((((c0 fm gb 0x294a4a71 9 Jl)&&(c0 fm gy 0x128ce939ce71 9 Jm))&&(c0 gr gj 0x1194a10 8 Jn))&&(c0 iy kv yf 9 Jr))&&((((c0 iy gj yk 9 Js)&&(c0 iy gb 0x254a5292 9 Jt))&&(c0 it 16 17 9 Jv))&&(c0 it gj 0x128ce94 9 Jw)))&&((((c0 it jy 0x8ce948ce94 9 Jx)&&(c0 b4 gy 0x14a5296ad673 14 Jy))&&(c0 ie 528 561 8 Kg))&&(c0 ie 16 16 8 Ki)))&&((((c0 ie gv 0x84652 8 Kj)&&(c0 ie gz 0x465294a52 8 Kk))&&(c0 jk 16 17 10 Km))&&(c0 jk gb 0x271a52b2 10 Kn)))&&(((((((c0 jk jp 0x46b4a56b5ac652 10 Ko)&&(c0 fw 528 528 10 Kp))&&(c0 fw gv 0x94675 10 Ks))&&(c0 fw 16 16 10 Kt))&&((((c0 fw 528 561 10 Ku)&&(c0 fw 528 528 10 Kx))&&(c0 fw 16 16 10 Ky))&&(c0 fw 16 16 10 Kz)))&&((((c0 fw 16 17 10 La)&&(c0 fw gz 0x4a528ce94 10 Lb))&&(c0 fw 16 16 10 Lc))&&(c0 fw gy 0x118d233a5272 10 Ld)))&&((((c0 b4 gc 0xce696b4ef39ceb5 14 Lh)&&(c0 fz gj 0x12ac652 10 Lj))&&(c0 gi kv 17043 9 Lm))&&(c0 gi gj 0x14a5233 9 Ln))))&&(((((((c0 gi 16 15 9 Lo)&&(c0 gi gv 0xa4e33 9 Lp))&&(c0 gi 16 17 9 Lq))&&(c0 gi kv 21043 9 Lr))&&((((c0 gi 16 17 9 Ls)&&(c0 gi gv 0x9c673 9 Lt))&&(c0 gn 16 19 11 Lu))&&(c0 gn 16 16 11 Lv)))&&((((c0 gn 528 560 11 Lw)&&(c0 gn gj 0x148c695 11 Lx))&&(c0 gn 528 560 11 Ly))&&(c0 gn gb 0x2508d673 11 Lz)))&&((((c0 gn gz 0x4e11a5673 11 Ma)&&(c0 ib 16 18 10 Mb))&&(c0 ib 16 17 10 Mc))&&(c0 ib gz 0x56539d2b5 10 Md))))&&(((((((c0 ib jy 0x946b28d6b2 10 Me)&&(c0 ib jp 0x4693a5295ad632 10 Mf))&&(c0 b4 jy 0x9ce93a5654 14 Mj))&&(c0 gw gv 0x94ab2 10 Mk))&&((((c0 ga gz 0x4231a5232 10 Mm)&&(c0 ga 16 16 10 Mn))&&(c0 ga jy 0x9d6318d292 10 Mo))&&(c0 ga gy 0x139d631a5253 10 Mp)))&&((((c0 ga 16 16 10 Mq)&&(c0 ga gj 0x139c692 10 Mr))&&(c0 ga gv 0x9c231 10 Ms))&&(c0 ga pv yv 10 Mt)))&&((((c0 gk 16 17 9 Na)&&(c0 gk 16 17 9 Nb))&&(c0 gk 16 17 9 Nc))&&(c0 gk gz 0x5231a5274 9 Fm))))=true:=by decide +kernel
lemma n9:(((((((c0 gk gz 0x4a34a5273 9 Fn)&&(c0 b4 nm 0x2b39ce93a5a93 14 Nf))&&(c0 ia gv 0x94654 9 Ng))&&(c0 ia gb 0x2948ca94 9 Nh))&&((((c0 ia gb 0x232a5294 9 Ni)&&(c0 b4 gb 0x294a52b5 14 Nj))&&(c0 gq 528 563 8 Nk))&&((c0 gq 16 18 8 Nl)&&(c0 gq gj yk 8 Nm))))&&((((c0 gq 16 15 8 Nn)&&(c0 gq gv 0x8c652 8 No))&&(c0 b4 gc 0x9ce74a5273bceb3 14 Np))&&((c0 gl 16 16 10 Fd)&&(c0 gl 528 528 10 Ff))))&&((((c0 gl 16 16 10 Fg)&&(c0 gl 528 528 10 Fh))&&(c0 gl 16 16 10 Fi))&&((c0 gl 16 16 10 Fj)&&(c0 b4 fk su 14 Fl))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a6 io 536871976 402655760 kc 0 0 5 [] Tg U)&&(a6 ij 3221487618 524289 255 0 0 4 [] Sc dt))&&(a6 lh 67108872 402653204 255 0 0 4 [] Sd du))&&(a6 wu 263296 4718656 511 0 0 4 [] Se dt))&&((((a6 qw 10737484928 17179910656 kc 0 0 6 [] Sf ea)&&(a6 lv 3229941760 51544469504 gg 0 0 7 [] Sg dt))&&(a6 ig 263298 4718673 kc 0 0 6 [] Sh dt))&&(a6 jl 2359434 yq kc 0 0 5 [] Si U)))&&((((a6 pt 66698 45649 gg 16 16 6 [] Sj U)&&(a6 lm 2359306 524289 255 0 0 4 [] Sk dt))&&(a6 jg 11274290304 51975817728 gg 16 18 7 [] Sl dq))&&(a6 gr me pn fo gv 0x94672 9 [] Sm ev)))&&((((a6 gr me pn fo gv 0x94654 9 [fg] Sn ek)&&(a6 gr me pn fo gj 0x1294a72 9 [fe,fg] So ej))&&(a6 rv 2163850 4760080 jc gv 0x8c631 7 [] Sq U))&&(a6 mx 10747904128 34360437248 gg 16 16 7 [] Sr dq)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a6 vm 3825205282 38705037317 jc 528 595 8 [] Gc eb)&&(a6 gr me pn fo 16 16 9 [] Gd eb))&&(a6 js 2098314 4719120 kc 528 561 6 [] Ge dy))&&(a6 gr me pn fo gb 0x252a5292 9 [fd] Gf dy))&&((((a6 gu px pg fy 528 593 8 [] Gh dw)&&(a6 gu px pg fy kv 20050 8 [ff] Gi du))&&(a6 gu px pg fy 16 16 8 [ff,fs] Gj dq))&&(a6 gu px pg fy 16 17 8 [fe,ff,fs] Gk dz)))&&((((a6 gu px pg fy 16 17 8 [fp,fe,ff,fs] Gl ec)&&(a6 ym 2360458 5768021 lk 528 560 8 [] Gn dr))&&(a6 yp 327682 5795861 0x7ffffff 0 0 6 [] Go dr))&&(a6 3993615 2359306 1634309 xg 16 17 6 [] Gp dr)))&&((((a6 ph 67371010 51904517 sl 16 18 7 [] Gs eb)&&(a6 ir 67372162 ya iv 16 17 9 [] Gt eb))&&(a6 uf 67174402 302014484 sl 0 0 7 [] Gu el))&&(a6 ir 67372162 ya iv 16 17 9 [63] Gv ej)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w5:(((((a6 gm pe ql gg kv 18033 8 [] Gx dq)&&(a6 gf kq lr fq gb 0x2938ce57 12 [fj] Gy ep))&&((a6 ts 536937512 402819600 gg 16 16 6 [] Gz U)&&((a6 kl 11274289280 34527513088 kc 528 594 7 [] Hb em)&&(a6 qr 2759852066 38689832964 jc gj 0x139ce71 8 [] Hc dy))))&&((a6 lx 11341398186 38822480644 fv gj 0x1194e75 10 [] Hd em)&&((a6 kn ms vx sl kv yf 7 [] He dy)&&(a6 qy 11878269066 4479517509 fo gj 0x12a4a52 9 [] Hg dw))))&&((a6 gm pe ql gg 528 561 8 [] Hh ex)&&((a6 gm pe ql gg 16 16 8 [fc] Hi es)&&(a6 gm pe ql gg 16 16 8 [ff,fc] Hj ej))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((a6 gm pe ql gg kv 20017 8 [fd,ff,fc] Hk ek)&&((a6 gm pe ql gg 528 561 8 [fd,fe,ff,fc] Hl ds)&&(a6 ft iq ix fl 16 16 10 [] Hn dt)))&&((((a6 tw 545522850 323487825 fo gv 0x84a52 8 [] Ho U)&&(a6 ty 536871082 167774720 kc 0 0 5 [] Hp dr))&&(a6 ol 3221226658 51539609681 jc 528 561 7 [] Hq dq))&&(a6 gw ob qm fo gb 0x23195294 9 [] Hr dy)))&&((((a6 gw ob qm fo 16 17 9 [fe] Hs eb)&&(a6 ft iq ix fl gj 0x109c694 10 [fd] Hu dv))&&(a6 kf ww ve fo gb 0x2518ce93 9 [] Hv ek))&&(a6 ft iq ix fl 16 16 10 [fh,fd] Hx em)))&&((((a6 jl 2359434 yq kc 16 18 7 [] Hy ed)&&(a6 xS 545521826 50858049 jc 16 16 8 [] Hz ed))&&(a6 ft iq ix fl 16 17 10 [fh,fd,fc] Ia ef))&&(a6 ft iq ix fl 16 16 10 [fh,fd,fe,fc] Ib ew)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w6:(((((a6 ft iq ix fl gj 0x109ce34 10 [fh,fd,fe,ff,fc] Ic dz)&&(a6 ft iq ix fl gv 0x9ce71 10 [fh,fp,fd] Id ds))&&((a6 ft iq ix fl 16 16 10 [4032,fh,fp,fd] Ie eh)&&((a6 fz lq pf fo 528 561 8 [] If ds)&&(a6 fz lq pf fo 16 16 8 [4032] Ig dz))))&&((a6 fz lq pf fo gj 0x118ce73 8 [4032,fp] Ih dr)&&((a6 fz lq pf fo 0 0 8 [63,4032,fp] Ii dx)&&(a6 fz lq pf fo 16 16 8 [63,4032,fp,fc] Ij dv))))&&((a6 ue 1162 436208144 kc 0 0 4 [] Ik U)&&((a6 fz lq pf fo gv 0x9ca52 8 [63,4032,fh,fp,fc] Il U)&&(a6 ft iq ix fl gb 0x271ad691 10 [4032,fh,fp,fd,fc] Im eo))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a6 ft iq ix fl gb 0x2b39d694 10 [4032,fh,fp,fd,ff,fc] In dy)&&(a6 ft iq ix fl 16 17 10 [63,4032,fh,fp,fd] Ip dq))&&(a6 ft iq ix fl 16 16 10 [63,4032,fh,fp,fd,fe] Iq dx))&&(a6 kn ms vx sl 0 0 5 [] It U))&&((((a6 jw ms vr jc 528 560 6 [] Iu U)&&(a6 jw ms vr jc 16 16 8 [] Iv dy))&&(a6 fm ip im fv 16 16 9 [] Iw eh))&&(a6 la 3833856034 38706610181 fv 16 16 9 [] Ix dw)))&&((((a6 fm ip im fv 16 16 9 [] Iy en)&&(a6 fm ip im fv 16 16 9 [fh] Iz er))&&(a6 fm ip im fv 16 16 9 [fh,fj] Ja ej))&&(a6 fm ip im fv 16 17 9 [4032,fh,fj] Jb eb)))&&((((a6 fm ip im fv gv 0x9d252 9 [63,4032,fh,fj] Jc dt)&&(a6 fm ip im fv 16 15 9 [fd,fg,fc] Jd dy))&&(a6 gx ln qt gg kv 17971 8 [] Jf dv))&&(a6 fm ip im fv gv 0x84652 9 [] Jg dv)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a6 fm ip im fv kv 16978 9 [] Jh ds)&&(a6 gx ln qt gg 16 16 8 [] Ji dy))&&(a6 gx ln qt gg gb 0x2319ce73 8 [63] Jj dq))&&(a6 fm ip im fv 16 16 9 [] Jk dq))&&((((a6 gr me pn fo gj 0x1194a10 8 [] Jn U)&&(a6 kg wx vf fu 528 560 10 [] Jo ec))&&(a6 vo 2759852160 38689835264 gg 528 528 7 [] Jq dq))&&(a6 iy wz vb fy kv yf 9 [] Jr ed)))&&((((a6 jx wl wk gg 16 17 7 [] Ju dq)&&(a6 it pd wj fo 16 17 9 [] Jv ed))&&(a6 pc 11813519498 yq xg 16 16 6 [] Kc U))&&(a6 it pd wj fo gj 0x128ce94 9 [fh] Jw dy)))&&((((a6 qc 10737419434 51539610128 gg 16 16 6 [] Kb U)&&(a6 qb 10747905194 51544328720 fo gb 0x23294a11 8 [] Kd U))&&(a6 uc me 457749073 fr 16 16 10 [] Ke dr))&&(a6 qu 11813586058 17184633425 fx 16 16 10 [] Kf dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a6 ie ua ud fv 528 561 8 [] Kg dx)&&(a6 jx wl wk gg 16 18 7 [] Kh ds))&&(a6 ie ua ud fv 16 16 8 [fc] Ki dq))&&(a6 ie ua ud fv gv 0x84652 8 [fe,fc] Kj dr))&&((((a6 ie ua ud fv gz 0x465294a52 8 [63,fe,fc] Kk U)&&(a6 tx 547618986 185076289 fv kv 17011 8 [] Kl dr))&&(a6 jk xT xX fu 16 17 10 [] Km eb))&&(a6 jk xT xX fu gb 0x271a52b2 10 [fd] Kn eh)))&&((((a6 fw iu jb fx 528 528 10 [] Kp dx)&&(a6 kk wm vw lk 16 16 8 [] Kq dr))&&(a6 kk wm vw lk 16 16 8 [63] Kr U))&&(a6 fw iu jb fx gv 0x94675 10 [fc] Ks ee)))&&((((a6 fw iu jb fx 16 16 10 [63,fc] Kt du)&&(a6 fw iu jb fx 528 561 10 [fs,fc] Ku dw))&&(a6 qa 11274290346 51975817744 fv gb 0x2949c253 9 [] Kv ds))&&(a6 iz 3766748288 51863095360 fo gj 0x109ce52 9 [] Kw ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a6 fw iu jb fx 528 528 10 [ff,fs,fc] Kx dq)&&(a6 fw iu jb fx 16 16 10 [fe,ff,fs,fc] Ky ea))&&(a6 fw iu jb fx 16 16 10 [fj,fe,ff,fs,fc] Kz dv))&&(a6 fw iu jb fx 16 17 10 [fh,fj,fe,ff,fs,fc] La ds))&&((((a6 fw iu jb fx 16 16 10 [63,4032,fh,fj,fe,ff,fs,fc] Lc dz)&&(a6 7866270 2098314 5767956 gg 16 16 7 [] Le dy))&&(a6 nf 9730786312 21894267733 iv 528 627 8 [] Lf ee))&&(a6 mu 10200612904 51959205905 fy gv 0xa4a91 9 [] Lg ee)))&&((((a6 fz lq pf fo gj 0x12ac652 10 [] Lj ef)&&(a6 nr 612630562 52064261 fy 0 0 7 [] Lk U))&&(a6 tu 612433954 307912724 fy gv 0x9ca73 8 [] Ll dr))&&(a6 gi mo mr fr kv 17043 9 [] Lm dr)))&&((((a6 gi mo mr fr gj 0x14a5233 9 [63] Ln dt)&&(a6 gi mo mr fr 16 15 9 [63,fd] Lo ec))&&(a6 gi mo mr fr gv 0xa4e33 9 [63,fd,fg] Lp dw))&&(a6 gi mo mr fr 16 17 9 [63,fd,ff,fg] Lq ef)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a6 gi mo mr fr kv 21043 9 [63,fp,fd,ff,fg] Lr dq)&&(a6 gi mo mr fr 16 17 9 [63,fd,fe,ff,fg] Ls dx))&&(a6 gn nv nz fq 16 19 11 [] Lu eg))&&(a6 gn nv nz fq 16 16 11 [jq] Lv dw))&&((((a6 gn nv nz fq 528 560 11 [ff] Lw ec)&&(a6 gn nv nz fq 528 560 11 [fd,ff,fg] Ly dx))&&(a6 gn nv nz fq gb 0x2508d673 11 [fd,ff,fg,fc] Lz dq))&&(a6 ib tb ry fr 16 18 10 [] Mb eb)))&&((((a6 ib tb ry fr 16 17 10 [fd] Mc eo)&&(a6 ib tb ry fr gz 0x56539d2b5 10 [fd,ff] Md dy))&&(a6 ib tb ry fr jy 0x946b28d6b2 10 [fd,fe,ff] Me ee))&&(a6 vn ln 38656280901 fo 16 16 9 [] Mg dq)))&&((((a6 vy pd 21480604501 fu 16 16 10 [] Mh dq)&&(a6 ul 12348032170 51992595025 fu 16 16 10 [] Mi dq))&&(a6 uy ob 55834736981 fr 16 16 11 [] Ml eb))&&(a6 ga lc ky fl gz 0x4231a5232 10 [] Mm dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a6 ga lc ky fl 16 16 10 [fc] Mn ds)&&(a6 ga lc ky fl 16 16 10 [4032,fe,fg,fc] Mq en))&&(a6 ga lc ky fl gj 0x139c692 10 [4032,fd,fe,fg,fc] Mr dv))&&(a6 ga lc ky fl gv 0x9c231 10 [4032,fh,fe,fg,fc] Ms dt))&&((((a6 uz 2155937826 55840497684 iv 16 16 8 [] Mu dr)&&(a6 jm ss va fr 16 17 10 [] Mv dy))&&(a6 vu ln 34360408129 jo 16 16 9 [] Mx dv))&&(a6 xP lq 52066629 fr 16 16 10 [] My dv)))&&((((a6 xU 69272714 442032916 fr 16 16 10 [] Mz ei)&&(a6 gk pp ot fo 16 17 9 [] Na el))&&(a6 gk pp ot fo 16 17 9 [jq] Nb dy))&&(a6 gk pp ot fo 16 17 9 [63,jq] Nc ed)))&&((((a6 gk pp ot fo gz 0x5231a5274 9 [63,jq,fh] Fm et)&&(a6 mv 3766812706 51863236625 fl 16 16 10 [] Nd dr))&&(a6 ia xd vg jo gv 0x94654 9 [] Ng eh))&&(a6 ia xd vg jo gb 0x2948ca94 9 [fc] Nh dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((a6 gq pb ow fy 528 563 8 [] Nk ea)&&((a6 gq pb ow fy 16 18 8 [fj] Nl ds)&&(a6 gq pb ow fy gj yk 8 [4032,fj] Nm dr)))&&((((a6 gq pb ow fy 16 15 8 [63,4032,fj] Nn dv)&&(a6 gq pb ow fy gv 0x8c652 8 [63,4032,fh,fj] No U))&&(a6 lz 3766747298 34410596417 jo kv 17042 9 [] Fc dq))&&(a6 gl oa nd fu 16 16 10 [] Fd dx)))&&((a6 ja 3833856128 38706612544 fo 16 16 9 [] Fe ds)&&((a6 gl oa nd fu 528 528 10 [fc] Ff dw)&&(a6 gl oa nd fu 16 16 10 [ff,fc] Fg dq))))&&((((a6 gl oa nd fu 528 528 10 [fe,ff,fc] Fh dt)&&(a6 gl oa nd fu 16 16 10 [fd,fe,ff,fc] Fi ds))&&(a6 gl oa nd fu 16 16 10 [4032,fd,fe,ff,fc] Fj U))&&(a6 ov 12425887914 38840830789 pw 528 528 11 [] Fk U)))=true:=by decide +kernel
lemma s0:c6 io 5:=r4 (O (G (G j6))) a5 (G (G p8))
lemma s1:c6 ig 5:=c9 (a3 (O (G (G (G a4)))) (a8 s0))
lemma g7:c6 il 5:=c9 (a3 (N (G (G (G a4)))) (a8 s1))
lemma L5:c6 ks 5:=c9 (a3 (O (I (G (G a4)))) (a8 g7))
lemma Db:c6 lf 5:=c9 (a3 (N (I (G (G a4)))) (a8 L5))
lemma B3:c6 oi 5:=c9 (a3 (O (H (G (G a4)))) (a8 s0))
lemma xN:c6 27924209664 5:=c9 (a3 (N (H (G (G a4)))) (a8 B3))
lemma C8:Y ij dt 4:=e8 (N (G (G j6))) a5 (I (G p8))
lemma x0:Y 1690 dr 4:=a3 (O (E (G (G a4)))) C8
lemma F6:Y ku du 4:=a3 (N (E (G (G a4)))) x0
lemma Ss:Y kr du 4:=a3 (O (G (I (G a4)))) F6
lemma A9:Y lh du 4:=e8 (O (I (G j6))) a5 (H (G p8))
lemma Su:Y wc du 4:=a3 (N (G (I (G a4)))) A9
lemma C9:Y mq dr 4:=a3 (O (I (I (G a4)))) A9
lemma y4:Y np dt 4:=a3 (N (I (I (G a4)))) C9
lemma w7:Y jh dq 4:=a3 (O (H (I (G a4)))) y4
lemma xA:Y 30064885760 du 4:=a3 (N (H (I (G a4)))) w7
lemma Sv:Y vz du 4:=a3 (O (E (I (G a4)))) A9
lemma xB:Y 43631247360 du 4:=a3 (N (E (I (G a4)))) F6
lemma Cp:Y wu dt 4:=e8 (N (I (G j6))) a5 (E (G p8))
lemma Sw:Y vp dq 4:=a3 (O (G (H (G a4)))) Cp
lemma xC:Y 11012736 dq 4:=a3 (N (G (H (G a4)))) Sw
lemma Cq:Y qp dx 4:=a3 (O (I (H (G a4)))) xC
lemma xD:Y 60129771520 du 4:=a3 (N (I (H (G a4)))) w7
lemma Sx:Y uv du 4:=a3 (O (H (H (G a4)))) w7
lemma Sy:Y qw ea 6:=e8 (O (H (G j6))) a5 (G (I p8))
lemma o9:Y jf dr 6:=a3 (N (H (H (G a4)))) Sy
lemma Cr:Y ly dq 6:=a3 (O (E (H (G a4)))) o9
lemma Sz:Y vj du 6:=a3 (N (E (H (G a4)))) Cr
lemma T2:Y kp dt 6:=a3 (O (G (E (G a4)))) o9
lemma Ta:Y we du 6:=a3 (N (G (E (G a4)))) T2
lemma T3:c6 kl 5:=c9 (a3 (O (I (E (G a4)))) (a8 Db))
lemma L1:Y lv dt 7:=e8 (N (H (G j6))) a5 (I (I p8))
lemma Tb:Y uq du 7:=a3 (N (I (E (G a4)))) L1
lemma y5:Y ig dt 6:=e8 (O (E (G j6))) a5 (H (I p8))
lemma L2:Y il dv 6:=a3 (O (H (E (G a4)))) y5
lemma F7:Y rx ds 6:=a3 (N (H (E (G a4)))) L2
lemma Cs:c6 yn 5:=c9 (a3 (O (E (E (G a4)))) (a8 s1))
lemma B0:c6 jl 5:=r4 (N (E (G j6))) a5 (E (I p8))
lemma F8:c6 js 5:=c9 (a3 (N (E (E (G a4)))) (a8 B0))
lemma T4:c6 jf 5:=c9 (a3 (O (G (G (I a4)))) (a8 F8))
lemma T5:c6 pt 6:=r4 (O (G (I j6))) (J T4 a5) (G (H p8))
lemma Ct:Y 798723 dr 4:=a3 (N (G (G (I a4)))) w7
lemma xE:Y lm dt 4:=e8 (N (G (I j6))) a5 (I (H p8))
lemma F9:Y xz dr 4:=a3 (O (I (G (I a4)))) xE
lemma T6:Y 1690 ds 4:=a3 (N (I (G (I a4)))) x0
lemma Tc:Y js ds 6:=a3 (O (H (G (I a4)))) o9
lemma T7:Y oo dq 4:=a3 (N (H (G (I a4)))) w7
lemma T8:Y jg dq 7:=e8 (O (I (I j6))) (J T7 a5) (H (H p8))
lemma G0:Y li dr 7:=a3 (O (E (G (I a4)))) T8
lemma Cu:Y pm ds 7:=a3 (N (E (G (I a4)))) G0
lemma Td:Y jf ec 6:=a3 (O (G (I (I a4)))) o9
lemma xF:V gr ev 9 []:=c7 (c5 (G (G c4)) (G (G (G e9)))) (J (b5 (N (G (I (I a4)))) F7) (J (b3 3069 Cs) (J (b5 (N (G (I (I a4)))) Cu) (J (b5 (O (I (I (I a4)))) Td) a5)))) (E (H p8))
lemma Cv:Y jl dq 6:=a3 (N (I (I (I a4)))) o9
lemma xG:V gr ek 9 [fg]:=c7 (c5 (G (G c4)) (I (G (G e9)))) (J (b5 (O (H (I (I a4)))) T6) (J (b5 (O (H (I (I a4)))) Tc) (J (b5 (O (H (I (I a4)))) Cu) (J (b5 (N (H (I (I a4)))) Cv) a5)))) (G (E p8))
lemma Cw:Y nn dt 6:=a3 (O (E (I (I a4)))) y5
lemma xH:V gr ej 9 [fe,fg]:=c7 (c5 (G (G c4)) (H (G (G e9)))) (J (b5 (N (E (I (I a4)))) F7) (J (b3 4029 B0) (J (b3 4029 T5) (J (b5 (O (G (H (I a4)))) y5) (J (b5 (O (G (H (I a4)))) Cw) a5))))) (I (E p8))
set_option maxHeartbeats 0 in
lemma wZ:a6 gr me pn fo gb 0x232a4e72 9 [fd,fe,fg] Sp ds=true:=by decide +kernel
lemma xI:V gr ds 9 [fd,fe,fg]:=c7 (c5 (G (G c4)) (E (G (G e9)))) (J F7 (J (b3 4093 Cs) (J (b3 4093 s1) (J T6 (J Tc (J Cu a5)))))) wZ
lemma xJ:V gr ds 9 [fe,fg]:=d4 fd (N (G (H (I a4)))) xH (d0 (O (I (H (I a4)))) xI)
lemma xK:V gr ds 9 [fg]:=d4 fe (N (I (H (I a4)))) xG (d0 (O (H (H (I a4)))) xJ)
lemma xL:V gr ds 9 []:=d4 fg (N (H (H (I a4)))) xF (d0 (O (E (H (I a4)))) xK)
lemma Cx:Y gr ds 9:=k4 xL
lemma Cy:Y kx du 9:=a3 (N (E (H (I a4)))) Cx
lemma L3:c6 rv 7:=r4 (N (I (I j6))) (J F8 (J T4 (J Cs (J B3 a5)))) (H (E p8))
lemma v0:c6 jz 7:=c9 (a3 (O (G (E (I a4)))) (a8 L3))
lemma T9:Y jt dv 4:=a3 (N (G (E (I a4)))) C8
lemma B1:Y lm dr 4:=a3 (O (I (E (I a4)))) T9
lemma Cz:c6 yo 5:=c9 (a3 (N (I (E (I a4)))) (a8 L5))
lemma U0:Y ll dv 6:=a3 (O (H (E (I a4)))) o9
lemma Da:Y ji dv 6:=a3 (N (H (E (I a4)))) U0
lemma xM:Y 45108169344 dq 6:=a3 (O (E (E (I a4)))) Da
lemma U1:Y mx dq 7:=e8 (O (H (I j6))) (J xM a5) (E (E p8))
lemma Te:Y pt dr 7:=a3 (N (E (E (I a4)))) U1
lemma B2:Y ko dr 4:=a3 (O (G (G (H a4)))) C8
lemma Tf:Y vq ea 6:=a3 (N (G (G (H a4)))) F7
lemma gE:Y vm eb 8:=e8 (N (H (I j6))) (J (b5 (O (I (G (H a4)))) B2) (J (b3 4030 L5) a5)) (G (G p9))
lemma Nq:Y jz eb 8:=a3 (N (I (G (H a4)))) gE
lemma gF:V gr eb 9 []:=c7 (c5 (G (G c4)) (G (I (G e9)))) (J Nq a5) (I (G p9))
lemma E8:Y ku dq 4:=a3 (O (H (G (H a4)))) F6
lemma I9:Y js dy 6:=e8 (O (E (I j6))) (J (b5 (N (H (G (H a4)))) E8) (J (b5 (O (E (G (H a4)))) x0) a5)) (H (G p9))
lemma gG:V gr dy 9 [fd]:=c7 (c5 (G (G c4)) (I (I (G e9)))) (J (b5 (O (E (G (H a4)))) o9) (J (b5 (O (E (G (H a4)))) Ct) (J (b5 (O (E (G (H a4)))) F9) (J (b5 (O (E (G (H a4)))) B1) (J (b5 (N (H (G (H a4)))) Cv) (J I9 a5)))))) (E (G p9))
set_option maxHeartbeats 0 in
lemma eH:a6 gr me pn fo gz 0x4e93a5251 9 [fd,fe] Gg dr=true:=by decide +kernel
lemma gH:V gr dr 9 [fd,fe]:=c7 (c5 (G (G c4)) (H (I (G e9)))) (J (b3 4094 v0) (J o9 (J F9 (J x0 (J (b3 4094 B3) (J B1 (J (b3 4094 Cz) a5))))))) eH
lemma gI:V gr dr 9 [fd]:=d4 fe (N (E (G (H a4)))) gG (d0 (O (G (I (H a4)))) gH)
lemma gJ:V gr dr 9 []:=d4 fd (N (G (I (H a4)))) gF (d0 (O (I (I (H a4)))) gI)
lemma Q0:Y gr dr 9:=k4 gJ
lemma Ao:Y ja dt 9:=a3 (N (I (I (H a4)))) Q0
lemma Ap:Y ii dv 9:=a3 (O (H (I (H a4)))) Ao
lemma Nr:Y kx dq 9:=a3 (N (H (I (H a4)))) Ap
lemma Aq:Y py du 9:=a3 (O (E (I (H a4)))) Nr
lemma Ar:Y lj dw 6:=a3 (N (E (I (H a4)))) y5
lemma As:Y io ds 6:=a3 (O (G (H (H a4)))) Tf
lemma gQ:c6 369190272 5:=c9 (a3 (N (G (H (H a4)))) (a8 s1))
lemma gK:V gu dw 8 []:=c7 (c5 (O (I (G c4))) (E (I (G e9)))) (J Ar (J (b3 3839 gQ) a5)) (G (I p9))
lemma Q1:c6 lj 5:=c9 (a3 (O (I (H (H a4)))) (a8 Db))
lemma Q2:c6 rz 6:=c9 (a3 (N (I (H (H a4)))) (a8 T5))
lemma Ns:c6 vk 6:=c9 (a3 (O (H (H (H a4)))) (a8 Q2))
lemma gL:c6 28353603200 6:=c9 (a3 (N (H (H (H a4)))) (a8 Ns))
lemma Fs:Y 114716 du 4:=a3 (O (E (H (H a4)))) A9
lemma gM:V gu du 8 [ff]:=c7 (c5 (O (I (G c4))) (G (H (G e9)))) (J (b3 3583 T4) (J (b3 3583 Q1) (J Fs a5))) (I (I p9))
lemma Q3:Y kr dq 4:=a3 (N (E (H (H a4)))) E8
lemma Nt:Y nx dq 7:=a3 (O (G (E (H a4)))) T8
lemma gN:V gu dq 8 [ff,fs]:=c7 (c5 (O (I (G c4))) (I (H (G e9)))) (J Nt a5) (H (I p9))
lemma Nu:Y jn dz 6:=a3 (N (G (E (H a4)))) As
lemma gO:V gu dz 8 [fe,ff,fs]:=c7 (c5 (O (I (G c4))) (H (H (G e9)))) (J Nu a5) (E (I p9))
lemma gP:V gu ec 8 [fp,fe,ff,fs]:=c7 (c5 (O (I (G c4))) (E (H (G e9)))) (J Td a5) (G (H p9))
lemma J0:c6 jn 5:=c9 (a3 (O (I (E (H a4)))) (a8 s1))
lemma eI:a6 gu px pg fy kv yf 8 [fp,fe,ff,fs,fg] Gm U=true:=by decide +kernel
lemma gR:V gu U 8 [fp,fe,ff,fs,fg]:=c7 (c5 (O (I (G c4))) (G (E (G e9)))) (J (a8 Q1) (J (a8 T4) (J (a8 J0) a5))) eI
lemma gS:V gu U 8 [fp,fe,ff,fs]:=d4 fg (N (I (E (H a4)))) gP (d0 (O (H (E (H a4)))) gR)
lemma gT:V gu U 8 [fe,ff,fs]:=d4 fp (N (H (E (H a4)))) gO (d0 (O (E (E (H a4)))) gS)
lemma gU:V gu U 8 [ff,fs]:=d4 fe (N (E (E (H a4)))) gN (d0 (O (G (G (E a4)))) gT)
lemma gV:V gu U 8 [ff]:=d4 fs (N (G (G (E a4)))) gM (d0 (O (I (G (E a4)))) gU)
lemma gW:V gu U 8 []:=d4 ff (N (I (G (E a4)))) gK (d0 (O (H (G (E a4)))) gV)
lemma At:c6 gu 8:=c9 (k4 gW)
lemma Au:c6 qx 8:=c9 (a3 (N (H (G (E a4)))) (a8 At))
lemma Q4:c6 ox 8:=c9 (a3 (O (E (G (E a4)))) (a8 Au))
lemma Av:c6 po 6:=c9 (a3 (N (E (G (E a4)))) (a8 gL))
lemma Nv:Y ym dr 8:=e8 (N (E (I j6))) (J (b3 4094 v0) (J (b3 4094 Av) a5)) (I (H p9))
lemma Nw:Y yp dr 6:=e8 (O (G (H j6))) a5 (H (H p9))
lemma gX:Y 3993615 dr 6:=e8 (N (G (H j6))) (J B1 a5) (E (H p9))
lemma gY:Y 124830 dr 7:=a3 (O (G (I (E a4)))) Te
set_option maxHeartbeats 0 in
lemma eJ:a6 8255455 me 5829461 fr gj 0x129ce11 10 [] Gq dr=true:=by decide +kernel
lemma gZ:Y 8255455 dr 10:=e8 (O (I (H j6))) (J Nv (J Q0 (J Nw (J gX (J gY a5))))) eJ
lemma Aw:Y qn du 10:=a3 (N (G (I (E a4)))) gZ
lemma Nx:Y vl ea 4:=a3 (O (I (I (E a4)))) C8
lemma dF:Y pl ea 7:=a3 (N (I (I (E a4)))) G0
lemma Fr:Y wh ea 7:=a3 (O (H (I (E a4)))) dF
lemma dG:Y nh ea 7:=a3 (N (H (I (E a4)))) Fr
def Fu:List F:=[⟨3968,yw,so,yx,sn,sp,0x200002008420,0,0x200002008420,0x84010840100001⟩,⟨0x3e000,xm,sg,xn,sf,sh,0x80200800108421,0,0x80200800108421,0x4010042000000⟩,⟨0xf80000,wq,rl,wr,rk,rm,0x4000000000420,0,0x4000000000420,0x80210842108001⟩,⟨0x3e000000,sv,rb,sw,ra,rc,0x4200042100001,0,0x4200042100001,0x80010800008420⟩,⟨0x82082080,sq,ri,sr,rh,rj,33824,0,33824,0x84210842100001⟩,⟨0x104104100,tq,rp,tr,ro,rq,0x4200842100401,0,0x4200842100401,0x80010000008020⟩,⟨0x410410400,xk,re,xl,rd,rf,0x80210000008001,0,0x80210000008001,0x4000842100420⟩,⟨0x820820800,sx,sj,sy,si,sk,0x84000000100021,0,0x84000000100021,0x210842008400⟩]
set_option maxHeartbeats 0 in
lemma bZ:Fu=j3 gf kq Gr eu:=by decide +kernel
abbrev dU:=q7 gf kq lr fq gc
abbrev Ag:=n7 fq gc 0xa56f194a95adef7 12 [] gf Fu
abbrev A7:=Ag.flatMap (fun s=>l7 gf fq gc 11 (true,s))
abbrev A6:=A3 gf kq lr fq gc 11
set_option maxHeartbeats 0 in
lemma aM:(A7.take 2).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aO:((A7.drop 2).take 4).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aP:((A7.drop 6).take 1).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aQ:((A7.drop 7).take 6).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aR:((A7.drop 13).take 6).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aS:((A7.drop 19).take 1).all (A6)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aT:(A7.drop 20).all (A6)=true:=by decide +kernel
lemma cE:A7.all (A6)=true:=o3 aM (g0 aO (g0 aP (g0 aQ (g0 aR (g0 aS aT)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:Ag.all (dU 12)=true:=B5 gf kq lr fq gc 9 Ag (by decide +kernel) cE
lemma hE:V gf eu 12 []:=Dp bZ (c5 (N (I (G c4))) (I (E (G e9)))) (J (b5 (O (E (I (E a4)))) Ss) (J (b5 (O (E (I (E a4)))) Sv) (J (b5 (O (E (I (E a4)))) Sx) (J (b5 (O (E (I (E a4)))) Sz) (J (b5 (O (E (I (E a4)))) Ta) (J (b5 (O (E (I (E a4)))) Tb) (J (b5 (O (E (I (E a4)))) Cy) (J (b5 (O (E (I (E a4)))) Aq) (J (b5 (O (E (I (E a4)))) Aw) (J (b5 (N (E (I (E a4)))) Nx) (J (b5 (N (E (I (E a4)))) Sy) (J (b5 (N (E (I (E a4)))) dG) a5)))))))))))) eK
lemma Ny:c6 xp 5:=c9 (a3 (O (G (H (E a4)))) (a8 s0))
lemma Nz:Y yg dt 4:=a3 (N (G (H (E a4)))) y4
lemma Oa:Y xZ dt 4:=a3 (O (I (H (E a4)))) y4
lemma Ax:Y ph eb 7:=e8 (N (I (H j6))) (J (b5 (N (I (H (E a4)))) y4) a5) (G (E p9))
lemma hH:V ir eb 9 []:=c7 (c5 (H (G c4)) (H (E (G e9)))) (J Ax a5) (I (E p9))
lemma Ob:Y xO dx 4:=a3 (O (H (H (E a4)))) A9
lemma Oc:Y uf el 7:=e8 (O (H (H j6))) a5 (H (E p9))
lemma J1:Y tc el 7:=a3 (N (H (H (E a4)))) Oc
lemma Od:Y md ej 7:=a3 (O (E (H (E a4)))) J1
lemma hJ:V ir ej 9 [63]:=c7 (c5 (H (G c4)) (E (E (G e9)))) (J Od a5) (E (E p9))
set_option maxHeartbeats 0 in
lemma eL:a6 ir 67372162 ya iv gj 0x14a5292 9 [63,4032] Gw dt=true:=by decide +kernel
lemma hQ:V ir dt 9 [63,4032]:=c7 (c5 (H (G c4)) (G (G (I e9)))) (J y5 (J Cp (J Nz (J y4 (J Oa a5))))) eL
lemma hU:V ir dt 9 [63]:=d4 4032 (N (E (H (E a4)))) hJ (d0 (O (G (E (E a4)))) hQ)
lemma hV:V ir dt 9 []:=d4 63 (N (G (E (E a4)))) hH (d0 (O (I (E (E a4)))) hU)
lemma Ay:Y ir dt 9:=k4 hV
lemma Oe:Y xV du 9:=a3 (N (I (E (E a4)))) Ay
lemma Q5:Y mj dq 6:=a3 (O (H (E (E a4)))) Tf
lemma J2:Y mz dq 6:=a3 (N (H (E (E a4)))) Q5
lemma Az:Y je dq 6:=a3 (O (E (E (E a4)))) J2
lemma Of:Y yh dq 4:=a3 (N (E (E (E a4)))) y4
lemma J3:Y iw dq 6:=a3 (O (G (G (G b6)))) J2
lemma Ba:Y gm dq 8:=e8 (c5 (O (E (G c4))) (I (G (I e9)))) (J Az (J Of (J J3 a5))) (O (G w5))
lemma Og:Y nq dq 8:=a3 (N (G (G (G b6)))) Ba
lemma Q6:Y jg dx 8:=a3 (O (I (G (G b6)))) Og
lemma Oh:Y pm dv 8:=a3 (N (I (G (G b6)))) Q6
lemma J4:Y jv ds 8:=a3 (O (H (G (G b6)))) Oh
lemma Bb:Y qd ds 8:=a3 (N (H (G (G b6)))) J4
lemma Oi:Y ut ds 8:=a3 (O (E (G (G b6)))) Bb
lemma Pa:Y vd ed 7:=a3 (N (E (G (G b6)))) Ax
lemma Bj:Y qj eb 7:=a3 (O (G (I (G b6)))) Pa
lemma dJ:Y md ed 7:=a3 (N (G (I (G b6)))) Bj
lemma dK:Y 23991508992 eg 7:=a3 (O (I (I (G b6)))) dJ
lemma dL:Y 477103872 ep 7:=a3 (N (I (I (G b6)))) dK
lemma hW:V gf ep 12 [fj]:=c7 (c5 (N (I (G c4))) (H (G (I e9)))) (J (b5 (O (H (I (G b6)))) Su) (J (b5 (O (H (I (G b6)))) Cy) (J (b3 3581 Q4) (J (b5 (O (H (I (G b6)))) Aw) (J (b5 (N (H (I (G b6)))) Oi) (J dL a5)))))) (N (G w5))
lemma hX:c6 954433536 5:=c9 (a3 (O (E (I (G b6)))) (a8 s0))
lemma hY:c6 60144451584 5:=c9 (a3 (N (E (I (G b6)))) (a8 B3))
lemma Q7:c6 oj 8:=c9 (a3 (O (G (H (G b6)))) (a8 Q4))
lemma hZ:Y 3670912 du 4:=a3 (N (G (H (G b6)))) y4
lemma iA:Y 7454720 du 4:=a3 (O (I (H (G b6)))) y4
lemma iB:Y 477102080 du 4:=a3 (N (I (H (G b6)))) A9
lemma iC:Y 41439879206 dq 7:=a3 (O (H (H (G b6)))) U1
lemma iD:Y 47994552320 du 7:=a3 (N (H (H (G b6)))) iC
lemma Oj:c6 ts 6:=r4 (N (H (H j6))) (J s0 a5) (O (I w5))
def Fv:List F:=[⟨3968,yw,so,yx,sn,sp,xi,0,xi,0x84210800100000000210002100000⟩,⟨0x3e000,xm,sg,xn,sf,sh,wp,0,wp,0x84010842000020004000040008421⟩,⟨0xf80000,wq,rl,wr,rk,rm,uk,0,uk,0x80210842108001000010842108421⟩,⟨0x3e000000,sv,rb,sw,ra,rc,xh,0,xh,0x84210002008401080000800100401⟩,⟨0xf80000000,0xfffff00000000000000000fff00000000000,0xc03018070180c0380e3882040040800,0xfffff000000000000000001c700000000000,0xfffffc03018070180c03801c782040040800,0xc03018070180c038000082040040800,wt,0,wt,0x84200842108421084210000008420⟩,⟨0x82082080,sq,ri,sr,rh,rj,xj,0,xj,0x84210840100000000010002008400⟩,⟨0x104104100,tq,rp,tr,ro,rq,wn,0,wn,0x84010002008000084200842000000⟩,⟨0x410410400,xk,re,xl,rd,rf,tp,0,tp,0x4210840100420084200840108421⟩,⟨0x820820800,sx,sj,sy,si,sk,uh,0,uh,0x80200842008421000000000100421⟩]
set_option maxHeartbeats 0 in
lemma cA:Fv=j3 gf kq Ha du:=by decide +kernel
abbrev dV:=q7 gf kq lr fq ic
abbrev Ah:=n7 fq ic tf 12 [4032,fj] gf Fv
abbrev t6:=Ah.flatMap (fun s=>l7 gf fq ic 11 (true,s))
abbrev t5:=A3 gf kq lr fq ic 11
set_option maxHeartbeats 0 in
lemma aU:(t6.take 23).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aV:((t6.drop 23).take 27).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aW:((t6.drop 50).take 5).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aX:((t6.drop 55).take 6).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aY:((t6.drop 61).take 1).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aZ:((t6.drop 62).take 4).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bA:((t6.drop 66).take 3).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bB:((t6.drop 69).take 3).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:((t6.drop 72).take 5).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bD:((t6.drop 77).take 1).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aE:((t6.drop 78).take 1).all (t5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aG:(t6.drop 79).all (t5)=true:=by decide +kernel
lemma cF:t6.all (t5)=true:=o3 aU (g0 aV (g0 aW (g0 aX (g0 aY (g0 aZ (g0 bA (g0 bB (g0 bC (g0 bD (g0 aE aG))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:Ah.all (dV 12)=true:=B5 gf kq lr fq ic 9 Ah (by decide +kernel) cF
lemma iE:V gf du 12 [4032,fj]:=Dp cA (c5 (N (I (G c4))) (E (G (I e9)))) (J (b3 3583 hX) (J (b3 3583 hY) (J (b3 3583 Q7) (J (b3 3583 xN) (J (b3 3583 Ny) (J hZ (J iA (J iB (J Ss (J Su (J xA (J Sv (J xB (J xD (J Sx (J Sz (J Ta (J iD (J Tb (J Cy (J Oe (J Aq (J (b3 3583 Q4) (J Aw a5)))))))))))))))))))))))) eM
lemma iH:V gf du 12 [fj]:=d4 4032 (O (E (H (G b6)))) hW (d0 (N (E (H (G b6)))) iE)
lemma iI:V gf du 12 []:=d4 fj (O (G (E (G b6)))) hE (d0 (N (G (E (G b6)))) iH)
lemma J5:Y gf du 12:=k4 iI
lemma Q8:Y gf ea 12:=a3 (O (I (E (G b6)))) J5
lemma iJ:V b4 (B 2015) 14 (B 2015):=i1 h7 i2 (N (I (E (G b6)))) (b5 (O (H (E (G b6)))) Q8)
lemma iK:Y ly dz 6:=a3 (N (H (E (G b6)))) U0
lemma iM:Y kz dz 6:=a3 (O (E (E (G b6)))) U0
lemma iN:Y kl em 7:=e8 (O (E (H j6))) (J (b5 (N (E (E (G b6)))) Cq) (J (b5 (N (E (E (G b6)))) Ob) a5)) (O (N (I w5)))
lemma Q9:Y sd dr 4:=a3 (O (G (G (I b6)))) Ct
lemma E9:Y nt dr 4:=a3 (N (G (G (I b6)))) T9
lemma Bc:Y qs dq 4:=a3 (O (I (G (I b6)))) Q3
lemma C4:Y ld dq 4:=a3 (N (I (G (I b6)))) Q3
lemma Ok:Y qr dy 8:=e8 (N (E (H j6))) (J (b5 (N (H (G (H a4)))) Cr) (J (b5 (O (E (G (H a4)))) Q9) (J (b5 (O (E (G (H a4)))) E9) (J (b5 (N (H (G (H a4)))) Bc) (J (b5 (N (H (G (H a4)))) C4) a5))))) (N (N (I w5)))
lemma iO:Y 771754926 em 8:=a3 (O (H (G (I b6)))) Ok
lemma Ol:Y lx em 10:=e8 (O (G (E j6))) (J (b5 (N (E (E (G b6)))) Cq) (J (b5 (N (H (G (I b6)))) iK) (J (b5 (N (H (G (I b6)))) iM) (J iN (J iO a5))))) (O (H w5))
lemma iP:V b4 em 14 em:=i1 h7 i2 (O (E (G (I b6)))) Ol
lemma C5:Y ij dq 4:=a3 (N (E (G (I b6)))) C8
lemma w3:Y jt dr 4:=a3 (O (G (I (I b6)))) T9
lemma R0:Y kn dy 7:=e8 (N (G (E j6))) (J (b5 (N (H (G (H a4)))) C4) (J (b5 (N (H (G (H a4)))) C5) (J (b5 (O (E (G (H a4)))) w3) a5))) (O (N (H w5)))
lemma Bd:Y ll dq 6:=a3 (N (G (I (I b6)))) o9
lemma Be:Y yl dq 4:=a3 (O (I (I (I b6)))) E8
set_option maxHeartbeats 0 in
lemma eN:a6 gx ln qt gg gz 0x5294a5251 9 [] Hf dy=true:=by decide +kernel
lemma Bf:Y gx dy 9:=e8 (c5 (N (E (G c4))) (G (I (I e9)))) (J R0 (J (b5 (N (H (G (H a4)))) Bd) (J (b5 (O (E (G (H a4)))) B2) (J (b5 (N (H (G (H a4)))) C4) (J (b5 (N (H (G (H a4)))) C5) (J (b5 (N (H (G (H a4)))) Be) (J (b5 (O (E (G (H a4)))) w3) a5))))))) eN
lemma Om:Y km eh 9:=a3 (N (I (I (I b6)))) Bf
lemma iQ:Y km fa 9:=a3 (O (H (I (I b6)))) Om
lemma iR:V b4 fa 14 fa:=i1 h7 i2 (N (H (I (I b6)))) iQ
lemma Bg:Y qh ds 8:=a3 (O (E (I (I b6)))) Bb
lemma On:Y lf dw 6:=a3 (N (E (I (I b6)))) Q5
lemma Oo:Y nl dv 6:=a3 (O (G (H (I b6)))) L2
lemma Op:Y ks dw 6:=a3 (N (G (H (I b6)))) Oo
lemma Oq:Y yd dw 4:=a3 (O (I (H (I b6)))) Cp
lemma iS:Y ni dw 6:=a3 (N (I (H (I b6)))) y5
lemma Os:Y qy dw 9:=e8 (O (I (E j6))) (J On (J Ar (J Op (J Oq (J iS a5))))) (N (N (H w5)))
lemma Ot:Y xo ds 9:=a3 (O (H (H (I b6)))) Os
lemma iT:Y 60144225792 ds 6:=a3 (N (H (H (I b6)))) L2
lemma R1:Y iw ds 6:=a3 (O (E (H (I b6)))) Q5
lemma J6:Y je ds 6:=a3 (N (E (H (I b6)))) As
lemma iU:V gm ex 8 []:=c7 (c5 (O (E (G c4))) (I (I (I e9)))) (J (b5 (O (G (E (I b6)))) R1) (J (b5 (O (G (E (I b6)))) J6) a5)) (O (E w5))
lemma iV:Y md es 7:=a3 (N (G (E (I b6)))) J1
lemma iW:V gm es 8 [fc]:=c7 (c5 (O (E (G c4))) (H (I (I e9)))) (J iV a5) (O (N (E w5)))
lemma iX:V gm ej 8 [ff,fc]:=c7 (c5 (O (E (G c4))) (E (I (I e9)))) (J Od a5) (N (N (E w5)))
lemma iY:V gm ek 8 [fd,ff,fc]:=c7 (c5 (O (E (G c4))) (G (H (I e9)))) (J (b5 (O (H (I (I a4)))) R1) (J (b5 (O (H (I (I a4)))) J6) (J (b5 (N (H (I (I a4)))) Of) a5))) (O (G r3))
lemma iZ:V gm ds 8 [fd,fe,ff,fc]:=c7 (c5 (O (E (G c4))) (I (H (I e9)))) (J R1 (J J6 a5)) (O (N (G r3)))
lemma jA:V gm ds 8 [fd,ff,fc]:=d4 fe (N (I (H (I a4)))) iY (d0 (O (I (E (I b6)))) iZ)
lemma jB:V gm ds 8 [ff,fc]:=d4 fd (N (G (H (I a4)))) iX (d0 (N (I (E (I b6)))) jA)
lemma jC:V gm ds 8 [fc]:=d4 ff (O (H (E (I b6)))) iW (d0 (N (H (E (I b6)))) jB)
lemma jD:V gm ds 8 []:=d4 fc (O (E (E (I b6)))) iU (d0 (N (E (E (I b6)))) jC)
lemma F0:Y gm ds 8:=k4 jD
lemma jE:Y 61203287673 ds 8:=a3 (O (G (G (H b6)))) F0
set_option maxHeartbeats 0 in
lemma eO:a6 ke 10211296296 51963234897 fu gz 0x4a54a4652 11 [] Hm ds=true:=by decide +kernel
lemma C6:Y ke ds 11:=e8 (N (I (E j6))) (J Bg (J J4 (J Ot (J F7 (J iT (J Oi (J jE a5))))))) eO
lemma J7:Y mt ei 11:=a3 (N (G (G (H b6)))) C6
lemma jF:V b4 (B 2043) 14 (B 2043):=i1 h7 i2 (O (I (G (H b6)))) (b5 (N (I (G (H b6)))) J7)
lemma jG:V b4 ex 14 ex:=i1 h7 i2 (O (H (G (H b6)))) (b5 (O (G (E (I b6)))) C6)
lemma jH:V b4 eh 14 eh:=i1 h7 i2 (N (H (G (H b6)))) Om
lemma jI:V ft dt 10 []:=c7 (c5 (G (I c4)) (H (H (I e9)))) (J Ay a5) (N (N (G r3)))
lemma J8:c6 iw 5:=c9 (a3 (O (E (G (H b6)))) (a8 g7))
lemma J9:c6 lp 5:=c9 (a3 (N (E (G (H b6)))) (a8 J8))
lemma y0:c6 mf 5:=c9 (a3 (O (G (I (H b6)))) (a8 s0))
lemma jJ:c6 920128896 6:=c9 (a3 (N (G (I (H b6)))) (a8 Oj))
lemma Ou:c6 kd 5:=c9 (a3 (O (I (I (H b6)))) (a8 F8))
lemma K0:c6 je 5:=c9 (a3 (N (I (I (H b6)))) (a8 J8))
lemma A8:c6 nj 7:=c9 (a3 (O (H (I (H b6)))) (a8 v0))
lemma Ov:c6 tw 8:=r4 (O (H (E j6))) (J Ou (J K0 (J J9 (J A8 a5)))) (G (I r3))
lemma Ow:c6 xq 8:=c9 (a3 (N (H (I (H b6)))) (a8 Ov))
lemma Ox:Y ig dv 6:=a3 (O (E (I (H b6)))) y5
lemma R2:Y ou dr 4:=a3 (N (E (I (H b6)))) C9
lemma Oy:Y vh dr 4:=a3 (O (G (H (H b6)))) C9
lemma y3:Y 3250 dr 4:=a3 (N (G (H (H b6)))) x0
lemma K1:Y xe dr 6:=a3 (O (I (H (H b6)))) o9
lemma jK:Y yu dr 7:=a3 (N (I (H (H b6)))) Te
lemma Oz:Y ty dr 5:=e8 (N (H (E j6))) a5 (I (I r3))
lemma R3:Y os dq 5:=a3 (O (H (H (H b6)))) Oz
lemma F1:Y mb dq 5:=a3 (N (H (H (H b6)))) R3
lemma Bh:Y ol dq 7:=e8 (O (E (E j6))) (J R3 (J F1 a5)) (H (I r3))
lemma Bi:Y qg dq 7:=a3 (O (E (H (H b6)))) L1
lemma jL:V gw dy 9 []:=c7 (c5 (O (I (I c4))) (E (H (I e9)))) (J (b5 (O (E (G (H a4)))) B2) (J (b5 (O (E (G (H a4)))) F9) (J (b5 (O (E (G (H a4)))) y3) (J (b5 (O (E (G (H a4)))) K1) (J (b5 (N (H (G (H a4)))) Bh) (J (b5 (N (H (G (H a4)))) Bi) a5)))))) (E (I r3))
lemma Bk:Y qk eb 7:=a3 (N (E (H (H b6)))) Bj
lemma jM:V gw eb 9 [fe]:=c7 (c5 (O (I (I c4))) (G (E (I e9)))) (J Bk a5) (G (H r3))
set_option maxHeartbeats 0 in
lemma eP:a6 gw ob qm fo gb 0x254a5294 9 [fd,fe] Ht dr=true:=by decide +kernel
lemma jN:V gw dr 9 [fd,fe]:=c7 (c5 (O (I (I c4))) (I (E (I e9)))) (J R2 (J Oy (J B2 (J F9 (J y3 (J K1 a5)))))) eP
lemma jO:V gw dr 9 [fe]:=d4 fd (N (G (I (H a4)))) jM (d0 (O (G (E (H b6)))) jN)
lemma jP:V gw dr 9 []:=d4 fe (N (E (G (H a4)))) jL (d0 (N (G (E (H b6)))) jO)
lemma jQ:Y gw dr 9:=k4 jP
lemma Bl:Y fz dz 9:=a3 (O (I (E (H b6)))) jQ
lemma Pb:Y fz dv 9:=a3 (N (I (E (H b6)))) Bl
lemma jR:V ft dv 10 [fd]:=c7 (c5 (G (I c4)) (H (E (I e9)))) (J (b3 4087 J9) (J (b3 4087 y0) (J (b3 4087 Ow) (J Ox (J Pb a5))))) (I (H r3))
lemma Pc:c6 vt 5:=c9 (a3 (O (H (E (H b6)))) (a8 T3))
lemma F2:c6 lw 5:=c9 (a3 (N (H (E (H b6)))) (a8 g7))
lemma Bm:Y tz dq 4:=a3 (O (E (E (H b6)))) E8
lemma Pd:Y vc dq 7:=a3 (N (E (E (H b6)))) T8
lemma Bn:Y kd ds 6:=a3 (O (G (G (E b6)))) o9
lemma jS:V kf ek 9 []:=c7 (N (E (E j6))) (J (b5 (N (H (I (I a4)))) R3) (J (b5 (N (H (I (I a4)))) Bm) (J (b5 (N (H (I (I a4)))) F1) (J (b5 (N (H (I (I a4)))) Pd) (J (b5 (N (H (I (I a4)))) Bh) (J (b5 (O (H (I (I a4)))) Bn) a5)))))) (H (H r3))
set_option maxHeartbeats 0 in
lemma eQ:a6 kf ww ve fo jy 0x8c674a4e74 9 [4032] Hw dq=true:=by decide +kernel
lemma jT:V kf dq 9 [4032]:=c7 (O (G (G j7))) (J T7 (J (b3 3967 Pc) (J R3 (J Bm (J Bc (J F1 (J Pd (J Bh a5)))))))) eQ
lemma jU:V kf dq 9 []:=d4 4032 (N (G (G (E b6)))) jS (d0 (O (I (G (E b6)))) jT)
lemma Pe:Y kf dq 9:=k4 jU
lemma R4:Y fz dx 9:=a3 (N (I (G (E b6)))) Pe
lemma jV:V ft em 10 [fh,fd]:=c7 (c5 (G (I c4)) (E (E (I e9)))) (J (b5 (N (E (E (G b6)))) R4) a5) (E (H r3))
lemma Pf:Y jl ed 7:=e8 (N (G (G j7))) (J (b5 (O (H (G (E b6)))) E8) a5) (G (E r3))
lemma jW:Y ll ed 7:=a3 (N (H (G (E b6)))) Pf
lemma jX:Y xS ed 8:=e8 (O (I (G j7))) (J jW a5) (I (E r3))
lemma Pg:Y xQ ef 8:=a3 (O (E (G (E b6)))) jX
lemma jY:V ft ef 10 [fh,fd,fc]:=c7 (c5 (G (I c4)) (G (G (H e9)))) (J Pg a5) (H (E r3))
lemma R5:c6 rt 5:=c9 (a3 (N (E (G (E b6)))) (a8 s0))
lemma Ph:Y ml dz 7:=a3 (O (G (I (E b6)))) U1
lemma Bo:Y ug dw 4:=a3 (N (G (I (E b6)))) w7
lemma jZ:V ft ew 10 [fh,fd,fe,fc]:=c7 (c5 (G (I c4)) (I (G (H e9)))) (J (b5 (O (I (I (E b6)))) Bl) a5) (E (E r3))
lemma kA:V ft dz 10 [fh,fd,fe,ff,fc]:=c7 (c5 (G (I c4)) (H (G (H e9)))) (J (b3 4079 J9) (J (b3 4079 Ov) (J (b3 4079 jJ) (J Nu (J Bl a5))))) (O (G w6))
lemma kB:V ft dz 10 [fh,fd,fe,fc]:=d4 ff (N (I (I (E b6)))) jZ (d0 (O (H (I (E b6)))) kA)
lemma kC:V ft dz 10 [fh,fd,fc]:=d4 fe (N (H (I (E b6)))) jY (d0 (O (E (I (E b6)))) kB)
lemma kD:V ft dz 10 [fh,fd]:=d4 fc (N (E (I (E b6)))) jV (d0 (O (G (H (E b6)))) kC)
lemma Pi:Y lg ds 6:=a3 (N (G (H (E b6)))) o9
lemma kE:Y lp ds 6:=a3 (O (I (H (E b6)))) F7
lemma kF:V ft ds 10 [fh,fp,fd]:=c7 (c5 (G (I c4)) (E (G (H e9)))) (J F0 (J Pi (J Bn (J kE a5)))) (N (G w6))
lemma kG:V ft eh 10 [4032,fh,fp,fd]:=c7 (c5 (G (I c4)) (G (I (H e9)))) (J (b5 (N (I (H (E b6)))) R4) a5) (O (I w6))
lemma Pj:c6 xr 7:=c9 (a3 (O (H (H (E b6)))) (a8 v0))
lemma Pk:c6 qz 6:=c9 (a3 (N (H (H (E b6)))) (a8 Av))
lemma kH:V fz ds 8 []:=c7 (c5 (N (I (I c4))) (I (I (H e9)))) (J J6 (J R1 a5)) (O (N (I w6)))
lemma kI:V fz dz 8 [4032]:=c7 (c5 (N (I (I c4))) (H (I (H e9)))) (J Ph a5) (N (N (I w6)))
lemma kJ:c6 637692326 6:=c9 (a3 (O (E (H (E b6)))) (a8 Ns))
lemma Bp:c6 ml 6:=c9 (a3 (N (E (H (E b6)))) (a8 kJ))
lemma kK:V fz dr 8 [4032,fp]:=c7 (c5 (N (I (I c4))) (E (I (H e9)))) (J w3 (J Q9 (J E9 (J (b3 4094 Pk) (J (b3 4094 Bp) a5))))) (O (H w6))
lemma kL:V fz dx 8 [63,4032,fp]:=c7 (c5 (N (I (I c4))) (G (H (H e9)))) a5 (O (N (H w6)))
lemma kM:Y qz dv 7:=a3 (O (G (E (E b6)))) U1
lemma kN:V fz dv 8 [63,4032,fp,fc]:=c7 (c5 (N (I (I c4))) (I (H (H e9)))) (J kM a5) (N (N (H w6)))
lemma R6:c6 mm 5:=c9 (a3 (N (G (E (E b6)))) (a8 B0))
lemma Pl:c6 ue 4:=r4 (N (I (G j7))) a5 (O (E w6))
lemma kO:c6 749912064 4:=c9 (a3 (O (I (E (E b6)))) (a8 Pl))
lemma Pm:c6 xR 4:=c9 (a3 (N (I (E (E b6)))) (a8 kO))
lemma kP:V fz U 8 [63,4032,fh,fp,fc]:=c7 (c5 (N (I (I c4))) (H (H (H e9)))) (J (a8 K0) (J (a8 J8) (J (a8 R6) (J (a8 Pm) a5)))) (O (N (E w6)))
lemma kQ:V fz U 8 [63,4032,fp,fc]:=d4 fh (O (H (E (E b6)))) kN (d0 (N (H (E (E b6)))) kP)
lemma kR:V fz U 8 [63,4032,fp]:=d4 fc (O (E (E (E b6)))) kL (d0 (N (E (E (E b6)))) kQ)
lemma kS:V fz U 8 [4032,fp]:=d4 63 (O (G (G (G b7)))) kK (d0 (N (G (G (G b7)))) kR)
lemma kT:V fz U 8 [4032]:=d4 fp (N (H (E (H a4)))) kI (d0 (O (I (G (G b7)))) kS)
lemma kU:V fz U 8 []:=d4 4032 (N (I (G (G b7)))) kH (d0 (O (I (G (E b6)))) kT)
lemma K2:c6 fz 8:=c9 (k4 kU)
lemma kV:Y 14421495 dr 8:=a3 (O (H (G (G b7)))) Nv
lemma Pn:Y jn dw 6:=a3 (N (H (G (G b7)))) y5
lemma kW:V ft eo 10 [4032,fh,fp,fd,fc]:=c7 (c5 (G (I c4)) (E (H (H e9)))) (J (b3 3838 K2) (J (b3 3838 R5) (J (b5 (O (E (G (G b7)))) Q9) (J (b5 (O (E (G (G b7)))) E9) (J (b5 (O (E (G (G b7)))) kV) (J (b5 (N (E (G (G b7)))) Pn) a5)))))) (N (N (E w6)))
lemma kX:Y mm dq 6:=a3 (O (G (I (G b7)))) Cr
lemma dI:Y 234881920 dq 4:=a3 (N (G (I (G b7)))) w7
lemma Ft:Y yi dq 4:=a3 (O (I (I (G b7)))) dI
lemma kY:V ft dy 10 [4032,fh,fp,fd,ff,fc]:=c7 (c5 (G (I c4)) (G (E (H e9)))) (J (b3 3966 s1) (J (b3 3966 J0) (J (b5 (O (E (G (H a4)))) y3) (J (b5 (N (H (G (H a4)))) Bd) (J (b5 (N (H (G (H a4)))) kX) (J (b5 (N (H (G (H a4)))) Ft) a5)))))) (G (G q0))
lemma Po:Y xY dr 6:=a3 (N (I (I (G b7)))) Nw
set_option maxHeartbeats 0 in
lemma eR:a6 ft iq ix fl jp 0x4eb5ad251a5292 10 [4032,fh,fp,fd,fe,ff,fc] Io dr=true:=by decide +kernel
lemma kZ:V ft dr 10 [4032,fh,fp,fd,fe,ff,fc]:=c7 (c5 (G (I c4)) (I (E (H e9)))) (J (b3 4094 Pj) (J (b3 4094 y0) (J (b3 4094 s1) (J (b3 4094 J0) (J (b3 4094 K2) (J (b3 4094 A8) (J (b3 4094 R5) (J E9 (J y3 (J w3 (J Po a5))))))))))) eR
lemma lA:V ft dr 10 [4032,fh,fp,fd,ff,fc]:=d4 fe (N (E (G (H a4)))) kY (d0 (O (H (I (G b7)))) kZ)
lemma lB:V ft dr 10 [4032,fh,fp,fd,fc]:=d4 ff (N (H (I (G b7)))) kW (d0 (O (E (I (G b7)))) lA)
lemma lC:V ft dr 10 [4032,fh,fp,fd]:=d4 fc (N (E (I (G b7)))) kG (d0 (O (G (H (G b7)))) lB)
lemma lD:V ft dq 10 [63,4032,fh,fp,fd]:=c7 (c5 (G (I c4)) (H (E (H e9)))) (J Ba a5) (I (G q0))
lemma lE:V ft dx 10 [63,4032,fh,fp,fd,fe]:=c7 (c5 (G (I c4)) (E (E (H e9)))) (J R4 a5) (H (G q0))
set_option maxHeartbeats 0 in
lemma eS:a6 ft iq ix fl gb 0x275a4674 10 [63,4032,fh,fp,fd,fe,fc] Ir dw=true:=by decide +kernel
lemma lF:V ft dw 10 [63,4032,fh,fp,fd,fe,fc]:=c7 (c5 (G (I c4)) (G (G (E e9)))) (J (b3 3839 J8) (J (b3 3839 Bp) (J (b3 3839 K2) (J (b3 3839 R5) (J Bo (J Pn a5)))))) eS
lemma Bq:c6 lg 5:=c9 (a3 (N (G (H (G b7)))) (a8 F8))
abbrev dP:=j3 ft iq Is U
abbrev dW:=q7 ft iq ix fl gc
abbrev Ai:=n7 fl gc 0x8d2b28ce74a5292 10 [63,4032,fh,fp,fd,fe,ff,fc] ft dP
abbrev I6:=Ai.flatMap (fun s=>l7 ft fl gc 9 (true,s))
abbrev I2:=A3 ft iq ix fl gc 9
set_option maxHeartbeats 0 in
lemma bE:(I6.take 34).all (I2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bF:((I6.drop 34).take 16).all (I2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bG:((I6.drop 50).take 17).all (I2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bH:(I6.drop 67).all (I2)=true:=by decide +kernel
lemma cG:I6.all (I2)=true:=o3 bE (g0 bF (g0 bG bH))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:Ai.all (dW 10)=true:=B5 ft iq ix fl gc 7 Ai (by decide +kernel) cG
lemma lG:V ft U 10 [63,4032,fh,fp,fd,fe,ff,fc]:=c7 (c5 (G (I c4)) (I (G (E e9)))) (J (a8 Pj) (J (a8 K0) (J (a8 J9) (J (a8 y0) (J (a8 J0) (J (a8 Pk) (J (a8 Bp) (J (a8 K2) (J (a8 A8) (J (a8 Pm) (J (a8 R5) (J (a8 Ow) a5)))))))))))) eT
lemma lH:V ft U 10 [63,4032,fh,fp,fd,fe,fc]:=d4 ff (N (I (G (E a4)))) lF (d0 (O (I (H (G b7)))) lG)
lemma lI:V ft U 10 [63,4032,fh,fp,fd,fe]:=d4 fc (O (E (E (E b6)))) lE (d0 (N (I (H (G b7)))) lH)
lemma lJ:V ft U 10 [63,4032,fh,fp,fd]:=d4 fe (N (E (E (H a4)))) lD (d0 (O (H (H (G b7)))) lI)
lemma lK:V ft U 10 [4032,fh,fp,fd]:=d4 63 (O (G (G (G b7)))) lC (d0 (N (H (H (G b7)))) lJ)
lemma lL:V ft U 10 [fh,fp,fd]:=d4 4032 (N (I (G (G b7)))) kF (d0 (O (E (H (G b7)))) lK)
lemma lM:V ft U 10 [fh,fd]:=d4 fp (N (H (E (H a4)))) kD (d0 (N (E (H (G b7)))) lL)
lemma lN:V ft U 10 [fd]:=d4 fh (O (H (E (E b6)))) jR (d0 (O (G (E (G b7)))) lM)
lemma lO:V ft U 10 []:=d4 fd (N (G (E (G b7)))) jI (d0 (O (I (I (H a4)))) lN)
lemma C7:c6 ft 10:=c9 (k4 lO)
lemma Pp:c6 ux 10:=c9 (a3 (O (I (E (G b7)))) (a8 C7))
lemma Br:c6 kn 5:=r4 (O (H (G j7))) a5 (E (G q0))
lemma Pq:c6 wv 4:=c9 (a3 (N (I (E (G b7)))) (a8 Pl))
lemma Pr:c6 jw 6:=r4 (N (H (G j7))) (J Br (J Pq a5)) (G (I q0))
lemma Ps:c6 vv 6:=c9 (a3 (O (H (E (G b7)))) (a8 Pr))
lemma Bs:c6 xf 5:=c9 (a3 (N (H (E (G b7)))) (a8 B3))
lemma R7:c6 nn 5:=c9 (a3 (O (E (E (G b7)))) (a8 s1))
lemma Bt:c6 qi 5:=c9 (a3 (N (E (E (G b7)))) (a8 B3))
lemma R8:c6 oz 5:=c9 (a3 (O (G (G (I b7)))) (a8 B3))
lemma R9:c6 nl 5:=c9 (a3 (N (G (G (I b7)))) (a8 g7))
lemma Bu:c6 qv 7:=c9 (a3 (O (I (G (I b7)))) (a8 L3))
lemma K3:c6 ng 7:=c9 (a3 (N (I (G (I b7)))) (a8 Bu))
lemma S0:c6 td 7:=c9 (a3 (O (H (G (I b7)))) (a8 L3))
lemma lP:c6 gw 8:=c9 (a3 (N (H (G (I b7)))) (a8 K2))
lemma Bv:Y jw dy 8:=e8 (O (E (G j7))) (J R0 a5) (I (I q0))
lemma lQ:Y ju eh 8:=a3 (O (E (G (I b7)))) Bv
lemma lR:V fm eh 9 []:=c7 (c5 (H (I c4)) (H (G (E e9)))) (J lQ a5) (H (I q0))
lemma Pt:Y nh dw 8:=a3 (N (E (G (I b7)))) F0
lemma lS:Y pl dw 8:=a3 (O (G (I (I b7)))) Pt
lemma Pu:Y la dw 9:=e8 (N (E (G j7))) (J lS a5) (E (I q0))
lemma Pv:Y fm ec 9:=a3 (N (G (I (I b7)))) Pu
lemma lT:V fm ey 9 [fc]:=x9 [fc] (b5 (O (I (I (I b7)))) Pv)
lemma lU:Y ju en 8:=a3 (N (I (I (I b7)))) Bv
lemma lV:V fm en 9 []:=c7 (c5 (H (I c4)) (E (G (E e9)))) (J lU a5) (G (H q0))
lemma lW:Y ju er 8:=a3 (O (H (I (I b7)))) Bv
lemma lX:V fm er 9 [fh]:=c7 (c5 (H (I c4)) (G (I (E e9)))) (J lW a5) (I (H q0))
lemma lY:V fm ej 9 [fh,fj]:=c7 (c5 (H (I c4)) (I (I (E e9)))) (J (b5 (N (E (I (I a4)))) J4) a5) (H (H q0))
lemma lZ:V fm eb 9 [4032,fh,fj]:=c7 (c5 (H (I c4)) (H (I (E e9)))) (J Bk a5) (E (H q0))
lemma mA:V fm dt 9 [63,4032,fh,fj]:=c7 (c5 (H (I c4)) (E (I (E e9)))) (J y5 (J T2 (J C8 (J (b3 4031 y0) a5)))) (G (E q0))
lemma mB:V fm dt 9 [4032,fh,fj]:=d4 63 (N (G (E (E a4)))) lZ (d0 (N (H (I (I b7)))) mA)
lemma mC:V fm dt 9 [fh,fj]:=d4 4032 (N (E (H (E a4)))) lY (d0 (O (E (I (I b7)))) mB)
lemma mD:V fm dt 9 [fh]:=d4 fj (N (E (I (I b7)))) lX (d0 (O (G (H (I b7)))) mC)
lemma mE:V fm dt 9 []:=d4 fh (N (G (H (I b7)))) lV (d0 (O (I (H (I b7)))) mD)
lemma Bw:Y fm dt 9:=k4 mE
lemma mF:V fm eb 9 [fg,fc]:=x9 [fg,fc] (b5 (N (I (H (E a4)))) Bw)
lemma Bx:c6 ju 6:=c9 (a3 (N (I (H (I b7)))) (a8 Pr))
lemma mG:V fm dy 9 [fd,fg,fc]:=c7 (c5 (H (I c4)) (G (H (E e9)))) (J Bf a5) (I (E q0))
set_option maxHeartbeats 0 in
lemma eU:a6 fm ip im fv gb 0x2538d294 9 [fd,fe,fg,fc] Je dr=true:=by decide +kernel
lemma mH:V fm dr 9 [fd,fe,fg,fc]:=c7 (c5 (H (I c4)) (I (H (E e9)))) (J B2 (J w3 (J y3 (J (b3 4094 A8) (J (b3 4094 y0) (J (b3 4094 Bx) a5)))))) eU
lemma mI:V fm dr 9 [fd,fg,fc]:=d4 fe (N (E (G (H a4)))) mG (d0 (O (H (H (I b7)))) mH)
lemma mJ:V fm dr 9 [fg,fc]:=d4 fd (N (G (I (H a4)))) mF (d0 (N (H (H (I b7)))) mI)
lemma mK:V fm dr 9 [fc]:=d4 fg (O (E (H (I b7)))) lT (d0 (N (E (H (I b7)))) mJ)
lemma mL:V fm dr 9 []:=d4 fc (N (E (I (G b7)))) lR (d0 (N (E (E (I b6)))) mK)
lemma mM:Y fm dr 9:=k4 mL
lemma mN:Y fm ea 9:=a3 (O (G (E (I b7)))) mM
lemma mO:V fm ea 9 []:=x9 [] mN
lemma Pw:Y jv dv 7:=a3 (N (G (E (I b7)))) L1
lemma By:Y gx dv 8:=e8 (c5 (N (E (G c4))) (H (H (E e9)))) (J T9 (J Da (J U0 a5))) (H (E q0))
lemma mP:Y fm dv 9:=e8 (c5 (H (I c4)) (E (H (E e9)))) (J L2 (J Ox (J Pw (J By a5)))) (E (E q0))
lemma mQ:V fm dv 9 [fj]:=x9 [fj] mP
lemma Px:c6 ji 5:=c9 (a3 (O (I (E (I b7)))) (a8 B0))
lemma Py:Y kp ds 6:=a3 (N (I (E (I b7)))) T2
lemma mR:Y fm ds 9:=e8 (c5 (H (I c4)) (G (E (E e9)))) (J Py (J Pi (J J4 a5))) (G (G q1))
lemma mS:V fm ds 9 [fh,fj]:=x9 [fh,fj] mR
lemma mT:Y fm dx 9:=a3 (O (H (E (I b7)))) Bw
lemma mU:V fm dx 9 [4032,fh,fj]:=x9 [4032,fh,fj] mT
lemma mV:V fm ec 9 [4032,fh,fj,fc]:=x9 [4032,fh,fj,fc] Pv
lemma Pz:Y wy dq 4:=a3 (N (H (E (I b7)))) C8
lemma Qa:Y ji dq 6:=a3 (O (E (E (I b7)))) T2
lemma mW:V gx dy 8 []:=c7 (c5 (N (E (G c4))) (I (E (E e9)))) (J R0 a5) (I (G q1))
lemma mX:V gx dq 8 [63]:=c7 (c5 (N (E (G c4))) (H (E (E e9)))) (J C4 (J Pz (J C5 (J Be (J Qa (J Bd a5)))))) (H (G q1))
lemma mY:V gx dq 8 []:=d4 63 (N (E (E (I b7)))) mW (d0 (O (I (E (E a4)))) mX)
lemma S1:Y gx dq 8:=k4 mY
lemma mZ:Y fm dq 9:=e8 (c5 (H (I c4)) (E (E (E e9)))) (J S1 a5) (E (G q1))
lemma nA:V fm dq 9 [4032,fh,fj,fg,fc]:=x9 [4032,fh,fj,fg,fc] mZ
lemma nB:V fm dt 9 [4032,fh,fj,fe,fg,fc]:=x9 [4032,fh,fj,fe,fg,fc] Bw
lemma Qb:c6 wi 4:=c9 (a3 (O (G (G (H b7)))) (a8 Pq))
lemma nC:c6 54774205632 7:=c9 (a3 (N (G (G (H b7)))) (a8 v0))
set_option maxHeartbeats 0 in
lemma eV:a6 fm ip im fv gb 0x294a4a71 9 [4032,fh,fj,fd,fe,fg,fc] Jl dr=true:=by decide +kernel
lemma nD:V fm dr 9 [4032,fh,fj,fd,fe,fg,fc]:=c7 (c5 (H (I c4)) (G (G (G f0)))) (J (b3 4094 A8) (J (b3 4094 y0) (J (b3 4094 Bx) (J B2 (J y3 (J w3 a5)))))) eV
abbrev dQ:=j3 fm ip Jm U
abbrev dX:=q7 fm ip im fv gy
abbrev Aj:=n7 fv gy 0x128ce939ce71 9 [63,4032,fh,fj,fd,fe,fg,fc] fm dQ
abbrev Ad:=Aj.flatMap (fun s=>l7 fm fv gy 8 (true,s))
abbrev Z7:=A3 fm ip im fv gy 8
set_option maxHeartbeats 0 in
lemma bI:(Ad.take 38).all (Z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bJ:(Ad.drop 38).all (Z7)=true:=by decide +kernel
lemma cH:Ad.all (Z7)=true:=o3 bI bJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:Aj.all (dX 9)=true:=B5 fm ip im fv gy 6 Aj (by decide +kernel) cH
lemma nE:V fm U 9 [63,4032,fh,fj,fd,fe,fg,fc]:=c7 (c5 (H (I c4)) (I (G (G f0)))) (J (a8 A8) (J (a8 Px) (J (a8 Br) (J (a8 s1) (J (a8 y0) (J (a8 Qb) (J (a8 g7) (J (a8 nC) (J (a8 Bx) a5))))))))) eW
lemma nF:V fm U 9 [4032,fh,fj,fd,fe,fg,fc]:=d4 63 (O (G (G (G b7)))) nD (d0 (O (I (G (H b7)))) nE)
lemma nG:V fm U 9 [4032,fh,fj,fe,fg,fc]:=d4 fd (N (G (E (G b7)))) nB (d0 (N (I (G (H b7)))) nF)
lemma nH:V fm U 9 [4032,fh,fj,fg,fc]:=d4 fe (N (E (E (H a4)))) nA (d0 (O (H (G (H b7)))) nG)
lemma nI:V fm U 9 [4032,fh,fj,fc]:=d4 fg (N (I (E (H a4)))) mV (d0 (N (H (G (H b7)))) nH)
lemma nJ:V fm U 9 [4032,fh,fj]:=d4 fc (O (E (E (E b6)))) mU (d0 (O (E (G (H b7)))) nI)
lemma nK:V fm U 9 [fh,fj]:=d4 4032 (N (I (G (G b7)))) mS (d0 (O (E (I (I b7)))) nJ)
lemma nL:V fm U 9 [fj]:=d4 fh (O (H (E (E b6)))) mQ (d0 (N (E (G (H b7)))) nK)
lemma nM:V fm U 9 []:=d4 fj (O (G (I (H b7)))) mO (d0 (N (G (E (G b6)))) nL)
lemma S2:c6 fm 9:=c9 (k4 nM)
lemma Qc:c6 gr 8:=r4 (c5 (G (G c4)) (H (G (G f0)))) (J L3 (J v0 (J Cz (J R7 (J T5 a5))))) (G (I q1))
lemma nN:c6 906194358 8:=c9 (a3 (N (G (I (H b7)))) (a8 Qc))
lemma Bz:c6 iz 8:=c9 (a3 (O (I (I (H b7)))) (a8 nN))
lemma Ca:c6 qf 8:=c9 (a3 (N (I (I (H b7)))) (a8 Bz))
lemma nO:c6 13581555 8:=c9 (a3 (O (H (I (H b7)))) (a8 Qc))
lemma S3:c6 te 5:=c9 (a3 (N (H (I (H b7)))) (a8 s0))
lemma Qd:Y 13578291 ec 8:=a3 (O (E (I (H b7)))) J4
lemma nP:V kg ec 10 []:=c7 (O (G (I j7))) (J (b3 3071 S2) (J Qd a5)) (I (I q1))
set_option maxHeartbeats 0 in
lemma eX:a6 kg wx vf fu gc 0x8c61194a94a5293 10 [fg] Jp U=true:=by decide +kernel
lemma nQ:V kg U 10 [fg]:=c7 (N (G (I j7))) (J (a8 Ps) (J (a8 Bs) (J (a8 R7) (J (a8 Bt) (J (a8 R8) (J (a8 R9) (J (a8 K3) (J (a8 S0) (J (a8 lP) (J (a8 S2) (J (a8 Ca) (J (a8 nO) a5)))))))))))) eX
lemma nR:V kg U 10 []:=d4 fg (N (I (E (H a4)))) nP (d0 (O (E (H (I a4)))) nQ)
lemma Qe:c6 kg 10:=c9 (k4 nR)
lemma nS:Y km dx 8:=a3 (N (E (I (H b7)))) S1
lemma Qf:Y xt dx 7:=a3 (O (G (H (H b7)))) L1
lemma nT:c6 23991420288 5:=c9 (a3 (N (G (H (H b7)))) (a8 Db))
lemma nU:Y 23991418880 dq 4:=a3 (O (I (H (H b7)))) w7
lemma nV:Y vo dq 7:=e8 (O (I (I j7))) (J J3 (J J2 a5)) (H (I q1))
lemma nW:V iy ed 9 []:=c7 (c5 (O (E (I c4))) (E (G (G f0)))) (J (b5 (O (H (G (E b6)))) J3) (J (b5 (O (H (G (E b6)))) J2) (J (b5 (N (I (H (H b7)))) L2) a5))) (E (I q1))
set_option maxHeartbeats 0 in
lemma eY:a6 iy wz vb fy gj yk 9 [fh] Js ek=true:=by decide +kernel
lemma nX:V iy ek 9 [fh]:=c7 (c5 (O (E (I c4))) (G (I (G f0)))) (J (b5 (N (H (I (I a4)))) J3) (J (b3 3965 F2) (J (b3 3965 g7) (J (b3 3965 nT) (J (b5 (N (H (I (I a4)))) nV) a5))))) eY
set_option maxHeartbeats 0 in
lemma eZ:a6 iy wz vb fy gb 0x254a5292 9 [4032,fh] Jt dq=true:=by decide +kernel
lemma nY:V iy dq 9 [4032,fh]:=c7 (c5 (O (E (I c4))) (I (I (G f0)))) (J J3 (J T7 (J Sw (J w7 (J nU (J J2 a5)))))) eZ
lemma nZ:V iy dq 9 [fh]:=d4 4032 (N (G (G (E b6)))) nX (d0 (O (H (H (H b7)))) nY)
lemma oA:V iy dq 9 []:=d4 fh (N (H (H (H b7)))) nW (d0 (O (I (H (I b7)))) nZ)
lemma oB:Y iy dq 9:=k4 oA
lemma Cb:Y tv dx 9:=a3 (O (E (H (H b7)))) oB
lemma Cc:Y yr dq 4:=a3 (N (E (H (H b7)))) w7
lemma S4:Y jx dq 7:=e8 (N (I (I j7))) (J F1 a5) (G (H q1))
lemma oC:V it ed 9 []:=c7 (c5 (N (E (I c4))) (H (I (G f0)))) (J Pf a5) (I (H q1))
lemma Cg:c6 pc 6:=r4 (O (H (I j7))) (J B0 a5) (H (H q1))
lemma oD:V it dy 9 [fh]:=c7 (c5 (N (E (I c4))) (E (I (G f0)))) (J (b5 (N (H (G (H a4)))) C5) (J (b5 (N (H (G (H a4)))) Cc) (J (b5 (N (H (G (H a4)))) F1) (J (b5 (N (H (G (H a4)))) S4) (J I9 a5))))) (E (H q1))
set_option maxHeartbeats 0 in
lemma fB:a6 it pd wj fo jy 0x8ce948ce94 9 [63,fh] Jx dq=true:=by decide +kernel
lemma oE:V it dq 9 [63,fh]:=c7 (c5 (N (E (I c4))) (G (H (G f0)))) (J Pz (J C5 (J (b3 3967 s1) (J (b3 3967 v0) (J Q3 (J E8 (J F1 (J S4 a5)))))))) fB
lemma oF:V it dq 9 [fh]:=d4 63 (N (E (E (I b7)))) oD (d0 (O (G (E (H b7)))) oE)
lemma oG:V it dq 9 []:=d4 fh (N (H (H (H b7)))) oC (d0 (O (I (H (I b7)))) oF)
lemma Qg:Y it dq 9:=k4 oG
lemma Cd:Y kh dx 9:=a3 (N (G (E (H b7)))) Qg
lemma oH:Y 49085153325 dx 9:=a3 (O (I (E (H b7)))) Cd
abbrev Fw:=j3 b4 gh Jy dx
abbrev dY:=q7 b4 gh gp fb gy
abbrev fZ:List h9:=[⟨0,Nat.sub 0x14a5296ad673 (f5 Fw),Fw⟩]
lemma fC:fZ.all (dY 14)=true:=by decide +kernel
lemma oI:V b4 dx 14 dx:=B4 (c5 (G (H c4)) (I (H (G f0)))) (J (b3 2047 Pp) (J (b3 2047 Qe) (J Q6 (J nS (J Qf (J Cb (J Cd (J oH (J R4 a5))))))))) fC
lemma oJ:V b4 (B 3039) 14 (B 3039):=i1 h7 i2 (N (I (E (H b7)))) (b5 (O (H (E (H b7)))) Q8)
lemma oK:Y 15267266560 dw 4:=a3 (N (H (E (H b7)))) Cq
lemma Ce:Y ny ds 9:=a3 (O (E (E (H b7)))) Oe
lemma oL:Y nf dw 9:=a3 (N (E (E (H b7)))) Ce
lemma Qh:Y nx dw 8:=a3 (O (G (G (E b7)))) Q6
lemma oM:Y 32715573120 dw 8:=a3 (N (G (G (E b7)))) Q6
lemma Qi:Y xx ec 4:=a3 (O (I (G (E b7)))) Ob
lemma Qj:Y xy ec 6:=a3 (N (I (G (E b7)))) As
lemma oN:Y 839065650 ec 6:=a3 (O (H (G (E b7)))) Q5
lemma fD:a6 ru 545587234 323629073 fy gv 0x84a54 9 [] Jz ec=true:=by decide +kernel
lemma Cf:Y ru ec 9:=e8 (N (H (I j7))) (J Qi (J Qj (J oN (J Qd a5)))) fD
lemma oO:Y 25081939415 dw 9:=a3 (N (H (G (E b7)))) Cf
set_option maxHeartbeats 0 in
lemma fE:a6 ma 11878270090 21927822165 fl jp 0x463294694a5ad6 11 [] Ka dw=true:=by decide +kernel
lemma K4:Y ma dw 11:=e8 (O (E (I j7))) (J Oq (J Bo (J oK (J Ar (J On (J Op (J oL (J Qh (J oM (J Os (J oO a5))))))))))) fE
lemma S5:Y pu ec 11:=a3 (O (E (G (E b7)))) K4
lemma oP:V b4 (B 3055) 14 (B 3055):=i1 h7 i2 (N (E (G (E b7)))) (b5 (O (G (I (E b7)))) S5)
lemma oQ:V b4 (B 3063) 14 (B 3063):=i1 h7 i2 (N (G (I (E b7)))) (b5 (O (I (I (E b7)))) S5)
lemma oR:V b4 (B 3067) 14 (B 3067):=i1 h7 i2 (N (I (I (E b7)))) (b5 (O (H (I (E b7)))) J7)
lemma oS:V b4 ev 14 ev:=i1 h7 i2 (N (H (I (E b7)))) (b5 (N (G (I (I a4)))) C6)
lemma oT:V b4 ey 14 ey:=i1 h7 i2 (O (E (I (E b7)))) (b5 (O (I (I (I b7)))) S5)
lemma oU:V b4 ec 14 ec:=i1 h7 i2 (N (E (I (E b7)))) S5
lemma oV:V b4 eu 14 eu:=i1 h7 i2 (O (G (H (E b7)))) (b5 (O (E (I (E a4)))) J5)
lemma S6:Y pa dz 11:=a3 (N (G (H (E b7)))) C6
lemma oW:V b4 (B 3567) 14 (B 3567):=i1 h7 i2 (O (I (H (E b7)))) (b5 (N (I (H (E b7)))) S6)
lemma oX:V b4 (B 3575) 14 (B 3575):=i1 h7 i2 (O (H (H (E b7)))) (b5 (N (H (H (E b7)))) J5)
lemma oY:V b4 (B 3579) 14 (B 3579):=i1 h7 i2 (O (E (H (E b7)))) (b5 (N (E (H (E b7)))) J7)
lemma oZ:V b4 ep 14 ep:=i1 h7 i2 (O (G (E (E b7)))) (b5 (N (H (I (G b6)))) C6)
lemma Qk:c6 uw 5:=c9 (a3 (N (G (E (E b7)))) (a8 B3))
lemma Ql:c6 qc 6:=r4 (N (E (I j7))) (J Qk a5) (G (E q1))
lemma Qm:c6 ur 7:=c9 (a3 (O (I (E (E b7)))) (a8 v0))
lemma K5:c6 my 6:=c9 (a3 (N (I (E (E b7)))) (a8 Cg))
lemma Qn:c6 qb 8:=r4 (O (G (H j7))) (J Ql (J Qm (J Qk (J Bq (J F8 (J K5 a5)))))) (I (E q1))
lemma Ch:c6 kh 8:=c9 (a3 (O (H (E (E b7)))) (a8 Qn))
lemma Qo:Y uc dr 10:=e8 (N (G (H j7))) (J Q0 a5) (H (E q1))
lemma Qp:Y qu dr 10:=e8 (O (I (H j7))) (J Q0 a5) (E (E q1))
lemma Qq:Y lg dx 6:=a3 (N (H (E (E b7)))) o9
lemma Qr:Y kd dx 6:=a3 (O (E (E (E b7)))) o9
lemma pA:V ie dx 8 []:=c7 (c5 (O (I (H c4))) (H (H (G f0)))) (J Qq (J Qr a5)) (G (G q2))
lemma pB:Y jx ds 7:=e8 (N (I (H j7))) (J T6 a5) (I (G q2))
lemma pC:Y kt dq 7:=a3 (N (E (E (E b7)))) pB
lemma pD:V ie dq 8 [fc]:=c7 (c5 (O (I (H c4))) (E (H (G f0)))) (J pC a5) (H (G q2))
lemma pE:c6 mj 5:=c9 (a3 (O (G (G (G b9)))) (a8 T3))
lemma pF:c6 766771245 6:=c9 (a3 (N (G (G (G b9)))) (a8 Ql))
lemma pG:c6 kt 6:=c9 (a3 (O (I (G (G b9)))) (a8 pF))
lemma S7:Y kt dr 7:=a3 (N (I (G (G b9)))) S4
lemma pH:V ie dr 8 [fe,fc]:=c7 (c5 (O (I (H c4))) (G (E (G f0)))) (J (b3 4094 s0) (J (b3 4094 Bq) (J (b3 4094 Q2) (J S7 a5)))) (E (G q2))
lemma pI:V ie U 8 [63,fe,fc]:=c7 (c5 (O (I (H c4))) (I (E (G f0)))) (J (a8 Ou) (J (a8 s0) (J (a8 pE) (J (a8 Bq) (J (a8 Ny) (J (a8 F8) (J (a8 Q2) a5))))))) (G (I q2))
lemma pJ:V ie U 8 [fe,fc]:=d4 63 (O (G (G (G b7)))) pH (d0 (O (H (G (G b9)))) pI)
lemma pK:V ie U 8 [fc]:=d4 fe (N (E (E (H a4)))) pD (d0 (N (H (G (G b9)))) pJ)
lemma pL:V ie U 8 []:=d4 fc (O (E (E (E b6)))) pA (d0 (N (E (E (I b6)))) pK)
lemma Qs:c6 ie 8:=c9 (k4 pL)
lemma Qt:Y tx dr 8:=e8 (O (H (H j7))) (J w3 (J B1 (J S7 a5))) (I (I q2))
lemma Qu:c6 ni 5:=c9 (a3 (O (E (G (G b9)))) (a8 L5))
lemma pM:V jk eb 10 []:=c7 (c5 (N (I (H c4))) (H (E (G f0)))) (J Nq a5) (H (I q2))
lemma pN:V jk eh 10 [fd]:=c7 (c5 (N (I (H c4))) (E (E (G f0)))) (J (b3 2046 A8) (J (b5 (N (E (G (G b9)))) w3) (J (b3 2046 s0) (J (b3 2046 y0) (J (b5 (N (E (G (G b9)))) Qt) (J (b5 (N (I (H (E b6)))) Qr) a5)))))) (E (I q2))
set_option maxHeartbeats 0 in
lemma fF:a6 jk xT xX fu jp 0x46b4a56b5ac652 10 [fd,fc] Ko dr=true:=by decide +kernel
lemma pO:V jk dr 10 [fd,fc]:=c7 (c5 (N (I (H c4))) (G (G (I f0)))) (J (b3 4094 A8) (J (b3 4094 v0) (J (b3 4094 Qs) (J w3 (J B1 (J y3 (J x0 (J Oz (J (b3 4094 y0) (J C9 (J Qt a5))))))))))) fF
lemma pP:V jk dr 10 [fd]:=d4 fc (N (E (I (G b7)))) pN (d0 (O (G (I (G b9)))) pO)
lemma pQ:V jk dr 10 []:=d4 fd (N (G (I (H a4)))) pM (d0 (O (I (I (H a4)))) pP)
lemma pR:Y jk dr 10:=k4 pQ
lemma Qv:Y vi dr 10:=a3 (N (G (I (G b9)))) pR
lemma pS:Y ii dx 9:=a3 (O (I (I (G b9)))) Cx
lemma pT:V fw dx 10 []:=c7 (c5 (H (H c4)) (I (G (I f0)))) (J pS (J Cd a5)) (G (H q2))
lemma Qw:c6 ye 5:=c9 (a3 (N (I (I (G b9)))) (a8 L5))
lemma pU:c6 238551054 5:=c9 (a3 (O (H (I (G b9)))) (a8 Qw))
lemma pV:Y kz du 6:=a3 (N (H (I (G b9)))) o9
lemma pW:Y ii du 9:=a3 (O (E (I (G b9)))) Aq
lemma Ci:c6 qo 7:=c9 (a3 (N (E (I (G b9)))) (a8 Bu))
lemma pX:V kk dr 8 []:=c7 (N (H (H j7))) (J S7 a5) (I (H q2))
lemma pY:V kk U 8 [63]:=c7 (O (E (H j7))) (J (a8 Ci) a5) (H (H q2))
lemma pZ:V kk U 8 []:=d4 63 (O (G (G (G b7)))) pX (d0 (O (I (E (E a4)))) pY)
lemma Qx:c6 kk 8:=c9 (k4 pZ)
lemma qA:V fw ee 10 [fc]:=c7 (c5 (H (H c4)) (H (G (I f0)))) (J (b5 (O (G (H (G b9)))) F6) (J (b5 (O (G (H (G b9)))) pV) (J (b3 3582 Qx) (J (b5 (N (G (H (G b9)))) G0) a5)))) (E (H q2))
lemma qB:V fw du 10 [63,fc]:=c7 (c5 (H (H c4)) (E (G (I f0)))) (J pW a5) (G (E q2))
lemma qC:V fw du 10 [fc]:=d4 63 (O (I (H (G b9)))) qA (d0 (N (I (H (G b9)))) qB)
lemma qD:Y li dw 8:=a3 (O (H (H (G b9)))) F0
lemma qE:V fw dw 10 [fs,fc]:=c7 (c5 (H (H c4)) (G (I (I f0)))) (J Pt (J qD a5)) (I (E q2))
lemma qF:Y 27917289088 ds 4:=a3 (N (H (H (G b9)))) x0
lemma Qy:Y qa ds 9:=e8 (N (E (H j7))) (J (b3 4093 F2) (J Bn (J Bb (J (b3 4093 T3) (J qF (J T6 a5)))))) (H (E q2))
lemma qG:Y 783813550 dq 9:=a3 (O (E (H (G b9)))) Qy
lemma Qz:Y iz ds 9:=e8 (O (G (E j7))) (J J6 (J Py (J (b3 4093 g7) (J (b3 4093 F2) (J Bg a5))))) (E (E q2))
lemma Ra:Y ii dq 9:=a3 (N (E (H (G b9)))) Qz
lemma qH:V fw dq 10 [ff,fs,fc]:=c7 (c5 (H (H c4)) (I (I (I f0)))) (J qG (J Ra a5)) (G (G q3))
lemma qI:Y ii ea 9:=a3 (O (G (E (G b9)))) Cx
lemma qJ:V fw ea 10 [fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (H (I (I f0)))) (J qI a5) (I (G q3))
lemma qK:V fw dv 10 [fj,fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (E (I (I f0)))) (J Ap a5) (H (G q3))
lemma Rb:Y nq ds 8:=a3 (N (G (E (G b9)))) F0
lemma qL:V fw ds 10 [fh,fj,fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (G (H (I f0)))) (J Rb a5) (E (G q3))
lemma qM:c6 kz 5:=c9 (a3 (O (I (E (G b9)))) (a8 R6))
lemma Rc:c6 wd 8:=c9 (a3 (N (I (E (G b9)))) (a8 Qs))
lemma qN:c6 62277267130 8:=c9 (a3 (O (H (E (G b9)))) (a8 Rc))
lemma qO:c6 lx 8:=c9 (a3 (N (H (E (G b9)))) (a8 qN))
lemma dH:Y 45801802410 dr 7:=a3 (O (E (E (G b9)))) S4
set_option maxHeartbeats 0 in
lemma fG:a6 fw iu jb fx gz 0x4a528ce94 10 [4032,fh,fj,fe,ff,fs,fc] Lb dr=true:=by decide +kernel
lemma qP:V fw dr 10 [4032,fh,fj,fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (I (H (I f0)))) (J (b3 4094 R6) (J (b3 4094 Q1) (J (b3 4094 K5) (J (b3 4094 Ch) (J G0 (J S7 (J dH a5))))))) fG
lemma qQ:Y ii dz 9:=a3 (N (E (E (G b9)))) Ra
lemma qR:V fw dz 10 [63,4032,fh,fj,fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (H (H (I f0)))) (J qQ a5) (G (I q3))
abbrev dR:=j3 fw iu Ld U
abbrev dZ:=q7 fw iu jb fx gy
abbrev Ak:=n7 fx gy 0x118d233a5272 10 [63,4032,fh,fp,fj,fe,ff,fs,fc] fw dR
abbrev Ae:=Ak.flatMap (fun s=>l7 fw fx gy 9 (true,s))
abbrev Z8:=A3 fw iu jb fx gy 9
set_option maxHeartbeats 0 in
lemma bK:(Ae.take 26).all (Z8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bM:(Ae.drop 26).all (Z8)=true:=by decide +kernel
lemma cI:Ae.all (Z8)=true:=o3 bK bM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:Ak.all (dZ 10)=true:=B5 fw iu jb fx gy 7 Ak (by decide +kernel) cI
lemma qS:V fw U 10 [63,4032,fh,fp,fj,fe,ff,fs,fc]:=c7 (c5 (H (H c4)) (E (H (I f0)))) (J (a8 Ci) (J (a8 pG) (J (a8 R6) (J (a8 pU) (J (a8 K5) (J (a8 Qx) (J (a8 qM) (J (a8 qO) (J (a8 Ch) a5))))))))) fH
lemma qT:V fw U 10 [63,4032,fh,fj,fe,ff,fs,fc]:=d4 fp (N (H (E (H a4)))) qR (d0 (O (G (G (I b9)))) qS)
lemma qU:V fw U 10 [4032,fh,fj,fe,ff,fs,fc]:=d4 63 (O (G (G (G b7)))) qP (d0 (N (G (G (I b9)))) qT)
lemma qV:V fw U 10 [fh,fj,fe,ff,fs,fc]:=d4 4032 (N (I (G (G b7)))) qL (d0 (O (I (G (I b9)))) qU)
lemma qW:V fw U 10 [fj,fe,ff,fs,fc]:=d4 fh (O (H (E (E b6)))) qK (d0 (N (I (G (I b9)))) qV)
lemma qX:V fw U 10 [fe,ff,fs,fc]:=d4 fj (O (G (I (H b7)))) qJ (d0 (O (H (G (I b9)))) qW)
lemma qY:V fw U 10 [ff,fs,fc]:=d4 fe (N (E (E (H a4)))) qH (d0 (N (H (G (I b9)))) qX)
lemma qZ:V fw U 10 [fs,fc]:=d4 ff (N (I (G (E a4)))) qE (d0 (O (E (G (I b9)))) qY)
lemma rA:V fw U 10 [fc]:=d4 fs (N (G (G (E a4)))) qC (d0 (N (E (G (I b9)))) qZ)
lemma rB:V fw U 10 []:=d4 fc (O (E (E (E b6)))) pT (d0 (N (E (E (I b6)))) rA)
lemma Rd:c6 fw 10:=c9 (k4 rB)
lemma Re:c6 uo 10:=c9 (a3 (O (G (I (I b9)))) (a8 Rd))
lemma rC:Y 7866270 dy 7:=e8 (N (G (E j7))) (J I9 a5) (I (I q3))
lemma Rf:Y po ee 7:=a3 (N (G (I (I b9)))) rC
lemma rD:Y nf ee 8:=e8 (O (I (E j7))) (J (b5 (N (G (H (G b9)))) C9) (J (b5 (O (G (H (G b9)))) A9) a5)) (H (I q3))
lemma rE:Y ny ee 8:=a3 (O (I (I (I b9)))) rD
lemma Rg:Y uu dr 7:=a3 (N (I (I (I b9)))) T8
lemma Cj:Y qq dr 4:=a3 (O (H (I (I b9)))) Q3
lemma rF:Y 44711280681 ee 6:=a3 (N (H (I (I b9)))) I9
lemma rG:Y 102425 du 4:=a3 (O (E (I (I b9)))) A9
lemma rH:Y mu ee 9:=e8 (N (I (E j7))) (J (b5 (N (G (H (G b9)))) Rg) (J (b5 (N (G (H (G b9)))) Cj) (J rF (J (b5 (O (G (H (G b9)))) rG) a5)))) (E (I q3))
abbrev Fx:=j3 b4 gh Lh ee
abbrev eA:=q7 b4 gh gp fb gc
abbrev gA:List h9:=[⟨0,Nat.sub 0xce696b4ef39ceb5 (f5 Fx),Fx⟩]
set_option maxHeartbeats 0 in
lemma fI:gA.all (eA 14)=true:=by decide +kernel
lemma rI:V b4 ee 14 ee:=B4 (c5 (G (H c4)) (G (E (I f0)))) (J (b3 3582 Qn) (J (b3 3582 Ch) (J (b5 (N (G (H (G b9)))) Qo) (J (b5 (N (G (H (G b9)))) Qp) (J (b5 (N (G (H (G b9)))) Qv) (J (b5 (N (G (H (G b9)))) o9) (J (b3 3582 Re) (J Rf (J (b5 (N (G (H (G b9)))) Rg) (J rH (J (b5 (N (G (H (G b9)))) Cj) (J (b5 (O (G (H (G b9)))) Fs) a5)))))))))))) fI
lemma rJ:V b4 du 14 du:=i1 h7 i2 (N (E (I (I b9)))) J5
lemma rK:V b4 (B 3807) 14 (B 3807):=i1 h7 i2 (O (G (H (I b9)))) (b5 (N (G (H (I b9)))) K4)
lemma rL:V b4 ew 14 ew:=i1 h7 i2 (O (I (H (I b9)))) (b5 (O (I (I (E b6)))) S6)
lemma S8:Y sc eg 7:=a3 (N (I (H (I b9)))) J1
lemma rM:Y 477216768 eg 7:=a3 (O (H (H (I b9)))) S8
lemma rN:Y 469876764 eg 7:=a3 (N (H (H (I b9)))) Oc
set_option maxHeartbeats 0 in
lemma fJ:a6 ub 69533704 424726549 iv kv yf 10 [] Li eg=true:=by decide +kernel
lemma Rh:Y ub eg 10:=e8 (O (H (E j7))) (J rM (J S8 (J rN a5))) fJ
lemma rO:Y ir ez 10:=a3 (O (E (H (I b9)))) Rh
lemma rP:V b4 ez 14 ez:=i1 h7 i2 (N (E (H (I b9)))) rO
lemma rQ:V b4 eg 14 eg:=i1 h7 i2 (O (G (E (I b9)))) Rh
lemma rR:V b4 es 14 es:=i1 h7 i2 (N (G (E (I b9)))) (b5 (O (I (E (I b9)))) K4)
lemma rS:V b4 eo 14 eo:=i1 h7 i2 (N (I (E (I b9)))) (b5 (N (E (G (G b7)))) K4)
lemma rT:V b4 dw 14 dw:=i1 h7 i2 (O (H (E (I b9)))) K4
lemma rU:V b4 et 14 et:=i1 h7 i2 (N (H (E (I b9)))) (b5 (O (E (E (I b9)))) Q8)
lemma rV:Y md ef 7:=a3 (N (E (E (I b9)))) S8
lemma Ri:Y ph ef 7:=a3 (O (G (G (H b9)))) J1
lemma Rj:Y fz ef 10:=e8 (c5 (N (I (I c4))) (I (E (I f0)))) (J rV (J Ri (J Pg (J (b5 (N (G (G (H b9)))) Bm) (J (b5 (O (I (G (H b9)))) Ph) a5))))) (G (H q3))
lemma rW:V b4 ef 14 ef:=i1 h7 i2 (N (I (G (H b9)))) Rj
lemma rX:Y fz ed 10:=a3 (O (H (G (H b9)))) Rj
lemma rY:V b4 ed 14 ed:=i1 h7 i2 (N (H (G (H b9)))) rX
lemma rZ:Y 63265546298 ei 11:=a3 (O (E (G (H b9)))) C6
lemma sA:V b4 el 14 el:=i1 h7 i2 (N (E (G (H b9)))) (b5 (O (G (I (H b9)))) rZ)
lemma sB:Y ie ek 10:=a3 (N (G (I (H b9)))) Ol
lemma sC:V b4 ek 14 ek:=i1 h7 i2 (O (I (I (H b9)))) sB
lemma sD:V b4 dy 14 dy:=i1 h7 i2 (N (I (I (H b9)))) Bf
lemma S9:c6 la 9:=c9 (a3 (O (H (I (H b9)))) (a8 S2))
lemma Rk:c6 xv 7:=c9 (a3 (N (H (I (H b9)))) (a8 S0))
lemma T0:c6 rr 5:=c9 (a3 (O (E (I (H b9)))) (a8 s0))
lemma Rl:c6 xw 5:=c9 (a3 (N (E (I (H b9)))) (a8 T3))
lemma Rm:c6 xu 5:=c9 (a3 (O (G (H (H b9)))) (a8 J8))
lemma sE:c6 yu 6:=c9 (a3 (N (G (H (H b9)))) (a8 T5))
lemma sF:c6 13048945 6:=c9 (a3 (O (I (H (H b9)))) (a8 Oj))
lemma K6:c6 nr 7:=r4 (N (H (E j7))) a5 (I (H q3))
lemma Rn:Y 4792338 dr 4:=a3 (N (I (H (H b9)))) C9
lemma Ro:Y yj dr 4:=a3 (O (H (H (H b9)))) Ct
lemma Rp:Y tu dr 8:=e8 (O (E (E j7))) (J E9 (J Rn (J (b3 4094 T0) (J Ro a5)))) (H (H q3))
lemma sG:V gi dr 9 []:=c7 (c5 (O (E (H c4))) (H (E (I f0)))) (J (b3 4094 S3) (J w3 (J Rp a5))) (E (H q3))
lemma sH:V gi dt 9 [63]:=c7 (c5 (O (E (H c4))) (E (E (I f0)))) (J (b3 4031 S3) (J (b3 4031 K6) (J y4 (J Nz (J Oa a5))))) (G (E q3))
lemma sI:V gi ec 9 [63,fd]:=c7 (c5 (O (E (H c4))) (G (G (H f0)))) (J Cf a5) (I (E q3))
lemma sJ:V gi dw 9 [63,fd,fg]:=c7 (c5 (O (E (H c4))) (I (G (H f0)))) (J (b3 3839 Rm) (J (b3 3839 K6) (J (b3 3839 T0) (J Bo a5)))) (H (E q3))
lemma sK:V gi ef 9 [63,fd,ff,fg]:=c7 (c5 (O (E (H c4))) (H (G (H f0)))) (J Ri a5) (E (E q3))
lemma sL:V gi dq 9 [63,fp,fd,ff,fg]:=c7 (c5 (O (E (H c4))) (E (G (H f0)))) (J (b3 3967 Bs) (J (b3 3967 K6) (J Cc a5))) (G (G q4))
lemma sM:V gi dq 9 [63,fd,ff,fg]:=d4 fp (N (H (H (H b9)))) sK (d0 (O (E (H (H b9)))) sL)
lemma sN:V gi dx 9 [63,fd,fe,ff,fg]:=c7 (c5 (O (E (H c4))) (G (I (H f0)))) (J Qf a5) (I (G q4))
set_option maxHeartbeats 0 in
lemma fK:a6 gi mo mr fr gv 0x9c673 9 [63,fd,fe,ff,fg,fc] Lt U=true:=by decide +kernel
lemma sO:V gi U 9 [63,fd,fe,ff,fg,fc]:=c7 (c5 (O (E (H c4))) (I (I (H f0)))) (J (a8 Rm) (J (a8 S3) (J (a8 K6) (J (a8 T0) a5)))) fK
lemma sP:V gi U 9 [63,fd,fe,ff,fg]:=d4 fc (O (E (E (E b6)))) sN (d0 (N (E (H (H b9)))) sO)
lemma sQ:V gi U 9 [63,fd,ff,fg]:=d4 fe (N (E (E (H a4)))) sM (d0 (O (G (E (H b9)))) sP)
lemma sR:V gi U 9 [63,fd,fg]:=d4 ff (N (I (G (E a4)))) sJ (d0 (N (G (E (H b9)))) sQ)
lemma sS:V gi U 9 [63,fd]:=d4 fg (N (I (E (H a4)))) sI (d0 (O (I (E (H b9)))) sR)
lemma sT:V gi U 9 [63]:=d4 fd (N (G (E (G b7)))) sH (d0 (N (I (E (H b9)))) sS)
lemma sU:V gi U 9 []:=d4 63 (O (G (G (G b7)))) sG (d0 (O (I (E (E a4)))) sT)
lemma Ck:c6 gi 9:=c9 (k4 sU)
lemma sV:V gn eg 11 []:=c7 (c5 (N (E (H c4))) (H (I (H f0)))) (J S8 a5) (H (G q4))
lemma sW:V gn dw 11 [jq]:=c7 (c5 (N (E (H c4))) (E (I (H f0)))) (J (b3 3839 C7) a5) (E (G q4))
lemma sX:V gn dw 11 []:=d4 jq (O (H (E (H b9)))) sV (d0 (N (H (E (H b9)))) sW)
lemma sY:V gn ec 11 [ff]:=c7 (c5 (N (E (H c4))) (G (H (H f0)))) (J (b3 3071 C7) (J Cf a5)) (G (I q4))
set_option maxHeartbeats 0 in
lemma fL:a6 gn nv nz fq gj 0x148c695 11 [ff,fg] Lx dt=true:=by decide +kernel
lemma sZ:V gn dt 11 [ff,fg]:=c7 (c5 (N (E (H c4))) (I (H (H f0)))) (J (b3 4031 S3) (J (b3 4031 sE) (J (b3 4031 Ck) (J Ay (J Cw a5))))) fL
lemma tA:V gn dx 11 [fd,ff,fg]:=c7 (c5 (N (E (H c4))) (H (H (H f0)))) (J (b3 2047 C7) (J Cb a5)) (I (I q4))
lemma tB:V gn dq 11 [fd,ff,fg,fc]:=c7 (c5 (N (E (H c4))) (E (H (H f0)))) (J (b3 3967 S0) (J (b3 3967 Rk) (J (b3 3967 R7) (J (b3 3967 Ck) (J (b3 3967 C7) (J Ba a5)))))) (H (I q4))
set_option maxHeartbeats 0 in
lemma fM:a6 gn nv nz fq gz 0x4e11a5673 11 [fd,fe,ff,fg,fc] Ma U=true:=by decide +kernel
lemma tC:V gn U 11 [fd,fe,ff,fg,fc]:=c7 (c5 (N (E (H c4))) (G (E (H f0)))) (J (a8 S0) (J (a8 Rk) (J (a8 Rl) (J (a8 sF) (J (a8 Ck) (J (a8 C7) (J (a8 K6) a5))))))) fM
lemma tD:V gn U 11 [fd,ff,fg,fc]:=d4 fe (N (E (E (H a4)))) tB (d0 (O (E (E (H b9)))) tC)
lemma tE:V gn U 11 [fd,ff,fg]:=d4 fc (O (E (E (E b6)))) tA (d0 (N (E (E (H b9)))) tD)
lemma tF:V gn U 11 [ff,fg]:=d4 fd (N (G (E (G b7)))) sZ (d0 (O (G (G (E b9)))) tE)
lemma tG:V gn U 11 [ff]:=d4 fg (N (I (E (H a4)))) sY (d0 (N (G (G (E b9)))) tF)
lemma tH:V gn U 11 []:=d4 ff (N (I (G (E a4)))) sX (d0 (O (H (G (E a4)))) tG)
lemma Rq:c6 gn 11:=c9 (k4 tH)
lemma Rr:c6 yc 8:=c9 (a3 (O (I (G (E b9)))) (a8 At))
lemma Rs:c6 wf 8:=c9 (a3 (N (I (G (E b9)))) (a8 At))
lemma Rt:c6 xW 8:=c9 (a3 (O (H (G (E b9)))) (a8 Rs))
lemma tI:V ib eb 10 []:=c7 (c5 (G (E c4)) (I (E (H f0)))) (J Ax a5) (E (I q4))
lemma tJ:V ib eo 10 [fd]:=c7 (c5 (G (E c4)) (H (E (H f0)))) (J (b5 (N (E (G (G b7)))) Qh) a5) (G (H q4))
lemma tK:V ib dy 10 [fd,ff]:=c7 (c5 (G (E c4)) (E (E (H f0)))) (J (b5 (O (E (G (H a4)))) B1) (J (b5 (O (E (G (H a4)))) x0) (J (b3 3966 s1) (J (b5 (N (H (G (H a4)))) Cv) (J I9 (J (b5 (N (H (G (H a4)))) Nt) (J (b5 (N (H (G (H a4)))) Ft) a5))))))) (I (H q4))
lemma tL:Y 255590415 du 7:=a3 (N (H (G (E b9)))) G0
lemma tM:V ib ee 10 [fd,fe,ff]:=c7 (c5 (G (E c4)) (G (G (E f0)))) (J (b3 3582 v0) (J (b5 (N (G (H (G b9)))) B1) (J (b5 (N (G (H (G b9)))) x0) (J (b3 3582 Rt) (J Rf (J (b5 (O (G (H (G b9)))) F6) (J rE (J (b5 (O (G (H (G b9)))) tL) a5)))))))) (H (H q4))
set_option maxHeartbeats 0 in
lemma fN:a6 ib tb ry fr jp 0x4693a5295ad632 10 [fd,fe,ff,fs] Mf dr=true:=by decide +kernel
lemma tN:V ib dr 10 [fd,fe,ff,fs]:=c7 (c5 (G (E c4)) (I (G (E f0)))) (J (b3 4094 v0) (J (b3 4094 Rr) (J B1 (J C9 (J x0 (J (b3 4094 s1) (J (b3 4094 Q1) (J (b3 4094 J0) (J Po (J (b3 4094 Qw) (J (b3 4094 Rt) a5))))))))))) fN
lemma tO:V ib dr 10 [fd,fe,ff]:=d4 fs (O (E (G (E b9)))) tM (d0 (N (E (G (E b9)))) tN)
lemma tP:V ib dr 10 [fd,ff]:=d4 fe (N (E (G (H a4)))) tK (d0 (O (G (I (E b9)))) tO)
lemma tQ:V ib dr 10 [fd]:=d4 ff (N (H (I (G b7)))) tJ (d0 (N (G (I (E b9)))) tP)
lemma tR:V ib dr 10 []:=d4 fd (N (G (I (H a4)))) tI (d0 (O (I (I (H a4)))) tQ)
lemma Ru:Y ib dr 10:=k4 tR
lemma tS:Y oy dq 10:=a3 (O (I (I (E b9)))) Ru
lemma tT:Y vn dq 9:=e8 (N (E (E j7))) (J S1 a5) (E (H q4))
lemma tU:Y vy dq 10:=e8 (O (G t7)) (J Qg a5) (G (E q4))
lemma tV:Y ul dq 10:=e8 (O (N (G t7))) (J Pe a5) (I (E q4))
abbrev Fy:=j3 b4 gh Mj dq
abbrev eB:=q7 b4 gh gp fb jy
abbrev gB:List h9:=[⟨0,Nat.sub 0x9ce93a5654 (f5 Fy),Fy⟩]
lemma fP:gB.all (eB 14)=true:=by decide +kernel
lemma tW:V b4 dq 14 dq:=B4 (c5 (G (H c4)) (H (G (E f0)))) (J (b3 3967 S9) (J (b3 3967 Rq) (J Og (J Nr (J tS (J tT (J tU (J tV a5)))))))) fP
lemma Cl:Y qe dt 12:=a3 (N (I (I (E b9)))) J5
lemma tX:V b4 er 14 er:=i1 h7 i2 (O (H (I (E b9)))) (b5 (N (H (I (E b9)))) Cl)
lemma tY:V b4 (B 4015) 14 (B 4015):=i1 h7 i2 (O (E (I (E b9)))) (b5 (N (E (I (E b9)))) S6)
lemma tZ:V b4 en 14 en:=i1 h7 i2 (O (G (H (E b9)))) (b5 (N (G (H (E b9)))) Cl)
lemma uA:V b4 (B 4027) 14 (B 4027):=i1 h7 i2 (O (I (H (E b9)))) (b5 (N (I (H (E b9)))) J7)
lemma uB:V b4 ej 14 ej:=i1 h7 i2 (O (H (H (E b9)))) (b5 (N (E (I (I a4)))) C6)
set_option maxHeartbeats 0 in
lemma fQ:a6 gw ob qm fo gv 0x94ab2 10 [] Mk eb=true:=by decide +kernel
lemma uC:Y gw eb 10:=e8 (c5 (O (I (I c4))) (E (G (E f0)))) (J Bk (J (b5 (O (I (G (H a4)))) B2) (J Bj (J (b5 (O (I (G (H a4)))) jK) a5)))) fQ
lemma uD:Y uy eb 11:=e8 (N (N (G t7))) (J uC a5) (H (E q4))
lemma uE:V b4 eb 14 eb:=i1 h7 i2 (N (H (H (E b9)))) uD
lemma uF:V b4 dt 14 dt:=i1 h7 i2 (O (E (H (E b9)))) Cl
lemma uG:V b4 ea 14 ea:=i1 h7 i2 (N (E (H (E b9)))) Q8
lemma uH:V b4 dz 14 dz:=i1 h7 i2 (O (G (E (E b9)))) S6
lemma Rv:c6 vs 7:=c9 (a3 (N (G (E (E b9)))) (a8 Ci))
lemma F3:c6 lu 8:=c9 (a3 (O (I (E (E b9)))) (a8 Au))
lemma K7:c6 mw 8:=c9 (a3 (N (I (E (E b9)))) (a8 Au))
lemma uI:V ga dx 10 []:=c7 (c5 (O (I (E c4))) (G (I (E f0)))) (J (b3 2047 Rv) (J (b3 2047 Ca) (J (b3 2047 F2) (J (b3 2047 Bt) (J (b3 2047 F3) (J (b3 2047 K7) (J Cb a5))))))) (E (E q4))
lemma uJ:V ga ds 10 [fc]:=c7 (c5 (O (I (E c4))) (I (I (E f0)))) (J Qz a5) (G (G p7))
lemma Rw:c6 wg 6:=c9 (a3 (O (H (E (E b9)))) (a8 Q2))
set_option maxHeartbeats 0 in
lemma fR:a6 ga lc ky fl jy 0x9d6318d292 10 [4032,fc] Mo ec=true:=by decide +kernel
lemma uK:V ga ec 10 [4032,fc]:=c7 (c5 (O (I (E c4))) (H (I (E f0)))) (J (b3 3071 K3) (J (b3 3071 F2) (J (b3 3071 R9) (J (b3 3071 F3) (J (b3 3071 Bz) (J (b3 3071 K7) (J Qi (J Qj a5)))))))) fR
set_option maxHeartbeats 0 in
lemma fS:a6 ga lc ky fl gy 0x139d631a5253 10 [4032,fg,fc] Mp dq=true:=by decide +kernel
lemma uL:V ga dq 10 [4032,fg,fc]:=c7 (c5 (O (I (E c4))) (E (I (E f0)))) (J (b3 3967 Rw) (J (b3 3967 K3) (J (b3 3967 R9) (J (b3 3967 Rl) (J (b3 3967 F3) (J (b3 3967 K7) (J T7 (J Az (J Qa a5))))))))) fS
lemma Rx:Y iz dt 9:=a3 (N (H (E (E b9)))) Ao
lemma uM:V ga en 10 [4032,fe,fg,fc]:=c7 (c5 (O (I (E c4))) (G (H (E f0)))) (J (b5 (N (G (H (E b9)))) Rx) a5) (I (G p7))
lemma uN:V ga dv 10 [4032,fd,fe,fg,fc]:=c7 (c5 (O (I (E c4))) (I (H (E f0)))) (J (b3 4087 K3) (J (b3 4087 K0) (J (b3 4087 F3) (J Da (J Oo a5))))) (H (G p7))
lemma uO:V ga dv 10 [4032,fe,fg,fc]:=d4 fd (O (E (E (E b9)))) uM (d0 (N (E (E (E b9)))) uN)
lemma uQ:V ga dt 10 [4032,fh,fe,fg,fc]:=c7 (c5 (O (I (E c4))) (H (H (E f0)))) (J (b3 4031 F3) (J (b3 4031 K7) (J Rx (J Cw a5)))) (E (G p7))
abbrev dS:=j3 ga lc Mt U
abbrev Ab:=q7 ga lc ky fl pv
abbrev Al:=n7 fl pv yv 10 [4032,fh,fd,fe,fg,fc] ga dS
set_option maxHeartbeats 0 in
lemma bN:(Al.take 3).all (Ab 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bO:(Al.drop 3).all (Ab 10)=true:=by decide +kernel
lemma fT:Al.all (Ab 10)=true:=o3 bN bO
lemma uR:V ga U 10 [4032,fh,fd,fe,fg,fc]:=c7 (c5 (O (I (E c4))) (E (H (E f0)))) (J (a8 Rw) (J (a8 Rv) (J (a8 K3) (J (a8 Ca) (J (a8 Px) (J (a8 Pc) (J (a8 F2) (J (a8 Bt) (J (a8 R8) (J (a8 K0) (J (a8 R9) (J (a8 J9) (J (a8 R7) (J (a8 F3) (J (a8 Bz) (J (a8 K7) a5)))))))))))))))) fT
lemma uS:V ga U 10 [4032,fh,fe,fg,fc]:=d4 fd (N (G (E (G b7)))) uQ (d0 (O (G (G g6))) uR)
lemma uT:V ga U 10 [4032,fe,fg,fc]:=d4 fh (O (H (E (E b6)))) uO (d0 (N (G (G g6))) uS)
lemma uU:V ga U 10 [4032,fg,fc]:=d4 fe (N (E (E (H a4)))) uL (d0 (O (I (G g6))) uT)
lemma uV:V ga U 10 [4032,fc]:=d4 fg (N (I (E (H a4)))) uK (d0 (O (N (I (G g6)))) uU)
lemma uW:V ga U 10 [fc]:=d4 4032 (N (I (G (G b7)))) uJ (d0 (N (N (I (G g6)))) uV)
lemma uX:V ga U 10 []:=d4 fc (O (E (E (E b6)))) uI (d0 (N (E (E (I b6)))) uW)
lemma Ry:c6 ga 10:=c9 (k4 uX)
lemma Rz:c6 um 10:=c9 (a3 (O (H (G g6))) (a8 Ry))
lemma uY:Y ja dv 9:=a3 (N (H (G g6))) Ap
lemma uZ:c6 58888249398 8:=c9 (a3 (O (E (G g6))) (a8 Q7))
lemma vA:Y 54526156850 dr 7:=a3 (O (N (E (G g6)))) L1
lemma T1:Y oq dr 7:=a3 (N (N (E (G g6)))) G0
lemma vB:Y uz dr 8:=e8 (O (I t7)) (J T1 a5) (G (I p7))
lemma vC:V jm dy 10 []:=c7 (O (N (I t7))) (J Ok a5) (I (I p7))
abbrev dT:=j3 jm ss Mw dr
abbrev Ac:=q7 jm ss va fr nm
abbrev Am:=n7 fr nm 0x231956b5a56b1 10 [fe] jm dT
set_option maxHeartbeats 0 in
lemma bP:(Am.take 3).all (Ac 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bQ:(Am.drop 3).all (Ac 10)=true:=by decide +kernel
lemma fU:Am.all (Ac 10)=true:=o3 bP bQ
lemma vD:V jm dr 10 [fe]:=c7 (N (N (I t7))) (J (b3 4094 uZ) (J Q9 (J E9 (J (b3 4094 T0) (J Ro (J R2 (J Rn (J vA (J Rp (J vB a5)))))))))) fU
lemma vE:V jm dr 10 []:=d4 fe (N (E (G (H a4)))) vC (d0 (N (G (E (H b6)))) vD)
lemma Sa:Y jm dr 10:=k4 vE
lemma vF:Y 57811406197 dv 10:=a3 (O (G (I g6))) Sa
lemma vG:Y vu dv 9:=e8 (O (H t7)) (J By a5) (H (I p7))
lemma vH:Y xP dv 10:=e8 (O (N (H t7))) (J Pb a5) (E (I p7))
lemma vI:Y 511303710 ei 9:=a3 (N (G (I g6))) Ce
lemma vJ:Y xU ei 10:=e8 (N (N (H t7))) (J vI a5) (G (H p7))
lemma vK:Y oy dv 10:=a3 (O (I (I g6))) vJ
lemma vL:Y 53687296000 dq 4:=a3 (O (N (I (I g6)))) w7
lemma vM:V gk el 9 []:=c7 (c5 (N (I (E c4))) (G (E (E f0)))) (J J1 a5) (I (H p7))
lemma vN:V gk dy 9 [jq]:=c7 (c5 (N (I (E c4))) (I (E (E f0)))) (J R0 a5) (H (H p7))
lemma vO:V gk ed 9 [63,jq]:=c7 (c5 (N (I (E c4))) (H (E (E f0)))) (J Pa a5) (E (H p7))
lemma wG:Y 37590138880 ea 4:=a3 (N (N (I (I g6)))) F6
lemma dM:V gk et 9 [63,jq,fh]:=c7 (c5 (N (I (E c4))) (E (E (E f0)))) (J (b5 (O (H (I g6))) vL) (J (b3 3935 R8) (J (b5 (O (H (I g6))) C5) (J (b5 (O (H (I g6))) C4) (J (b5 (O (H (I g6))) Bi) (J (b5 (O (E (E (I b9)))) Fr) (J (b5 (O (E (E (I b9)))) wG) a5))))))) (G (E p7))
set_option maxHeartbeats 0 in
lemma cD:a6 gk pp ot fo gz 0x4a34a5273 9 [63,jq,fh,fj] Fn dq=true:=by decide +kernel
lemma dN:V gk dq 9 [63,jq,fh,fj]:=c7 (c5 (N (I (E c4))) (G (G n9))) (J (b3 3967 R8) (J (b3 3967 Bs) (J C5 (J Cc (J C4 (J Bi (J (b3 3967 Ps) a5))))))) cD
lemma vQ:V gk dq 9 [63,jq,fh]:=d4 fj (O (N (H (I g6)))) dM (d0 (N (N (H (I g6)))) dN)
lemma vR:V gk dq 9 [63,jq]:=d4 fh (N (H (H (H b7)))) vO (d0 (O (E (I g6))) vQ)
lemma vS:V gk dq 9 [jq]:=d4 63 (N (E (E (I b7)))) vN (d0 (O (N (E (I g6)))) vR)
lemma vT:V gk dq 9 []:=d4 jq (N (N (E (I g6)))) vM (d0 (N (H (E (H b9)))) vS)
lemma vU:Y gk dq 9:=k4 vT
lemma Sb:Y gk dr 9:=a3 (O (G (H g6))) vU
lemma vV:Y mv dr 10:=e8 (G (E t7)) (J Sb a5) (I (E p7))
lemma vW:Y mv dv 10:=a3 (N (G (H g6))) vV
abbrev Fz:=j3 b4 gh Nf dv
abbrev eC:=q7 b4 gh gp fb nm
abbrev gC:List h9:=[⟨0,Nat.sub 0x2b39ce93a5a93 (f5 Fz),Fz⟩]
lemma fV:gC.all (eC 14)=true:=by decide +kernel
lemma vX:V b4 dv 14 dv:=B4 (c5 (G (H c4)) (I (G n9))) (J (b3 4087 Rz) (J (b3 4087 S2) (J Pw (J uY (J vF (J vG (J vH (J vK (J vW (J Oh a5)))))))))) fV
lemma vY:V b4 ei 14 ei:=i1 h7 i2 (O (I (H g6))) J7
lemma vZ:V ia eh 9 []:=c7 (c5 (H (E c4)) (H (G n9))) (J (b5 (N (E (G (G b9)))) R2) (J (b5 (N (E (G (G b9)))) K1) (J (b5 (N (E (G (G b9)))) T1) (J (b5 (N (I (H (E b6)))) Qq) a5)))) (H (E p7))
lemma wA:V ia dy 9 [fc]:=c7 (c5 (H (E c4)) (E (G n9))) (J (b5 (O (E (G (H a4)))) F9) (J (b5 (O (E (G (H a4)))) y3) (J (b5 (O (E (G (H a4)))) K1) (J (b5 (O (E (G (H a4)))) T1) (J (b5 (N (H (G (H a4)))) C4) (J (b5 (N (H (G (H a4)))) Be) a5)))))) (E (E p7))
set_option maxHeartbeats 0 in
lemma fW:a6 ia xd vg jo gb 0x232a5294 9 [fe,fc] Ni dr=true:=by decide +kernel
lemma wB:V ia dr 9 [fe,fc]:=c7 (c5 (H (E c4)) (G (I n9))) (J F9 (J R2 (J Oy (J y3 (J K1 (J T1 a5)))))) fW
lemma wC:V ia dr 9 [fc]:=d4 fe (N (E (G (H a4)))) wA (d0 (N (H (G (G b9)))) wB)
lemma wD:V ia dr 9 []:=d4 fc (N (E (I (G b7)))) vZ (d0 (N (E (E (I b6)))) wC)
lemma Cm:Y ia dr 9:=k4 wD
lemma wE:Y ia ds 9:=a3 (O (N (I (H g6)))) Cm
abbrev Ga:=j3 b4 gh Nj ds
abbrev eD:=q7 b4 gh gp fb gb
abbrev gD:List h9:=[⟨0,Nat.sub 0x294a52b5 (f5 Ga),Ga⟩]
lemma fX:gD.all (eD 14)=true:=by decide +kernel
lemma wF:V b4 ds 14 ds:=B4 (c5 (G (H c4)) (I (I n9))) (J Bg (J Rb (J Qy (J Ot (J Ce (J wE a5)))))) fX
lemma wH:V gq ea 8 []:=c7 (c5 (O (E (E c4))) (H (I n9))) (J Nx (J (b3 4063 Cg) a5)) (O (G r8))
lemma wI:V gq ds 8 [fj]:=c7 (c5 (O (E (E c4))) (O (E (I n9)))) (J (b3 4093 B0) a5) (O (N (G r8)))
lemma wJ:V gq dr 8 [4032,fj]:=c7 (c5 (O (E (E c4))) (N (E (I n9)))) (J (b3 4094 B0) (J w3 (J Cj (J B2 (J (b3 4094 K5) a5))))) (N (N (G r8)))
lemma wK:V gq dv 8 [63,4032,fj]:=c7 (c5 (O (E (E c4))) (G (H n9))) (J By a5) (G (I r8))
lemma wL:V gq U 8 [63,4032,fh,fj]:=c7 (c5 (O (E (E c4))) (I (H n9))) (J (a8 B0) (J (a8 Br) (J (a8 K5) (J (a8 Cg) a5)))) (I (I r8))
lemma wM:V gq U 8 [63,4032,fj]:=d4 fh (O (H (E (E b6)))) wK (d0 (N (N (I (H g6)))) wL)
lemma wN:V gq U 8 [4032,fj]:=d4 63 (O (G (G (G b7)))) wJ (d0 (O (H (H g6))) wM)
lemma wO:V gq U 8 [fj]:=d4 4032 (N (I (G (G b7)))) wI (d0 (N (E (H (G b6)))) wN)
lemma wP:V gq U 8 []:=d4 fj (O (G (I (H b7)))) wH (d0 (N (G (E (G b6)))) wO)
lemma Cn:c6 gq 8:=c9 (k4 wP)
lemma wQ:Y 54526160050 dr 9:=a3 (O (N (H (H g6)))) Cm
lemma wR:Y 66521911357 dr 10:=a3 (N (N (H (H g6)))) Ru
abbrev Gb:=j3 b4 gh Np dr
abbrev eE:=q7 b4 gh gp fb gc
abbrev An:List h9:=[⟨0,Nat.sub 0x9ce74a5273bceb3 (f5 Gb),Gb⟩]
abbrev Af:=An.flatMap (fun s=>l7 b4 fb gc 13 (true,s))
abbrev Z9:=A3 b4 gh gp fb gc 13
set_option maxHeartbeats 0 in
lemma bS:(Af.take 12).all (Z9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bT:(Af.drop 12).all (Z9)=true:=by decide +kernel
lemma cJ:Af.all (Z9)=true:=o3 bS bT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:An.all (eE 14)=true:=B5 b4 gh gp fb gc 11 An (by decide +kernel) cJ
lemma wS:V b4 dr 14 dr:=B4 (c5 (G (H c4)) (H (H n9))) (J (b3 4094 Re) (J (b3 4094 Cn) (J (b3 4094 C7) (J o9 (J Qo (J Qp (J wQ (J Cm (J Sb (J Qv (J wR (J Sa a5)))))))))))) fY
lemma wT:c6 50175934464 7:=c9 (a3 (O (E (H g6))) (a8 Qm))
lemma wU:c6 49073356845 7:=c9 (a3 (O (N (E (H g6)))) (a8 Bu))
lemma wV:c6 57811406144 8:=c9 (a3 (N (N (E (H g6)))) (a8 Rs))
lemma wW:c6 65431388220 8:=c9 (a3 (O (G (E g6))) (a8 Q7))
lemma wX:c6 mu 8:=c9 (a3 (N (G (E g6))) (a8 Q7))
lemma Fo:Y lz dq 9:=e8 (I (E t7)) (J Az (J Bc (J S1 a5))) (H (I r8))
lemma cK:Y lz dx 9:=a3 (O (I (E g6))) Fo
lemma cL:V gl dx 10 []:=c7 (c5 (N (E (E c4))) (O (E (H n9)))) (J cK a5) (E (I r8))
lemma Fp:Y ja ds 9:=e8 (H (E t7)) (J F0 a5) (O (H r8))
lemma cM:Y ja dw 9:=a3 (O (N (I (E g6)))) Fp
lemma cN:V gl dw 10 [fc]:=c7 (c5 (N (E (E c4))) (N (E (H n9)))) (J cM (J Pu a5)) (O (N (H r8)))
lemma cO:V gl dq 10 [ff,fc]:=c7 (c5 (N (E (E c4))) (G (E n9))) (J Fo a5) (N (N (H r8)))
lemma cP:V gl dt 10 [fe,ff,fc]:=c7 (c5 (N (E (E c4))) (I (E n9))) (J Ao (J (b3 4031 S9) a5)) (G (E r8))
lemma cQ:V gl ds 10 [fd,fe,ff,fc]:=c7 (c5 (N (E (E c4))) (H (E n9))) (J Fp a5) (I (E r8))
lemma cR:V gl U 10 [4032,fd,fe,ff,fc]:=c7 (c5 (N (E (E c4))) (O (E (E n9)))) (J (a8 S9) a5) (H (E r8))
lemma cS:V gl U 10 [fd,fe,ff,fc]:=d4 4032 (N (I (G (G b7)))) cQ (d0 (N (N (I (E g6)))) cR)
lemma cT:V gl U 10 [fe,ff,fc]:=d4 fd (N (G (E (G b7)))) cP (d0 (O (H (E g6))) cS)
lemma cU:V gl U 10 [ff,fc]:=d4 fe (N (E (E (H a4)))) cO (d0 (O (N (H (E g6)))) cT)
lemma cV:V gl U 10 [fc]:=d4 ff (N (I (G (E a4)))) cN (d0 (N (H (E (I b6)))) cU)
lemma cW:V gl U 10 []:=d4 fc (O (E (E (E b6)))) cL (d0 (N (E (E (I b6)))) cV)
lemma cX:c6 gl 10:=c9 (k4 cW)
lemma cY:V ov U 11 []:=c7 (E (E t7)) (J (a8 cX) (J (a8 Rd) a5)) (E (E r8))
lemma Fq:c6 ov 11:=c9 (k4 cY)
lemma cZ:c6 64356093691 11:=c9 (a3 (N (N (H (E g6)))) (a8 Fq))
lemma dB:c6 67628437376 10:=c9 (a3 (O (E (E g6))) (a8 Rz))
lemma dC:c6 46903590955 8:=c9 (a3 (O (N (E (E g6)))) (a8 Cn))
lemma dD:c6 15270936576 5:=c9 (a3 (N (N (E (E g6)))) (a8 Qu))
def Z6:List F:=[⟨63,0xffffffffffff00000000000000000003ffff,0x700070006001c006000e000e000c00600180070000000000000000200020000402020071c7,0xffffffffffff000000000000000000038e38,0x700070006001c006000e000e000c0060018007ffffffffffff000020002000040202038e38,0x700070006001c006000e000e000c0060018007000000000000000020002000040202000000,s9,0,s9,0x84210802108401084200802108420⟩,⟨4032,0x1fffffff0000000000000000000000000001fffc0000,0x380078003800e0038007000700070078000000000070007000f04004040408208003c3c8200,0x1fffffff0000000000000000000000000001c3c00000,0x380078003800e0038007000700070079fffffff00070007000f0400404040820801c3c08200,0x380078003800e0038007000700070078000000000070007000f040040404082080000008200,s4,0,s4,0x210040108021084010042108400⟩,⟨0x3f000,0x3ffe000000000000000000000000000000003fe00000000,0x3c0078003c00f003c007800780078000003e00780078007800f0081080808104107c00410408,0x3ffe0000000000000000000000000000000038200000000,0x3c0078003c00f003c0078007800783ffe03e00780078007800f0081080808104138200410408,0x3c0078003c00f003c007800780078000003e00780078007800f0081080808104100000410408,s2,0,s2,0x42008001000210800108000⟩,⟨0xfc0000,0x1fffffffffffc0000000000000000000000000000001ffffc0000000000,0x1c0018001c007000c000000000000001800c00180038003800300002000010e38e08040800010,0x1fffffffffffc00000000000000000000000000000011c71c0000000000,0x1c0018001c007000c01fffffffffffc1800c001800380038003000020000111c71c8040800010,0x1c0018001c007000c000000000000001800c00180038003800300002000010000008040800010,uj,0,uj,0x1080210842008421084000042008401⟩,⟨0x3f000000,0x1ffffffe000000000000000000000000000000000000001fffe000000000000000,0xe000e000e0000000000780038003800e007000e003c001c001c0010410f1e0041010081000820,0x1ffffffe0000000000000000000000000000000000000010e1e000000000000000,0xe000e000e001ffffffe780038003800e007000e003c001c001c00104110e1e041010081000820,0xe000e000e0000000000780038003800e007000e003c001c001c00104100000041010081000820,tk,0,tk,0x1004010840108420084210840000021⟩,⟨0xfc0000000,0xfffffffffffe00000000000000000000000000000000000000000ffffe0000000000000000000,0x180030018001c001c0030018007000c000e000e000e38e10201000020100020000,0xfffffffffffe000000000000000000000000000000000000000001c71e0000000000000000000,0xffffffffffff80030018001c001c0030018007000c000e000e0001c71f0201000020100020000,0x180030018001c001c0030018007000c000e000e000000010201000020100020000,wo,0,wo,0x1084010840100421080210842100021⟩,⟨0x41041041,0xfffe000000000000001fffc0000000000000000000000000fe0000001fc0000000000,0x204920890000012404a08920892000020a10282090409040904110001e10200011c0404041041,0xfffe000000000000001fffc0000000000000000000000000e00000000e00000000000,0x20492089fffe012404a08920893fffc20a1028209040904090411000e01020000e00404041041,0x204920890000012404a08920892000020a1028209040904090411000001020000000404041041,ta,0,ta,0x84210842108401084200042100420⟩,⟨0x82082082,0xffff000000000000000000000000000007fff00000000ffff03f000000000000001fc003f,0x44800000244012004801100110008804802440000089008900000007002040208200801c00038,0xffff000000000000000000000000000007fff00000000ffff0380000000000000003c0007,0x4480ffff244012004801100110008804802447fff08900890ffff0380020402082008003c0007,0x44800000244012004801100110008804802440000089008900000000002040208200800000000,ui,0,ui,0x1080210840108421084010002108401⟩,⟨0x104104104,0x3ffe00000000000000000000000000000000000000003fe000000000000000,0x9120912088aa448000822442244115114889109241222122212220820021e410401008082082,0x3ffe00000000000000000000000000000000000000001e0000000000000000,0x9120912088aa44bffe82244224411511488910924122212221222082001e0410401008082082,0x9120912088aa4480008224422441151148891092412221222122208200000410401008082082,tm,0,tm,0x1004210000108420004010840000021⟩,⟨0x208208208,0xffff0000000000000000001fffe000000000000000000ffff0000fc000000007e000000000fc0,0x42204110088011024400000122082041004201044000008441c0004080046002010100e00,0xffff0000000000000000001fffe000000000000000000ffff0000e000000000380000000001c0,0xffff4220411008801102441fffe122082041004201044ffff0844e000040800380020101001c0,0x4220411008801102440000012208204100420104400000844000004080000002010100000,tn,0,tn,0x1004210802000020084210802108421⟩,⟨0x410410410,0x3ffffff800000000000000000000000000003fffe000000,0x90049004900540118054008a008a0080000002904a200520052004104081008208383c2004104,0x3ffffff8000000000000000000000000000007c3c000000,0x90049004900540118054008a008a00bffffffa904a20052005200410408100820807c3c004104,0x90049004900540118054008a008a0080000002904a20052005200410408100820800000004104,s8,0,s8,0x80000042108021080210840108400⟩,⟨0x820820820,0x1fffc001fffe000000000000000000ffff0000000000001fc01f8000000003f000,0x2200440022000022200001044104420410204040000080448088820810c01180004020238000,0x1fffc001fffe000000000000000000ffff0000000000000f000e00000000007000,0x22004400221fffe221ffff044104420410204040ffff8044808882080f000e00004020207000,0x2200440022000022200001044104420410204040000080448088820800000000004020200000,s3,0,s3,0x10840108421080200842000021⟩]
set_option maxHeartbeats 0 in
lemma aK:Z6=j3 b4 gh Fl (B 4095):=by decide +kernel
abbrev bY:=q7 b4 gh gp fb fk
abbrev Aa:List h9:=[⟨0,Nat.sub su (f5 Z6),Z6⟩]
abbrev f7:=Aa.flatMap (fun s=>l7 b4 fb fk 13 (true,s))
abbrev j5:=A3 b4 gh gp fb fk 13
abbrev j2:=A3 b4 gh gp fb fk 12
abbrev O9:=(f7.take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wv:(O9.take 8).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ww:((O9.drop 8).take 6).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:(O9.drop 14).all (j2)=true:=by decide +kernel
lemma Xs:O9.all (j2)=true:=o3 Wv (g0 Ww Wx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zu:(f7.take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 (f7.take 1) (by decide +kernel) Xs
set_option maxHeartbeats 0 in
lemma Zv:((f7.drop 1).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zw:((f7.drop 2).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zx:((f7.drop 3).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zy:((f7.drop 5).take 3).all (j5)=true:=by decide +kernel
abbrev P0:=((f7.drop 8).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Xf:(P0.take 11).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xg:((P0.drop 11).take 9).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xh:(P0.drop 20).all (j2)=true:=by decide +kernel
lemma Xt:P0.all (j2)=true:=o3 Xf (g0 Xg Xh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:((f7.drop 8).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 8).take 1) (by decide +kernel) Xt
set_option maxHeartbeats 0 in
lemma aA:((f7.drop 9).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aB:((f7.drop 10).take 1).all (j5)=true:=by decide +kernel
abbrev Y1:=((f7.drop 11).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Xi:(Y1.take 21).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xj:(Y1.drop 21).all (j2)=true:=by decide +kernel
lemma Xu:Y1.all (j2)=true:=o3 Xi Xj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:((f7.drop 11).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 11).take 1) (by decide +kernel) Xu
set_option maxHeartbeats 0 in
lemma aD:((f7.drop 12).take 3).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ys:((f7.drop 15).take 1).all (j5)=true:=by decide +kernel
abbrev X4:=((f7.drop 16).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wc:(X4.take 13).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wd:(X4.drop 13).all (j2)=true:=by decide +kernel
lemma Wy:X4.all (j2)=true:=o3 Wc Wd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yt:((f7.drop 16).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 16).take 1) (by decide +kernel) Wy
set_option maxHeartbeats 0 in
lemma Yu:((f7.drop 17).take 1).all (j5)=true:=by decide +kernel
abbrev X5:=((f7.drop 18).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma We:(X5.take 26).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wf:(X5.drop 26).all (j2)=true:=by decide +kernel
lemma Wz:X5.all (j2)=true:=o3 We Wf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yv:((f7.drop 18).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 18).take 1) (by decide +kernel) Wz
set_option maxHeartbeats 0 in
lemma Yw:((f7.drop 19).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yx:((f7.drop 20).take 4).all (j5)=true:=by decide +kernel
abbrev O2:=((f7.drop 24).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wg:(O2.take 8).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wh:((O2.drop 8).take 10).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wi:(O2.drop 18).all (j2)=true:=by decide +kernel
lemma Xa:O2.all (j2)=true:=o3 Wg (g0 Wh Wi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yy:((f7.drop 24).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 24).take 1) (by decide +kernel) Xa
abbrev X6:=((f7.drop 25).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wj:(X6.take 10).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wk:(X6.drop 10).all (j2)=true:=by decide +kernel
lemma Xb:X6.all (j2)=true:=o3 Wj Wk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yz:((f7.drop 25).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 25).take 1) (by decide +kernel) Xb
set_option maxHeartbeats 0 in
lemma Za:((f7.drop 26).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zb:((f7.drop 27).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zc:((f7.drop 28).take 3).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zd:((f7.drop 31).take 1).all (j5)=true:=by decide +kernel
abbrev O3:=((f7.drop 32).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wl:(O3.take 10).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wm:((O3.drop 10).take 9).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wn:(O3.drop 19).all (j2)=true:=by decide +kernel
lemma Xc:O3.all (j2)=true:=o3 Wl (g0 Wm Wn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ze:((f7.drop 32).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 32).take 1) (by decide +kernel) Xc
abbrev X7:=((f7.drop 33).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wo:(X7.take 9).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wp:(X7.drop 9).all (j2)=true:=by decide +kernel
lemma Xd:X7.all (j2)=true:=o3 Wo Wp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:((f7.drop 33).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 33).take 1) (by decide +kernel) Xd
set_option maxHeartbeats 0 in
lemma Zg:((f7.drop 34).take 1).all (j5)=true:=by decide +kernel
abbrev X8:=((f7.drop 35).take 1).flatMap (l7 b4 fb fk 12)
set_option maxHeartbeats 0 in
lemma Wq:(X8.take 10).all (j2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wr:(X8.drop 10).all (j2)=true:=by decide +kernel
lemma Xe:X8.all (j2)=true:=o3 Wq Wr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:((f7.drop 35).take 1).all (j5)=true:=v3 b4 gh gp fb fk 10 ((f7.drop 35).take 1) (by decide +kernel) Xe
set_option maxHeartbeats 0 in
lemma Zi:((f7.drop 36).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zj:((f7.drop 37).take 6).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zk:((f7.drop 43).take 5).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zl:((f7.drop 48).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zm:(f7.drop 49).all (j5)=true:=by decide +kernel
lemma bV:f7.all (j5)=true:=o3 Zu (g0 Zv (g0 Zw (g0 Zx (g0 Zy (g0 Zz (g0 aA (g0 aB (g0 aC (g0 aD (g0 Ys (g0 Yt (g0 Yu (g0 Yv (g0 Yw (g0 Yx (g0 Yy (g0 Yz (g0 Za (g0 Zb (g0 Zc (g0 Zd (g0 Ze (g0 Zf (g0 Zg (g0 Zh (g0 Zi (g0 Zj (g0 Zk (g0 Zl Zm)))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cC:Aa.all (bY 14)=true:=B5 b4 gh gp fb fk 11 Aa (by decide +kernel) bV
lemma dE:V b4 (B 4095) 14 (B 4095):=Tn aK (c5 (G (H c4)) (N (E (E n9)))) (J (b3 4095 wT) (J (b3 4095 wU) (J (b3 4095 v0) (J (b3 4095 L3) (J (b3 4095 Rc) (J (b3 4095 Cn) (J (b3 4095 wV) (J (b3 4095 wW) (J (b3 4095 Q4) (J (b3 4095 wX) (J (b3 4095 Rr) (J (b3 4095 cZ) (J (b3 4095 Qe) (J (b3 4095 dB) (J (b3 4095 S9) (J (b3 4095 Rq) (J (b3 4095 Pp) (J (b3 4095 Cz) (J (b3 4095 Ry) (J (b3 4095 dC) (J (b3 4095 Fq) (J (b3 4095 Av) (J (b3 4095 Qu) (J (b3 4095 Qb) (J (b3 4095 dD) a5))))))))))))))))))))))))) cC
abbrev Yj:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yn:d7 b4 g4 gp fb 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ws:(n7 fb 0 0 14 [] b4 (j3 b4 g4 [] U)).all (fun s=>Yj.any (fun m=>s.ws.map F.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xl:c6 b4 14:=Wu Yn h7 Ws (J iJ (J iP (J iR (J jF (J jG (J jH (J oI (J oJ (J oP (J oQ (J oR (J oS (J oT (J oU (J oV (J oW (J oX (J oY (J oZ (J rI (J rJ (J rK (J rL (J rP (J rQ (J rR (J rS (J rT (J rU (J rW (J rY (J sA (J sC (J sD (J tW (J tX (J tY (J tZ (J uA (J uB (J uE (J uF (J uG (J uH (J vX (J vY (J wF (J wS (J dE a5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Z0 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(12425954474:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k5 b4 (Co b4) (g5 x8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Yp i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 x8 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 x8 i=b4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Xp Ez (Nat.le_of_not_lt h))
 have hfin:g5 (I1 C.gates x8) C.output=g4:=by
  rw [← Yo,g5,Xx,List.map_map]
  congr 1;unfold x8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N7 (nu2:=1) (Xy C.gates hF G5.1 G5.2.1 12 x8 (Co b4) Ez aL hinv C.output hfin) hs (by rw [Tm];exact hN)
 rw [← G5.2.2] at hb
 exact Xl hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cB (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (12425954474:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125034__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Z2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[0,6]⟩,⟨.or,[4,10]⟩,⟨.or,[2,8]⟩,⟨.or,[1,14]⟩,⟨.or,[1,3]⟩,⟨.and,[7,16]⟩,⟨.and,[5,11]⟩,⟨.or,[12,18]⟩,⟨.or,[11,15]⟩,⟨.or,[13,17]⟩,⟨.and,[20,21]⟩,⟨.or,[19,21]⟩,⟨.or,[15,23]⟩,⟨.not,[24]⟩,⟨.or,[22,25]⟩],26⟩
theorem bX:PEqualNP.MetaComplexity.FanInTwo Z2:=by
 intro g hg
 simp only [Z2,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125034__k15_aux
open PEqualNP.Outside.V_meta_125034__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125034__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Z2, bX, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cB C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
