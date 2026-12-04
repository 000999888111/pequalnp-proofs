import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124866__k15_aux
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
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
def n1:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n1 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n1 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n1 u (un - 1) (insert z d) av)
def Dx (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q6 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Dx bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i7:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q6 bop uop false s z s'/\i7 nu zs s') \/
   (0 < nu/\q6 bop uop true s z s'/\i7 (nu - 1) zs s')
variable {bop uop goal}
lemma B8 {k d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av) (f:d<=nu2) :
  k5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma H5 {k n d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k5 bop uop goal n nu2 av:=by
 have h1:k5 bop uop goal k nu2 av:=B8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D7 {k nu:ℕ} {av1 av2:ad α} (h:k5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma S8 {u un:ℕ} {d av1 av2:ad α}
  (h:n1 bop uop u un d av1) (f:av2 ⊆ av1):n1 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Cw {u un m mn:ℕ} {d av:ad α}
  (hr:n1 bop uop u un d av) (hb:k5 bop uop goal m mn av) :
  k5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B8 (D7 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ci {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av) :
 n1 bop uop (u+1) un d av:=inl h
lemma Ck {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n1 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Cl {u un:ℕ} {d av:ad α} (h:n1 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n1 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Cg {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n1 bop uop u un h s) (hs:q6 bop uop isU s z s') :
  n1 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using S8 (Ck hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using S8 (Cl hr ha hz) (ce z e)
lemma Ch {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i7 bop uop goal d zs s) (g:d<=nu2) :
  i7 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Cu {k nu:ℕ} {av:ad α} (h:k5 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ch i (by omega)⟩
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
lemma Ca {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  k5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D7 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D7 hb f⟩)
lemma o6 {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Qv (D:α->Prop) (hd:D goal)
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
lemma Qw (D:α->Prop) (hd:D goal)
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
lemma T5 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o6 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o6 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def H1 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Dx bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n6:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H1 bop uop false ls s z s'/\n6 nu z zs s') \/
   (0 < nu/\H1 bop uop true ls s z s'/\n6 (nu - 1) z zs s')
variable {bop uop goal}
lemma o3 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n6 bop uop goal nu ls zs s) :
  i7 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Rd {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o6 (o3 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o6 (o3 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Sd {k j:ac} {s0 s1 i4:ad ℕ} {z1 z2:ℕ}
  (h1:q6 bop uop k s0 z1 s1) (h2:q6 bop uop j s1 z2 i4)
  (v:¬ H1 bop uop j z1 s1 z2 i4) :
  (∃ s' ⊆ s0,q6 bop uop k s' z1 i4) \/
  (z2 < z1/\∃ sm,q6 bop uop j s0 z2 sm/\q6 bop uop k sm z1 i4):=by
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
lemma Rc (d:W ℕ) {xs ys:W ℕ} (h:E5 xs ys) :
  E5 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Sp:∀ (t:ℕ) (P:W ℕ->Prop),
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
def r8 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q6 bop uop false s0 z sm/\r8 bop uop un zs sm s) \/
   (0 < un/\q6 bop uop true s0 z sm/\r8 bop uop (un - 1) zs sm s)
lemma Rn {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i4:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:r8 bop uop u2 q s1 i4) :
  r8 bop uop (u1+u2) (p++q) s0 i4:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Se {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i4:ad ℕ} {z:ℕ}
  (h1:r8 bop uop un p s0 s1) (h2:q6 bop uop isU s1 z i4) :
  r8 bop uop (un+isU.toNat) (p++[z]) s0 i4:=by
 apply Rn h1
 cases isU with
 | false=>exact ⟨i4,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i4,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qn {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:i7 bop uop goal u2 q s1) :
  i7 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Qz {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r8 bop uop un p s0 s) :
  n1 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i4:ad ℕ),
   n1 bop uop u un0 e s1->r8 bop uop un1 p s1 i4 ->
   n1 bop uop (u+p.length) (un0+un1) e i4:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i4 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i4 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Cg hr i;have d:=ih (u+1) un0 un1 sm i4 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Cg hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i4 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Qq:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r8 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r8 bop uop d L f e/\q6 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Rl {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i7 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i7 bop uop goal m ys s')->¬ E5 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r8 bop uop h l s0 s ->
   i7 bop uop goal f k s ->
   n6 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q6 bop uop n s z2 d ->
    i7 bop uop goal i k d ->
    H1 bop uop n (l.getLastD 0) s z2 d /\
    n6 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:H1 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Qq prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Sd zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:n1 bop uop prev_rev.reverse.length zf ze s' :=
        S8 (Qz hs0 u) hs'sub
       have w:i7 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ca w
       have zi:k5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B8 (Cw zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Cu zi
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
        Ch (Qn u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E5 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Rc prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r8 bop uop (h+n.toNat) (l++[z2]) s0 d:=Se x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Sh {k nu:ℕ} {g:ad ℕ} (h:k5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Cu h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i7 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Sp t (fun xs=>∃ s ⊆ g,i7 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Rl hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Ud {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Un {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Br {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ud L f c h1 h2
lemma w3 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Un L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Uf {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma M1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ds {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma r9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g2 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def b7 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma O1 (x l:ℕ):b7 x l=(x/32^l) % 32:=by
 unfold b7;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p3 (x:ℕ):b7 x 0=x % 32:=by rw[O1];simp
lemma p0 (x l:ℕ):b7 x (l+1)=b7 (x/32) l:=by
 rw[O1,O1,Nat.div_div_eq_div_mul,cn,co]
lemma v3 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p4 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma T1:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b7 x l+b7 y l < 32) ->
  x+y < 32^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[p3] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b7 (x/32) l+b7 (y/32) l < 32:=fun l hl=>by
   simpa[p0] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p3,p3,p3,g]
    | succ l=>rw[p0,p0,p0,h];exact f l (dc hl)
lemma m0:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b7 y l<=b7 x l) ->
  x - y < 32^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[p3] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,b7 (y/32) l<=b7 (x/32) l:=fun l hl=>by
   simpa[p0] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,b7 b l<=b7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[p3] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[p0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p3,p3,p3,f]
  | succ l=>rw[p0,p0,p0,i];exact e l (dc hl)
def f6:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f6 L
def k9 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*k9 K rest
lemma u9:∀ (L x:ℕ),x < 32^L ->
  (x&&&f6 L=f6 L<->∀ l < L,16<=b7 x l):=by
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
    | zero=>rw[p3];exact h0
    | succ l=>rw[p0];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p3] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[p0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma M3 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  k9 K d < 32^d.length /\
  ∀ l < d.length,b7 (k9 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold k9;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p3];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[p0];have g:((16+K - p.2)+32*k9 K e)/32=k9 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u8 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma O5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Sx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Ru {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Sg {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Sy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Td {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t5 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n7:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n7 n
lemma U2 (L:ℕ):n7 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n7;rw[cn,co];omega
lemma G5 (L l:ℕ) (hl:l < L):b7 (n7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n7
  cases l with
  | zero=>rw[p3];omega
  | succ l =>
   rw[p0];have d:(1+32*n7 L)/32=n7 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Qp (L:ℕ):f6 L=16*n7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f6 n7;rw[ih];omega
lemma Ry (L:ℕ):shiftRight (f6 L) 4=n7 L:=by
 change (f6 L)>>>4=n7 L;rw[Nat.shiftRight_eq_div_pow,Qp];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H8 (x y l:ℕ):b7 (x^^^y) l=b7 x l^^^b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Df {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Cq:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b7 x l=b7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[p3] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[p0] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Te {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Tn {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma U5 (a b:ℕ):a<=a|||b:=by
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
lemma U1 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact U5 (a&&&b) a
lemma Cr (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact U1 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g1 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j6 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Dp (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma r7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H2 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Cm {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j6 M' av (a&&&M')) (hb:j6 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r7];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z5 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z5 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Cn {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j6 M' av (a&&&M')) (hz:z ∈ g1 M a) :
  j6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g1 M' a'):=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[H2 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g0 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v0 (M' w:ℕ):g0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g0;simp
lemma By {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i7 (e7 M) (g1 M) f nu zs s ->
   (∀ w ∈ s,j6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g0 M' w=true)).card<=zs.length /\
    k5 (e7 M') (g1 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g0 M' f=false:=by
   cases h:g0 M' f
   . rfl
   . rcases (v0 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,j6 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[v0] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g0 M' a=true\/g0 M' b=true\/g0 M' z=true
    . have i:j6 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v0 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t8,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bo,bn,cm];exact p
           . rw[t8,h1,bl,z5 (by rw[bn,cm])];right;left;rfl
       . rcases (v0 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t8,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bn,cm];exact k
           . rw[t8,h1,z5 (by rw[bn,cm])];right;left;rfl
       . rcases (v0 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g0 M' a<;>cases l:g0 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g0 M' a=false:=df.mpr j;have hfb':g0 M' b=false:=df.mpr l;have hfz':g0 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Cm av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j6 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j6 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g0 M' z=g0 M' a:=by
     rw[zb,Bool.eq_iff_iff,v0,v0,H2 z2];constructor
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
    . have i:j6 M' av (z&&&M'):=by
       rcases (v0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B8 hb' (by omega)⟩
    . rcases Cn z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j6 M' (insert (z&&&M') av) (w&&&M'):=by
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
def x3:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x3 l
lemma V5 (l:W ac) (i:ℕ):(x3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[x3]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x3,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[x3];cases b
   . simp
   . simp;omega
lemma P4 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma Wo (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=x3 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[P4,ih,bL,x3];cases w.testBit pq.1<;>simp
lemma Wn (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=x3 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[P4,ih,bL,x3];cases w.testBit pq.2<;>simp
lemma Dd {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[Wo,V5,Dd]
lemma t6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[Wn,V5,Dd]
lemma Uu (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t7,t7,t7];split_ifs<;>simp
lemma Ve (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t7,t7,t7];split_ifs<;>simp
lemma Us (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t6,t6,t6];split_ifs<;>simp
lemma Va (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t6,t6,t6];split_ifs<;>simp
lemma Uv {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t7,t7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Ut {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t6,t6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def I0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def V8 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>V8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!V8 (p,q)).map fun q=>(p,q))
lemma U0 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u6 M d cells<->pq ∈ I0 M d cells:=by
 simp only[u6,I0,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:V8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma V0 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u6 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[U0] at e;simp only[I0,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i1 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive n9 where
 | nil:n9
 | cons:H->ℕ->n9->n9
inductive e5 where
 | nil:e5
 | cons:H->ℕ->ℕ->e5->e5
inductive d5 where
 | nil:d5
 | cons:H->ac->ℕ->d5->d5
section FastEval
def h7 (n:ℕ) (f:ℕ->ac):ac:=f n
def L1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f2 (n:ℕ) (f:ℕ->ac):h7 n f=f n:=rfl
lemma X3 {α:Type} (n:ℕ) (f:ℕ->α):L1 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A5 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f8 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f9 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i0 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A7 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Uw (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i0 ls a b s=true:=by
 unfold i0;simp only[g2];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Ui (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A7 ls a s=true:=by
 unfold A7;simp only[g2];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o7 (ls a b s:ℕ):i0 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i0;simp only[g2]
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
def c0 (d:ac) (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma A0 (d:ac):c0 d []=0:=rfl
lemma o4 (d:ac) (w:H) (ws:W H):c0 d (w::ws)=(e6 d w)|||c0 d ws:=rfl
lemma z6 (d:ac) (l1 l2:W H):c0 d (l1++l2)=c0 d l1|||c0 d l2:=by
 induction l1 with
 | nil=>simp[A0]
 | cons x xs ih=>simp[o4,ih,bk]
lemma U7 (d:ac) (l:W H):c0 d l.reverse=c0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z6,ih,o4,o4,A0,cs,bl]
lemma m1 (d:ac) (ws:W H) (r:ℕ) :
  (c0 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[A0]
 | cons w ws ih=>simp[o4,ih]
def a6 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b4 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E7 (d:ac):W H->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E7 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i4::_=>lor (e6 d w2) i4::e
  | _,[]=>[0]
lemma Tr (d:ac):∀ ws:W H,
  E7 d ws=match ws with | []=>[] | _::tl=>c0 d tl::E7 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E7
   simp only[ih];rfl
lemma m5 (ws:W H):a6 ws=c0 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a6 ws)=lor w.s0 (c0 false ws);rw[ih]
lemma j5 (ws:W H):b4 ws=c0 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b4 ws)=lor w.s1 (c0 true ws);rw[ih]
def q8:W H->n9
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (q8 tl)
def f3:W H->e5
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (a6 tl) (f3 tl)
def E4 (l:n9):W H:=n9.rec (motive:=fun _=>W H) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e5):W H:=e5.rec (motive:=fun _=>W H) [] (fun w _ _ _ ih=>w::ih) l
lemma T9 (ws:W H):E4 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E4 (q8 tl)=w::tl;rw[ih]
lemma j1 (ws:W H):l7 (f3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f3 tl)=w::tl;rw[ih]
def X2 (ws:W H) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma O7 (ws:W H) (k:ℕ->e5->ac) :
  X2 ws k=k (a6 ws) (f3 ws):=by
 have go:∀ (l:W H) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a6 l) (b4 l) (f3 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f4 (ck:H->ac):W H->d5
 | []=>.nil
 | w::tl=>.cons w (ck w) (b4 tl) (f4 ck tl)
def k7 (l:d5):W H:=d5.rec (motive:=fun _=>W H) [] (fun w _ _ _ ih=>w::ih) l
lemma m8 (ck:H->ac) (ws:W H):k7 (f4 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k7 (f4 ck tl)=w::tl;rw[ih]
def W9 (pz h:ℕ) (ws:W H) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma O2 (pz d:ℕ) (ws:W H) (k:ℕ->d5->ac) :
  W9 pz d ws k=k (a6 ws) (f4 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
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
    l k2=k2 (a6 l) (b4 l) (f4 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f4]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def V7 (ws:W H) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Dg (ws:W H) (k:ℕ->d5->ac) :
  V7 ws k=k (a6 ws) (f4 (fun _=>false) ws):=by
 have go:∀ (l:W H) (k2:ℕ->ℕ->d5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (a6 l) (b4 l) (f4 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def P1 (ws:W H) (k:ℕ->n9->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n9->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma O6 (ws:W H):∀ k,P1 ws k=k (a6 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change P1 tl _=_;rw[ih];rfl
def f5:W H->ℕ
 | []=>0
 | w::tl=>w.s1|||f5 tl
def e0:W H->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f5 tl)|||e0 tl
lemma H7 (l1 l2:W H):f5 (l1++l2)=f5 l1|||f5 l2:=by
 induction l1 with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih,bk]
lemma N8 (l1 l2:W H):e0 (l1++l2)=(f5 l1&&&f5 l2)|||e0 l1|||e0 l2:=by
 induction l1 with
 | nil=>simp[f5,e0]
 | cons w tl ih =>
  simp only[ci,e0,f5,H7,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f5 tl).testBit r<;>cases (f5 l2).testBit r<;>cases (e0 tl).testBit r<;>cases (e0 l2).testBit r<;>rfl
lemma N4 (l:W H):f5 l.reverse=f5 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H7,ih];simp[f5,bl]
lemma V2 (l:W H):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,N8,N4,ih];simp only[f5,e0,cs,Nat.and_zero];rw[bo,bl]
lemma V3 (ws:W H) (r:ℕ) :
  (f5 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f5]
 | cons w tl ih=>simp[f5,ih]
lemma G6 (ws:W H) (r:ℕ) :
  (e0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e0,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[V3,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f5 tl).testBit r=true:=by
     rw[V3,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t9 (ws:W H) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma v4 (ws:W H):∀ s d k,
  t9 ws s d k=k (s|||f5 ws) (d|||(s&&&f5 ws)|||e0 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t9,f5,e0]
 | cons w tl ih =>
  intro s d k;change t9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f5,i5,bk]
  . simp only[f5,e0,i5,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f5 tl).testBit r<;>cases (e0 tl).testBit r<;>rfl
def Dq (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Tg (ws:e5):∀ s d k,Dq ws s d k=t9 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m9 (d:ℕ) (w:H):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def x4 (d:ℕ) (w:H):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n8 (d:ℕ):W H->ℕ
 | []=>0
 | w::tl=>x4 d w|||n8 d tl
lemma N0 (d:ℕ) (l1 l2:W H) :
  n8 d (l1++l2)=n8 d l1|||n8 d l2:=by
 induction l1 with
 | nil=>simp[n8]
 | cons w tl ih=>simp[n8,ih,bk]
lemma T8 (d:ℕ) (l:W H):n8 d l.reverse=n8 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,N0,ih];simp[n8,bl]
lemma Sk (d:ℕ) (ws:W H) (r:ℕ) :
  (n8 d ws).testBit r=ws.any (fun w=>(x4 d w).testBit r):=by
 induction ws with
 | nil=>simp[n8]
 | cons w tl ih=>simp[n8,ih]
def o5 (d:ℕ) (ws:W H) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma N7 (d:ℕ) (ws:W H):∀ e k,
  o5 d ws e k=(ws.all (m9 d)&&k (e|||n8 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o5,n8]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o5 d tl (lor e w.a0) k) (o5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g2,ih,all_cons,m9,x4,n8,i5,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def I3 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Tf (d:ℕ) (ws:e5):∀ e k,I3 d ws e k=o5 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (I3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (I3 d tl (lor e w.a0) k) (I3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l4 (f:ℕ) (ws:W H):ac:=t9 ws 0 0 fun _ d=>let e:=xor f d;o5 e ws 0 fun g=>beq g f
lemma H6 (d:ℕ) (ws:W H) :
  l4 d ws=(ws.all (m9 (d^^^e0 ws))&&beq (n8 (d^^^e0 ws) ws) d):=by
 unfold l4;rw[v4,N7];simp
def U3 (k h g f:ℕ) (i j:W H) (e:e5):ac :=
 t9 i g 0 fun s1 d1 =>
 t9 j s1 d1 fun i4 d2 =>
 Dq e i4 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o5 d i l fun c1 =>
    o5 d j c1 fun c2 =>
    I3 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A8 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W H):W H:=e.reverse++(f.reverse++d)
lemma M2 (g:ℕ) (nw:H) (e f:W H) (d:e5) :
  U3 g nw.s0 nw.s1 nw.a0 e f d =
   l4 g (nw::e4 e f (l7 d)):=by
 unfold U3;rw[v4,v4,Tg,v4,H6]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e0 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e0 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (l7 d))|||e0 (l7 d))) =
   e0 (nw::e4 e f (l7 d)):=by
  simp only[e4,e0,N8,H7,V2,N4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f5 (l7 d)).testBit r<;>cases (e0 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e4 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e4 e f (l7 d))
 simp only[g2,Tf,N7,e4,all_cons,all_append,all_reverse,
  m9,x4,n8,N0,T8,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def V6 (ws:d5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Dc (ws:d5):∀ s d k,V6 ws s d k=t9 (k7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z9 (d:ℕ) (ws:d5) (e:ℕ) (k:ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Db (d:ℕ) (ws:d5):∀ e k,z9 d ws e k=o5 d (k7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z9 d tl (lor e w.a0) k) (z9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def L8 (j m k l:ℕ) (e:H) (h i:W H) (f:d5):ac :=
 t9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t9 i s1 d1 fun i4 d2 =>
 V6 f i4 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o5 d h (lor g e.s0) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o5 d h (lor g e.a0) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>beq c3 j)
     (o5 d h (lor g e.s1) fun c1 =>
      o5 d i c1 fun c2 =>
      z9 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:H) (f g:W H) (e:d5) :
  L8 i nw.s0 nw.s1 nw.a0 d f g e =
   l4 i (nw::d::e4 f g (k7 e)):=by
 unfold L8;rw[v4,v4,Dc,v4,H6]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f5 f)|||e0 f) |||
    ((lor nw.s1 d.s1|||f5 f)&&&f5 g)|||e0 g) |||
    (((lor nw.s1 d.s1|||f5 f)|||f5 g)&&&f5 (k7 e))|||e0 (k7 e))) =
   e0 (nw::d::e4 f g (k7 e)):=by
  simp only[e4,e0,f5,N8,H7,V2,N4,h9,i5];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f5 f).testBit r <;>
  cases (e0 f).testBit r<;>cases (f5 g).testBit r<;>cases (e0 g).testBit r <;>
  cases (f5 (k7 e)).testBit r<;>cases (e0 (k7 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (nw::d::e4 f g (k7 e)) from congrArg (i^^^·) j]
 set h:=i^^^e0 (nw::d::e4 f g (k7 e))
 simp only[g2,Db,N7,e4,all_cons,all_append,all_reverse,
  m9,x4,n8,N0,T8,i5,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def L7 (k h g f:ℕ) (i j:W H) (e:d5):ac :=
 t9 i g 0 fun s1 d1 =>
 t9 j s1 d1 fun i4 d2 =>
 V6 e i4 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o5 d i l fun c1 =>
   o5 d j c1 fun c2 =>
   z9 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma L2 (g:ℕ) (nw:H) (e f:W H) (d:d5) :
  L7 g nw.s0 nw.s1 nw.a0 e f d =
   l4 g (nw::e4 e f (k7 d)):=by
 unfold L7;rw[v4,v4,Dc,v4,H6]
 have i :
   ((((0|||(nw.s1&&&f5 e)|||e0 e) |||
    ((nw.s1|||f5 e)&&&f5 f)|||e0 f) |||
    (((nw.s1|||f5 e)|||f5 f)&&&f5 (k7 d))|||e0 (k7 d))) =
   e0 (nw::e4 e f (k7 d)):=by
  simp only[e4,e0,N8,H7,V2,N4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f5 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f5 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f5 (k7 d)).testBit r<;>cases (e0 (k7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e4 e f (k7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e4 e f (k7 d))
 simp only[g2,Db,N7,e4,all_cons,all_append,all_reverse,
  m9,x4,n8,N0,T8,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def W3 (d:ℕ) (ws:W H)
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
lemma Dh (d:ℕ) (ws:W H) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  W3 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m9 d w) with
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
   match f++l.filter (fun w=>!m9 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m9 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g2,↓reduceIte] using this
       . simp only[ci,Nat.beq,g2];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold W3;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C3 (z:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Vf (z:ℕ) (ws:W H):C3 z ws=(ws.map H.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C3 z xs) true (beq z x.tt)=_;rw[g2,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def u4 (d z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec (Bool.rec true false (C3 z ws)) false (beq z d)) false (beq z 0)
def n4 (z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec true false (C3 z ws)) false (beq z 0)
def n5 (d z:ℕ) (ws:W H):ac:=Bool.rec (Bool.rec true false (C3 z ws)) false (beq z d)
lemma De {d z:ℕ} {ws:W H} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map H.tt) :
  u4 d z ws=true:=by
 unfold u4;simp only[g2,Vf]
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
lemma Ra {d z:ℕ} {ws:W H} (h:u4 d z ws=true) :
  n4 z ws=true:=by
 unfold u4 at h;unfold n4;simp only[g2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C3 z ws<;>simp_all
lemma Rh {d z:ℕ} {ws:W H} (h:u4 d z ws=true) :
  n5 d z ws=true:=by
 unfold u4 at h;unfold n5;simp only[g2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C3 z ws<;>simp_all
def i3 (xs d:W H) (k:W H->ac):ac:=List.rec (motive:=fun _=>W H->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k4 (xs:W H):∀ d k,i3 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i3 xs (x::d) k=_;rw[ih];simp
def v6 (d:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Dn (d:ℕ) (ws:W H):v6 d ws=(ws.map H.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v6];rfl
  | cons _ _=>simp[v6]
def v7 (nb:ac) (d e:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def y6 (nb:ac) (f d e:ℕ) (ws:W H):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g8 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w9 (ws:W H):g8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g8 _+1=_+1;rw[ih]
def i8 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def i9 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def W4 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (l j:W H):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a6 l) (a6 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i3 l j fun r =>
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
     (u4 k tt ws))
    (beq (land f d) d))
  (A7 ls a.tt tt)
def C1 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W H->ac) (ws:W H):W H->W H->ac:=fun l f=>List.rec (motive:=fun _=>W H->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (W4 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def H0 (t e d pz:ℕ) (n:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (q k:ℕ) (p s:W H) (l:n9) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i8 d tt i j h g o a b fun nw=>i3 s (E4 l) fun m=>i3 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n4 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H3 (o u e d pz:ℕ) (n:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (s k:ℕ) (q t:W H) (l:n9) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;i9 d tt i j h g p a b fun nw=>i3 t (E4 l) fun m=>i3 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n5 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H4 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H)
  (p:n9) (f:W H) (e:ℕ):ac :=
 n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H3 o n g d pz j ws a b k h f l i tt) (i0 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (H0 n g d pz j ws a b k h f l i tt) (i0 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E2 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (u:ac) (a b:H) (z2 y:ℕ) (z z0:W H) (t:n9) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:H->W H->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i8 e tt o v n l x a b fun nw =>
       i3 z0 (E4 t) fun m=>i3 z m fun r=>k nw r)
      (i9 e tt o v n l x a b fun nw =>
       i3 z0 (E4 t) fun m=>i3 z m fun r=>k nw r)
      u)
    (Bool.rec (n4 tt ws) (n5 z1 tt ws) u)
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
def N9 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (t:n9) (i:W H) (g:ℕ):ac:=n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E2 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i0 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E2 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i0 ls a.tt b.tt tt))) r [] g)) t i g
def A3 (ls:ℕ)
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
def w7 (ls:ℕ)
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
def H9 (d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (n o:W H) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i8 d tt f i h e l a b fun nw=>i3 o (k7 j) fun m=>i3 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n4 tt ws)
def I2 (l d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (o p:W H) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;i9 d tt f i h e n a b fun nw=>i3 p (k7 j) fun m=>i3 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n5 l tt ws)
def B9 (s f e:ℕ) (p:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (o q:W H) (k:d5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i8 e tt n t h g l a b fun nw=>i3 q (k7 k) fun m=>i3 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n4 tt ws)) (L8 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (beq (land i f) f)
def C0 (t s f e:ℕ) (p:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (o q:W H) (k:d5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n u h g l a b fun nw=>i3 q (k7 k) fun m=>i3 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n5 t tt ws)) (L8 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (beq (land i f) f)
def V1 (l f e:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (q s:W H) (j:d5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i8 e tt i n h g o a b fun nw=>i3 s (k7 j) fun m=>i3 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n4 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def V4 (n l f e:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (s t:W H) (j:d5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;i9 e tt i o h g p a b fun nw=>i3 t (k7 j) fun m=>i3 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n5 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D3 (m e d pz:ℕ) (i:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (k f:ℕ) (j l:W H) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H9 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D6 (j n e d pz:ℕ) (i:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (l f:ℕ) (k m:W H) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (I2 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def M7 (l e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (s p:ℕ) (q r:W H) (i:d5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B9 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H9 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def M8 (k m e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (t q:ℕ) (r s:W H) (i:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C0 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (I2 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o8 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (s r:ℕ) (p q:W H) (h:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V1 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B9 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B9 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H9 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o9 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (t s:ℕ) (q r:W H) (h:d5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V4 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C0 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C0 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (I2 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def W6 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D3 l e d pz h ws a b j f i k g tt)
       (M7 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (M7 l e d pz h ws a b a j f i k g tt)
       (o8 l e d pz false h ws a true b true j f i k g tt) kb) ka
def X1 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D6 i m e d pz h ws a b k f j l g tt)
       (M8 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (M8 i m e d pz h ws a b a k f j l g tt)
       (o9 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def U6 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W H->ac) (ws:W H) (l1:d5):ac :=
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
   let doA:=W6 m h e pz l ws
   let doO:=X1 n m h e pz l ws
   t9 ws 0 0 fun _ d =>
   W3 (xor m d) ws
    (W9 pz h ws fun _ p=>w7 ls doA doO p)
    (fun v1 =>
     w7 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     w7 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (U6 n m h e ls pz l ws l1d))
  (W9 pz h ws fun _ p =>
   w7 ls (o8 m h e pz true l ws) (o9 n m h e pz true l ws) p)
  (beq o m)
def G8 (j g e pz:ℕ) (s:ℕ->ℕ->W H->ac) (ws:W H)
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
       (i8 e tt l o h f n a b fun nw =>
        i3 t (k7 k) fun m=>i3 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n4 tt ws))
      (L7 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G9 (u j g e pz:ℕ) (s:ℕ->ℕ->W H->ac) (ws:W H)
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
       (i9 e tt l o h f n a b fun nw =>
        i3 t (k7 k) fun m=>i3 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n5 u tt ws))
      (L7 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def W1 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W H->ac) (ws:W H) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:H->W H->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i8 g tt x z1 j i q a b fun nw=>i3 p (l7 f) fun m=>i3 o m fun r=>k nw r)
     (i9 g tt x z1 j i q a b fun nw=>i3 p (l7 f) fun m=>i3 o m fun r=>k nw r)
     z0)
    (Bool.rec (n4 tt ws) (n5 zc tt ws) z0)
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
       (U3 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:H) (t l u n:ℕ) (o p:W H) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A3 ls za zb l2
def I7 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (j:d5):ac :=
 Bool.rec
  (w7 ls (fun a _ b _=>G8 h e d pz f ws a b)
          (fun a _ b _=>G9 i h e d pz f ws a b) j)
  (X2 ws fun _ l2=>W1 i h e d ls pz f ws l2)
  (beq g h)
def I8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W H->ac) (ws:W H) (l2:e5):ac :=
 let bOneG (w:ac) (a b:H) (t i:ℕ) (o p:W H) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:H->W H->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i8 g tt h l x q z0 a b fun nw =>
         i3 p (l7 f) fun m=>i3 o m fun r=>k nw r)
        (i9 g tt h l x q z0 a b fun nw =>
         i3 p (l7 f) fun m=>i3 o m fun r=>k nw r)
        w)
     (Bool.rec (n4 tt ws) (n5 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l4 v (nw::a::b::r)))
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
 A3 ls y za l2
def O3 (j i k g e nk:ℕ) (f:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=g8 ws;let d:=succ nk;Bool.rec (Bool.rec false (P1 ws fun h l0=>Bool.rec false (Bool.rec (N9 j k g e d sz ls pz f ws l0 [] 0) (H4 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v6 i ws)
def O8 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=g8 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (X2 ws fun d l2=>Bool.rec (C1 h j g d ls pz true i ws ws []) true (I8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (V7 ws fun d l1d=>Bool.rec (C1 h j g d ls pz true i ws ws []) true (E8 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (V7 ws fun d m=>Bool.rec (C1 h j g d ls pz false i ws ws []) true (I7 h j g f d ls pz k ws m)) (beq sz e)) (P1 ws fun d l0=>Bool.rec false (H4 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v6 l ws)
def w6 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>v6 d ws,fun _ _ ws=>v6 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>v7 false d f ws,fun _ _ ws=>v7 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>y6 false h d f ws,fun _ _ ws=>y6 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun ih0 ih1=>(O3 h d i g e (succ (succ k2)) ih0,O8 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W H):ac:=if nb then (w6 g d e h f k).2 ls pz ws else (w6 g d e h f k).1 ls pz ws
lemma M5 (f e g h d k:ℕ) :
  w6 f e g h d (k+3) =
   (O3 f e h d (shiftRight d 4) (k+2)
    (w6 f e g h d (k+2)).1,
    O8 f e h d (shiftRight d 4) (k+2)
    (w6 f e g h d (k+2)).1
    (w6 f e g h d (k+2)).2):=by
 rfl
def A6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H):W i1:=if chkT then (if beq (c0 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j7 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H)
  (a b:H) (sa sb pmCut:ℕ) (r u:W H) (h:ac):W i1 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i0 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n5 v tt ws else n4 tt ws) then [] else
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
 let nw:H:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c0 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A6 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A8 g other j n a.s0 a.a0)
  then A6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A8 g other j n b.s0 b.a0)
  then A6 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H) (a:H) (sa:ℕ) (j:W H) :
  W H->W H->ℕ->W i1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  j7 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j7 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i2 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W i1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  j9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i2 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E1 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W H) (a:H) (f:ℕ) (r k:W H):W i1 :=
 let tt:=xor h a.tt
 if !A7 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !u4 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:H:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c0 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W i1
 | [],_,_=>[]
 | a::post,h,d =>
  E1 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u5 (f g e nk:ℕ) (p:ac×i1):W (ac×i1) :=
 let sz:=g8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c0 false p.2.ws) g then
   (i2 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i2 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m3 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H) (f:i1->ac) :
  (A6 d chkT chkS ls pz c).any f =
   if chkT then (beq (c0 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l4 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A6;cases chkT<;>cases chkS<;>cases beq (c0 false c) d<;>cases l4 d c<;>simp
lemma L9 (nw a b:H) (e f d:W H) :
  c0 false (nw::a::b::e4 e f d) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m5,o4,z6,U7,e6,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c0 false e).testBit r<;>cases (c0 false f).testBit r<;>cases (c0 false d).testBit r<;>rfl
lemma z3 (nw a:H) (e f d:W H) :
  c0 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 simp only[e4,m5,o4,z6,U7,e6,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c0 false e).testBit r<;>cases (c0 false f).testBit r<;>cases (c0 false d).testBit r<;>rfl
lemma Sf (o l e d ls pz:ℕ) (j:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (k:ℕ) (m n f:W H) :
  (Bool.rec false
   (H0 l e (shiftRight e 4) pz j ws a b k (a6 f) m n (q8 f) (land a.tt b.tt))
   (i0 ls a.tt b.tt (land a.tt b.tt))) =
  (j7 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold H0 i8 j7 e4;simp only[g2,k4,T9,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor k (c0 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n4 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n4 (land a.tt b.tt) ws<;>simp[i,g,m4]
lemma Sm (g m e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (l:ℕ) (n o f:W H) :
  (Bool.rec false
   (H3 g m e (shiftRight e 4) pz k ws a b l (a6 f) n o (q8 f) (lor a.tt b.tt))
   (i0 ls a.tt b.tt (lor a.tt b.tt))) =
  (j7 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H3 i9 j7 e4;simp only[g2,k4,T9,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor l (c0 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n5 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n5 g (lor a.tt b.tt) ws<;>simp[j,i,m4]
lemma M9 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) :
  ∀ m g n,
   H4 i l d (shiftRight d 4) ls pz f ws (q8 m) g n =
    (i2 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (H3 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i0 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (H0 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i0 ls a.tt b.tt tt)))
    (q8 m) k j =
   (j9 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (H3 i l d (shiftRight d 4) pz f ws a b j (a6 h) g k (q8 h) tt) (i0 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (H0 l d (shiftRight d 4) pz f ws a b j (a6 h) g k (q8 h) tt) (i0 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[j9,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f2];simpa only[e4,bd] using Sf i l d e ls pz f ws a b j g k h
   . congr 1;rw[f2];simpa only[e4,bd] using Sm i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold H4
  change Bool.rec (motive:=fun _=>ac) (H4 i l d (shiftRight d 4) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i2,e6,aq];congr 1;exact o a g q [] n
lemma Da (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (y:sz<=e) :
  ∀ r i n,
   N9 h o d (shiftRight d 4) e sz ls pz l ws (q8 r) i n =
    (i2 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:H) (j:ℕ) (i k f:W H),
   (Bool.rec false
    (h7 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (h7 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h7 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E2 h o d (shiftRight d 4) e sz pz l ws g a b j (a6 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i0 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j7 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E2 i8 i9 j7 e4
  simp only[f2,g2,A5,k4,T9,m5,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i0 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n4 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m3,m4,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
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
        cases n5 h (lor a.tt b.tt) ws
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
  conv_lhs=>unfold N9
  change Bool.rec (motive:=fun _=>ac) (N9 h o d (shiftRight d 4) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i2,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (h7 (lor a.lo b.lo) fun p=>h7 (lor a.hi b.hi) fun q =>
            E2 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i0 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (h7 (land a.lo b.lo) fun p=>h7 (land a.hi b.hi) fun q =>
            E2 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i0 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (j9 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) _)) true (h7 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[j9,e6,aq,bd];congr 1
    . rw[f2];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f2];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma U9 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W H->ac) (ws:W H)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C1 i l e j ls pz d k ws o g=true ->
    (v8 i l e f sz ls pz ws o g (a6 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C1 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[v8,aq,af];rcases h with h1 | h2
  . left;unfold E1;simp only[W4,g2,k4,m5] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A7 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:u4 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A5,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m3,List.any_cons,bc,bq,p,ak,
             <- u,m5,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c0 false g) (c0 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c0 false g) (c0 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a6 (a::g)=lor (a6 g) a.s0:=by
     change a.s0|||a6 g=a6 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev G0 (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev K6 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev K5 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev J0 (ls:ℕ) (doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I9 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (a:H) (pre:W H) (l:e5) (mid:W H) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev P5 (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (G0 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev P6 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (K5 ls doAnd doOr a pre rest [] pre1 pre0) (K6 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (G0 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev P7 (ls:ℕ) (doAnd doOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac) (l:e5) (pre:W H) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (J0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma N3 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W H->ac) (ws:W H)
  (p u:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i0 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) (land a.tt b.tt)=true ->
   (j7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i0 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) (lor a.tt b.tt)=true ->
   (j7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A3 ls p u (f3 ws)=true ->
   (i2 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:H) (xs:W H),lor (b4 xs) x.s1=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s1=x.s1|||b4 xs;exact bl _ _
 have t:∀ (x:H) (xs:W H),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have j:∀ (d e:W H) (b:H),lor (lor (b4 d) (b4 e)) b.s1=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s1=b4 d|||(b.s1|||b4 e);rw[bk,bl (b4 e) b.s1]
 have q:∀ (d e:W H) (b:H),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A3;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   G0 p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>u a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) tt)) true (h7 (land a.tt b.tt) fun tt=>p a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) tt)=true at h;rw[e8,e8,f2,f2,af,af] at h;simp only[j9,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K6 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j9,e6,aq,af];rcases h with h1 | h2
   . simp only[f2,g2,A5] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K5 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j9,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g2] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (U5 a.tt b.tt);exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   J0 ls u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[j9,e6,aq,af];rcases h with h1 | h2
   . simp only[f2,g2] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I9 ls p u a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[j9,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f2,g2] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f2] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (U5 a.tt b.tt);exact zf a b d e f l (o7 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   P5 p u (f3 g) d (b4 d) (a6 d)=true ->
   (i2 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i2,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   P6 ls p u (f3 g) d (b4 d) (a6 d)=true ->
   (i2 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i2,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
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
   P7 ls p u (f3 g) d (b4 d) (a6 d)=true ->
   (i2 v z o true k sz ls pz ws g d (b4 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i2,e6,aq,af];rcases h with h1 | h2
   . left;have z2:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i2,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma M4 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W H->ac) (ws:W H)
  (zy:(ws.map H.tt).Nodup)
  (q w:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b4 d) (b4 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) (lor a.tt b.tt)=true) :
  (i2 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A3 ls q w (f3 ws)=true:=by
 have n:∀ (x:H) (xs:W H),lor (b4 xs) x.s1=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s1=x.s1|||b4 xs;exact bl _ _
 have v:∀ (x:H) (xs:W H),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have j:∀ (d e:W H) (b:H),lor (lor (b4 d) (b4 e)) b.s1=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s1=b4 d|||(b.s1|||b4 e);rw[bk,bl (b4 e) b.s1]
 have r:∀ (d e:W H) (b:H),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A3;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   G0 q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>w a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) tt)) true (h7 (land a.tt b.tt) fun tt=>q a b (lor (b4 d) (b4 e)) (b4 f) (lor (a6 d) (a6 e)) (a6 f) d e (f3 f) tt)=true;rw[e8,e8,f2,f2,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K6 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2,A5];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o7 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (U1 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f2,g2,A5];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K5 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Cr a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   J0 ls w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o7 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (U1 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b4 d) (b4 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I9 ls q w a d (f3 g) e (lor (b4 d) (b4 e)) (lor (a6 d) (a6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j9,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f2,g2];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o7 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Cr a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f2] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i2 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P5 q w (f3 g) d (b4 d) (a6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i2,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i2 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P6 ls q w (f3 g) d (b4 d) (a6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i2,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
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
   (i2 z z2 p true l sz ls pz ws g d (b4 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   P7 ls q w (f3 g) d (b4 d) (a6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i2,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i2,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:b4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:a6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map H.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma M6 (ck:H->ac) (ls:ℕ)
  (n o:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac)
  (fAnd fOr:H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b4 h) d e (f4 ck h) tt =
   fAnd a b f (b4 h) (lor (a6 d) (a6 e)) (a6 h) d e (f3 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b4 h) d e (f4 ck h) tt =
   fOr a b f (b4 h) (lor (a6 d) (a6 e)) (a6 h) d e (f3 h) tt)
  (ws:W H) :
  w7 ls n o (f4 ck ws)=A3 ls fAnd fOr (f3 ws):=by
 have m:∀ (x:H) (xs:W H),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have k:∀ (d e:W H) (b:H),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have w:∀ d:W H,a6 d=lor (a6 d) (a6 []):=fun d=>by change a6 d=a6 d|||0;simp
 have z0:∀ a:H,a.s0=a6 [a]:=fun a=>by change a.s0=a.s0|||0;simp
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
 have q:∀ a d g e f,iF a (ck a) d (f4 ck g) e f=G0 fAnd fOr a d (f3 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f4,f3,G0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f4 ck g) e f=K6 ls fAnd fOr a d (f3 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f4,f3,K6] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f4 ck g) e f=K5 ls fAnd fOr a d (f3 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f4,f3,K5] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f4 ck g) e f=J0 ls fOr a d (f3 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f4,f3,J0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f4 ck g) e f=I9 ls fAnd fOr a d (f3 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f4,f3,I9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f4 ck g) d i=P5 fAnd fOr (f3 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,P5];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f4 ck g) d i=P6 ls fAnd fOr (f3 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f4,f3,P6];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f4 ck g) d i=P7 ls fAnd fOr (f3 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f4,f3,P7];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold w7 A3;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B5 (j e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (i f:ℕ) (k l:W H) (g:d5) (tt:ℕ) :
  D3 j e d pz h ws a b i f k l g tt =
  o8 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D3 o8;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g2]
lemma B6 (i k e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (j f:ℕ) (l m:W H) (g:d5) (tt:ℕ) :
  D6 i k e d pz h ws a b j f l m g tt =
  o9 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D6 o9;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g2]
lemma D8 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d5) (tt:ℕ) :
  W6 l e d pz h ws a ka b kb j f i k g tt =
  o8 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold W6
 cases ka<;>cases kb
 . exact B5 ..
 . simp[M7,o8,g2]
 . simp[M7,o8,g2]
 . rfl
lemma E0 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d5) (tt:ℕ) :
  X1 i m e d pz h ws a ka b kb k f j l g tt =
  o9 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold X1
 cases ka<;>cases kb
 . exact B6 ..
 . simp[M8,o9,g2]
 . simp[M8,o9,g2]
 . rfl
lemma Co (g h e d ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (l1:d5) :
  U6 g h e d ls pz f ws l1 =
  w7 ls (fun a _ b _=>D3 h e d pz f ws a b)
         (fun a _ b _=>D6 g h e d pz f ws a b) l1:=by
 unfold U6 w7;rfl
lemma S9 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {k f:ℕ} {j l:W H} {g:d5} {tt:ℕ} :
  o8 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o8 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o8;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g2]<;>tauto
lemma T0 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {l f:ℕ} {k m:W H} {g:d5} {tt:ℕ} :
  o9 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o9 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o9;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g2]<;>tauto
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
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 4) zc⟩
abbrev z8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W H->ac) (ws:W H) (isOr:ac) (a b:H) (pre mid post:W H):ac :=
 h7 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (h7 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h7 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h7 (xor zlo zhi) fun zs1 =>
    h7 (lor (lor (lor (b4 pre) (b4 mid)) (b4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:H->W H->ac):ac :=
      Bool.rec false (h7 (land zlo zs1) fun zs0=>h7 (xor zs1 zs0) fun za0=>Bool.rec (i8 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i3 mid (l7 (f3 post)) fun m=>i3 pre m fun r=>k nw r) (i9 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i3 mid (l7 (f3 post)) fun m=>i3 pre m fun r=>k nw r) isOr) (Bool.rec (n4 tt ws) (n5 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (h7 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l4 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (h7 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (h7 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Uk (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (zk:succ sz=e) :
  E8 m j d (shiftRight d 4) (a6 ws) ls pz l ws (f4 (fun _=>false) ws)=true ->
   (i2 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':H->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i0 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o9 m j d (shiftRight d 4) pz (beq (a6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b4 g) (b4 i)) (b4 f) g i (f4 ck' f) (lor a.tt b.tt)
    else o8 j d (shiftRight d 4) pz (beq (a6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b4 g) (b4 i)) (b4 f) g i (f4 ck' f) (land a.tt b.tt))=true ->
   (j7 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b4 g) (b4 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o8,o9,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f8 h;rw[e8,e8,e8,af,af,af] at h;unfold j7
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j5]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1
     first | unfold H9 at h1 | unfold I2 at h1
     obtain ⟨hf,h1⟩:=f8 h1;simp only[j5] at hb
     (first | unfold i8 at h1 | unfold i9 at h1)
     simp only[k4,m8] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f8 h2;obtain ⟨hb,h2⟩:=f8 h2;simp only[j5] at hb
     first | unfold B9 at h2 | unfold C0 at h2
     obtain ⟨zh,h2⟩:=f8 h2;obtain ⟨u,h2⟩:=f8 h2;simp only[j5] at u;obtain ⟨r,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
     (first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,m8] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=y9 j (d9 d false a b) a g i (f4 ck' f);simp only[d9,ae,↓reduceIte,m8] at hd;rw[hd] at r)
     | (have hd:=y9 j (d9 d true a b) a g i (f4 ck' f);simp only[d9,↓reduceIte,m8] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f8 h3;obtain ⟨hb,h3⟩:=f8 h3;simp only[j5] at hb
     first | unfold B9 at h3 | unfold C0 at h3
     obtain ⟨zg,h3⟩:=f8 h3;obtain ⟨u,h3⟩:=f8 h3;simp only[j5] at u;obtain ⟨r,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
     (first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,m8] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hd:=y9 j (d9 d false a b) b g i (f4 ck' f);simp only[d9,ae,↓reduceIte,m8] at hd;rw[hd] at r)
     | (have hd:=y9 j (d9 d true a b) b g i (f4 ck' f);simp only[d9,↓reduceIte,m8] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f8 h4;have z1:a6 ws=j:=beq_eq.mp zf
     first | unfold V1 at h4 | unfold V4 at h4
     obtain ⟨z0,h4⟩:=f8 h4;obtain ⟨y,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i8 at h4 | unfold i9 at h4);simp only[k4,m8] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af]
     first
     | (have hc:=(L9 (d9 d false a b) a b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(L9 (d9 d true a b) a b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:H):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':H->ac) (fA fO:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o8 j d (shiftRight d 4) pz (beq (a6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o9 m j d (shiftRight d 4) pz (beq (a6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   w7 ls fA fO (f4 ck' ws)=true ->
    (i2 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[M6 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f4 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f4 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at z
  exact N3 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j1,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j1,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E8
 cases n:beq (a6 ws) j
 . rw[v4];dsimp only;rw[Dh]
   cases ws.filter (fun w=>!m9 (xor j (0|||(0&&&f5 ws)|||e0 ws)) w) with
   | nil =>
    rw[O2];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E0];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[B5] at h;exact S9 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E0] at h;exact h) | (rw[B6] at h;exact T0 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D8] at h;exact h) | (rw[B5] at h;exact S9 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E0] at h;exact h) | (rw[B6] at h;exact T0 h))
     | cons u3 tl3 =>
      rw[Co];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B5] at h;exact S9 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact T0 h)
 . rw[O2];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Uj (l j e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) :
  I7 l j e (shiftRight e 4) (a6 ws) ls pz k ws (f4 (fun _=>false) ws)=true ->
   (i2 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I7
 cases beq (a6 ws) j
 . intro x
   rw[M6 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G8 j e (shiftRight e 4) pz k ws a b y p g i (f4 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>G9 l j e (shiftRight e 4) pz k ws a b y p g i (f4 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at x
   refine N3 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G8,G9] at h;simp only[j1] at h;obtain ⟨hb,h⟩:=f8 h;obtain ⟨z,h⟩:=f8 h;obtain ⟨m,h⟩:=f8 h;obtain ⟨n,h⟩:=f8 h;obtain ⟨hf,h⟩:=f8 h;simp only[j5] at hb m;rw[e8] at m
    (first | unfold i8 at h | unfold i9 at h);simp only[k4,m8] at h
    unfold j7
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j5,aq,bc,m3,m4,af,bq]
    first
    | (have hd:=L2 j (d9 e false a b) g i (f4 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m8] at hd;rw[hd] at n)
    | (have hd:=L2 j (d9 e true a b) g i (f4 (fun _=>false) f);simp only[d9,↓reduceIte,m8] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[O7];unfold W1;refine N3 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f8 h;rw[e8,af] at h;unfold j7
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j5]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f8 h1;simp only[j5] at hb;obtain ⟨m,h1⟩:=f8 h1;simp only[j5] at m;obtain ⟨n,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1
      (first | unfold i8 at h1 | unfold i9 at h1);simp only[k4,j1] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
      first
      | (have hd:=M2 j (d9 e false a b) g i (f3 f);simp only[d9,ae,↓reduceIte,j1] at hd;rw[hd] at n)
      | (have hd:=M2 j (d9 e true a b) g i (f3 f);simp only[d9,↓reduceIte,j1] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f8 h2;obtain ⟨z1,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2
        (first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,j1] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z3 (d9 e false a b) a g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d9 e true a b) a g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f8 h3;obtain ⟨z0,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3
        (first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,j1] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq]
        first
        | (have hc:=(z3 (d9 e false a b) b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d9 e true a b) b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Ul (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H)
  (hsz:succ sz < d) :
  I8 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f3 ws)=true ->
   (i2 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i0 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z8 m n f d sz pz k ws l a b i j e=true ->
   (j7 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b4 i) (b4 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z8,ae,↓reduceIte] at g h;rw[f2] at h;obtain ⟨z,h⟩:=f8 h;rw[f2,f2,f2,f2,e8,e8,e8,af,af,af] at h;unfold j7
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j5]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f8 h1;obtain ⟨hf,h1⟩:=f8 h1;simp only[j5] at hb;rw[f2,f2] at h1;(first | unfold i8 at h1 | unfold i9 at h1);simp only[k4,j1] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f8 h2;simp only[j5] at hb;rw[f2] at h2;obtain ⟨y,h2⟩:=f8 h2;obtain ⟨hf,h2⟩:=f8 h2;rw[f2,f2] at h2;(first | unfold i8 at h2 | unfold i9 at h2);simp only[k4,j1] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f8 h3;simp only[j5] at hb;rw[f2] at h3;obtain ⟨x,h3⟩:=f8 h3;obtain ⟨hf,h3⟩:=f8 h3;rw[f2,f2] at h3;(first | unfold i8 at h3 | unfold i9 at h3);simp only[k4,j1] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f2] at h4;obtain ⟨q,h4⟩:=f8 h4;obtain ⟨hf,h4⟩:=f8 h4;rw[f2,f2] at h4;(first | unfold i8 at h4 | unfold i9 at h4);simp only[k4,j1] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m3,m4,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f8 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I8
 exact N3 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z8,f2,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z8,f2,↓reduceIte] using h))
lemma Tz (f i m g e k2:ℕ) (p:ac×i1) :
  j8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v6 i p.2.ws||(u5 f g e (succ (succ k2)) p).any
    (fun q=>j8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j8 u5;simp only[s,ae,↓reduceIte,aj,an,M5];unfold O3;simp only[e8,O6,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g8 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Da f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[M9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j8 u5;simp only[s,↓reduceIte,ai,ao,M5];unfold O8;simp only[e8,O6,O7,Dg,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f8 d;have hle_all:g8 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g8 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g8 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g8 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g8 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g8 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact Ul f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact U9 f g e (c0 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g8 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Uk f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m5] using hb)
           . right;exact U9 f g e (c0 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g8 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Uj f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m5] using hb)
         . right
           have y:false=ble (succ (g8 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g8 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact U9 f g e (c0 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f8 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[M9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Re (f d g i e k2:ℕ) (ps:W (ac×i1))
  (k:ps.all (fun p=>!v6 d p.2.ws)=true)
  (j:(ps.flatMap (u5 f i e (succ (succ k2)))).all
   (fun q=>!j8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v6 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Tz f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u5 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma T2 (g d f h e k2:ℕ) (rs:W i1)
  (j:rs.all (fun s=>!v6 d s.ws)=true)
  (i:(rs.flatMap (fun s=>u5 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Re g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W H):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def v9 (f d e k:ℕ) (l:W H):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c0 (!beq l.length (k+1)) l) f&&(if beq l.length k then l4 f l else true)
end FastEval
section Soundness
def I4 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,b7 x l<=1/\(b7 x l=1->P l)
structure d8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:I4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n7 lanes.length^^^w.c
lemma n3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (hw:d8 M e d w) :
  I4 w.c d.length (fun l=>g0 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p4];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W2 i g;refine ⟨h1,fun he=>(v0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d8 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t7,t6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d8 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t7,t6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma w4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d8 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t7,t6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Tc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d8 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Uy {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d8 M e d a) (hb:d8 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n7 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Uu]
 . rw[ha.hhi,hb.hhi,Us]
 . refine ⟨t5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u8 ha.hb.1,fun l hl=>?_⟩;rw[v3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=O5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7,uP (h2 he).1,vP (h2 he).2,cm]
lemma Vg {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d8 M e d a) (hb:d8 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n7 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Ve]
 . rw[ha.hhi,hb.hhi,Va]
 . refine ⟨u8 ha.ha.1,fun l hl=>?_⟩;rw[v3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=O5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t8];rcases h2 he with h | h
   . rw[uP h,bl,z5 (by rw[bn,cm])]
   . rw[vP h,z5 (by rw[bn,cm])]
lemma Uz {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:H}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d8 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d8 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Uv (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Ut (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t7,t6]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H2 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H2 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Tp {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:H} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d8 M o e a) (hb:d8 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=b7 pz l)
  (v:∀ l < e.length,b7 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:H),d8 M o e w->∀ l < e.length,¬(b7 w.a l=1/\b7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Df (U2 _) (n3 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Df (U2 _) (n3 hb).1;have x:a.c < 32^e.length:=(n3 ha).1;have hbc_lt:b.c < 32^e.length:=(n3 hb).1
 have j:=T1 e.length pz (a.c&&&b.c) m (u8 x) (fun l hl=>by
  rw[v3];have:=v l hl;have:=((n3 ha).2 l hl).1;have:=((n3 hb).2 l hl).1;have:=(O5 (by omega:b7 a.c l<=1) (by omega:b7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=t5 (u8 ha.ha.1) (u8 hb.ha.1);have k:zc < 32^e.length:=t5 (t5 ha.ha.1 hb.ha.1) (u8 ha.hb.1)
   have f:∀ l < e.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Te h1 h2 h3 h4 h5 h6
    have t:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw[ha.hnc,ha.hc,H8,G5 _ _ hl,p4]
    have s:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw[hb.hnc,hb.hc,H8,G5 _ _ hl,p4]
    have z:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw[ha.hc,p4]
    have y:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw[hb.hc,p4]
    simpa[d,zc,p4,v3,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Cq e.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=t5 (u8 ha.hb.1) (u8 hb.hb.1);have k:zc < 32^e.length:=t5 (u8 ha.ha.1) (t5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Tn h1 h2 h3 h4 h5 h6
    have t:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw[ha.hnc,ha.hc,H8,G5 _ _ hl,p4]
    have s:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw[hb.hnc,hb.hc,H8,G5 _ _ hl,p4]
    have z:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw[ha.hc,p4]
    have y:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw[hb.hc,p4]
    simpa[d,zc,p4,v3,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Cq e.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Rf {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:d8 M e d a) (hb:d8 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l<=b7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v3,p4]
 . exact Ru h1 h2 h3 h4
 . exact Sg h1 h2 h3 h4
lemma Up (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Ux (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g1,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E3 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Ug (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D2 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W H} (k:∀ w ∈ ws,d8 M e i w)
  (h:i7 (e7 M) (g1 M) f nu zs (ws.map H.tt).toFinset) :
  c0 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qv (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Up M e[r].1 e[r].2) (Ux M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[n0 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[n0 (k w hw)] at j;simp[hr] at j
lemma T6 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W H} (i:∀ w ∈ ws,d8 M d f w)
  (h:i7 (e7 M) (g1 M) e 0 zs (ws.map H.tt).toFinset) :
  c0 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Qw (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E3 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n2 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n2 (i w hw)] at g;simp[hr] at g
lemma B7 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (n:(ws.map H.tt).Nodup)
  (l:∀ w ∈ ws,d8 M d g w)
  (h:i7 (e7 M) (g1 M) e nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c0 false ws=2^d.length - 1:=by
 have f:=o6 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=T5 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E3 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n2 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n2 (l w hw)] at i;simp[hr] at i
lemma S6 {M j:ℕ} {d:W (ℕ×ℕ)}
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o6 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=T5 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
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
              . subst v;rcases Ug M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o6 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=T5 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E3 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Cj {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W H) (h:∀ w ∈ ws,d8 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map H.tt).toFinset) (hS:S ⊆ (ws.map H.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l4 (2^e.length - 1) ws=true:=by
 rw[H6,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e0 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n2 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[n0 (h w hw)];simp[hr,l.1,l.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[w4 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[n0 (h w hw)];simp[hr,m.1,m.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=G6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m9;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Sk,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x4;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x4;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[w4 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x4 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x4 at n;split_ifs at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
       . rw[w4 (h w hw)] at n;simp[hr] at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
lemma T3 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (m:(ws.map H.tt).Nodup)
  (j:∀ w ∈ ws,d8 M f l w)
  (h:i7 (e7 M) (g1 M) d nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l4 (2^f.length - 1) ws=true:=by
 have g:=o6 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B7 hp m j h (Nat.le_refl _) (by omega);refine Cj ws j (ws.map H.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m1,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n2 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    S6 hp zs nu (ws.map H.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Cj ws j R S hR hS n q
lemma Sl {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:H} {r:W H} (z0:((nw::r).map H.tt).Nodup)
  (s:∀ w ∈ nw::r,d8 M d p w)
  (h:i7 (e7 M) (g1 M) j nu zs ((nw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c0 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c0 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o6 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map H.tt).toFinset/\S ⊆ ((nw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B7 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map H.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m1,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n2 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact S6 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d8 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c0 true r).testBit i=false:=fun i hi=>by
  rw[m1];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[n0 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n2 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n2 e];simp[hi]
 . right;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[w4 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[w4 e];simp[hi]
lemma Cx {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:H} {r:W H} (z2:((nw::kw::r).map H.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d8 M d s w)
  (h:i7 (e7 M) (g1 M) j nu zs ((nw::kw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A8 (2^d.length - 1) (c0 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o6 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map H.tt).toFinset/\S ⊆ ((nw::kw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B7 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map H.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m1,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n2 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact S6 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d8 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c0 true r).testBit i=false:=fun i hi=>by
  rw[m1];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[n0 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c0 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i5,i5,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n2 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n2 f];simp[hi,p,o]
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n0 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[w4 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[w4 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n0 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[w4 e,w4 f];simp[hi]
    . rw[w4 e,n2 f];simp[hi]
    . rw[n2 e,w4 f];simp[hi]
    . rw[n2 e,n2 f];simp[hi]
 unfold A8;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma T7 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (j:(ws.map H.tt).Nodup)
  (h:i7 (e7 M) (g1 M) d nb.toNat zs (ws.map H.tt).toFinset) (s:zs.length<=1) :
  v7 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=M1 j h;simp[v7,ha]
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
     . rcases hz.1 with he | he<;>simp[v7,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v7,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[v7,e8,af,beq_eq,i5];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map H.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=M1 j hs';simp only[g1,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v7,e8,hx,t]
lemma Cs {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (qf:(ws.map H.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i7 (e7 M) (g1 M) e nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length<=2) :
  y6 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=T7 qf h h1
   cases ws with
   | nil=>simp[v7] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y6,v7] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v7,e8,af,beq_eq] at zw;simp only[y6,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v7] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o6 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 i4,
      za.toNat+o.toNat<=nb.toNat /\
      q6 (e7 M) (g1 M) za (ws.map H.tt).toFinset z1 s1 /\
      q6 (e7 M) (g1 M) o s1 z2 i4/\i4={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i4,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨i4,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i4,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i4,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i4,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i4,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i4,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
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
       simp only[y6,e8,af,beq_eq,h9,i5];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[y6,e8,af,beq_eq,h9,i5,r9];rcases zn with he | he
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
        simp only[y6,e8,af,beq_eq,h9,i5,r9];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[y6,e8,af,beq_eq,h9,i5]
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
def g9 (ws:W H) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma Rm {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (k:(ws.map H.tt).Nodup) (i:∀ w ∈ ws,d8 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g9 ws l<=((ws.map H.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d8 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n3 g).2 l hl;simp only[g9,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map H.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g0 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g9 at iht;omega
  . have n:b7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q7 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W H):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b7 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n1 (e7 e) (g1 e) u un (f e) av /\
   (∀ w ∈ ws,j6 e av (w.tt&&&e)) /\
   b7 pz l+lb_l+g9 ws l=16+u+k
lemma Rx {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W H}
  (h:q7 d e k nu2 pz ws) (hle:f<=nu2) :
  q7 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D4 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W H}
  (z2:(ws.map H.tt).Nodup) (y:∀ w ∈ ws,d8 M n d w)
  (j:q7 avM_fn d k nu pz ws)
  (z0:i7 (e7 M) (g1 M) e nu zs (ws.map H.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f6 d.length=f6 d.length:=by
 rw[u9 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map H.tt).toFinset,j6 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=By f q o zs nu (ws.map H.tt).toFinset av z0 i;have g:=Cw r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (H5 g (by omega) z)
 have hfc:=Rm z2 y hl;omega
lemma Ri {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W H} {a b:H} :
  ∀ (l1 j:W H) (e:ℕ) (f:W H) (c:i1),
   (c ∈ j7 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c0 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ j7 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c0 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ j9 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j9,bp,List.reverse_nil,A0,i5,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j9,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,o4,i5,bk] using hc
lemma Rj {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W H} {a b:H} :
  ∀ (l0 i:W H) (e:ℕ) (l1 f:W H) (c:i1),
   (c ∈ j7 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c0 d l0)) (c0 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j7 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c0 d l0)) (c0 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i2 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i2,bp,List.reverse_nil,A0,i5,cs] at hc ⊢;left;exact Ri l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i2,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,o4,i5,bk] using hc
lemma Sq {i j g:ℕ} {f sz ls pz:ℕ} {ws:W H} {a:H} :
  ∀ (l0 h:W H) (d:ℕ) (e:W H) (c:i1),
   c ∈ E1 i j g f sz ls pz ws a (lor d (c0 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v8 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v8,bp,List.reverse_nil,A0,i5,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v8,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o4,e6,i5,bk] using hc
lemma Di {l1 l2:W H} (hp:l1.Perm l2) (l:ℕ):g9 l1 l=g9 l2 l :=
 (hp.map _).sum_eq
lemma Qu {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W H} {a b nw:H} (m:ac)
  (j:d8 M zh e a) (n:d8 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q7 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=b7 pz l)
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
  q7 y e k nu pz' qd /\
  (z0 < 32^e.length/\∀ l < e.length,b7 z0 l<=30 /\
   b7 z0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have g:=n3 j;have h:=n3 n;have zn:a.c&&&b.c < 32^e.length:=u8 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t5 (t5 j.ha.1 n.ha.1) (u8 j.hb.1)
  . exact t5 (u8 j.ha.1) (t5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v3,p4]
  . exact Sy h1 h2 h3 h4
  . exact Td h1 h2 h3 h4
 have zg:∀ l < e.length,b7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v3];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (O5 h1 h2).1
 have zm:=T1 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m0 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Rf j n m
 have d:∀ l < e.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b7 (a.c&&&b.c) l<=b7 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n1 (e7 zo) (g1 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j6 zo av' (w.tt&&&zo)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g9 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b7 a.c l+b7 b.c l+g9 r l:=by
   rw[Di v l];simp only[g9,bL,da];omega
  have hsum_nwr:g9 (nw::r) l=b7 nw.c l+g9 r l:=by
   simp only[g9,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b7 a.c l=0/\b7 b.c l=0
  . rcases Cm av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ci zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:b7 (a.c&&&b.c) l=0:=by rw[v3,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ck zc ha' hb' hab' hz',?_,?_⟩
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
      . have qa:b7 (a.c&&&b.c) l=0:=by rw[v3,t.1,t.2];rfl
        omega
  . have zs:b7 a.c l=1\/b7 b.c l=1:=by omega
    have za:j6 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v0 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bo,bn,cm];exact f b p
         . rw[t8,h1,bl,z5 (by rw[bn,cm])];right;left;rfl
     . rcases (v0 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bn,cm];exact f a q
         . rw[t8,h1,z5 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Sx zz zy).2 zs;rw[v3] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::b::r) l=b7 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::a::r) l=b7 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m0 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g9 (nw::a::b::r) l=b7 a.c l+b7 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Rb {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W H} {a nw:H}
  (zd:d8 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g1 M a.tt)
  (v:ws.Perm (a::r))
  (n:q7 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=b7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q7 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,b7 z l<=30/\b7 z l=b7 pz l - b7 a.c l):=by
 have g:=n3 zd
 have e:=m0 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n1 (e7 z1) (g1 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j6 z1 av' (w.tt&&&z1)) /\
    b7 (pz - a.c) l+lb_l+g9 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b7 a.c l+g9 r l:=by
   rw[Di v l];simp only[g9,bL,da]
  have hsum_nwr:g9 (nw::r) l=b7 a.c l+g9 r l:=by
   simp only[g9,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Cn (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ci t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Cl t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':b7 a.c l=1:=by omega
    have q:j6 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,H2 (y _ zb)];rcases (v0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m0 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g9 (nw::a::r) l=b7 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma T4 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z1:∀ w ∈ ws,d8 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v8 M (2^d.length - 1) i g sz ls pz ws n f (a6 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C1 M (2^d.length - 1) i (a6 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v8,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C1 M (2^d.length - 1) i (a6 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold E1 at h1
    cases hp':A7 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':u4 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m3,List.any_cons,bc,bq,z,ak,<- ze,m5,af] at h1;simp only[W4,g2,A5,k4,m5]
    have p:beq (lor (c0 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c0 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m1,n0 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n2 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c0 false f) (c0 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c0 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i5,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i5,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c0 false ws|||a.s1=((c0 false f|||c0 false m)|||a.a0)|||a.s0:=by
         rw[y,z6,U7,o4,<- Tc o];apply aw;intro j;simp only[au,e6]
         cases (c0 false f).testBit j<;>cases (c0 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a6 (a::f)=lor (a6 f) a.s0:=by
     change a.s0|||a6 f=a6 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma L4 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=b7 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,b7 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,b7 c l<=1)
  (h1:beq (land (sub pz δ) (f6 L)) (f6 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f6 L)) (f6 L)=true) :
  beq (land (sub pz c) (f6 L)) (f6 L)=true:=by
 have d:=m0 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=b7 (pz - δ) l :=
  (u9 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=m0 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=b7 (pz - δ - c) l :=
  (u9 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=m0 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u9 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Cp {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,b7 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,b7 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,b7 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,b7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,b7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i5,h9,p4,v3];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma O4 {M:ℕ} {e d:W (ℕ×ℕ)} {w:H} (hw:d8 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,b7 w.nc l<=1:=by
 have hc:=n3 hw;have h1:n7 d.length < 32^d.length:=U2 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H8,G5 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b7 w.c l<;>decide
lemma Cf {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W H} {a b:H} (f:ac)
  (k:∀ w ∈ ws,d8 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a6 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i5,h9,r9,au,ar,ay] at g;rw[<- g]
 cases d:(a6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=true:=by
     rw[m5,m1,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=true:=by
     rw[m5,m1,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i5,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Sv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i5,r9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Sw {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i5,r9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma N1 {ws e f d:W H} {a b w:H}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma M0 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W H} {a b k:H} {isOr:ac}
  (l:∀ w ∈ ws,d8 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c0 false (d9 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  a6 ws=2^d.length - 1:=by
 rw[m5];have ha:d8 M d f a:=l a (g ▸ by simp)
 have hb:d8 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m1]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c0 false (d9 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m1,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Sv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,N1 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n2 (l w hw)];simp[hr]
lemma Qo (ws:W H) (r:ℕ) :
  (e0 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e0,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e0,au,ar,af,ah,V3,bz,ih];constructor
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
  (zt:(ws.map H.tt).Nodup) (zh:∀ u ∈ ws,d8 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m9 ((2^e.length - 1)^^^e0 ws) w=false) :
  l4 (2^e.length - 1) (d9 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d8 M e q a:=zh a (z ▸ by simp)
 have hb:d8 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=N1 z t;have s:d8 M e q w:=zh w zc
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
  rw[Qo] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G6 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d9 n p a b).s1.testBit r=false:=by
   cases h:(d9 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Sw ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d9 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (N1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (N1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m9 (o^^^e0 g) w=false:=by
  unfold m9 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e0 ws) f) 0=false->beq (land (o^^^e0 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e0 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e0 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e0 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n0 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e0 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e0 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H6]
 have zf:g.all (m9 (o^^^e0 g))=false:=by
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
lemma Bz {ws:W H} (d:(ws.map H.tt).Nodup)
  {x y:H} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Rw {ws l n j:W H} {a b u1 u2:H}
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
   have s:P a=true:=by rw[<- Bz g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Bz g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Rv {ws k l i:W H} {a b u1 u2 u3:H} {us:W H}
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
lemma Ta {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W H->ac) (ws:W H)
  (ze:(ws.map H.tt).Nodup) (za:∀ w ∈ ws,d8 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=b7 pz l)
  (qm:succ sz=j) :
  (i2 M (2^zd.length - 1) (f6 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E8 M (2^zd.length - 1) (f6 n.length) (shiftRight (f6 n.length) 4) (a6 ws) ls pz t ws (f4 (fun _=>false) ws)=true:=by
 let e:=f6 n.length;let k:=2^zd.length - 1;let ck (w:H):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':H->ac) (m:ac) (f:H->H->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l4 k (d9 e m a b::a::e4 g i d)=true \/
    l4 k (d9 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (j7 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b4 g) (b4 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o9 M k e (shiftRight e 4) pz (beq (a6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b4 g) (b4 i)) (b4 d) g i (f4 ck' d) (lor a.tt b.tt)
    else o8 k e (shiftRight e 4) pz (beq (a6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b4 g) (b4 i)) (b4 d) g i (f4 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,b7 a.c l<=1:=⟨(n3 q).1,fun l hl=>((n3 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,b7 b.c l<=1:=⟨(n3 p).1,fun l hl=>((n3 p).2 l hl).1⟩;have hδ_and:=Cp ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (O4 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (O4 q);have hδ_or:=Cp ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (O4 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (O4 q)
  cases m<;>(
   unfold j7 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j5] at h
   first
   | (
    cases u:i0 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n4 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases u:i0 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n5 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨u,?_⟩;simp only[o8,o9,ae,↓reduceIte];apply f9 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j5] at hb;apply f9 hb
     first | unfold H9 | unfold I2
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m8];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[d9] using zg))
     have qo:ck a=true:=by
      first
      | exact L4 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact L4 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f9 (by simp[qi,qo]);simp only[<- j5] at hb;apply f9 hb
     first | unfold B9 | unfold C0
     apply f9 zx;simp only[<- j5] at zq;apply f9 zq
     first
     | (have hd:=y9 k (d9 e false a b) a g i (f4 ck' d);simp only[d9,ae,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d9 e true a b) a g i (f4 ck' d);simp only[d9,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m8];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[d9] using zg))
     have qn:ck b=true:=by
      first
      | exact L4 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact L4 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f9 (by simp[qi,qn]);simp only[<- j5] at hb;apply f9 hb
     first | unfold B9 | unfold C0
     apply f9 zv;simp only[<- j5] at zq;apply f9 zq
     first
     | (have hd:=y9 k (d9 e false a b) b g i (f4 ck' d);simp only[d9,ae,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d9 e true a b) b g i (f4 ck' d);simp only[d9,↓reduceIte,m8] at hd;rw[<- hd] at zg)
     apply f9 zg;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m8];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(L9 (d9 e false a b) a b g i d).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Cf false za zn zm (beq_eq.mp zl);have zo:beq (a6 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold V1;apply f9 zw;rw[y] at zl;apply f9 zl)
     | (have hc:=(L9 (d9 e true a b) a b g i d).symm;simp only[d9,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Cf true za zn zm (beq_eq.mp zl);have zo:beq (a6 ws) k=true:=beq_eq.mpr y;apply f9 zo;unfold V4;apply f9 zw;rw[y] at zl;apply f9 zl)
     apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m8];exact hn)
 have r:∀ (ck':H->ac) (f:H->H->ac)
   (fA fO:H->ac->H->ac->ℕ->ℕ->W H->W H->d5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l4 k (d9 e m a b::a::e4 g i d)=true \/
     l4 k (d9 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o8 k e (shiftRight e 4) pz (beq (a6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o9 M k e (shiftRight e 4) pz (beq (a6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i2 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   w7 ls fA fO (f4 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[M6 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f4 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f4 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
  exact M4 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j1,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j1,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E8 M k e (shiftRight e 4) (a6 ws) ls pz t ws (f4 (fun _=>false) ws)=true;unfold E8
 cases zb:beq (a6 ws) k
 . rw[v4];simp only[Nat.zero_or,Nat.zero_and,r9];rw[Dh]
   cases hf:ws.filter (fun w=>!m9 (k^^^e0 ws) w) with
   | nil =>
    rw[O2];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E0];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l4 k (d9 e m a b::a::e4 g i d)=true \/
        l4 k (d9 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m9 (k^^^e0 ws) w):=by rw[hf];simp
      have zs:=D5 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m9 (k^^^e0 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D1 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D1 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D8,B5];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E0,B6];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l4 k (d9 e m a b::a::e4 g i d)=true \/
         l4 k (d9 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Rw ze o (fun w=>!m9 (k^^^e0 ws) w) hf qj;have zh:m9 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D1 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D1 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D8,B5];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E0,B6];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l4 k (d9 e m a b::a::e4 g i d)=true \/
         l4 k (d9 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Rv ze o (fun w=>!m9 (k^^^e0 ws) w) hf;have zh:m9 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D1 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D1 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Co];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B5];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) v
 . rw[O2];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Sz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W H->ac) (ws:W H)
  (ze:(ws.map H.tt).Nodup) (z0:∀ w ∈ ws,d8 M n za w) :
  (i2 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I7 M (2^n.length - 1) guard (shiftRight guard 4) (a6 ws) ls pz m ws (f4 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I7
 cases z1:beq (a6 ws) l
 . rw[M6 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G8 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f4 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G9 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f4 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
   refine M4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j5] at h
    first
    | (
     cases e:i0 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n4 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i0 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n5 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G8 | unfold G9
    simp only[j1];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j5] at hb;apply f9 hb;apply f9 g;simp only[<- j5] at o;rw[<- e8] at o;apply f9 o
      first
      | (have hd:=L2 l (d9 guard false a b) i j (f4 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m8] at hd;rw[<- hd] at p)
      | (have hd:=L2 l (d9 guard true a b) i j (f4 (fun _=>false) f);simp only[d9,↓reduceIte,m8] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,m8];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a6 ws=l:=by
       first
       | exact M0 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact M0 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a6 ws=l:=by
       first
       | exact M0 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact M0 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[O7];unfold W1;refine M4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j5] at h
    first
    | (
     cases e:i0 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n4 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    | (
     cases e:i0 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n5 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m3,m4,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f9 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j5] at hb;apply f9 hb;simp only[<- j5] at o;rw[<- e8] at o;apply f9 o
      first
      | (have hd:=M2 l (d9 guard false a b) i j (f3 f);simp only[d9,ae,↓reduceIte,j1] at hd;rw[<- hd] at p)
      | (have hd:=M2 l (d9 guard true a b) i j (f3 f);simp only[d9,↓reduceIte,j1] at hd;rw[<- hd] at p)
      apply f9 p;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j1];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d9 guard false a b) a i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d9 guard true a b) a i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zd;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j1];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d9 guard false a b) b i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d9 guard true a b) b i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply f9 k;apply f9 zc;apply f9 hf;(first | unfold i8 | unfold i9);simp only[k4,j1];exact hn)
lemma Tb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z0:(ws.map H.tt).Nodup) (hsz:succ sz < d) :
  (i2 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I8 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f3 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j7 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b4 j) (b4 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i0 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z8 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j7 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j5] at h
   first
   | (
    cases f:i0 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n4 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   | (
    cases f:i0 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n5 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m3,m4,af] at h)
   refine ⟨f,?_⟩;simp only[z8,ae,↓reduceIte];rw[f2];apply f9 n;rw[f2,f2,f2,f2,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j5] at hb;apply f9 hb;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j1];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j5] at hb;apply f9 hb;rw[f2];apply f9 z;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j1];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j5] at hb;apply f9 hb;rw[f2];apply f9 y;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j1];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f2];apply f9 r;apply f9 hf;rw[f2,f2]
     (first | unfold i8 | unfold i9);simp only[k4,j1]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f9 z1 hn)
 unfold I8
 exact M4 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z8,f2,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z8,f2,↓reduceIte] using hd⟩)
lemma Su {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i1)
  (p:(st0.ws.map H.tt).Nodup) (g:∀ w ∈ st0.ws,d8 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=b7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v6 target st0.ws||(u5 M (2^pairs.length - 1) (f6 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j8 M target f (2^pairs.length - 1) (f6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j8 M target f (2^pairs.length - 1) (f6 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g8 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w9];exact ble_eq.mpr t
 cases nb
 . unfold j8 u5;simp only[ae,↓reduceIte,aj,an,M5];unfold O3;simp only[g2,A5,O6,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c0 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g8 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g8 st0.ws<=succ (k+2):=by
          rw[w9] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Da M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[M9 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j8 u5;simp only[↓reduceIte,ai,ao,M5];unfold O8;simp only[g2,A5,O6,O7,Dg,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g8 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g8 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w9] at s
       cases j:beq (g8 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w9,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g8 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w9,beq_eq.mpr he] at i;cases i
           have x:succ (g8 st0.ws) < succ (k+2):=by rw[w9];omega
           rcases d with hb | hu
           . left;exact Tb M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m5];exact T4 (f6 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w9];omega) (ble_eq.mpr (by rw[w9];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g8 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m5];exact Ta (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m5];exact T4 (f6 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w9];omega) (ble_eq.mpr (by rw[w9];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g8 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m5];exact Sz (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g8 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g8 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m5];exact T4 (f6 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c0 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[M9 M (2^pairs.length - 1) (f6 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Ts {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (xh:(ws.map H.tt).Nodup) (xd:∀ w ∈ ws,d8 M n f w)
  (qz:q7 qj f (k+3) nb.toNat pz ws)
  (yh:n6 (e7 M) (g1 M) y nb.toNat ls zs (ws.map H.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map H.tt≠[y]) :
  ∃ (c:i1) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c0 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i2 M (2^n.length - 1) (f6 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i2 M (2^n.length - 1) (f6 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v8 M (2^n.length - 1) (f6 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
    q7 qj f (k+2) nb'.toNat c.pz c.ws /\
    n6 (e7 M) (g1 M) y nb'.toNat c.ls zs' (c.ws.map H.tt).toFinset:=by
 have u3:=o3 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=M1 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f6 f.length
  have qx:∀ l < f.length,16<=b7 pz l :=
   (u9 f.length pz qz.1).mp (D4 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i7 (e7 M) (g1 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W H),
    (m.map H.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
    (m.map H.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A6 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A6;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=T3 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B7 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=o3 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o6 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg H.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:H} {l0 l1 t:W H},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map H.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n6 (e7 M) (g1 M) y nu_out z zs' (insert z g) ->
      (∀ m:W H,(m.map H.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
       (m.map H.tt).toFinset=insert z g->c0 d m=z0) ->
      ∃ c ∈ i2 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
        q7 qj f (k+2) nu_out c.pz c.ws /\
        n6 (e7 M) (g1 M) y nu_out c.ls zs' (c.ws.map H.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=o3 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map H.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map H.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map H.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d8 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d8 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d8 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:u4 M z ws=true :=
      De z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:i0 ls a.tt b.tt z=true:=Uw ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n7 f.length^^^zc;let nw:H:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d8 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Uy zg qe
      . subst zw;exact Vg zg qe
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=Qu (nw:=nw) e zg qe zw rfl hz' ze (Rx qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map H.tt).Nodup/\(∀ w ∈ m,d8 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':q7 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D4 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[u9 f.length zd zn];intro l hl;have xs:=(u9 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b7 zi l<=b7 zd l:=by
       rw[zq];have zt:=n3 zg;have qs:=n3 qe
       have yx:∀ j < f.length,15<=b7 zd j:=by
        intro j hj;have hq:b7 zd j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(n3 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m0 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yx j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(m0 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ye:=m0 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yx j hj;have:=(zt.2 j hj).1;omega)
         have ui:=m0 f.length (zd - a.c) b.c ye.1 qs.1 (fun j hj=>by
          rw[ye.2 j hj];have:=yx j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ui.2 l hl,ye.2 l hl];omega
      omega
     have yk:c0 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d t)=c0 d r:=by
      simp[r,z6,bk]
     have yz:⟨z,zi,m⟩ ∈ j7 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c0 d l0)) (c0 d l1)) r t e:=by
      unfold j7
      have hpor':i0 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i5,<- zw] using yq
      have hfr':(if e then n5 M z ws else n4 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ra yt
       . exact Rh yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Tp ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d t)) (if d then xg else xt) =
        e6 d nw|||c0 d r:=by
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
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by
       have uh:gd>>>4=n7 f.length:=Ry f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xu,xz,xg,xt,uf,za,zb,zc,znc,uh]
      have u2:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have y1:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have y2:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xy:lor (lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c0 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,h9,i5,r9] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c0 d r) z0=true:=by simpa[beq_eq,o4] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (c0 d r) nw.s0) z0||beq (lor (c0 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Sl hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c0 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i5,<- yk,o4,o4];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c0 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A8 z0 (c0 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Cx hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c0 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i5,<- yk,o4,o4];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c0 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A8 z0 (c0 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Cx hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,qg,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xv:⟨z,zi,m⟩ ∈ i2 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ i2 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Rj l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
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
    . have xf:c0 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact T6 hp xd u3
         | true=>simp at hnb0
       . exact B7 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n6 (e7 M) (g1 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb H.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Rd zl ud
      have qr:∀ (m:W H),(m.map H.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
        (m.map H.tt).toFinset=insert z g->c0 false m=z0:=fun m _ u zh =>
       T6 hp u (zh ▸ o3 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=Ds xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Dp M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
    . have ul:nb=true:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst ul
      have xe:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=Ds xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>D2 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Dp M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D2 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n6 (e7 M) (g1 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=o3 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o6 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb H.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:u4 M z ws=true :=
      De z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:A7 ls a.tt z=true:=Ui ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map H.tt:=(bf.mp xr).1;have qf:(r.map H.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d8 M n f a:=xd a ym;have qd:∀ w ∈ r,d8 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d8 M n f nw:=by
      subst qy;exact Uz (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have xi:=Rb (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map H.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map H.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d8 M n f w:=by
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
      rw[u9 f.length (pz - a.c) zn];intro l hl;have xs:=(u9 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=n3 zg
        have ye:=m0 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:c0 false m=z0:=T6 hp u (zh ▸ qu)
     have zz:lor (lor 0 (c0 false l0)) (c0 false t)=c0 false r:=by
      simp[r,z6]
     have um:⟨z,zi,m⟩ ∈ E1 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c0 false l0)) r t:=by
      unfold E1;have hpor':A7 ls a.tt (xor M a.tt)=true:=by simpa[r9,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':u4 M (xor M a.tt) ws=true:=by simpa[r9,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (c0 false l0)) (c0 false t)) a.a0 =
        e6 false nw|||c0 false r:=by
       rw[zz,i5,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e6 false nw|||c0 false r) z0=true:=by simpa[beq_eq,o4] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c0 false r) a.s0) z0=true:=by
         rw[beq_eq,i5,<- xk,o4,o4];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c0 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c0 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c0 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ v8 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ v8 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Sq l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
      rwa [<- qk] at yc
     have yi:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[yi,yj,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Cv {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W H),
   (ws.map H.tt).Nodup->(∀ w ∈ ws,d8 M pairs lanes w) ->
   q7 avM_fn lanes k nb.toNat pz ws ->
   n6 (e7 M) (g1 M) target nb.toNat ls zs (ws.map H.tt).toFinset ->
   zs.length<=k ->
   j8 M target (M^^^target) (2^pairs.length - 1) (f6 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=M1 e d
  cases nb<;>simp[j8,w6,Dn,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j8 w6;simp only[ae,↓reduceIte];exact T7 e (o3 d) f
   . unfold j8 w6;simp only[↓reduceIte];exact T7 e (o3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j8 w6;simp only[ae,↓reduceIte];exact Cs e (fun w hw=>(m w hw).sub) z y (o3 d) f
    . unfold j8 w6;simp only[↓reduceIte];exact Cs e (fun w hw=>(m w hw).sub) z y (o3 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o6 (o3 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=b7 pz l :=
     (u9 lanes.length pz j.1).mp (D4 t e m j (o3 d) f)
    apply Su (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map H.tt=[target]
    . left;simp[Dn,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Ts hp t e m j d f hg;unfold u5;simp only[w9]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c0 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y3 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*y3 tt rest
def y4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*y4 tt rest
lemma Rp (tt:ℕ) (d:W (ℕ×ℕ)) :
  I4 (y3 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y3;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p3];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*y3 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[p0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*y3 tt e)/32 =
       y3 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Rq (tt:ℕ) (d:W (ℕ×ℕ)) :
  I4 (y4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y4;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p3];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*y4 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[p0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*y4 tt e)/32 =
       y4 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma I1 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (o:∀ w ∈ ws,d8 M h d w) (i:ws.length<=31) :
  f7 ws < 32^d.length /\
  ∀ l < d.length,b7 (f7 ws) l=g9 ws l/\g9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g9,O1],by simp[g9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d8 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n3 k
  have j:=T1 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b7 (w.c+f7 e) l=b7 w.c l+g9 e l /\
   b7 w.c l+g9 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i6:ℕ:=36
def b8:ℕ:=68719476735
def h8:ℕ:=34976448094
lemma Uh:b8=2^i6 - 1:=by decide +kernel
lemma z7 (r:ℕ):b8.testBit r=decide (r < i6):=by
 rw[Uh,ax]
def Dt:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Vy (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y7:W (W ac):=Dt.map Vy
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def F8 (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c7 (M k:ℕ):Prop:=¬ k5 (e7 M) (g1 M) (h8&&&M) k 1 (F8 M)
def E6 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y3 w.tt d)&&beq w.b (y4 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n7 d.length) w.c)
def F9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y3 w d
 let b:=y4 w d
 let c:=lor a b
 let nc:=xor (n7 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v5:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v5 xs d else v5 xs (x::d)
lemma O0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (h:E6 M e d w=true):d8 M e d w:=by
 unfold E6 at h;simp only[ah,cj,beq_eq,h9,i5,r9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Rp w.tt d
 . rw[hb];exact Rq w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g4 (H:W (W ac)) (i:ℕ):ℕ:=x3 (H.map fun w=>w.getD i false)
lemma Th (H:W (W ac)) (i r:ℕ) :
  (H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases H[r]?<;>simp
lemma w5 (H:W (W ac)) (i r:ℕ) :
  (g4 H i).testBit r=(H.getD r []).getD i false:=by
 rw[g4,V5,Th]
lemma W0 {H:W (W ac)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma V9 {H:W (W ac)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Tj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Ti {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Dl (H:W (W ac)) (g:Gate) (r:ℕ) :
  (H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma W5 {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g4 (H.map (fun w=>step w g)) i=g4 H i:=by
 apply aw;intro r;rw[w5,w5,Dl]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[Tj (by rw[hl _ (W0 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[V9 (cy h)]
lemma Tu {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) {i:ℕ}
  (hi:L<=i):g4 H i=0:=by
 apply aw;intro r;rw[w5,cp]
 by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (W0 h)];exact hi)
 . rw[V9 (cy h)];rfl
lemma Uo {H:W (W ac)} (hN:H.length=i6) (i r:ℕ) (hr:i6<=r) :
  (g4 H i).testBit r=false:=by
 rw[w5,V9 (by omega)];rfl
lemma Dr {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x&&&b8=x:=by
 apply aw;intro r;rw[ar,z7]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
lemma Du {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x|||b8=b8:=by
 apply aw;intro r;rw[au,z7]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
def W8 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y5 {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=i6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false)) /\
   (i6<=r->z.testBit r=false)) :
  g4 (H.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w5,Dl]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=Ti (w:=H.getD r []) (g:=g);rw[hl _ (W0 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Dw:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w8 (gs:W Gate):ℕ:=(gs.filter fun g=>Dw g.op).length
lemma Qr (C:Circuit):w8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Tw {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=i6) (av:ad ℕ) (d:∀ i,j6 b8 av (g4 H i))
  (g:Gate) (hg:W8 g) :
  ∃ z,(j6 b8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 b8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g1 b8 a)) /\
   g4 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Uo hN;have m:∀ r,i6<=r->b8.testBit r=false:=fun r hr=>by rw[z7];simp;omega
 have hmk':∀ r,r < i6->b8.testBit r=true:=fun r hr=>by rw[z7];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b8,inl (inr (inl rfl)),y5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b8,inl (inr (inl rfl)),y5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 H i,inl (d i),y5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w5,GateOp.eval],hi i r⟩
  . refine ⟨g4 H i,inl (d i),y5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w5,GateOp.eval],hi i r⟩
  . refine ⟨b8^^^g4 H i,?_,y5 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b8^^^g4 H i=0
        . exact inl (inl f)
        . by_cases e:b8^^^g4 H i=b8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 H i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g4 H i&&&g4 H j,?_,y5 hl hN _ _ ?_⟩
    . by_cases f:g4 H i&&&g4 H j=0
      . exact inl (inl f)
      . by_cases e:g4 H i&&&g4 H j=b8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Dr (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Dr (hi i)];exact d i
            . by_cases he:g4 H i=g4 H j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w5,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g4 H i|||g4 H j,?_,y5 hl hN _ _ ?_⟩
    . by_cases f:g4 H i|||g4 H j=0
      . exact inl (inl f)
      . by_cases e:g4 H i|||g4 H j=b8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Du (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Du (hi i)] at e;exact absurd rfl e
            . by_cases he:g4 H i=g4 H j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w5,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b8^^^g4 H i,?_,y5 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b8^^^g4 H i=0
        . exact inl (inl f)
        . by_cases e:b8^^^g4 H i=b8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g4 H i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I5 (gs:W Gate) (H:W (W ac)):W (W ac):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma Ua (gs:W Gate) :
  ∀ H,I5 gs H=H.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro H;simp[I5]
 | cons g gs ih=>intro H;show I5 gs (H.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Ub (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,W8 g)
  (m:tgt≠0) (l:tgt≠b8) :
  ∀ (L:ℕ) (H:W (W ac)) (av:ad ℕ),(∀ w ∈ H,w.length=L)->H.length=i6 ->
   (∀ i,j6 b8 av (g4 H i))->∀ o,g4 (I5 gs H) o=tgt ->
   k5 (e7 b8) (g1 b8) tgt gs.length (w8 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=Tw hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=i6:=by simp[hN]
  have e:w8 gs<=w8 (g::gs):=by
   unfold w8;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j6 b8 av (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[W5 hl g hi];exact d i
    exact inl (B8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j6 b8 (insert z av) (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[W5 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B8 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j6 b8 (insert z av) (g4 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[W5 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w8 (g::gs)=w8 gs+1:=by
     unfold w8;rw[List.filter_cons,ite_eq_left (by simp[Dw,j])];simp
    have h:w8 (g::gs) - 1=w8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Vh:y7.length=i6:=by decide +kernel
lemma Dv:∀ w ∈ y7,w.length=12:=by decide +kernel
lemma Cy:h8≠0/\h8≠b8/\h8&&&b8=h8:=by decide +kernel
lemma Ur:(List.range 12).all (fun i =>
 let x:=g4 y7 i
 beq x 0||beq x b8||(a3.map (fun u=>land u b8)).contains x)=true:=by decide +kernel
def N6 (i j w:Nat):Nat:=L1 (Nat.pow 2 i) fun pi=>L1 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma tD (i j w:Nat):N6 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold N6;rw[X3,X3,P4,P4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Sc (i j w k:Nat) :
  (N6 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[tD]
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
def m2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>N6 i j (m2 xs w)
def U8:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (U8 xs)
lemma G7 (xs:W (Nat×Nat)) (w k:Nat) :
  (m2 xs w).testBit k=w.testBit (U8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Sc i j _ k).trans (ih _)
lemma Sa (xs:W (Nat×Nat)):Function.Injective (m2 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(U8 xs).surjective k;simpa only[G7] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Rz (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a&&&b)=m2 xs a&&&m2 xs b:=by
 apply aw;intro j;simp only[G7,ar]
lemma Si (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a|||b)=m2 xs a|||m2 xs b:=by
 apply aw;intro j;simp only[G7,au]
lemma Sb (xs:W (Nat×Nat)) (a b:Nat) :
  m2 xs (a^^^b)=m2 xs a^^^m2 xs b:=by
 apply aw;intro j;simp only[G7,ay]
lemma Rr (xs:W (Nat×Nat)):m2 xs 0=0:=by
 apply aw;intro j;simp[G7]
lemma Cc (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k5 (e7 m) (g1 m) g k nu s ->
  k5 (e7 (m2 xs m)) (g1 (m2 xs m))
   (m2 xs g) k nu (s.image (m2 xs)):=by
 let f:=m2 xs;have fi:Function.Injective f:=Sa xs;have z0:f 0=0:=Rr xs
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
      . exact bh.mpr (inl (Rz xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Si xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Sb xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l5 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k5 (e7 M) (g1 M) (h8&&&M) k 1 (l5 M A)
def A4:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A4 xs (am/2) else A4 xs (am/2)
def B (am:ℕ):W ℕ:=A4 a3 am
lemma Rt {M k:ℕ} (h:c7 M k):U M a3 k:=h
lemma Ct {M k:ℕ} (h:U M a3 k):c7 M k:=h
lemma Ue {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l5 M A ⊆ l5 M A':=by
 intro x hx;simp only[l5,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ce {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (D7 hb (Ue h))
lemma Rk {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':U M A' k):U M A k :=
 Ce (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma N5 (L:W ℕ):∀ (am a:ℕ),a ∈ A4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A4] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A4] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Qt (am:ℕ) {M k:ℕ} (h:c7 M k):U M (B am) k :=
 Ce (fun a ha=>N5 a3 am a ha) h
def Z (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l5 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n6 (e7 M) (g1 M) (h8&&&M) 1 0 zs S
lemma S5 {M K:ℕ} {A:W ℕ} (h:Z M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Sh hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Ss (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K f) (h2:Z M A K (w::f)):Z M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l5,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I6 (M:ℕ) (d:W ℕ) (l:W H):ac:=d.all (fun r=>(l.map H.tt).contains (land r M))
def l8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=u6 M d (List.range i6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v5 raw []).map (F9 e f)
def y0 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):ac :=
 let g:=u6 M d (List.range i6)
 beq (land M b8) M &&
 beq d (land h8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f6 e.length) &&
 beq j (k9 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (E6 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def c9 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u6 M d (List.range i6)
 beq (land M b8) M &&
 beq d (land h8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f6 e.length) &&
 beq i (k9 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def l9 (M d f g:ℕ):ac :=
 let e:=u6 M d (List.range i6)
 beq (land M b8) M &&
 beq d (land h8 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c4 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f6 d.length) &&
 beq f (k9 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h8 p.1) 0&&!beq (land h8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma c6 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:l9 M d e i=true)
  (hl:c4 M g h K f=true) :
  c9 M d e i g h K f=true:=by
 unfold c9;unfold l9 at hb;unfold c4 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Sn (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W H)
  (A:W ℕ) :
  y0 M d g j h i K f e A =
   (c9 M d g j h i K f &&
   decide (e.map H.tt).Nodup &&
   e.all (E6 M (u6 M d (List.range i6)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map H.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Dk:∀ (xs d:W ℕ) (y:ℕ),y ∈ v5 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v5]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[v5,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v5,ite_eq_right hc,ih,aN,aN];tauto
lemma So:∀ (xs d:W ℕ),d.Nodup->(v5 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v5,ite_eq_left hc];exact ih d h
  . rw[v5,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Vx (d e:W (ℕ×ℕ)) (w:ℕ):(F9 d e w).tt=w:=rfl
lemma Tx (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (F9 d e)).map H.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Vx]
lemma Do (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l8 M d e A).map H.tt =
   v5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tx _ _ _
lemma Tv {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E6 M d e (F9 d e y)=true:=by
 unfold E6 F9;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Dm {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:H}
  (hw:w ∈ l8 M d e A) :
  ∃ x ∈ A,w=F9 (u6 M d (List.range i6)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[l8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Dk _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma N2 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:c9 M d f j g i K e=true) :
  y0 M d f j g i K e (l8 M d e A) A=true:=by
 rw[Sn,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Do];exact So _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Dm hw;exact Tv (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l8 M d e A).map H.tt).contains (land x M))=true
   rw[Do]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Dk _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Dm hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma F {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Uf ha hl
lemma Qy {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:U M A k2):U M A k1 :=
 fun hb=>h (H5 hb d (le_refl 1))
lemma Rs {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:Z M A K req'):Z M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Qm {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  Z M A K e:=by
 intro zs S f hS _ d;exact h (D7 (H5 (Ca (o3 d)) f (le_refl 1)) hS)
lemma Dj {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W H}
  {A zu:W ℕ}
  (zr:y0 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>I6 M zu l&&v9 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n6 (e7 M) (g1 M) d 1 0 zs (l.map H.tt).toFinset) :
  Z M A K zu:=by
 unfold y0 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r9,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=u6 M d (List.range i6)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=V0 M d (List.range i6)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=h8&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map H.tt).Nodup:=by
  have ql:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d8 M i e w:=fun w hw =>
  O0 (zj w (ca.mp hw).1)
 have zq:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[l5,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n6 (e7 M) (g1 M) d 1 0 zs (l.map H.tt).toFinset:=zq ▸ qe;have htr':=o3 hpor'
 have zt:l.length<=K+1:=by
  have:=o6 htr';rw[bR za,cb] at this;omega
 have qp:=M3 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=I1 j (by omega)
 have zb:=m0 e.length (k9 K e) (f7 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q7 (fun M'=>l5 M' A) e K 1 (o - f7 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l5 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f7 l)&&&m=m:=by
  rw[qa];exact D4 (avM_fn:=fun M'=>l5 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D2 v j htr';rw[hl,A0] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z7] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,U0,I0,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:v9 zv m o K l=true:=by
  unfold v9;simp only[xj,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact D2 v j htr'
    . simp only[ai];exact B7 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact T3 v za j htr' t h
    . rfl
 have zw:I6 M zu l=true:=by
  simp only[I6,bt,h9,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>I6 M zu l&&v9 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Cd {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W H}
  {A:W ℕ}
  (zt:y0 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:v9 zn o j K f=true ->
   !j8 M d ze zn o K true 0 (sub j (f7 f)) f=true) :
  Z M A K A:=by
 unfold y0 at zt
 simp only[ah,cj,beq_eq,ble_eq,h9,r9,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=u6 M d (List.range i6)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=V0 M d (List.range i6)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (d&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=h8&&&p.1:=by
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
 have m:∀ w ∈ f,d8 M s e w:=fun w hw=>O0 (zm w hw)
 have qg:(f.map H.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[l5,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n6 (e7 M) (g1 M) d 1 0 zs (f.map H.tt).toFinset:=qg ▸ qa;have htr':=o3 hpor'
 have zu:f.length<=K+1:=by
  have:=o6 htr';rw[bR g,cb] at this;omega
 have qj:=M3 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=I1 m (by omega)
 have zc:=m0 e.length (k9 K e) (f7 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q7 (fun M'=>l5 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have xe:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l5 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xe.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f7 f)&&&o=o:=by
  rw[zj];exact D4 (avM_fn:=fun M'=>l5 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D2 r m htr';rw[hl,A0] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z7] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z7] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,U0,I0,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:v9 zn o j K f=true:=by
  unfold v9;simp only[xd,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact D2 r m htr'
    . simp only[ai];exact B7 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact T3 r g m htr' z h
    . rfl
 have h1:=Cv (avM_fn:=fun M'=>l5 M' A) qo qn r v K true 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j8 M d ze zn o K true 0 (j - f7 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Qx {M e j k g i K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ}
  (l:c9 M e j k g i K d=true)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (f:!v9 k g i K (l8 M e d A)=true) :
  Z M A K A :=
 Cd (N2 l) hL (fun h=>by rw[h] at f;exact Bool.noConfusion f)
lemma L6 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c9 M d f j g h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (l8 M d e A)),l8 M d e A⟩]:W i1).all
   (fun s=>!j8 M d f j g K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Cd (N2 k) hL (fun _=>by simpa using i)
lemma Rg {K m:ℕ}
  (d:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (h:Z b8 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n6 (e7 b8) (g1 b8) h8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=bt.mp d x (N5 a3 m x hx);simpa[ah,h9,and_assoc] using hp
 have ht:h8&&&b8=h8:=Cy.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Rk h h'
lemma a8 (am:ℕ) {M k:ℕ} (h:c7 M k):U M (B am) k:=Qt am h
lemma Bq {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:U M A k2):U M A k1:=Qy d h
lemma b9 {M k:ℕ} (h:c7 M k):U M a3 k:=h
lemma d6 {M k:ℕ} (h:U M a3 k):c7 M k:=h
lemma d4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K d) (h2:Z M A K (w::d)):Z M A K d:=Ss w hA h1 h2
lemma d0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:Z M A K req'):Z M A K d:=Rs e h
lemma k8 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):Z M A K d:=Qm d h
lemma j4 {M K:ℕ} {A:W ℕ} (h:Z M A K []):U M A K:=S5 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma J {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def P0 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Bx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ P0 M A<->x ∈ l5 M A:=by
 simp only[P0,l5,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def X (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m2 xs M) M'&&beq (m2 xs (land h8 M)) (land h8 M')&&(P0 M A).all (fun x=>(P0 M' A').contains (m2 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=true)
  (h:U M' A' k):U M A k:=by
 unfold V at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Cc xs M (h8&&&M) k 1 (l5 M A) hb;rw[hM,hT] at hb';apply h;apply D7 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Bx.mp (e x (Bx.mpr hx))
lemma U4:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A4
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (N5 xs (m/2) x e),U4 xs (m/2) d.2⟩
  . exact U4 xs (m/2) d.2
def g3 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b8) M_sub&&!beq (land h8 M_sub) 0&&!beq (land h8 M_sub) M_sub&&ble K ((A.filter (fun u=>g0 M_sub u)).length+K_sub)
lemma g6 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (z1:a3.Nodup)
  (d:g3 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  Z b8 (B m) K (B m):=by
 unfold g3 at d;simp only[ah,cj,beq_eq,ble_eq,h9] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:h8&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:h8&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:h8&&&b8=h8:=Cy.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=bt.mp p x (N5 a3 m x hx);simpa[ah,h9,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l5,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o3 k
 have g:∀ t ∈ (B m).toFinset,j6 M_sub (l5 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=By j z0 z zs 1 (B m).toFinset (l5 M_sub (B m)) y g;have q:(B m).Nodup:=U4 a3 m z1
 have f:((B m).toFinset.filter (fun w=>g0 M_sub w=true)) =
   ((B m).filter (fun w=>g0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g0 M_sub w=true)).card =
   ((B m).filter (fun w=>g0 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (H5 z2 e (le_refl 1))
def D9 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W i1
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W i1) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W i1) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l4 e l) (beq len K))
       (beq (c0 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W i1) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W i1)
       (Bool.rec (motive:=fun _=>W i1) []
        (D9 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W i1) []
       (L1 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W i1) []
         (L1 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W i1) []
           (D9 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W i1:=D9 h e K g M d (E7 true d) 0 f 0 []
lemma Tt (l1 l2:W H):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma Uc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:d8 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t7,t6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma S7 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W H} (g:∀ w ∈ ws,d8 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c0 d ws).testBit r=false:=by
 rw[m1];simp only[List.any_eq_false];intro w hw;have h1:=Uc (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Cb {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W H} (g:∀ w ∈ ws,d8 M d f w) (h:c0 false ws=2^d.length - 1) :
  c0 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m1,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m1,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[S7 g r i,ax];simp[hr]
lemma Bv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W H} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d8 M d e w) (g:∀ w ∈ ws,d8 M d e w)
  (f:c0 true (l1++l2)=2^d.length - 1) :
  lor (c0 true l1) (c0 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c0 true l1)|||(c0 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z6,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m1,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c0 true ws).testBit r=true:=by
      rw[m1,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[S7 h r j,S7 g r j,ax];simp[hr]
lemma Ro {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W H} (m:∀ w ∈ p,d8 M l d w) (o:∀ w ∈ q,d8 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k9 K d - f7 (p++q))&&&f6 d.length=f6 d.length) :
  (k9 K d - f7 p)&&&f6 d.length=f6 d.length:=by
 have u:=M3 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d8 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=I1 n (by omega);have j:=I1 m (by simp at t;omega)
 have i:=m0 d.length (k9 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m0 d.length (k9 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u9 d.length _ i.1] at hg;rw[u9 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g9 p f<=g9 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g9]
  | cons w ws ih=>simp only[ci,g9];exact Nat.add_le_add_left ih _
 omega
lemma Bw {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W H),
   l2.Sublist ws ->
   ((d.reverse++ws).map H.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d8 M e lanes w) ->
   I6 M zb (d.reverse++l2)=true ->
   v9 (2^e.length - 1) (f6 lanes.length) (k9 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k9 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:i1) ∈
    D9 (2^e.length - 1) (f6 lanes.length) K zb M ws (E7 true ws)
     d.length (k9 K lanes - f7 d.reverse) (c0 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold v9 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c0 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cb o hnc
  unfold D9
  have zi:(!d.isEmpty&&beq (c0 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l4 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c0 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g2]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k9 K lanes - f7 d.reverse,d.reverse⟩:i1) ∈
   Bool.rec (motive:=fun _=>W i1) [] [⟨0,k9 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l4 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c0 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d8 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d8 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d8 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d8 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold v9 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c0 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Cb zm hnc
  rw[Tr true (w::ws)];unfold D9;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map H.tt hsub').subset za)
   have k:lor (c0 true d.reverse) (c0 true ws)=2^e.length - 1 :=
    Bv hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map H.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map H.tt)
   have hwf':∀ x ∈ d.reverse++ws,d8 M e lanes x:=fun x hx=>by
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
    rw[be,Tt];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (k9 K lanes - f7 d.reverse) w.c =
     k9 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d8 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d8 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k9 K lanes - f7 (w::d).reverse)&&&f6 lanes.length =
     f6 lanes.length:=by
    apply Ro zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c0 true d.reverse) w.s1=c0 true (w::d).reverse:=by
    rw[be,z6];change (c0 true d.reverse)|||w.s1=(c0 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c0 true (w::d).reverse) (c0 true ws)=2^e.length - 1:=by
    apply Bv hsub' m j;rw[n];exact l
   simp only[s,g2,↓reduceIte,X3,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map H.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d8 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Sj {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W H}
  {A zr:W ℕ}
  (zc:y0 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(u0 zf k g K zr M m).all
   (fun s=>!j8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  Z M A K zr:=by
 have zz:=zc;unfold y0 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r9,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=u6 M e (List.range i6)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=V0 M e (List.range i6)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e7 p.1) (g1 p.1) (e&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=h8&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d8 M z0 d w:=fun w hw=>O0 (zd w hw);apply Dj zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:i1) ∈ u0 zf k g K zr M m:=by
  unfold u0;rw[zi,r,t]
  have h1:=Bw qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c0] using h1
 have zg:∀ w ∈ l,d8 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map H.tt).Nodup:=n.sublist (j.map H.tt);have htr':=o3 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o6 htr';rw[bR zj,cb] at this;omega
 have qa:=M3 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=I1 zg (by omega)
 have y:=m0 d.length (k9 K d) (f7 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q7 (fun M'=>l5 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l5 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Cv (avM_fn:=fun M'=>l5 M' A) qg qf zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:c9 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u0 j f h K k M (l8 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  Z M A K k :=
 Sj (N2 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c9 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(u0 j f h K [] M (l8 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K :=
 S5 (c8 k hL i)
lemma t4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:c9 M d g j f h K e=true)
  (hL:∀ p ∈ e,c7 p.1 (p.2 - 1))
  (i:(u0 j f h K [] M (l8 M d e a3)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  c7 M K :=
 Ct (d7 k (fun p hp=>Rt (hL p hp)) i)
lemma Qs {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W H}
  (hI:g=l8 M d e A)
  (l:c9 M d f k h i K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f7 g),g⟩]:W i1).all
   (fun s=>!j8 M d f k h K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact L6 l hL j
abbrev C2 (cell target ngoal m60 guard k:ℕ) (s:i1):ac :=
 !j8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev W7 (cell target ngoal m60 guard k:ℕ) (q:ac×i1):ac :=
 !j8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u0 M60 GD BI K req M (l8 M T L A)).all (C2 M T NG M60 GD K)
lemma To {K u t:ℕ} {masks:W ℕ}
  (z1:c9 b8 h8 t u 0 0 K []=true)
  (v:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (z0:(u0 u 0 0 K [] b8 (l8 b8 h8 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map H.tt==B m))=true)
  (every:∀ m ∈ masks,Z b8 (B m) K (B m)) :
  c7 b8 K:=by
 have d:=N2 (A:=a3) z1;have z:=d;unfold y0 at d
 simp only[ah,cj,beq_eq,ble_eq,h9,r9,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u6 b8 h8 (List.range i6)
 have k:∀ w ∈ l8 b8 h8 [] a3,d8 b8 r [] w :=
  fun w hw=>O0 (g w hw)
 apply Ct;apply S5;apply Dj z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l8 b8 h8 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:i1) ∈
   u0 u 0 0 K [] b8 (l8 b8 h8 [] a3):=by
  unfold u0
  have h1:=Bw (lanes:=[]) z2 (fun _ h=>by cases h)
   (l8 b8 h8 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f6,k9] using y)
  rw[q];simpa[f7,c0,f6,k9] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Rg v (every m hm) zs hz hp

abbrev uB (m a k:ℕ):=U m (B a) k
abbrev zB (m a k:ℕ) (r:W ℕ):=Z m (B a) k r
abbrev vA (m:ℕ) (a b:W ℕ):ac:=V [] m m a b
abbrev vB (m a b:ℕ):ac:=V [] m m (B a) (B b)
abbrev xB (x m n a b:ℕ):ac:=V (X x) m n (B a) (B b)
abbrev xC (x m n a:ℕ):ac:=V (X x) m n (B a) a3
abbrev vC (x m n:ℕ):ac:=V (X x) m n a3 a3
abbrev sB (a w b:ℕ):ac:=(B a).all (fun x=>x==w||(B b).contains x)
abbrev yA {M k:ℕ} {a b:W ℕ} (h:vA M a b=true) (p:U M b k):U M a k:=Y (M:=M) (xs:=[]) h p
abbrev yB {M a b k:ℕ} (h:vB M a b=true) (p:uB M b k):uB M a k:=Y (M:=M) (xs:=[]) h p
abbrev yC {x M M' k:ℕ} (h:vC x M M'=true) (p:c7 M' k):c7 M k:=d6 (Y h (b9 p))
abbrev jC {M a k:ℕ} (h:vA M a3 (B a)=true) (p:zB M a k []):c7 M k:=d6 (yA h (j4 p))
abbrev c9m (M np k:ℕ) (L:W (ℕ×ℕ)):ac:=c9 M (h8&&&M) (M^^^(h8&&&M)) (2^np-1) (f6 L.length) (k9 k L) k L
abbrev a5m (M np k:ℕ) (rq:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac:=a5 M (h8&&&M) (M^^^(h8&&&M)) (2^np-1) (f6 L.length) (k9 k L) k rq L A
abbrev qA (M np k:ℕ) (rq:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac:=c9m M np k L&&a5m M np k rq L A
abbrev qB (M np k:ℕ) (rq:W ℕ) (L:W (ℕ×ℕ)) (a:ℕ):ac:=qA M np k rq L (B a)
abbrev d7q {M np k:ℕ} {L:W (ℕ×ℕ)} {A:W ℕ} (h:qA M np k [] L A=true) (hL:∀ p∈L,U p.1 A (p.2-1)):U M A k:=d7 (O h) hL (N h)
abbrev c8q {M np k:ℕ} {rq:W ℕ} {L:W (ℕ×ℕ)} {A:W ℕ} (h:qA M np k rq L A=true) (hL:∀ p∈L,U p.1 A (p.2-1)):Z M A k rq:=c8 (O h) hL (N h)
abbrev gB (M ks kg a:ℕ):ac:=g3 M ks kg (B a)
abbrev Fa {M k am:ℕ} {e:W (ℕ×ℕ)} (p:c7 M k) (tl:∀ q∈e,U q.1 (B am) (q.2-1)):∀ q∈((M,k+1)::e),U q.1 (B am) (q.2-1):=F (a8 am p) tl
abbrev Fb {M k:ℕ} {e:W (ℕ×ℕ)} (p:c7 M k) (tl:∀ q∈e,U q.1 a3 (q.2-1)):∀ q∈((M,k+1)::e),U q.1 a3 (q.2-1):=F (b9 p) tl
abbrev Fy {M a b k:ℕ} {e:W (ℕ×ℕ)} (h:vB M a b=true) (p:uB M b k) (tl:∀ q∈e,U q.1 (B a) (q.2-1)):∀ q∈((M,k+1)::e),U q.1 (B a) (q.2-1):=F (yB h p) tl
abbrev FY {x M M' a b k:ℕ} {e:W (ℕ×ℕ)} (h:xB x M M' a b=true) (p:uB M' b k) (tl:∀ q∈e,U q.1 (B a) (q.2-1)):∀ q∈((M,k+1)::e),U q.1 (B a) (q.2-1):=F (Y h p) tl
abbrev cK (q:W (ac×i1)) (p:ac×i1->ac) (s l:ℕ):ac:=((q.drop s).take l).all p
lemma qU {l t:ac} (h:(l&&t)=true):t=true:=N h
lemma qV {l t x0:ac} (h:(l&&t&&x0)=true):t=true:=qU (O h)
lemma qW {l t x0 x1:ac} (h:(l&&t&&x0&&x1)=true):t=true:=qV (O h)
lemma qX {l t x0 x1 x2:ac} (h:(l&&t&&x0&&x1&&x2)=true):t=true:=qW (O h)
lemma qY {l t x0 x1 x2 x3:ac} (h:(l&&t&&x0&&x1&&x2&&x3)=true):t=true:=qX (O h)
lemma qZ {l t x0 x1 x2 x3 x4:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4)=true):t=true:=qY (O h)
lemma ra {l t x0 x1 x2 x3 x4 x5:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5)=true):t=true:=qZ (O h)
lemma rb {l t x0 x1 x2 x3 x4 x5 x6:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6)=true):t=true:=ra (O h)
lemma rc {l t x0 x1 x2 x3 x4 x5 x6 x7:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7)=true):t=true:=rb (O h)
lemma rd {l t x0 x1 x2 x3 x4 x5 x6 x7 x8:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8)=true):t=true:=rc (O h)
lemma re {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9)=true):t=true:=rd (O h)
lemma rf {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10)=true):t=true:=re (O h)
lemma rg {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11)=true):t=true:=rf (O h)
lemma rh {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12)=true):t=true:=rg (O h)
lemma ri {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13)=true):t=true:=rh (O h)
lemma rj {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14)=true):t=true:=ri (O h)
lemma rk {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15)=true):t=true:=rj (O h)
lemma rl {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16)=true):t=true:=rk (O h)
lemma rm {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17)=true):t=true:=rl (O h)
lemma rn {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18)=true):t=true:=rm (O h)
lemma ro {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19)=true):t=true:=rn (O h)
lemma rp {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20)=true):t=true:=ro (O h)
lemma rq {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21)=true):t=true:=rp (O h)
lemma rr {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22)=true):t=true:=rq (O h)
lemma rt {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23)=true):t=true:=rr (O h)
lemma ru {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24)=true):t=true:=rt (O h)
lemma rv {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25)=true):t=true:=ru (O h)
lemma rx {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25&&x26)=true):t=true:=rv (O h)
lemma ry {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25&&x26&&x27)=true):t=true:=rx (O h)
lemma rz {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25&&x26&&x27&&x28)=true):t=true:=ry (O h)
lemma rA {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25&&x26&&x27&&x28&&x29)=true):t=true:=rz (O h)
lemma rB {l t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ac} (h:(l&&t&&x0&&x1&&x2&&x3&&x4&&x5&&x6&&x7&&x8&&x9&&x10&&x11&&x12&&x13&&x14&&x15&&x16&&x17&&x18&&x19&&x20&&x21&&x22&&x23&&x24&&x25&&x26&&x27&&x28&&x29&&x30)=true):t=true:=rA (O h)
abbrev gy:=63
abbrev gz:=4032
abbrev gA:=258048
abbrev gC:=16515072
abbrev gD:=1056964608
abbrev gE:=67645734912
abbrev gF:=1090785345
abbrev gG:=2181570690
abbrev gH:=4363141380
abbrev gI:=8726282760
abbrev gJ:=17452565520
abbrev gK:=34905131040
abbrev gL:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gM:=54761045235
abbrev gN:=51254590447
abbrev gO:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gP:=788724719
abbrev gQ:=528349120
abbrev gR:=57797729653
abbrev gS:=251720655
abbrev gT:=357827904
abbrev gU:=0xfffffffffffffffffffffffff
abbrev gV:=0x7ffffffffffffffffffffffff
abbrev gW:=0x210842108421084210842108421084210842108421084210
abbrev gX:=59978776055
abbrev gY:=771943342
abbrev gZ:=937390135
abbrev hE:=352408896
abbrev hH:=0x10842108421084210
abbrev hJ:=352322901
abbrev hQ:=357913920
abbrev hU:=15711995
abbrev hV:=54761041971
abbrev hW:=12516335
abbrev hX:=889412981
abbrev hY:=251720640
abbrev hZ:=357912597
abbrev ia:=528349151
abbrev ib:=22900901205
abbrev ic:=56908537205
abbrev ie:=494262109
abbrev ig:=937393655
abbrev ii:=22548665685
abbrev ij:=100687878
abbrev ik:=385970199
abbrev il:=391999511
abbrev im:=18159675916816
abbrev io:=51539607600
abbrev ip:=52613550129
abbrev iq:=20401173715
abbrev ir:=738377772
abbrev it:=357912576
abbrev iu:=889412928
abbrev iv:=352407573
abbrev iw:=494262080
abbrev ix:=7190235
abbrev iy:=0x421084210842108421084210
abbrev iz:=0x318c6318c6318c6315ad6b5ad6b5ad6b5ad6b5ada53a5294
abbrev iA:=53687299250
abbrev iB:=805309488
abbrev iC:=20401095891
abbrev iD:=52613553265
abbrev iE:=822287473
abbrev iH:=352408917
abbrev iI:=385971648
abbrev iJ:=42530245095
abbrev iK:=477103872
abbrev iM:=494260224
abbrev iN:=9850917
abbrev iO:=5592384
abbrev iP:=11983725
abbrev iQ:=5059776
abbrev iR:=5591061
abbrev iS:=903089472
abbrev iT:=822086769
abbrev iU:=234939264
abbrev iV:=218157888
abbrev iW:=218157069
abbrev iX:=323825683
abbrev iY:=87381
abbrev iZ:=56720621620
abbrev ja:=10915881
abbrev jb:=855846963
abbrev jc:=637689856
abbrev jd:=117469632
abbrev je:=335545600
abbrev jf:=855850227
abbrev jg:=620908581
abbrev jh:=11451115
abbrev ji:=83906560
abbrev jj:=11799405
abbrev jk:=191406
abbrev jl:=36507222050
abbrev jm:=54761045184
abbrev jn:=51539610672
abbrev jo:=46171077355
abbrev jp:=20406154432
abbrev jq:=52613349425
abbrev jr:=6124992
abbrev js:=50466061295
abbrev jt:=57797726261
abbrev ju:=199728
abbrev jv:=15445690
abbrev jw:=183084
abbrev jx:=872418612
abbrev jy:=201327372
abbrev jz:=637689894
abbrev jA:=218157901
abbrev jB:=117469639
abbrev jD:=385971671
abbrev jE:=906190902
abbrev jF:=289739840
abbrev jG:=788724672
abbrev jH:=357913941
abbrev jI:=494141440
abbrev jJ:=654473664
abbrev jK:=0x7fffffffffffffff
abbrev jL:=13581555
abbrev jM:=6123543
abbrev jN:=0x842108421084210
abbrev jO:=54760836339
abbrev jP:=37580966115
abbrev jQ:=56706990132
abbrev jR:=54774411315
abbrev jS:=48318569325
abbrev jT:=34963864142
abbrev jU:=16290726305
abbrev jV:=57797512565
abbrev jW:=39728599077
abbrev jX:=60144222264
abbrev jY:=41876093415
abbrev jZ:=41876090919
abbrev kc:=13844532
abbrev kd:=16510910
abbrev ke:=83886400
abbrev kf:=721599211
abbrev kg:=817889328
abbrev kh:=637534246
abbrev kk:=922972215
abbrev kl:=889409589
abbrev km:=738197548
abbrev kn:=374956032
abbrev ko:=771940398
abbrev kp:=835129393
abbrev kq:=285283409
abbrev kr:=654471207
abbrev ks:=357826581
abbrev kt:=920346678
abbrev ku:=869216307
abbrev kv:=9701733
abbrev kx:=318846144
abbrev ky:=889195893
abbrev kz:=385877463
abbrev kA:=755161965
abbrev kB:=688033833
abbrev kC:=6923904
abbrev kD:=511305600
abbrev kE:=357827925
abbrev kF:=216372
abbrev kG:=62415
abbrev kH:=5592405
abbrev kI:=5058579
abbrev kJ:=10385895
abbrev kK:=7722816
abbrev kL:=13581504
abbrev kM:=36507361314
abbrev kN:=53687296050
abbrev kO:=53687296000
abbrev kP:=52613550080
abbrev kQ:=53687299200
abbrev kR:=51552190512
abbrev kS:=38654705700
abbrev kT:=41439879206
abbrev kU:=22900987221
abbrev kV:=872628276
abbrev kW:=903303168
abbrev kX:=889192501
abbrev kY:=738200364
abbrev kZ:=906194358
abbrev la:=251719695
abbrev lc:=184595147
abbrev ld:=318846163
abbrev le:=839065650
abbrev lf:=374956054
abbrev lg:=119304199
abbrev lh:=903303221
abbrev li:=886046772
abbrev lj:=204473100
abbrev lk:=494143325
abbrev ll:=323826880
abbrev lm:=392000960
abbrev ln:=620908544
abbrev lp:=0x5694a5294a52939ce7294631
abbrev lq:=41610
abbrev lr:=54093
abbrev lt:=9177315
abbrev lu:=9320675
abbrev lv:=6657625
abbrev lw:=196656
abbrev lx:=11537196
abbrev ly:=11534380
abbrev lz:=11184810
abbrev lA:=13045809
abbrev lB:=14643255
abbrev lC:=11980845
abbrev lD:=567489872400
abbrev lE:=886259712
abbrev lF:=822284337
abbrev lG:=637536678
abbrev lH:=834931825
abbrev lI:=903089525
abbrev lJ:=872631604
abbrev lK:=654471168
abbrev lL:=391999488
abbrev lM:=391905280
abbrev lN:=374865942
abbrev lO:=905973120
abbrev lP:=318768339
abbrev lQ:=654313959
abbrev lR:=511303680
abbrev lS:=477218560
abbrev lT:=302064768
abbrev lU:=486541120
abbrev lV:=503441280
abbrev lW:=117440960
abbrev lX:=620910949
abbrev lY:=53687094450
abbrev lZ:=53687094400
abbrev ma:=52626395185
abbrev mb:=53700403250
abbrev md:=20406153235
abbrev me:=20406076608
abbrev mf:=20406076627
abbrev mg:=54774205632
abbrev mh:=60129542200
abbrev mi:=23997276160
abbrev mj:=50164067246
abbrev mk:=22548579669
abbrev ml:=14176801613
abbrev mm:=58902183990
abbrev mo:=25081939415
abbrev mq:=16357786575
abbrev mr:=49073544045
abbrev ms:=39728449893
abbrev mt:=51254587439
abbrev mu:=42530404839
abbrev mv:=47244643116
abbrev mw:=64440241920
abbrev mx:=45097331370
abbrev my:=56908533813
abbrev mz:=20401173696
abbrev mA:=11811205824
abbrev mB:=41875933671
abbrev mC:=58888249398
abbrev mD:=42530402343
abbrev mE:=40349206885
abbrev mF:=49073541165
abbrev mG:=4526080
abbrev mH:=158118
abbrev mI:=2929344
abbrev mJ:=5506389
abbrev mK:=195567
abbrev mL:=3461965
abbrev mM:=1022365500
abbrev mN:=14110773
abbrev mO:=13897077
abbrev mP:=11274987
abbrev mQ:=10226151
abbrev mR:=15175737
abbrev mS:=13048945
abbrev mT:=14114165
abbrev mU:=0x14a52949ce718c631
abbrev mV:=0x15ad694a527394a31
abbrev mW:=604127268
abbrev mX:=671088680
abbrev mY:=613416996
abbrev mZ:=872415284
abbrev nd:=147492
abbrev nf:=671091240
abbrev ng:=954207800
abbrev nh:=851968050
abbrev ni:=647495718
abbrev nj:=886050048
abbrev nl:=906194304
abbrev nm:=922975680
abbrev nn:=570564642
abbrev no:=771754926
abbrev np:=374865920
abbrev nq:=738200320
abbrev nr:=603982116
abbrev nt:=704817834
abbrev nv:=637692326
abbrev nx:=251659215
abbrev ny:=100688256
abbrev nz:=167813760
abbrev nA:=100687872
abbrev nB:=117440967
abbrev nC:=184550091
abbrev nD:=822083633
abbrev nE:=922975735
abbrev nF:=839068800
abbrev nG:=654311463
abbrev nH:=920125440
abbrev nI:=869007411
abbrev nJ:=234939278
abbrev nK:=218104653
abbrev nL:=801045487
abbrev nM:=838864050
abbrev nN:=755161920
abbrev nO:=187245
abbrev nP:=335627520
abbrev nQ:=340787200
abbrev nR:=664535079
abbrev nS:=117469191
abbrev nT:=102260736
abbrev nU:=391905303
abbrev nV:=151031817
abbrev nW:=255652800
abbrev nX:=903306613
abbrev nY:=554189328
abbrev nZ:=8915106
abbrev oa:=69649
abbrev ob:=4527168
abbrev oc:=4527185
abbrev od:=4792320
abbrev oe:=7190208
abbrev og:=4793472
abbrev oh:=3994575
abbrev oi:=9586980
abbrev oj:=6923930
abbrev ol:=0xa5294a52938c631
abbrev on:=27924104832
abbrev oo:=54774205683
abbrev oq:=54774414579
abbrev os:=25082033600
abbrev ot:=59056029175
abbrev ou:=59978772535
abbrev ov:=20406154451
abbrev ow:=22900985877
abbrev ox:=34963861526
abbrev oy:=25014911009
abbrev oz:=57797729600
abbrev oA:=18538894417
abbrev oB:=34963856468
abbrev oC:=22833873185
abbrev oD:=34963864662
abbrev oE:=25014911393
abbrev oF:=34976448094
abbrev oG:=33743028641
abbrev oH:=13631540
abbrev oI:=14913080
abbrev oJ:=12250030
abbrev oK:=14377014
abbrev oL:=15732540
abbrev oM:=13372659
abbrev oN:=11012778
abbrev oO:=14646720
abbrev oP:=10918505
abbrev oQ:=15179385
abbrev oR:=13312050
abbrev oS:=70737
abbrev oT:=45771
abbrev oU:=45760
abbrev oV:=212160
abbrev oW:=79059
abbrev oX:=203889
abbrev oY:=2884299
abbrev oZ:=2929355
abbrev pa:=1864128
abbrev pb:=22698486516305
abbrev pc:=6656025
abbrev pd:=2396169
abbrev pe:=7722845
abbrev pf:=22699525622354
abbrev pg:=920125494
abbrev ph:=869219571
abbrev pk:=855850176
abbrev pl:=889409536
abbrev pm:=906190848
abbrev pn:=937164855
abbrev po:=834928689
abbrev pp:=616706070
abbrev pt:=320684065
abbrev pu:=922750455
abbrev pv:=604125774
abbrev pw:=184598945
abbrev px:=664537575
abbrev py:=306782208
abbrev pA:=102260742
abbrev pB:=664694823
abbrev pC:=494143296
abbrev pD:=391906752
abbrev pE:=221565760
abbrev pF:=460175040
abbrev pG:=391906775
abbrev pH:=486659933
abbrev pI:=352407552
abbrev pJ:=654473703
abbrev pK:=604129572
abbrev pL:=604121614
abbrev pM:=167821728
abbrev pN:=289738769
abbrev pO:=805503024
abbrev pP:=10385856
abbrev pQ:=85217285
abbrev pR:=12323823
abbrev pS:=13045760
abbrev pT:=11796525
abbrev pU:=10652200
abbrev pV:=[gy,gz,gA,gC,gD,gE,gF,gG,gH,gI,gJ,gK]
abbrev pW:=[gD,gA,gz,gy,gI,gH,gG]
abbrev pX:=[gK,gF,gD,gA,gz,gy,gI,gH,gG]
abbrev pY:=[gF,gD,gA,gz,gy,gI,gH,gG]
abbrev pZ:=[gA,gz,gy]
abbrev qC:=[gz,gH,gG,gD,gA]
abbrev qD:=[gI,gH,gG]
abbrev qE:=[gA,gz,gy,gI,gH,gG]
abbrev qF:=[gJ,gK]
abbrev qG:=[gH,gJ,gK]
abbrev qH:=[gK,gG,gH,gI]
abbrev qI:=[gG,gH,gJ,gK]
abbrev qJ:=[gF,gG,gH,gJ,gK,gE]
abbrev qK:=[gy,gK,gI,gH,gG]
abbrev qL:=[gz,gy]
abbrev qM:=[gF,gD,gA,gz,gy]
abbrev qN:=[gz,gy,gI,gH,gG]
abbrev qO:=[gK]
abbrev qP:=[gJ,gG,gF,gA,gz]
abbrev qQ:=[gG,gH,gJ,gK,gE]
abbrev qR:=[gF,gG,gI,gJ,gK]
abbrev qS:=[gH,gG]
abbrev qT:=[gA,gz]
abbrev rC:W (ℕ×ℕ):=[(it,8)]
abbrev rD:W (ℕ×ℕ):=[(lB,10),(lh,10),(kt,10),(il,10),(ku,10),(jE,8),(kl,8),(mN,8),(937164800,7),(14643200,7),(ik,7),(nI,7),(kW,7)]
abbrev rE:W (ℕ×ℕ):=[(mj,11),(ml,10),(jo,10),(jS,9),(49392315310,9),(mq,9),(51254590400,9),(46171074603,8),(kT,8)]
abbrev rF:W (ℕ×ℕ):=[(mK,11)]
abbrev rG:W (ℕ×ℕ):=[(kA,10),(gY,10),(kf,10),(gS,10),(ko,8),(kB,7),(195520,7),(721423083,7),(la,7),(nN,7),(jk,7),(nO,7)]
abbrev rH:W (ℕ×ℕ):=[(ie,12)]
abbrev rI:W (ℕ×ℕ):=[(jH,11)]
abbrev rJ:W (ℕ×ℕ):=[(mr,11),(mu,11),(js,11),(gS,10),(jo,10),(mF,9),(iJ,9),(jS,9),(jY,9),(mx,8),(47982840620,8),(kT,8),(jA,8),(jB,8),(50466058287,8),(jG,8),(50465868783,8),(16106189775,8),(49073356845,7)]
abbrev rK:W (ℕ×ℕ):=[(no,10),(ko,10),(nJ,9),(jk,9),(kY,8),(jz,8),(mH,7),(lG,7),(jw,7),(ir,7),(pK,6),(201376524,6),(100688262,6)]
abbrev rL:W (ℕ×ℕ):=[(jt,10),(hV,9),(jb,9),(mC,9),(ik,8),(ow,8)]
abbrev rM:W (ℕ×ℕ):=[(hX,10),(mE,9),(iE,8),(iD,8),(oz,8),(hJ,7),(iY,7),(oA,7)]
abbrev rN:W (ℕ×ℕ):=[(iJ,10),(kZ,10),(gM,10),(jD,10),(hX,10),(jf,10),(kz,8),(ib,8),(iD,8)]
abbrev rO:W (ℕ×ℕ):=[(gY,10),(jD,10),(lh,10),(kt,10),(hU,11),(16777215,12),(mR,8),(ix,9),(kf,9),(gM,9),(lm,9),(jv,9),(kA,9),(ic,9),(iP,9),(iJ,9),(jt,9),(kJ,9),(61218459705,9),(mF,9),(il,9),(mM,9),(px,9),(jo,9),(mT,9),(nM,6),(jX,6),(mv,6),(iV,6),(kB,6),(oR,6),(iQ,6),(44023582761,6),(kY,6),(ja,6),(jP,6),(kC,6),(iK,6)]
lemma g5:a3.all (fun x=>(Nat.land x b8==x)&&(x != 0)&&(x != b8))=true:=by decide +kernel
lemma g7:a3.Nodup:=by decide +kernel
lemma wM:(true&&xB 1054879 jl io 133 1025&&vB io 1157 1025&&vB kM 1157 133&&vB 36507361280 1156 132&&xB 3459038 kP kO 1094 1156&&vB kP 1221 1094&&vB io 1221 1025&&vB jl 1221 133&&vB kN 1221 1157&&xB 0x10130640734a44b89f jO hV 1223 1221&&xB 70863911434399 lZ kO 1158 1156&&vB kO 1158 1156&&vB io 1159 1025&&vB jl 1159 133&&vB kQ 1159 1158&&vB kN 1159 1157&&xB 72409932926072991 lY kN 1159 1157&&vB lZ 1222 1158&&vB kP 1222 1094&&vB kO 1222 1156&&xB 0x34640744b7de89e 37580966080 kO 1222 1156&&vB kQ 1222 1158&&vC 90098474278458568 nZ 455&&vC 32522451159 jP lt&&vC 0x10130640744b7928938d7 ip lt&&xB 17675036440735 jn kM 1539 133&&vB jn 1223 1539&&vB kM 1223 133&&vB kQ 1223 1158&&vB jm 1223 1222&&vB iA 1223 1159&&vB hV 1223 1221)=true:=by decide +kernel
lemma wN:(true&&vB lw 1031 1029&&xB 4352444241 mX lw 593 1029&&vB 163880 789 1541&&xB 1061903 163880 lw 1541 1029&&vB mX 789 593&&xB 17757717705742 mW ju 789 1031&&xB 0xc21023ce40e6d4696757 kc ir 1309 789&&vB lw 1157 1029&&xB 0x8110158d5105d1 oH 204850 1309 1157&&xB 97469106030417 kg ju 1113 1031&&xB 72735611723777489 mY ju 1309 1031&&xB 8892955297617 mZ 204850 1309 1157&&vB lw 1309 1029&&vB nd 1309 789&&xB 1057806 nd lw 789 1029&&vB kg 1309 1113&&vB lE 1309 1308&&xB 4349556507 kV ir 1309 789&&xB 0x1035085895cb20e5502d171b 749734700 886259764 1819 1309&&xB 0x8120768d6cf710751513 jv mM 1679 1819&&xB 7407441 iB ju 1563 1031&&xB 17809240033105 nf ju 1563 1031&&vB 14683704 1563 1547&&xB 17809238459857 10488360 ju 1547 1031&&xB 0x10270e54f5d16cf696751 954204216 ir 1563 789&&xB 0xc26c868974b54e50f5d1 lx ir 1803 789&&vB lw 1541 1029&&xB 0xc210250f5505d1 ly 229432 1803 1541&&xB 0xc110270e64f5d16d3696751 nh ir 1433 789&&vB mZ 1433 1309&&xB 72343632642115409 kh 204850 1433 1157&&vB kg 1433 1113)=true:=by decide +kernel
lemma wO:(true&&vB oH 1433 1309&&xB 17684750992849 13107250 204850 1433 1157&&vB mY 1433 1309&&xB 0xc150e4cf5d16d9 ni ir 1433 789&&vC 0xc11023063c7408 102425 455&&vC 0x7005c35847463c82c90ca68c510 nj 104025&&xB 0x5085895cb20e5502d171b 749734656 lE 1818 1308&&xB 9769920216 iS 1022365440 1374 1818&&vB oL 1935 1803&&vB 12247086 1935 909&&vB 11182122 909 1679&&xB 0x8168d4ce6cf7513d5457 11182122 ir 1679 789&&xB 0x24620768d64e60f710751552513 16510848 937168320 1935 1498&&vB iS 1498 1374&&vB jk 1935 2015&&xB 0x811035074c85895cb68d64e70f751 jk pg 2015 1433&&vB 224694 1935 1479&&xB 0x815074c858a5cb68d64e710751 224694 pg 1479 1433&&vB oK 1935 1437&&xB 0x10104258d4ce5105d170e65068d751350390 oK pg 1437 1433&&vB oJ 1935 911&&vB lz 911 1679&&xB 0x811035075895cb68d4ce70f55075144b lz 886259764 1679 1309&&vB 15978300 1935 1807&&vB ly 1807 1803&&vB kc 1807 1309&&vB lx 1807 1803&&vB kF 1807 2015&&xB 0xc21026c868a74b3ce40e kF ir 2015 789&&vB jw 1807 2015&&xB 0xc26c868974b3ce jw ir 2015 789&&vB oI 1807 1679)=true:=by decide +kernel
lemma wP:(true&&xB 29250094929 oI ng 1679 1563&&vB jv 1935 1679&&vB io 2117 2081&&xB 75058941286596 io lw 2081 1029&&vB ip 2125 2117&&vB ip 2245 2117&&vC 0x3011820423871c8 20805 455&&vC 0x1401010428c680788874c68d70e jQ 29127&&vB kR 2329 2089&&xB 0x4444055ca58b8858c4 kR ju 2089 1031&&xB 0x8168d71075151381f mb iZ 2253 2329&&xB 0x3023434056866c774a48e4cf591 iQ ir 206 789&&xB 0x1c018128434c4d27de md jp 207 206&&vB jq 2117 2145&&xB 0x6008c37446c5780885 jq 687865897 2145 593&&vB jq 2253 2117&&vB md 2253 207&&vB hV 2253 2245&&vB ma 2253 2125&&xB 9769920606 me on 206 650&&vB iC 199 195&&vB iA 2255 3039&&xB 0x8150758a5cb68d71075181f iA iZ 3039 2329&&vB ma 2255 2125&&vB iD 2255 2119&&vB ip 2119 2117&&vB md 2255 207&&vB 54774414528 2255 2254&&vB jp 2254 206&&vB iq 2255 199&&vB oo 2255 2251&&vB jq 2251 2117)=true:=by decide +kernel
lemma wQ:(true&&vB kR 2251 2329&&vB jn 2251 2119&&vB jn 2119 2083&&xB 0x4444052ca8858c4 jn ju 2083 1031&&vB mg 2251 2250&&vB me 2250 206&&vB iC 2251 195&&vB mf 2251 203&&xB 0x1c02412844d25527de85e 20406075411 on 203 650&&vB me 203 206&&vB iC 203 195&&vB jR 2255 2253&&xB 70387064918284 oa lw 199 1029&&vB oa 2133 199&&vB lw 2133 2117&&xB 4473861 lw lw 2117 1029&&xB 75058939713348 805306416 lw 2133 1029&&vB oa 2123 199&&vB mG 202 206&&xB 53070848656785 mG lw 206 1029&&vB mG 331 202&&vB oa 331 2123&&vB iR 331 345&&vB iR 345 1353&&xB 0x14074244448010c70e58c614 iR lF 1353 2133&&xB 0x48018174230400564834a58470e111614 jb kH 2513 331&&vB mG 344 202&&vB it 2392 344&&xB 72396962143732433 nn ju 213 1031&&xB 0x60010174164530644a34b705 iT 587345955 2135 213&&xB 18324935370 ju ju 2119 1031&&xB 0x4004440052862c610c oS ju 199 1031)=true:=by decide +kernel
lemma wR:(true&&vB oS 2135 199&&vB ju 2135 2119&&vB lF 2135 2133&&vC 0x2004414021841c558008c5cd48e00c lA 29127&&vC 0x1c03011822c44053804d25125d6 iR lt&&vC 0x8130638744b513 iN lt&&vC 0x1401014464075085cc58d20e kc 29127&&vC 0x10240e612714696757 kl mN&&vC 0x1404425c418010040858a08c50820c71260c68000c iH mN&&vC 0x7006817446052c620718a5cc4ce490591 iu oM&&vB km 849 789&&xB 0x8110368d6d0751 km 204850 789 1157&&vC 0x3400c12413c6007181047 lq 715&&vC 0x1c03012c2184385400712613697 iv lt&&vC 0x14010104244670740874c68d1ce kV 29127&&vB ju 2391 2119&&vB iT 2391 2135&&vC 0x1400811032c620728974c68d70f jx oT&&vB kX 2391 3039&&xB 0x6006821037436c5705 kX 754974765 3039 849&&vB iE 2391 2135&&vB kS 2453 3039&&xB 17746897164497 kS lw 3039 1029&&vB jl 2453 2497&&xB 17678177425617 jl lw 2497 1029&&xB 0x6406837056136d4756 np 687865897 412 593&&xB 0x3803434056d3614756 5857280 687865897 412 593&&xB 0x2c128268464544d40e ij ju 1373 1031&&xB 0x2812c2344385650691 ij ju 3807 1031&&xB 0x4417428c364e7cf81b ko kT 3551 2453&&xB 0x40770858964e4cf6d4 iU kn 4093 412&&xB 0x813436842054496d0 jy 204850 3069 1157)=true:=by decide +kernel
lemma wS:(true&&xB 0x3430c41c544940f lq 204850 3069 1157&&vC 0x1400812c620774c68d6cf kY oT&&vC 5371618380 mH 29127&&vC 0x1400c10424466c73c874c68d1ce ir 29127&&sB 2967 gH 2711&&vB 155686 2711 3271&&xB 0x34144208440514e 155686 204850 3271 1157&&vB jc 2711 3230&&xB 0x68174438510d650051 jc 204850 3230 1157&&vB nr 2711 2135&&xB 0x44220440514474a10b68b nr ju 2135 1031&&vB ij 2711 3807&&vB 2860 2711 3807&&xB 0x2414423432c4405148 2860 204850 3807 1157&&vB jy 2711 3807&&xB 0x2c22832442056d0691 jy ju 3807 1031&&vB nq 2711 2774&&xB 0x2c124420574d6d0691 nq 204850 2774 1157&&vB mW 2711 2135&&xB 0x44208440574a68b14e mW ju 2135 1031&&vB iU 2711 2774&&xB 0x38740834968970764f6d31d425650f iU kn 2774 412&&vB jk 2711 3807&&xB 0x7418c24436477c834904b68980e38f0830c924b2cf jk kT 3807 2453&&sB 2967 gI 2455&&vB 172074 2455 3551&&xB 0x3414430c440514f 172074 204850 3551 1157&&vB 58240 2455 3470&&xB 0x3803433c56c7608749 58240 687865897 3470 593&&vB 174720 2455 3551&&xB 0x2412c43c5407441344 174720 204850 3551 1157&&vB 166440 2455 3551)=true:=by decide +kernel
lemma wT:(true&&xB 0x4430c44052c924a14f 166440 ju 3551 1031&&vB nf 2455 3551&&xB 0x4437444052c924a6c5 nf ju 3551 1031&&vB jy 2455 3551&&xB 0x2822c36846c5408449 jy ju 3551 1031&&vB km 2455 3551&&xB 0x6813424437444056c5 km 204850 3551 1157&&vB lq 2455 3551&&xB 0x2812c33443c5407449 lq ju 3551 1031&&vB 234881920 2455 3551&&xB 0x6406832056076c5749 234881920 687865897 3551 593&&vB nq 2455 3551&&xB 0x7416846c540844934b nq 204850 3551 1157&&vB ko 2455 3551&&sB 2967 gK 919&&vB nt 919 2015&&xB 0x811035075895cb68d64e70f6d0751 nt 886259764 2015 1309&&sB 2967 gy 2966&&vB nt 2966 4062&&xB 0x5c12c274344450768958d70f0d36c14d9641 nt pg 4062 1433&&sB 2967 gz 2965&&vB lq 2965 3069&&vB 2860 2965 3069&&xB 0x1022834051482c9449 2860 ju 3069 1031&&vB jy 2965 3069&&vB 2730 2965 2701&&xB 0x1012834051472c9449 2730 ju 2701 1031&&vB iU 2965 4093&&vB 704817792 2965 4093&&xB 0x2402c11c57404413cc04d64c6d800c 704817792 587345955 4093 213&&vB nv 2965 3069&&xB 33411860683 nv kT 3069 2453)=true:=by decide +kernel
lemma wU:(true&&vC 0x1400c104244638768974c24d64f jz oT&&vC 5371618380 174762 oT&&vC 0x1400c14463c738834930b jw 29127&&vC 0x1400810c174638764834930b6c7 704645802 29127&&vC 0x1400812c620774c68d64e lG 29127&&vC 0x1400c27466476c844c3ce 704815146 29127&&vA gY a3 (B 2967)&&sB 2967 gG 2839&&vB kh 2839 3965&&xB 0x441342744405645681 kh 204850 3965 1157&&vB jc 2839 3967&&xB 0x74168464544d40e jc 204850 3967 1157&&vB 2730 2839 3935&&xB 0x4413432c4405147049 2730 204850 3935 1157&&vB ij 2839 1373&&vB nn 2839 2133&&xB 0x44174440504a34b645 nn ju 2133 1031&&vB 141474 2839 2063&&xB 0x4410444051471ca10b2cd34a 141474 ju 2063 1031&&vB 174720 2839 3590&&xB 0x2c12441c544d40f 174720 204850 3590 1157&&vB lq 2839 527&&xB 0x2c12832441c544d40f lq ju 527 1031&&vB iU 2839 3935&&xB 0x4073883495895084cf71965b iU kn 3935 412&&vB no 2839 3935&&xB 0x8c17424437c764834904b6ce808 no kT 3935 2453&&vC 17809237145371 kZ gY&&xB 0x1405c144274330408650738868958d40870f188 kG 886259764 4062 1309&&vC 0x1404425c318460040858908c50f68c6d2 jA mN&&vB lF 2141 2133&&vB lA 2141 2125)=true:=by decide +kernel
lemma wV:(true&&xB 0x3c01023034423854056d2756697 lA ir 2125 789&&vC 0x1405c144218420008450738010c58d40060068c652 jB mN&&vC 0xc13063c7388349 lr 29127&&vC 0x6406816055c64874c830b18d1ce34e jd lt&&vC 0x6c06816052c62071895cc4ce48f iV lt&&xB 0x20068338560774d6d9 ny 687865897 410 593&&xB 0x341042684385442650 ij 204850 475 1157&&xB 0x1c02433c56c074d658 nz 687865897 666 593&&xB 0x38068420544674a610 hE lF 1358 2133&&xB 57476414236305 nA lw 454 1029&&xB 26689014892177 ke lw 1358 1029&&xB 53077293983377 ji lw 1358 1029&&vB ji 1478 1358&&vB je 1478 1358&&xB 44285495903889 je lw 1358 1029&&vB ke 1478 1358&&vB nA 1478 454&&vB jd 1478 454&&xB 0x20068438530660744674d1901d0719 jd lF 454 2133&&vB hE 1478 1358&&xB 0x1400811035c65074c858974c68d64e70f kG pg 3999 1433&&vC 0xc13063c7349553 2928651 oY&&vC 0x3003413c30c6007049247187552493 mI oY&&vC 26078426837 lc oZ&&vC 0x1c03012c21833853c06d2613697 iW lt&&sB 983 gz 981&&vB 715 981 3069&&xB 0x4001012831c54462c9 715 ju 3069 1031&&vB jy 981 3069&&vB oU 981 748&&xB 0x3441c52c644930a40f oU ju 748 1031&&vB lq 981 3069)=true:=by decide +kernel
lemma wW:(true&&vB 201376512 981 828&&xB 0x38068320574960f 201376512 687865897 828 593&&vB 12483 981 213&&xB 0x4001013011c5446341 12483 204850 213 1157&&vB iU 981 4093&&xB 0x1407414425c318464070740858968c6d2018 nx kp 981 2141&&sB 983 gA 979&&vB 37449 979 859&&xB 0x4002411033c534644c 37449 204850 859 1157&&vB nz 979 666&&vB oU 979 714&&xB 0x2443c528640730b44d oU ju 714 1031&&vB ij 979 475&&vB 45067 979 985&&xB 0x4002811033c534b44c 45067 ju 985 1031&&vB ny 979 410&&vB 28679 979 475&&xB 0x40028110238534b44c 28679 ju 475 1031&&vB la 979 985&&xB 0x1405c14427436846c010c58d40e70f652018 la kp 985 2141&&sB 983 gD 967&&vB hY 967 3015&&xB 10892670747 hY iI 3015 1478&&sB 983 gF 919&&vB kG 919 3999&&sB 983 gG 855&&vB oU 855 3935&&xB 0x1812441c534c44c40f oU 204850 3935 1157&&vB 58240 855 774&&xB 0x2002431c574d60e6cf 58240 687865897 774 593&&vB 12483 855 3935&&xB 0x4004411841c530a34b 12483 ju 3935 1031)=true:=by decide +kernel
lemma wX:(true&&vB ij 855 1373&&vB 58254 855 775&&xB 0x2004413023431c504974360e64f0c9 58254 587345955 775 213&&vC 0x3003413c30c60070492471876526d3615 184595136 oY&&vC 0xc13063c73496126d3655 184594443 oY&&vC 26078426837 nC oY&&vC 0x1c01812c2205652613697 nB lt&&vA gS a3 (B 983)&&sB 983 gy 982&&vB kG 982 4062&&vC 17809237145371 jD gS&&vB lF 2261 2133&&xB 17678206280779 3250 204850 1667 1157&&xB 0x3413034444052462ca oV 3770 3039 1667&&vB 229432 1669 1541&&vC 0x14010274664770844c40e le 29127&&xB 0x4444052ca705744 iB ju 2135 1031&&xB 0x6001037436c5705 nD 687865897 2133 593&&vB nD 2263 2133&&vB iB 2263 2135&&vB oS 2263 199&&vB 74898 2263 143&&xB 0x2812c40454074451c410d14d 74898 ju 143 1031&&vB ju 2263 2119&&vB 208947 2263 2245&&xB 0x3c0341303444405 208947 237626 2245 1669&&vB oV 2263 3039&&vC 0x10328940f612653715 ld oZ&&vB jb 2263 2261&&vB iE 2263 2135&&xB 0x1405c14428c438010c58d40088065201831a79c ik ma 473 2125&&vB ik 2515 473)=true:=by decide +kernel
lemma wY:(true&&vB jE 2515 2459&&xB 0x5c17428c458d70e89011165480e jE iZ 2459 2329&&vB jf 2515 3067&&vB jf 3067 2263&&vB hX 2515 3067&&vB hX 3067 2391&&vB nm 2515 2514&&vB nl 2514 2458&&xB 0x48750858a5cb34c658 nl kW 2458 2392&&vB kk 2515 2513&&vB 3380 2321 3329&&xB 0x1022824051482c2442088 3380 ju 3329 1031&&xB 0x6847058888ca je io 2321 1025&&vB hJ 341 1361&&xB 0x38010368320544674a60f71b hJ ir 1361 789&&vB ob 92 206&&xB 0x3041852852c5485150591 ob ju 206 1031&&vB ob 77 92&&xB 0x30218448540858b 3445 oc 2373 77&&vB iT 2133 2135&&vC 0x6006817052072ca5135d6 gT lt&&vB iT 2393 2133&&vB mJ 2393 333&&vB mJ 333 335&&xB 0x5005825c468670874a48e010091 mJ lE 335 1308&&vB 3445 2393 2373&&vB hJ 2393 341&&vB mO 2393 2383&&xB 0x6c06827447052462ca5525d6 mO 1022365440 2383 1818&&vB lH 2393 2141&&vB lH 2141 3161&&xB 0x7002844057460072c44445cc10d48d60d19664d58d lH pk 3161 1238)=true:=by decide +kernel
lemma wZ:(true&&xB 0x50758a5cb68d64e710751 nF lE 1238 1308&&vB jx 2393 2321&&vB 74880 202 142&&xB 57457086846026 74880 lw 142 1029&&vB od 202 142&&xB 57469968909713 od lw 142 1029&&vB iQ 458 202&&xB 0x5c174244434c58c70e4d2614654 lf kW 411 2392&&vB iQ 714 202&&vB it 473 344&&vB jM 473 969&&xB 0x1c018124228434c3ce4d2554 jM oe 969 714&&vB lf 473 411&&xB 0x48018130400764810a58a28d70e4c7614 iX jr 473 458&&vB ju 2069 2119&&vB 3380 2309 2321&&vB ju 2309 2069&&xB 5371618380 iY kF 341 2309&&vB je 341 2321&&vB kq 341 93&&xB 4720004 kq jF 93 92&&vB jx 2325 2321&&vB lK 3269 2774&&xB 0x68130374438510d60f650051 lK 237626 2774 1669&&xB 0x60030118248568a650756700 nG jF 3265 92&&vB io 1537 1025&&vB mh 1601 1537&&xB 0x4003033443858588998da79c 385970176 61203284025 3269 1601&&vB nG 3269 3265&&vB pm 3269 3807&&xB 0x4004423433857186d975a pm 754974765 3807 849&&vB pl 3269 3142)=true:=by decide +kernel
lemma xA:(true&&vB pl 3142 3166&&xB 0x4004423033856d875a718 pl 754974765 3166 849&&xB 0x7412c244404834a64268a20e390084704404 jE lJ 3269 2325&&vB kr 3269 3807&&xB 0x4c05815c234450504c14e09130e65871875a kr pg 3807 1433&&xB 0x4003414423043858987d98da79c ik hV 3269 1221&&vB kl 3269 3143&&xB 0x60018230400514244874a68420e390090710284 kl iH 3143 341&&xB 0x2c128234420544564274470e685142102 jz jx 3838 2321&&vB ir 3838 2836&&xB 31176537806 ir ir 2836 789&&vB nd 2708 2118&&xB 0x8c244488514e nd io 2118 1025&&vB kh 2708 3838&&vB kh 3838 2452&&xB 0x4412c274468a650 kh ju 2452 1031&&vB km 2708 3838&&vB km 3838 4062&&xB 0x2c244374468a6d0 km ju 4062 1031&&vB ij 2708 3807&&vB ir 2708 3838&&vB jz 2708 3838&&vB it 346 344&&vB np 472 412&&vC 0x6005c118274330400510250714840968258d20e70f3890916526c9251 lh gS&&vC 0xc11014075085895cb24d20e4cf2d16d9719 kt gY&&vB kI 221 207&&xB 0x6c06813423037444054ce48f591 kI ir 207 789&&xB 0x4805825c408560071474550411a15a ks po 345 1113&&vB nD 2269 2133&&vB kg 2269 2329&&xB 0x4444055ca58b705744 kg ju 2329 1031)=true:=by decide +kernel
lemma xD:(true&&vB iX 2269 221&&vB jb 2269 2261&&vB kp 2269 2141&&vB 13578291 2269 2253&&xB 0x4c05814425c450504c10d15065270001074c68d30d350 13578291 pg 2253 1433&&xB 0x6405825c37056136d4742683 nH 754974765 2460 849&&xB 1062683 kX 754974765 1489 849&&vC 0x1400810c15c63874c834930b547 oN 29127&&vC 0x1c02412c2343184385300401040712613655697 ik mP&&vC 0x4002814823463874c83010865871c6 iQ 29127&&vC 0x400581283246307548386187487513 iO oY&&vB kW 3071 2524&&xB 14165026392 kW 920346624 2524 2460&&xB 0x3804423434056d3614756697 14376960 754974765 2460 849&&vC 0x3803413044056467077485ca2121d36141964d6496 nI jr&&vB 14643200 3071 2524&&xB 0x380301442344405652713614756697 14643200 922746935 2524 1489&&vB 937164800 3071 2520&&vB nH 2520 2460&&vB jE 3071 2517&&xB 0x4417428c464e7d081c jE kT 2517 2453&&vB ku 3071 2269&&vB il 3071 477&&vB 357826560 477 472&&xB 0x4806837056006d4756 357826560 687865897 472 593&&vB 77843 477 199&&xB 0x40034144400510c 77843 204850 199 1157&&vB 5591040 477 476&&xB 0x3803034056d2614756 5591040 687865897 476 593&&vB kn 477 412&&vB lN 477 413&&xB 0x500301342444705681613640756 lN 587345955 413 213)=true:=by decide +kernel
lemma xE:(true&&vB ks 477 345&&vB 5857302 477 413&&xB 0x380341302444405653614756 5857302 587345955 413 213&&xB 0x40034130244408510500e14e712653614756 jM jb 477 1237&&xB 0x8110368d64e70f6d0751 le ir 1237 789&&vB iX 477 221&&vB lB 3071 2509&&xB 0x400341302444385102005712653614756697 lB kk 2509 1493&&xB 0x10158d50e4d05d1719 jE pg 1493 1433&&c9 gZ pp pt gU hH mU 11 rD&&sB 3071 gy 3070&&xB 0x7005811022824050865076865cc74d612493007181653 pn 323826899 3070 221&&xB 0x64034128258304440568638774c4444cf6d2 5059795 ko 221 2708&&sB 3071 gD 3055&&vB il 3055 463&&xB 0x10240e612653714696 il il 463 1237&&vB ks 1237 1115&&xB 0x4805c258450575a ks po 1115 1113&&vB lN 1237 3227&&xB 0x4c030144234450558171861975a lN 587345955 3227 213&&vB lM 1237 1236&&vB lM 1236 1240&&xB 0x612653714696 lM lM 1240 472&&xB 0x1c018128234c40e7d27938946964d8499 lg jp 1237 206&&vB lL 1237 1236&&vB it 1236 3831&&xB 0x68c70e610392414316 it it 3831 344&&xB 0x7414425c434c68c5104d2712658 lf kW 1237 2392&&vB hZ 1237 3831&&xB 0x20028218468c70e610392414316 hZ hQ 3831 346&&sB 3071 gA 3067&&vB gZ 3067 2521)=true:=by decide +kernel
lemma xF:(true&&vB il 2521 473&&sB 3071 gC 3063&&xB 0x10240e612653714696757 gZ gZ 3063 3277&&vB kk 3277 3269&&vB mi 2461 412&&vB mb 2461 2253&&vB iZ 2461 2329&&xB 2166388767 mk iC 339 195&&xB 0x20018228468c60e71081e ii ib 343 339&&vB ib 343 339&&vB iq 2247 199&&vC 0x1c01411822010422c0002 2405 455&&vC 0x1c0301182205382440002 151589 455&&vC 0x3c03010432c44050c60071c944a24618d 145635 104025&&vC 0x4c03441c55c644a58c lu oM&&vC 2166387987 kv lt&&vC 1311430 2470 455&&vC 22015034291464 9961510 455&&vC 90173580457837644 10117158 29127&&vC 0x4002815823464c848e 1864135 jr&&vC 0xc13063c738834944b7928538148d7 jS kJ&&vB iZ 2457 2329&&vB kT 3551 2453&&xB 4349556897 46171074603 hV 3551 2245&&xB 44616379381921 51254590400 59978776000 3551 2518&&vB os 2518 470&&xB 20523812234 23991510400 mi 470 412&&xB 17809240340641 mq mo 3551 467&&vB ib 467 339&&xB 0x811035074c85895cb68d64e70f75181f8a1 49392315310 mm 3551 2457&&xB 17809237145761 jo gM 3551 2247&&xB 72946635347441825 ml kU 3551 343)=true:=by decide +kernel
lemma xG:(true&&xB 0x1034c75085895cb40f71b8a1 mj 58902405174 3551 2461&&c9 gN jT jU gL im pb 12 rE&&vC 0x7006816052c620718a5cc4ce490 hE lt&&vB oa 339 2123&&vB iv 339 345&&xB 0x1404428c438010c40088001831a79c iv ip 345 2117&&vB iU 454 3567&&xB 0x50748858934c68c60e70f6d064e iU it 3567 344&&xB 72946650531600539 nC iC 455 195&&vC 0x3802413023430866c7008606688206 nK 29127&&vB hY 455 454&&vB nJ 455 3567&&xB 0x7415c244360748830968d50e38f6d034f3d6719 nJ kW 3567 2392&&xB 0x10328940f7987d989b lc iq 455 199&&vB jA 455 1359&&xB 0x20018228324468c60e70f6d0 jA iH 1359 339&&xB 17809237145371 gP nE 3579 2515&&vB iB 2069 2135&&vB 285283392 2133 92&&xB 0x4468ca34c7d041889c 285283392 kO 92 1156&&vB iB 2133 2069&&vB oS 2133 77&&vB oS 77 199&&vB ju 2133 2069&&xB 0x30118448540758b 3315 oc 2245 77&&vB ju 1543 1031&&vB ky 2393 3409&&xB 0x38068450544614874a5cb610296 ky 886259764 3409 1309&&vB je 465 2321&&vB 1365 465 341&&vB 1365 341 1345&&xB 0x4001022822054462c2 1365 ju 1345 1031)=true:=by decide +kernel
lemma xH:(true&&vB 1235 465 213&&vB 1235 213 1217&&xB 0x4001012811c54462c1 1235 ju 1217 1031&&vB hJ 465 341&&vB iT 2513 2133&&vB lP 2513 213&&vB lP 213 1233&&xB 0x7001015811c57465ca052652012 lP po 1233 1113&&vB 3445 2513 2373&&vB 3510 2513 2497&&xB 0x4417422c4407708 3510 805506096 2497 2069&&vB lO 2513 3069&&vB lO 3069 2518&&xB 0x6402822c37056076c8742683 lO 754974765 2518 849&&vB 3315 2513 2245&&vB nM 2513 3069&&xB 0x8120764e710751 nM kF 3069 2309&&vB 905973174 2513 3069&&xB 0x4417422c440770864e 905973174 lJ 3069 2325&&vB kz 2513 465&&vB ky 2513 2393&&vB gS 2503 455&&xB 0x1400810c11014463873c834a74c68a6c76501ca 95703 ko 3398 2708&&xB 0x10104330640738834924a44b1cf mK 228855 3582 3398&&vC 0x1c02412c21833853033403c10430c06d2613655697 la mP&&vC 0x6c06817446052c620718924a5cc4ce48f591 nN oM&&vC 5371618380 jk kG&&vC 0xc13063c738834944b nO 162279&&vC 0x6126536d5757 721423083 mP&&vB 195520 3583 3551&&xB 2659343 195520 228800 3551 2502&&xB 0x3804423434056c760874a68b 224640 754974765 2502 849)=true:=by decide +kernel
lemma xI:(true&&vB kB 3583 3551&&xB 4349556507 kB lF 3551 2133&&vB ko 3583 3551&&vB kf 3583 3551&&xB 17809237145371 kf jf 3551 2263&&vB kA 3583 3551&&xB 17809237145371 kA hX 3551 2391&&c9 gP pv pw gV jN ol 11 rG&&sB 3583 gz 3581&&xB 17809237145371 gP nE 3581 2517&&vB pu 2517 2513&&sB 3583 gA 3579&&sB 3583 gD 3567&&vB gP 3567 2503&&sB 3583 gy 3582&&vB jV 3159 3807&&xB 0x8110130640834a44b61271369675781f89f jV jR 3807 2253&&vC 0x4005822843060074881843444ce78888e814388 ii jr&&vB jR 2509 2253&&xB 0x50068420574644a58c490610710 gT lF 1358 2133&&xB 97062055118481 nQ lw 1358 1029&&xB 0x4002837056c860e75a nP 687865897 1358 593&&xB 0x48760830924a58d70e40f65439b hY hQ 2774 1358&&vB ib 1111 1115&&xB 0x1c02821843444083027126136967de81e89e ib jp 1115 206&&vB jp 718 206&&vB on 654 650&&vC 0x8110130638740844b612654696757 lQ mN&&vC 0x1400815c65074c874c68d64e ni 29127&&vC 0x38034130240568664760874a5125d6 nR jr&&vC 0x7927d38148d7 iJ px&&vB jG 3807 2774)=true:=by decide +kernel
lemma xJ:(true&&vB 16357848015 3807 727&&vB 7633633735 727 3807&&xB 0x1c02412823463c04086136556967de85e8a0 7633633735 27924211328 3807 654&&xB 0x10208364770868940e38f1cf2536d43d64d68a0821 15267324814 23997276182 727 413&&vB mi 413 412&&vB kG 727 3807&&xB 0x1407418c24430466477c834908c68980e38f18930f kG kT 3807 2453&&xB 0x1c018128224334c40e6526136d56967de8a0 16357847055 28998219456 727 718&&xB 0x1c02412821833433c04083010010436d26136556967de85e8a0 mq 28998219456 727 718&&xB 0x10130640738834a71989f 7633662407 kU 727 1111&&xB 72946635347441825 ml kU 727 1111&&vB hY 727 2774&&xB 0x8110104330638740834944b6126d365469675781f89f7e1 51254397935 59070443575 3807 2509&&xB 0x10130640738834a44b71989f mu gR 3807 3159&&xB 0x10208340e38f6126536d46967578a0821 mt 59070443575 3807 2509&&vB js 3807 2759&&vB jS 2759 3807&&xB 17809237145761 jS ic 3807 3143&&vB kS 3143 3147&&vB kS 3147 2081&&xB 74941881931781 kS lw 2081 1029&&vB jW 3143 2119&&xB 4332775584 jW ip 2119 2117&&vB ms 3143 3147&&xB 72673750184933536 ms ip 3147 2117&&xB 0x10208364770868974b40e38f1cf2536d42d63d74d75978a0821 mj 58902405174 3807 2461&&xB 72946635347441825 mr gR 3807 3159&&vB kn 920 410&&xB 14165026392 kn it 410 344&&xB 0x4c03441c574944a58c70f615 kC lF 1674 2133&&vB og 394 202&&vB og 202 1162)=true:=by decide +kernel
lemma xK:(true&&xB 0x2835844c53c744d150 og 229432 1162 1541&&xB 0x7002834056c774d658 lT 687865897 1170 593&&xB 0x8150758a5cb68d71075181f iZ iA 1433 1159&&xB 0xc110158d5505d185f89f jX kN 1547 1157&&xB 0x40834944b85f8a0 47244643072 kO 1802 1156&&vB 60144225792 1802 1547&&xB 0x24628658c5505d185e89e 60144225792 52613553216 1547 1094&&vB 55848209664 1802 1290&&vB 55848206336 1290 1436&&xB 0x58d5105d181f89f 55848206336 kO 1436 1156&&xB 0x58d50f5505d181f85f89f 64440238080 62277263360 1802 1668&&vB kO 1668 1156&&xB 0x60768a74b34c40e7de8a0 40349356032 kQ 852 1158&&xB 0xc13063c738834944b6d985f gN gN 3935 3551&&xB 0x10104230638740834a44b612713654696757 lB pu 3963 2513&&vC 0x8130638744b7928138d7 jW lt&&vC 0x812077928138d7 ms lt&&xB 0x4003423042862075844ce48089e81f ii jp 3335 206&&xB 0x40030134410600704a89e79f iq iq 3207 199&&vC 0x10104230638740844b7928138948d7 my mQ&&vC 0xc104230638734944b7928137d58d7 jZ mP&&vC 0xc110130640734944b7928937d58d7 hV mP&&vC 0x7927d38148d7 mB mQ&&vB jm 3463 3207&&xB 10892671137 jm 46171077312 3207 2694&&xB 0x3402413c410600730a18789e79f7e1 mA iC 2694 195&&vB 24696157632 3463 1414&&xB 0x30034140410600704a28718789e79f mz iC 1414 195&&vB 24696157655 3463 1415&&vB iq 1415 3207&&xB 0x10130640738834a44b89f jY ic 3463 3335&&vB gM 3463 3207)=true:=by decide +kernel
lemma xL:(true&&vB ic 3463 3335&&xB 17809237145761 js ot 3999 3463&&xB 26671839807706 ke io 1094 1025&&xB 44264026122396 je io 1094 1025&&xB 53066561325274 ji io 1094 1025&&xB 0x28658c50e490718 gT hE 1099 1094&&vB iY 357 341&&xB 0x3c04423033856d875a jg ir 2135 789&&vB io 1089 1025&&xB 0x48068450530640844a600705756 gT lF 3162 2133&&vB ly 905 1803&&xB 0x3803044055864885ca708614746188 iO po 2382 1113&&xB 0x3806842058ca79089c nP jq 348 1089&&vB iO 348 2382&&vB jF 348 92&&xB 0x28658c50e490718 hQ hQ 1309 348&&xB 0x7c00813442058c644a684710898 hJ kN 1309 1157&&xB 0x1400c21027466c868a44c3ce40e iY ir 3335 789&&vB iY 1309 3335&&vB iO 1309 3343&&xB 0x5002042855c648458574c60e710144 iO po 3343 1113&&xB 0x6126d3714655696 jI lM 1624 472&&vB mh 1665 1537&&xB 0x20018224328468c60e6cf710512 ie ie 4027 1615&&vB lk 1615 1611&&xB 0x2c22432842058da85b89c 469763868 60129545784 1611 1539&&vB lU 1611 1610&&xB 0x1812432842057d88da85b89c lU 62277025850 1610 1665&&vB jI 1611 1610&&vB jI 1610 1624&&vB lj 1611 779&&xB 0x5406820832056c50c9614749 lj 754974765 779 849)=true:=by decide +kernel
lemma xM:(true&&xB 0x4002414423431842058988da7db nK kN 1611 1157&&vB hJ 1611 1095&&xB 0x4002814423442051068988da7dc hJ kN 1095 1157&&xB 3243587289 494141469 nU 1611 1225&&vB 117440519 1225 3265&&xB 0x4003414428987d98da 117440519 kO 3265 1156&&vB nQ 1225 3083&&xB 97053469157532 nQ io 3083 1025&&vB pC 1611 1610&&xB 0x24628658c50e5506d8718 iK hE 1610 1094&&vB kE 1611 1099&&xB 0x7424432c450660830918a6ce55070a296588 477103900 iu 1611 3142&&vB hE 3142 1094&&vC 0x3803423045867878882128131d4 22554083349 pa&&vC 0x34658738830a8068881d2793214192512 22554084672 pa&&vC 0x81103207289792813895 mk oY&&vB it 345 344&&xB 0xc164f710751 838860850 229432 1233 1541&&vC 72392275190645578 iY 29127&&vB pQ 1115 345&&xB 0x64008168438574c612014712494 pQ 855638067 345 1233&&xB 0x1408c244448010c88e58c794 iR ip 1115 2117&&vB iv 1115 4059&&xB 0x14044274438010c40070001831a iv lF 4059 2133&&xB 0x70068460544640830a8ca88e788 hE ip 1115 2117&&xB 72691900887418518 hZ hZ 1115 345&&xB 0x48760828930958d6ce40f65470e hQ hY 1115 454&&vB it 380 476&&xB 14165026392 it kn 476 412&&vB od 1946 1736&&xB 97052390642000 od lw 1736 1029&&vB nT 1946 410)=true:=by decide +kernel
lemma xN:(true&&xB 0x50068338574d6136d9 nT 687865897 410 593&&vB 2663040 1946 651&&xB 0x5402433c56c774d613 2663040 687865897 651 593&&vB lT 1946 1170&&vB nz 1946 666&&vB ny 1946 410&&xB 0x38740830934a68a70760f6486d21d3214296 lV lL 1946 1484&&vB nA 1484 454&&vB it 1484 1358&&xB 0x34c4ce650392696418 it kn 1358 412&&xB 0x34c58c70e88f4d261479565481b lR 22906490880 1946 380&&vB kC 1946 1674&&vB nh 1241 1433&&xB 0x58c70e88f61479581b iM 22906490880 1881 380&&xB 0x5402443c55867075cc74d613 mI po 714 1113&&xB 0x20018228468c60e710512 hZ hQ 1497 1358&&xB 0x1404427436846c010c40e70f018 iW lF 857 2133&&xB 0x6c03c574c612015 pd 687865897 2633 593&&xB 28994983756 nV 687865897 857 593&&xB 0x60018230450700810a68a58d20e390652710 hZ iI 3357 1478&&xB 5584601 jI lM 860 472&&xB 0x68c60e64f710512553 7720960 lM 860 472&&vC 0x6c06817052462072ca5525135d6 iK lt&&xB 0x684605446408 ke lw 1430 1029&&vB ji 1430 3999&&xB 0x68460544c40e ji lw 3999 1029&&vC 0x3402814030c6007309187652713615 kx oY&&vC 72946650430912661 iC oY&&vC 0x48030218458470740868d80e108613794888 ib jr&&xB 0x20024128218458c48e4cf51070e61065568c310390 kK nU 1807 473&&vB ks 473 345&&sB 1950 gC 1942)=true:=by decide +kernel
lemma xO:(true&&vB iw 1942 4023&&xB 0x28658c50e54f490718 iw iw 4023 858&&vB hQ 858 346&&vB kK 1950 1807&&vB iM 1950 1821&&xB 0x58c50e54f490718 iM iM 1821 860&&vB 486659904 1950 3862&&xB 0x28618958c50e48f55071861b 486659904 pC 3862 858&&vB pD 1950 1438&&xB 0x30648760858918a1ca28e64f3ce5536d4388508708 pD pE 1438 858&&xB 0x3002413423c410600740808a2871877126136556968937957db8124954d5 pF mo 1950 499&&vB iI 1950 1430&&xB 0x7927d3814855 nW 16357848000 1950 950&&vC 0x3003413c30c60070492471877d2853795 mA oY&&vB 11995755200 950 2742&&xB 0x3402413c410600730a18771861965b89e79f7e1 11995755200 20719862995 2742 243&&vC 72946643986888469 lP oY&&xB 0x58654750834930a20e7cf79080e7186d9 7633662400 lS 950 798&&xB 0x28658c50e54f79080e84f718 14176801600 lS 950 798&&vB hY 950 1942&&xB 10892670747 hY iI 1942 1430&&vB iw 1950 1823&&xB 0x28658c50e54f490718 iw iw 1823 862&&vB iO 862 2382&&vB 6657600 862 718&&xB 0x3c024140534630144a652615756 6657600 587345955 718 213&&vB lS 862 798&&vB iM 862 860&&sB 1950 gG 1822&&vB gQ 1822 1886&&xB 0x40770858964e4cf6d4 kD kD 1886 1946&&sB 1950 gH 1694)=true:=by decide +kernel
lemma xP:(true&&vB gQ 1694 1758&&xB 0x20028224318458c48e54f51070e6106cf68c iw 494260253 1758 1821&&vB hZ 1821 3357&&sB 1950 gz 1948&&vB lm 1948 1436&&xB 0x6406846058c6787888 lW jq 1436 1089&&vB kx 1436 3228&&vB kx 3228 4093&&xB 0x6403441c55c674a58c710412498 kx po 4093 1113&&vB iO 1436 1309&&xB 0x28640770858618c30d60e48735465420e394 iI hQ 1436 348&&vB ll 1436 3228&&xB 0x48034258428620710c4ce01089881979c ll ii 3228 357&&xB 0x1c058234428640088810618c78e212393814493 jr ii 1436 357&&vB hQ 1436 1309&&sB 1950 gD 1934&&vB gQ 1934 1998&&vB nW 1998 974&&xB 0x28940f7927d381489571b nW os 974 1510&&vB iI 1510 1478&&xB 0x20018224328468c60e6cf710512 iw 494260253 1998 1881&&vB nV 1881 857&&vB pd 1881 2633&&vB pc 1881 1609&&xB 0x14074344448010c70f58c615 pc lF 1609 2133&&vB iW 1881 857&&vB hZ 1881 1497&&sB 1950 gA 1946&&vB gQ 1946 2010&&vB pE 2010 858&&vB 187478720 2010 730&&vB mI 730 714)=true:=by decide +kernel
lemma xQ:(true&&vB 119304640 2010 475&&xB 0x48760830a58d70e654 119304640 pD 475 474&&vB 3994560 2010 970&&vB mI 970 714&&vB iM 2010 1881&&xB 0x1801c12844055807015cc74d4d2652040498 ll nI 2010 1241&&xB 0x1c01812844c064834410c58c70e012614 jr iX 2010 221&&vB kD 2010 1946&&xB 0x1400c1102446408349 845 204850 1807 1157&&xB 0x4003413034440c52861892c910500f14f712653615756 ix jf 1679 2263&&sB 4031 gC 4023&&xB 0x20018224328468c60e6cf710512 ie ie 4023 1623&&vB iw 1623 1622&&vB jI 1622 1624&&vB kK 1622 3662&&xB 0x40024230428688858210678e48f20f8145153d5 kK 22554084693 3662 1355&&xB 0x6c068470540830944a8947958d6 iK ip 1622 2117&&vB gT 1622 3831&&xB 0x60068470530640844a7928948d6 gT ip 3831 2117&&vB iV 1622 2774&&xB 0x6c068424544640830574570e60f14f iV lF 2774 2133&&xB 0x68c30d70e6cf6503924934143d5356518 iM lR 1622 920&&vB hQ 1622 3831&&xB 0x30640760858918a34a64e48f6d4388708 hQ hY 3831 454&&sB 4031 gD 4015&&xB 0x20018224328468c60e6cf710512 ie ie 4015 1627&&vB jH 1627 1115&&vB pH 4031 3863&&xB 0x20018224328468c60e6cf710 pH pH 3863 1623&&vB pG 4031 1435&&xB 0x700581282686507652 pG pG 1435 1483&&vC 0x1c01812c2283244205652613715697 kz mP)=true:=by decide +kernel
lemma xR:(true&&xB 0x2002411826826c760000c08e64f51255338c 119275975 pE 1483 858&&xB 0x8120751379881989c 323749075 22554084693 1483 1355&&vB gT 1483 1358&&vB lk 4031 1823&&xB 0x8806811025832822058c67075c92c27926d30144951837d80d5 lk oo 1823 3275&&vC 0x34638758830a44b7868878cb1d22137d41932d7 mg pP&&vC 0x1400811018c63877c834a30b887 lY 29127&&vB 51552193584 3275 3083&&xB 0x5815c30441c58858c90ca24b 51552193584 3770 3083 1667&&vC 0x3803413044057c68878c85ca2121d37941964d6496 54774202419 jr&&vB mf 3275 1739&&xB 8873525196831 mf 22554084693 1739 1355&&vB 520095711 4031 1939&&xB 0x4003014423431842050070491c971861975a65b nx jb 1939 2261&&vB kG 4031 3999&&vB hZ 4031 3357&&vB 95703 4031 1415&&xB 0x1400815c65074c858a74c68d64e710 95703 pg 1415 1433&&vB ix 4031 1679&&vB pe 4031 1807&&vB 53261 1807 3999&&xB 0x1400c210244c3ce40e 53261 229432 3999 1541&&xB 0x54058348574c60f6d0 6656000 687865897 1807 593&&vB 102425 1807 1671&&xB 1311820 102425 229432 1671 1541&&vB 104025 1807 3999&&xB 5371618380 104025 233016 3999 1543&&vB iY 1807 3335&&vB iR 1807 3343&&xB 0x40030244408510500e14e712614756 iR lF 3343 2133&&xB 0x40024130234318400858248e4cf08870e614655 mL iX 1807 221&&vB lv 1807 3999)=true:=by decide +kernel
lemma xS:(true&&xB 0x4003034440c52861892c910500f14f712615756 lv iE 3999 2135&&vB gQ 4031 1950&&sB 4031 gy 4030&&xB 0x20018224328468c60e6cf710512 ie ie 4030 1629&&vB lk 1629 1625&&vB 221512512 1625 605&&xB 0x28660740858968d48e54820e6d3394 221512512 5858688 605 394&&vB mJ 1625 1241&&vB mJ 1241 1497&&xB 0x64008134420574644a58c612014 mJ 587345955 1497 213&&vB lj 1625 605&&vB lj 605 857&&xB 0x500683205749615 lj 754974765 857 849&&vB lU 1625 1617&&vB lU 1617 1622&&xB 0x1812422832056136d4715697 lU 12058670 1622 905&&vB 1885 1625 1617&&vB 1885 1617 3651&&xB 0x1c01812c2243284205 1885 3770 3651 1667&&vB iK 1625 1628&&vB iK 1628 3807&&xB 0x6c068450540830944a705615756 iK lF 3807 2133&&vB gT 1625 3837&&vB gT 3837 3162&&vB 221512525 1625 605&&xB 0x4803021835836c740828968d00e0c850e613215 221512525 jr 605 458&&vB 486541149 1625 1617&&vB hJ 1617 3837&&xB 0x1c0282184344408302712613696 hJ iQ 3837 202&&vB kE 1625 3837&&xB 0x48030218458470740800968d50f549613109 kE oe 3837 714&&sB 4031 gz 4029)=true:=by decide +kernel
lemma xT:(true&&vB ie 4029 1821&&vB jH 1821 1309&&vB jF 1309 3101&&xB 44416610404120 jF jF 3101 92&&vB kq 1309 3101&&xB 0x400304286584480718 kq jF 3101 92&&xB 0x8400c26842058c6792014898 85197125 61203284025 1309 1601&&xB 0x7c00813442058c644a58c50471079200489811a kE hV 1309 1221&&xB 0x20058168208428648770010618c60e010654 kH kz 1309 465&&sB 4031 gA 4027&&xB 4332775584 jZ hV 469 1221&&vC 0x10130640738834a44b7928938148d7 ic kJ&&vC 0x10130640738844b7928938148d7719 jt px&&sB 3415 gJ 2391&&vB kU 2391 343&&sB 3415 gH 3159&&sB 3415 gF 3351&&vB ic 3351 3335&&vC 0x4c04010441c558644510a28b5cc14b7928808c6 iD oM&&vB 39728601445 3415 2375&&vC 0x4c00816831c55c62057497928006158c6 mE mP&&vB 56706993460 3415 3355&&xB 0x10104264868a74b28d70e2d189f7e0 56706993460 kT 3355 2453&&vB jV 3415 3411&&xB 0x10130638834a44b71989f jV mD 3411 2517&&vC 0x38034130240568664760874a8127d37948d6 42530242599 jr&&vC 0x4801813026477c808a58a28d40e68e61379480d34e 7633661959 jr&&vC 0x4c00816831c58c638574944b5cc792800615 40349356069 mP&&vB kT 2517 2453&&sB 3415 gK 1367&&xB 0x10130638834a44b71989f jV mD 1367 469&&vC 0x1400811035c650758974c68d70f li oT)=true:=by decide +kernel
lemma xU:(true&&vB nr 1371 1307&&xB 72691490580903755 nr ju 1307 1031&&vB iT 1371 1367&&xB 72392272020551449 iT 587345955 1367 213&&vB 630458688 1371 1374&&xB 0x5865085cb20e4902d1718 630458688 lE 1374 1308&&vB po 1371 1113&&vB 630456357 1371 1369&&xB 72727364465420119 630456357 po 1369 1113&&vB 13893685 1371 1369&&xB 0xc21026126d4696757 13893685 754974765 1369 849&&vB kX 1371 1489&&vB 886050100 1371 1307&&vB 2340 1307 1291&&xB 4332749899 2340 lw 1291 1029&&vB iB 1307 1563&&vB iS 1371 1374&&xB 0x5000816842055c614774a58c10d7102917923404468987c08c6 gM lI 4093 1371&&xB 0x50068140208420558670744510a28b5cc74d14b7928808c67d8 gM lI 4091 1371&&xB 0x10264768a74b40e8a0 iA kT 3279 2453&&sB 3271 gA 3267&&vB gM 3267 4091&&sB 3271 gF 3207&&sB 3271 gG 3143&&vB gM 3143 3655&&xB 0x10130640734a44b89f gM gM 3655 2247&&sB 3271 gJ 2247&&sB 3271 gK 1223&&vC 0x3402814030c60073091877d2893795 mz oY&&vC 0x3404014432c40c600730904a1871ca7d28937958d6 jm 7079643&&vC 0x1032897927d38958d7 jO mP&&vC 0x10328940f7927d3895 iq oZ)=true:=by decide +kernel
lemma xV:(true&&vB iA 3271 3279&&sB 3271 gz 3269&&vB gM 3269 4093&&vC 0x7927d38148d7 jY kJ&&vC 0xc13063c738844b7928538148d76d9 mF px&&vC 2166387987 jj mP&&vC 0x4005822833063c74881893494ce388548 mL jr&&vC 0x3803023434056866c760874a8128537948d6 49073356845 jr&&vC 0x7927d3814855 16106189775 oh&&vC 0x7927d38148558d7 50465868783 pR&&vC 0xc10423063873c834944b7928138547d58d7 50466058287 pR&&vB kT 4063 2453&&vB 47982840620 4063 3039&&xB 0xc104264868974b24d6ce2d185f7e0 47982840620 kT 3039 2453&&vB mx 4063 2703&&xB 0xc264768974b3ce860 mx kT 2703 2453&&xB 17809237145761 jo gM 4063 3271&&xB 17809237145761 js ot 4063 3527&&vC 0x4002815823464c848e78e7c8814 7516221895 jr&&vB iA 3527 3279&&vB gM 3527 3271&&xB 0x10130640738834a44b71989f mu gR 4063 3415&&xB 72946635347441825 mr gR 4063 3415&&c9 gN jT jU gL iy lp 12 rJ&&sB 4063 gF 3999&&sB 4063 gK 2015&&xB 17815783454881 mt ou 2015 1493&&vB jQ 1493 1433&&xB 0x8168d71075181f jQ kN 1433 1157&&vB 59978772480 1493 1492&&xB 17438980257 57797726208 49073541120 1492 852&&vB hV 1493 1221)=true:=by decide +kernel
lemma xW:(true&&vB mD 1493 469&&vB mC 1493 1437&&xB 0x8110168d70e65075135339441645751659381f89f mC mm 1437 1433&&sB 4063 gH 3807&&sB 4063 gI 3551&&sB 4063 gy 4062&&sB 4063 gz 4061&&sB 4063 gA 4059&&sB 4063 gD 4047&&sB 4063 gG 3935&&xB 0x68438574a30b44b610 ln ju 2392 1031&&vB ln 1368 2392&&vB pS 1368 3146&&xB 0x5843055ca48b4451502d0 pS ju 3146 1031&&xB 0x50758a5cb68d7ce8908d141c45d lE kQ 1368 1158&&xB 0x34464568a74b40e291 jc ju 2500 1031&&vC 0x2002411824431c560268074108c0cd00e64f04d38c kr kG&&sB 3015 gF 2951&&vB gS 2951 1927&&xB 17809237145371 gS jD 1927 4015&&vB pI 4015 3999&&xB 0x70068340574c6ce605 pI 687865897 3999 593&&vB lW 4015 1430&&xB 0x6406831c57466056c8 lW 687865897 1430 593&&vC 0x380281302344086707008606688206 hJ 29127&&vC 0x380341302686647608 nS 29127&&xB 0x4004423043858988da79c iv ip 4015 2117&&xB 0x4003014421842050078987998da nB ip 4015 2117&&vB iI 4015 1478&&xB 0x40030134410600704a8987997dc ld iq 4015 199&&vC 0x10208340e38f6126d4696757 755159085 mN&&vB pJ 3015 3567)=true:=by decide +kernel
lemma xX:(true&&xB 0x3806810442053066070051ca18b44b74d35040a719 pJ hX 3567 2391&&xB 0x10328940f7987d989b8dd kf gM 3015 3271&&xB 0x3806830c420544674924a60f3d071b kA hX 3015 2391&&xB 10892670747 jG nm 3015 3526&&vB 872418560 3526 3342&&xB 0x74470540810a28b691 872418560 ju 3342 1031&&vB jc 3526 2500&&vB jJ 3526 2502&&xB 0x2006843853066071ca18b44b74d35040a719 jJ iE 2502 2135&&vB iu 3526 3406&&xB 0x38068420544674a610 iu iE 3406 2135&&vB iI 3526 1478&&sB 3015 gH 2759&&vB gP 2759 3823&&xB 17809237145371 gP nE 3823 3271&&vB kk 3271 3269&&sB 3015 gG 2887&&vB gP 2887 3951&&xB 0xc13063c738834944b6d9 gP gP 3951 2503&&sB 3015 gK 967&&vB jG 967 1990&&xB 10892670747 jG nm 1990 1478&&vB jc 1478 2500&&xB 33714456797 nF kQ 1478 1158&&xB 0x68420544674a610 889195840 805506096 1478 2069&&xB 0x2c660748830a64a75069670a40a lO jF 1478 92&&xB 0x7987d989c8dd pk jm 1478 1222&&xB 0x2006843853066071ca18b44b74d35040a719 jJ iE 1478 2133&&xB 0x50748858a5cb34c68c60e71075164e nl kW 1478 1368&&xB 0x38068420544674a610 iu iE 1478 2133&&xB 0x2c18c24430c47c834988e40f jw kN 3838 1157&&vB 100688262 2710 3838)=true:=by decide +kernel
lemma xY:(true&&xB 0x18128260770834c40e652696 100688262 jF 3838 92&&vB 201376524 2710 3838&&xB 0x28218340830970e60f6d2696 201376524 jF 3838 92&&vB pK 2710 3838&&vB pK 3838 2398&&xB 0x7414422c30843c868d40e pK 237626 2398 1669&&vB ir 2710 3838&&vB jw 2710 3838&&vB lG 2710 3838&&vB lG 3838 4094&&xB 0x4417422c33c76c864e lG ir 4094 789&&vB mH 2710 3838&&xB 0x4418c22c44078887ce mH kN 3838 1157&&vB jz 2710 3838&&vB kY 2710 3838&&xB 0x2822c30c420570574924268415b kY jx 3838 2321&&vB jk 2710 3838&&xB 0x2c18c24430c47c834924a88e40f jk iA 3838 1159&&vB nJ 2710 3838&&xB 0x5c144274350738868920c58d40c70f24c6526d8 nJ kW 3838 1368&&vB ko 2710 2708&&xB 0xc13c738834944b6d9 no ko 2710 2708&&c9 gY pL pM jK hH mV 11 rK&&xB 0x8168d64e710751513 852172850 886259764 1245 1309&&vC 0x7002815826865071c8 340788480 455&&vC 0x4003013425864874c8 5058560 455&&vC 0x4002815823464c8 og 455&&vC 0x380301342686607648 117469184 455&&vC 0x48760830a58d70e654 ll jr&&vC 0x1403012c31845843c75c924a4d0284 13110450 104025&&vC 0x3413034444052462ca5525d6 kL 15208122&&vC 0x6006817447052072ca5135d6 iS oM)=true:=by decide +kernel
lemma xZ:(true&&vC 0x6406817446055c64874c844a58b2cc18d1ce30e34e jJ oM&&vC 0x7002412826866c7008 469763840 455&&vC 0x3c0241282346007408 108160 455&&sB 4091 gF 4027&&xB 0x7987d989c8dd ph oq 4027 3243&&vB kI 3243 1705&&xB 0x7c03410444c58cc444150584892 kI kN 1705 1157&&vB jp 3243 3818&&xB 0x8801812844055817075cc74d4d26527d8792 jp nI 3818 1241&&vB lu 3243 3067&&xB 0x50068120558670730944a28b5c974d5526d3 lu 1022365440 3067 1818&&vB kL 3243 4091&&xB 0x18330440558370744910a28b5cb74d2c95526d3 kL ng 4091 1563&&vB jL 3243 4059&&xB 0x50068118230308420558470740544910a28b5c374d2c95526d30c9 jL mM 4059 1819&&vB gM 3243 4091&&xB 0x8006811023858cc74d4057d2653056357498880 jR mD 3243 469&&vB ov 3243 4091&&xB 0x50068118208440558470710a5cc74d4d26522800407d8792880 ov pn 4091 1497&&vB pg 1497 1433&&xB 32623937757 52626398321 835132529 3243 3099&&xB 0x8805814058cc5cd7d279801c31d kp hV 3099 1221&&vC 0x4417422c35c43c76c84c924a64e5071d040a70a296588 920350080 503441310&&vC 0x1c018124328434c 108186 104025&&vC 0x1c030334440558670044910a28b5c374b2c95526d36520c6246498 869219520 971247225&&vC 0x4c02c16030441c55865c910a5527007520c6486 lH 7079643&&vC 0x7415c32c47075896d3 ng 15208122&&vC 0x3803433044057065477485ca2126d3614196496 971243577 jr&&xB 0x5006811c208420558670434510a28b5cc7451502d1412440646498606 jf lI 4091 1371&&vB il 4091 1497&&vB ij 1497 475&&vB 1863687 1497 969)=true:=by decide +kernel
lemma yD:(true&&xB 0x70058110238574c5cd612493014 1863687 po 969 1113&&vB 318844947 1497 1233&&xB 0x70058140574c5cd652 318844947 po 1233 1113&&xB 0x58d40e70e51339368d4d9 kn kn 1497 412&&vB 306782226 1497 1177&&xB 0x70068110258340574d6d3658 306782226 754974765 1177 849&&xB 0x1405c174244434010c58070e4cc01248c614 jM kp 1497 2141&&xB 0x70058140574c5cd652 iX nI 1497 1241&&vB lg 1497 475&&xB 0x70058110238574c5cd61249301450165305a lg nI 475 1241&&xB 0x1405c144274438010c58d40070065201831a ik kp 1497 2141&&vB pB 4091 3067&&xB 0x70058110240574c5cd14e61249301450130d65305a pB ku 3067 1245&&xB 0x70058140574c5cd652 ku ku 4091 1245&&xB 0x1405c17424441800404c764834a10c58a70e1cc01248c61430a 6125015 ku 4091 2269&&sB 4091 gK 2043&&xB 0x7412c21034435074084c958268d20e70f0836493430576c92435c3 kt gY 2043 2710&&sB 4091 gJ 3067&&vB nX 3067 2395&&vB jH 2395 347&&vB oc 347 2123&&vB oc 2123 1099&&xB 0x3c02814830c458534644c150404 oc 237626 1099 1669&&vB kq 347 3067&&vB kq 3067 1107&&xB 0x6c028210340568674c700 kq 754974765 1107 849&&vB jF 347 346&&vB jF 346 1114&&xB 0x70028258340568674c6d2 jF 754974765 1114 849&&vB pN 347 345&&vB pN 345 1113&&xB 0x64048104440574c704116580 pN 855638067 1113 1233)=true:=by decide +kernel
lemma yE:(true&&vB hZ 347 345&&vB kH 347 331&&vB hQ 347 346&&vB iH 347 339&&sB 4091 gH 3835&&vB nX 3835 3163&&vB jH 3163 1115&&sB 4091 gG 3963&&vB gZ 3963 3417&&vB lB 3417 3963&&vB 325 2135 1115&&xB 70387032932869 325 lw 1115 1029&&vB ji 2135 87&&xB 53066558670481 ji lw 87 1029&&vB 2340 2135 2119&&xB 74916112126280 2340 lw 2119 1029&&vB 620759397 2135 3807&&xB 0x3c044218338514808b6d875a 620759397 ir 3807 789&&vC 0x14010144640738834a30b kF 29127&&xB 0x3c00c23026c544214e74239809a jg ir 3067 789&&vC 0xc13063c744b6126d3757 kB lt&&vC 0xc13063c744b553 ja lt&&vB ln 2905 2392&&vB 1331205 2905 345&&xB 0x6c00c238574c612014 1331205 687865897 345 593&&vB 85217280 2905 344&&xB 0x50068338574c6126d2 85217280 687865897 344 593&&vB pd 2905 2633&&vC 0xc10423063873c844b5534d4 lC mQ&&vB iW 2905 857&&vB jg 2905 3067&&vB ow 2545 377)=true:=by decide +kernel
lemma yF:(true&&vB ow 377 1393&&xB 0x10340f79281489571b ow 221564941 1393 857&&vB ik 2545 473&&xB 0x5c17428c458d70e8901113934144415198134df65f mC mm 2545 2457&&vB jb 2545 2513&&vB hV 2545 2283&&xB 0x4801818c23040057c834a58488e111794 hV kH 2283 331&&vB jt 2545 2425&&vB jt 2425 3441&&xB 0x10340f7928148958d771b jt 766955565 3441 2905&&c9 ou ox oy gV nY 658066001 11 rL&&xB 0x5006842055c68c974a58c71029179589b iD 1022365440 3197 1818&&vB oA 3381 3133&&xB 0x40030428671889e oA oA 3133 117&&vB 18253681745 117 3069&&xB 79188534593692 18253681745 jF 3069 92&&vB iY 3381 1309&&vB hJ 3381 1309&&vB oz 3381 3382&&xB 0x28658c50e4905d171889e oz 57811406144 3382 2426&&vB 22906406208 2426 378&&xB 0x24680e78f8905526d8 22906406208 lS 378 798&&vB iD 3381 3629&&vB iD 3629 3197&&vB iE 3381 3101&&vB iE 3101 3197&&xB 0x5006842055c640974a58c70929161545b6c9 iE 1022365440 3197 1818&&xB 0x8806811024058c614844b18c74d7d8020 mE hV 3381 1221&&vB hX 3381 4029&&vB hX 4029 3351&&xB 0x38010368320544628974940f60f71b hX kA 3351 2899&&vB nV 2899 857)=true:=by decide +kernel
lemma yG:(true&&vB ln 2899 2392&&vB 166440 2899 2635&&xB 0x24110340534b14f 166440 204850 2635 1157&&vB iW 2899 857&&vB jg 2899 3067&&vB 738380588 2899 2971&&xB 0xc104264868974b24d7ce80f8d139b44b2db 738380588 kT 2971 2453&&c9 gR oB oC gU lD 709361258065 11 rM&&vB iD 4093 3197&&vB ib 4093 1393&&xB 0x7006811025822057465ca8920937936588184c0600 ib nI 1393 1241&&vB kz 4093 1497&&xB 0x1407414425c418010070740858a68c1d2640018 kz kp 1497 2141&&vB jf 4093 3797&&xB 0x5000816842055c614774a58c10d710291352400446498019658 jf lI 3797 1371&&vB hX 4093 4061&&xB 0x38068420544674a610 hX hX 4061 1367&&xB 21614863819 lJ 886259764 1367 1309&&vB iJ 4093 2545&&xB 0xc13063c738844b7928147d58d76d9 iJ 766955565 2545 2905&&c9 gX oD oE gL im pf 12 rN&&sB 4093 gK 2045&&vB kZ 2045 1493&&xB 0x2c144210374320738728968908124d3c77076d00c11d9 kZ gY 1493 2710&&sB 4093 gJ 3069&&vB gR 3069 2421&&vB hX 2421 2389&&vB 3445 2389 2373&&vB kF 2389 2309&&vB iH 2389 341&&vB lJ 2389 2325&&vB ky 2389 2393)=true:=by decide +kernel
lemma yH:(true&&vB iE 2389 2133&&sB 4093 gH 3837&&xB 0x1c02412821843443c04083020020847928138956964d85597db49c65c718 mo pF 3837 730&&vB oe 730 714&&vB ic 3837 3173&&xB 0x48030218400558440810b14280e2c88827948c8202 56908320117 kH 3173 331&&vB hX 3837 3159&&vB iu 3159 3166&&xB 0x28658c50e4905d1718 iu iS 3166 3162&&vB lX 3159 2135&&vB ky 3159 3807&&xB 0x4c01815c258450514810a08b65875a ky pg 3807 1433&&xB 0xc11023063c740844b7926556968d74987db81c5dd iJ 971477049 3837 2649&&vB kp 2649 3067&&xB 0x4c03441c55c674944a58c70f615 kp oe 3067 714&&xB 0x7414428c32c470740858a68d80f5081d38957db 58888252800 511303710 3837 921&&vB lf 921 411&&sB 4093 gG 3965&&xB 0x10130640738834a44b71989f 59978550775 ou 3965 2545&&sB 4093 gF 4029&&vB gR 4029 3381&&xB 0x70010240574c14e612014317 iN lF 2382 2133&&xB 0x70010340574c14f612015317 ja lF 2892 2133&&xB 0xc13063c738834944b553 kJ iP 974 846&&xB 0xc21023ce40e6d4715757 11714604 939753528 846 1556&&vB pO 1556 3102&&xB 0x70344474f3d00c4404 pO 229432 3102 1541&&vB oi 846 2318&&xB 0x2c15c23834c8503091543443 oi 12058670 2318 905&&vB pU 846 2894&&xB 0x2c14435c4349550 pU 237626 2894 1669&&vB pT 846 969)=true:=by decide +kernel
lemma yI:(true&&xB 0x81103612654715757 pT 855638067 969 1233&&vB ja 846 2046&&vB ja 2046 2892&&vB iN 846 2046&&vB iN 2046 2382&&vB jw 846 2046&&xB 0x3423034052462072ca4ce48f591 jw iQ 2046 202&&xB 0x3c03423034052462072ca5525135d6 jj oe 846 714&&xB 0x7001025834057461485c944b20c24c612014495515 jj kp 2894 2141&&vB 9437220 2892 2314&&xB 18293212432 9437220 lw 2314 1029&&vB nd 2892 2820&&xB 18287707150 nd lw 2820 1029&&vB 20485 2892 342&&xB 22008522884110 20485 lw 342 1029&&vB iN 2892 2382&&vB jw 2894 4062&&xB 0x44274338868908b3c86c80cb jw ir 4062 789&&vB iN 2894 2382&&vB lC 2894 2892&&xB 0x1403017425c318454070858964e4cf012614 mL nI 2894 1241&&vB nO 2894 4062&&xB 0x2006833852c614074944618c60f nO lX 4062 2135&&xB 0x5006832055c674944a58c70f615 oP iS 2894 3162&&sB 3022 gH 2766&&vB iP 2766 2638&&vB 151589 2638 2118&&xB 0x8408c230344488514e 151589 mh 2118 1537&&xB 0x2c18c24435c47c884e894 oi 62277025850 2638 1665&&vB 2925 2638 2758&&vB 2925 2758 3807&&xB 0x3c02414423432c44050c6148 2925 237626 3807 1669)=true:=by decide +kernel
lemma yJ:(true&&xB 0x1408c218330448084888e794 1331525 61203284025 2638 1601&&vB jw 2638 3838&&vB lr 2638 3838&&xB 0x1401818c24433047c834988e40f lr kN 3838 1157&&vB iN 2638 3838&&xB 0x7006826054465085ca28c20e490 iN hE 3838 1094&&xB 0x5006820832442055867052ca6000150c6197155557 jj kE 2638 1099&&sB 3022 gG 2894&&vB mK 2894 3910&&xB 4347958287 mK 228855 3910 3398&&sB 3022 gF 2958&&vB iP 2958 2830&&vB 845 2830 4030&&vB 845 4030 1807&&vB 1311045 2830 330&&xB 0x1407421834806c8614 1311045 687865897 330 593&&xB 0x40028258348754834c1ce4cf214 3461133 5858688 2830 394&&vB 2396745 2830 590&&xB 0x1401827433006890c06cf012615 2396745 754974765 590 849&&vB ja 2830 4030&&xB 0x8801034058cc14f792015317 ja ip 4030 2117&&vB iN 2830 4030&&xB 0x8801024058cc14e792014317 iN ip 4030 2117&&xB 0x8801024058c614844b5cc792014 kv ip 2830 2117&&vB lr 2830 4030&&xB 0x4003423032862071890c95894ce48f lr iQ 4030 202&&xB 0x7001015834057461475c944b1cc24c6120134954d5 mP kp 3022 2141&&vB jj 3022 2894&&vB 10383399 3022 3020&&xB 0x70058110240574c5cd14e34e61249301430e3934d4 10383399 kp 3020 2141&&vB lC 3022 2892&&vB 11448363 3022 3020)=true:=by decide +kernel
lemma yK:(true&&xB 0x70058110340574c5cd14f34f61249301530f3d34d5 11448363 kp 3020 2141&&vB lz 3022 2702&&xB 0x5c12c274344450768958d70f655 lz pg 2702 1433&&vB jk 3022 4062&&xB 0x5c144274320450738468908b58d40470f2c4 jk 886259764 4062 1309&&xB 0xc13063c738834944b553 kJ iP 3022 2894&&vB oh 3022 974&&vB kG 974 4062&&vB iP 3022 2894&&vC 3258770772 mR mN&&vC 0x4c01813030441c558440544910a28b5c32c95520c9 mS 15208122&&vC 0x1403015c32c42401064075805464cf012486 lv oM&&vC 0x4c00c12441c55863053ca28b5c514b2d1440015546 oP oM&&vC 0x4415c32c44075894cf oI 15208122&&vC 0x3803411023025864c7488400 kI 29127&&vC 4347958287 oW oT&&vC 0x1400c11014464075895cc24d4cf oR oT&&vC 0x3c01433044032462c618a0c4440004 oX 104025&&vC 0x4c05c35844463c72c90ca34c010 13315200 104025&&vC 0x1401032c628944c40f 208050 oT&&vC 0xc01015802813453c61475c92c14010474c6552006 oj oM&&vC 0x3c03414052462ca5525d6 kC lt&&vC 0x1c03011832c44053c04d25525d6 pc lt&&vC 0x3c03013432c44050c600704944a5524935d6 jh ix&&vC 0x3c03413034444052462ca5525d6 jv jL&&sB 3791 gJ 2767&&vB jL 2767 3039&&xB 0x6c06813423037447052462072ca1501115525135d6 jL mM 3039 1819&&sB 3791 gI 3279&&vB jh 3279 3551&&xB 0x10328940f612653715757 jh jf 3551 2263&&sB 3791 gG 3663)=true:=by decide +kernel
lemma yL:(true&&vB jh 3663 3935&&xB 0x10104330640734924a44b1cf612713655757 jh jf 3935 2263&&sB 3791 gF 3727&&vB ix 3727 1679&&sB 3791 gC 3783&&vB ix 3783 4055&&xB 0x1c02811832c40c534540030944124404410500f14f7d28937958d6 ix gM 4055 3271&&vC 0x3c03414444052462ca5525d6 15445632 oM&&vC 0x3c03413034052462ca5525d6 oe mP&&vA hU a3 (B 3791)&&sB 3791 gK 1743&&vB jv 1743 1679&&vC 0x1402c11823824471c8202 149796 455&&vC 0x10130640738834a44b 220533 162279&&vC 2166387987 mO oM&&vC 0x1c02411823432c44053003810404d25524945d6 jM mP&&vC 0xc13063c738834944b553 iP kJ&&vC 0xc13063c744b7928538d7 44023582761 lt&&vC 0x1400c18c684738834930b808 mv 29127&&vC 0x1401010c28c68878485cc58d54e jX 29127&&vC 0x14008110174638764834a30b707 nM 29127&&vC 0x3c03013432c44050c600704944a7d28537958d6 jo ix&&vC 0x6c06813423034444052462072ca7057445525135d6 mM jL&&vC 0x20024128218460c68e4cf710392414655316516592 nU kK&&vC 0x4c750830958a28d20e48f1d06d8719 lL lV&&vC 0x48018130400764810a58a28d70e4c7614 iX jr&&vC 0x48018130264700808a58a28d40e60e50821339368d lg jr&&vC 0xc11023063c740844b6128538946556967577928d7 61218459705 px&&vC 0xc13063c738834944b6d9 kA pJ&&vC 0x4c03441c55c644a58c612640746 587348195 oM&&vC 0x1401813024432c120738764908168124d3c77471cd341 nv kG&&vC 0x20068138560730b74d lX 162279)=true:=by decide +kernel
lemma yM:(true&&vC 0x3c03011433444030c60072c904a10924a18a4471ca7d28937958d6 gM ix&&vC 0x3c03013432c44050c600704944a6526d3615756 kf ix&&vC 4347958287 228855 mK&&vC 2166387987 oL 15208122&&vC 0x1400c15c654738834930b508 lx 29127&&vC 0x1401815c23032c14c834944354e lz kG&&vC 0x1400c10425c6507548 ly 455&&vC 0x1400c10424463873c8349 188462 975&&vC 0x1401010c24464073c85cc58d54e 14909496 29127&&vC 0x1400c11014464075085895cc24d20e4cf oK kG&&vC 0x1403015c25032c45800c64075482894ce012486 kH mP&&c9 68719476735 oF oG gO gW iz 14 rO&&xB 17809237145761 jo gM 2015 1223&&gB jo 10 14 2015&&xB 0x10328940f7987d989b8dd kf gM 2031 1223&&gB kf 10 14 2031&&xB 0x10328940f7927d38958d7 jh gM 2039 1223&&gB jh 10 14 2039&&vB kd 2043 1935&&gB kd 11 14 2043&&vB kd 2045 1935&&gB kd 11 14 2045&&vB kd 2046 1935&&gB kd 11 14 2046&&vB kd 2047 1935&&gB kd 11 14 2047&&vB oq 3039 2255&&gB oq 11 14 3039&&xB 0x7987d989c8dd ph oq 3055 2255&&gB ph 11 14 3055&&xB 0x1c02811832c40c534540030944124404410500f14f7d28937958d6 ix gM 3063 1223&&gB ix 10 14 3063)=true:=by decide +kernel
lemma yN:(true&&vB nE 3067 2515&&gB nE 11 14 3067&&vB ix 3069 2765&&xB 0x1407413025c32c424010670740858054668d50f012613486 ix lI 2765 2393&&gB ix 10 14 3069&&xB 0x7001013425832811c57464085c92c168c50f6120134951830d5 ix lI 3070 2393&&gB ix 10 14 3070&&gB gZ 11 14 3071&&gB gN 12 14 3551&&vB gS 3567 455&&gB gS 10 14 3567&&xB 0x7927d38148558d7 nL gN 3575 3551&&gB nL 12 14 3575&&gB gP 11 14 3579&&xB 0x10328940f612653715757 jh jf 3581 2261&&vB oX 2261 2133&&vB oX 2133 2119&&xB 0x3c03034444052462ca oX 233016 2119 1543&&vB kx 2261 213&&xB 0x6403421c57468ca68c81079c kx 40349204517 213 337&&xB 8892955564063 39258685476 kM 337 133&&vB 3315 2261 2245&&vB oV 2261 2245&&vB oV 2245 3039&&xB 0x48030174218400558440770810b64e614 855641331 kH 2261 333&&vB iY 333 341&&vB ld 2261 213&&xB 0x1400812c620774c68d710 oW jx 213 2321&&vB 839068850 2261 3069&&xB 0x8120768d64e710751 839068850 lJ 3069 2325&&vB 212211 2261 2245&&xB 0x8120768d710751 208050 jx 2245 2321)=true:=by decide +kernel
lemma yO:(true&&vB iE 2261 2133&&gB jh 10 14 3581&&xB 0x1c01812c228324420565875a71b 788532207 pu 3582 2513&&gB 788532207 10 14 3582&&gB gP 11 14 3583&&gB gN 12 14 3807&&xB 0x10104330640738834944b71965b 788532207 kk 3823 3269&&gB 788532207 10 14 3823&&xB 0x7927d38148558d7 nL gN 3831 3807&&gB nL 12 14 3831&&xB 0x10240e612653714696 il il 3835 473&&gB il 10 14 3835&&xB 0x70740858968d50f6d3 kD kD 3837 922&&vB lT 922 410&&vB lT 410 1170&&vB py 922 410&&vB py 410 1176&&xB 0x70058340574d6d3658 py 687865897 1176 593&&vB 5858688 922 394&&vB 7987200 922 906&&vB 7987200 906 909&&xB 0x68d60e64f710552513493 7987200 lM 909 472&&xB 0x20768d7ce84f8905133db41c lS 27924211328 922 654&&vB kC 922 651&&vB kC 651 1674&&vB 369190272 922 410&&xB 0x48750858a34c658 369190272 it 410 344&&vB lR 922 920&&gB kD 10 14 3837&&xB 0x4418c25c32c44078885897ce4cf854 kd 62292471482 3838 1679&&vB jX 1679 1547&&xB 0x20768d6cf71075151381f 62292471424 65446874880 1679 1818)=true:=by decide +kernel
lemma yP:(true&&vB 60144222208 1818 1547&&xB 0x58d5505d185f89f 60144222208 kO 1547 1156&&xB 0x20728968d6d075181f8a1 47982840576 kQ 1818 1158&&vB mw 1818 1802&&xB 0x58c50e54f5d171889e 65446871040 49073541120 1818 852&&vB 56720624896 1818 1306&&vB 56720621568 1306 1436&&xB 0x50758a5cb68d71075181f 56720621568 kQ 1436 1158&&vB mx 1679 1671&&xB 17809237145761 mx iA 1671 1159&&xB 0x810c168d64f71075151355381f85f 62292467770 mm 1679 1433&&xB 8873525196831 62292233914 64440241980 1679 1803&&vB mw 1803 1802&&xB 0xc110240834944b85f8a0 mv kN 1803 1157&&vB 60144225848 1803 1547&&xB 0x810c110158d50f5505d181f85f89f 64440238140 62277263418 1803 1669&&vB kN 1669 1157&&vB 55848209716 1803 1291&&vB 55848206388 1291 1433&&xB 0x8110158d5105d181f89f 55848206388 kN 1433 1157&&xB 0x8120768d71075151381f 53700406450 56720624948 1679 1307&&vB iZ 1307 1433&&gB kd 11 14 3838&&xB 0x10240e612653714696757 gZ gZ 3839 3071&&gB gZ 11 14 3839&&gB gN 12 14 3935&&xB 0xc13063c73883496d9 gS gS 3951 455&&gB gS 10 14 3951&&xB 0xc13063c738834944b7928538147d58d76d9 nL gN 3959 3551&&gB nL 12 14 3959&&gB lB 10 14 3963&&xB 0x10104330640738834924a44b1cf71965b gP nE 3965 2515)=true:=by decide +kernel
lemma yQ:(true&&gB gP 11 14 3965&&xB 0x1c02811822c4205302340385401444042100005142652713614756697 lB pu 3966 2513&&gB lB 10 14 3966&&xB 0xc13063c738834944b6d9 gP gP 3967 3583&&gB gP 11 14 3967&&gB js 11 14 3999&&xB 0x6005c118274330400510250714840968258d20e70f3890916526c9251 lh gS 4015 455&&gB lh 10 14 4015&&xB 0x10328940f7927d38148958d7 hW ot 4023 3463&&gB hW 11 14 4023&&xB 0x7001013425832811c57464085c92c168c50f6120134951830d5 ix lI 4027 3147&&vB gT 3147 1099&&vB jx 3147 3143&&xB 17759830845259 jx jx 3143 2321&&vB li 3147 3083&&xB 0x10250858a5cb70868a74b li jx 3083 2321&&vB 630458725 3147 2127&&xB 0x6005c118274400568250714a08b65270a28b 630458725 kz 2127 465&&gB ix 10 14 4027&&xB 0x38034130244440568664760874a5125d6 6125015 pB 4029 2253&&vB 630607872 2253 2252&&xB 0x4805c160504c74d7ce3517948da 630607872 37581107235 2252 197&&vB kM 197 133&&vB 119304192 2253 204&&xB 0x4c034464588e7948da nT jq 204 1089&&vB pA 2253 207&&vB pA 207 3567&&xB 0x4c00816813436456ce614741 pA 754974765 3567 849&&vB nG 2253 3265&&vB lK 2253 3269&&vB jg 2253 3143&&vB jg 3143 2135)=true:=by decide +kernel
lemma yR:(true&&vB nS 2253 3269&&xB 0x4003414423043858987d98da nS kN 3269 1157&&xB 0x78030118274400514250868a4ce650812097898 nR ii 2253 357&&vB jz 2253 3269&&xB 0x8110164834a44b68a70e74b jz jx 3269 2321&&vB 630607909 2253 2127&&xB 0x6005c118274400514250738830a68a091652711 630607909 kz 2127 465&&gB 6125015 10 14 4029&&xB 0x8806811025832824058c67071485c92c244208c74d0c820c7926d301449518c3097d8255 1039404925 oq 4030 2255&&gB 1039404925 11 14 4030&&gB ia 12 14 4031&&gB gN 12 14 4063&&vB gP 4079 3015&&sB 3015 gI 2503&&gB gP 11 14 4079&&xB 0x7927d38148558d7 nL gN 4087 4063&&gB nL 12 14 4087&&gB ig 12 14 4091&&sB 4093 gE 4061&&vB gX 4061 4063&&xB 72946635347441825 gX gN 4063 4063&&gB gX 12 14 4093&&vB hW 4094 3022&&sB 3022 gK 974&&sB 3022 gI 2510&&vB mK 2510 3582&&gB hW 11 14 4094)=true:=by decide +kernel
lemma yS:(true&&qB io 4 3 [] [] 1025&&qB kM 8 4 [] [(jl,4)] 133&&qB kN 20 6 [] [(kM,5),(io,4)] 1157&&qB 36507361280 3 1 [] [] 132&&qB kO 9 3 [] [(36507361280,2)] 1156&&qB hV 36 8 [] [(kN,7),(jl,4),(io,4),(kP,4)] 1221&&qB kQ 20 5 [] [(kO,4),(lZ,4)] 1158&&qB iA 35 8 [] [(lY,7),(kN,7),(kQ,6),(jl,4),(io,4)] 1159&&qB jm 35 7 [] [(kQ,6),(37580966080,4),(kO,4),(kP,4),(lZ,4)] 1222&&qA 455 9 3 [] [] a3&&qA lt 20 5 [] [(nZ,4)] a3&&qB lw 4 3 [] [] 1029&&qB ju 8 4 [] [(lw,4)] 1031&&qB ir 20 6 [] [(mW,5),(mX,4),(163880,4)] 789&&qB lE 20 5 [] [] 1308&&qB 204850 8 4 [] [(lw,4)] 1157)=true:=by decide +kernel
lemma yT:(true&&qB 886259764 35 8 [] [(kc,7),(kV,7),(lE,6),(oH,5),(kg,5),(mY,5),(mZ,5),(nd,4),(lw,4)] 1309&&qB mM 60 9 [] [(749734700,9)] 1819&&qB 14683704 14 5 [] [(10488360,5)] 1547&&qB ng 32 7 [] [(954204216,7),(14683704,6),(nf,5),(iB,5)] 1563&&qB 229432 9 4 [] [(lw,4)] 1541&&qB pg 35 8 [] [(nh,7),(ni,7),(mY,5),(13107250,5),(oH,5),(kg,5),(kh,5),(mZ,5)] 1433&&qA 104025 18 4 [] [(102425,4)] a3&&qB 1022365440 35 7 [] [(749734656,6),(nj,5)] 1818&&qB oL 32 7 [] [(lx,7)] 1803&&qB 12247086 36 7 [] [(11182122,7)] 909&&qB 937168320 56 8 [] [(iS,8)] 1498&&qB oJ 64 9 [] [(lz,9)] 911&&qB 15978300 63 9 [] [(oI,8),(jw,7),(kF,7),(lx,7),(kc,7),(ly,5)] 1807&&qB ip 20 6 [] [(io,4)] 2117&&qB ma 36 7 [] [(ip,7)] 2125&&qB hV 36 7 [] [(ip,7)] 2245)=true:=by decide +kernel
lemma yU:(true&&qA 29127 20 5 [] [(20805,4)] a3&&qB iZ 35 7 [] [(jQ,6),(kR,5)] 2329&&qB jp 35 7 [] [(iQ,7)] 206&&qB 687865897 8 4 [] [(mX,4)] 593&&qB jR 64 9 [] [(ma,8),(hV,8),(mb,8),(md,8),(jq,5)] 2253&&qB iC 20 5 [] [] 195&&qB on 18 4 [] [] 650&&qB iD 35 7 [] [(ip,7)] 2119&&qB 54774414528 63 8 [] [(jp,8)] 2254&&qB mg 36 5 [] [(me,5)] 2250&&qB mf 35 7 [] [(iC,6),(me,5),(20406075411,5)] 203&&qB lF 20 6 [] [(805306416,4),(lw,4),(oa,4)] 2133&&qB kH 36 8 [] [(iR,7),(oa,4),(mG,4)] 331&&qB it 18 7 [] [(mG,4)] 344&&qB kW 36 8 [] rC 2392&&qB 587345955 20 5 [] [(nn,5)] 213)=true:=by decide +kernel
lemma yV:(true&&qB iE 35 7 [] [(lF,7),(iT,6),(ju,5),(oS,5)] 2135&&qA mN 36 7 [] [(lA,6),(iR,6),(iN,6),(kc,6)] a3&&qA oM 35 6 [] [(lt,6)] a3&&qB 754974765 16 5 [] [(km,5)] 849&&qA 195 4 2 [] [] a3&&qA 715 8 3 [] [(195,3)] a3&&qA oT 18 5 [] [(lq,4)] a3&&qB kT 35 7 [] [(jl,4),(kS,4)] 2453&&qB kn 18 5 [] [(np,5),(5857280,5)] 412&&qB gY 63 9 qD [(nt,9)] 919&&qB gY 63 9 [gK,gI,gH,gG] [(nt,9)] 2966&&qB kp 36 7 [] [(lA,7),(lF,7)] 2141&&qA oY 20 4 [] [] a3&&qA oZ 36 6 [] [(oT,6),(mI,5),(2928651,5),(oY,5)] a3&&qB gS 64 9 pZ [(hY,9)] 967&&qB gS 64 9 [gD,gA,gz,gy] [(kG,9)] 919)=true:=by decide +kernel
lemma yW:(true&&qB gS 64 9 [] [(kG,9)] 982&&qB jb 36 7 [] [(lF,7)] 2261&&qB 3770 12 5 [] [(3250,5)] 1667&&qB 237626 15 5 [] [(229432,5)] 1669&&qB nm 56 9 [] [(nl,9)] 2514&&qB kk 56 9 [] [(jb,9)] 2513&&qB jx 18 7 [] [(3380,5),(je,4)] 2321&&qB oc 15 5 [] [(ob,5)] 77&&qB iQ 20 7 [] [(od,4),(mG,4),(74880,4)] 202&&qB jr 35 8 [] [(iQ,8)] 458&&qB oe 36 8 [] [(iQ,8)] 714&&qB il 63 10 [] [(iX,9),(lf,9),(jM,9),(it,8),(ik,8)] 473&&qB kF 20 6 [] [(ju,5),(3380,5)] 2309&&qB jF 16 5 [] [(ob,5)] 92&&qB iH 36 8 [] [(iY,7),(hJ,7),(kq,6),(je,4)] 341&&qB lJ 35 8 [] [(jx,8)] 2325)=true:=by decide +kernel
lemma yX:(true&&qB mh 9 4 [] [(io,4)] 1537&&qB 61203284025 15 5 [] [(mh,5)] 1601&&qB kk 56 10 [] [(kl,9),(ik,9),(kr,9),(jE,9),(pl,6),(lK,6),(pm,6),(nG,6),(385970176,6)] 3269&&qB hQ 35 8 [] rC 346&&qB lM 12 5 [] [(np,5)] 472&&qB po 20 5 [] [(kg,5)] 1113&&qB iX 35 7 [] [(kI,7)] 221&&qB ku 64 9 [] [(13578291,9),(kp,8),(jb,8),(iX,8),(le,6),(kg,5),(nD,5)] 2269&&qA mP 36 6 [] [(lt,6),(oN,6)] a3&&qA pa 18 3 [] [] a3&&qA jr 35 6 [] [(iQ,6),(iO,5),(pa,4)] a3&&qB 920346624 36 6 [] [(14376960,6),(nH,6)] 2460&&qB 922746935 25 6 [] [(kX,6)] 1489&&qB 937164800 24 6 [] [(nH,6)] 2520&&qB jb 36 7 [] [(le,7)] 1237&&qB kk 56 9 [] [(jE,9)] 1493)=true:=by decide +kernel
lemma yY:(true&&qB 323826899 56 10 [] [(5059795,10)] 221&&qB gZ 100 11 [gC,gA] [(pn,11)] 3070&&qB lL 32 8 [] rC 1236&&qB gZ 100 11 [gy,gC,gA] [(il,11)] 3055&&qB gZ 100 11 [] [(il,11)] 2521&&qB gZ 100 11 [] [(kk,11)] 3277&&qB mi 27 6 [] [] 412&&qB ib 35 7 [] [(mk,6)] 339&&qB gM 63 9 [] [(iq,9)] 2247&&qA 162279 35 6 [] [(mH,6),(29127,6),(145635,5),(151589,4),(2405,4)] a3&&qA mQ 35 6 [] [(kv,6),(lt,6),(455,4),(9961510,4),(2470,4)] a3&&qA pP 36 4 [] [(pa,4)] a3&&qB mm 64 8 [] [(iZ,8)] 2457&&qB os 55 7 [] [(23991510400,7)] 470&&qB 59978776000 99 8 [] [(os,8)] 2518&&qB mo 60 8 [] [(ib,8)] 467)=true:=by decide +kernel
lemma yZ:(true&&qB iH 36 8 [] [(iv,7),(hE,6),(oa,4)] 339&&qB hY 35 8 [] [(iU,8)] 454&&qB iE 35 8 [] [(ju,5),(oS,5),(iB,5),(285283392,4)] 2133&&qB 233016 18 5 [] [(ju,5)] 1543&&qB kz 36 8 [] [(hJ,7),(1235,5),(1365,5),(je,4)] 465&&qB 805506096 15 5 [] [(iB,5)] 2069&&qB gP 99 11 [] [(gS,11)] 2503&&qB 228855 54 10 [] [(95703,10)] 3398&&qA kG 35 6 [] [(lr,6),(oT,6)] a3&&qB 228800 24 6 [] [(224640,6)] 2502&&qB nE 99 11 [] [(pu,11)] 2517&&qB gP 99 11 [gD,gA,gz] rF 3582&&qB gR 100 10 [] [(jV,10)] 3159&&qB 59070443575 99 10 [] [(jR,10)] 2509&&qB hQ 35 8 [] [(gT,7),(hE,7),(nP,5),(ji,4),(nQ,4),(ke,4)] 1358&&qB kU 54 8 [] [(ib,8)] 1111)=true:=by decide +kernel
lemma zA:(true&&qB 28998219456 60 8 [] [(jp,8)] 718&&qB 27924211328 32 6 [] [(on,5)] 654&&qA px 63 8 [] [(lQ,8),(mQ,7),(nR,7),(ni,6),(kv,6),(lt,6),(nZ,4)] a3&&qB jG 56 9 [] [(hY,9)] 2774&&qB 23997276182 54 7 [] [(mi,7)] 413&&qB 16357848015 96 10 [] [(hY,9),(ml,9),(7633662407,9),(mq,9),(16357847055,9),(kG,8),(15267324814,8),(7633633735,7)] 727&&qB js 100 10 [] [(jS,10)] 2759&&qB lR 27 8 [] [(kn,8)] 920&&qB 5858688 18 5 [] [(og,5)] 394&&qB 52613553216 18 4 [] [(kP,4)] 1094&&qB 55848209664 20 4 [] [(55848206336,4)] 1290&&qB 62277263360 15 4 [] [(kO,4)] 1668&&qB mw 36 6 [] [(64440238080,5),(55848209664,5),(60144225792,5),(47244643072,4)] 1802&&qB mm 64 9 [] [(iZ,9)] 1433&&qB 49073541120 35 6 [] [(40349356032,6)] 852&&qB gM 63 9 [] [(iq,9)] 3207)=true:=by decide +kernel
lemma zC:(true&&qB 46171077312 35 6 [] [(mA,6)] 2694&&qB 24696157632 32 6 [] [(mz,6)] 1414&&qB 24696157655 63 9 [] [(iq,9)] 1415&&qB hE 20 7 [] [(ji,4),(je,4),(ke,4)] 1094&&qB ii 35 7 [] [(iY,7)] 357&&qB jq 8 4 [] [(io,4)] 1089&&qB 12058670 16 5 [] [(ly,5)] 905&&qB hQ 35 7 [] [(jF,6),(iO,6),(gT,6),(nP,5)] 348&&qB kE 36 8 [] [(gT,8)] 1099&&qB 62277025850 16 5 [] [(mh,5)] 1665&&qB 60129545784 18 5 [] [(jn,5)] 1539&&qB nU 35 7 [] [(nQ,4),(117440519,4)] 1225&&qB pC 35 8 [] [(iK,8)] 1610&&qB iu 35 8 [] [(hE,8)] 3142&&qB ie 99 11 [] [(lk,11)] 1615&&qB ia 154 12 qL rH 4027)=true:=by decide +kernel
lemma zD:(true&&qB 22554084693 35 6 [] [(mk,5),(22554084672,4),(22554083349,4)] 1355&&qB hZ 35 8 [] rC 345&&qB 855638067 15 5 [] [(838860850,5)] 1233&&qB 22906490880 27 6 [] [(it,6)] 380&&qB lL 32 6 [] [(it,6),(nA,4)] 1484&&qB nI 35 7 [] [(nh,7)] 1241&&qA hY 35 6 [] [(iV,6),(jd,6)] a3&&qB pE 32 6 [] [(iV,6)] 858&&qB iM 27 6 [] [(7720960,6),(jI,6)] 860&&qB lS 32 6 [] [(iK,6)] 798&&qB iI 35 7 [] [(kx,5),(ji,4),(ke,4)] 1430&&qB nU 35 6 [] [(ks,6)] 473&&qB iw 60 9 [] [(hQ,9)] 858&&qB gQ 91 10 qC [(iw,10)] 1942&&qB pC 35 6 [] [(gT,6)] 858&&qB mo 60 7 [] [(ib,7)] 499)=true:=by decide +kernel
lemma zE:(true&&qB 20719862995 32 5 [] [(iC,5),(lP,5)] 243&&qB 16357848000 55 8 [] [(hY,8),(14176801600,7),(7633662400,7),(11995755200,6),(mA,5)] 950&&qB iw 60 8 [] [(iM,7),(lS,7),(6657600,6),(iO,6),(gT,6),(hE,6)] 862&&qB gQ 91 10 [] [(kD,10)] 1886&&qB 494260253 60 9 [] [(hZ,9)] 1821&&qB gQ 91 10 [] [(iw,10)] 1758&&qB lm 60 9 [] [(hQ,8),(jr,8),(ll,8),(iI,8),(iO,6),(kx,6),(hE,6),(gT,6),(lW,5)] 1436&&qB gQ 91 10 [gH,gG,gD,gA] [(lm,10)] 1948&&qB os 55 9 [] [(iI,9)] 1510&&qB 494260253 60 9 [] [(hZ,9),(iW,7),(pc,7),(iM,7),(pd,5),(nV,5)] 1881&&qB gQ 91 10 [] [(iw,10),(nW,10)] 1998&&qB 187478720 32 6 [] [(mI,6)] 730&&qB pD 32 6 [] [(gT,6)] 474&&qB 3994560 32 6 [] [(mI,6)] 970&&qB ie 99 11 [] [(iw,11)] 1623&&qB ia 154 12 pZ rH 4023)=true:=by decide +kernel
lemma zF:(true&&qB ie 99 11 [] rI 1627&&qB ia 154 12 [gC,gA,gz,gy] rH 4015&&qB pH 64 8 [] [(iH,8)] 1623&&qB pG 63 8 [] [(gT,7),(323749075,7),(119275975,7),(kz,7)] 1483&&qB oo 64 8 [] [(mf,7),(54774202419,7),(51552193584,6),(jP,6),(lY,6),(iC,5),(mg,5)] 3275&&qB 520095711 56 8 [] [(nx,8)] 1939&&qB pe 64 9 [] [(lv,8),(mL,8),(iR,7),(iY,7),(kK,7),(104025,6),(102425,5),(6656000,5),(845,5),(53261,5)] 1807&&qB 486541149 35 8 [] [(hJ,8)] 1617&&qB ie 99 11 [] [(lk,11)] 1629&&qB ia 154 12 [] rH 4030&&qB ie 99 11 [] rI 1821&&qB ia 154 12 [gy] rH 4029&&qB mD 64 9 [] [(jZ,9)] 469&&qB gR 100 10 [] [(kU,10)] 2391&&qB gR 100 10 [] [(ic,10)] 3351&&qB 39728601445 36 6 [] [(jW,6)] 2375)=true:=by decide +kernel
lemma zG:(true&&qB mD 64 8 [] [(kT,8),(40349356069,7),(7633661959,7),(jZ,7),(42530242599,7)] 2517&&qB gR 100 10 [] [(jV,10)] 1367&&qB 886050100 32 6 [] [(li,6),(iB,5),(nj,5),(2340,4)] 1307&&qA 7079643 35 5 [] [(oY,5)] a3&&qB gM 63 9 [] [(jO,9)] 1223&&qA pR 56 7 [] [(jj,7),(mQ,7)] a3&&qA oh 63 7 [] [(mL,7),(oZ,7)] a3&&qA jG 56 7 [] [(nN,7),(hY,7)] a3&&qB gN 156 12 pW [(js,12)] 3999&&qB 59978772480 54 7 [] [(57797726208,7)] 1492&&qB gN 156 12 pY [(mt,12)] 2015&&qB gN 156 12 qD [] 4062&&qB gN 156 12 [gy,gI,gH,gG] [] 4061&&qB gN 156 12 qN [] 4059&&qB gN 156 12 qE [] 4047&&qB kW 36 8 [] [(lE,6),(pS,5),(ln,5)] 1368)=true:=by decide +kernel
lemma zH:(true&&qB jD 64 10 [] [(ld,9),(iI,9),(nB,7),(iv,7),(nS,6),(hJ,6),(lW,5),(pI,5)] 4015&&qB gP 99 11 qH [(gS,11)] 2951&&qB nm 56 9 [] [(iI,9),(iu,8),(jJ,8),(jc,5),(872418560,5)] 3526&&qB nE 99 11 [] [(kk,11)] 3271&&qB gP 99 11 [gG,gH,gI] [(jG,11)] 967&&qB ku 64 9 [] [(852172850,9)] 1245&&qA 15208122 32 6 [] [(oN,6),(13110450,5)] a3&&qA oO 56 7 [] [(kL,7),(jr,7)] a3&&qA lV 32 5 [] [(108160,4),(469763840,4)] a3&&qB pn 56 9 [] [(pg,9)] 1497&&qB 835132529 54 9 [] [(kp,9)] 3099&&qB ig 156 12 qI [(ph,12)] 4027&&qA 503441310 64 6 [] [(lV,6),(108186,5)] a3&&qA 971247225 63 7 [] [(971243577,7),(ng,7),(lH,6)] a3&&qA 903306560 63 7 [] [(iu,7),(iS,7)] a3&&qA 937393600 100 9 [] [(lm,9),(oO,8),(903306560,8),(869219520,8),(jJ,7),(iS,7),(920350080,7)] a3)=true:=by decide +kernel
lemma zI:(true&&qB il 63 9 [] [(hZ,9),(ik,8),(lg,8),(iX,8),(jM,8),(306782226,6),(kn,6),(318844947,6),(1863687,6),(ij,5)] 1497&&qB ig 156 12 [] [(kt,12)] 2043&&qB jH 56 10 [] [(iH,9),(hQ,9),(kH,9),(hZ,9),(pN,6),(jF,6),(kq,6),(oc,6)] 347&&qB nX 99 11 [] rI 2395&&qB ig 156 12 qO [(nX,12)] 3067&&qB nX 99 11 [] rI 3163&&qB ig 156 12 qF [(nX,12)] 3835&&qB gZ 100 11 [] [(lB,11)] 3417&&qB ig 156 12 qG [(gZ,12)] 3963&&qB lX 35 7 [] [(620759397,7),(jg,7),(2340,4),(ji,4),(325,4)] 2135&&qB iS 35 7 [] [(gT,7)] 3162&&qB 221564941 32 7 [] [(iW,7)] 857&&qB oA 24 6 [] [(18253681745,6)] 117&&qB 57811406144 64 7 [] [(22906406208,7)] 2426&&qB hX 63 9 [] [(lJ,9)] 1367&&qB gX 156 12 [gE] [(kZ,12)] 2045)=true:=by decide +kernel
lemma zJ:(true&&qB hX 63 10 [] [(iE,9),(ky,9),(lJ,9),(iH,9),(kF,7),(3445,6),(hE,6)] 2389&&qB gR 100 11 [] [(hX,11)] 2421&&qB gX 156 12 [gK,gE] [(gR,12)] 3069&&qB pF 60 9 [] [(oe,9)] 730&&qB ic 64 9 [] [(56908320117,9)] 3173&&qB hX 63 9 [] [(ky,9),(lX,8),(kl,8),(iH,8),(iu,8),(kF,6),(iY,6),(kV,6)] 3159&&qB 971477049 63 9 [] [(kp,9)] 2649&&qB 511303710 63 9 [] [(lf,9)] 921&&qB gX 156 12 [gJ,gK,gE] [(58888252800,10),(iJ,10),(hX,10),(ic,10),(mo,10)] 3837&&qB gX 156 12 [gH,gJ,gK,gE] [(59978550775,12)] 3965&&qB gX 156 12 qQ [(gR,12)] 4029&&qB 939753528 20 5 [] [(pO,5)] 1556&&qB iP 64 10 [] [(jj,9),(jw,8),(iN,7),(ja,7),(pT,6),(pU,6),(oi,6),(11714604,6)] 846&&qB hW 100 11 [] [(kJ,11)] 974&&qB lC 35 7 [] [(ja,7),(iN,7),(20485,4),(nd,4),(9437220,4)] 2892&&qB iP 64 9 [] [(oP,8),(nO,8),(mL,8),(jj,8),(lC,8),(iN,7),(jw,7)] 2894)=true:=by decide +kernel
lemma zK:(true&&qB iP 64 10 [] [(jj,9),(iN,8),(lr,7),(jw,7),(1331525,6),(2925,6),(oi,6),(151589,5)] 2638&&qB hW 100 11 [gI,gK] [(iP,11)] 2766&&qB hW 100 11 [gH,gI,gK] rF 2894&&qB hW 100 11 [gG,gH,gI,gK] [(iP,11)] 2958&&qB oh 63 9 [] [(kG,9)] 974&&qA oQ 60 8 [] [(mR,8),(mS,7),(oI,7),(lv,7),(oP,7)] a3&&qA jL 60 8 [] [(mS,7),(oM,7),(kL,7),(lu,7),(lA,6),(208050,6),(kI,6),(oW,6),(oR,6),(iQ,6),(13315200,5),(oX,5)] a3&&qA ix 63 8 [] [(lv,7),(oj,7),(oZ,7),(oW,6),(oT,6),(kI,6),(pc,6),(kC,6),(iQ,6),(7079643,6)] a3&&qB hU 96 10 qO [(jL,10)] 2767&&qB hU 96 10 qF [(jh,10)] 3279&&qB hU 96 10 [gI,gJ,gK] [(jh,10)] 3663&&qB hU 96 10 [gG,gI,gJ,gK] [(ix,10)] 3727&&qB hU 96 10 qR [(ix,10)] 3783&&qB hU 96 10 [] [(jv,10)] 1743&&qA mT 63 8 [] [(mN,8),(mS,7),(mO,7),(220533,7),(kF,6),(iY,6),(kv,6),(149796,4)] a3&&qA kK 35 5 [] [(iO,5)] a3)=true:=by decide +kernel
lemma zL:(true&&qA pJ 63 8 [] [(lQ,8),(jB,8),(lX,7),(kr,7),(jJ,7),(162279,7),(nv,7),(587348195,7)] a3&&qA mK 54 7 [] [(nO,7),(jk,7)] a3&&qA hW 100 9 [] [(iP,9),(jh,9)] a3&&qA oJ 64 7 [] [(lz,7),(jk,7),(lx,6)] a3&&qA 975 15 4 [] [(455,4)] a3&&qA 16506942 56 7 [] [(oK,7),(14909496,6),(188462,5),(ly,4)] a3&&qA kd 99 9 [] [(jv,9),(16506942,8),(oJ,8),(oL,7),(oj,7),(kc,6),(kF,6)] a3&&qA pe 64 7 [] [(lv,7),(kH,7)] a3&&qA 8255455 100 9 [] [(ix,9),(pe,8),(oh,8),(jM,7),(jr,7),(oj,7),(iY,6)] a3&&qA 14646775 99 9 [] [(mT,9),(jL,9)] a3&&qA 16244605 99 9 [] [(oQ,9),(mT,9)] a3&&qB 40349204517 20 5 [] [(39258685476,5)] 337&&qB kH 36 7 [] [(iY,7)] 333&&qB ld 36 8 [] [(oW,8)] 213&&qB 212211 32 8 [] [(208050,8)] 2245&&qB jf 63 10 [] [(iE,9),(212211,9),(839068850,9),(ld,9),(855641331,8),(oV,6),(3315,6),(kx,6),(oX,6)] 2261)=true:=by decide +kernel
lemma zM:(true&&qB 56720624896 35 6 [] [(56720621568,6)] 1306&&qB 65446874880 64 8 [] [(56720624896,7),(65446871040,7),(mw,7),(47982840576,6),(60144222208,4)] 1818&&qB 60144225848 32 7 [] [(jX,7)] 1547&&qB 62277263418 36 7 [] [(kN,7)] 1669&&qB 55848209716 35 7 [] [(55848206388,7)] 1291&&qB 64440241980 63 9 [] [(55848209716,8),(64440238140,8),(60144225848,8),(mv,7),(mw,7)] 1803&&qB 56720624948 54 9 [] [(iZ,9)] 1307&&qB lI 63 10 [] [(630458725,9),(li,8),(jx,8),(gT,8)] 3147&&qB 37581107235 20 5 [] [(kM,5)] 197&&qB 119304192 18 5 [] [(nT,5)] 204&&qB hW 100 11 qO rF 2510)=true:=by decide +kernel
lemma rP:qB gM 63 10 [] [(jO,9),(hV,9),(iA,9),(jm,8),(jP,6),(ip,6),(kQ,6),(kM,5),(jn,5)] 1223=true:=by decide +kernel
lemma rQ:qB kd 99 11 [] [(jv,10),(15978300,10),(oJ,10),(oK,9),(224694,9),(jk,9),(16510848,9),(12247086,8),(oL,8)] 1935=true:=by decide +kernel
lemma rR:qB iq 36 8 [] [(iC,6)] 199=true:=by decide +kernel
lemma rS:qB oo 64 9 [] [(mf,8),(iC,6),(mg,6),(jn,5),(kR,5),(jq,5)] 2251=true:=by decide +kernel
lemma rT:qB oq 99 11 [] [(jR,10),(oo,10),(iq,9),(54774414528,9),(md,8),(iD,8),(ma,8),(iA,8)] 2255=true:=by decide +kernel
lemma rU:qB hX 63 9 [] [(iE,8),(kl,8),(iH,8),(iu,7),(kX,6),(jx,6),(iT,6),(iv,6),(kV,6),(ju,5)] 2391=true:=by decide +kernel
lemma rV:qB gY 63 9 [gG] [(jk,8),(iU,6),(mW,5),(nq,5),(jy,5),(2860,5),(ij,5),(nr,5),(jc,5),(155686,5)] 2711=true:=by decide +kernel
lemma rW:qB gY 63 9 qS [(ko,8),(nq,5),(234881920,5),(lq,5),(km,5),(jy,5),(nf,5),(166440,5),(174720,5),(58240,5),(172074,5)] 2455=true:=by decide +kernel
lemma rX:qB gY 63 9 qK [(nv,8),(704817792,6),(iU,6),(2730,5),(jy,5),(2860,5),(lq,5)] 2965=true:=by decide +kernel
lemma rY:qB gY 63 9 [gz,gy,gK,gI,gH,gG] [(704815146,6),(lG,6),(704645802,6),(kY,6),(jw,6),(174762,6),(mH,6),(jz,6),(ir,6)] 2967=true:=by decide +kernel
lemma rZ:qB gY 63 9 [] [(no,8),(iU,6),(lq,5),(174720,5),(141474,5),(nn,5),(ij,5),(2730,5),(jc,5),(kh,5)] 2839=true:=by decide +kernel
lemma sc:qB iI 35 8 [] [(hE,7),(jd,7),(nA,4),(ke,4),(je,4),(ji,4)] 1478=true:=by decide +kernel
lemma sd:qB gS 64 9 [gy] [(jA,8),(nx,8),(jB,8),(lr,6),(jd,6),(iU,6),(12483,5),(201376512,5),(lq,5),(oU,5),(jy,5),(715,5)] 981=true:=by decide +kernel
lemma se:qB gS 64 9 qL [(jA,8),(la,8),(jB,8),(iV,6),(28679,5),(ny,5),(45067,5),(ij,5),(oU,5),(nz,5),(37449,5)] 979=true:=by decide +kernel
lemma sf:qB gS 64 9 qM [(jB,8),(lc,7),(jd,6),(58254,6),(ij,5),(12483,5),(58240,5),(oU,5)] 855=true:=by decide +kernel
lemma sg:qB gS 64 9 [gG,gF,gD,gA,gz,gy] [(jA,8),(jB,8),(lc,7),(lr,6),(oT,6),(nB,6),(iV,6),(29127,6),(jd,6),(iW,6),(nC,5),(184594443,5),(184595136,5)] 983=true:=by decide +kernel
lemma sh:qB jf 63 9 [] [(iE,8),(jb,8),(ld,7),(oV,6),(208947,6),(le,6),(ju,5),(74898,5),(oS,5),(iB,5),(nD,5)] 2263=true:=by decide +kernel
lemma si:qB nE 99 11 [] [(kk,10),(nm,10),(hX,10),(kZ,10),(jD,10),(jf,10),(jE,8),(ik,8)] 2515=true:=by decide +kernel
lemma sj:qB pk 35 7 [] [(nF,6)] 1238=true:=by decide +kernel
lemma sk:qB lI 63 10 [] [(jx,8),(lH,8),(mO,8),(hJ,7),(3445,6),(mJ,6),(iT,6),(gT,6)] 2393=true:=by decide +kernel
lemma sl:qB ko 35 9 [] [(jz,8),(ir,7),(ij,5),(km,5),(kh,5),(nd,4)] 2708=true:=by decide +kernel
lemma sn:qB il 63 9 [] [(iX,8),(jM,8),(5857302,6),(iR,6),(iv,6),(ks,6),(lN,6),(kn,6),(5591040,5),(77843,5),(357826560,5)] 477=true:=by decide +kernel
lemma sv:qB il 63 10 [] [(hZ,9),(lf,9),(lL,9),(lg,8),(lM,6),(iR,6),(lN,6),(ks,6)] 1237=true:=by decide +kernel
lemma sw:qB 58902405174 100 10 [] [(iZ,8),(mb,8),(mi,7),(jQ,6)] 2461=true:=by decide +kernel
lemma sx:qB kU 54 9 [] [(ib,8),(ii,8)] 343=true:=by decide +kernel
lemma sy:qA kJ 64 8 [] [(162279,7),(lu,7),(1864135,7),(mQ,7),(10117158,6),(iN,6),(kv,6),(lt,6),(mH,6),(pP,5),(2405,4),(nZ,4)] a3=true:=by decide +kernel
lemma sM:qB gS 64 10 [] [(jA,9),(lc,9),(nJ,9),(hY,9),(nK,6),(iW,6),(nC,6)] 455=true:=by decide +kernel
lemma sN:qB pu 56 10 [] [(ky,9),(kz,9),(905973174,9),(nM,7),(3315,6),(lO,6),(3510,6),(3445,6),(lP,6),(iT,6)] 2513=true:=by decide +kernel
lemma sX:qB ic 64 9 [] [(ms,7),(jW,7),(ii,7),(kS,4)] 3143=true:=by decide +kernel
lemma sY:qB gN 156 12 [] [(mr,11),(mj,11),(js,11),(mt,11),(mu,11),(51254397935,11),(16357848015,11),(jG,10),(iJ,9)] 3807=true:=by decide +kernel
lemma sZ:qB ic 64 9 [] [(ii,8),(ms,6),(jW,6),(ip,6)] 3335=true:=by decide +kernel
lemma ta:qB ot 100 11 [] [(ic,10),(gM,10),(jY,10),(24696157655,10),(my,7),(jZ,7),(24696157632,7),(jm,7),(hV,7),(mB,7)] 3463=true:=by decide +kernel
lemma tb:qB lk 64 10 [] [(477103900,9),(kE,9),(pC,9),(494141469,8),(hJ,7),(nK,7),(lj,6),(jI,6),(lU,6),(469763868,6)] 1611=true:=by decide +kernel
lemma tc:qB jH 56 10 [] [(hQ,9),(hZ,9),(hE,7),(iv,7),(iR,7),(pQ,6),(iY,6)] 1115=true:=by decide +kernel
lemma td:qB kD 55 9 [] [(kC,7),(lR,7),(lV,7),(ny,5),(nz,5),(lT,5),(2663040,5),(nT,5),(od,4)] 1946=true:=by decide +kernel
lemma te:qB gQ 91 10 [gC,gz,gH,gG,gD,gA] [(iw,9),(nW,9),(iI,8),(pF,8),(pD,7),(486659904,7),(iM,7),(kK,7),(iQ,6)] 1950=true:=by decide +kernel
lemma tf:qB gQ 91 10 [] [(kD,10),(jr,8),(ll,8),(iM,7),(3994560,7),(119304640,7),(187478720,7),(hY,7),(pE,7)] 2010=true:=by decide +kernel
lemma tg:qB iw 60 10 [] [(hQ,9),(iM,9),(iV,7),(gT,7),(iK,7),(kK,7),(jI,6)] 1622=true:=by decide +kernel
lemma th:qB ia 154 12 [gD,gC,gA,gz,gy] [(gQ,11),(pe,10),(ix,10),(95703,9),(hZ,9),(kG,9),(520095711,9),(lk,9),(pG,9),(pH,9)] 4031=true:=by decide +kernel
lemma ti:qB lk 64 10 [] [(kE,9),(486541149,9),(221512525,9),(gT,7),(iK,7),(1885,6),(lU,6),(lj,6),(mJ,6),(221512512,6)] 1625=true:=by decide +kernel
lemma tj:qB jH 56 10 [] [(kH,9),(kE,9),(hQ,8),(hJ,7),(iY,7),(85197125,6),(kq,6),(jF,6),(iO,6),(gT,6),(hE,6)] 1309=true:=by decide +kernel
lemma tk:qB gR 100 10 [gF,gH,gJ,gK] [(ic,9),(jV,9),(jt,9),(56706993460,8),(ib,7),(mE,7),(iu,7),(ii,7),(39728601445,7),(iD,7)] 3415=true:=by decide +kernel
lemma tm:qB lI 63 9 [] [(iS,8),(886050100,7),(kX,6),(13893685,6),(kv,6),(630456357,6),(po,6),(li,6),(630458688,6),(iT,6),(nr,5)] 1371=true:=by decide +kernel
lemma tn:qB gM 63 9 [gK,gJ,gG,gF,gA,gz] [(iA,8),(iq,7),(jO,7),(hV,7),(jP,6),(ip,6),(jm,6),(mz,5)] 3271=true:=by decide +kernel
lemma tp:qB ot 100 10 [] [(gM,10),(ic,9),(jY,9),(iA,8),(7516221895,7),(my,7),(mB,7),(ii,7)] 3527=true:=by decide +kernel
lemma uq:qB ou 99 11 [] [(mC,10),(mD,10),(hV,9),(59978772480,8),(jQ,7)] 1493=true:=by decide +kernel
lemma ur:qB gP 99 11 [gF,gK,gG,gH,gI] [(jG,10),(kA,10),(kf,10),(gS,10),(pJ,10),(gY,10),(lQ,8),(755159085,8),(kr,7),(la,7)] 3015=true:=by decide +kernel
lemma ut:qB nm 56 10 [] [(iu,9),(nl,9),(jJ,9),(pk,8),(lO,6),(889195840,6),(nF,6),(jc,5)] 1478=true:=by decide +kernel
lemma uC:qA lm 60 8 [] [(jr,7),(ll,7),(gT,6),(hE,6),(jd,6),(117469184,4),(og,4),(5058560,4),(340788480,4)] a3=true:=by decide +kernel
lemma uD:qB oq 99 11 [] [(52626398321,10),(ov,10),(jR,10),(gM,10),(jL,10),(kL,8),(lu,8),(jp,8),(kI,7)] 3243=true:=by decide +kernel
lemma uE:qB ig 156 12 [gF,gG,gH,gJ,gK] [(6125015,10),(kt,10),(lh,10),(ku,10),(pB,10),(il,10),(jD,10),(jf,10),(937393600,10)] 4091=true:=by decide +kernel
lemma uF:qB 766955565 63 9 [] [(jg,7),(iW,7),(lC,7),(ir,6),(kB,6),(ja,6),(pd,5),(85217280,5),(1331205,5),(ln,5)] 2905=true:=by decide +kernel
lemma uN:qB kA 63 9 [] [(738380588,8),(jg,7),(iW,7),(lr,6),(kB,6),(ir,6),(iV,6),(166440,5),(ln,5),(nV,5)] 2899=true:=by decide +kernel
lemma vd:qB iP 64 10 [] [(lr,8),(kv,7),(iN,7),(ja,7),(2396745,6),(3461133,6),(1311045,5),(845,5)] 2830=true:=by decide +kernel
lemma ve:qB hW 100 11 [gF,gG,gH,gI,gK] [(iP,10),(oh,10),(kJ,10),(jk,9),(lz,9),(11448363,8),(lC,8),(10383399,8),(jj,8),(mP,8)] 3022=true:=by decide +kernel
lemma vf:qB hU 96 10 [gC,gF,gG,gI,gJ,gK] [(oQ,9),(jL,9),(jh,9),(ix,9),(jv,9),(mR,8),(oe,7),(15445632,7),(mP,7),(oM,7)] 3791=true:=by decide +kernel
lemma vg:qA il 63 8 [] [(ik,7),(jM,7),(lg,7),(iX,7),(iv,6),(iR,6),(lL,6),(nU,6)] a3=true:=by decide +kernel
lemma vh:qA 16777215 143 11 [] [(hU,11),(16244605,10),(14646775,10),(8255455,10),(kd,10),(hW,10),(mN,8),(228855,8),(oO,8),(pR,8)] a3=true:=by decide +kernel
lemma wl:qB kD 55 10 [] [(lR,9),(369190272,8),(kC,7),(lS,7),(7987200,6),(5858688,6),(py,5),(lT,5)] 922=true:=by decide +kernel
lemma wn:qB 62292471482 99 11 [] [(53700406450,10),(62292233914,10),(62292467770,10),(mx,9),(62292471424,9),(jX,7)] 1679=true:=by decide +kernel
lemma wC:qB pB 64 10 [] [(630607909,9),(jz,8),(nR,8),(nS,7),(jg,7),(lK,6),(nG,6),(pA,6),(119304192,6),(630607872,6)] 2253=true:=by decide +kernel
lemma a7:uB io 1025 3:=d7q (rj yS) a4
lemma a9:uB jl 133 3:=Y (rB wM) a7
lemma b3:uB kM 133 4:=d7q (ri yS) (F a9 a4)
lemma b6:uB kN 1157 6:=d7q (rh yS) (Fy (rz wM) b3 (Fy (rA wM) a7 a4))
lemma c5:uB kO 1156 3:=d7q (rf yS) (Fy (ry wM) (d7q (rg yS) a4) a4)
lemma e9:uB kP 1094 3:=Y (rx wM) c5
lemma f0:uB hV 1221 8:=d7q (re yS) (Fy (rr wM) b6 (Fy (rt wM) a9 (Fy (ru wM) a7 (Fy (rv wM) e9 a4))))
lemma f1:uB jO 1223 8:=Y (rq wM) f0
lemma j0:uB lZ 1158 3:=Y (rp wM) c5
lemma j2:uB kQ 1158 5:=d7q (rd yS) (Fy (ro wM) c5 (F j0 a4))
lemma j3:uB iA 1159 8:=d7q (rc yS) (FY (rj wM) b6 (Fy (rk wM) b6 (Fy (rl wM) j2 (Fy (rm wM) a9 (Fy (rn wM) a7 a4)))))
lemma k6:uB jm 1222 7:=d7q (rb yS) (Fy (re wM) j2 (FY (rf wM) c5 (Fy (rg wM) c5 (Fy (rh wM) e9 (Fy (ri wM) j0 a4)))))
lemma l6:c7 455 3:=d6 (d7q (ra yS) a4)
lemma m6:c7 nZ 3:=yC (rd wM) l6
lemma m7:c7 lt 5:=d6 (d7q (qZ yS) (Fb m6 a4))
lemma o2:c7 jP 5:=yC (rc wM) m7
lemma p5:c7 ip 5:=yC (rb wM) m7
lemma p6:uB jn 1539 4:=Y (ra wM) b3
lemma p7:uB gM 1223 10:=d7q rP (F f1 (Fy (qU wM) f0 (Fy (qV wM) j3 (Fy (qW wM) k6 (Fa o2 (Fa p5 (Fy (qX wM) j2 (Fy (qY wM) b3 (Fy (qZ wM) p6 a4)))))))))
lemma p8:uB lw 1029 3:=d7q (qY yS) a4
lemma p9:uB ju 1031 4:=d7q (qX yS) (Fy (rB wN) p8 a4)
lemma q0:uB mX 593 3:=Y (rA wN) p8
lemma q1:uB ir 789 6:=d7q (qW yS) (FY (rv wN) p9 (Fy (rx wN) q0 (Fy (rz wN) (Y (ry wN) p8) a4)))
lemma q2:uB kc 1309 6:=Y (ru wN) q1
lemma q3:uB lE 1308 5:=d7q (qV yS) a4
lemma q4:uB 204850 1157 4:=d7q (qU yS) (Fy (rt wN) p8 a4)
lemma q5:uB oH 1309 4:=Y (rr wN) q4
lemma r3:uB kg 1113 4:=Y (rq wN) p9
lemma r4:uB mY 1309 4:=Y (rp wN) p9
lemma r5:uB mZ 1309 4:=Y (ro wN) q4
lemma r6:uB 886259764 1309 8:=d7q (rj yT) (F q2 (FY (ri wN) q1 (Fy (rj wN) q3 (F q5 (Fy (rk wN) r3 (F r4 (F r5 (Fy (rm wN) (Y (rl wN) p8) (Fy (rn wN) p8 a4)))))))))
lemma s3:uB mM 1819 9:=d7q (ri yT) (FY (rh wN) r6 a4)
lemma s4:uB jv 1679 9:=Y (rg wN) s3
lemma s5:uB iB 1563 4:=Y (rf wN) p9
lemma s6:uB ng 1563 7:=d7q (rg yT) (FY (rb wN) q1 (Fy (rd wN) (d7q (rh yT) (FY (rc wN) p9 a4)) (FY (re wN) p9 (F s5 a4))))
lemma s7:uB lx 1803 6:=Y (ra wN) q1
lemma s8:uB 229432 1541 4:=d7q (rf yT) (Fy (qZ wN) p8 a4)
lemma s9:uB ly 1803 4:=Y (qY wN) s8
lemma t0:uB nh 1433 6:=Y (qX wN) q1
lemma t1:uB pg 1433 8:=d7q (re yT) (F t0 (FY (ry wO) q1 (Fy (rz wO) r4 (FY (rA wO) q4 (Fy (rB wO) q5 (Fy (qU wN) r3 (FY (qV wN) q4 (Fy (qW wN) r5 a4))))))))
lemma u7:c7 104025 4:=d6 (d7q (rd yT) (Fb (yC (rx wO) l6) a4))
lemma x0:c7 nj 4:=yC (rv wO) u7
lemma x5:uB 1022365440 1818 7:=d7q (rc yT) (FY (ru wO) q3 (Fa x0 a4))
lemma x6:uB iS 1374 7:=Y (rt wO) x5
lemma x7:uB kd 1935 11:=d7q rQ (Fy (rA wP) s4 (Fy (rc wO) (d7q (qX yT) (Fy (qU wO) (Y (rB wP) s6) (Fy (qW wO) (Y (qV wO) q1) (Fy (qY wO) (Y (qX wO) q1) (Fy (qZ wO) s7 (Fy (ra wO) q2 (Fy (rb wO) s9 a4))))))) (Fy (rf wO) (d7q (qY yT) (Fy (re wO) (Y (rd wO) r6) a4)) (Fy (rh wO) (Y (rg wO) t1) (Fy (rj wO) (Y (ri wO) t1) (Fy (rl wO) (Y (rk wO) t1) (FY (rn wO) (d7q (qZ yT) (Fy (rm wO) x6 a4)) (Fy (rq wO) (d7q (ra yT) (Fy (rp wO) (Y (ro wO) q1) a4)) (Fy (rr wO) (d7q (rb yT) (F s7 a4)) a4)))))))))
lemma x8:uB ip 2117 6:=d7q (qW yT) (F (yB (rz wP) (Y (ry wP) p8)) a4)
lemma x9:uB ma 2125 7:=d7q (qV yT) (Fy (rx wP) x8 a4)
lemma y8:uB hV 2245 7:=d7q (qU yT) (Fy (rv wP) x8 a4)
lemma A9:c7 29127 5:=d6 (d7q (rj yU) (Fb (yC (ru wP) l6) a4))
lemma B0:c7 jQ 5:=yC (rt wP) A9
lemma B1:uB kR 2329 4:=yB (rr wP) (Y (rq wP) p9)
lemma B2:uB iZ 2329 7:=d7q (ri yU) (Fa B0 (F B1 a4))
lemma B3:uB mb 2253 7:=Y (rp wP) B2
lemma B4:uB jp 206 7:=d7q (rh yU) (FY (ro wP) q1 a4)
lemma C4:uB md 207 7:=Y (rn wP) B4
lemma C5:uB 687865897 593 4:=d7q (rg yU) (F q0 a4)
lemma C6:uB jq 2117 4:=yB (rm wP) (Y (rl wP) C5)
lemma C7:uB jR 2253 9:=d7q (rf yU) (Fy (rh wP) x9 (Fy (ri wP) y8 (F B3 (Fy (rj wP) C4 (Fy (rk wP) C6 a4)))))
lemma C8:uB iC 195 5:=d7q (re yU) a4
lemma C9:uB on 650 4:=d7q (rd yU) a4
lemma D0:uB me 206 4:=Y (rg wP) C9
lemma E9:uB iq 199 8:=d7q rR (Fy (rf wP) C8 a4)
lemma F0:uB oq 2255 11:=d7q rT (Fy (ro wQ) C7 (Fy (qV wP) (d7q rS (Fy (rt wQ) (d7q (qZ yU) (Fy (rp wQ) C8 (Fy (rq wQ) D0 (FY (rr wQ) C9 a4)))) (Fy (ru wQ) C8 (Fy (rx wQ) (d7q (ra yU) (Fy (rv wQ) D0 a4)) (Fy (rA wQ) (yB (rz wQ) (Y (ry wQ) p9)) (Fy (rB wQ) B1 (Fy (qU wP) C6 a4))))))) (Fy (qW wP) E9 (Fy (qY wP) (d7q (rb yU) (Fy (qX wP) B4 a4)) (Fy (qZ wP) C4 (Fy (rb wP) (d7q (rc yU) (Fy (ra wP) x8 a4)) (Fy (rc wP) x9 (Fy (re wP) (Y (rd wP) B2) a4))))))))
lemma F1:uB oa 199 3:=Y (rn wQ) p8
lemma F2:uB lF 2133 6:=d7q (qY yU) (FY (rj wQ) p8 (Fy (rl wQ) (Y (rk wQ) p8) (Fy (rm wQ) F1 a4)))
lemma F3:uB oa 2123 3:=yB (ri wQ) F1
lemma F4:uB mG 202 3:=yB (rh wQ) (Y (rg wQ) p8)
lemma F5:uB kH 331 8:=d7q (qX yU) (Fy (rd wQ) (yB (rc wQ) (Y (rb wQ) F2)) (Fy (re wQ) F3 (Fy (rf wQ) F4 a4)))
lemma F6:uB jb 2513 8:=Y (ra wQ) F5
lemma F7:uB it 344 7:=d7q (qW yU) (Fy (qZ wQ) F4 a4)
lemma G1:uB kW 2392 8:=d7q (qV yU) (Fy (qY wQ) F7 a4)
lemma G2:uB 587345955 213 5:=d7q (qU yU) (FY (qX wQ) p9 a4)
lemma G3:uB iT 2135 5:=Y (qW wQ) G2
lemma G4:uB ju 2119 4:=Y (qV wQ) p9
lemma J1:uB oS 199 4:=Y (qU wQ) p9
lemma J2:uB iE 2135 7:=d7q (rj yV) (Fy (rz wR) F2 (F G3 (Fy (rA wR) G4 (Fy (rB wR) J1 a4))))
lemma J3:c7 lA 5:=yC (ry wR) A9
lemma J4:c7 iR 5:=yC (rx wR) m7
lemma J5:c7 iN 5:=yC (rv wR) m7
lemma J6:c7 kc 5:=yC (ru wR) A9
lemma J7:c7 mN 7:=d6 (d7q (ri yV) (Fb J3 (Fb J4 (Fb J5 (Fb J6 a4)))))
lemma J8:c7 kl 7:=yC (rt wR) J7
lemma J9:c7 iH 7:=yC (rr wR) J7
lemma K0:c7 oM 6:=d6 (d7q (rh yV) (Fb m7 a4))
lemma K1:c7 iu 6:=yC (rq wR) K0
lemma K2:uB 754974765 849 5:=d7q (rg yV) (Fy (rp wR) (Y (ro wR) q4) a4)
lemma K3:c7 oT 5:=d6 (d7q (rd yV) (Fb (yC (rn wR) (d6 (d7q (re yV) (Fb (d6 (d7q (rf yV) a4)) a4)))) a4))
lemma K4:c7 iv 5:=yC (rm wR) m7
lemma K7:c7 kV 5:=yC (rl wR) A9
lemma K8:uB hX 2391 9:=d7q rU (Fy (rf wR) J2 (Fa J8 (Fa J9 (Fa K1 (Fy (rh wR) (Y (rg wR) K2) (Fa (yC (ri wR) K3) (Fy (rj wR) G3 (Fa K4 (Fa K7 (Fy (rk wR) G4 a4))))))))))
lemma K9:uB kT 2453 7:=d7q (rc yV) (Fy (rc wR) (Y (rb wR) p8) (Fy (re wR) (Y (rd wR) p8) a4))
lemma L0:uB np 412 4:=Y (ra wR) C5
lemma L3:uB kn 412 5:=d7q (rb yV) (F L0 (FY (qZ wR) C5 a4))
lemma L5:uB ij 1373 4:=Y (qY wR) p9
lemma P2:uB ij 3807 4:=Y (qX wR) p9
lemma P3:uB ko 3551 7:=Y (qW wR) K9
lemma P8:uB iU 4093 5:=Y (qV wR) L3
lemma P9:uB jy 3069 4:=Y (qU wR) q4
lemma Q0:uB lq 3069 4:=Y (rB wS) q4
lemma Q1:c7 kY 5:=yC (rA wS) K3
lemma Q2:c7 mH 5:=yC (rz wS) A9
lemma Q3:c7 ir 5:=yC (ry wS) A9
lemma Q4:zB gY 2967 9 [gG]:=d4 gH (rx wS) (c8q rV (Fy (rd wS) (Y (rc wS) K9) (Fy (rf wS) (Y (re wS) L3) (Fy (rh wS) (Y (rg wS) p9) (Fy (rj wS) (Y (ri wS) q4) (Fy (rl wS) (Y (rk wS) p9) (Fy (rn wS) (Y (rm wS) q4) (Fy (ro wS) P2 (Fy (rq wS) (Y (rp wS) p9) (Fy (rt wS) (Y (rr wS) q4) (Fy (rv wS) (Y (ru wS) q4) a4))))))))))) (d4 gI (rb wS) (c8q rW (Fy (rm wT) P3 (Fy (ro wT) (Y (rn wT) q4) (Fy (rq wT) (Y (rp wT) C5) (Fy (rt wT) (Y (rr wT) p9) (Fy (rv wT) (Y (ru wT) q4) (Fy (ry wT) (Y (rx wT) p9) (Fy (rA wT) (Y (rz wT) p9) (Fy (qU wS) (Y (rB wT) p9) (Fy (qW wS) (Y (qV wS) q4) (Fy (qY wS) (Y (qX wS) C5) (Fy (ra wS) (Y (qZ wS) q4) a4)))))))))))) (d4 gK (rl wT) (c8q (ra yV) (Fy (rk wT) (Y (rj wT) r6) a4)) (d4 gy (ri wT) (c8q (qZ yV) (Fy (rh wT) (Y (rg wT) t1) a4)) (d4 gz (rf wT) (c8q rX (Fy (qV wT) (Y (qU wT) K9) (Fy (qX wT) (Y (qW wT) G2) (Fy (qY wT) P8 (Fy (ra wT) (Y (qZ wT) p9) (Fy (rb wT) P9 (Fy (rd wT) (Y (rc wT) p9) (Fy (re wT) Q0 a4)))))))) (c8q rY (Fa (yC (rv wU) A9) (Fa (yC (rx wU) A9) (Fa (yC (ry wU) A9) (Fa Q1 (Fa (yC (rz wU) A9) (Fa (yC (rA wU) K3) (Fa Q2 (Fa (yC (rB wU) K3) (Fa Q3 a4))))))))))))))
lemma Q5:c7 gY 9:=jC (ru wU) (d4 gG (rt wU) (c8q rZ (Fy (ra wU) (Y (qZ wU) K9) (Fy (rc wU) (Y (rb wU) L3) (Fy (re wU) (Y (rd wU) p9) (Fy (rg wU) (Y (rf wU) q4) (Fy (ri wU) (Y (rh wU) p9) (Fy (rk wU) (Y (rj wU) p9) (Fy (rl wU) L5 (Fy (rn wU) (Y (rm wU) q4) (Fy (rp wU) (Y (ro wU) q4) (Fy (rr wU) (Y (rq wU) q4) a4))))))))))) Q4)
lemma Q6:c7 kZ 9:=yC (qY wU) Q5
lemma Q7:uB kG 4062 8:=Y (qX wU) r6
lemma Q8:c7 jA 7:=yC (qW wU) J7
lemma Q9:uB kp 2141 7:=d7q (qY yV) (Fy (qU wU) (Y (rB wV) q1) (Fy (qV wU) F2 a4))
lemma R0:c7 jB 7:=yC (rA wV) J7
lemma R1:c7 lr 5:=yC (rz wV) A9
lemma R2:c7 jd 5:=yC (ry wV) m7
lemma R3:c7 iV 5:=yC (rx wV) m7
lemma R4:uB ny 410 4:=Y (rv wV) C5
lemma R5:uB ij 475 4:=Y (ru wV) q4
lemma R6:uB nz 666 4:=Y (rt wV) C5
lemma R7:uB hE 1358 6:=Y (rr wV) F2
lemma R8:uB nA 454 3:=Y (rq wV) p8
lemma R9:uB ke 1358 3:=Y (rp wV) p8
lemma S0:uB ji 1358 3:=Y (ro wV) p8
lemma S1:uB iI 1478 8:=d7q sc (Fy (rg wV) R7 (Fy (ri wV) (Y (rh wV) F2) (Fy (rj wV) R8 (Fy (rk wV) R9 (Fy (rm wV) (Y (rl wV) p8) (Fy (rn wV) S0 a4))))))
lemma S2:uB kG 3999 8:=Y (rf wV) t1
lemma S3:c7 oY 4:=d6 (d7q (qX yV) a4)
lemma S4:c7 oZ 6:=d6 (d7q (qW yV) (Fb K3 (Fb (yC (rd wV) S3) (Fb (yC (re wV) S3) (Fb S3 a4)))))
lemma X4:c7 lc 6:=yC (rc wV) S4
lemma X5:c7 iW 5:=yC (rb wV) m7
lemma X6:zB gS 983 9 [gy]:=d4 gz (ra wV) (c8q sd (Fa Q8 (FY (rv wW) Q9 (Fa R0 (Fa R1 (Fa R2 (Fy (rx wW) P8 (Fy (rz wW) (Y (ry wW) q4) (Fy (rB wW) (Y (rA wW) C5) (Fy (qU wV) Q0 (Fy (qW wV) (Y (qV wV) p9) (Fy (qX wV) P9 (Fy (qZ wV) (Y (qY wV) p9) a4))))))))))))) (d4 gA (ru wW) (c8q se (Fa Q8 (Fy (rh wW) (Y (rg wW) Q9) (Fa R0 (Fa R3 (Fy (rj wW) (Y (ri wW) p9) (Fy (rk wW) R4 (Fy (rm wW) (Y (rl wW) p9) (Fy (rn wW) R5 (Fy (rp wW) (Y (ro wW) p9) (Fy (rq wW) R6 (Fy (rt wW) (Y (rr wW) q4) a4)))))))))))) (d4 gD (rf wW) (c8q (qV yV) (Fy (re wW) (Y (rd wW) S1) a4)) (d4 gF (rc wW) (c8q (qU yV) (Fy (rb wW) S2 a4)) (d4 gG (ra wW) (c8q sf (Fa R0 (Fa X4 (Fa R2 (Fy (rA wX) (Y (rz wX) G2) (Fy (rB wX) L5 (Fy (qV wW) (Y (qU wW) p9) (Fy (qX wW) (Y (qW wW) C5) (Fy (qZ wW) (Y (qY wW) q4) a4))))))))) (c8q sg (Fa Q8 (Fa R0 (Fa X4 (Fa R1 (Fa K3 (Fa (yC (ru wX) m7) (Fa R3 (Fa A9 (Fa R2 (Fa X5 (Fa (yC (rv wX) S3) (Fa (yC (rx wX) S3) (Fa (yC (ry wX) S3) a4))))))))))))))))))
lemma X7:c7 gS 9:=jC (rt wX) (d4 gy (rr wX) (c8q (rj yW) (Fy (rq wX) Q7 a4)) X6)
lemma X8:c7 jD 9:=yC (rp wX) X7
lemma X9:uB jb 2261 7:=d7q (ri yW) (Fy (ro wX) F2 a4)
lemma Y0:uB 3770 1667 5:=d7q (rh yW) (FY (rn wX) q4 a4)
lemma Y1:uB oV 3039 5:=Y (rm wX) Y0
lemma Y2:uB 237626 1669 5:=d7q (rg yW) (Fy (rl wX) s8 a4)
lemma Y3:c7 le 5:=yC (rk wX) A9
lemma Y4:uB iB 2135 4:=Y (rj wX) p9
lemma Y5:uB nD 2133 4:=Y (ri wX) C5
lemma Y6:uB jf 2263 9:=d7q sh (Fy (qW wX) J2 (Fy (qX wX) X9 (Fa (yC (qY wX) S4) (Fy (qZ wX) Y1 (Fy (rb wX) (Y (ra wX) Y2) (Fa Y3 (Fy (rc wX) G4 (Fy (re wX) (Y (rd wX) p9) (Fy (rf wX) J1 (Fy (rg wX) Y4 (Fy (rh wX) Y5 a4)))))))))))
lemma Y7:uB ik 473 7:=Y (qV wX) x9
lemma Y8:uB nE 2515 11:=d7q si (Fy (rq wY) (d7q (re yW) (F F6 a4)) (Fy (ru wY) (d7q (rf yW) (Fy (rt wY) (Y (rr wY) G1) a4)) (Fy (rx wY) (yB (rv wY) K8) (Fa Q6 (Fa X8 (Fy (rz wY) (yB (ry wY) Y6) (Fy (rB wY) (Y (rA wY) B2) (Fy (qU wX) Y7 a4))))))))
lemma Y9:uB 3380 2321 4:=yB (rp wY) (Y (ro wY) p9)
lemma Z0:uB je 2321 3:=Y (rn wY) a7
lemma Z1:uB jx 2321 7:=d7q (rd yW) (F Y9 (F Z0 a4))
lemma Z2:uB hJ 341 6:=yB (rm wY) (Y (rl wY) q1)
lemma Z3:uB ob 92 4:=yB (rk wY) (Y (rj wY) p9)
lemma Z4:uB oc 77 5:=d7q (rc yW) (Fy (ri wY) Z3 a4)
lemma Z5:uB 3445 2373 5:=Y (rh wY) Z4
lemma Z6:uB iT 2133 5:=yB (rg wY) G3
lemma Z7:c7 gT 5:=yC (rf wY) m7
lemma Z8:uB lI 2393 10:=d7q sk (Fy (rA wZ) Z1 (Fy (qW wY) (yB (qV wY) (Y (qU wY) (d7q sj (FY (rB wZ) q3 a4)))) (F (yB (qY wY) (Y (qX wY) x5)) (Fy (qZ wY) Z2 (Fy (ra wY) Z5 (Fy (rd wY) (yB (rc wY) (Y (rb wY) q3)) (Fy (re wY) Z6 (Fa Z7 a4))))))))
lemma Z9:uB iQ 202 7:=d7q (rb yW) (F (yB (rx wZ) (Y (rv wZ) p8)) (F F4 (F (yB (rz wZ) (Y (ry wZ) p8)) a4)))
lemma aA:uB jr 458 8:=d7q (ra yW) (Fy (ru wZ) Z9 a4)
lemma aB:uB lf 411 8:=Y (rt wZ) G1
lemma aC:uB oe 714 8:=d7q (qZ yW) (Fy (rr wZ) Z9 a4)
lemma aD:uB il 473 10:=d7q (qY yW) (FY (rm wZ) aA (Fy (rn wZ) aB (Fy (rp wZ) (Y (ro wZ) aC) (Fy (rq wZ) F7 (F Y7 a4)))))
lemma aE:uB ju 2069 4:=yB (rl wZ) G4
lemma aG:uB kF 2309 6:=d7q (qX yW) (Fy (rj wZ) aE (Fy (rk wZ) Y9 a4))
lemma aH:uB iY 341 6:=Y (ri wZ) aG
lemma aI:uB jF 92 5:=d7q (qW yW) (F Z3 a4)
lemma aJ:uB iH 341 8:=d7q (qV yW) (F aH (F Z2 (Fy (rg wZ) (Y (rf wZ) aI) (Fy (rh wZ) Z0 a4))))
lemma aK:uB lJ 2325 8:=d7q (qU yW) (Fy (re wZ) Z1 a4)
lemma aL:uB lK 3269 5:=yB (rd wZ) (Y (rc wZ) Y2)
lemma aM:uB nG 3265 5:=Y (rb wZ) aI
lemma aO:uB mh 1537 4:=d7q (rj yX) (Fy (ra wZ) a7 a4)
lemma aP:uB 61203284025 1601 5:=d7q (ri yX) (Fy (qZ wZ) aO a4)
lemma aQ:uB kk 3269 10:=d7q (rh yX) (Fy (ru xA) (Y (rt xA) aJ) (FY (rv xA) f0 (F (yB (ry xA) (Y (rx xA) t1)) (FY (rz xA) aK (Fy (qU wZ) (yB (rB xA) (Y (rA xA) K2)) (F aL (F (yB (qW wZ) (Y (qV wZ) K2)) (Fy (qX wZ) aM (FY (qY wZ) aP a4)))))))))
lemma aR:uB jz 3838 7:=Y (rr xA) Z1
lemma aS:uB ir 3838 6:=yB (rq xA) (Y (rp xA) q1)
lemma aT:uB ko 2708 9:=d7q sl (Fy (re xA) aR (Fy (rf xA) aS (F (yB (rg xA) P2) (Fy (rj xA) (yB (ri xA) (Y (rh xA) p9)) (Fy (rm xA) (yB (rl xA) (Y (rk xA) p9)) (Fy (ro xA) (Y (rn xA) a7) a4))))))
lemma aU:uB hQ 346 8:=d7q (rg yX) (Fy (rd xA) F7 a4)
lemma aV:uB lM 472 5:=d7q (rf yX) (Fy (rc xA) L0 a4)
lemma aW:uB po 1113 5:=d7q (re yX) (F r3 a4)
lemma aX:c7 lh 9:=yC (rb xA) X7
lemma aY:c7 kt 9:=yC (ra xA) Q5
lemma aZ:uB iX 221 7:=d7q (rd yX) (Fy (qZ xA) (Y (qY xA) q1) a4)
lemma bA:uB ks 345 5:=Y (qX xA) aW
lemma bB:uB ku 2269 9:=d7q (rc yX) (Fy (ry xD) (Y (rx xD) t1) (Fy (rz xD) Q9 (Fy (rA xD) X9 (Fy (rB xD) aZ (Fa Y3 (Fy (qV xA) (Y (qU xA) p9) (Fy (qW xA) Y5 a4)))))))
lemma bC:uB nH 2460 5:=Y (rv xD) K2
lemma bD:uB kX 1489 5:=Y (ru xD) K2
lemma bE:c7 oN 5:=yC (rt xD) A9
lemma bF:c7 mP 6:=d6 (d7q (rb yX) (Fb m7 (Fb bE a4)))
lemma bG:c7 ik 6:=yC (rr xD) bF
lemma bH:c7 iQ 5:=yC (rq xD) A9
lemma bI:c7 iO 4:=yC (rp xD) S3
lemma bJ:c7 pa 3:=d6 (d7q (ra yX) a4)
lemma bK:c7 jr 6:=d6 (d7q (qZ yX) (Fb bH (Fb bI (Fb bJ a4))))
abbrev so:W i1:=u0 gU hH mU 11 [gD,gy,gC,gA] gZ (l8 gZ pp rD (B 3071))
abbrev sp:W (ac×i1):=so.flatMap (fun s=>u5 gZ gU hH 10 (true,s))
abbrev sq:ac×i1->ac:=W7 gZ pp pt gU hH 10
lemma st:(sp.take 18).all sq=true:=by decide +kernel
lemma su:(sp.drop 18).all sq=true:=by decide +kernel
lemma sr:sp.all sq=true:=Br st su
lemma ss:so.all (C2 gZ pp pt gU hH 11)=true:=T2 gZ pp pt gU hH 8 so (by decide +kernel) sr
lemma bM:zB gZ 3071 11 [gD,gy,gC,gA]:=c8 (rq xE) (Fy (ru xE) (Y (rt xE) (d7q (qU yX) (FY (rr xE) t1 a4))) (Fa aX (Fa aY (Fy (rd xD) (d7q sn (Fy (rv xE) aZ (FY (ry xE) (d7q (qV yX) (FY (rx xE) q1 a4)) (Fy (rA xE) (Y (rz xE) G2) (Fa J4 (Fa K4 (Fy (rB xE) bA (Fy (qV xD) (Y (qU xD) G2) (Fy (qW xD) L3 (Fy (qY xD) (Y (qX xD) C5) (Fy (ra xD) (Y (qZ xD) q4) (Fy (rc xD) (Y (rb xD) C5) a4)))))))))))) (Fy (re xD) bB (Fy (rg xD) (Y (rf xD) K9) (Fa J8 (Fa J7 (Fy (ri xD) (d7q (qW yX) (Fy (rh xD) bC a4)) (Fy (rk xD) (Y (rj xD) (d7q (qX yX) (F bD a4))) (Fa bG (Fa (yC (rl xD) bK) (Fy (ro xD) (Y (rn xD) (d7q (qY yX) (FY (rm xD) K2 (F bC a4)))) a4))))))))))))) ss
lemma bN:zB gZ 3071 11 [gC,gA]:=d4 gy (rp xE) (c8q (ri yY) (FY (ro xE) (d7q (rj yY) (FY (rn xE) aT a4)) a4)) (d4 gD (rm xE) (c8q (rg yY) (Fy (rl xE) (Y (rk xE) (d7q sv (Fy (qX xE) (Y (qW xE) aU) (FY (qY xE) G1 (Fy (rb xE) (d7q (rh yY) (Fy (ra xE) (Y (qZ xE) F7) a4)) (FY (rc xE) B4 (Fy (rf xE) (yB (re xE) (Y (rd xE) aV)) (Fa J4 (F (yB (rh xE) (Y (rg xE) G2)) (F (yB (rj xE) (Y (ri xE) aW)) a4)))))))))) a4)) bM)
lemma bO:uB gZ 3071 11:=j4 (d4 gA (qV xE) (k8 [] (yB (qU xE) (d7q (rf yY) (Fy (rB xF) aD a4)))) (d4 gC (rA xF) (k8 [gA] (Y (rz xF) (d7q (re yY) (Fy (ry xF) aQ a4)))) bN))
lemma bP:uB mi 412 6:=d7q (rd yY) a4
lemma bQ:uB 58902405174 2461 10:=d7q sw (Fy (ru xF) B2 (Fy (rv xF) B3 (Fy (rx xF) bP (Fa B0 a4))))
lemma bS:uB ib 339 7:=d7q (rc yY) (FY (rt xF) C8 a4)
lemma bT:uB kU 343 9:=d7q sx (Fy (rq xF) bS (FY (rr xF) bS a4))
lemma bU:uB gM 2247 9:=d7q (rb yY) (Fy (rp xF) E9 a4)
lemma bV:c7 2405 3:=yC (ro xF) l6
lemma bW:c7 162279 6:=d6 (d7q (ra yY) (Fb Q2 (Fb A9 (Fb (yC (rm xF) u7) (Fb (yC (rn xF) l6) (Fb bV a4))))))
lemma bX:c7 lu 6:=yC (rl xF) K0
lemma bY:c7 kv 5:=yC (rk xF) m7
lemma bZ:c7 mQ 6:=d6 (d7q (qZ yY) (Fb bY (Fb m7 (Fb l6 (Fb (yC (ri xF) l6) (Fb (yC (rj xF) l6) a4))))))
lemma cA:c7 pP 4:=d6 (d7q (qY yY) (Fb bJ a4))
lemma cB:c7 kJ 8:=d6 (d7q sy (Fb bW (Fb bX (Fb (yC (rg xF) bK) (Fb bZ (Fb (yC (rh xF) A9) (Fb J5 (Fb bY (Fb m7 (Fb Q2 (Fb cA (Fb bV (Fb m6 a4)))))))))))))
lemma cC:c7 jS 8:=yC (rf xF) cB
lemma cD:uB mm 2457 8:=d7q (qX yY) (Fy (re xF) B2 a4)
abbrev sA:W i1:=u0 gL im pb 12 [] gN (l8 gN jT rE (B 3551))
abbrev sC:W (ac×i1):=sA.flatMap (fun s=>u5 gN gL im 11 (true,s))
abbrev sD:ac×i1->ac:=W7 gN jT jU gL im 11
lemma sG:(sC.take 3).all sD=true:=by decide +kernel
lemma sH:cK sC sD 3 2=true:=by decide +kernel
lemma sI:cK sC sD 5 2=true:=by decide +kernel
lemma sJ:cK sC sD 7 5=true:=by decide +kernel
lemma sK:cK sC sD 12 7=true:=by decide +kernel
lemma sL:(sC.drop 19).all sD=true:=by decide +kernel
lemma sE:sC.all sD=true:=Br sG (w3 sH (w3 sI (w3 sJ (w3 sK sL))))
lemma sF:sA.all (C2 gN jT jU gL im 12)=true:=T2 gN jT jU gL im 9 sA (by decide +kernel) sE
lemma cE:uB gN 3551 12:=d7 (rA xG) (FY (rB xG) bQ (FY (qU xF) bT (FY (qV xF) bU (Fa cC (FY (qW xF) cD (FY (qY xF) (d7q (qU yY) (Fy (qX xF) bS a4)) (FY (rb xF) (d7q (qV yY) (Fy (ra xF) (d7q (qW yY) (FY (qZ xF) bP a4)) a4)) (FY (rc xF) y8 (Fy (rd xF) K9 a4))))))))) sF
lemma cF:c7 hE 5:=yC (rz xG) m7
lemma cG:uB iH 339 8:=d7q (rj yZ) (Fy (rx xG) (Y (rv xG) x8) (Fa cF (Fy (ry xG) F3 a4)))
lemma cH:uB hY 454 8:=d7q (ri yZ) (Fy (ru xG) (Y (rt xG) F7) a4)
lemma cI:uB gS 455 10:=d7q sM (Fy (rl xG) (Y (rk xG) cG) (FY (rm xG) E9 (Fy (ro xG) (Y (rn xG) G1) (Fy (rp xG) cH (Fa (yC (rq xG) A9) (Fa X5 (FY (rr xG) C8 a4)))))))
lemma cJ:uB gP 3579 11:=Y (rj xG) Y8
lemma cL:uB iB 2069 4:=yB (ri xG) Y4
lemma cM:uB iE 2133 8:=d7q (rh yZ) (Fy (rc xG) aE (Fy (re xG) (yB (rd xG) J1) (Fy (rf xG) cL (Fy (rh xG) (Y (rg xG) c5) a4))))
lemma cN:uB 3315 2245 5:=Y (rb xG) Z4
lemma cO:uB 233016 1543 5:=d7q (rg yZ) (Fy (ra xG) p9 a4)
lemma cP:uB ky 2393 8:=yB (qZ xG) (Y (qY xG) r6)
lemma cQ:uB kz 465 8:=d7q (rf yZ) (Fy (ry xH) Z2 (Fy (rB xH) (yB (rA xH) (Y (rz xH) p9)) (Fy (qW xG) (yB (qV xG) (Y (qU xG) p9)) (Fy (qX xG) Z0 a4))))
lemma cR:uB 805506096 2069 5:=d7q (re yZ) (F cL a4)
lemma cS:uB pu 2513 10:=d7q sN (Fy (rf xH) cP (Fy (rg xH) cQ (Fy (ri xH) (Y (rh xH) aK) (Fy (rk xH) (Y (rj xH) aG) (Fy (rl xH) cN (Fy (ro xH) (yB (rn xH) (Y (rm xH) K2)) (Fy (rq xH) (Y (rp xH) cR) (Fy (rr xH) Z5 (Fy (rv xH) (yB (ru xH) (Y (rt xH) aW)) (Fy (rx xH) Z6 a4))))))))))
lemma cT:uB gP 2503 11:=d7q (rd yZ) (Fy (re xH) cI a4)
lemma cU:uB 228855 3398 10:=d7q (rc yZ) (FY (rd xH) aT a4)
lemma cV:uB mK 3582 10:=Y (rc xH) cU
lemma cW:c7 la 6:=yC (rb xH) bF
lemma cX:c7 nN 6:=yC (ra xH) K0
lemma cY:c7 kG 6:=d6 (d7q (rb yZ) (Fb R1 (Fb K3 a4)))
lemma cZ:c7 jk 6:=yC (qZ xH) cY
lemma dg:c7 nO 6:=yC (qY xH) bW
abbrev sO:W i1:=u0 gV jN ol 11 [gy,gD,gA,gz] gP (l8 gP pv rG (B 3583))
abbrev sP:W (ac×i1):=sO.flatMap (fun s=>u5 gP gV jN 10 (true,s))
abbrev sQ:ac×i1->ac:=W7 gP pv pw gV jN 10
lemma sT:(sP.take 10).all sQ=true:=by decide +kernel
lemma sU:cK sP sQ 10 9=true:=by decide +kernel
lemma sV:cK sP sQ 19 9=true:=by decide +kernel
lemma sW:(sP.drop 28).all sQ=true:=by decide +kernel
lemma sR:sP.all sQ=true:=Br sT (w3 sU (w3 sV sW))
lemma sS:sO.all (C2 gP pv pw gV jN 11)=true:=T2 gP pv pw gV jN 8 sO (by decide +kernel) sR
lemma dh:zB gP 3583 11 [gy,gD,gA,gz]:=c8 (rt xI) (Fy (rv xI) (Y (ru xI) K8) (Fa Q5 (Fy (ry xI) (Y (rx xI) Y6) (Fa X7 (Fy (rz xI) P3 (Fy (rB xI) (Y (rA xI) F2) (Fy (qW xH) (Y (qV xH) (d7q (ra yZ) (FY (qU xH) K2 a4))) (Fa (yC (qX xH) bF) (Fa cW (Fa cX (Fa cZ (Fa dg a4)))))))))))) sS
lemma di:uB gP 3583 11:=j4 (d4 gz (rr xI) (k8 [] (Y (rq xI) (d7q (qZ yZ) (Fy (rp xI) cS a4)))) (d4 gA (ro xI) (k8 [gz] cJ) (d4 gD (rn xI) (k8 qT (yB (rm xI) cT)) (d4 gy (rl xI) (c8q (qY yZ) (F cV a4)) dh))))
lemma dj:uB gR 3159 10:=d7q (qX yZ) (Fy (rk xI) (Y (rj xI) C7) a4)
lemma dk:c7 ii 6:=yC (ri xI) bK
lemma dl:uB 59070443575 2509 10:=d7q (qW yZ) (Fy (rh xI) C7 a4)
lemma dm:uB gT 1358 6:=Y (rg xI) F2
lemma dn:uB hQ 1358 8:=d7q (qV yZ) (F dm (F R7 (FY (re xI) C5 (F S0 (FY (rf xI) p8 (F R9 a4))))))
lemma dp:uB hY 2774 8:=Y (rd xI) dn
lemma dq:uB kU 1111 8:=d7q (qU yZ) (Fy (rc xI) (Y (rb xI) B4) a4)
lemma dr:uB 28998219456 718 8:=d7q (rj zA) (Fy (ra xI) B4 a4)
lemma ds:uB 27924211328 654 6:=d7q (ri zA) (Fy (qZ xI) C9 a4)
lemma dt:c7 lQ 7:=yC (qY xI) J7
lemma du:c7 px 8:=d6 (d7q (rh zA) (Fb dt (Fb bZ (Fb (yC (qW xI) bK) (Fb (yC (qX xI) A9) (Fb bY (Fb m7 (Fb m6 a4))))))))
lemma dv:c7 iJ 8:=yC (qV xI) du
lemma dw:uB gN 3807 12:=d7q sY (FY (qZ xJ) dj (FY (ra xJ) bQ (Fy (rk xJ) (d7q (rd zA) (Fy (rj xJ) (Y (ri xJ) (d7q sX (Fy (rc xJ) (Y (rb xJ) x8) (Fy (re xJ) (Y (rd xJ) x8) (Fa dk (Fy (rh xJ) (yB (rg xJ) (Y (rf xJ) p8)) a4)))))) a4)) (FY (rl xJ) dl (FY (rm xJ) dj (FY (rn xJ) dl (Fy (rB xJ) (d7q (re zA) (Fy (ro xJ) dp (FY (rp xJ) dq (FY (rq xJ) dq (FY (rr xJ) dr (FY (rt xJ) dr (Fy (rv xJ) (Y (ru xJ) K9) (FY (ry xJ) (d7q (rf zA) (Fy (rx xJ) bP a4)) (Fy (rA xJ) (Y (rz xJ) ds) a4))))))))) (Fy (qU xI) (d7q (rg zA) (F dp a4)) (Fa dv a4)))))))))
lemma dx:uB lR 920 8:=d7q (rc zA) (Fy (qY xJ) (Y (qX xJ) F7) a4)
lemma dy:uB kC 1674 6:=Y (qW xJ) F2
lemma dz:uB 5858688 394 5:=d7q (rb zA) (Fy (qV xJ) (yB (qU xJ) (Y (rB xK) s8)) a4)
lemma dB:uB lT 1170 4:=Y (rA xK) C5
lemma dC:uB iZ 1433 8:=Y (rz xK) j3
lemma dD:uB jX 1547 6:=Y (ry xK) b6
lemma dE:uB mw 1802 6:=d7q (qX zA) (FY (rp xK) (d7q (qY zA) (Fy (ro xK) c5 a4)) (Fy (rt xK) (d7q (qZ zA) (Fy (rr xK) (Y (rq xK) c5) a4)) (Fy (rv xK) (Y (ru xK) (d7q (ra zA) (F e9 a4))) (FY (rx xK) c5 a4))))
lemma dF:uB mm 1433 9:=d7q (qW zA) (F dC a4)
lemma dG:uB 49073541120 852 6:=d7q (qV zA) (FY (rn xK) j2 a4)
lemma dH:uB gN 3935 12:=Y (rm xK) cE
lemma dI:uB lB 3963 10:=Y (rl xK) cS
lemma dJ:c7 jW 5:=yC (rk xK) m7
lemma dK:uB ic 3335 9:=d7q sZ (FY (ri xK) B4 (Fa (yC (rj xK) m7) (Fa dJ (Fa p5 a4))))
lemma dL:uB iq 3207 8:=Y (rh xK) E9
lemma dM:uB gM 3207 9:=d7q (qU zA) (F dL a4)
lemma dN:c7 my 6:=yC (rg xK) bZ
lemma dP:c7 jZ 6:=yC (rf xK) bF
lemma dQ:c7 hV 6:=yC (re xK) bF
lemma dR:c7 mB 6:=yC (rd xK) bZ
lemma dS:uB ot 3463 11:=d7q ta (Fy (rB xL) dK (Fy (qU xK) dM (FY (qV xK) dK (Fy (qX xK) (d7q (rh zC) (Fy (qW xK) dL a4)) (Fa dN (Fa dP (Fy (qZ xK) (d7q (ri zC) (FY (qY xK) C8 a4)) (Fy (rc xK) (Y (rb xK) (d7q (rj zC) (FY (ra xK) C8 a4))) (Fa dQ (Fa dR a4))))))))))
lemma dT:uB js 3999 11:=Y (rA xL) dS
lemma dU:uB hE 1094 7:=d7q (rg zC) (FY (rx xL) a7 (FY (ry xL) a7 (FY (rz xL) a7 a4)))
lemma dV:uB gT 1099 7:=Y (rv xL) dU
lemma dW:uB ii 357 7:=d7q (rf zC) (Fy (ru xL) aH a4)
lemma dX:uB jg 2135 6:=Y (rt xL) q1
lemma dY:uB jq 1089 4:=d7q (re zC) (Fy (rr xL) a7 a4)
lemma dZ:uB gT 3162 6:=Y (rq xL) F2
lemma ea:uB 12058670 905 5:=d7q (rd zC) (Fy (rp xL) s9 a4)
lemma eb:uB iO 2382 5:=Y (ro xL) aW
lemma ec:uB hQ 348 7:=d7q (rc zC) (Fy (rl xL) aI (F (yB (rm xL) eb) (Fa Z7 (FY (rn xL) dY a4))))
lemma ed:uB hQ 1309 7:=Y (rk xL) ec
lemma ee:uB hJ 1309 6:=Y (rj xL) b6
lemma ef:uB iY 3335 6:=Y (ri xL) q1
lemma eg:uB iY 1309 6:=yB (rh xL) ef
lemma eh:uB iO 1309 5:=yB (rg xL) (Y (rf xL) aW)
lemma ei:uB kE 1099 8:=d7q (rb zC) (F dV a4)
lemma ej:uB jI 1624 5:=Y (re xL) aV
lemma ek:uB 62277025850 1665 5:=d7q (ra zC) (Fy (rd xL) aO a4)
lemma el:zB ia 4027 12 qL:=c8q (qU zC) (FY (rc xL) (d7q (qV zC) (Fy (rb xL) (d7q tb (FY (ro xM) (d7q (qW zC) (Fy (rn xM) dU a4)) (Fy (rp xM) ei (Fy (rr xM) (d7q (qX zC) (FY (rq xM) dU a4)) (FY (ry xM) (d7q (qY zC) (Fy (ru xM) (Y (rt xM) a7) (Fy (rx xM) (Y (rv xM) c5) a4))) (Fy (rA xM) (Y (rz xM) b6) (FY (rB xM) b6 (F (yB (qV xL) (Y (qU xL) K2)) (Fy (qX xL) (yB (qW xL) ej) (Fy (qZ xL) (Y (qY xL) ek) (FY (ra xL) (d7q (qZ zC) (F p6 a4)) a4))))))))))) a4)) a4)
lemma em:uB 22554084693 1355 6:=d7q (rj zD) (Fa (yC (rk xM) S3) (Fa (yC (rl xM) bJ) (Fa (yC (rm xM) bJ) a4)))
lemma en:uB hZ 345 8:=d7q (ri zD) (Fy (rj xM) F7 a4)
lemma eo:uB 855638067 1233 5:=d7q (rh zD) (FY (ri xM) s8 a4)
lemma ep:c7 iY 5:=yC (rh xM) A9
lemma er:uB jH 1115 10:=d7q tc (FY (qZ xM) cH (FY (ra xM) en (FY (rb xM) x8 (F (yB (rd xM) (Y (rc xM) F2)) (FY (re xM) x8 (F (yB (rg xM) (Y (rf xM) eo)) (Fa ep a4)))))))
lemma es:uB 22906490880 380 6:=d7q (rg zD) (Fy (qY xM) (Y (qX xM) L3) a4)
lemma et:uB kD 1946 9:=d7q td (Fy (ro xN) dy (FY (rp xN) es (FY (ru xN) (d7q (rf zD) (Fy (rr xN) (Y (rq xN) L3) (Fy (rt xN) R8 a4))) (Fy (rv xN) R4 (Fy (rx xN) R6 (Fy (ry xN) dB (Fy (rA xN) (Y (rz xN) C5) (Fy (qU xM) (Y (rB xN) C5) (Fy (qW xM) (Y (qV xM) p8) a4)))))))))
lemma eu:uB nI 1241 7:=d7q (re zD) (Fy (rn xN) t0 a4)
lemma ev:uB iM 1881 6:=Y (rm xN) es
lemma ew:uB mI 714 5:=Y (rl xN) aW
lemma ex:c7 hY 6:=d6 (d7q (rd zD) (Fb R3 (Fb R2 a4)))
lemma ey:uB pE 858 6:=d7q (rc zD) (Fa R3 a4)
lemma ez:uB hZ 1497 8:=Y (rk xN) dn
lemma eA:uB iW 857 6:=Y (rj xN) F2
lemma eB:uB pd 2633 4:=Y (ri xN) C5
lemma eC:uB nV 857 4:=Y (rh xN) C5
lemma eD:uB hZ 3357 8:=Y (rg xN) S1
lemma eE:uB iM 860 6:=d7q (rb zD) (FY (re xN) aV (FY (rf xN) aV a4))
lemma eF:c7 iK 5:=yC (rd xN) m7
lemma eG:uB lS 798 6:=d7q (ra zD) (Fa eF a4)
lemma eH:uB iI 1430 7:=d7q (qZ zD) (Fa (yC (qZ xN) S3) (Fy (rb xN) (Y (ra xN) p8) (FY (rc xN) p8 a4)))
lemma eI:c7 iC 4:=yC (qY xN) S3
lemma eJ:c7 ib 6:=yC (qX xN) bK
lemma eK:uB kK 1807 6:=Y (qW xN) (d7q (qY zD) (Fy (qV xN) bA a4))
lemma eL:zB gQ 1950 10 qC:=d4 gC (qU xN) (c8q (qW zD) (Fy (rB xO) (Y (rA xO) (d7q (qX zD) (Fy (rz xO) aU a4))) a4)) (c8q te (Fy (re xO) (Y (rd xO) (d7q (rh zE) (Fy (qY xO) eE (Fy (qZ xO) eG (Fy (rb xO) (Y (ra xO) G2) (Fy (rc xO) eb (Fa Z7 (Fa cF a4)))))))) (FY (rn xO) (d7q (ri zE) (Fy (rg xO) (Y (rf xO) eH) (FY (rh xO) eG (FY (ri xO) eG (Fy (rl xO) (Y (rk xO) (d7q (rj zE) (Fa eI (Fa (yC (rj xO) S3) a4)))) (Fa (yC (rm xO) S3) a4)))))) (Fy (ro xO) eH (FY (rp xO) (d7q (qU zD) (Fa eJ a4)) (Fy (rr xO) (Y (rq xO) ey) (Fy (ru xO) (Y (rt xO) (d7q (qV zD) (Fa Z7 a4))) (Fy (rx xO) (Y (rv xO) eE) (Fy (ry xO) eK (Fa bH a4))))))))))
lemma eM:zB gQ 1950 10 [gD,gA]:=d4 gG (qX xO) (k8 [gD,gA] (yB (qW xO) (d7q (rg zE) (FY (qV xO) et a4)))) (d4 gH (qU xO) (k8 [gG,gD,gA] (yB (rB xP) (d7q (re zE) (FY (rA xP) (d7q (rf zE) (Fy (rz xP) eD a4)) a4)))) (d4 gz (ry xP) (c8q (rc zE) (Fy (rx xP) (d7q (rd zE) (Fy (rl xP) ed (FY (rm xP) dW (Fy (ro xP) (Y (rn xP) dW) (FY (rp xP) ec (Fy (rq xP) eh (Fy (ru xP) (yB (rt xP) (Y (rr xP) aW)) (Fa cF (Fa Z7 (FY (rv xP) dY a4)))))))))) a4)) eL))
lemma eN:zB gQ 1950 10 [gA]:=d4 gD (rk xP) (k8 [gA] (yB (rj xP) (d7q (qZ zE) (FY (rf xP) (d7q (ra zE) (Fy (qZ xP) ez (Fy (ra xP) eA (Fy (rc xP) (Y (rb xP) F2) (F ev (Fy (rd xP) eB (Fy (re xP) eC a4))))))) (Fy (ri xP) (Y (rh xP) (d7q (rb zE) (Fy (rg xP) S1 a4))) a4))))) eM
lemma eO:uB gQ 1950 10:=j4 (d4 gA (qY xP) (k8 [] (yB (qX xP) (d7q tf (Fy (rt xQ) et (FY (ru xQ) aZ (FY (rv xQ) eu (Fy (rx xQ) ev (Fy (rz xQ) (d7q (qW zE) (Fy (ry xQ) ew a4)) (Fy (rB xQ) (Y (rA xQ) (d7q (qX zE) (Fa Z7 a4))) (Fy (qV xP) (d7q (qY zE) (Fy (qU xP) ew a4)) (Fa ex (Fy (qW xP) ey a4)))))))))))) eN)
lemma eP:uB 845 1807 4:=Y (rr xQ) q4
lemma eQ:uB ix 1679 9:=Y (rq xQ) Y6
lemma eR:zB ia 4031 12 pZ:=d4 gC (rp xQ) (c8q (qU zE) (FY (ro xQ) (d7q (qV zE) (Fy (rn xQ) (d7q tg (Fy (rd xQ) (Y (rc xQ) cH) (FY (re xQ) dx (Fy (rg xQ) (Y (rf xQ) F2) (Fy (ri xQ) (Y (rh xQ) x8) (FY (rj xQ) x8 (F (yB (rl xQ) (Y (rk xQ) em)) (F (yB (rm xQ) ej) a4)))))))) a4)) a4)) (d4 gD (rb xQ) (c8q (ri zF) (FY (ra xQ) (d7q (rj zF) (Fy (qZ xQ) er a4)) a4)) (c8q th (Fy (rA xS) eO (Fy (rg xR) (d7q (rd zF) (Fy (qU xR) (Y (rB xS) J2) (FY (qV xR) aZ (Fy (qX xR) (Y (qW xR) F2) (Fy (qY xR) ef (F eK (Fy (ra xR) (Y (qZ xR) cO) (Fy (rc xR) (Y (rb xR) s8) (FY (rd xR) C5 (F eP (Fy (rf xR) (Y (re xR) s8) a4))))))))))) (Fy (rh xR) eQ (Fy (rj xR) (Y (ri xR) t1) (Fy (rk xR) eD (Fy (rl xR) S2 (Fy (rn xR) (d7q (re zF) (FY (rm xR) X9 a4)) (Fy (ry xR) (Y (rx xR) (d7q (rf zF) (Fy (rp xR) (Y (ro xR) em) (Fa (yC (rq xR) bK) (Fy (rt xR) (Y (rr xR) Y0) (Fa o2 (Fa (yC (ru xR) A9) (Fa eI (Fa (yC (rv xR) cA) a4))))))))) (Fy (qW xQ) (Y (qV xQ) (d7q (rg zF) (Fy (rz xR) dm (FY (rA xR) em (FY (rB xR) ey (Fa (yC (qU xQ) bF) a4)))))) (Fy (qY xQ) (Y (qX xQ) (d7q (rh zF) (Fa J9 a4))) a4))))))))))))
lemma eS:zB ia 4031 12 []:=d4 gy (rz xS) (c8q (ra zF) (FY (ry xS) (d7q (rb zF) (Fy (rx xS) (d7q ti (Fy (qW xS) (Y (qV xS) aC) (Fy (qZ xS) (d7q (rc zF) (Fy (qY xS) (Y (qX xS) Z9) a4)) (Fy (rb xS) (Y (ra xS) aA) (Fy (rd xS) (yB (rc xS) dZ) (Fy (rg xS) (yB (rf xS) (Y (re xS) F2)) (Fy (rj xS) (yB (ri xS) (Y (rh xS) Y0)) (Fy (rm xS) (yB (rl xS) (Y (rk xS) ea)) (Fy (rp xS) (yB (ro xS) (Y (rn xS) K2)) (Fy (rt xS) (yB (rr xS) (Y (rq xS) G2)) (Fy (rv xS) (Y (ru xS) dz) a4))))))))))) a4)) a4)) (d4 gz (qU xS) (c8q (qY zF) (Fy (rB xT) (d7q (qZ zF) (Fy (rA xT) (d7q tj (FY (rr xT) cQ (FY (rt xT) f0 (F ed (F ee (F eg (FY (ru xT) aP (Fy (rx xT) (Y (rv xT) aI) (Fy (rz xT) (Y (ry xT) aI) (F eh (Fa Z7 (Fa cF a4)))))))))))) a4)) a4)) (d4 gA (rq xT) el eR))
lemma eT:uB mD 469 9:=d7q (qX zF) (FY (rp xT) f0 a4)
lemma eU:c7 ic 8:=yC (ro xT) cB
lemma eV:c7 jt 8:=yC (rn xT) du
lemma eW:zB gR 3415 10 qO:=d4 gJ (rm xT) (k8 qO (d7q (qW zF) (Fy (rl xT) bT a4))) (d4 gH (rk xT) (k8 qF dj) (d4 gF (rj xT) (k8 qG (d7q (qV zF) (Fy (ri xT) dK a4))) (c8q tk (Fa eU (Fy (rc xT) (Y (rb xT) (d7q (rj zG) (Fy (qX xT) K9 (Fa (yC (qY xT) bF) (Fa (yC (qZ xT) bK) (Fa dP (Fa (yC (ra xT) bK) a4))))))) (Fa eV (Fy (re xT) (Y (rd xT) K9) (Fa eJ (Fa (yC (rf xT) bF) (Fa K1 (Fa dk (Fy (rg xT) (d7q (qU zF) (Fa dJ a4)) (Fa (yC (rh xT) K0) a4)))))))))))))
lemma eX:uB gR 3415 10:=j4 (d4 gK (qW xT) (k8 [] (d7q (ri zG) (FY (qV xT) eT a4))) eW)
lemma eY:c7 li 5:=yC (qU xT) K3
lemma eZ:uB lI 1371 9:=d7q tm (Fy (rj xU) x6 (Fy (rn xU) (d7q (rh zG) (Fa eY (Fy (rk xU) s5 (Fa x0 (Fy (rm xU) (Y (rl xU) p8) a4))))) (Fy (ro xU) bD (Fy (rq xU) (Y (rp xU) K2) (Fa bY (Fy (rt xU) (Y (rr xU) aW) (Fy (ru xU) aW (Fa eY (Fy (rx xU) (Y (rv xU) q3) (Fy (rz xU) (Y (ry xU) G2) (Fy (rB xU) (Y (rA xU) p9) a4)))))))))))
lemma fa:uB gM 4093 9:=Y (ri xU) eZ
lemma fb:uB gM 4091 9:=Y (rh xU) eZ
lemma fc:uB iA 3279 7:=Y (rg xU) K9
lemma fd:c7 7079643 5:=d6 (d7q (rg zG) (Fb S3 a4))
lemma fe:zB gM 3271 9 [gz]:=d4 gA (rf xU) (k8 [gz] (yB (re xU) fb)) (d4 gF (rd xU) (k8 qT dM) (d4 gG (rc xU) (k8 [gF,gA,gz] (yB (rb xU) (Y (ra xU) bU))) (d4 gJ (qZ xU) (k8 [gG,gF,gA,gz] bU) (d4 gK (qY xU) (k8 qP (d7q (rf zG) (F f1 a4))) (c8q tn (Fy (rB xV) fc (Fa (yC (qU xU) S4) (Fa (yC (qV xU) bF) (Fa dQ (Fa o2 (Fa p5 (Fa (yC (qW xU) fd) (Fa (yC (qX xU) S3) a4)))))))))))))
lemma ff:uB gM 3271 9:=j4 (d4 gz (rA xV) (k8 [] (yB (rz xV) fa)) fe)
lemma fg:c7 jY 8:=yC (ry xV) cB
lemma fh:c7 mF 8:=yC (rx xV) du
lemma fj:c7 pR 7:=d6 (d7q (re zG) (Fb (yC (rv xV) bF) (Fb bZ a4)))
lemma fk:c7 oh 7:=d6 (d7q (rd zG) (Fb (yC (ru xV) bK) (Fb S4 a4)))
abbrev tq:W i1:=u0 gL iy lp 12 pX gN (l8 gN jT rJ (B 4063))
abbrev tr:W (ac×i1):=tq.flatMap (fun s=>u5 gN gL iy 11 (true,s))
abbrev ts:ac×i1->ac:=W7 gN jT jU gL iy 11
lemma tw:(tr.take 1).all ts=true:=by decide +kernel
lemma tx:cK tr ts 1 1=true:=by decide +kernel
lemma ty:cK tr ts 2 1=true:=by decide +kernel
lemma tz:cK tr ts 3 1=true:=by decide +kernel
lemma tA:cK tr ts 4 1=true:=by decide +kernel
lemma tB:cK tr ts 5 1=true:=by decide +kernel
lemma tC:cK tr ts 6 1=true:=by decide +kernel
lemma tE:cK tr ts 7 1=true:=by decide +kernel
lemma tF:cK tr ts 8 1=true:=by decide +kernel
lemma tG:cK tr ts 9 1=true:=by decide +kernel
lemma tH:cK tr ts 10 1=true:=by decide +kernel
lemma tI:cK tr ts 11 1=true:=by decide +kernel
lemma tJ:cK tr ts 12 1=true:=by decide +kernel
lemma tK:cK tr ts 13 3=true:=by decide +kernel
lemma tL:cK tr ts 16 2=true:=by decide +kernel
lemma tM:cK tr ts 18 2=true:=by decide +kernel
lemma tN:cK tr ts 20 3=true:=by decide +kernel
lemma tO:cK tr ts 23 1=true:=by decide +kernel
lemma tP:cK tr ts 24 1=true:=by decide +kernel
lemma tQ:cK tr ts 25 1=true:=by decide +kernel
lemma tR:cK tr ts 26 5=true:=by decide +kernel
lemma tS:cK tr ts 31 4=true:=by decide +kernel
lemma tT:cK tr ts 35 1=true:=by decide +kernel
lemma tU:cK tr ts 36 2=true:=by decide +kernel
lemma tV:cK tr ts 38 5=true:=by decide +kernel
lemma tW:cK tr ts 43 1=true:=by decide +kernel
lemma tX:cK tr ts 44 1=true:=by decide +kernel
lemma tY:cK tr ts 45 1=true:=by decide +kernel
lemma tZ:cK tr ts 46 3=true:=by decide +kernel
lemma uo:cK tr ts 49 7=true:=by decide +kernel
lemma up:(tr.drop 56).all ts=true:=by decide +kernel
lemma tu:tr.all ts=true:=Br tw (w3 tx (w3 ty (w3 tz (w3 tA (w3 tB (w3 tC (w3 tE (w3 tF (w3 tG (w3 tH (w3 tI (w3 tJ (w3 tK (w3 tL (w3 tM (w3 tN (w3 tO (w3 tP (w3 tQ (w3 tR (w3 tS (w3 tT (w3 tU (w3 tV (w3 tW (w3 tX (w3 tY (w3 tZ (w3 uo up)))))))))))))))))))))))))))))
lemma tv:tq.all (C2 gN jT jU gL iy 12)=true:=T2 gN jT jU gL iy 9 tq (by decide +kernel) tu
lemma fl:zB gN 4063 12 pX:=c8 (rc xV) (FY (rd xV) eX (FY (re xV) eX (FY (ri xV) (d7q tp (Fy (rf xV) ff (Fa eU (Fa fg (Fy (rg xV) fc (Fa (yC (rh xV) bK) (Fa dN (Fa dR (Fa dk a4))))))))) (Fa X7 (FY (rj xV) ff (Fa fh (Fa dv (Fa cC (Fa fg (Fy (rl xV) (Y (rk xV) K9) (Fy (rn xV) (Y (rm xV) K9) (Fy (ro xV) K9 (Fa Q8 (Fa R0 (Fa (yC (rp xV) fj) (Fa (d6 (d7q (rc zG) (Fb cX (Fb ex a4)))) (Fa (yC (rq xV) fj) (Fa (yC (rr xV) fk) (Fa (yC (rt xV) bK) a4))))))))))))))))))) tv
lemma fm:zB gN 4063 12 pW:=d4 gF (rb xV) (c8q (rb zG) (F dT a4)) (d4 gK (ra xV) (c8q (qZ zG) (FY (qZ xV) (d7q uq (Fy (rA xW) (Y (rz xW) dF) (Fy (rB xW) eT (Fy (qU xV) f0 (Fy (qW xV) (d7q (ra zG) (FY (qV xV) dG a4)) (Fy (qY xV) (Y (qX xV) b6) a4)))))) a4)) fl)
lemma fn:zB gN 4063 12 [gG]:=d4 gH (ry xW) (k8 [gG] dw) (d4 gI (rx xW) (k8 qS cE) (d4 gy (rv xW) (c8q (qY zG) a4) (d4 gz (ru xW) (c8q (qX zG) a4) (d4 gA (rt xW) (c8q (qW zG) a4) (d4 gD (rr xW) (c8q (qV zG) a4) fm)))))
lemma fo:uB gN 4063 12:=j4 (d4 gG (rq xW) (k8 [] dH) fn)
lemma fp:uB ln 2392 4:=Y (rp xW) p9
lemma fq:uB kW 1368 8:=d7q (qU zG) (FY (rl xW) j2 (F (yB (rn xW) (Y (rm xW) p9)) (F (yB (ro xW) fp) a4)))
lemma fr:uB jc 2500 4:=Y (rk xW) p9
lemma fs:c7 kr 6:=yC (rj xW) cY
lemma ft:zB gP 3015 11 qH:=d4 gF (ri xW) (c8q (ri zH) (Fy (rh xW) (Y (rg xW) (j4 (c8q (rj zH) (FY (qW xW) E9 (F (yB (qX xW) S1) (FY (qY xW) x8 (FY (qZ xW) x8 (Fa (yC (ra xW) A9) (Fa (yC (rb xW) A9) (F (yB (rd xW) (Y (rc xW) C5)) (F (yB (rf xW) (Y (re xW) C5)) a4))))))))))) a4)) (c8q ur (FY (ry xX) (d7q (rh zH) (Fy (ro xX) S1 (Fy (rq xX) (Y (rp xX) J2) (Fy (rt xX) (Y (rr xX) J2) (Fy (ru xX) fr (Fy (rx xX) (Y (rv xX) p9) a4)))))) (FY (rz xX) K8 (FY (rA xX) ff (Fa X7 (Fy (qU xW) (Y (rB xX) K8) (Fa Q5 (Fa dt (Fa (yC (qV xW) J7) (Fa fs (Fa cW a4)))))))))))
lemma fu:zB gP 3015 11 [gI]:=d4 gH (rn xX) (k8 [gI] (yB (rm xX) (Y (rl xX) (d7q (rg zH) (Fy (rk xX) aQ a4))))) (d4 gG (rj xX) (k8 [gH,gI] (yB (ri xX) (Y (rh xX) cT))) (d4 gK (rg xX) (c8q (rf zH) (Fy (rf xX) (Y (re xX) (d7q ut (FY (qW xX) cM (FY (qX xX) fq (FY (qY xX) cM (FY (qZ xX) k6 (FY (ra xX) aI (FY (rb xX) cR (FY (rc xX) j2 (F (yB (rd xX) fr) a4)))))))))) a4)) ft))
lemma fv:uB jw 3838 6:=Y (qV xX) b6
abbrev uu:W i1:=u0 jK hH mV 11 [] gY (l8 gY pL rK (B 2710))
abbrev uv:W (ac×i1):=uu.flatMap (fun s=>u5 gY jK hH 10 (true,s))
abbrev uw:ac×i1->ac:=W7 gY pL pM jK hH 10
lemma uz:(uv.take 8).all uw=true:=by decide +kernel
lemma uA:(uv.drop 8).all uw=true:=by decide +kernel
lemma ux:uv.all uw=true:=Br uz uA
lemma uy:uu.all (C2 gY pL pM jK hH 11)=true:=T2 gY pL pM jK hH 8 uu (by decide +kernel) ux
lemma fw:uB gY 2710 11:=d7 (rd xY) (FY (re xY) aT (Fy (rf xY) aT (Fy (rh xY) (Y (rg xY) fq) (Fy (rj xY) (Y (ri xY) j3) (Fy (rl xY) (Y (rk xY) Z1) (Fy (rm xY) aR (Fy (ro xY) (Y (rn xY) b6) (Fy (rr xY) (yB (rq xY) (Y (rp xY) q1)) (Fy (rt xY) fv (Fy (ru xY) aS (Fy (ry xY) (yB (rx xY) (Y (rv xY) Y2)) (Fy (rA xY) (Y (rz xY) aI) (Fy (qU xX) (Y (rB xY) aI) a4))))))))))))) uy
lemma fx:uB ku 1245 9:=d7q (re zH) (FY (rc xY) r6 a4)
lemma fy:c7 lm 8:=d6 (d7q uC (Fb bK (Fb (yC (qX xY) bK) (Fb Z7 (Fb cF (Fb R2 (Fb (yC (qY xY) l6) (Fb (yC (qZ xY) l6) (Fb (yC (ra xY) l6) (Fb (yC (rb xY) l6) a4))))))))))
lemma fz:c7 15208122 6:=d6 (d7q (rd zH) (Fb bE (Fb (yC (qW xY) u7) a4)))
lemma fB:c7 kL 6:=yC (qV xY) fz
lemma fC:c7 oO 7:=d6 (d7q (rc zH) (Fb fB (Fb bK a4)))
lemma fD:c7 iS 6:=yC (qU xY) K0
lemma fE:c7 jJ 6:=yC (rB xZ) K0
lemma fF:c7 lV 5:=d6 (d7q (rb zH) (Fb (yC (rz xZ) l6) (Fb (yC (rA xZ) l6) a4)))
lemma fG:zB ig 4091 12 qI:=d4 gF (ry xZ) (c8q (qY zH) (FY (rx xZ) (d7q uD (FY (rf xZ) (d7q (qZ zH) (FY (re xZ) f0 a4)) (F (yB (ri xZ) (Y (rh xZ) (d7q (ra zH) (Fy (rg xZ) t1 a4)))) (FY (rj xZ) eT (F (yB (rk xZ) fb) (F (yB (rm xZ) (Y (rl xZ) s3)) (F (yB (ro xZ) (Y (rn xZ) s6)) (F (yB (rq xZ) (Y (rp xZ) x5)) (F (yB (rt xZ) (Y (rr xZ) eu)) (Fy (rv xZ) (Y (ru xZ) b6) a4)))))))))) a4)) (c8q uE (FY (rl yD) bB (Fa aY (Fa aX (FY (rm yD) fx (Fy (ro yD) (Y (rn yD) fx) (Fy (qW xZ) (d7q (rj zI) (F ez (FY (rp yD) Q9 (Fy (rr yD) (Y (rq yD) eu) (FY (rt yD) eu (FY (ru yD) Q9 (Fy (rx yD) (Y (rv yD) K2) (FY (ry yD) L3 (Fy (rA yD) (Y (rz yD) aW) (Fy (qU xZ) (Y (rB yD) aW) (Fy (qV xZ) R5 a4))))))))))) (Fa X8 (FY (qX xZ) eZ (Fa (d6 (d7q (qU zH) (Fb fy (Fb fC (Fb (d6 (d7q (qV zH) (Fb K1 (Fb fD a4)))) (Fb (yC (rb xZ) (d6 (d7q (qW zH) (Fb (yC (qY xZ) bK) (Fb (yC (qZ xZ) fz) (Fb (yC (ra xZ) fd) a4)))))) (Fb fE (Fb fD (Fb (yC (rd xZ) (d6 (d7q (qX zH) (Fb fF (Fb (yC (rc xZ) u7) a4))))) a4))))))))) a4))))))))))
lemma fH:zB ig 4091 12 []:=d4 gK (rk yD) (c8q (ri zI) (FY (rj yD) fw a4)) (d4 gJ (ri yD) (c8q (rf zI) (Fy (rh yD) (d7q (rg zI) (Fy (rg yD) (d7q (rh zI) (Fy (ry yE) cG (Fy (rz yE) aU (Fy (rA yE) F5 (Fy (rB yE) en (Fy (qW yD) (yB (qV yD) (Y (qU yD) eo)) (Fy (qZ yD) (yB (qY yD) (Y (qX yD) K2)) (Fy (rc yD) (yB (rb yD) (Y (ra yD) K2)) (Fy (rf yD) (yB (re yD) (Y (rd yD) Y2)) a4))))))))) a4)) a4)) (d4 gH (rx yE) (c8q (rd zI) (Fy (rv yE) (d7q (re zI) (Fy (ru yE) er a4)) a4)) (d4 gG (rt yE) (c8q (rb zI) (Fy (rr yE) (d7q (rc zI) (Fy (rq yE) dI a4)) a4)) fG)))
lemma fI:uB lX 2135 7:=d7q (ra zI) (Fy (rj yE) (Y (ri yE) q1) (F dX (Fy (rl yE) (Y (rk yE) p8) (Fy (rn yE) (Y (rm yE) p8) (Fy (rp yE) (Y (ro yE) p8) a4)))))
lemma fJ:uB iS 3162 7:=d7q (qZ zI) (F dZ a4)
lemma fK:c7 kF 5:=yC (rh yE) A9
lemma fL:uB jg 3067 6:=Y (rg yE) q1
lemma fM:c7 kB 5:=yC (rf yE) m7
lemma fN:c7 ja 5:=yC (re yE) m7
lemma fP:uB 766955565 2905 9:=d7q uF (Fy (qV yE) fL (Fy (qW yE) eA (Fa (yC (qX yE) bZ) (Fa Q3 (Fa fM (Fa fN (Fy (qY yE) eB (Fy (ra yE) (Y (qZ yE) C5) (Fy (rc yE) (Y (rb yE) C5) (Fy (rd yE) fp a4))))))))))
abbrev uG:W i1:=u0 gV nY 658066001 11 [] ou (l8 ou ox rL (B 2545))
abbrev uH:W (ac×i1):=uG.flatMap (fun s=>u5 ou gV nY 10 (true,s))
abbrev uI:ac×i1->ac:=W7 ou ox oy gV nY 10
lemma uL:(uH.take 7).all uI=true:=by decide +kernel
lemma uM:(uH.drop 7).all uI=true:=by decide +kernel
lemma uJ:uH.all uI=true:=Br uL uM
lemma uK:uG.all (C2 ou ox oy gV nY 11)=true:=T2 ou ox oy gV nY 8 uG (by decide +kernel) uJ
lemma fQ:uB ou 2545 11:=d7 (rp yF) (Fy (rt yF) (yB (rr yF) (Y (rq yF) fP)) (Fy (rv yF) (Y (ru yF) F5) (Fy (rx yF) F6 (FY (ry yF) cD (Fy (rz yF) Y7 (Fy (qU yE) (yB (rB yF) (Y (rA yF) (d7q (qY zI) (F eA a4)))) a4)))))) uK
lemma fR:uB iD 3197 7:=Y (ro yF) x5
abbrev uO:W i1:=u0 gU lD 709361258065 11 [] gR (l8 gR oB rM (B 3381))
abbrev uQ:W (ac×i1):=uO.flatMap (fun s=>u5 gR gU lD 10 (true,s))
abbrev uR:ac×i1->ac:=W7 gR oB oC gU lD 10
lemma uU:(uQ.take 7).all uR=true:=by decide +kernel
lemma uV:(uQ.drop 7).all uR=true:=by decide +kernel
lemma uS:uQ.all uR=true:=Br uU uV
lemma uT:uO.all (C2 gR oB oC gU lD 11)=true:=T2 gR oB oC gU lD 8 uO (by decide +kernel) uS
lemma fS:uB gR 3381 11:=d7 (rt yG) (Fy (qX yF) (yB (qW yF) (Y (qV yF) (d7q uN (Fy (rv yG) (Y (ru yG) K9) (Fy (rx yG) fL (Fy (ry yG) eA (Fa R1 (Fa fM (Fa Q3 (Fa R3 (Fy (rA yG) (Y (rz yG) q4) (Fy (rB yG) fp (Fy (qU yF) eC a4))))))))))))) (FY (qY yF) f0 (Fy (rb yF) (yB (ra yF) (Y (qZ yF) x5)) (Fy (rd yF) (yB (rc yF) fR) (F (yB (rh yF) (Y (rg yF) (d7q (qW zI) (Fy (rf yF) (Y (re yF) eG) a4)))) (Fy (ri yF) ee (Fy (rj yF) eg (Fy (rn yF) (Y (rm yF) (d7q (qX zI) (Fy (rl yF) (Y (rk yF) aI) a4))) a4)))))))) uT
abbrev uW:W i1:=u0 gL im pf 12 qJ gX (l8 gX oD rN (B 4093))
abbrev uX:W (ac×i1):=uW.flatMap (fun s=>u5 gX gL im 11 (true,s))
abbrev uY:ac×i1->ac:=W7 gX oD oE gL im 11
lemma vb:(uX.take 12).all uY=true:=by decide +kernel
lemma vc:(uX.drop 12).all uY=true:=by decide +kernel
lemma uZ:uX.all uY=true:=Br vb vc
lemma va:uW.all (C2 gX oD oE gL im 12)=true:=T2 gX oD oE gL im 9 uW (by decide +kernel) uZ
lemma fT:zB gX 4093 12 qJ:=c8 (rf yG) (Fy (rh yG) (Y (rg yG) fP) (Fa Q6 (F fa (Fa X8 (Fy (rk yG) (Y (rj yG) (d7q (qV zI) (FY (ri yG) r6 a4))) (Fy (rm yG) (Y (rl yG) eZ) (Fy (ro yG) (Y (rn yG) Q9) (Fy (rq yG) (Y (rp yG) eu) (Fy (rr yG) fR a4))))))))) va
lemma fU:zB gX 4093 12 [gE]:=d4 gK (re yG) (c8q (qU zI) (Fy (rd yG) (Y (rc yG) fw) a4)) (d4 gJ (rb yG) (c8q (rh zJ) (Fy (ra yG) (d7q (ri zJ) (Fy (qZ yG) (d7q (rj zJ) (Fy (rB yH) cM (Fy (qU yG) cP (Fy (qV yG) aK (Fy (qW yG) aJ (Fy (qX yG) aG (Fy (qY yG) Z5 (Fa cF a4)))))))) a4)) a4)) (d4 gH (rA yH) (c8q (rb zJ) (FY (rk yH) (d7q (rc zJ) (Fy (rj yH) aB a4)) (FY (rn yH) (d7q (rd zJ) (Fy (rm yH) (Y (rl yH) aC) a4)) (F (yB (ru yH) (d7q (re zJ) (Fy (rp yH) (Y (ro yH) t1) (Fy (rq yH) fI (Fa J8 (Fa J9 (Fy (rt yH) (Y (rr yH) fJ) (Fa fK (Fa ep (Fa K7 a4)))))))))) (Fy (rx yH) (d7q (rf zJ) (FY (rv yH) F5 a4)) (FY (rz yH) (d7q (rg zJ) (Fy (ry yH) aC a4)) a4)))))) (d4 gG (ri yH) (c8q (ra zJ) (FY (rh yH) fQ a4)) (d4 gF (rg yH) (c8q (qZ zJ) (Fy (rf yH) fS a4)) fT))))
lemma fV:uB iN 2382 6:=Y (re yH) F2
lemma fW:uB ja 2892 6:=Y (rd yH) F2
lemma fX:zB hW 974 11 []:=c8q (qW zJ) (FY (rc yH) (d7q (qX zJ) (FY (rt yI) aC (Fy (rv yI) (Y (ru yI) Z9) (Fy (ry yI) (yB (rx yI) fV) (Fy (rA yI) (yB (rz yI) fW) (F (yB (qU yH) (Y (rB yI) eo)) (F (yB (qW yH) (Y (qV yH) Y2)) (F (yB (qY yH) (Y (qX yH) ea)) (FY (rb yH) (d7q (qY zJ) (F (yB (ra yH) (Y (qZ yH) s8)) a4)) a4))))))))) a4)
lemma fY:uB jj 2894 7:=Y (rr yI) Q9
lemma fZ:uB lC 2892 7:=d7q (qV zJ) (F fW (Fy (rk yI) fV (Fy (rm yI) (Y (rl yI) p8) (Fy (ro yI) (Y (rn yI) p8) (Fy (rq yI) (Y (rp yI) p8) a4)))))
lemma ga:uB iP 2894 9:=d7q (qU zJ) (FY (rc yI) fJ (Fy (re yI) (Y (rd yI) fI) (FY (rf yI) eu (F fY (Fy (rg yI) fZ (Fy (rh yI) fV (Fy (rj yI) (Y (ri yI) q1) a4)))))))
lemma gb:zB hW 3022 11 [gI,gK]:=d4 gH (rb yI) (c8q (ri zK) (Fy (ra yI) (d7q (rj zK) (FY (ru yJ) ei (Fy (rx yJ) (Y (rv yJ) dU) (Fy (rz yJ) (Y (ry yJ) b6) (Fy (rA yJ) fv (FY (rB yJ) aP (Fy (qW yI) (yB (qV yI) (Y (qU yI) Y2)) (FY (qX yI) ek (Fy (qZ yI) (Y (qY yI) aO) a4))))))))) a4)) (d4 gG (rt yJ) (c8q (rh zK) (Fy (rr yJ) (Y (rq yJ) cU) a4)) (d4 gF (rp yJ) (c8q (rg zK) (Fy (ro yJ) (d7q vd (Fy (rb yJ) (Y (ra yJ) Z9) (FY (rc yJ) x8 (Fy (re yJ) (Y (rd yJ) x8) (Fy (rg yJ) (Y (rf yJ) x8) (F (yB (ri yJ) (Y (rh yJ) K2)) (FY (rj yJ) dz (F (yB (rl yJ) (Y (rk yJ) C5)) (Fy (rn yJ) (yB (rm yJ) eP) a4))))))))) a4)) (c8q ve (Fy (rr yK) ga (Fy (ru yK) (d7q (rf zK) (Fy (rt yK) Q7 a4)) (FY (rv yK) ga (Fy (ry yK) (Y (rx yK) r6) (Fy (rA yK) (Y (rz yK) t1) (Fy (qU yJ) (Y (rB yK) Q9) (Fy (qV yJ) fZ (Fy (qX yJ) (Y (qW yJ) Q9) (Fy (qY yJ) fY (FY (qZ yJ) Q9 a4)))))))))))))
lemma gc:c7 mR 7:=yC (rq yK) J7
lemma ge:c7 mS 6:=yC (rp yK) fz
lemma gf:c7 lv 6:=yC (ro yK) K0
lemma gg:c7 oQ 8:=d6 (d7q (re zK) (Fb gc (Fb ge (Fb (yC (rm yK) fz) (Fb gf (Fb (yC (rn yK) K0) a4))))))
lemma gh:c7 kI 5:=yC (rl yK) A9
lemma gi:c7 oW 5:=yC (rk yK) K3
lemma gj:c7 oR 5:=yC (rj yK) K3
lemma gk:c7 jL 8:=d6 (d7q (rd zK) (Fb ge (Fb K0 (Fb fB (Fb bX (Fb J3 (Fb (yC (rg yK) K3) (Fb gh (Fb gi (Fb gj (Fb bH (Fb (yC (rh yK) u7) (Fb (yC (ri yK) u7) a4)))))))))))))
lemma gl:c7 oj 6:=yC (rf yK) K0
lemma gm:c7 kC 5:=yC (re yK) m7
lemma gn:c7 ix 8:=d6 (d7q (rc zK) (Fb gf (Fb gl (Fb S4 (Fb gi (Fb K3 (Fb gh (Fb (yC (rd yK) m7) (Fb gm (Fb bH (Fb fd a4)))))))))))
lemma gp:c7 jh 8:=yC (rc yK) gn
lemma gq:c7 jv 8:=yC (rb yK) gk
lemma gr:zB hU 3791 10 qO:=d4 gJ (ra yK) (c8q (rb zK) (Fy (qZ yK) (Y (qY yK) s3) a4)) (d4 gI (qX yK) (c8q (ra zK) (Fy (qW yK) (Y (qV yK) Y6) a4)) (d4 gG (qU yK) (c8q (qZ zK) (Fy (rB yL) (Y (rA yL) Y6) a4)) (d4 gF (rz yL) (c8q (qY zK) (Fy (ry yL) eQ a4)) (d4 gC (rx yL) (c8q (qX zK) (Fy (rv yL) (Y (ru yL) ff) a4)) (c8q vf (Fa gg (Fa gk (Fa gp (Fa gn (Fa gq (Fa gc (Fa (yC (rr yL) bF) (Fa (yC (rt yL) K0) (Fa bF (Fa K0 a4)))))))))))))))
lemma gt:c7 hU 10:=jC (rq yL) (d4 gK (rp yL) (c8q (qW zK) (Fy (ro yL) s4 a4)) gr)
lemma gu:c7 mT 8:=d6 (d7q (qV zK) (Fb J7 (Fb ge (Fb (yC (rl yL) K0) (Fb (yC (rm yL) bW) (Fb fK (Fb ep (Fb bY (Fb (yC (rn yL) l6) a4)))))))))
lemma gv:c7 jM 6:=yC (rk yL) bF
lemma gw:c7 iP 8:=yC (rj yL) cB
def vi:W H:=[⟨63,0x1ffffffffffffff000000000000000007fffff,0x400080180010018000800c00200010006001800200000000000000042001002000900008c30c3,0x1ffffffffffffff0000000000000000073cf3c,0x400080180010018000800c002000100060018003ffffffffffffff04200100200090000f3cf3c,0x400080180010018000800c0020001000600180020000000000000004200100200090000800000,0x21000000800100000000000000000000004000000000000,0x0,0x21000000800100000000000000000000004000000000000,0x84210042008421084210842108421080210842108421⟩,⟨4032,0x1ffffffffffffffe000000000000000000000000007ffff800000,0x1800300200060060003001000c000000000000000000c003000400100002000004061863000104,0x1ffffffffffffffe000000000000000000000000001e79c800000,0x1800300200060060003001000dffffffffffffffe000c00300040010000200000401e79c800104,0x1800300200060060003001000c000000000000000000c003000400100002000004000000000104,0x4010042000400000010840100000000000040008400,0x0,0x4010042000400000010840100000000000040008400,0x21080200800108021084200002008421084210802100021⟩,⟨258048,0x7fffffffffe0000000000000000000000000000000000001ffff80000000000,0xe001c00c003801800000000000000e0018006001c003000c001800e00004003c38702080104200,0x7fffffffffe00000000000000000000000000000000000003c7880000000000,0xe001c00c00380187fffffffffe000e0018006001c003000c001800e000040023c7882080104200,0xe001c00c003801800000000000000e0018006001c003000c001800e00004002000002080104200,0x20080200000008420004200000008000000000000000000,0x0,0x20080200000008420004200000008000000000000000000,0x1004010842100001080010842100421084210842108421⟩,⟨16515072,0x7ffffff800000000000000000000000000000000000000000001ffe000000000000000,0xf001e00700000000003c00e007000f001e003800e003c007000e007000009e3c040800104008408,0x7ffffff8000000000000000000000000000000000000000000001c2000000000000000,0xf001e00707ffffff803c00e007000f001e003800e003c007000e0070000081c2040800104008408,0xf001e00700000000003c00e007000f001e003800e003c007000e007000008000040800104008408,0x80210002108020080000800108021000210000000021,0x0,0x80210002108020080000800108021000210000000021,0x21004000840000401004210042000400084000842108400⟩,⟨1056964608,0x3ffffff8000000000000000000000000000000000000000000000003ffe000000000000000000,0xf00000000003c00e003c007003800f000e001c007001c003800f0038003cf0040081004208210010,0x3ffffff800000000000000000000000000000000000000000000000030e000000000000000000,0xf003ffffff83c00e003c007003800f000e001c007001c003800f003800030e040081004208210010,0xf00000000003c00e003c007003800f000e001c007001c003800f0038000000040081004208210010,0x1084010840008401080000042000420080200842100000,0x0,0x1084010840008401080000042000420080200842100000,0x20000200002100020004210800108001004010000008421⟩,⟨67645734912,0xfffc00000000000000000000000000000000000000000000000000000fc000000000000000000000,0x3e007807c00f007c007803c01f000f001e007801e003c00f003c00f8100080102008410420820,0xfffc0000000000000000000000000000000000000000000000000000004000000000000000000000,0xffffe007807c00f007c007803c01f000f001e007801e003c00f003c0004100080102008410420820,0x3e007807c00f007c007803c01f000f001e007801e003c00f003c0000100080102008410420820,0x21004200842100021004210002000401084010842108421,0x0,0x21004200842100021004210002000401084010842108421,0x80010000008400080000840108020000200000000000⟩,⟨1090785345,0x3ffe000000000007ffe0000000000000000000000003f8001f800000,0x1104220890844112084448924000111112222488000244049011204900841020400388001c841041,0x3ffe000000000007ffe0000000000000000000000000700003000000,0x1104220890844112084448927ffe11111222248fffe2440490112049008410204000700003041041,0x11042208908441120844489240001111122224880002440490112049008410204000000000041041,0x21000200040008420000200000000000080000000008001,0x0,0x21000200040008420000200000000000080000000008001,0x84010802100001084010842108421004210842100420⟩,⟨2181570690,0x7ffc00000000000000000000000000003fff000000001fc00000000003f,0x220844112208822420889000049422202440490092048849212244000108204081c402082100003c,0x7ffc00000000000000000000000000003fff00000000038000000000003,0x2208441122088224208897ffc49422202440490092048849212247fff10820408038020821000003,0x22084411220882242088900004942220244049009204884921224400010820408000020821000000,0x20004210002108401000200840100421000000040000400,0x0,0x20004210002108401000200840100421000000040000400,0x1080000840000020084010002008000084210802108021⟩,⟨4363141380,0x7ff8000000000000000000000000000000000000000fffc000001fe000000000000000fc0,0x430886000100c40c10121050828404240888221044811904600008232010e810408141042000f00,0x7ff8000000000000000000000000000000000000000fffc000000f00000000000000000c0,0x4308867ff900c40c101210508284042408882210448119046fffc823200f08104081410420000c0,0x430886000100c40c101210508284042408882210448119046000082320000810408141042000000,0x1084010842000420080000040000000080210840100000,0x0,0x1084010842000420080000040000000080210840100000,0x20000200000108001004210802108421004000002008421⟩,⟨8726282760,0x1fff80000003fff0000000000000000000007e003f000,0x4841108244211089021202281140848489100002289122000044891444104102081020078003c000,0x1fff80000003fff000000000000000000000060003000,0x484110824421108902120228114084848911fffa2891223fff448914441041020810200060003000,0x48411082442110890212022811408484891000022891220000448914441041020810200000000000,0x80000840000021004010002108020004200000008420,0x0,0x80000840000021004010002108020004200000008420,0x21004210002108400080200840000401080010842100001⟩,⟨17452565520,0xfff800000000000000fffe0000001fffc0000000000000000fe00000f8007c0000,0x808201040842200004200440220108080001104441000022088812208820800c302040e000700000,0xfff800000000000000fffe0000001fffc00000000000000003c0000018000c0000,0x80820104084220fffc20044022010808ffff1044411fffe20888122088208003d0204018000c0000,0x80820104084220000420044022010808000110444100002208881220882080001020400000000000,0x84210002108000084000802008401000010000000001,0x0,0x84210002108000084000802008401000010000000001,0x21000000840000421000210040100020084200842108420⟩,⟨34905131040,0xfffffff8007fff0007fff8000001ffff0000000000000000000000000ffe01f01e00070000000000,0x10000001000000080020000000400100020000000000000004200100200010000082082,0xfffffff8007fff0007fff8000001ffff0000000000000000000000000fbc01e01c00060000000000,0xfffffff8017fff0017fff8008003ffff0004001000200000000000000fbc01e01c00060000082082,0x10000001000000080020000000400100020000000000000000000000000000000082082,0x21000000800100000000010000000000004000800000020,0x0,0x21000000800100000000010000000000004000800000020,0x84210042008421084200842108421080210042108401⟩]
lemma vj:vi=l8 68719476735 oF rO (B 4095):=by decide +kernel
abbrev vk:W i1:=[⟨0,Nat.sub iz (f7 vi),vi⟩]
abbrev vm:W (ac×i1):=vk.flatMap (fun s=>u5 68719476735 gO gW 13 (true,s))
abbrev vn:ac×i1->ac:=W7 68719476735 oF oG gO gW 13
lemma vp:(vm.take 3).all vn=true:=by decide +kernel
lemma vq:cK vm vn 3 2=true:=by decide +kernel
lemma vr:cK vm vn 5 3=true:=by decide +kernel
lemma vs:cK vm vn 8 2=true:=by decide +kernel
lemma vt:cK vm vn 10 9=true:=by decide +kernel
lemma vu:cK vm vn 19 3=true:=by decide +kernel
lemma vv:cK vm vn 22 4=true:=by decide +kernel
lemma vw:cK vm vn 26 3=true:=by decide +kernel
lemma vx:cK vm vn 29 3=true:=by decide +kernel
lemma vy:cK vm vn 32 7=true:=by decide +kernel
lemma vz:cK vm vn 39 3=true:=by decide +kernel
lemma vD:cK vm vn 42 1=true:=by decide +kernel
lemma vE:cK vm vn 43 4=true:=by decide +kernel
lemma vF:cK vm vn 47 1=true:=by decide +kernel
lemma vG:cK vm vn 48 1=true:=by decide +kernel
lemma vH:(vm.drop 49).all vn=true:=by decide +kernel
lemma vo:vm.all vn=true:=Br vp (w3 vq (w3 vr (w3 vs (w3 vt (w3 vu (w3 vv (w3 vw (w3 vx (w3 vy (w3 vz (w3 vD (w3 vE (w3 vF (w3 vG vH))))))))))))))
lemma vl:vk.all (C2 68719476735 oF oG gO gW 14)=true:=T2 68719476735 oF oG gO gW 11 vk (by decide +kernel) vo
lemma gx:zB 68719476735 4095 14 (B 4095):=Qs vj (ro yM) (Fa Q5 (Fa X8 (Fa aX (Fa aY (Fa gt (Fa (d6 (d7q vh (Fb gt (Fb (d6 (d7q (qZ zL) (Fb gg (Fb gu a4)))) (Fb (d6 (d7q (ra zL) (Fb gu (Fb gk a4)))) (Fb (d6 (d7q (rb zL) (Fb gn (Fb (d6 (d7q (rc zL) (Fb gf (Fb (yC (rp yM) bF) a4)))) (Fb fk (Fb gv (Fb bK (Fb gl (Fb ep a4))))))))) (Fb (d6 (d7q (rd zL) (Fb gq (Fb (d6 (d7q (re zL) (Fb (yC (rq yM) cY) (Fb (yC (rr yM) A9) (Fb (yC (rt yM) (d6 (d7q (rf zL) (Fb l6 a4)))) (Fb (yC (ru yM) l6) a4)))))) (Fb (d6 (d7q (rg zL) (Fb (yC (rv yM) cY) (Fb cZ (Fb (yC (rx yM) A9) a4))))) (Fb (yC (ry yM) fz) (Fb gl (Fb J6 (Fb fK a4))))))))) (Fb (d6 (d7q (rh zL) (Fb gw (Fb gp a4)))) (Fb J7 (Fb (yC (rz yM) (d6 (d7q (ri zL) (Fb dg (Fb cZ a4))))) (Fb fC (Fb fj a4)))))))))))) (Fa gc (Fa gn (Fa (yC (rA yM) gn) (Fa (yC (rB yM) gn) (Fa fy (Fa gq (Fa (yC (qX yL) (d6 (d7q (rj zL) (Fb dt (Fb R0 (Fb (yC (qU yL) bW) (Fb fs (Fb fE (Fb bW (Fb (yC (qV yL) cY) (Fb (yC (qW yL) K0) a4))))))))))) (Fa eU (Fa gw (Fa dv (Fa eV (Fa cB (Fa (yC (qY yL) du) (Fa fh (Fa (d6 (d7q vg (Fb bG (Fb gv (Fb (yC (qZ yL) bK) (Fb (yC (ra yL) bK) (Fb K4 (Fb J4 (Fb (yC (rb yL) fF) (Fb (yC (rc yL) (d6 (d7q (qU zK) (Fb bI a4)))) a4)))))))))) (Fa (yC (rd yL) gk) (Fa du (Fa (yC (re yL) gn) (Fa gu (Fa (yC (rf yL) A9) (Fa (yC (rg yL) A9) (Fa (yC (rh yL) A9) (Fa R3 (Fa fM (Fa gj (Fa bH (Fa (yC (ri yL) m7) (Fa Q1 (Fa fN (Fa o2 (Fa gm (Fa eF a4)))))))))))))))))))))))))))))))))))))) vl
lemma vI:zB b8 2015 14 (B 2015):=g6 (M_sub:=jo) g5 g7 (rm yM) (Y (rn yM) p7)
lemma vJ:zB b8 2031 14 (B 2031):=g6 (M_sub:=kf) g5 g7 (rk yM) (Y (rl yM) p7)
lemma vK:zB b8 2039 14 (B 2039):=g6 (M_sub:=jh) g5 g7 (ri yM) (Y (rj yM) p7)
lemma vL:zB b8 2043 14 (B 2043):=g6 (M_sub:=kd) g5 g7 (rg yM) (yB (rh yM) x7)
lemma vM:zB b8 2045 14 (B 2045):=g6 (M_sub:=kd) g5 g7 (re yM) (yB (rf yM) x7)
lemma vN:zB b8 2046 14 (B 2046):=g6 (M_sub:=kd) g5 g7 (rc yM) (yB (rd yM) x7)
lemma vO:zB b8 2047 14 (B 2047):=g6 (M_sub:=kd) g5 g7 (ra yM) (yB (rb yM) x7)
lemma vQ:zB b8 3039 14 (B 3039):=g6 (M_sub:=oq) g5 g7 (qY yM) (yB (qZ yM) F0)
lemma vR:zB b8 3055 14 (B 3055):=g6 (M_sub:=ph) g5 g7 (qW yM) (Y (qX yM) F0)
lemma vS:zB b8 3063 14 (B 3063):=g6 (M_sub:=ix) g5 g7 (qU yM) (Y (qV yM) p7)
lemma vT:zB b8 3067 14 (B 3067):=g6 (M_sub:=nE) g5 g7 (rA yN) (yB (rB yN) Y8)
lemma vU:zB b8 3069 14 (B 3069):=g6 (M_sub:=ix) g5 g7 (rx yN) (yB (rz yN) (Y (ry yN) Z8))
lemma vV:zB b8 3070 14 (B 3070):=g6 (M_sub:=ix) g5 g7 (ru yN) (Y (rv yN) Z8)
lemma vW:zB b8 3071 14 (B 3071):=g6 (M_sub:=gZ) g5 g7 (rt yN) bO
lemma vX:zB b8 3551 14 (B 3551):=g6 (M_sub:=gN) g5 g7 (rr yN) cE
lemma vY:zB b8 3567 14 (B 3567):=g6 (M_sub:=gS) g5 g7 (rp yN) (yB (rq yN) cI)
lemma vZ:zB b8 3575 14 (B 3575):=g6 (M_sub:=nL) g5 g7 (rn yN) (Y (ro yN) cE)
lemma wc:zB b8 3579 14 (B 3579):=g6 (M_sub:=gP) g5 g7 (rm yN) cJ
lemma wd:zB b8 3581 14 (B 3581):=g6 (M_sub:=jh) g5 g7 (rA yO) (Y (rl yN) (d7q (qU zL) (Fy (rB yO) cM (Fy (qV yN) (d7q (qV zL) (FY (qU yN) Z1 a4)) (Fy (qX yN) (Y (qW yN) aK) (Fy (qZ yN) (d7q (qW zL) (FY (qY yN) Z1 a4)) (FY (rb yN) (d7q (qX zL) (Fy (ra yN) aH a4)) (Fy (rd yN) (yB (rc yN) Y1) (Fy (re yN) cN (Fy (rh yN) (Y (rg yN) (d7q (qY zL) (FY (rf yN) b3 a4))) (Fy (rk yN) (yB (rj yN) (Y (ri yN) cO)) a4)))))))))))
lemma we:zB b8 3582 14 (B 3582):=g6 (M_sub:=788532207) g5 g7 (ry yO) (Y (rz yO) cS)
lemma wf:zB b8 3583 14 (B 3583):=g6 (M_sub:=gP) g5 g7 (rx yO) di
lemma wg:zB b8 3807 14 (B 3807):=g6 (M_sub:=gN) g5 g7 (rv yO) dw
lemma wh:zB b8 3823 14 (B 3823):=g6 (M_sub:=788532207) g5 g7 (rt yO) (Y (ru yO) aQ)
lemma wi:zB b8 3831 14 (B 3831):=g6 (M_sub:=nL) g5 g7 (rq yO) (Y (rr yO) dw)
lemma wj:zB b8 3835 14 (B 3835):=g6 (M_sub:=il) g5 g7 (ro yO) (Y (rp yO) aD)
lemma wk:zB b8 3837 14 (B 3837):=g6 (M_sub:=kD) g5 g7 (qX yO) (Y (rn yO) (d7q wl (Fy (qY yO) dx (Fy (ra yO) (Y (qZ yO) F7) (Fy (rc yO) (yB (rb yO) dy) (FY (rd yO) ds (Fy (rg yO) (yB (rf yO) (Y (re yO) aV)) (Fy (rh yO) dz (Fy (rk yO) (yB (rj yO) (Y (ri yO) C5)) (Fy (rm yO) (yB (rl yO) dB) a4))))))))))
lemma wm:zB b8 3838 14 (B 3838):=g6 (M_sub:=kd) g5 g7 (rd yP) (Y (qW yO) (d7q wn (FY (rf yP) (d7q (qY zM) (Fy (re yP) dC a4)) (FY (ro yP) (d7q (qZ zM) (Fy (ri yP) (d7q (ra zM) (Fy (rh yP) (Y (rg yP) b6) a4)) (FY (rk yP) (d7q (rb zM) (Fy (rj yP) b6 a4)) (Fy (rl yP) (d7q (rc zM) (F dD a4)) (FY (rm yP) b6 (Fy (rn yP) dE a4)))))) (FY (rp yP) dF (Fy (rr yP) (Y (rq yP) j3) (FY (qU yO) (d7q (rd zM) (Fy (rv yP) (d7q (re zM) (Fy (ru yP) (Y (rt yP) j2) a4)) (FY (rx yP) dG (Fy (ry yP) dE (FY (rz yP) j2 (Fy (rB yP) (Y (rA yP) c5) a4)))))) (Fy (qV yO) dD a4))))))))
lemma wo:zB b8 3839 14 (B 3839):=g6 (M_sub:=gZ) g5 g7 (rb yP) (Y (rc yP) bO)
lemma wp:zB b8 3935 14 (B 3935):=g6 (M_sub:=gN) g5 g7 (ra yP) dH
lemma wq:zB b8 3951 14 (B 3951):=g6 (M_sub:=gS) g5 g7 (qY yP) (Y (qZ yP) cI)
lemma wr:zB b8 3959 14 (B 3959):=g6 (M_sub:=nL) g5 g7 (qW yP) (Y (qX yP) cE)
lemma wt:zB b8 3963 14 (B 3963):=g6 (M_sub:=lB) g5 g7 (qV yP) dI
lemma wu:zB b8 3965 14 (B 3965):=g6 (M_sub:=gP) g5 g7 (rB yQ) (Y (qU yP) Y8)
lemma wv:zB b8 3966 14 (B 3966):=g6 (M_sub:=lB) g5 g7 (rz yQ) (Y (rA yQ) cS)
lemma ww:zB b8 3967 14 (B 3967):=g6 (M_sub:=gP) g5 g7 (rx yQ) (Y (ry yQ) di)
lemma wx:zB b8 3999 14 (B 3999):=g6 (M_sub:=js) g5 g7 (rv yQ) dT
lemma wy:zB b8 4015 14 (B 4015):=g6 (M_sub:=lh) g5 g7 (rt yQ) (Y (ru yQ) cI)
lemma wz:zB b8 4023 14 (B 4023):=g6 (M_sub:=hW) g5 g7 (rq yQ) (Y (rr yQ) dS)
lemma wA:zB b8 4027 14 (B 4027):=g6 (M_sub:=ix) g5 g7 (rh yQ) (Y (rp yQ) (d7q (qX zM) (Fy (rj yQ) (Y (ri yQ) cQ) (Fy (rl yQ) (Y (rk yQ) Z1) (Fy (rn yQ) (Y (rm yQ) Z1) (Fy (ro yQ) dV a4))))))
lemma wB:zB b8 4029 14 (B 4029):=g6 (M_sub:=6125015) g5 g7 (rn yR) (Y (rg yQ) (d7q wC (Fy (rp yR) (Y (ro yR) cQ) (Fy (rr yR) (Y (rq yR) Z1) (FY (rt yR) dW (Fy (rv yR) (Y (ru yR) b6) (Fy (qV yQ) (yB (qU yQ) dX) (Fy (qW yQ) aL (Fy (qX yQ) aM (Fy (ra yQ) (yB (qZ yQ) (Y (qY yQ) K2)) (Fy (rc yQ) (d7q (qV zM) (FY (rb yQ) dY a4)) (Fy (rf yQ) (Y (re yQ) (d7q (qW zM) (Fy (rd yQ) b3 a4))) a4))))))))))))
lemma wD:zB b8 4030 14 (B 4030):=g6 (M_sub:=1039404925) g5 g7 (rl yR) (Y (rm yR) F0)
lemma wE:zB b8 4031 14 (B 4031):=g6 (M_sub:=ia) g5 g7 (rk yR) (j4 eS)
lemma wF:zB b8 4063 14 (B 4063):=g6 (M_sub:=gN) g5 g7 (rj yR) fo
lemma wG:zB b8 4079 14 (B 4079):=g6 (M_sub:=gP) g5 g7 (rg yR) (yB (ri yR) (j4 (d4 gI (rh yR) (k8 [] cT) fu)))
lemma wH:zB b8 4087 14 (B 4087):=g6 (M_sub:=nL) g5 g7 (re yR) (Y (rf yR) fo)
lemma wI:zB b8 4091 14 (B 4091):=g6 (M_sub:=ig) g5 g7 (rd yR) (j4 fH)
lemma wJ:zB b8 4093 14 (B 4093):=g6 (M_sub:=gX) g5 g7 (qZ yR) (j4 (d4 gE (rc yR) (k8 [] (yB (rb yR) (Y (ra yR) fo))) fU))
lemma wK:zB b8 4094 14 (B 4094):=g6 (M_sub:=hW) g5 g7 (qU yR) (yB (qY yR) (j4 (d4 gK (qX yR) fX (d4 gI (qW yR) (c8q (qU zM) (Fy (qV yR) cV a4)) gb))))
lemma wL:zB b8 4095 14 (B 4095):=gx
abbrev Um:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
lemma Uq:c9 b8 h8 33743028641 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 []=true:=by decide +kernel
lemma Tm:(u0 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 [] b8 (l8 b8 h8 [] a3)).all (fun s=>Um.any (fun m=>s.ws.map H.tt==B m))=true:=by decide +kernel
lemma Tq:c7 b8 14:=To Uq g5 Tm (F vI (F vJ (F vK (F vL (F vM (F vN (F vO (F vQ (F vR (F vS (F vT (F vU (F vV (F vW (F vX (F vY (F vZ (F wc (F wd (F we (F wf (F wg (F wh (F wi (F wj (F wk (F wm (F wo (F wp (F wq (F wr (F wt (F wu (F wv (F ww (F wx (F wy (F wz (F wA (F wB (F wD (F wE (F wF (F wG (F wH (F wI (F wJ (F wK (F wL a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev O9:List (Nat×Nat):=[(16,14),(15,17),(14,10),(17,9),(16,8),(15,11),(13,7),(12,6),(8,4),(11,3),(10,2),(9,5),(7,1),(6,0),(17,28),(16,27),(15,26),(14,29),(13,25),(12,24),(11,22),(10,21),(9,20),(8,23),(7,19),(6,18),(5,34),(4,33),(3,32),(2,35),(1,31),(0,30)]
abbrev z4:Nat:=8420641028
lemma Cz:z4≠0∧z4≠b8:=by decide +kernel
lemma Sr:x3 (Dt.map (fun p=>(z4:ℕ).testBit (6*p.1.val+p.2.val)))=z4:=by decide +kernel
lemma Ty:m2 O9 b8=b8:=by decide +kernel
lemma Tl:m2 O9 z4=h8&&&b8:=by decide +kernel
lemma Tk:(F8 b8).image (m2 O9)=F8 b8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,W8 g) (hN:PEqualNP.NotBracket.notCount C≤1) (hs:C.size≤14) (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(8420641028:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j6 b8 (F8 b8) (g4 y7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ur i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g4 y7 i=0
      . exact Or.inl hx0
      . by_cases hx1:g4 y7 i=b8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tu Dv (Nat.le_of_not_lt h))
 have hfin:g4 (I5 C.gates y7) C.output=z4:=by
  rw [← Sr,g4,Ua,List.map_map];congr 1;unfold y7;rw [List.map_map];apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H5 (nu2:=1) (Ub z4 C.gates hF Cz.1 Cz.2 12 y7 (F8 b8) Dv Vh hinv C.output hfin) hs (by rw [Qr];exact hN)
 have moved:=Cc O9 b8 z4 14 1 (F8 b8) hb
 rw [Ty,Tl,Tk] at moved;exact Tq moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Wb (C:Circuit) (hf:FanInTwo C) (_:NestedCover.ReadsBack 12 C) (hn:PEqualNP.NotBracket.notCount C≤1) (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6)=>(8420641028:ℕ).testBit (6*u.val+v.val)) C):15≤C.size:=by
 by_contra h;exact PEqualNP.Outside.V_meta_124866__k15_aux.refute_core C (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def X0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,8]⟩,⟨.or,[4,11]⟩,⟨.or,[5,9]⟩,⟨.or,[2,7]⟩,⟨.or,[6,15]⟩,⟨.or,[14,15]⟩,⟨.or,[0,17]⟩,⟨.or,[1,18]⟩,⟨.or,[10,19]⟩,⟨.not,[18]⟩,⟨.and,[13,21]⟩,⟨.and,[16,14]⟩,⟨.and,[20,12]⟩,⟨.or,[22,23]⟩,⟨.or,[25,24]⟩],26⟩
theorem Vz:PEqualNP.MetaComplexity.FanInTwo X0:=by
 intro g hg;simp only [X0,List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124866__k15_aux
open PEqualNP.Outside.V_meta_124866__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124866__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8420641028 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8420641028 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨X0, Vz, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Wb C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
