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
namespace PEqualNP.Outside.V_meta_125030__k15_aux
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
def h8:ℕ:=10075489791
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
abbrev dg:=[(48330365760,10),(766958400,10)]
abbrev dh:=[(27262977600,8)]
abbrev di:=[(7518056455,9)]
abbrev dj:=[(749734700,9)]
abbrev dk:=[(749734656,8)]
abbrev dl:=[(698616384,8)]
abbrev dm:=B 4093
abbrev dn:=B 4094
abbrev dp:=B 4031
abbrev dq:=B 4079
abbrev dr:=B 4030
abbrev ds:=B 4087
abbrev dt:=B 3839
abbrev du:=B 3823
abbrev dv:=B 3055
abbrev dw:=B 2047
abbrev dx:=B 4091
abbrev dy:=B 3583
abbrev dz:=B 4015
abbrev ea:=B 4063
abbrev eb:=B 3071
abbrev ec:=B 2031
abbrev ed:=B 3966
abbrev ee:=B 3967
abbrev ef:=B 4029
abbrev eg:=B 4023
abbrev eh:=B 3838
abbrev ei:=B 3837
abbrev ej:=B 3567
abbrev ek:=B 3070
abbrev el:=B 2045
abbrev em:=B 3999
abbrev en:=B 3835
abbrev eo:=B 2015
abbrev ep:=B 3582
abbrev er:=B 2046
abbrev es:=B 3069
abbrev et:=B 3951
abbrev eu:=B 4027
abbrev ev:=B 3807
abbrev ew:=B 3831
abbrev ex:=B 3581
abbrev ey:=B 3965
abbrev ez:=B 3575
abbrev fa:=B 3963
abbrev fb:=B 3935
abbrev fc:=B 3063
abbrev fd:=B 3579
abbrev fe:=B 3551
abbrev ff:=B 2043
abbrev fg:=34905131040
abbrev fh:=8726282760
abbrev fj:=4363141380
abbrev fk:=0x7ffffffffffffffffffffffff
abbrev fl:=17452565520
abbrev fm:=1090785345
abbrev fo:=50478382016
abbrev fp:=0xfffffffffffffffffffffffff
abbrev fq:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fr:=0x7fffffffffffffff
abbrev fs:=1056964608
abbrev ft:=2181570690
abbrev fu:=67645734912
abbrev fv:=0xffffffffffffffff
abbrev fw:=784001920
abbrev fx:=16515072
abbrev fy:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fz:=766958400
abbrev ga:=16110121920
abbrev gb:=0x7ffffffff
abbrev gc:=0xfffffffffffffff
abbrev gf:=49085156160
abbrev gg:=0x421084210
abbrev gh:=66537905984
abbrev gi:=66521915200
abbrev gj:=920350080
abbrev gk:=0x401431c62c934c44f7d27938148d58968577987d981a85b89c8dd7de8e1
abbrev gl:=1039654720
abbrev gm:=0x21084210
abbrev gn:=0x1084210
abbrev gp:=55629843648
abbrev gq:=49085340480
abbrev gr:=62174531136
abbrev gu:=57811623232
abbrev gv:=0x108421084210
abbrev gw:=698616425
abbrev gx:=0xc00c10c21431448467877c88c980a88b54c48d4ce5cf5105918d28537948957d68178188998da7db85c79d7de81f8a08a18e2
abbrev gy:=27262977600
abbrev gz:=0x210842108421084210842108421084210842108421084210
abbrev ia:=46892497643
abbrev ib:=10918464
abbrev ic:=0x1084210842108421084210842108421084210
abbrev ie:=698616384
abbrev ig:=0x800811431442062072c92ca50c48d4ce5cf5505918127937d48d58568977987d981a85b89c8dd81e81f8e18e2
abbrev ii:=0xc17868478087c988a8cb48c54d50e4cf5905d17987d981a85b89c8dd85f
abbrev ij:=2929355
abbrev ik:=258048
abbrev il:=49085156205
abbrev im:=0xfffffffff
abbrev io:=0x8421084210
abbrev ip:=31625172800
abbrev iq:=971247168
abbrev ir:=0xffffffffffffff
abbrev it:=41886316992
abbrev iu:=16361779215
abbrev iv:=766958445
abbrev iw:=2396736
abbrev ix:=698781737
abbrev iy:=46182349504
abbrev iz:=14176748352
abbrev ja:=221565760
abbrev jb:=0x1011021432872882c948c58d4ce5cf5105516127136547556966d775b89f8a08e1
abbrev jc:=0x800c13863c730834940a44b50c54d48e4cf5905d16926d361465571675781e85f
abbrev jd:=0x3fffffffffffff
abbrev je:=2929344
abbrev jf:=0x8421084210842108421084210
abbrev jg:=647653760
abbrev jh:=624171520
abbrev ji:=218157888
abbrev jj:=66537902080
abbrev jk:=53448481856
abbrev jl:=48330365760
abbrev jm:=0xfffff
abbrev jn:=630610240
abbrev jo:=53448281152
abbrev jp:=14176801600
abbrev jq:=10385856
abbrev jr:=0x8010220628868c64d70e6cf6107515125948187d989a85b79c8dd
abbrev js:=54080
abbrev jt:=11451072
abbrev ju:=9320640
abbrev jv:=39278873088
abbrev jw:=22900985856
abbrev jx:=18538824768
abbrev jy:=10075489791
abbrev jz:=0x7001015824038842856468874c83497ca88b68c58d50e50f8104d16127136146957966577587d97da71b8dc89d8de81f8a1
abbrev kc:=0x18018130278348460520630738880950a68b80c78d3ce84f5506d18128537947d58566577988197da89b85c85d7de8a08e1
abbrev kd:=688036416
abbrev ke:=0x800c11421443863c744834930a40b50c54d5ce4cf4905916926d37546556167178188598da7db79c89d81e85f8e08e2
abbrev kf:=0x80020138368450578678780830960a48b8cc48d50e44f7505d17d27938147d56567978588d981a79b79c7dd89e85f
abbrev kg:=886050048
abbrev kh:=834931776
abbrev kk:=201376512
abbrev kl:=0x2108421084210
abbrev km:=40805612032
abbrev kn:=10119552
abbrev ko:=0x1400c10c21431444463c734830938a40b40c40d3ce44f7526d36546156967177187196da75b8de85f8608e18e2
abbrev kp:=0x1000c11024063c730834938a44b58c54d48e4cf5105d18928537947d58168d78987d979a85b81c8dd81e85f8a0
abbrev kq:=0x1000c11021431447066c760874964a68b58c54d48e5cf4d05118928537948d57d681765875971a71b85e81f8e2
abbrev kr:=0xc11021447868478887c98ca80b78c7cd8ce84f8108917928538147d58968d77987d989a85b8dc81d85f8e08e2
abbrev ks:=0xc00c11438467878088c988a7cb54c48d50e5cf5904d18d28538147d58967977987d981a85b89c8dd85e85f8e1
abbrev kt:=0x400c10c27c684778880988a8cb84c80d7ce78f8908d16526d361469571675781879985a7db89c8dd7de85f860
abbrev ku:=9672769984
abbrev kv:=0xffffffff
abbrev kx:=0x3c00c12428435446c538624780950a68b3cd78f4906117928538147d58566577987d981a89b85c85d89f8e1
abbrev ky:=0xffffffffffffffffffff0000000000000000000ffff
abbrev kz:=1863687
abbrev la:=238609280
abbrev lc:=0x1404463473883c940a30b8d27d3814855896797758
abbrev ld:=0x1401411421445c64874c854950a58b74c60d64e6cf6907115925d35945d671875971a75c8de8df8e08e2
abbrev lf:=0xc10c21431447868477c88c980a88b48c54d4ce5cf5105916126d36547556967177988d985a89b7dc81d
abbrev lg:=0x801011021033864073483093ca44b80c88d7ce78f8508d16927136546156d675789879985a7db81c8dd
abbrev lh:=0x401421031444c64875c858950a54b34c44e40f4507d27938d489581685765875a71b75c7de8a08e18e2
abbrev li:=0xc01413c644738830940a34b5525d36d875985e8df
abbrev lj:=44034165353
abbrev lk:=31625054016
abbrev ll:=13958696960
abbrev lm:=10074965312
abbrev ln:=3728256
abbrev lp:=0x1401421445c64c748854950a58b74c64d60e6cf6907115925d48d87d979a85b81c89d81e8a08e2
abbrev lq:=0x1001011021432862872882c958c48d4ce5cf5105518927937d48d58168577d881989a8db79c85d
abbrev lr:=749734700
abbrev lu:=704817792
abbrev lv:=238609294
abbrev lw:=142786880
abbrev lx:=0x801011033864073083493ca44b50c58d48e4cf5505d16927136146556d675771971b81e89f8a1
abbrev ly:=16912
abbrev lz:=0x84210
abbrev ma:=63366479552
abbrev mb:=56462940672
abbrev md:=46171077312
abbrev me:=39738149184
abbrev mf:=11998593728
abbrev mg:=11451115
abbrev mh:=10918505
abbrev mi:=0x1400c11421444463c730834938a40b40c44e7526d361465569671771875a8de85f8e08e2
abbrev mj:=0x1400811035c65074c858954a48b48c4cd50e54f5905d18d28137d489585679775869971b
abbrev ml:=0x10010228628888c7cd78e84f8108d18127d38948557968d77987d981a85b89c8dd89e8a0
abbrev mm:=0x1000c11027066c760864968a74b58c54d48e4cf5105d18928537947d58168d769871a85f
abbrev mo:=0xc01411425465c74c848958a50b48c50d5ce54f5904d15528588d97da79b89c81d81f8e0
abbrev mq:=0xc01411421443c644734830938a40b40d44e5525d35d45d66d875975a75c85e8df8e08e2
abbrev mr:=0x801011432062872c950c58d48e5cf4d05516927136147556566d769871975b81e89f8e1
abbrev ms:=852176000
abbrev mt:=852172800
abbrev mu:=851971200
abbrev mv:=698784320
abbrev mw:=238551950
abbrev mx:=0x8008120620738c38d51251369869981e81f
abbrev my:=0x42108421084210
abbrev mz:=37449
abbrev nd:=0x401031441c62892ca34c40f4507d27938148958d68577987d981a8db85c89d7de
abbrev nf:=738200320
abbrev ng:=63265546240
abbrev nh:=62159822400
abbrev ni:=58643986944
abbrev nj:=52099811840
abbrev nl:=486659904
abbrev nm:=44722028544
abbrev nn:=419432000
abbrev np:=30534649600
abbrev nq:=27262976000
abbrev nr:=238608398
abbrev nt:=9963904
abbrev nv:=9586944
abbrev nx:=3728270
abbrev ny:=0x1432c944f6126536947557166d78e1
abbrev nz:=0x1421444864c75c854950a58b44e4505945d67987d98da85b81c89d8a08e2
abbrev oa:=0x10110210328728828948c58d4ce50f5505d155359471971a71b89f8a08a1
abbrev ob:=0xc00c10c26c660764868970a74b3cc3cd3ce5525535546986d985e85f860
abbrev oc:=0x400c13463c738830940a44b3cc3cd6526d36946157167576d86d97de85f
abbrev od:=0x8020680c7cd78e84f8908d1512698
abbrev oe:=9664250304
abbrev og:=818085888
abbrev oh:=7635496967
abbrev oi:=7518056455
abbrev oj:=749734656
abbrev ol:=681576960
abbrev oo:=6445871616
abbrev oq:=642787328
abbrev os:=277562752
abbrev ot:=255652800
abbrev ou:=238608384
abbrev ov:=187433664
abbrev ow:=153354816
abbrev ox:=65431146240
abbrev oy:=62159588928
abbrev oz:=61083746304
abbrev pa:=56455338496
abbrev pb:=48318569280
abbrev pc:=46892321472
abbrev pd:=41886314496
abbrev pe:=39738298368
abbrev pf:=39738149221
abbrev pg:=39278877184
abbrev ph:=14180156224
abbrev pk:=14176748365
abbrev pl:=13958644544
abbrev pm:=11811205835
abbrev pn:=10066576704
abbrev po:=3461952
abbrev pp:=715825152
abbrev pt:=637692288
abbrev pu:=556009984
abbrev pv:=9806463296
abbrev pw:=9806283072
abbrev px:=5368729920
abbrev py:=0x318c56b7ad6f7adef7bdef4a5ef7b5294a5695ad6b5b5ad6
abbrev qa:=0x1431442c92ca44f4506126536947556d671771b75c8e18e2
abbrev qb:=0x8020680c7cd78e84f8908d15127987d981a85b89c8dd81e
abbrev qc:=0x21080200040108000004010802008421084010842108421
abbrev qd:=0x21080000002100020004000002100000000000040100020
abbrev qe:=0x20080010800008020004210040000000000000800008400
abbrev qf:=0x20004210802008420000010040008420080000002008021
abbrev qg:=0x20004000840100401084200800108001004010042000421
abbrev qh:=0x20000010000000021080210042000000080210800008400
abbrev qi:=0x1080200002108401004000002100020000200040100000
abbrev qj:=0x1080000040000000000200000100400004000800000000
abbrev qk:=0x1004000040000001000200040100000000010002000000
abbrev ql:=0x1000010002000020080000840008001000000000108000
abbrev qm:=65446871040
abbrev qn:=61083749888
abbrev qo:=61083746360
abbrev qp:=60144225792
abbrev qq:=57811406197
abbrev qr:=57811402752
abbrev qs:=45108341376
abbrev qt:=44722031168
abbrev qu:=44722028585
abbrev qv:=37094439424
abbrev qw:=36509596160
abbrev qx:=32723558430
abbrev qy:=27924209664
abbrev qz:=22900985877
abbrev ra:=20724842515
abbrev rb:=15036112910
abbrev rc:=12884951808
abbrev rd:=11814088715
abbrev re:=10074719296
abbrev rf:=10066330944
abbrev rg:=0x842108421084210
abbrev rh:=0x4000800000400080000000000421080000000000021
abbrev ri:=956538432
abbrev rj:=903306560
abbrev rk:=889412928
abbrev rl:=822287424
abbrev rm:=698613801
abbrev rn:=688036457
abbrev ro:=640690688
abbrev rp:=628365824
abbrev rq:=562300992
abbrev rr:=469763840
abbrev rt:=411288896
abbrev ru:=238551936
abbrev rv:=143311232
abbrev rx:=0x210002100401080000802008000004200000000401
abbrev ry:=0x401431c62c934c44f7d27938148d589685765875b
abbrev rz:=9798058219
abbrev sc:=8788032
abbrev sd:=7516221447
abbrev se:=3222012096
abbrev sf:=0x15b46318ca54bdef7bdef6b56f7bd6d39da96
abbrev sg:=798723
abbrev sh:=63265549952
abbrev si:=63250345600
abbrev sj:=57811619893
abbrev sk:=56460843008
abbrev sl:=54278752256
abbrev sn:=53435436145
abbrev so:=49404373888
abbrev sp:=49073359725
abbrev sq:=48330181440
abbrev sr:=46182346752
abbrev ss:=46182173376
abbrev su:=45108338688
abbrev sv:=44034165312
abbrev sw:=40359057728
abbrev sx:=37590141120
abbrev sy:=37590138880
abbrev s2:=26843649600
abbrev s3:=21558727168
abbrev s4:=16110120975
abbrev s5:=12516288
abbrev s6:=11184768
abbrev s7:=10066445632
abbrev s8:=0x138463294a52
abbrev s9:=0x10228840e59471a8a0
abbrev ta:=852172850
abbrev tb:=834928640
abbrev tc:=681738240
abbrev td:=613419264
abbrev te:=553785408
abbrev tf:=142786925
abbrev tg:=0x3ffff
abbrev th:=0x401c634c4d26587de
abbrev ti:=9806283117
abbrev tj:=9798467599
abbrev tk:=6563311616
abbrev tm:=1351091392
abbrev tn:=1350780224
abbrev tp:=8652897
abbrev tq:=13315200
abbrev tr:=11537152
abbrev ts:=10117120
abbrev tu:=0x1037867c780888984a8cb40f59571b
abbrev tv:=0xc06c664768860970a74b3cc55285e
abbrev tw:=0x8120748c50d4ce54f5905d169981f
abbrev tx:=0x8020668c64d60e6cf71075151281e
abbrev ty:=954207744
abbrev tz:=869216307
abbrev ua:=869010624
abbrev ub:=834931825
abbrev uc:=749731884
abbrev ud:=715827840
abbrev ue:=698784361
abbrev uf:=698781696
abbrev ug:=620910912
abbrev uh:=560204288
abbrev ui:=411042880
abbrev uj:=374957440
abbrev uk:=374956032
abbrev ul:=306709632
abbrev um:=255651855
abbrev uo:=255651840
abbrev uq:=234939278
abbrev ur:=204473088
abbrev ut:=153920
abbrev uu:=66537652224
abbrev uv:=66521665344
abbrev uw:=62174531193
abbrev ux:=62159588985
abbrev uy:=61069069880
abbrev uz:=57811406144
abbrev uN:=56462938112
abbrev uO:=56460838912
abbrev uQ:=54263816192
abbrev uR:=53448278065
abbrev uS:=53435633664
abbrev uT:=52626197617
abbrev uU:=52097718272
abbrev uV:=49085153325
abbrev uW:=46182349547
abbrev uX:=46182346795
abbrev uY:=44722199145
abbrev uZ:=39728601408
abbrev va:=38168312000
abbrev vb:=37590284480
abbrev vc:=33814216704
abbrev vd:=32715694110
abbrev ve:=31632656192
abbrev vf:=28998219456
abbrev vg:=28360310784
abbrev vh:=28353496704
abbrev vi:=27269531200
abbrev vj:=25087967232
abbrev vk:=22906490901
abbrev vl:=20406075392
abbrev vm:=19634061312
abbrev vn:=18253681728
abbrev vo:=16357847055
abbrev vp:=16106189775
abbrev vq:=15036056448
abbrev vr:=15036055566
abbrev vs:=14176800781
abbrev vt:=13958697805
abbrev vu:=11814089408
abbrev vv:=11814088704
abbrev vw:=11814044363
abbrev vx:=10074963968
abbrev vy:=10066330688
abbrev vz:=9320675
abbrev vA:=9060736
abbrev vB:=2374144
abbrev vC:=2372096
abbrev vD:=0xad6b1b5ad6b5ad6b5ab5b4631
abbrev vE:=9672753344
abbrev vF:=9001730048
abbrev vG:=203840
abbrev vH:=1350763584
abbrev vI:=13048896
abbrev vJ:=12782592
abbrev vK:=0xffffffffffffffffffffffff
abbrev vL:=0x2d19dad6b46739d2918c652
abbrev vM:=0x21084210842108421084210
abbrev vN:=0x18b5ad69ce739ce739ced6
abbrev vO:=0x1084210842108421084210
abbrev vQ:=988524160
abbrev vR:=920128896
abbrev vS:=903303168
abbrev vT:=886050100
abbrev vU:=835132529
abbrev vV:=835129393
abbrev vW:=822287473
abbrev vX:=822086720
abbrev vY:=732871360
abbrev vZ:=732868651
abbrev wc:=647651328
abbrev wd:=638593024
abbrev we:=562298913
abbrev wf:=556014080
abbrev wg:=556011520
abbrev wh:=553783329
abbrev wi:=553654272
abbrev wj:=443025024
abbrev wk:=436209280
abbrev wl:=374956054
abbrev wm:=352407552
abbrev wn:=221564941
abbrev wo:=187432971
abbrev wp:=170434560
abbrev wq:=153354249
abbrev wr:=150995529
abbrev wt:=142770217
abbrev wu:=142606441
abbrev wv:=142606400
abbrev ww:=134791616
abbrev wx:=134791566
abbrev wy:=134267200
abbrev wz:=120861184
abbrev wA:=120860672
abbrev wB:=117469191
abbrev wC:=103817728
abbrev wD:=0x7ffffff
abbrev wE:=9853248
abbrev wF:=9177280
abbrev wG:=2928651
abbrev wH:=158080
abbrev wI:=0xffffffffffffffffffff
abbrev wJ:=0x5294a4e749d27394633
abbrev wK:=0x4210842108421084210
lemma g5:a3.all (fun x=>(Nat.land x b8==x)&&(x != 0)&&(x != b8))=true:=by decide +kernel
lemma g7:a3.Nodup:=by decide +kernel
abbrev Qj:List (ℕ×ℕ):=[]
abbrev Qk:List (ℕ×ℕ):=[]
abbrev Ql:=[(s6,6),(ju,6),(ib,6),(je,6)]
abbrev Pk:List (ℕ×ℕ):=[]
abbrev Pl:=[(ln,6)]
abbrev Ep:List (ℕ×ℕ):=[]
abbrev Gv:=[(mt,6),(mu,6),(og,5),(ul,5)]
abbrev Ky:=[(iz,6),(ji,6),(jw,6),(s2,6),(gy,6),(nl,7),(np,7),(jp,8),(jx,5)]
abbrev Ln:=[(iz,6),(ji,6),(jw,6),(s2,6),(gy,6),(nl,7),(np,7),(lk,8),(ll,5)]
abbrev Lo:=[(iz,6),(ji,6),(jw,6),(s2,6),(gy,6),(nl,7),(np,7)]
abbrev Ef:List (ℕ×ℕ):=[]
abbrev Pm:=[(ji,6),(po,5)]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Kz:=[(la,8),(ji,6),(je,6),(ov,6),(ja,7),(ov,7)]
abbrev La:=[(la,8),(ji,6),(je,6),(ov,6),(ja,7)]
abbrev Pn:List (ℕ×ℕ):=[]
abbrev Po:=[(je,6)]
abbrev Pp:=[(kn,6)]
abbrev Fi:List (ℕ×ℕ):=[]
abbrev Fj:=[(wG,6)]
abbrev Eq:List (ℕ×ℕ):=[]
abbrev Kv:=[(kn,6),(kg,6),(mt,6),(mu,6),(uk,6),(jg,7),(uj,8),(nt,5)]
abbrev Ll:=[(kn,6),(kg,6),(mt,6),(mu,6),(uk,6),(jg,7),(ms,8)]
abbrev Lm:=[(kn,6),(kg,6),(mt,6),(mu,6),(uk,6),(jg,7)]
abbrev Pq:=[(mt,6),(su,6),(vg,6),(qy,6),(pp,6),(oz,6),(61083975680,7),(54539264000,7)]
abbrev Ps:=[(37581109440,7)]
abbrev Pt:=[(49085153280,8),(me,7)]
abbrev Pu:List (ℕ×ℕ):=[]
abbrev Pw:List (ℕ×ℕ):=[]
abbrev Pv:=[(iz,6),(me,6),(pl,5),(ph,7),(nf,5)]
abbrev Px:=[(51552193536,5),(rq,5)]
abbrev Py:=[(iz,6),(ie,6),(sq,8)]
abbrev Pz:=[(qt,8)]
abbrev Qa:List (ℕ×ℕ):=[]
abbrev Qb:=[(11995710144,7)]
abbrev Qc:=[(ph,8)]
abbrev Qd:=[(me,6),(iz,6),(nm,6),(sv,6),(ph,7)]
abbrev Fm:List (ℕ×ℕ):=[]
abbrev Gb:List (ℕ×ℕ):=[]
abbrev Kr:=[(uf,5),(rm,6),(2396169,4),(wh,4),(we,4),(wq,4)]
abbrev Ks:=[(rm,6)]
abbrev Fo:=[(wo,6),(wG,6),(587345955,4),(ix,8)]
abbrev Lb:=[(lj,7),(pk,7),(gf,9),(sp,9),(qu,8),(pf,8)]
abbrev Lc:=[(lj,7),(pk,7),(gf,9)]
abbrev Eb:=[(jn,8)]
abbrev Ec:=[(ji,6),(ja,7),(nf,5),(tr,5),(jn,7),(nv,5),(kk,5)]
abbrev Ed:=[(kd,7),(ib,7)]
abbrev Ee:=[(ja,8)]
abbrev Eg:=[(ib,6),(jn,7),(ja,7),(kd,6),(uf,5)]
abbrev Eh:List (ℕ×ℕ):=[]
abbrev Ei:=dh
abbrev Ej:=[(13962105664,9)]
abbrev Ek:List (ℕ×ℕ):=[]
abbrev El:=dl
abbrev Em:=[(7518056896,9)]
abbrev En:=[(7518056448,8)]
abbrev Eo:=[(13958697792,8)]
abbrev Er:=[(px,5),(vu,8),(vv,6),(se,5)]
abbrev Es:=[(ib,7),(rq,5),(iw,5),(te,5),(ow,5),(kd,7)]
abbrev Et:=[(px,5),(se,5),(uZ,7),(sx,7),(pd,9)]
abbrev Eu:=[(js,5),(rc,5),(9663713856,5),(iz,7),(ji,7)]
abbrev Ev:=[(ib,7),(sq,8),(pe,7),(pb,9)]
abbrev Ew:=[(ty,7),(kh,7),(tb,5)]
abbrev Ex:=dl
abbrev Ey:=dl
abbrev Ez:=[(ty,7),(kh,7),(ol,5)]
abbrev Fa:=[(16110120960,9)]
abbrev Fb:=[(kn,8)]
abbrev Fc:=[(s6,6),(la,8),(ln,6),(td,5),(nt,5),(nv,5),(wH,5),(lu,7)]
abbrev Kt:=[(ju,7),(nt,5),(nv,5),(wH,5),(wF,5),(ut,5),(wE,7),(kn,8)]
abbrev Ku:=[(ju,7),(nt,5),(nv,5),(wH,5),(wF,5),(ut,5),(wE,7)]
abbrev Fd:=[(16106189760,9)]
abbrev Kk:=[(kn,6),(la,8),(ud,8),(jg,7),(ln,6),(s6,6),(wc,5),(ou,6),(pt,5),(ru,6),(lu,6),(tr,5),(kk,5),(nv,5),(nt,5)]
abbrev Kl:=[(kn,6),(la,8),(ud,8),(jg,7),(ln,6),(s6,6),(wc,5),(ou,6),(pt,5),(ru,6),(lu,6)]
abbrev Fe:=[(je,6),(lu,7),(ju,7),(wF,5),(mv,9),(ov,6)]
abbrev Ff:List (ℕ×ℕ):=[]
abbrev Fg:=[(jq,9),(ib,7),(iw,5),(s6,6),(58240,5)]
abbrev Ld:=[(jt,8),(ij,8),(mh,8)]
abbrev Le:=[(jt,8),(ij,7)]
abbrev Fh:=[(ss,8),(md,8),(988286592,8),(la,8),(ip,9),(46903767040,9),(nh,9),(gj,9),(ng,9),(65446874940,10),(gp,9),(so,10),(vf,10),(jl,10),(it,10),(mf,8),(53435633713,7),(ox,7),(nr,7),(29451093696,10),(fw,10),(ta,7),(ri,7),(27924104858,7),(qo,7),(uq,7),(lj,7),(fz,9),(oy,7),(pk,7),(55630049280,9),(mg,9),(mw,7),(gf,9),(uX,9),(rk,6),(jw,6),(lu,6)]
abbrev Fk:=[(rm,6)]
abbrev Fl:=[(kz,6),(wo,6),(nr,8)]
abbrev Fn:List (ℕ×ℕ):=[]
abbrev Fs:=[(rm,6),(wr,5),(tp,5)]
abbrev Lh:=[(pk,7),(uc,6),(qu,8),(lj,8),(pf,8),(gw,8),(lr,8),(uV,9),(sp,9),(gw,9)]
abbrev Li:=[(pk,7),(uc,6),(qu,8),(lj,8),(pf,8),(gw,8),(lr,8),(uV,9),(sp,9)]
abbrev Fp:=[(pf,8),(886046772,6),(22900899861,6),(39738146853,6),(vT,8),(uR,8),(sn,8),(uT,8),(ub,8)]
abbrev Lf:=[(la,8),(nx,7),(uq,7),(mw,7),(nr,7),(mw,8)]
abbrev Lg:=[(la,8),(nx,7),(uq,7),(mw,7),(nr,7)]
abbrev Fq:=[(sr,8),(ss,8),(vu,8),(jt,8),(sv,6),(ib,6),(md,8),(je,6),(vv,6),(vb,8),(44034333248,8),(qs,8)]
abbrev Fr:=[(vw,7),(pm,7),(44034333289,9),(11814089419,9),(45108341418,9),(37590284515,9),(mg,9),(46171077355,9),(46182173419,9),(uX,9),(iy,10)]
abbrev Ft:=di
abbrev Fu:=[(oh,10)]
abbrev Fv:=di
abbrev Fw:=di
abbrev Fx:List (ℕ×ℕ):=[]
abbrev Fy:=[(sd,6),(vs,6)]
abbrev Fz:=[(nr,8),(kz,6),(sd,6),(7518027783,6),(11998593035,8),(rd,8),(oi,8),(vs,6),(vo,8)]
abbrev Ga:=[(sn,8),(uT,8),(qu,8),(lj,8),(ub,8),(uy,8),(954207800,8),(qo,8)]
abbrev Gc:=[(tp,5),(2396169,4),(mz,5),(137313,5)]
abbrev Gd:=[(qz,9)]
abbrev Ge:=[(38168312035,10)]
abbrev Gf:=[(vG,5)]
abbrev Gg:=[(ji,7),(nn,5)]
abbrev Gh:=[(5058579,6),(ta,8),(vV,8),(306708498,5)]
abbrev Gi:=[(46892321515,10)]
abbrev Gj:=[(45097331370,9)]
abbrev Gk:=[(rn,9)]
abbrev Gl:=[(pm,7),(37581107235,6),(704817834,8),(44711283305,8),(37581109475,8)]
abbrev Gm:List (ℕ×ℕ):=[]
abbrev Gn:=[(nr,8),(wl,8),(vr,6),(374865942,6),(28360310810,8),(30541873180,6),(27924209690,8),(rb,8),(32723435550,9),(vd,7)]
abbrev Go:=dj
abbrev Gp:=dj
abbrev Gq:=dj
abbrev Gr:=[(gw,9)]
abbrev Gs:=[(uc,6),(lr,8),(ix,8),(gw,8),(rn,8),(mh,8),(9853285,7),(218157901,7)]
abbrev Gt:=[(wl,8),(qz,8),(55630049331,11),(il,11),(sj,11),(qq,11),(uW,11),(iu,11),(uw,11),(ia,11),(qx,11),(iv,11),(pf,8),(mw,8),(ra,8),(vT,8),(sd,6)]
abbrev Gu:List (ℕ×ℕ):=[]
abbrev Ko:=[(jo,9),(rq,5),(te,5),(sc,5),(vG,5),(vJ,5),(vI,7)]
abbrev Lj:=[(jo,8),(rq,5),(te,5),(sc,5),(vG,5),(vJ,5),(vI,7),(jx,5),(vn,5)]
abbrev Lk:=[(jo,8),(rq,5),(te,5),(sc,5),(vG,5),(vJ,5),(vI,7)]
abbrev Gw:=[(pb,9),(pd,9),(iy,10),(it,10),(ga,10),(pe,7),(uZ,7),(sq,8),(sr,8),(md,8),(jl,10),(ut,5),(37581107200,5),(44023582720,5),(10750528,5),(jq,8),(50478189504,10),(sy,5)]
abbrev Gx:=[(ul,5),(wk,5)]
abbrev Hm:=[(gy,8),(30534534912,7),(22900899840,5),(rr,5),(nn,5),(nq,5),(jx,5)]
abbrev Jw:=[(jq,10)]
abbrev Jx:=[(ow,5),(9814671936,5),(ov,7)]
abbrev Jy:=[(vb,8),(44034330624,8),(qs,9),(md,9),(ss,8)]
abbrev Jz:=[(iy,11)]
abbrev Ka:=[(s5,10),(iy,10),(it,10),(sr,8),(ib,6),(so,10),(ll,5),(ts,5),(pb,9),(ga,10)]
abbrev Gy:=[(vf,10),(jp,9),(jq,9),(fo,12)]
abbrev Gz:=[(mt,7),(oz,7),(qy,7),(pp,7),(vg,6),(su,6)]
abbrev Ha:=[(wp,5),(ty,7),(ms,9),(pp,7),(6923904,6)]
abbrev Hb:=[(ol,5),(ud,8),(28360312448,8),(vm,5),(wp,5),(oz,7),(mt,7),(qn,9),(ms,9),(62292471424,10),(63265312384,10),(ng,10),(vQ,10)]
abbrev Hc:=[(mz,5)]
abbrev Hd:=[(sn,8),(uy,8),(27262977625,8)]
abbrev He:=[(sj,11),(tz,10),(qx,11),(20406153235,9),(ra,9),(ux,10)]
abbrev Hf:=[(tp,5),(137313,5),(sg,4)]
abbrev Hg:=[(sd,6),(41610,5),(pm,8),(15032443790,8),(10737418890,5)]
abbrev Hh:=[(lr,9),(oh,10),(sj,11),(qq,11),(qx,11),(47256177452,9),(31625054045,10)]
abbrev Hi:=[(js,5)]
abbrev Hj:=[(jn,8),(kd,6),(oj,8),(ie,8),(749731840,5),(uf,5)]
abbrev Hk:=[(fz,11)]
abbrev Hl:=[(gl,12)]
abbrev Hn:=[(lk,10)]
abbrev Ho:=[(ve,11)]
abbrev Hp:=[(ji,7)]
abbrev Hq:=[(ul,5),(vX,4),(tb,5),(323747840,5),(mu,7)]
abbrev Hr:=[(gy,8),(44711283264,6),(nf,5),(ox,8),(iz,7),(755161920,9),(31625170944,8),(np,8),(nq,5),(kk,5)]
abbrev Hs:=[(gi,12)]
abbrev Ht:=[(vm,5)]
abbrev Hu:=[(ou,6)]
abbrev Hv:=[(32723435520,7)]
abbrev Hw:=[(rr,5),(jw,6),(iz,6),(ji,6),(jp,8),(lk,8),(kk,5)]
abbrev Hx:List (ℕ×ℕ):=[]
abbrev Hy:=[(ug,6)]
abbrev Hz:=[(jn,8),(40349358400,8)]
abbrev Ia:=[(ja,7),(kg,6),(jw,6),(rr,5),(nf,5),(oj,8),(qr,7),(qm,7),(uu,9),(ip,10),(sw,10),(kk,5)]
abbrev Ib:=[(me,7),(53448278016,8),(kg,7),(kh,7),(52357496832,5)]
abbrev Ic:=[(57811619840,11)]
abbrev Id:=[(jj,12)]
abbrev Kw:=[(nq,5),(tc,5),(nm,6),(jw,6),(qm,7),(qr,7),(og,5),(uu,9)]
abbrev Kx:=[(nq,5),(tc,5),(nm,6),(jw,6),(qm,7),(qr,7),(og,5)]
abbrev Ie:=[(qp,8)]
abbrev If:=dh
abbrev Ig:=dh
abbrev Ih:=[(qp,8)]
abbrev Ii:=[(jo,8),(nn,5),(ow,5),(sv,6),(oy,7),(26843547200,5)]
abbrev Ij:=[(kg,7),(td,5),(nt,5),(mu,6),(13110400,5)]
abbrev Ik:=[(vR,9)]
abbrev Il:=[(kn,8)]
abbrev Im:=[(tq,8)]
abbrev In:=[(tq,8)]
abbrev Io:=[(td,5),(nt,5),(nv,5),(wH,5),(uj,8),(mu,6),(208000,5)]
abbrev Ip:=[(nh,10)]
abbrev Iq:=[(pt,6)]
abbrev Ir:=[(oy,9)]
abbrev Is:=[(uv,10)]
abbrev It:=[(ip,10)]
abbrev Iu:=[(kd,7),(nn,5),(vG,5)]
abbrev Iv:=[(208000,5),(27917395584,7),(45097331328,7),(63250108032,8),(973319808,8)]
abbrev Iw:=[(57797729600,10)]
abbrev Ix:=[(nh,9),(nq,5),(jx,5),(jp,8),(rr,5),(nn,5),(iz,6)]
abbrev Iy:=[(54774205632,9)]
abbrev Iz:=[(20724843712,9)]
abbrev Kp:=[(sx,7),(sy,5),(kh,7),(se,5),(vl,5),(jx,5)]
abbrev Kq:=[(sx,7),(sy,5),(kh,6),(se,5),(vl,5),(jx,5)]
abbrev Ja:=[(fz,10)]
abbrev Jb:=[(ub,8),(tp,5),(137313,5),(vV,8),(wh,4),(13048945,8)]
abbrev Jc:=[(1023663936,10)]
abbrev Jd:=[(mv,9)]
abbrev Je:=dk
abbrev Jf:=[(tc,5),(ol,5),(ur,5),(kk,5),(ow,5),(kg,6),(kh,6),(fz,9),(kd,6)]
abbrev Jg:=[(jl,10),(qt,9)]
abbrev Jh:=dg
abbrev Ji:=dk
abbrev Jj:=dk
abbrev Jk:=[(749914880,9)]
abbrev Jl:=[(mv,9),(ji,7),(wE,7),(td,5),(nv,5),(ut,5),(js,5)]
abbrev Jm:=[(kk,5),(tr,5),(nf,5),(jn,7),(ja,7),(nv,5)]
abbrev Jn:=dg
abbrev Jo:=[(mv,9),(jl,10)]
abbrev Km:=[(gf,9),(fz,9),(nm,6),(jl,10),(kd,6),(ji,6),(jn,7),(jp,8),(ol,5),(ur,5),(kk,5)]
abbrev Kn:=[(gf,9),(fz,9),(nm,6),(jl,10),(kd,6),(ji,6),(jn,7)]
abbrev Jp:=[(jo,9),(rj,10)]
abbrev Jq:=[(tb,5),(og,5),(wm,4)]
abbrev Jr:=[(tb,5),(og,5),(kg,6),(vX,4),(wm,4),(vS,8),(rk,8),(rl,6)]
abbrev Js:=[(rj,10)]
abbrev Jt:=[(sw,10)]
abbrev Ju:=[(jx,5),(og,5),(jw,6),(kg,6),(kh,6),(jn,7),(rk,6),(uS,6)]
abbrev Jv:=[(kd,6),(jp,8),(kh,6),(nh,9),(gf,9),(kg,6),(qr,7),(og,5),(rr,5),(nn,5),(qm,7),(jw,6),(nm,6),(nq,5),(jx,5),(tc,5),(ol,5),(ur,5),(kk,5),(ow,5),(qn,8),(jj,10),(gr,10),(gi,11),(gl,11),(gq,11),(gu,11),(uS,6),(ox,7)]
abbrev Kb:=[(jg,9),(nf,5),(kk,5),(pt,6),(oj,8),(ou,6),(la,9)]
abbrev Kc:=[(it,11)]
abbrev Kd:=[(it,11)]
abbrev Ke:=[(jl,10),(iy,10),(md,8),(su,6),(pl,5),(ll,5),(pd,9),(49404185472,9),(ga,10)]
abbrev Kf:=[(jl,10),(it,10),(so,10),(nv,5),(me,6),(ln,6),(tr,5),(ts,5),(47244643072,5),(ll,5),(pl,5),(rc,5),(1863680,5),(7516221440,5),(px,5),(nt,5),(ga,10),(vq,6),(pe,6),(15036112896,6)]
abbrev Kg:=[(gw,9),(rn,9),(ix,8),(wr,5),(tp,5),(rm,6),(mh,9),(we,4),(wq,4)]
abbrev Kh:=[(ue,11)]
abbrev Ki:=[(oi,9),(vr,6),(wG,6),(rb,9),(rd,9)]
abbrev Kj:=[(pp,6),(jg,9),(704645760,5),(ou,7),(lu,7),(783813504,9),(170394240,5)]
lemma a9:(((((((((((V (X 0x1421444864c75c854950a58b44e4505945d675a75c8e08e2) s6 ln a3 a3)&&(V (X 0x801411421431445065c74c848954a58b4cc58d5ce50f4905515d255359469875975a75b75c81e8df8e08e18e2) ju ln a3 a3))&&((V (X mq) ib je a3 a3)&&(V (X ii) sr jt a3 a3)))&&((V (X 0x1804811826037843051c64c74886497ca34b64c54d60e6cf8506d15525d36547558d66d77586da81c7de8df8e08e1) ud jt a3 a3)&&(V (X ks) ss jt a3 a3)))&&((V (X gk) md jt a3 a3)&&(V (X 0x4801814827833046054c64c87c934a64b54c7cd78e84f8506d15927d35548958567178987d985a81b79c85d8a08e1) 28360312448 jt a3 a3)))&&(((((V (X 0x1401421445c64c748854950a58b74c64d60e6cf6907115925d471875a8de8e08e2) 988286592 jt a3 a3)&&(V (X 0x4801814826037843054c64c86497ca34b54c64d60e6cf8506d15126958166178187d979a71b89c85d81e8e2) la jt a3 a3))&&((V (X kt) iz ln a3 a3)&&(V (X oc) ji ln a3 a3)))&&((V (X lg) jw je a3 a3)&&(V (X 0x400c21447c67878488098ca88b34c3ce4507927d38148558968d77d879985a81b8dc89d) s2 kn a3 a3)))&&((V (X 0x400c21447c67878488098ca88b64c60d6ce68f7507117927d38148558968d77de8608e2) gy kn a3 a3)&&(V (X 0x10028140270358488540620738868950a80b70c68d3ce6cf5508515925537146157977186d97dd89e81f860) nl nx a3 a3))))&&(((((V (X 0x3003c14023833444456066c770868964a74b60c68d64e70f6d07517928538948157d68d781f8a1) np nx a3 a3)&&(V (X 0x10114210314430640744834938a3cb48c58d5ce4cf5105516127137546556966d76d971a75b75c89f8e08a18e2) mt ln a3 a3))&&((V (X jb) mu ln a3 a3)&&(V (X 0x4003013424433843c570660764874968a6cb58c48d4ce5cf5105514d25135945d569871989e89f8a08e1) og mz dq dm)))&&((V (X 0x2801812021c32442c57066076886496ca74b58c48d50e4cf5505d16526d369471561675771871971b89e89f8a1) ul mz dq dm)&&(V (X 0x401021431447c67878888c984a80b34c40e44f4507927d38548158d689765871a75b75c7de8e08a18e2) jp ms dq dq)))&&((V (X 0x2801c12021832442c57066476886096ca74b88c7cd80e78f8508d16126536946d57167578587d981a89b79c8dd) jx mz dq dm)&&(V (X 0x407c13424c31c46457c67873084897ca60b78c88d40e58f7d07114d28535948566d78988197da85b79c7dd81e8df) lk ms dt dq))))&&(((((V (X kx) ll mz dt dm)&&(a3.all (fun a=>a==fj||dt.contains a)))&&(([fs,fj].all (fun r=>(fj::[fs]).contains r))&&(a3.all (fun a=>a==fs||dq.contains a))))&&(([fs].all (fun r=>(fs::[]).contains r))&&(V (X 0x60c64d68e6cf710751) ov je a3 a3)))&&((V (X 0xc00811021446c668770860974a64b60c70d74e6cf6506915525135945d66d875975a75c85e81f8a08e2) ov ib dq dm)&&(V (X 0x6808013825033842056c68473c854950a54b74c8cd44e5cf5d05516127937546156966d76587d98da79b81c85d81e89f8e1) 46903767040 ot a3 a3))))&&((((((((V (X mr) kg je a3 a3)&&(V (X lx) uk je a3 a3))&&((V (X 0xc22483ce5546da860) wG kz dn dn)&&(V (X 0x2002811821c32442c53864073083493ca44b50c58d48e4cf5505d16927136146556d67576986d971b81e89f8a1) uj ij dm dn)))&&((V (X 0x800811431442062072c92ca50c48d4ce5cf5505914d25135955d669869975b75c81e81f8e18e2) nt js dm dm)&&([4032,fs].all (fun r=>(fs::[4032]).contains r))))&&((a3.all (fun a=>a==4032||dm.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&(((((V (X 0x407c16424c33441c54c68476c85493ca54b34c88d70e58f5917d27936147d58967978588d975a79b89c7dd8de81f) nh gj a3 a3)&&(V (X 0xc11421443063c744834938a40b48c54d5ce4cf5105917928538d47d58168977987d98da85b81c89d85f8a08e2) su ln a3 a3))&&((V (X mm) vg je a3 a3)&&(V (X kp) qy je a3 a3)))&&((V (X 0xc11421443063c744834938a40b48c54d5ce4cf5105916126d375465569671775a75c85f8e08e2) pp ln a3 a3)&&(V (X kq) oz je a3 a3)))&&((V (X 0x4003c13024433443857066c760874964a68b58c54d48e5cf4d05118928537948d57d68178d879985a89b81c7dd) 61083975680 ij a3 a3)&&(V (X lh) 54539264000 ja a3 a3))))&&(((((V (X gx) lj ij a3 a3)&&(V (X kt) pk nx a3 a3))&&((V (X 0x1400810c24463873c834940a30b3cd3ce8d28138547d58967977988597da81b89c8dd8de) 37581109440 ib dx dm)&&(V (X 0x7c06416421c33444c58466c76c83ca54b8cc74d4ce54f4505d18927137545d681869981f8e2) 49085153280 va dw dx)))&&((V (X 0x4c03427c36441c55c64488c974a48c4cd48e78f6105d15128156968187d979a85b85c8dd8a1) me ib dw dm)&&(V (X ig) me je a3 a3)))&&((V (X kc) pl mz dt dm)&&(V (X od) ph ja a3 a3))))&&(((((V (X 0x18018130260348478520630738868950a80b68c60d3ce6cf5508518127938547555d68d76986d979c7dd85e81f8e2) nf iw dt dm)&&(V (X 0x1c03424c37c464530848978a60b50f8106918566d78dc) ie ie dp dm))&&((V (X lq) 51552193536 iw dm dm)&&(V (X 0x1431442c92ca48c4cd50e5cf5505916126536947556d67178e18e2) rq iw dm dm)))&&((V (X 0x7c03426431c44c57867c730860978a48b88c7cd40e70f7905918d25947558d68187d979a79b89c8dd85e8a0) sq jo dp dm)&&(V (X tu) qt jo ea dm)))&&((V (X 0x401031441c62892ca64c60d68e70f7506d17d27938148958d685775b75c8e18e2) 11995710144 ju dm dm)&&(V (X 0x7c06416421c33444c58466c76c83ca54b88c70d70e5918d275375481869981f) ph pc dy dm)))))&&((((((((V (X lf) nm je a3 a3)&&(V (X gx) sv je a3 a3))&&((a3.all (fun a=>a==fh||dy.contains a))&&([fu,fm,fj,fh,fg].all (fun r=>(fh::[fu,fm,fj,fg]).contains r))))&&((a3.all (fun a=>a==fu||ea.contains a))&&([fu,fm,fj,fg].all (fun r=>(fu::[fm,fj,fg]).contains r))))&&((a3.all (fun a=>a==fm||dp.contains a))&&([fm,fj,fg].all (fun r=>(fm::[fj,fg]).contains r))))&&((((([fj,fg].all (fun r=>(fj::[fg]).contains r))&&(a3.all (fun a=>a==fg||dw.contains a)))&&(([fg].all (fun r=>(fg::[]).contains r))&&(V (X 0xc224860c64d6ce68f710751554860) wo kz dn dn)))&&((V (X 0x1421431442c82c92ca44e44f4505d45d55d675a75b75c8e08e18e2) 587345955 wB dn dn)&&(V (X 0x6403424c31c47c56c64c73c854954a84b74c7cd44e5cf8508d16126537546156d67976987d98da75b79c81d8608e2) uf po a3 a3)))&&((V (X 0xc11421442472c82ca48c54d5ce4cf5105916126d37546556967176d985f8e08e2) rm kz dn dn)&&(V (X 0xc10c224724848c54d4ce50f5905d15135546d96da85f860) 2396169 sg dr dr))))&&(((((V (X 0x1411421431442c72c82c92ca60c74d64e68f6d07116127137546556966d76d971a75b75c8df8e08e18e2) wh sg dr dr)&&(V (X 0x1411421431442c72c82c92ca60c74d64e68f6d07115d35d45d55d671975a71b75c8df8e08e18e2) we sg dr dr))&&((V (X 0xc10c224724848c54d4ce50f5905d16126d365469571675785f860) wq sg dr dr)&&(dr.all (fun a=>dn.contains a))))&&((dn.all (fun a=>a==fm||dr.contains a))&&([fm].all (fun r=>(fm::[]).contains r))))&&((V (X 0x1400814463873483c940a30b8cc80d7ce84f8907918d28137d4855896797758699) sp vZ dn dn)&&(V (X lf) qu ij dn dn))))&&(((((V (X ig) pf ij dn dn)&&(a3.all (fun a=>a==63||dn.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(V (X 0x10010128628740c40d59259389879981a85b7dc8dd7de89f) 65446874940 il a3 a3)))&&((V (X jb) kh je a3 a3)&&(V (X 0x7004011022835848856c63c728854a84b60c60d70e6cf4907917527938948555d68d765875a79c7dd7de8e0) ri ij a3 a3)))&&((V (X 0x3404c14c21c37c46454465c76482c98ca74b3cc54d5ce74f8506d18525937d48d58967177588598da79c8a0) jn pc dw dm)&&(V (X 0x18018130248360478520630738850968a80b80c78d44e5cf7508d15125135d46d68578188d979a85b8dc7dd81f8e2) tr iw dt dm)))))&&((((((((V (X qa) jn ja a3 a3)&&(V (X 0x18018130248360478520630738850968a80b80c78d44e5cf7508d18128d37948d56567d77988197da8db8dc85d7de8608e2) nv js dt dm))&&((V (X 0x18018130260348478520630738868950a80b68c60d3ce6cf5508516926d36146556d67d769971b89d81e81f8608a1) kk js dt dm)&&(V (X 0x1c04c26437c434548860978a30b60c64d54e6cf8506d16126535d47558d66d76da81c8e08e1) kd ib dp dm)))&&((V (X 0x1c06424c37c434560848978a30b74e5cf8d06d485681c) ib ib dp dm)&&(V (X 0x3406416421c37c44c53c66c76c884a54b40c70d7ce84f8905915927537548d689889971a85b79c8dd7de8a0) ja pc dy dm)))&&((V (X ko) kd je a3 a3)&&([fm,fj,fh,fg].all (fun r=>(fh::[fm,fj,fg]).contains r))))&&(((((V (X 0x1400811431445c65074c848954a58b58c4cd50e5cf4905517526936546156d67178d88197da79b85c89d8de81f8e18e2) gp fz a3 a3)&&(V (X 0x401c17c23434c46451c678830948a60b34c84e5506d14d28947176588da7de) oy jg a3 a3))&&((V (X jr) 13962105664 vi em dv)&&(V (X 0x1802412821c32c42057868478887c98ca80b78c84d80e7cf8908d17927d38948558d68177988598da7db81c89d) 7518056896 gw eg dz)))&&((V (X 0xc11021031447868478888098ca7cb78c80d8ce88f7d08515535945955d67988997da8db85c81d8df8608e18e2) 7518056448 ie eu dz)&&(V (X 0xc01021038467c788880978a8cb54c4cd58e50f4905d16d26537146956167578187d979a89b85c8dd85e8a08a1) 13958697792 gy ef dv)))&&((V (X 0x7c01c23434c46457867c778830948a60b80c7cd78e78f5106918527d38147957966d78987d985a81b79c79d8de8a0) px js dp dm)&&(V (X 0x5002013836848054c634964a7cb54c6d085161679789d) vu jt a3 a3))))&&(((((V (X ii) vv je a3 a3)&&(V (X 0x80008120250338468578680778848930a60b7cc78d80e4cf7906518525138548566d78988197da85b79c79d8de8a0) se js dp dm))&&((dp.all (fun a=>a==4032||ef.contains a))&&([4032,ik,fx,fu].all (fun r=>(4032::[ik,fx,fu]).contains r))))&&((dp.all (fun a=>a==ik||eu.contains a))&&([ik,fx,fu].all (fun r=>(ik::[fx,fu]).contains r))))&&((dp.all (fun a=>a==fx||eg.contains a))&&([fx,fu].all (fun r=>(fx::[fu]).contains r)))))&&(((((dp.all (fun a=>a==fu||em.contains a))&&([fu].all (fun r=>(fu::[]).contains r)))&&((V (X 0x1400c11444463c738834930a40b40c4507526d36946556167178d885981a7db79c89d85f) fw ga dw dp)&&(V (X 0x7c01c11c24c36443457867877c848960a30b8cc8cd8ce5cf7508127d37947956968d78588197da79b79c8dd89e85f) uZ ju dp dm)))&&((V (X kf) sx ju dp dm)&&(V (X qa) te iw dm dm)))&&((V (X 0x60c64d68e6cf710751) ow iw dm dm)&&(V (X ny) kd ib dm dm)))))=true:=by decide +kernel
lemma b6:(((((((((((V (X 0x8400c12423c36c454578684778830960a48b8cc54d48e44f7505d17d25d38546568188d979a7db79c85d89e) pd mv dp dm)&&(V (X 0xc00811423c638744830940a34b54c50d5ce48f5904d15528588198da79b89c7dd8df8e0) fw it dy dp))&&((V (X 0x7c01c24c36443457867c778848960a30b8cc8ce5cf7508127d37947956968d78587d981a79b79c8dd89e860) pe ib dp dm)&&(V (X 0x3803013423c340444520620780c78d7ce84f8908d17927d38148558968d78187997da85b89c8dd7de81f) rc mz dm dm)))&&((V (X 0x7807c18028438848c57927d38148558968d77987d981a85b89c8dd) 9663713856 mz dm dm)&&(V (X 0x800811031442062072892ca68c60d64e70f7506d18127937d48958d685765869975b75c7de81f8e18e2) iz ju dm dm)))&&((V (X 0x811031442072892ca60c68d64e70f7506d16126536947556d671769981f8a18e2) ji ju dm dm)&&(V (X 0x7c01c23434c46457867c778830948a60b80c7cd78e78f5106918928948957178d88da8db85e) pb jp dp dm)))&&(((((V (X 0x401431c62c934c44f6526136947557166d77d879981a8db89c85d7de8e1) fw jl ee dp)&&(V (X ld) ty ib ds dm))&&((V (X 0x1401431445c64c750848954a58b58c4cd50e5cf4905517526536946156d67178de8e18e2) kh ib ds dm)&&(V (X 0x6401c24c33447c570634728858940a88b74c7cd88e5cf4508d16126537146157567976987d98da71b89c81d89e8e1) tb iw eb dm)))&&((fc.all (fun a=>ds.contains a))&&(fc.all (fun a=>eb.contains a))))&&((V (X 0xc01436c664768874970a60b3cc44f7526536946157166d785e8e1) ie ie ez dz)&&(V (X ny) ie ie eg dz))))&&(((((V (X ld) ol iw ds dm)&&(ds.all (fun a=>a==fm||eg.contains a)))&&(([fm,fh,fl].all (fun r=>(fm::[fh,fl]).contains r))&&(ds.all (fun a=>a==fh||ez.contains a))))&&(([fh,fl].all (fun r=>(fh::[fl]).contains r))&&(ds.all (fun a=>a==fl||fc.contains a))))&&(([fl].all (fun r=>(fl::[]).contains r))&&(V (X 0x1011421431447868878c880984a7cb78c84d7ce8cf8108915935d45d55d679881989a7db8dc85d8df8608a18e2) 16110120960 iq ds ds))))&&(((((V (X ke) fw ga dq ds)&&(ex.all (fun a=>dy.contains a)))&&((V (X 0x1401410c21431444463073c834938a40b74c60d6ce64f6907118d27938547d581689769871975b89e8df8e08a1) kn gy ei dv)&&(V (X 0x800811431442062072c92ca50c48d4ce5cf5505916926136547556d671781e81f8e18e2) td iw dm dm)))&&((V (X 0x3803013424433c44052062072c92ca50c48d4ce5cf55059169869975b75c81e81f8e18e2) nv mz dm dm)&&(V (X 0x401431441c62c92ca34c44f4504d25d55d665875b75c7de8e18e2) wH js dm dm)))&&((V (X 0x401431c62c934c44f6526136947557166d77de8e1) lu ib dm dm)&&(dm.all (fun a=>a==fj||ei.contains a)))))&&(((((((([fj,fh].all (fun r=>(fj::[fh]).contains r))&&(dm.all (fun a=>a==fh||ex.contains a)))&&(([fh].all (fun r=>(fh::[]).contains r))&&(V (X 0x1424864c75c854958a50b44e75a8e0) fw fw ds dm)))&&((V (X 0x811431442072c92ca48c50d4ce5cf5505915955d669975b75c81f8e18e2) wF js dm dm)&&(V (X 0x1431442c92ca44f4505d55d675b75c8e18e2) ut js dm dm)))&&((V (X tw) wE ju dm dm)&&(ei.all (fun a=>dm.contains a))))&&((((([fj].all (fun r=>(fj::[]).contains r))&&(V (X nd) 16106189760 jq dm dm))&&((V (X ke) fw ga dx dm)&&(V (X 0x401421431444c64875c850954a58b34c44e44f4506526137546956d67176586da71b75c7de8e08e18e2) wc po a3 a3)))&&((V (X jc) ou je a3 a3)&&(V (X 0x401431441c62c92ca34c44f4506526136947556d671771b75c7de8e18e2) pt po a3 a3)))&&((V (X tx) ru je a3 a3)&&(V (X mi) lu je a3 a3))))&&(((((V (X 0x1c03424c36447c520634738850968a80b80c7cd44e5cf7508d18d27d38148d56167978187d979a8db8dc85d8608e2) nt mz dt dm)&&([4032,ik,fx,fs,ft,fj,fh,fg].all (fun r=>(fj::[4032,ik,fx,fs,ft,fh,fg]).contains r)))&&(([4032,ik,fx,fs,ft,fh,fg].all (fun r=>(4032::[ik,fx,fs,ft,fh,fg]).contains r))&&(a3.all (fun a=>a==ik||dx.contains a))))&&(([ik,fx,fs,ft,fh,fg].all (fun r=>(ik::[fx,fs,ft,fh,fg]).contains r))&&(a3.all (fun a=>a==fx||ds.contains a))))&&(([fx,fs,ft,fh,fg].all (fun r=>(fx::[fs,ft,fh,fg]).contains r))&&([fs,ft,fh,fg].all (fun r=>(fs::[ft,fh,fg]).contains r)))))&&(((((a3.all (fun a=>a==ft||ee.contains a))&&([ft,fh,fg].all (fun r=>(ft::[fh,fg]).contains r)))&&(([fh,fg].all (fun r=>(fh::[fg]).contains r))&&(V (X 0x800c11448068477887c98ca88b78c7cd80e84f8908d16926d361465575671781e85f8e2) 29451093696 fw a3 a3)))&&((V (X th) 58240 js dm dm)&&(V (X li) s5 s5 dx dm)))&&((V (X 0x7987d981a85b89c8dd) so fw a3 a3)&&(V (X 0x800c11448068477887c98ca88b78c7cd80e84f8908d18128537947d58d68977987d981a85b89c8dd81e85f8e2) vf fw a3 a3)))))&&((((((((V (X gk) jl fw a3 a3)&&(V (X mo) it fw a3 a3))&&((V (X 0x5002016833848054c664934a7cb54c64d68e6cf6d085161561679771b89d8a1) mf jt a3 a3)&&(V (X 0x6567137526156d769434a4074463093cb3880441401437d088d8cc78f85180e72265f6de7616236a065c6d875b) 53435633713 ij a3 a3)))&&((V (X 0x84688c8188d27c03ca39c45634454744d8df5195d35c16c87547422d52c3157) ox ja a3 a3)&&(V (X jc) nr ij a3 a3)))&&((V (X qb) vw nx a3 a3)&&(V (X 0x38840744630a3493cb6947137526166556d76a061f6de76272166310114014414330d3cc45044f7597586dc75b) ta vw a3 a3)))&&(((((V (X tx) mw ij a3 a3)&&(V (X 0x20a08451681c85b7d989a7988dd390) 27924104858 mw a3 a3))&&((V (X 0x64a7496c770868660b0441431411421407d68d585389481279785c79b8d97da89881d7a27a181f8e035044f44d44e44c) qo mw a3 a3)&&(V (X 0xc13063c738834940a44b6126d369465571675785f) uq nx a3 a3)))&&((V (X 0x54758948b5c64c850a3df42132345e3603a26d971b61d71a5815035c54805424c44133954573123d43563cd40f31140e) 55630049280 gf a3 a3)&&(V (X mq) mh ij dn dn)))&&((V (X ii) uX mg a3 a3)&&(V (X jz) rk ix a3 a3))))&&(((((V (X lx) wl ij dn dn)&&(V (X lg) qz ij dn dn))&&((V (X 0x800c11421431442062472c82c92ca50c54d5ce48f4d05916926d375461565671771869975b81e85f8e08e18e2) uc kz dn dn)&&(V (X gx) lj ij dn dn)))&&((V (X mx) lr gw dn dn)&&(V (X jc) nr ij dn dn)))&&((V (X 0x801411442062c72ca80c8cd78e84f7d08915125d35d669875975c89f8e2) uV um dn dn)&&(V (X 0x1c03413426434c47c530730860948a78b60c3cd64e6cf5508516126536d46956d681769971b89d85f8608a1) wr js dp dm))))&&(((((V (X 0x1c03413424c36447c530730848960a78b78c44d7ce5cf7508d17927d38d48d56968177988197da8db8dc85d85f8e2) tp js dp dm)&&(dr.all (fun a=>dp.contains a)))&&((V (X mj) 55630049331 il dn dn)&&(V (X 0x801011421432062872c82c950c58d5ce48f4d05516927137546156566d76d87196da75b81e89f8e08e1) 886046772 kz dn dn)))&&((V (X 0x8008110210320620728828968c60d70e64f6d07518127938947d58568d77186996da71b89e81f8608a1) 22900899861 kz dn dn)&&(V (X 0x800811421431442062072c82c92ca50c48d5ce4cf5505918127938d47d58568978988d985a81b79c7dd85e89f8a08e1) 39738146853 kz dn dn)))&&((V (X mr) vT ij dn dn)&&(V (X 0x1037867c780888984a8cb78c7cd80e84f8908d159571b8a1) uR gw dn dn)))))&&((((((((V (X 0x1401431444463473883093ca40b40c44f7526536946156d67178d87d981a79b85c89d85e8a18e2) sn ix dn dn)&&(V (X lq) uT ij dn dn))&&((V (X jb) ub ij dn dn)&&(V (X 0x1001444063473883c944a30b44c4508927d38148558d67978d87d981a85b79c89d) sj qq dn dn)))&&((V (X 0x800c18068477887c988a8cb78c7cd80e84f8908d18128537947d58968d77987d981a85b89c8dd81e85f) pm nx a3 a3)&&(V (X 0x10800708614a0490cb8947938128d67d585716009f11e0e20210637026016807446436c540e30d40c45044f61a6d96d86dc75b) 52626395185 uj dn dm)))&&((V (X 0xc00840450c26de6a266362072175f24c2101d118e28f2cd5525164d755470660a74b6c8689647) mw 52626395185 dn dn)&&(V (X 0x400c21431447c67878488c980a88b34c3ce44f4507927d38d48958568177d879989a81b8dc85d) 44034333289 lv a3 a3)))&&(((((V (X qb) 11814089419 lv a3 a3)&&(V (X nz) 45108341418 lv a3 a3))&&((V (X ig) 37590284515 lv a3 a3)&&(V (X gk) 46171077355 mg a3 a3)))&&((V (X ks) 46182173419 mg a3 a3)&&(V (X kf) vb jt a3 a3)))&&((V (X 0x1c07c17c24c364434578778848960a30b8cd8ce5cf7508538546d67988197da85b7dc8dd89f) 44034333248 jt a3 a3)&&(V (X 0x1804811827836043051c64c74887c964a34b7cc54d78e84f6d08515525d37d48d57568578d87d985a81b85c79d7de8e08a1) qs jt a3 a3))))&&(((((V (X kr) oi gw dr dr)&&(V (X 0x8008120620750c48d4ce54f5905d18127937d48558968d7698699) oh oh eh dr))&&((V (X 0x400c11021444c65475884895ca50b54c48d5ce4cf5105917d885989a79b8dc81d85e85f8e08e2) oi gw ed dr)&&(V (X 0x401c634c7d27938148558968d77987d981a85b89c8dd7de) sd kz dn dn)))&&((V (X 0x8008120620750c48d4ce54f5905d18127937d48558968d77987d981a85b89c8dd81e81f) 7518027783 kz dn dn)&&(V (X 0xc17868478087c988a8cb48c54d50e4cf5905d16126d36946557167577987d981a85b89c8dd85f) 11998593035 ij dn dn)))&&((V (X ii) rd ij dn dn)&&(V (X kr) oi gw dn dn))))&&(((((V (X 0x1021431447867c78888c984a80b40e44f4507927d38548158d689771a75b75c8e08a18e2) vs vW dn dn)&&([fm,ft,fj].all (fun r=>(fm::[ft,fj]).contains r)))&&((dn.all (fun a=>a==ft||ed.contains a))&&([ft,fj].all (fun r=>(ft::[fj]).contains r))))&&((dn.all (fun a=>a==fj||eh.contains a))&&(V (X 0x1401411421444463073483c938a40b74c60d64e6cf6907116927137546d56166578d87997da85b81c89d) uy ix dn dn)))&&((V (X 0xc01010c21436c670760874964a68b54c58d48e5cf4d05117526536d469571661785e89f8608e1) 954207800 ij dn dn)&&(V (X kq) qo ij dn dn)))))=true:=by decide +kernel
lemma a7:(((((((((((V (X 0x1c04c14c23436447c548748830960a78b54d54e6d085151369681769989d81f) mz js dp dm)&&(V (X 0x1c04c14c23436447c548748830960a78b78c5cd7ce44f7508d15137d56968177987d981a8db8dc85d81f8e2) 137313 js dp dm))&&((V (X 0xc21447867c78488098ca88b3ce4506126536d46957567177987d981a85b89c8dd) qz mh dr dr)&&(V (X 0x1400811445c65074c854948a58b58c4cd50e54f5d04917526936546d56167178d88197da85b79c89d89e81f8e2) 38168312035 vk er dr)))&&((V (X 0x1021432882c940e44f5945d571a75b8a08e1) vG js dm dm)&&(V (X 0x38020168280368450540628770888968a58b34c68d64e7cf7104d17d28936d485581685769871979b7dd89e81f8e1) 5058579 rl eb dm)))&&((V (X 0x10228860c64d70e6cf6907516126536946d571675771a8a0) nn js dm dm)&&(V (X 0x60018130248360478570628740858960a88b74c88d44e5cf7908d16927938d48d575681765889a79b7dd8e1) ta nl eb dm)))&&(((((V (X 0x10328940f59571b8a1) vV ix dn dn)&&(V (X 0x78818748600a60930b89401359211671541779f89e0a26a13a310164334568e60d70c6506cf6d171971875b) vn nt dp dm))&&((V (X 0x70664c6de6927401d02622162c43df3934412483ce8606da8548c25615c35e3) wk vn dq dp)&&(V (X 0x59911c29d41889a11b4c704a4cb3467c85895cd1504d14cc8ce04f49f0225e34de4e01615130964970150010c4085) 306708498 wk eb dq)))&&((ek.all (fun a=>eb.contains a))&&(ek.all (fun a=>dn.contains a))))&&((V (X 0x1401034463473884093ca30b8cc7cd80e88f8507918d27d381489585679775871b) 46892321515 tz ep ek)&&(V (X gk) 45097331370 mh ed dr))))&&(((((V (X ny) rn mh dr dr)&&(V (X 0x401421431441c62c82c92ca34c44e44f4507d27938d48158568977987d989a8db81c85d7de8608a18e2) 37581107235 kz dn dn))&&((V (X mi) 704817834 ij dn dn)&&(V (X 0x14014344634738830940a3cb8cc7cd80e78f8908517526536946157166d77987d981a85b89c8dd85e8e1) 44711283305 ix dn dn)))&&((V (X 0x401431441c62c92ca34c44f4507d27938148d58568977987d981a89b8dc85d7de) 37581109475 ij dn dn)&&([fm,ft,fh,fg].all (fun r=>(fm::[ft,fh,fg]).contains r))))&&((dn.all (fun a=>a==fh||ep.contains a))&&(dn.all (fun a=>a==fg||er.contains a)))))&&(((((V (X 0x800c220624880c7cd84e78f8908d15125548587d979a81b89c8dd) vr kz dn dn)&&(V (X 0x8010210320628828968c64d70e60f6d07515125945957186da81e8a08a1) 374865942 kz dn dn))&&((V (X mm) 28360310810 ij dn dn)&&(V (X 0x8008110220620728868c60d70e6cf65075151251359481879989a85b7dc8dd7de89f8a0) 30541873180 wn dn dn)))&&((V (X kp) 27924209690 ij dn dn)&&(V (X 0x800c13863c730834940a44b50c54d48e4cf5905d18128537947d58968d77987d981a85b89c8dd81e85f) rb ij dn dn)))&&((V (X jr) 32723435550 um dn dn)&&(V (X ob) lr gw ep dr))))&&((((((((V (X 0x1401411421435c64874c850958a54b44c44d44e44f7526136546957166d76986d975a75b8de8df8e08e1) lr gw er dr)&&(V (X mx) lr gw eh dr))&&((V (X ko) rn ij dn dn)&&(V (X 0x401411431443464473883093ca40b44c40d40f4504d25d35d55d665875975b75c7de8df8e18e2) 9853285 nx a3 a3)))&&((V (X oc) 218157901 nx a3 a3)&&([fm,fj,fh,fg].all (fun r=>(fm::[fj,fh,fg]).contains r))))&&(([fj,fh,fg].all (fun r=>(fj::[fh,fg]).contains r))&&([fh,fg].all (fun r=>(fg::[fh]).contains r))))&&(((((V (X 0x50020407978d47d28138968557e37a061d61a65831130e34c18b1881c6) ra uR dn dn)&&(V (X 0x20008150238368480520748830960a78b78c80d5ce44f7508d15138156567d77987d981a8db8dc85d81f8e2) ut mz dp dm))&&((V (X 0x80008120238350468578680778830948a60b8cc68d60e44f5d07517d27938146957966578588598da75b8dc89e81f) 37581107200 iw dp dm)&&(V (X 0x8400c12423c35446c578684778830948a60b8cc6cd60e44f5d07517d27538546d57566578188d979a81b85c79d89e81f8e1) 44023582720 mz dp dm)))&&((V (X 0x1c03424c36447c530848960a78b78c7cd44e5cf7508d15d46d68577987d98da85b8dc81d8e2) 10750528 iw dp dm)&&(V (X 0xc05416c28432443c55464c76487c94ca34b6cc50d68e80f6506918125d37548d575669785881985a79b8dc79d7de8e08a1) jq ms dp dq)))&&((V (X 0x4003013424433843c52862872882c958c48d4ce5cf5105514d25135945d571871971a75b89e89f8a08e1) vJ mz dm dm)&&(V (X oa) vI ju dm dm))))&&(((((V (X 0x7c03426431c44c57867c730860978a48b80c68f8105118d27558d68987d981a71b79c8dd85e) jo iq dw ds)&&(el.all (fun a=>dw.contains a)))&&((el.all (fun a=>dm.contains a))&&(V (X 0x7c01c26433444c57867c778860930a48b88c88e70f5918127d379469589679785885a85d8de) jx js dp dm)))&&((ef.all (fun a=>dm.contains a))&&(ef.all (fun a=>dp.contains a))))&&((dm.all (fun a=>a==fm||ef.contains a))&&([fm,fg].all (fun r=>(fm::[fg]).contains r)))))&&(((((dm.all (fun a=>a==fg||el.contains a))&&(V (X 0x88010140270328458578688730860978a48b7cc78d78e64f8904d18d25935947558d681889979a79b7dc8dd85e8a0) 50478189504 jk dp dm))&&((V (X 0x80008120238368450578680778830960a48b7cc78d80e78f6504d18d25138d48d57568588197da79b79c8dd89e860) sy sc dp dm)&&(V (X s9) ma fo dp dp)))&&((g3 ma 11 14 dp)&&(et.all (fun a=>dq.contains a))))&&((V (X 0x401411431443464473883093ca40b44c40d40f4504d25d35d55d67d88d981a79b85c89d8de89f8a18e2) 44034330624 wj eo et)&&(V (X 0x1400c14463c738834940a30b8d28538147d58967977586d9) fo fo dw dp)))))&&((((((((ff.all (fun a=>dw.contains a))&&(V (X li) fo fo dy dp))&&((fd.all (fun a=>dy.contains a))&&(V (X 0x8120738d51369981f) 30534534912 vh dv dv)))&&((V (X 0x6401c27c33444c570634728888940a58b60c64d70e78f6104916926536148157166176d87d989a85b79c81d81e8e1) 22900899840 iw eb dm)&&(V (X 0xc00c11021036c660770868964a74b68c6cd64e70f6107517126936146556d67576587196da71b85e85f8a08a1) rr js dq dm)))&&((V (X 0xc01026c664770860968a74b60c64d68e6cf7107516d265371461569675785e8a0) nn js dq dm)&&(V (X 0x1000c21037066476c860968a74b88c7cd84e78f8108d16926536147156d67578187d979a89b85c8dd89e8608a1) nq js dq dm)))&&(((((dv.all (fun a=>eb.contains a))&&(dv.all (fun a=>dq.contains a)))&&((V (X 0x400c10c21431441c62472482c92ca64c6cd60e74f6907117d28537948d58168976d875975a71b85e8df8e08a1) jq lk en dv)&&(V (X 0xc06c664768860970a74b60c64d68e6cf7107515526d885e) ow iw dq dm)))&&((V (X 0x1c07c26433444c578860930a48b60c64d84e6cf6d05517927d381469585681789a71b85d8e0) 9814671936 js dp dm)&&(dz.all (fun a=>dq.contains a))))&&((dz.all (fun a=>dp.contains a))&&(V (X lp) qs mf eo dz))))&&(((((V (X 0x80020138350468578678780830948a60b88c48d50e40f5907117d27938147d57966578d88d971b8dc85e89f) md mf eo dz)&&(V (X 0xc00c11438467878088c988a7cb54c48d50e5cf5904d18d28538147d58967976d86d975b) iy iy fa eo))&&((eu.all (fun a=>dp.contains a))&&(V (X 0x800c23863473c830940a44b80c7cd84e78f8908d17927d38148558968d78187d985a79b89c8dd85e860) ll js dx dm)))&&((V (X 0x800811421431443863074483493ca40b50c48d5ce4cf5505915925d355469869975a75b75c81e81f8e08e18e2) ts js dx dm)&&(V (X 0x1400810c24463873c834940a30b8cc80d84e7cf8907918d27d381485589679779881985a7db89c8dd8de85f860) pb jq dx dm)))&&((V (X 0x1000c11444063c738834944a30b44c4508928538147d58d67978d87d981a85b79c89d85f) ga fw dx dm)&&(dx.all (fun a=>a==fm||eu.contains a)))))&&((((([fm,ft,fj,fh,fg].all (fun r=>(fm::[ft,fj,fh,fg]).contains r))&&(dx.all (fun a=>a==ft||fa.contains a)))&&(([ft,fj,fh,fg].all (fun r=>(ft::[fj,fh,fg]).contains r))&&(dx.all (fun a=>a==fj||en.contains a))))&&((dx.all (fun a=>a==fh||fd.contains a))&&(dx.all (fun a=>a==fg||ff.contains a))))&&((V (X li) fo fo dm dx)&&(g3 fo 11 14 dw)))))&&((((((((g3 fo 11 14 dy)&&(V (X 0x401034c648750858954a5cb64c60d68e70f6d07517d27938148958568d77d879981a89b85c8dd7de8a1) vm iw ds dm))&&((V (X 0x401031444c64875085895ca54b34c40f4506526136947157566d76587de8a18e2) wp sc ds dm)&&(V (X 0x1401411421031445c64874c858950a54b74c60d64e70f6906d18d27937d48958168578988598da7db79c81d7de81f8a08e18e2) oz ib ds dm)))&&((V (X 0x401411421431444c65c748850954a58b64c74d60e68f6d07117527136546156966d76d869971a75b7de8df8e08e18e2) mt ju ds dm)&&(V (X 0x1401411421445c64874c854950a58b74c60d64e6cf6907115925d35945d68d87997da85b81c89d81e89f8e08e2) qn mv ds dm)))&&((V (X lh) ms jp ds dm)&&(V (X nz) 62292471424 fw ds dm)))&&(((((V (X lp) 63265312384 vY ds dm)&&(V (X 0x401031444c64875085895ca54b34c40f4507d27938148958d68577d879981a85b89c8dd8a18e2) qy ib ds dm))&&((V (X 0x401411421434c65c748850958a54b64c74d60e68f7106d17526d36546157166976986996da75b7de8df8e08e1) pp ju ds dm)&&(V (X s9) 6923904 ln a3 a3)))&&((g3 sh 11 14 ds)&&(V (X 0x1000810c21031444063873c830944a34b44c3cd44e40f5925135545955d689881985a79b8dc7dd8de85f8e08a1) 20406153235 gw ek dr)))&&((V (X 0x1000810c21031447066876c860974a64b74c6cd60e70f6506915925135545955d689881985a79b8dc7dd81e89f8e08a1) ra gw ek dr)&&(V (X ml) 27262977625 vt ek dr))))&&(((((V (X 0x8008120620738c38d5125138187997da85b89c8dd7de81f) 47256177452 gw eh dr)&&(V (X 0x1804811823036047851c64c748834964a7cb34c54d54e6d085151369681765869989d7de81f) 41610 js ee dm))&&((V (X nd) pm vz ed dr)&&(V (X 0x400811031441c62072892ca7cc80d78e88f8d08518127937d48d58568977987d981a85b89c8dd7de81f8a18e2) 15032443790 vz ed dr)))&&((V (X 0x1803011827834846051c63473087c94ca64b7cc3cd78e84f5506d17d27938548158566977988197da89b85c85d81e89f8e1) 10737418890 js ee dm)&&(ed.all (fun a=>dn.contains a))))&&((ed.all (fun a=>ee.contains a))&&(V (X 0x8110220728860c68d70e6cf6507516127136546d569675781f8a0) 31625054045 vp eh ed))))&&(((((eh.all (fun a=>dn.contains a))&&(V (X 0x1401411425c64874c854958a50b44c44d44e5125d375875975a8de8df8e0) oj ie ec dz))&&((V (X 0x1405c64c750854958a48b44c7588de) ie ie ec dz)&&(V (X 0x4804811826033047855c67872c874944a8cb54c60d74e6cf6d08515125d38d46957568178188d979a8db81c7dd7de8608e2) 749731840 iw dw dm)))&&((ec.all (fun a=>dw.contains a))&&(V (X tu) gy gy ej dv)))&&((V (X 0x6407c21c33444c56c68483ca54b60c64d78e6cf6104917528d47566987d981a85b79c8dd8a0) 44711283264 po dy dm)&&(V (X 0x6006013021834847856c66c73c854a84b68c68d5108117527938148555d68d765879c7dd8e2) nf iw dy dm)))))=true:=by decide +kernel
lemma b3:(((((((((((V (X 0x7807816021833044858468476c83ca54b88c88d70e5918d28d37548188197de) ox ja dy dm)&&(V (X 0x6407c17c23434c41c56c68473483c954a3cb68c80d7ce7cf5108116127936546956166d771889979a89b79d8df860) iz ju dy dm))&&((V (X 0x7002811024035848856462883494ca7cb74c7cd88e44f5d08d161265371475561679769889b81d89e8a08e1) vX sg dv dr)&&(V (X 0x68008120250338480570638728858940a88b64c40d4cf7d16126937146156567976d871971a85d85e81f8a0) 323747840 iw eb dm)))&&((V (X 0x60018160230378448570628778840988a58b74c58d48e44f8d05d16528937145957d689769879979b81c81d8df8a1) mu ju eb dm)&&(V (X 0x1400811034463873484093ca30b5cc50d4ce58f5504915d251359575869971b8de81f8a1) 755161920 ua ej dv)))&&((V (X 0x6c03c10c284324454570640724888958b60c60d6ce78f7104916926d385481589685765879a7db7dd7de8e1) 31625170944 ij dy dn)&&(V (X 0x7807816021833044858468476c83ca54b88c88d70e5917d279365485589679781881981d8de) np nl dy dm)))&&(((((V (X 0x3c03013423834044456c660764868970a74b68c6cd60e64f7107516126536946d57167576d86d96da85e85f860) kk mz dq dm)&&(ej.all (fun a=>dy.contains a)))&&((ej.all (fun a=>dq.contains a))&&(V (X mx) oj ie du dz)))&&((V (X 0x1011031442872892ca40d40f4506127136946557566d775971b89f8a18e2) qr vj dq ds)&&(V (X 0x801411022062c728868c74d70e6cf6106515125d35948188d989a85b79c7dd8df) qm uo dq dx)))&&((V (X jr) 32723435520 uo dq dx)&&(du.all (fun a=>dq.contains a)))))&&(((((V (X 0x1412c744d5d37598df) uu vc du du)&&(du.all (fun a=>dt.contains a)))&&((V (X lc) 40349358400 jn du du)&&(V (X 0x1401035c64c750858954a48b48c4cd50e54f5905d18d27d381489585679775871b) 53448278016 ie ec dz)))&&((V (X 0x4804813026037841855c65c74487498ca58c78d40e70f8908d15125938946958168d781889979a89b7dc8dd81f8a1) kg ib dw dm)&&(V (X 0x4c03426437c41c55c64487498ca58c7cd40e70f8908d15946157967987d989a89b81c8dd8a1) kh ib dw dm)))&&((V (X 0x10010110214370660764874968a6cb58c48d4ce5cf5105518927937d48d58168576987197de81f8a08e1) 52357496832 iw dq dm)&&(ec.all (fun a=>dq.contains a)))))&&(((((V (X lc) 57811619840 uz dz ec)&&(V (X 0x3c03013424433844056c660764874968a70b54c48d4ce5cf5105915925d35547586d975a71b85e85f8608e18e2) tc mz dq dm))&&((V (X 0xc00c10c21431446c660764874968a70b54c48d4ce5cf5105917526d361471565669769871975a71b85e85f8608e18e2) ol iw dq dm)&&(V (X 0xc00c10c26c660764868970a74b68c6cd60e64f7107515525535546586996da85e85f860) ur iw dq dm)))&&((V (X ob) qn jo dq dm)&&(dq.all (fun a=>a==fj||du.contains a))))&&((V (X 0x1401411421031445c64874c858950a54b44c44d44e40f4508d27937d48958168578988598da7db79c81d81e89f8608e2) qp ie el dz)&&(V (X tv) gy gy es dv))))&&((((((((V (X 0xc01038467c780888978a8cb3cc40f5525958987d981a79b85c8dd) gy gy ef dv)&&(V (X 0xc00c10c21038467877c888980a8cb3cc3cd3ce40f55255355459589885979a81b7dc8dd81e89f8608a1) qp ie ex dz))&&((V (X ml) 26843547200 js dm dm)&&([fm,fh,fl,fg].all (fun r=>(fh::[fm,fl,fg]).contains r))))&&(([fm,fl,fg].all (fun r=>(fm::[fl,fg]).contains r))&&(dm.all (fun a=>a==fl||es.contains a))))&&(([fl,fg].all (fun r=>(fl::[fg]).contains r))&&(V (X tv) gr gr dq dm)))&&(((((V (X 0x4c03421c36447c55c67c74482c974a8cb58c64d40e74f7108915945d561679771a89b81d8e1) 13110400 mz dw dm)&&(V (X 0x14014114344630738834940a3cb74c60d68e64f7106d18d27938147d58968576586d975b85e8df) tq gy es dv))&&((V (X 0x1401411031445c64875085894ca54b74c60d68e70f6506d18d27938148957d685789885981a79b8dc7dd) tq gy ey dv)&&(V (X 0x401021431c62882c934c40e44f4d25945d565871a75b7de8a08e1) 208000 js dm dm)))&&((dm.all (fun a=>a==ft||ey.contains a))&&([ft,fj,fl,fg].all (fun r=>(ft::[fj,fl,fg]).contains r))))&&(([fj,fl,fg].all (fun r=>(fl::[fj,fg]).contains r))&&(V (X 0x401c16424c33447c534628770858940a88b4cc58d6ce54f5508515525936147977d889975a79b85c8dd89e85f8e0) nh gj eb dm))))&&(((((V (X th) pt ug du du)&&(V (X 0x407c16423434c41c53468476c83c954a3cb4cc88d70e40f5905517d27936147957d68978588d975a79b89c7dd8de81f8a1) oy jg ec du))&&((V (X 0x401011021031441c62872882892ca7cc88d78e80f8d08518928d37d47958568178d885989a7db81c79d85e81f8e08a1) 27917395584 ju dm dm)&&(V (X gk) 45097331328 ib dm dm)))&&((V (X 0x10010228628840c40e5925948987d979a85b81c8dd81e8a0) 63250108032 pc dm dm)&&(V (X th) 973319808 ri dm dm)))&&((V (X 0x407c14c23431c46457c67874883097ca60b78c88d58e40f7d07118928535547d57966d78588197da79b89c7dd81e8df8a1) 57797729600 si dp dm)&&(dq.all (fun a=>a==fm||dz.contains a)))))&&((((([fm,fj,fh,fl,fg].all (fun r=>(fm::[fj,fh,fl,fg]).contains r))&&([fj,fh,fl,fg].all (fun r=>(fj::[fh,fl,fg]).contains r)))&&((dq.all (fun a=>a==fh||ej.contains a))&&([fh,fl,fg].all (fun r=>(fh::[fl,fg]).contains r))))&&((dq.all (fun a=>a==fg||ec.contains a))&&([fl,fg].all (fun r=>(fg::[fl]).contains r))))&&((dq.all (fun a=>a==fl||dv.contains a))&&(V (X 0x10028640c5928987d981a85b79c8dd) 54774205632 ua em dv)))))&&((((((((V (X mj) gp fz dz ec)&&(V (X 0x1802012421c32c42857868078487c98ca88b78c7cd80e84f8d08916126936d46557567176d96da81f860) 20724843712 gw ef dr))&&((V (X 0x80008120250338468578680778848930a60b7cc78d80e4cf7906518928137d45957967178587d989a79b81c79d8de89f860) vl iw dp dm)&&(eg.all (fun a=>dp.contains a))))&&((eg.all (fun a=>ds.contains a))&&([4032,fx,fs,fu].all (fun r=>(fx::[4032,fs,fu]).contains r))))&&(([4032,fs,fu].all (fun r=>(4032::[fs,fu]).contains r))&&(dp.all (fun a=>a==fs||dz.contains a))))&&((((([fs,fu].all (fun r=>(fs::[fu]).contains r))&&(V (X 0xc00811031443c638734840944a30b84c80d7ce88f8d07918d28137d47958568977987d981a85b89c8dd85e81f8a18e2) fz gp dy dp))&&((V (X oa) 13048945 vz dr dr)&&(V (X 0x7001015828834042856c68875488493ca84b68c58d50e80f5105516127136147956966d77588196da8db79c85d81e85f8e2) 1023663936 vU dv dr)))&&((V (X 0x6407c24c33441c56c64c78485493ca54b68c7cd80e50f8108516126537946156966d77588da85c85e8a08e1) mv iq dp ds)&&([fm,fj,fh,fl,fg].all (fun r=>(fj::[fm,fh,fl,fg]).contains r))))&&(([fm,fh,fl,fg].all (fun r=>(fm::[fh,fl,fg]).contains r))&&([fh,fl,fg].all (fun r=>(fl::[fh,fg]).contains r)))))&&(((((V (X 0x1c03426437c44c530860978a48b68f8105117558d685c) qt iq dw ds)&&(V (X 0x800811432062072c938c38d44f6926136547557166d765869981e81f8e1) oj ie ew dz))&&((V (X 0x3803013423c340444520620734c38d51251369869981e81f) 749914880 gw en dr)&&(dt.all (fun a=>a==4032||ei.contains a))))&&(([4032,ik,fx,fs].all (fun r=>(4032::[ik,fx,fs]).contains r))&&(dt.all (fun a=>a==ik||en.contains a))))&&(([ik,fx,fs].all (fun r=>(ik::[fx,fs]).contains r))&&(dt.all (fun a=>a==fx||ew.contains a)))))&&((((([fx,fs].all (fun r=>(fx::[fs]).contains r))&&(dt.all (fun a=>a==fs||du.contains a)))&&(([fs,fm,fj,fh,fg].all (fun r=>(fs::[fm,fj,fh,fg]).contains r))&&(V (X 0x404c17c21c33446456465c78c82c944a74b34c58d88e44f7115d25538547557166d77d885981a8db89c81d81e8df) rj si dw dm)))&&((V (X 0x7004011022835848856463474083494ca7cb60c60d70e64f4907916927135946958176d871a85d85e85f8a0) wm sg dv dr)&&(V (X jz) rk ix eb dn)))&&((V (X 0x7004012821035848856463473484094ca7cb60c60d64e70f4907917527937d48955d68d769879b7dc81d8e1) rl kz eb dn)&&(V (X lc) gu gu dp dw)))))&&((((((((V (X 0x3ca30940744834638b3043433c13824004456d661571375465269785c79b8998da7d881d36242131f4603de3a331034f) uS ru a3 a3)&&([fm,fj,fl,fg].all (fun r=>(fm::[fj,fl,fg]).contains r)))&&(([fj,fl,fg].all (fun r=>(fj::[fl,fg]).contains r))&&(g3 gh 12 14 dq)))&&((g3 fo 11 14 dx)&&(eo.all (fun a=>dw.contains a))))&&((fe.all (fun a=>dy.contains a))&&(V (X od) la mf du dz)))&&(((((V (X 0xc01413c644738830940a34b5525d38588d981a79b89c7dd) it fw ev du)&&(V (X mo) it fw fb du))&&((em.all (fun a=>dp.contains a))&&(V (X 0xc00c28467c778880988a8cb80c7cd84e78f8908d17927d38148558968d78587d979a81b89c8dd81e860) pl js ea dm)))&&((V (X 0xc27867c784880988a8cb3ce7927d38148558968d77987d985a81b89c8dd) ll js ea dm)&&(V (X 0x400c11021031444c65475885095ca48b54c50d5ce58f4904d17d28538948158d67978988d97da79b85c81d8de8df8608e18e2) pd iq ea ds)))&&((V (X 0x800811021432062072882c938c38d40e44f8127938948d57d68578988197da85b79c8dd7de89f8a08e1) 49404185472 iq ea ds)&&(V (X 0x1000c11021448868477887c98ca80b8cc7cd88e84f8107918128538d47d57968977987d981a85b89c8dd89e85f8a08e2) ga fw ea dm))))&&(((((ea.all (fun a=>a==fm||em.contains a))&&(ea.all (fun a=>a==ft||fb.contains a)))&&((ea.all (fun a=>a==fj||ev.contains a))&&(ea.all (fun a=>a==fh||fe.contains a))))&&((ea.all (fun a=>a==fg||eo.contains a))&&(g3 fo 11 14 ea)))&&((V (X ry) fo fo ee dp)&&(g3 fo 11 14 ee))))&&(((((ev.all (fun a=>ea.contains a))&&(V (X ry) fo fo ds ea))&&((ew.all (fun a=>ds.contains a))&&(en.all (fun a=>dx.contains a))))&&((V (X 0x4401412c25c37448c53862c750968a80b34c8cd80e4cf6507d18d27d38148d56167977d879981a8db8dc85d85f8e2) ts mz dt dm)&&(V (X 0x18018130278348460520630738880950a68b80c78d3ce84f5506d16926136d48d55d675781885979a7db81c85d7de8e08a1) 47244643072 iw dt dm)))&&((V (X kc) rc js dt dm)&&(V (X 0x3c00c12425436c484538624750968a80b34c54d50e4cf6507d15526167976586d989d7de85f) 1863680 iw dt dm)))))=true:=by decide +kernel
lemma f0:((((((((V (X kx) 7516221440 iw dt dm)&&((V (X 0x3401c27c34c464538680950a68b78f4906117927d38148558566d77987d981a89b85c85d8e1) px js dt dm)&&(V (X od) ga ga dt dp)))&&((((V (X 0x89c85b7d981a7988dd) vq ru a3 a3)&&(V (X 0x40a3094473883c634b4043c33413823004454955d389c79b8d981a8587dd42232145f3a03de36330f44d) pe ru a3 a3))&&(V (X 0x3883c730640a34944b8148537928967d58d73823413004043c34453cd6d9) 15036112896 vq a3 a3))&&(dt.all (fun a=>a==fu||ev.contains a))))&&((((g3 fo 11 14 dt)&&(V (X s9) ma fo eb dt))&&(g3 ma 11 14 eb))&&(g3 uY 11 14 dr)))&&((((g3 fo 11 14 ef)&&(g3 fo 11 14 eu))&&(g3 fo 11 14 eg))&&(g3 gp 10 14 dz)))&&(((((((g3 fo 11 14 em)&&(V (X 0x401021031444c64875885095ca54b34c40e40f4507d27938948158d68577d879985a8db81c89d) rb mh ed dr))&&(V (X 0x400811021031444c65075884895ca54b7cc80d88e78f8d08518128938d47d58567978d885979a89b7dc81d85e85f8608e18e2) rd mh ed dr))&&(g3 s4 10 14 ed))&&((((g3 fo 11 14 ey)&&(ey.all (fun a=>ee.contains a)))&&(g3 iy 10 14 fa))&&(g3 fo 11 14 (B 3959))))&&(((((B 3959).all (fun a=>ee.contains a))&&(V (X tw) jg jg et du))&&(V (X 0x1801813026034847851c63486494ca7cb64c60d3ce6cf5508517d27938547555d68d76da85c81d8e2) 704645760 iw ee dm))&&(V (X 0x4804811826037843054c64874886497ca34b54c60d64e6cf8506d15126958166578187997da71b89c85d8e2) ou ib ee dm)))&&((((V (X 0x1801814826037843051c64c86497ca34b64c60d54e6cf8506d16126535d47558d66d76586da81c7de8e08e1) lu ib ee dm)&&(V (X 0x800811021432062072882c938c38d40e44f6926137147556566d771869981e81f8a08e1) 783813504 iq dq ds))&&(V (X 0xc00c11031446c660768870974a64b70c6cd68e74f6506115525535955d675871971b75c85e85f8a18e2) 170394240 sc dq dm))&&(et.all (fun a=>ee.contains a)))))&&(((((g3 fw 10 14 et)&&((g3 it 10 14 fb)&&(g3 fo 11 14 ei)))&&((((g3 jq 9 14 en)&&(g3 fo 11 14 ew))&&(g3 fw 10 14 du))&&(g3 it 10 14 ev)))&&((((V (X 0xc11421443063c744834938a40b48c54d5ce4cf5105916126d37546556967177988598da7db81c89d85f8a08e2) 732695275 s4 ep ed)&&(g3 732695275 10 14 ep))&&(g3 fo 11 14 ex))&&(g3 fo 11 14 fd)))&&((((g3 fo 11 14 ez)&&(ez.all (fun a=>dy.contains a)))&&(g3 gi 11 14 ej))&&(g3 fo 11 14 fe))))&&(((((((g3 ma 11 14 es)&&(es.all (fun a=>eb.contains a)))&&(g3 ma 11 14 (B 3067)))&&((B 3067).all (fun a=>eb.contains a)))&&((((g3 sh 11 14 fc)&&(g3 lk 9 14 dv))&&(g3 ma 11 14 (B 3039)))&&((B 3039).all (fun a=>eb.contains a))))&&((((V (X 0x1401435c64c750848958a54b8cc7cd80e78f8908517526536946157166d785e8e1) 44722031209 ue er dr)&&(g3 44722031209 10 14 er))&&(g3 fo 11 14 el))&&(g3 fo 11 14 ff)))&&((((g3 fo 11 14 (B 2039))&&((B 2039).all (fun a=>dw.contains a)))&&(g3 fz 10 14 ec))&&(g3 iy 10 14 eo))))=true:=by decide +kernel
lemma j2:((((((((c9 ln 573824 3154432 jm 0 0 5 Qj)&&(c9 je 557248 vC jm 0 0 5 Qk))&&((c9 jt 9076928 vB im lz 0x8c631 7 Ql)&&(c9 kn vA 1058816 tg 0 0 5 Pk)))&&((c9 nx 573838 3154432 kv 16 16 6 Pl)&&(c9 mz 32841 4608 255 0 0 4 Ep)))&&((c9 ms 277546112 574629888 gb lz 0x94a31 7 Gv)&&(c9 po 49472 3412480 jm 0 0 4 Ef)))&&(((((c9 ja wy 87298560 gb 528 560 6 Pm)&&(c9 ib 8552512 2365952 jm 0 0 6 Pr))&&((c9 ot ww wz fr gm 0x23194a50 8 Kz)&&(c9 ot ww wz fr gn 0x1194a50 8 La)))&&((c9 ij 557259 vC gb 16 16 6 Po)&&(c9 jg vA wd im 16 16 6 Pp)))&&((c9 kz 540679 1323008 jm 0 0 5 Fi)&&(c9 ij 557259 vC gb 16 17 7 Fj))))&&(((((c9 js 49472 4608 255 0 0 4 Eq)&&(c9 ng vF uQ fv io 0x8c65294a52 8 Pq))&&((c9 va 1073873088 37094438912 kv 16 16 7 Ps)&&(c9 ie wv pu tg 0 0 5 Pu)))&&((c9 iw 32832 2363904 255 0 0 4 Pw)&&(c9 jo 1350566976 52097714176 gb 528 594 7 Px)))&&((c9 ju 9044160 276480 jm 0 0 6 Qa)&&(c9 pc 9797894336 37094427136 gb 16 16 7 Qb))))&&(((((c9 wB 16391 117452800 jm 0 0 3 Fm)&&(c9 sg 524291 274432 511 0 0 3 Gb))&&((c9 vZ 143294507 589574144 fr lz 0x85252 8 Fo)&&(c9 gy vy 17196646912 tg 0 0 7 Eh)))&&((c9 vi vy 17203200512 im 16 16 8 Ei)&&(c9 ie wv pu tg 0 0 7 Ek)))&&((c9 mv 142770240 wf gb gm 0x2339ce71 8 Es)&&(c9 it 1082802624 40803514368 fv gn 0x1094a94 9 Et))))=true:=by decide +kernel
lemma j3:((((((((c9 jp 9797943616 4378857984 gb gn 0x118ce73 8 Eu)&&(c9 jl 9672245568 38658120192 fv lz 0x84a32 9 Ev))&&((c9 jq 9060800 1325056 gb io 0x846739ce71 8 Kt)&&(c9 jq 9060800 1325056 gb gg 0x46739ce71 8 Ku)))&&((c9 vY 143294656 589576704 fr gm 0x270a4a53 9 Fe)&&(c9 vh 8992588928 19360907776 jm 0 0 6 Ff)))&&((c9 s5 9093568 3422720 ir gn 0x149d250 9 Fg)&&(c9 mg 9076971 vB gc ly ly 8 Ld)))&&(((((c9 mg 9076971 vB gc 528 560 8 Le)&&(c9 um 134791183 wA fv ly 16978 8 Fl))&&((c9 wn 134266893 87298048 im 0 0 5 Fn)&&(c9 qq 1350567285 uO fp gv 0x1294a52a5292 10 Fp)))&&((c9 lv wx wC jd gm 0x2118c630 8 Lf)&&(c9 lv wx wC jd gn 0x118c630 8 Lg)))&&((c9 iy vE qw fv rg 0x8c6339c6738c631 9 Fq)&&(c9 uW 9672753387 qw vK my 0x42318c6318c673 10 Fr))))&&(((((c9 oh 1074282503 6561214464 jd 16 16 9 Ft)&&(c9 vW 268633201 wi kv 0 0 5 Fx))&&((c9 vo 9797943311 6559903744 fr 528 561 7 Fy)&&(c9 uw 10074719353 nj fk io 0x94a5294a52 10 Ga)))&&((c9 mh 8552553 2365952 gb lz 0x9ce93 8 Gc)&&(c9 vk 1342259221 21564231680 ir 16 16 9 Gd)))&&((c9 rl 268633152 wi jm 16 16 5 Gf)&&(c9 nl 402769216 83890688 kv 528 592 7 Gg))))&&(((((c9 tz 277545011 591671296 fr lz 0xa4633 9 Gh)&&(c9 vd 8992702494 23722991616 gc 0 0 6 Gm))&&((c9 qx 8993226782 23730331648 fk kl 0x27194a92a5252 10 Gn)&&(c9 sc 8519744 268288 511 0 0 4 Gu)))&&((c9 wj 403178624 39846400 jm 528 594 7 Gx)&&(c9 lk rf 21558723072 gb gg 0x5294a5251 9 Hm)))&&((c9 mf 9798418624 2200175104 im ly 18035 8 Jx)&&(c9 iy vE qw fv gn 0x128c652 10 Jy))))=true:=by decide +kernel
lemma k6:(((((((c9 ng vF uQ fv gm 0x27394a52 9 Gz)&&((c9 vQ 411796608 576727552 fr gn 0x1394254 9 Ha)&&(c9 sh 9001731200 54263818752 fp 0x10842108421084210 0x118c63295296b4e76 11 Hb)))&&((c9 vt 9663725901 4294971904 wD 16 18 7 Hc)&&(c9 ux 10066330745 52093258240 gc ly 17969 9 Hd)))&&((c9 vz 9044195 276480 kv ly 20050 7 Hf)&&(c9 vp 9663726031 6442463744 0x7fffffffffffff gn 0x148c693 9 Hg)))&&((((c9 po 49472 3412480 jm 16 16 5 Hi)&&((c9 ve rf 21566325248 fr 16 16 10 Hn)&&(c9 ja wy 87298560 gb 16 16 7 Hp)))&&((c9 ua 277349568 591661056 im gn 0x119ce93 8 Hq)&&(c9 vj 1342701568 23745265664 wD 16 17 6 Ht)))&&((c9 uo 134791168 wA kv 16 16 6 Hu)&&(c9 vc 10066853888 23747362816 0x3ffffffffffff 16 17 8 Hv))))&&((((c9 ug 147776 620763136 jm 0 0 5 Hx)&&((c9 jn 8536384 622073856 gb 16 17 7 Hy)&&(c9 sw 1082278208 39276779520 jd 528 561 9 Hz)))&&((c9 uz 1350567232 uO gc gn 0x159ce53 10 Ib)&&(c9 vR 277349760 642779136 im gn 0x1394e71 8 Ij)))&&((c9 jg vA wd im 16 18 8 Iq)&&(c9 uv rf 56455334400 ir 16 16 9 Ir))))&&(((((c9 ri 402883648 553654784 gb ly 19024 7 Iu)&&(c9 si 8992818304 54257527296 fv gn 0x118ca54 9 Iv))&&((c9 vU 277021809 558110720 jd gm 0x2358d291 9 Jb)&&(c9 vS 277037056 626266112 gb ly 20050 7 Jq)))&&((c9 rj 277038400 626268160 fv io 0x9c635ace94 9 Jr)&&(c9 ue 142770281 wf ir gv 0x16b4695aca31 10 Kg)))&&((c9 uY 9806446697 34915752448 wI 16 16 11 Kh)&&(c9 s4 9664249871 6445871104 fr gn 0x118d291 10 Ki))))=true:=by decide +kernel
lemma c5:(((((((l9 ip s7 s3 gc)&&((l9 ix wt wg gb)&&(l9 gj os oq fr)))&&(l9 gf pw jv gc))&&((l9 il ti jv fp)&&(l9 fz lw jh fr)))&&((((l9 ga oe oo fv)&&((l9 gw wu pu im)&&(l9 iq ui uh gb)))&&(l9 fw rv ro fv))&&((l9 b8 jy ni fq)&&(l9 iu tj tk fp))))&&((((l9 ia rz qv fk)&&((l9 iv tf jh fk)&&(l9 jk vH uU ir)))&&(l9 fo ku km fp))&&((l9 gl rt rp fp)&&(l9 gh lm mb fy))))&&((((l9 gi pn pa fk)&&((l9 jj vx uN fk)&&(l9 gr re nj fr)))&&(l9 gp tm sl fr))&&((l9 gq pv pg fk)&&(l9 gu tn sk fk))))=true:=by decide +kernel
lemma e9:((((((((((c4 ip gv s8 8 Ky)&&(c4 ip gv s8 8 Ln))&&(c4 ip gg 0x463294a52 8 Lo))&&(c4 ix 0 0 5 Pn))&&((((c4 gj io 0x9c23294a52 8 Kv)&&(c4 gj gg 0x423294a52 8 Ll))&&(c4 gj gm 0x23294a52 8 Lm))&&(c4 gf 528 560 8 Pt)))&&((((c4 gf gn 0x138ce52 8 Pv)&&(c4 gf ly 16978 8 Py))&&(c4 gf 16 16 8 Pz))&&(c4 gf 16 16 8 Qc)))&&((((c4 gf gn 0x1194a52 8 Qd)&&(c4 ix gm 0x2739ce32 7 Kr))&&(c4 ix 16 17 7 Ks))&&(c4 il gm 0x23184252 9 Lb)))&&(((((((c4 il ly 16978 9 Lc)&&(c4 fz 16 16 8 Eb))&&(c4 fz gg 0x4e719ce32 8 Ec))&&(c4 fz 528 561 8 Ed))&&((((c4 fz 16 16 8 Ee)&&(c4 fz gn 0x1394632 8 Eg))&&(c4 ga 16 16 9 Ej))&&(c4 gw 16 16 8 El)))&&((((c4 ga 16 16 9 Em)&&(c4 ga 16 17 9 En))&&(c4 ga 16 17 9 Eo))&&(c4 ga lz 0xa4e34 9 Er)))&&((((c4 iq ly 20017 8 Ew)&&(c4 iq 16 16 8 Ex))&&(c4 iq 16 16 8 Ey))&&(c4 iq ly 20017 8 Ez))))&&(((((((c4 ga 16 16 9 Fa)&&(c4 fw 16 17 9 Fb))&&(c4 fw io 0x95294a4e33 9 Fc))&&(c4 ga 16 16 9 Fd))&&((((c4 fw wK wJ 9 Kk)&&(c4 fw my 0x4e749d27394633 9 Kl))&&(c4 b8 gz py 14 Fh))&&(c4 gw 16 17 7 Fk)))&&((((c4 gw ly 20082 8 Fs)&&(c4 il kl 0x2318ca5294a93 10 Lh))&&(c4 il gv 0x118ca5294a93 10 Li))&&(c4 iu 16 16 10 Fu)))&&((((c4 iu 16 17 10 Fv)&&(c4 iu 16 17 10 Fw))&&(c4 iu gv 0x12a4a52a5292 10 Fz))&&(c4 ia 16 16 10 Ge))))&&(((((((c4 ia 16 16 10 Gi)&&(c4 ia 16 17 10 Gj))&&(c4 ia 16 17 10 Gk))&&(c4 ia gn 0x1294a93 10 Gl))&&((((c4 iv 16 17 10 Go)&&(c4 iv 16 17 10 Gp))&&(c4 iv 16 17 10 Gq))&&(c4 iv 16 17 10 Gr)))&&((((c4 iv io 0x9ce5294a54 10 Gs)&&(c4 b8 vO vN 14 Gt))&&(c4 jk gg 0x4a94a5290 9 Ko))&&(c4 jk gv 0x14a4a94a5291 9 Lj)))&&((((c4 jk gg 0x4a94a5291 9 Lk)&&(c4 fo vM vL 11 Gw))&&(c4 fo 16 17 11 Jw))&&(c4 fo 16 16 11 Jz))))=true:=by decide +kernel
lemma f1:((((((((c4 fo kl 0x232b5a359c631 11 Ka)&&((c4 b8 lz 0x956b4 14 Gy)&&(c4 b8 gm 0x295ace93 14 He)))&&((((c4 b8 gg 0x52b39ce95 14 Hh)&&(c4 fz gm 0x2b594a92 10 Hj))&&(c4 gl 16 16 11 Hk))&&(c4 gh 16 16 12 Hl)))&&((((c4 gh 16 17 12 Ho)&&(c4 gi kl 0x2d69ce549dab3 11 Hr))&&(c4 gh 16 16 12 Hs))&&(c4 ip gg 0x52319ce74 9 Hw)))&&((((c4 gh rg 0xbca53ad697bdad5 12 Ia)&&(c4 jj 16 16 11 Ic))&&(c4 gh 16 16 12 Id))&&(c4 jj io 0x852529ce94 9 Kw)))&&(((((((c4 jj gg 0x52529ce94 9 Kx)&&(c4 gr 16 17 9 Ie))&&(c4 gr 16 17 9 If))&&(c4 gr 16 17 9 Ig))&&((((c4 gr 16 17 9 Ih)&&(c4 gr gm 0x2929d291 9 Ii))&&(c4 gj 16 16 9 Ik))&&(c4 gj 16 17 9 Il)))&&((((c4 gj 16 17 9 Im)&&(c4 gj 16 17 9 In))&&(c4 gj gg 0x5271a5294 9 Io))&&(c4 gi 16 16 10 Ip)))&&((((c4 gi 16 16 10 Is)&&(c4 gi 16 16 10 It))&&(c4 gi 16 16 10 Iw))&&(c4 gi gg 0x52b5956b1 10 Ix))))&&(((((c4 gp 16 16 9 Iy)&&((c4 gp 16 16 9 Iz)&&(c4 gp gm 0x294a4a92 9 Kp)))&&((((c4 gp gm 0x294a4e92 9 Kq)&&(c4 gl 16 16 10 Ja))&&(c4 gl 16 16 10 Jc))&&(c4 gl 16 17 10 Jd)))&&((((c4 gl 16 18 10 Je)&&(c4 gl gv 0x148d295ad6b5 10 Jf))&&(c4 gq 528 560 10 Jg))&&(c4 gq 528 528 10 Jh)))&&((((c4 fz 16 17 9 Ji)&&(c4 fz 16 17 9 Jj))&&(c4 fz 16 16 9 Jk))&&(c4 fz gg 0x5294a4a50 9 Jl))))&&(((((((c4 fz gm 0x29295294 9 Jm)&&(c4 gq 528 528 10 Jn))&&(c4 gq 528 529 10 Jo))&&(c4 gq my 0x56b594e9485231 10 Km))&&((((c4 gq gg 0x4e9485231 10 Kn)&&(c4 gu 528 529 10 Jp))&&(c4 gu 16 16 10 Js))&&(c4 gu 16 16 10 Jt)))&&((((c4 gu io 0xa5274a52b5 10 Ju)&&(c4 gh ic sf 12 Jv))&&(c4 fw gg 0x4692a56b1 10 Kb))&&(c4 fo 16 16 11 Kc)))&&((((c4 fo 16 16 11 Kd)&&(c4 fo gv 0x1194ad6ace31 11 Ke))&&(c4 fo jf vD 11 Kf))&&(c4 fw gg 0x56339d634 10 Kj))))=true:=by decide +kernel
lemma tE:(!v9 fq lz 0x956b4 14 (l8 b8 jy Gy dm))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 ln 573824 3154432 jm 0 0 5 [] Qj a3)&&(a5 je 557248 vC jm 0 0 5 [] Qk a3))&&(a5 jt 9076928 vB im lz 0x8c631 7 [] Ql a3))&&(a5 kn vA 1058816 tg 0 0 5 [] Pk a3))&&((((a5 nx 573838 3154432 kv 16 16 6 [] Pl a3)&&(a5 mz 32841 4608 255 0 0 4 [] Ep dm))&&(a5 ms 277546112 574629888 gb lz 0x94a31 7 [] Gv dq))&&(a5 ip s7 s3 gc gv s8 8 [] Ky dq)))&&((((a5 ip s7 s3 gc gv s8 8 [fs] Ln dt)&&(a5 ip s7 s3 gc gg 0x463294a52 8 [fs,fj] Lo a3))&&(a5 po 49472 3412480 jm 0 0 4 [] Ef a3))&&(a5 ja wy 87298560 gb 528 560 6 [] Pm a3)))&&((((a5 ib 8552512 2365952 jm 0 0 6 [] Pr dm)&&(a5 ot ww wz fr gm 0x23194a50 8 [] Kz dq))&&(a5 ot ww wz fr gn 0x1194a50 8 [fs] La a3))&&(a5 ix wt wg gb 0 0 5 [] Pn a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 ij 557259 vC gb 16 16 6 [] Po a3)&&(a5 jg vA wd im 16 16 6 [] Pp a3))&&(a5 kz 540679 1323008 jm 0 0 5 [] Fi dn))&&(a5 ij 557259 vC gb 16 17 7 [] Fj dn))&&((((a5 js 49472 4608 255 0 0 4 [] Eq dm)&&(a5 gj os oq fr io 0x9c23294a52 8 [] Kv dm))&&(a5 gj os oq fr gg 0x423294a52 8 [4032] Ll dq))&&(a5 gj os oq fr gm 0x23294a52 8 [4032,fs] Lm a3)))&&((((a5 va 1073873088 37094438912 kv 16 16 7 [] Ps dx)&&(a5 gf pw jv gc 528 560 8 [] Pt dw))&&(a5 ie wv pu tg 0 0 5 [] Pu dm))&&(a5 iw 32832 2363904 255 0 0 4 [] Pw dm)))&&((((a5 gf pw jv gc gn 0x138ce52 8 [fg] Pv dt)&&(a5 jo 1350566976 52097714176 gb 528 594 7 [] Px dm))&&(a5 gf pw jv gc ly 16978 8 [fj,fg] Py dp))&&(a5 gf pw jv gc 16 16 8 [fm,fj,fg] Pz ea)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 ju 9044160 276480 jm 0 0 6 [] Qa dm)&&(a5 pc 9797894336 37094427136 gb 16 16 7 [] Qb dm))&&(a5 gf pw jv gc 16 16 8 [fu,fm,fj,fg] Qc dy))&&(a5 gf pw jv gc gn 0x1194a52 8 [fu,fm,fj,fh,fg] Qd a3))&&((((a5 wB 16391 117452800 jm 0 0 3 [] Fm dn)&&(a5 sg 524291 274432 511 0 0 3 [] Gb dr))&&(a5 ix wt wg gb gm 0x2739ce32 7 [] Kr dr))&&(a5 ix wt wg gb 16 17 7 [fm] Ks dn)))&&((((a5 vZ 143294507 589574144 fr lz 0x85252 8 [] Fo dn)&&(a5 il ti jv fp gm 0x23184252 9 [] Lb dn))&&(a5 il ti jv fp ly 16978 9 [63] Lc a3))&&(a5 fz lw jh fr 16 16 8 [] Eb dw)))&&((((a5 fz lw jh fr gg 0x4e719ce32 8 [fg] Ec dt)&&(a5 fz lw jh fr 528 561 8 [fj,fg] Ed dp))&&(a5 fz lw jh fr 16 16 8 [fm,fj,fg] Ee dy))&&(a5 fz lw jh fr gn 0x1394632 8 [fm,fj,fh,fg] Eg a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 gy vy 17196646912 tg 0 0 7 [] Eh dv)&&(a5 vi vy 17203200512 im 16 16 8 [] Ei dv))&&(a5 ga oe oo fv 16 16 9 [] Ej em))&&(a5 ie wv pu tg 0 0 7 [] Ek dz))&&((((a5 gw wu pu im 16 16 8 [] El dz)&&(a5 ga oe oo fv 16 16 9 [fu] Em eg))&&(a5 ga oe oo fv 16 17 9 [fx,fu] En eu))&&(a5 ga oe oo fv 16 17 9 [ik,fx,fu] Eo ef)))&&((((a5 mv 142770240 wf gb gm 0x2339ce71 8 [] Es dm)&&(a5 it 1082802624 40803514368 fv gn 0x1094a94 9 [] Et dp))&&(a5 jp 9797943616 4378857984 gb gn 0x118ce73 8 [] Eu dm))&&(a5 jl 9672245568 38658120192 fv lz 0x84a32 9 [] Ev dp)))&&((((a5 iq ui uh gb ly 20017 8 [] Ew fc)&&(a5 iq ui uh gb 16 16 8 [fl] Ex ez))&&(a5 iq ui uh gb 16 16 8 [fh,fl] Ey eg))&&(a5 iq ui uh gb ly 20017 8 [fm,fh,fl] Ez ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 ga oe oo fv 16 16 9 [] Fa ds)&&(a5 fw rv ro fv 16 17 9 [fh] Fb ei))&&(a5 jq 9060800 1325056 gb io 0x846739ce71 8 [] Kt ei))&&(a5 jq 9060800 1325056 gb gg 0x46739ce71 8 [fj] Ku dm))&&((((a5 ga oe oo fv 16 16 9 [] Fd dm)&&(a5 vY 143294656 589576704 fr gm 0x270a4a53 9 [] Fe dm))&&(a5 vh 8992588928 19360907776 jm 0 0 6 [] Ff dv))&&(a5 s5 9093568 3422720 ir gn 0x149d250 9 [] Fg dm)))&&((((a5 mg 9076971 vB gc ly ly 8 [] Ld dn)&&(a5 mg 9076971 vB gc 528 560 8 [63] Le a3))&&(a5 gw wu pu im 16 17 7 [] Fk dn))&&(a5 um 134791183 wA fv ly 16978 8 [] Fl dn)))&&((((a5 wn 134266893 87298048 im 0 0 5 [] Fn dn)&&(a5 gw wu pu im ly 20082 8 [] Fs dr))&&(a5 il ti jv fp kl 0x2318ca5294a93 10 [] Lh dr))&&(a5 il ti jv fp gv 0x118ca5294a93 10 [fm] Li dn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 lv wx wC jd gm 0x2118c630 8 [] Lf dn)&&(a5 lv wx wC jd gn 0x118c630 8 [63] Lg a3))&&(a5 iy vE qw fv rg 0x8c6339c6738c631 9 [] Fq a3))&&(a5 uW 9672753387 qw vK my 0x42318c6318c673 10 [] Fr a3))&&((((a5 oh 1074282503 6561214464 jd 16 16 9 [] Ft dr)&&(a5 iu tj tk fp 16 16 10 [] Fu eh))&&(a5 iu tj tk fp 16 17 10 [fj] Fv ed))&&(a5 iu tj tk fp 16 17 10 [ft,fj] Fw dr)))&&((((a5 vW 268633201 wi kv 0 0 5 [] Fx dn)&&(a5 vo 9797943311 6559903744 fr 528 561 7 [] Fy dn))&&(a5 uw 10074719353 nj fk io 0x94a5294a52 10 [] Ga dn))&&(a5 mh 8552553 2365952 gb lz 0x9ce93 8 [] Gc dr)))&&((((a5 vk 1342259221 21564231680 ir 16 16 9 [] Gd dr)&&(a5 ia rz qv fk 16 16 10 [] Ge er))&&(a5 rl 268633152 wi jm 16 16 5 [] Gf dm))&&(a5 nl 402769216 83890688 kv 528 592 7 [] Gg dm)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 tz 277545011 591671296 fr lz 0xa4633 9 [] Gh ek)&&(a5 ia rz qv fk 16 16 10 [fg] Gi ep))&&(a5 ia rz qv fk 16 17 10 [fh,fg] Gj ed))&&(a5 ia rz qv fk 16 17 10 [ft,fh,fg] Gk dr))&&((((a5 vd 8992702494 23722991616 gc 0 0 6 [] Gm dn)&&(a5 iv tf jh fk 16 17 10 [] Go ep))&&(a5 iv tf jh fk 16 17 10 [fh] Gp er))&&(a5 iv tf jh fk 16 17 10 [fh,fg] Gq eh)))&&((((a5 iv tf jh fk 16 17 10 [fj,fh,fg] Gr dr)&&(a5 sc 8519744 268288 511 0 0 4 [] Gu dm))&&(a5 jk vH uU ir gg 0x4a94a5290 9 [] Ko el))&&(a5 jk vH uU ir gv 0x14a4a94a5291 9 [fg] Lj ef)))&&((((a5 wj 403178624 39846400 jm 528 594 7 [] Gx et)&&(a5 fo ku km fp 16 17 11 [fh,fg] Jw en))&&(a5 mf 9798418624 2200175104 im ly 18035 8 [] Jx dz))&&(a5 iy vE qw fv gn 0x128c652 10 [] Jy eo)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 fo ku km fp 16 16 11 [fj,fh,fg] Jz fa)&&(a5 ng vF uQ fv gm 0x27394a52 9 [] Gz ds))&&(a5 vQ 411796608 576727552 fr gn 0x1394254 9 [] Ha ds))&&(a5 vt 9663725901 4294971904 wD 16 18 7 [] Hc dr))&&((((a5 ux 10066330745 52093258240 gc ly 17969 9 [] Hd ek)&&(a5 vz 9044195 276480 kv ly 20050 7 [] Hf dr))&&(a5 po 49472 3412480 jm 16 16 5 [] Hi dm))&&(a5 gl rt rp fp 16 16 11 [] Hk ec)))&&((((a5 gh lm mb fy 16 16 12 [] Hl ec)&&(a5 ve rf 21566325248 fr 16 16 10 [] Hn dv))&&(a5 gh lm mb fy 16 17 12 [fg] Ho dv))&&(a5 ja wy 87298560 gb 16 16 7 [] Hp dm)))&&((((a5 ua 277349568 591661056 im gn 0x119ce93 8 [] Hq dv)&&(a5 gh lm mb fy 16 16 12 [fl,fg] Hs ej))&&(a5 vj 1342701568 23745265664 wD 16 17 6 [] Ht ds))&&(a5 uo 134791168 wA kv 16 16 6 [] Hu dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 vc 10066853888 23747362816 0x3ffffffffffff 16 17 8 [] Hv du)&&(a5 ug 147776 620763136 jm 0 0 5 [] Hx du))&&(a5 jn 8536384 622073856 gb 16 17 7 [] Hy du))&&(a5 jj vx uN fk 16 16 11 [] Ic dz))&&((((a5 gh lm mb fy 16 16 12 [fj,fh,fl,fg] Id dz)&&(a5 jj vx uN fk io 0x852529ce94 9 [] Kw du))&&(a5 jj vx uN fk gg 0x52529ce94 9 [fj] Kx dq))&&(a5 gr re nj fr 16 17 9 [] Ie el)))&&((((a5 gr re nj fr 16 17 9 [fg] If es)&&(a5 gr re nj fr 16 17 9 [fl,fg] Ig ef))&&(a5 gr re nj fr 16 17 9 [fm,fl,fg] Ih ex))&&(a5 vR 277349760 642779136 im gn 0x1394e71 8 [] Ij el)))&&((((a5 gj os oq fr 16 16 9 [] Ik el)&&(a5 gj os oq fr 16 17 9 [fg] Il ei))&&(a5 gj os oq fr 16 17 9 [fj,fg] Im es))&&(a5 gj os oq fr 16 17 9 [fj,fl,fg] In ey)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 gi pn pa fk 16 16 10 [] Ip eb)&&(a5 uv rf 56455334400 ir 16 16 9 [] Ir ec))&&(a5 gi pn pa fk 16 16 10 [fl] Is ec))&&(a5 gi pn pa fk 16 16 10 [fh,fl,fg] It du))&&((((a5 ri 402883648 553654784 gb ly 19024 7 [] Iu dm)&&(a5 si 8992818304 54257527296 fv gn 0x118ca54 9 [] Iv dm))&&(a5 gi pn pa fk 16 16 10 [] Iw dp))&&(a5 gp tm sl fr 16 16 9 [] Iy em)))&&((((a5 gp tm sl fr 16 16 9 [fs,fu] Iz ef)&&(a5 gp tm sl fr gm 0x294a4a92 9 [4032,fs,fu] Kp eg))&&(a5 gl rt rp fp 16 16 10 [] Ja dy))&&(a5 gl rt rp fp 16 16 10 [fh,fg] Jc dv)))&&((((a5 gl rt rp fp 16 17 10 [] Jd dp)&&(a5 gl rt rp fp 16 18 10 [fm,fh,fl,fg] Je du))&&(a5 gq pv pg fk 528 560 10 [] Jg dw))&&(a5 gq pv pg fk 528 528 10 [fg] Jh dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((a5 fz lw jh fr 16 17 9 [] Ji du)&&((a5 fz lw jh fr 16 17 9 [fs] Jj ew)&&(a5 fz lw jh fr 16 16 9 [fx,fs] Jk en)))&&((((a5 fz lw jh fr gg 0x5294a4a50 9 [] Jl dm)&&(a5 gq pv pg fk 528 528 10 [fh,fg] Jn dt))&&(a5 gq pv pg fk 528 529 10 [fj,fh,fg] Jo dp))&&(a5 gq pv pg fk gg 0x4e9485231 10 [fs,fm,fj,fh,fg] Kn a3)))&&((((a5 gu tn sk fk 528 529 10 [] Jp dw)&&(a5 vS 277037056 626266112 gb ly 20050 7 [] Jq dv))&&(a5 gu tn sk fk 16 16 10 [fg] Js dv))&&(a5 gu tn sk fk 16 16 10 [fl,fg] Jt du)))&&((((a5 fo ku km fp 16 16 11 [fh,fg] Kc ev)&&(a5 fo ku km fp 16 16 11 [fj,fh,fg] Kd fb))&&(a5 uY 9806446697 34915752448 wI 16 16 11 [] Kh dr))&&(a5 fw rv ro fv gg 0x56339d634 10 [] Kj et)))=true:=by decide +kernel
lemma s0:c7 ln 5:=t4 (O (J (J j2))) a4 (J (J p6))
lemma s1:c7 s6 5:=d6 (Y (O (J (J (J a9)))) (b9 s0))
lemma i4:c7 ju 5:=d6 (Y (N (J (J (J a9)))) (b9 s0))
lemma m7:c7 je 5:=t4 (N (J (J j2))) a4 (E (J p6))
lemma S3:c7 ib 5:=d6 (Y (O (E (J (J a9)))) (b9 m7))
lemma r6:c7 jt 7:=t4 (O (E (J j2))) (F s1 (F i4 (F S3 (F m7 a4)))) (G (J p6))
lemma Bs:c7 sr 7:=d6 (Y (N (E (J (J a9)))) (b9 r6))
lemma Bt:c7 ud 7:=d6 (Y (O (G (J (J a9)))) (b9 r6))
lemma Bu:c7 ss 7:=d6 (Y (N (G (J (J a9)))) (b9 r6))
lemma S4:c7 md 7:=d6 (Y (O (I (J (J a9)))) (b9 r6))
lemma tG:c7 28360312448 7:=d6 (Y (N (I (J (J a9)))) (b9 r6))
lemma tH:c7 988286592 7:=d6 (Y (O (J (E (J a9)))) (b9 r6))
lemma B1:c7 la 7:=d6 (Y (N (J (E (J a9)))) (b9 r6))
lemma B2:c7 iz 5:=d6 (Y (O (E (E (J a9)))) (b9 s0))
lemma x6:c7 ji 5:=d6 (Y (N (E (E (J a9)))) (b9 s0))
lemma x7:c7 jw 5:=d6 (Y (O (G (E (J a9)))) (b9 m7))
lemma B3:c7 kn 5:=t4 (N (E (J j2))) a4 (I (J p6))
lemma Be:c7 s2 5:=d6 (Y (N (G (E (J a9)))) (b9 B3))
lemma Bf:c7 gy 5:=d6 (Y (O (I (E (J a9)))) (b9 B3))
lemma x8:c7 nx 6:=t4 (O (G (J j2))) (F s0 a4) (J (E p6))
lemma Bg:c7 nl 6:=d6 (Y (N (I (E (J a9)))) (b9 x8))
lemma Bh:c7 np 6:=d6 (Y (O (J (G (J a9)))) (b9 x8))
lemma K7:c7 mt 5:=d6 (Y (N (J (G (J a9)))) (b9 s0))
lemma G1:c7 mu 5:=d6 (Y (O (E (G (J a9)))) (b9 s0))
lemma p5:U mz dm 4:=d7 (N (G (J j2))) a4 (E (E p6))
lemma C7:U og dq 4:=Y (N (E (G (J a9)))) p5
lemma Aj:U ul dq 4:=Y (O (G (G (J a9)))) p5
lemma R3:U ms dq 7:=d7 (O (I (J j2))) (F (a8 4079 K7) (F (a8 4079 G1) (F C7 (F Aj a4)))) (G (E p6))
lemma K3:U jp dq 7:=Y (N (G (G (J a9)))) R3
lemma K4:U jx dq 4:=Y (O (I (G (J a9)))) p5
lemma sF:Z ip dq 8 []:=c8 (c6 (J (J c5)) (J (J (J e9)))) (F (a8 4079 B2) (F (a8 4079 x6) (F (a8 4079 x7) (F (a8 4079 Be) (F (a8 4079 Bf) (F (a8 4079 Bg) (F (a8 4079 Bh) (F K3 (F K4 a4))))))))) (I (E p6))
lemma Nw:U lk dt 7:=Y (N (I (G (J a9)))) R3
lemma Ow:U ll dt 4:=Y (O (J (I (J a9)))) p5
lemma tB:Z ip dt 8 [fs]:=c8 (c6 (J (J c5)) (E (J (J e9)))) (F (a8 3839 B2) (F (a8 3839 x6) (F (a8 3839 x7) (F (a8 3839 Be) (F (a8 3839 Bf) (F (a8 3839 Bg) (F (a8 3839 Bh) (F Nw (F Ow a4))))))))) (J (G p6))
lemma tC:Z ip a3 8 [fs,fj]:=c8 (c6 (J (J c5)) (G (J (J e9)))) (F (b9 B2) (F (b9 x6) (F (b9 x7) (F (b9 Be) (F (b9 Bf) (F (b9 Bg) (F (b9 Bh) a4))))))) (E (G p6))
lemma sG:Z ip a3 8 [fs]:=d4 fj (N (J (I (J a9)))) tB (d0 (O (E (I (J a9)))) tC)
lemma sH:Z ip a3 8 []:=d4 fs (N (E (I (J a9)))) sF (d0 (O (G (I (J a9)))) sG)
lemma tI:c7 ip 8:=d6 (j4 sH)
lemma Bi:c7 ov 5:=d6 (Y (N (G (I (J a9)))) (b9 m7))
lemma Q0:c7 po 4:=t4 (N (I (J j2))) a4 (G (G p6))
lemma x9:c7 ja 6:=t4 (O (J (E j2))) (F x6 (F Q0 a4)) (I (G p6))
lemma o2:U ib dm 6:=d7 (N (J (E j2))) a4 (J (I p6))
lemma Op:U ov dq 6:=Y (O (I (I (J a9)))) o2
lemma sI:Z ot dq 8 []:=c8 (O (E (E j2))) (F (a8 4079 B1) (F (a8 4079 x6) (F (a8 4079 m7) (F (a8 4079 Bi) (F (a8 4079 x9) (F Op a4)))))) (E (I p6))
lemma sJ:Z ot a3 8 [fs]:=c8 (N (E (E j2))) (F (b9 B1) (F (b9 x6) (F (b9 m7) (F (b9 Bi) (F (b9 x9) a4))))) (G (I p6))
lemma sK:Z ot a3 8 []:=d4 fs (N (E (I (J a9)))) sI (d0 (O (G (I (J a9)))) sJ)
lemma tJ:c7 ot 8:=d6 (j4 sK)
lemma tK:c7 46903767040 8:=d6 (Y (N (I (I (J a9)))) (b9 tJ))
lemma B4:c7 kg 5:=d6 (Y (O (J (J (E a9)))) (b9 m7))
lemma Bj:c7 uk 5:=d6 (Y (N (J (J (E a9)))) (b9 m7))
lemma tL:c7 ix 5:=t4 (c6 (O (E (J c5))) (I (J (J e9)))) a4 (I (I p6))
lemma C9:c7 ij 6:=t4 (O (G (E j2))) (F m7 a4) (J (J p7))
lemma G2:c7 jg 6:=t4 (N (G (E j2))) (F B3 a4) (E (J p7))
lemma r4:U kz dn 5:=d7 (O (I (E j2))) a4 (G (J p7))
lemma Z4:U wG dn 5:=Y (O (E (J (E a9)))) r4
lemma m6:U ij dn 7:=d7 (N (I (E j2))) (F Z4 a4) (I (J p7))
lemma An:U uj dm 7:=Y (N (E (J (E a9)))) m6
lemma j0:U js dm 4:=d7 (O (J (G j2))) a4 (J (E p7))
lemma C5:U nt dm 4:=Y (O (G (J (E a9)))) j0
lemma rZ:Z gj dm 8 []:=c8 (c6 (N (E (J c5))) (J (E (J e9)))) (F (a8 4093 B3) (F (a8 4093 B4) (F (a8 4093 K7) (F (a8 4093 G1) (F (a8 4093 Bj) (F (a8 4093 G2) (F An (F C5 a4)))))))) (E (E p7))
lemma sZ:Z gj dq 8 [4032]:=c8 (c6 (N (E (J c5))) (E (E (J e9)))) (F (a8 4079 B3) (F (a8 4079 B4) (F (a8 4079 K7) (F (a8 4079 G1) (F (a8 4079 Bj) (F (a8 4079 G2) (F R3 a4))))))) (G (E p7))
lemma tA:Z gj a3 8 [4032,fs]:=c8 (c6 (N (E (J c5))) (G (E (J e9)))) (F (b9 B3) (F (b9 B4) (F (b9 K7) (F (b9 G1) (F (b9 Bj) (F (b9 G2) a4)))))) (I (E p7))
lemma sA:Z gj a3 8 [4032]:=d4 fs (N (E (I (J a9)))) sZ (d0 (N (G (J (E a9)))) tA)
lemma sB:Z gj a3 8 []:=d4 4032 (O (I (J (E a9)))) rZ (d0 (N (I (J (E a9)))) sA)
lemma Qe:c7 gj 8:=d6 (j4 sB)
lemma Bk:c7 nh 8:=d6 (Y (O (J (E (E a9)))) (b9 Qe))
lemma Bl:c7 su 5:=d6 (Y (N (J (E (E a9)))) (b9 s0))
lemma Qf:c7 vg 5:=d6 (Y (O (E (E (E a9)))) (b9 m7))
lemma tM:c7 qy 5:=d6 (Y (N (E (E (E a9)))) (b9 m7))
lemma Qg:c7 pp 5:=d6 (Y (O (G (E (E a9)))) (b9 s0))
lemma tN:c7 oz 5:=d6 (Y (N (G (E (E a9)))) (b9 m7))
lemma tO:c7 61083975680 6:=d6 (Y (O (I (E (E a9)))) (b9 C9))
lemma tP:c7 54539264000 6:=d6 (Y (N (I (E (E a9)))) (b9 x9))
set_option maxHeartbeats 0 in
lemma tF:a5 ng vF uQ fv io 0x8c65294a52 8 [] Pq a3=true:=by decide +kernel
lemma tQ:c7 ng 8:=t4 (N (J (G j2))) (F K7 (F Bl (F Qf (F tM (F Qg (F tN (F tO (F tP a4)))))))) tF
lemma Bm:c7 lj 6:=d6 (Y (O (J (G (E a9)))) (b9 C9))
lemma K8:c7 pk 6:=d6 (Y (N (J (G (E a9)))) (b9 x8))
lemma tR:U 37581109440 dx 6:=Y (O (E (G (E a9)))) o2
lemma tS:U va dx 7:=d7 (O (E (G j2))) (F tR a4) (J (G p7))
lemma tT:U 49085153280 dw 7:=Y (N (E (G (E a9)))) tS
lemma Qh:U me dw 6:=Y (O (G (G (E a9)))) o2
lemma tU:Z gf dw 8 []:=c8 (c6 (G (J c5)) (I (E (J e9)))) (F tT (F Qh a4)) (E (G p7))
lemma tV:U ie dm 5:=d7 (N (E (G j2))) a4 (G (G p7))
lemma Bn:c7 me 5:=d6 (Y (N (G (G (E a9)))) (b9 m7))
lemma Ox:U pl dt 4:=Y (O (I (G (E a9)))) p5
lemma Qi:c7 ph 6:=d6 (Y (N (I (G (E a9)))) (b9 x9))
lemma l6:U iw dm 4:=d7 (O (G (G j2))) a4 (I (G p7))
lemma J1:U nf dt 4:=Y (O (J (I (E a9)))) l6
lemma tW:Z gf dt 8 [fg]:=c8 (c6 (G (J c5)) (J (G (J e9)))) (F (a8 3839 B2) (F (a8 3839 Bn) (F Ox (F (a8 3839 Qi) (F J1 a4))))) (J (I p7))
lemma tX:U ie dp 5:=Y (N (J (I (E a9)))) tV
lemma tY:U 51552193536 dm 4:=Y (O (E (I (E a9)))) l6
lemma K9:U rq dm 4:=Y (N (E (I (E a9)))) l6
lemma G3:U jo dm 7:=d7 (N (G (G j2))) (F tY (F K9 a4)) (E (I p7))
lemma Bo:U sq dp 7:=Y (O (G (I (E a9)))) G3
lemma tZ:Z gf dp 8 [fj,fg]:=c8 (c6 (G (J c5)) (E (G (J e9)))) (F (a8 4031 B2) (F tX (F Bo a4))) (G (I p7))
lemma uA:U qt ea 7:=Y (N (G (I (E a9)))) G3
lemma uB:Z gf ea 8 [fm,fj,fg]:=c8 (c6 (G (J c5)) (G (G (J e9)))) (F uA a4) (I (I p7))
lemma r5:U ju dm 6:=d7 (O (I (G j2))) a4 (J (J p8))
lemma uC:U 11995710144 dm 6:=Y (O (I (I (E a9)))) r5
lemma S2:U pc dm 7:=d7 (N (I (G j2))) (F uC a4) (E (J p8))
lemma uD:U ph dy 7:=Y (N (I (I (E a9)))) S2
lemma uE:Z gf dy 8 [fu,fm,fj,fg]:=c8 (c6 (G (J c5)) (I (G (J e9)))) (F uD a4) (G (J p8))
lemma G4:c7 nm 5:=d6 (Y (O (J (J (G a9)))) (b9 m7))
lemma Bp:c7 sv 5:=d6 (Y (N (J (J (G a9)))) (b9 m7))
lemma uF:Z gf a3 8 [fu,fm,fj,fh,fg]:=c8 (c6 (G (J c5)) (J (I (J e9)))) (F (b9 Bn) (F (b9 B2) (F (b9 G4) (F (b9 Bp) (F (b9 Qi) a4))))) (I (J p8))
lemma uG:Z gf a3 8 [fu,fm,fj,fg]:=d4 fh (O (E (J (G a9)))) uE (d0 (N (E (J (G a9)))) uF)
lemma uH:Z gf a3 8 [fm,fj,fg]:=d4 fu (O (G (J (G a9)))) uB (d0 (N (G (J (G a9)))) uG)
lemma uI:Z gf a3 8 [fj,fg]:=d4 fm (O (I (J (G a9)))) tZ (d0 (N (I (J (G a9)))) uH)
lemma uJ:Z gf a3 8 [fg]:=d4 fj (N (J (I (J a9)))) tW (d0 (O (J (E (G a9)))) uI)
lemma uK:Z gf a3 8 []:=d4 fg (N (J (E (G a9)))) tU (d0 (O (E (E (G a9)))) uJ)
lemma D0:c7 gf 8:=d6 (j4 uK)
lemma Mi:U wo dn 5:=Y (N (E (E (G a9)))) r4
lemma bK:U wB dn 3:=d7 (O (J (I j2))) a4 (J (E p8))
lemma bM:U 587345955 dn 3:=Y (O (G (E (G a9)))) bK
lemma Y0:c7 uf 4:=d6 (Y (N (G (E (G a9)))) (b9 Q0))
lemma J7:U rm dn 5:=Y (O (I (E (G a9)))) r4
lemma C6:U sg dr 3:=d7 (N (J (I j2))) a4 (E (E p8))
lemma Na:U 2396169 dr 3:=Y (N (I (E (G a9)))) C6
lemma Oi:U wh dr 3:=Y (O (J (G (G a9)))) C6
lemma Pa:U we dr 3:=Y (N (J (G (G a9)))) C6
lemma Pb:U wq dr 3:=Y (O (E (G (G a9)))) C6
lemma rT:Z ix dr 7 []:=c8 (c6 (O (E (J c5))) (E (I (J e9)))) (F (a8 4030 Y0) (F (b5 (N (E (G (G a9)))) J7) (F Na (F Oi (F Pa (F Pb a4)))))) (G (E p8))
lemma rU:Z ix dn 7 [fm]:=c8 (c6 (O (E (J c5))) (G (I (J e9)))) (F J7 a4) (I (E p8))
lemma rV:Z ix dn 7 []:=d4 fm (O (G (G (G a9)))) rT (d0 (N (G (G (G a9)))) rU)
lemma B0:U ix dn 7:=j4 rV
lemma bO:U vZ dn 8:=d7 (O (E (I j2))) (F Mi (F Z4 (F bM (F B0 a4)))) (J (G p8))
lemma Z9:U sp dn 8:=Y (O (I (G (G a9)))) bO
lemma Q9:U qu dn 7:=Y (N (I (G (G a9)))) m6
lemma J6:U pf dn 7:=Y (O (J (I (G a9)))) m6
lemma sL:Z il dn 9 []:=c8 (c6 (O (I (J c5))) (I (I (J e9)))) (F (a8 4094 Bm) (F (a8 4094 K8) (F (a8 4094 D0) (F Z9 (F Q9 (F J6 a4)))))) (E (G p8))
lemma sM:Z il a3 9 [63]:=c8 (c6 (O (I (J c5))) (J (J (E e9)))) (F (b9 Bm) (F (b9 K8) (F (b9 D0) a4))) (G (G p8))
lemma sN:Z il a3 9 []:=d4 63 (N (J (I (G a9)))) sL (d0 (O (E (I (G a9)))) sM)
lemma uL:c7 il 9:=d6 (j4 sN)
lemma uM:c7 65446874940 9:=d6 (Y (N (E (I (G a9)))) (b9 uL))
lemma P8:c7 kh 5:=d6 (Y (O (G (I (G a9)))) (b9 m7))
lemma Yi:c7 ri 6:=d6 (Y (N (G (I (G a9)))) (b9 C9))
lemma Lp:U jn dw 7:=Y (O (I (I (G a9)))) S2
lemma Yj:Z fz dw 8 []:=c8 (c6 (N (I (J c5))) (E (J (E e9)))) (F Lp a4) (I (G p8))
lemma P9:U tr dt 4:=Y (N (I (I (G a9)))) l6
lemma E9:c7 jn 6:=d6 (Y (O (J (J (I a9)))) (b9 x9))
lemma S0:U nv dt 4:=Y (N (J (J (I a9)))) j0
lemma F6:U kk dt 4:=Y (O (E (J (I a9)))) j0
lemma Yk:Z fz dt 8 [fg]:=c8 (c6 (N (I (J c5))) (G (J (E e9)))) (F (a8 3839 x6) (F (a8 3839 x9) (F J1 (F P9 (F (a8 3839 E9) (F S0 (F F6 a4))))))) (J (I p8))
lemma Yl:U kd dp 6:=Y (N (E (J (I a9)))) o2
lemma Lq:U ib dp 6:=Y (O (G (J (I a9)))) o2
lemma Ym:Z fz dp 8 [fj,fg]:=c8 (c6 (N (I (J c5))) (I (J (E e9)))) (F Yl (F Lq a4)) (E (I p8))
lemma Yn:U ja dy 7:=Y (N (G (J (I a9)))) S2
lemma Yo:Z fz dy 8 [fm,fj,fg]:=c8 (c6 (N (I (J c5))) (J (E (E e9)))) (F Yn a4) (G (I p8))
lemma F0:c7 kd 5:=d6 (Y (O (I (J (I a9)))) (b9 m7))
lemma Yp:Z fz a3 8 [fm,fj,fh,fg]:=c8 (c6 (N (I (J c5))) (E (E (E e9)))) (F (b9 S3) (F (b9 E9) (F (b9 x9) (F (b9 F0) (F (b9 Y0) a4))))) (I (I p8))
lemma Yq:Z fz a3 8 [fm,fj,fg]:=d4 fh (O (E (J (G a9)))) Yo (d0 (N (I (J (I a9)))) Yp)
lemma Yr:Z fz a3 8 [fj,fg]:=d4 fm (O (I (J (G a9)))) Ym (d0 (N (I (J (G a9)))) Yq)
lemma Ys:Z fz a3 8 [fg]:=d4 fj (N (J (I (J a9)))) Yk (d0 (O (J (E (G a9)))) Yr)
lemma Yt:Z fz a3 8 []:=d4 fg (N (J (E (G a9)))) Yj (d0 (O (E (E (G a9)))) Ys)
lemma J2:c7 fz 8:=d6 (j4 Yt)
lemma Yu:c7 gp 8:=d6 (Y (O (J (E (I a9)))) (b9 J2))
lemma Lr:c7 oy 6:=d6 (Y (N (J (E (I a9)))) (b9 G2))
lemma y8:U gy dv 7:=d7 (N (E (I j2))) a4 (J (J p9))
lemma Yv:U vi dv 8:=d7 (O (G (I j2))) (F y8 a4) (E (J p9))
lemma Yw:U 13962105664 em 8:=Y (O (E (E (I a9)))) Yv
lemma Yx:Z ga em 9 []:=c8 (c6 (J (E c5)) (G (E (E e9)))) (F Yw a4) (G (J p9))
lemma x0:U ie dz 7:=d7 (N (G (I j2))) a4 (I (J p9))
lemma Yy:U gw dz 8:=d7 (c6 (O (E (E c5))) (I (E (E e9)))) (F x0 a4) (J (E p9))
lemma Yz:U 7518056896 eg 8:=Y (N (E (E (I a9)))) Yy
lemma Za:Z ga eg 9 [fu]:=c8 (c6 (J (E c5)) (J (G (E e9)))) (F Yz a4) (E (E p9))
lemma Zb:U 7518056448 eu 7:=Y (O (G (E (I a9)))) x0
lemma Zc:Z ga eu 9 [fx,fu]:=c8 (c6 (J (E c5)) (E (G (E e9)))) (F Zb a4) (G (E p9))
lemma Zd:U 13958697792 ef 7:=Y (N (G (E (I a9)))) y8
lemma Ze:Z ga ef 9 [ik,fx,fu]:=c8 (c6 (J (E c5)) (G (G (E e9)))) (F Zd a4) (I (E p9))
lemma Ls:U px dp 4:=Y (O (I (E (I a9)))) j0
lemma Lt:c7 vu 7:=d6 (Y (N (I (E (I a9)))) (b9 r6))
lemma Ms:c7 vv 5:=d6 (Y (O (J (G (I a9)))) (b9 m7))
lemma Q1:U se dp 4:=Y (N (J (G (I a9)))) j0
set_option maxHeartbeats 0 in
lemma Wp:a5 ga oe oo fv lz 0xa4e34 9 [4032,ik,fx,fu] Er dp=true:=by decide +kernel
lemma Zf:Z ga dp 9 [4032,ik,fx,fu]:=c8 (c6 (J (E c5)) (I (G (E e9)))) (F Ls (F (a8 4031 Lt) (F (a8 4031 Ms) (F Q1 a4)))) Wp
lemma Zg:Z ga dp 9 [ik,fx,fu]:=d4 4032 (O (E (G (I a9)))) Ze (d0 (N (E (G (I a9)))) Zf)
lemma Zh:Z ga dp 9 [fx,fu]:=d4 ik (O (G (G (I a9)))) Zc (d0 (N (G (G (I a9)))) Zg)
lemma Zi:Z ga dp 9 [fu]:=d4 fx (O (I (G (I a9)))) Za (d0 (N (I (G (I a9)))) Zh)
lemma Zj:Z ga dp 9 []:=d4 fu (O (J (I (I a9)))) Yx (d0 (N (J (I (I a9)))) Zi)
lemma Y1:U ga dp 9:=j4 Zj
lemma Zk:U fw dw 9:=Y (O (E (I (I a9)))) Y1
lemma Zl:Z fw dw 9 []:=k8 [] Zk
lemma Lu:U uZ dp 6:=Y (N (E (I (I a9)))) r5
lemma Y2:U sx dp 6:=Y (O (G (I (I a9)))) r5
lemma Q2:U te dm 4:=Y (N (G (I (I a9)))) l6
lemma Lv:U ow dm 4:=Y (O (I (I (I a9)))) l6
lemma Lw:U kd dm 6:=Y (N (I (I (I a9)))) o2
lemma Q3:U mv dm 8:=d7 (O (I (I j2))) (F o2 (F K9 (F l6 (F Q2 (F Lv (F Lw a4)))))) (J (G p9))
lemma Lx:U pd dp 8:=Y (O (J (J (J b6)))) Q3
lemma Ly:U it dp 9:=d7 (N (I (I j2))) (F Ls (F Q1 (F Lu (F Y2 (F Lx a4))))) (E (G p9))
lemma Lz:U fw dy 9:=Y (N (J (J (J b6)))) Ly
lemma Zm:Z fw dy 9 [fg]:=k8 [fg] Lz
lemma Ma:U pe dp 6:=Y (O (E (J (J b6)))) o2
lemma Zn:U rc dm 4:=Y (N (E (J (J b6)))) p5
lemma Zo:U 9663713856 dm 4:=Y (O (G (J (J b6)))) p5
lemma Zp:U iz dm 6:=Y (N (G (J (J b6)))) r5
lemma Q4:U ji dm 6:=Y (O (I (J (J b6)))) r5
lemma Y3:U jp dm 8:=d7 (O (J (J j3))) (F j0 (F Zn (F Zo (F Zp (F Q4 a4))))) (G (G p9))
lemma Mb:U pb dp 8:=Y (N (I (J (J b6)))) Y3
lemma Y4:U jl dp 9:=d7 (N (J (J j3))) (F Lq (F Bo (F Ma (F Mb a4)))) (I (G p9))
lemma Zq:U fw ee 9:=Y (O (J (E (J b6)))) Y4
lemma Zr:Z fw ee 9 [fh,fg]:=k8 [fh,fg] Zq
lemma Y5:U ty ds 6:=Y (N (J (E (J b6)))) o2
lemma Y6:U kh ds 6:=Y (O (E (E (J b6)))) o2
lemma R4:U tb eb 4:=Y (N (E (E (J b6)))) l6
lemma Zs:Z iq fc 8 []:=c8 (c6 (N (E (E c5))) (J (I (E e9)))) (F (b5 (O (G (E (J b6)))) Y5) (F (b5 (O (G (E (J b6)))) Y6) (F (b5 (N (G (E (J b6)))) R4) a4))) (J (I p9))
lemma Zt:U ie ez 7:=Y (O (I (E (J b6)))) x0
lemma Zu:Z iq ez 8 [fl]:=c8 (c6 (N (E (E c5))) (E (I (E e9)))) (F Zt a4) (E (I p9))
lemma Zv:U ie eg 7:=Y (N (I (E (J b6)))) x0
lemma Zw:Z iq eg 8 [fh,fl]:=c8 (c6 (N (E (E c5))) (G (I (E e9)))) (F Zv a4) (G (I p9))
lemma Mc:U ol ds 4:=Y (O (J (G (J b6)))) l6
lemma Zx:Z iq ds 8 [fm,fh,fl]:=c8 (c6 (N (E (E c5))) (I (I (E e9)))) (F Y5 (F Y6 (F Mc a4))) (I (I p9))
lemma Zy:Z iq ds 8 [fh,fl]:=d4 fm (N (J (G (J b6)))) Zw (d0 (O (E (G (J b6)))) Zx)
lemma Zz:Z iq ds 8 [fl]:=d4 fh (N (E (G (J b6)))) Zu (d0 (O (G (G (J b6)))) Zy)
lemma aA:Z iq ds 8 []:=d4 fl (N (G (G (J b6)))) Zs (d0 (O (I (G (J b6)))) Zz)
lemma C4:U iq ds 8:=j4 aA
lemma aB:U 16110120960 ds 8:=Y (N (I (G (J b6)))) C4
lemma aC:U ga ds 9:=d7 (c6 (J (E c5)) (J (J (G e9)))) (F aB a4) (J (J q0))
lemma aD:U fw dq 9:=Y (O (J (I (J b6)))) aC
lemma aE:Z fw dq 9 [ft,fh,fg]:=k8 [ft,fh,fg] aD
lemma aG:Z fw ex 9 []:=k8 [] (b5 (N (J (I (J b6)))) Lz)
lemma Y7:U kn ei 7:=Y (O (E (I (J b6)))) y8
lemma aH:Z fw ei 9 [fh]:=c8 (c6 (G (E c5)) (E (J (G e9)))) (F Y7 a4) (E (J q0))
lemma Q5:U td dm 4:=Y (N (E (I (J b6)))) l6
lemma J3:U nv dm 4:=Y (O (G (I (J b6)))) p5
lemma Q6:U wH dm 4:=Y (N (G (I (J b6)))) j0
lemma Md:U lu dm 6:=Y (O (I (I (J b6)))) o2
set_option maxHeartbeats 0 in
lemma Wq:a5 fw rv ro fv io 0x95294a4e33 9 [fj,fh] Fc dm=true:=by decide +kernel
lemma aI:Z fw dm 9 [fj,fh]:=c8 (c6 (G (E c5)) (G (J (G e9)))) (F (a8 4093 s1) (F (a8 4093 B1) (F (a8 4093 s0) (F Q5 (F C5 (F J3 (F Q6 (F Md a4)))))))) Wq
lemma aJ:Z fw dm 9 [fh]:=d4 fj (N (I (I (J b6)))) aH (d0 (O (J (J (E b6)))) aI)
lemma aK:Z fw dm 9 []:=d4 fh (N (J (J (E b6)))) aG (d0 (O (E (J (E b6)))) aJ)
lemma J4:U fw dm 9:=j4 aK
lemma aL:U fw ds 9:=Y (N (E (J (E b6)))) J4
lemma aM:Z fw ds 9 [fs,ft,fh,fg]:=k8 [fs,ft,fh,fg] aL
lemma Y8:U wF dm 4:=Y (O (G (J (E b6)))) j0
lemma Y9:U ut dm 4:=Y (N (G (J (E b6)))) j0
lemma Z0:U wE dm 6:=Y (O (I (J (E b6)))) r5
lemma rW:Z jq ei 8 []:=c8 (O (E (J j3))) (F (b5 (N (I (J (E b6)))) r5) (F (b5 (N (I (J (E b6)))) C5) (F (b5 (N (I (J (E b6)))) J3) (F (b5 (N (I (J (E b6)))) Q6) (F (b5 (N (I (J (E b6)))) Y8) (F (b5 (N (I (J (E b6)))) Y9) (F (b5 (N (I (J (E b6)))) Z0) (F Y7 a4)))))))) (G (J q0))
lemma rX:Z jq dm 8 [fj]:=c8 (N (E (J j3))) (F r5 (F C5 (F J3 (F Q6 (F Y8 (F Y9 (F Z0 a4))))))) (I (J q0))
lemma rY:Z jq dm 8 []:=d4 fj (N (I (I (J b6)))) rW (d0 (O (J (E (E b6)))) rX)
lemma Q7:U jq dm 8:=j4 rY
lemma aO:U 16106189760 dm 8:=Y (N (J (E (E b6)))) Q7
lemma aP:U ga dm 9:=d7 (c6 (J (E c5)) (I (J (G e9)))) (F aO a4) (J (E q0))
lemma aQ:U fw dx 9:=Y (O (E (E (E b6)))) aP
lemma aR:Z fw dx 9 [fx,fs,ft,fh,fg]:=k8 [fx,fs,ft,fh,fg] aQ
lemma aS:Z fw dm 9 [ik,fx,fs,ft,fh,fg]:=k8 [ik,fx,fs,ft,fh,fg] J4
lemma Me:c7 wc 4:=d6 (Y (N (E (E (E b6)))) (b9 Q0))
lemma Q8:c7 ou 5:=d6 (Y (O (G (E (E b6)))) (b9 m7))
lemma Mf:c7 pt 4:=d6 (Y (N (G (E (E b6)))) (b9 Q0))
lemma J5:c7 ru 5:=d6 (Y (O (I (E (E b6)))) (b9 m7))
lemma Z1:c7 lu 5:=d6 (Y (N (I (E (E b6)))) (b9 m7))
lemma Oy:U nt dt 4:=Y (O (J (G (E b6)))) p5
set_option maxHeartbeats 0 in
lemma Ya:a5 fw rv ro fv wK wJ 9 [4032,ik,fx,fs,ft,fh,fg] Kk dt=true:=by decide +kernel
lemma rK:Z fw dt 9 [4032,ik,fx,fs,ft,fh,fg]:=c8 (c6 (G (E c5)) (J (E (G e9)))) (F (a8 3839 B3) (F (a8 3839 B1) (F (a8 3839 Bt) (F (a8 3839 G2) (F (a8 3839 s0) (F (a8 3839 s1) (F (a8 3839 Me) (F (a8 3839 Q8) (F (a8 3839 Mf) (F (a8 3839 J5) (F (a8 3839 Z1) (F P9 (F F6 (F S0 (F Oy a4))))))))))))))) Ya
set_option maxHeartbeats 0 in
lemma Yb:a5 fw rv ro fv my 0x4e749d27394633 9 [4032,ik,fx,fs,ft,fj,fh,fg] Kl a3=true:=by decide +kernel
lemma rL:Z fw a3 9 [4032,ik,fx,fs,ft,fj,fh,fg]:=c8 (c6 (G (E c5)) (E (E (G e9)))) (F (b9 B3) (F (b9 B1) (F (b9 Bt) (F (b9 G2) (F (b9 s0) (F (b9 s1) (F (b9 Me) (F (b9 Q8) (F (b9 Mf) (F (b9 J5) (F (b9 Z1) a4))))))))))) Yb
lemma aT:Z fw a3 9 [4032,ik,fx,fs,ft,fh,fg]:=d4 fj (N (J (I (J a9)))) rK (d0 (N (J (G (E b6)))) rL)
lemma aU:Z fw a3 9 [ik,fx,fs,ft,fh,fg]:=d4 4032 (O (I (J (E a9)))) aS (d0 (O (E (G (E b6)))) aT)
lemma aV:Z fw a3 9 [fx,fs,ft,fh,fg]:=d4 ik (N (E (G (E b6)))) aR (d0 (O (G (G (E b6)))) aU)
lemma aW:Z fw a3 9 [fs,ft,fh,fg]:=d4 fx (N (G (G (E b6)))) aM (d0 (O (I (G (E b6)))) aV)
lemma aX:Z fw a3 9 [ft,fh,fg]:=d4 fs (N (E (I (J a9)))) aE (d0 (N (I (G (E b6)))) aW)
lemma aY:Z fw a3 9 [fh,fg]:=d4 ft (O (J (I (E b6)))) Zr (d0 (N (J (I (E b6)))) aX)
lemma aZ:Z fw a3 9 [fg]:=d4 fh (O (E (J (G a9)))) Zm (d0 (O (E (I (E b6)))) aY)
lemma bA:Z fw a3 9 []:=d4 fg (N (J (E (G a9)))) Zl (d0 (O (E (E (G a9)))) aZ)
lemma F1:c7 fw 9:=d6 (j4 bA)
lemma bB:c7 29451093696 9:=d6 (Y (N (E (I (E b6)))) (b9 F1))
lemma bC:U vY dm 9:=d7 (O (G (J j3))) (F (a8 4093 m7) (F Md (F r5 (F Y8 (F Q3 (F (a8 4093 Bi) a4)))))) (E (E q0))
lemma bD:U vh dv 6:=d7 (N (G (J j3))) a4 (G (E q0))
lemma bE:U 58240 dm 4:=Y (O (G (I (E b6)))) j0
lemma bF:U s5 dm 9:=d7 (O (I (J j3))) (F Q7 (F o2 (F l6 (F (a8 4093 s1) (F bE a4))))) (I (E q0))
lemma bG:U s5 dx 9:=Y (N (G (I (E b6)))) bF
lemma Z2:c7 so 9:=d6 (Y (O (I (I (E b6)))) (b9 F1))
lemma Mg:c7 vf 9:=d6 (Y (N (I (I (E b6)))) (b9 F1))
lemma A9:c7 jl 9:=d6 (Y (O (J (J (G b6)))) (b9 F1))
lemma Z3:c7 it 9:=d6 (Y (N (J (J (G b6)))) (b9 F1))
lemma bH:c7 mf 7:=d6 (Y (O (E (J (G b6)))) (b9 r6))
lemma rA:c7 53435633713 6:=d6 (Y (N (E (J (G b6)))) (b9 C9))
lemma Pe:c7 ox 6:=d6 (Y (O (G (J (G b6)))) (b9 x9))
lemma Af:c7 nr 6:=d6 (Y (N (G (J (G b6)))) (b9 C9))
lemma Mp:c7 vw 6:=d6 (Y (O (I (J (G b6)))) (b9 x8))
lemma rB:c7 ta 6:=d6 (Y (N (I (J (G b6)))) (b9 Mp))
lemma J8:c7 mw 6:=d6 (Y (O (J (E (G b6)))) (b9 C9))
lemma rC:c7 27924104858 6:=d6 (Y (N (J (E (G b6)))) (b9 J8))
lemma rD:c7 qo 6:=d6 (Y (O (E (E (G b6)))) (b9 J8))
lemma Ae:c7 uq 6:=d6 (Y (N (E (E (G b6)))) (b9 x8))
lemma rE:c7 55630049280 8:=d6 (Y (O (G (E (G b6)))) (b9 D0))
lemma Nj:U mh dn 7:=Y (N (G (E (G b6)))) m6
lemma sO:Z mg dn 8 []:=c8 (N (I (J j3))) (F (a8 4094 r6) (F m6 (F Nj a4))) (J (G q0))
lemma sP:Z mg a3 8 [63]:=c8 (O (J (E j3))) (F (b9 r6) (F (b9 C9) a4)) (E (G q0))
lemma sQ:Z mg a3 8 []:=d4 63 (N (J (I (G a9)))) sO (d0 (O (E (I (G a9)))) sP)
lemma J9:c7 mg 8:=d6 (j4 sQ)
lemma Mr:c7 uX 8:=d6 (Y (O (I (E (G b6)))) (b9 J9))
lemma On:c7 rk 5:=d6 (Y (N (I (E (G b6)))) (b9 tL))
def X5:List H:=[⟨63,ky,0,ky,ky,0,qc,0,qc,0x4010802000421080200040100000000200000000000⟩,⟨4032,0x1fffffffffff00000000000000000000000000000000007ffff0000,0x406018020101801003001006000000000000008006000800c0060030400008100101018c632200,0x1fffffffffff00000000000000000000000000000000006739c0000,0x406018020101801003001007fffffffffff0008006000800c006003040000810010106739c2200,0x406018020101801003001006000000000000008006000800c00600304000081001010000002200,qk,0,qk,0x20080210802108420084010802008421084200840108421⟩,⟨0x3f000,0x7ffffffffffe00000000000000000000000000000000000000001ffff800000000,0x18080600c060200000000000000600c008010030018003003000800400080000026361800840009,0x7ffffffffffe000000000000000000000000000000000000000019c9e000000000,0x18080600c06027ffffffffffe00600c008010030018003003000800400080000039c9e000840009,0x18080600c060200000000000000600c008010030018003003000800400080000020000000840009,rx,0,rx,0x21084000840008020004210040100421080010842108020⟩,⟨0xfc0000,0x1ffff80000000000000000000000000000000000000000000000007ffe0000000000000,0xe07038070000001e01c00e0380380700f00e03c00e001c01c00f00380810211e3c0482210080c42,0x1ffff800000000000000000000000000000000000000000000000061c20000000000000,0xe07038071ffff81e01c00e0380380700f00e03c00e001c01c00f003808102161c20482210080c42,0xe07038070000001e01c00e0380380700f00e03c00e001c01c00f003808102100000482210080c42,qd,0,qd,0x4210840008401080210840008421084210802008401⟩,⟨0x3f000000,0x1ffffe000000000000000000000000000000000000000000000000007ff80000000000000000,0xf038000000381c0e01e00f01c03c0380700701c00f001e00e007001c00023de20408004021104094,0x1ffffe0000000000000000000000000000000000000000000000000042180000000000000000,0xf0381ffffe381c0e01e00f01c03c0380700701c00f001e00e007001c0002421a0408004021104094,0xf038000000381c0e01e00f01c03c0380700701c00f001e00e007001c000200020408004021104094,rh,0,rh,0x21080210042108021004210842108000004210842108400⟩,⟨0xfc0000000,0xffffe0000000000000000000000000000000000000000000000000000fff80000000000000000000,0x1c0781c0e0700e00f00e01c01c0380780e007001e007003801e00f3c40040810808442009120,0xffffe00000000000000000000000000000000000000000000000000000c380000000000000000000,0xfffffc0781c0e0700e00f00e01c01c0380780e007001e007003801e000c3c0040810808442009120,0x1c0781c0e0700e00f00e01c01c0380780e007001e007003801e0000040040810808442009120,qe,0,qe,0x1004200042100401080000802108421084210042100021⟩,⟨0x41041041,0x3fe000000000000000000000000000007ff00000000000000001fff03f800000000000001f0007,0x128000a0140a0602202401204804a0941180004501280250250118000003842020421208001c0007,0x3fe000000000000000000000000000007ff00000000000000001fff03c00000000000000030000,0x12bfe0a0140a0602202401204804a09411fff04501280250250119fff03c04202042120800030000,0x128000a0140a0602202401204804a094118000450128025025011800000004202042120800000000,qh,0,qh,0x1084200842108400004000800108421004000042100021⟩,⟨0x82082082,0xff800000000000000003ff80000000000000003ffe00000000000fe0000003e00038,0x21088440885400140240120280484508000912821210242142000024410408400c24241003800038,0xff800000000000000003ff80000000000000003ffe000000000003c0000000600000,0x210884408854ff94024012028048450bff89128212102421423ffe244104084003c4241000600000,0x21088440885400140240120280484508000912821210242142000024410408400004241000000000,qi,0,qi,0x20004010840000020080210840008401084010802008421⟩,⟨0x104104104,0xffe001ffc0000000000000007ffc0000000000000000000f87c0001c0,0x4411090120a028284488244000910000a212250824404880000a204882081080408000e0700001c0,0xffe001ffc0000000000000007ffc0000000000000000000180c000000,0x4411090120a028284488244ffe911ffca212250824404887ffca204882081080408000180c000000,0x4411090120a028284488244000910000a212250824404880000a2048820810804080000000000000,qg,0,qg,0x1080210002008020000010042000420080200800108000⟩,⟨0x208208208,0xffc00007fe0000000000fff000000000000000000001fff8000000000fc001f800000f0000000600,0x2220800010080901100001202002004004010808200000840420110c000188100090084210600,0xffc00007fe0000000000fff000000000000000000001fff8000000000f0001e00000060000000000,0xffc2220ffe0100809011fff012020020040040108083fff8084042011f0001e08100060084210000,0x22208000100809011000012020020040040108082000008404201100000008100000084210000,qj,0,qj,0x20004210802108421084010842008021080210042108421⟩,⟨0x410410410,0x1ff8000000000fff000001ffe000000000007ffe00000000000000007e000000f00780001800,0x8040002410040410000408420000841082088200000810210108082041042010200c00600001800,0x1ff8000000000fff000001ffe000000000007ffe00000000000000003c000000300180000000,0x8041ffa410040410fff408421ffe841082088207ffe81021010808204103c010200300180000000,0x8040002410040410000408420000841082088200000810210108082041000010200000000000000,qf,0,qf,0x1080000040100001084200802100001004210840100400⟩,⟨0x820820820,0x1ff007ff00000000000000000000fff800000000000000000000007f01f00000000e000,0x80605014020091000902881905201202404400004805100c80a4051028202106101900010842e000,0x1ff007ff00000000000000000000fff800000000000000000000001e006000000000000,0x8060501403ff917ff90288190520120240440fffc805100c80a4051028202101e006000108420000,0x80605014020091000902881905201202404400004805100c80a40510282021000000000108420000,ql,0,ql,0x20084200840108401004210002100420084210842000421⟩]
set_option maxHeartbeats 0 in
lemma Wa:X5=l8 b8 jy Fh (B 4095):=by decide +kernel
abbrev Wh:=C2 b8 jy ni fq gz
abbrev X7:List i1:=[⟨0,Nat.sub py (f7 X5),X5⟩]
abbrev t1:=X7.flatMap (fun s=>u5 b8 fq gz 13 (true,s))
abbrev t0:=W7 b8 jy ni fq gz 13
set_option maxHeartbeats 0 in
lemma Vi:(t1.take 1).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vj:((t1.drop 1).take 4).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vk:((t1.drop 5).take 5).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vl:((t1.drop 10).take 4).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vm:((t1.drop 14).take 2).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vn:((t1.drop 16).take 5).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vo:((t1.drop 21).take 6).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vp:((t1.drop 27).take 2).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vq:((t1.drop 29).take 6).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vr:((t1.drop 35).take 2).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vb:((t1.drop 37).take 8).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vc:((t1.drop 45).take 9).all (t0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vd:(t1.drop 54).all (t0)=true:=by decide +kernel
lemma Wc:t1.all (t0)=true:=Br Vi (w3 Vj (w3 Vk (w3 Vl (w3 Vm (w3 Vn (w3 Vo (w3 Vp (w3 Vq (w3 Vr (w3 Vb (w3 Vc Vd)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wr:X7.all (Wh 14)=true:=T2 b8 jy ni fq gz 11 X7 (by decide +kernel) Wc
lemma bI:Z b8 (B 4095) 14 (B 4095):=Qs Wa (c6 (O (I (E c5))) (G (E (G e9)))) (F (a8 4095 Bu) (F (a8 4095 S4) (F (a8 4095 tH) (F (a8 4095 B1) (F (a8 4095 tI) (F (a8 4095 tK) (F (a8 4095 Bk) (F (a8 4095 Qe) (F (a8 4095 tQ) (F (a8 4095 uM) (F (a8 4095 Yu) (F (a8 4095 Z2) (F (a8 4095 Mg) (F (a8 4095 A9) (F (a8 4095 Z3) (F (a8 4095 bH) (F (a8 4095 rA) (F (a8 4095 Pe) (F (a8 4095 Af) (F (a8 4095 bB) (F (a8 4095 F1) (F (a8 4095 rB) (F (a8 4095 Yi) (F (a8 4095 rC) (F (a8 4095 rD) (F (a8 4095 Ae) (F (a8 4095 Bm) (F (a8 4095 J2) (F (a8 4095 Lr) (F (a8 4095 K8) (F (a8 4095 rE) (F (a8 4095 J9) (F (a8 4095 J8) (F (a8 4095 D0) (F (a8 4095 Mr) (F (a8 4095 On) (F (a8 4095 x7) (F (a8 4095 Z1) a4)))))))))))))))))))))))))))))))))))))) Wr
lemma Mh:U wl dn 7:=Y (O (J (G (G b6)))) m6
lemma bJ:U qz dn 7:=Y (N (J (G (G b6)))) m6
lemma Z5:U uc dn 5:=Y (O (E (G (G b6)))) r4
lemma Z6:U lj dn 7:=Y (N (E (G (G b6)))) m6
lemma F2:U gw dn 7:=d7 (c6 (O (E (E c5))) (I (E (G e9)))) (F J7 a4) (G (G q0))
lemma Z7:U lr dn 7:=Y (O (G (G (G b6)))) F2
lemma Z8:U nr dn 7:=Y (N (G (G (G b6)))) m6
lemma Mj:U um dn 8:=d7 (N (J (E j3))) (F r4 (F Mi (F Z8 a4))) (I (G q0))
lemma Mk:U uV dn 8:=Y (O (I (G (G b6)))) Mj
lemma bN:U wn dn 5:=d7 (O (E (E j3))) a4 (J (I q0))
lemma Mu:U wr dp 4:=Y (N (I (G (G b6)))) j0
lemma K0:U tp dp 4:=Y (O (J (I (G b6)))) j0
lemma u7:U gw dr 8:=d7 (c6 (O (E (E c5))) (J (G (G e9)))) (F (b5 (N (E (G (G a9)))) J7) (F (b5 (N (J (I (G b6)))) Mu) (F (b5 (N (J (I (G b6)))) K0) a4))) (E (I q0))
lemma sU:Z il dr 10 []:=c8 (c6 (O (I (J c5))) (E (G (G e9)))) (F (a8 4030 K8) (F (b5 (N (E (G (G a9)))) Z5) (F (b5 (N (E (G (G a9)))) Q9) (F (b5 (N (E (G (G a9)))) Z6) (F (b5 (N (E (G (G a9)))) J6) (F (b5 (N (E (G (G a9)))) F2) (F (b5 (N (E (G (G a9)))) Z7) (F (b5 (N (E (G (G a9)))) Mk) (F (b5 (N (E (G (G a9)))) Z9) (F u7 a4)))))))))) (G (I q0))
lemma sV:Z il dn 10 [fm]:=c8 (c6 (O (I (J c5))) (G (G (G e9)))) (F (a8 4094 K8) (F Z5 (F Q9 (F Z6 (F J6 (F F2 (F Z7 (F Mk (F Z9 a4))))))))) (I (I q0))
lemma sW:Z il dn 10 []:=d4 fm (O (G (G (G a9)))) sU (d0 (N (G (G (G a9)))) sV)
lemma Ml:U il dn 10:=j4 sW
lemma bP:U 55630049331 dn 10:=Y (O (E (I (G b6)))) Ml
lemma bQ:U 886046772 dn 5:=Y (N (E (I (G b6)))) r4
lemma bS:U 22900899861 dn 5:=Y (O (G (I (G b6)))) r4
lemma bT:U 39738146853 dn 5:=Y (N (G (I (G b6)))) r4
lemma Mm:U vT dn 7:=Y (O (I (I (G b6)))) m6
lemma Mn:U uR dn 7:=Y (N (I (I (G b6)))) F2
lemma Aa:U sn dn 7:=Y (O (J (J (I b6)))) B0
lemma Mo:U uT dn 7:=Y (N (J (J (I b6)))) m6
lemma Ab:U ub dn 7:=Y (O (E (J (I b6)))) m6
set_option maxHeartbeats 0 in
lemma Ws:a5 qq 1350567285 uO fp gv 0x1294a52a5292 10 [] Fp dn=true:=by decide +kernel
lemma Ac:U qq dn 10:=d7 (N (E (E j3))) (F J6 (F bQ (F bS (F bT (F Mm (F Mn (F Aa (F Mo (F Ab a4))))))))) Ws
lemma Ad:U sj dn 10:=Y (N (E (J (I b6)))) Ac
lemma Mq:c7 pm 6:=d6 (Y (O (G (J (I b6)))) (b9 x8))
lemma rH:U 52626395185 dn 7:=Y (N (G (J (I b6)))) An
lemma Ph:U mw dn 7:=Y (O (I (J (I b6)))) rH
lemma sR:Z lv dn 8 []:=c8 (O (G (E j3))) (F (a8 4094 B1) (F (a8 4094 x8) (F (a8 4094 Ae) (F (a8 4094 J8) (F (a8 4094 Af) (F Ph a4)))))) (J (J q1))
lemma sS:Z lv a3 8 [63]:=c8 (N (G (E j3))) (F (b9 B1) (F (b9 x8) (F (b9 Ae) (F (b9 J8) (F (b9 Af) a4))))) (E (J q1))
lemma sT:Z lv a3 8 []:=d4 63 (N (J (I (G a9)))) sR (d0 (O (E (I (G a9)))) sS)
lemma R0:c7 lv 8:=d6 (j4 sT)
lemma bU:c7 44034333289 8:=d6 (Y (N (I (J (I b6)))) (b9 R0))
lemma bV:c7 11814089419 8:=d6 (Y (O (J (E (I b6)))) (b9 R0))
lemma bW:c7 45108341418 8:=d6 (Y (N (J (E (I b6)))) (b9 R0))
lemma bX:c7 37590284515 8:=d6 (Y (O (E (E (I b6)))) (b9 R0))
lemma bY:c7 46171077355 8:=d6 (Y (N (E (E (I b6)))) (b9 J9))
lemma bZ:c7 46182173419 8:=d6 (Y (O (G (E (I b6)))) (b9 J9))
lemma Mt:c7 vb 7:=d6 (Y (N (G (E (I b6)))) (b9 r6))
lemma cA:c7 44034333248 7:=d6 (Y (O (I (E (I b6)))) (b9 r6))
lemma cB:c7 qs 7:=d6 (Y (N (I (E (I b6)))) (b9 r6))
lemma R1:c7 iy 9:=t4 (O (I (E j3))) (F Bs (F Bu (F Lt (F r6 (F Bp (F S3 (F S4 (F m7 (F Ms (F Mt (F cA (F cB a4)))))))))))) (G (J q1))
lemma cC:c7 uW 10:=t4 (N (I (E j3))) (F Mp (F Mq (F bU (F bV (F bW (F bX (F J9 (F bY (F bZ (F Mr (F R1 a4))))))))))) (I (J q1))
lemma Mv:U oi dr 8:=Y (O (J (G (I b6)))) u7
lemma cD:U oh dr 9:=d7 (O (J (G j3))) (F Mv a4) (J (E q1))
lemma Mw:U oh eh 9:=Y (N (J (G (I b6)))) cD
lemma cE:Z iu eh 10 []:=c8 (c6 (N (I (E c5))) (I (G (G e9)))) (F Mw a4) (E (E q1))
lemma Mx:U oi ed 8:=Y (O (E (G (I b6)))) u7
lemma cF:Z iu ed 10 [fj]:=c8 (c6 (N (I (E c5))) (J (I (G e9)))) (F Mx a4) (G (E q1))
lemma cG:Z iu dr 10 [ft,fj]:=c8 (c6 (N (I (E c5))) (E (I (G e9)))) (F Mv a4) (I (E q1))
lemma R2:U sd dn 5:=Y (N (E (G (I b6)))) r4
lemma cH:U 7518027783 dn 5:=Y (O (G (G (I b6)))) r4
lemma cI:U 11998593035 dn 7:=Y (N (G (G (I b6)))) m6
lemma cJ:U rd dn 7:=Y (O (I (G (I b6)))) m6
lemma cK:U oi dn 7:=Y (N (I (G (I b6)))) F2
lemma cL:U vW dn 5:=d7 (N (J (G j3))) a4 (J (G q1))
lemma My:U vs dn 5:=Y (O (J (I (I b6)))) cL
lemma cM:U vo dn 7:=d7 (O (E (G j3))) (F R2 (F My a4)) (E (G q1))
set_option maxHeartbeats 0 in
lemma Wt:a5 iu tj tk fp gv 0x12a4a52a5292 10 [fm,ft,fj] Fz dn=true:=by decide +kernel
lemma cN:Z iu dn 10 [fm,ft,fj]:=c8 (c6 (N (I (E c5))) (G (I (G e9)))) (F Z8 (F r4 (F R2 (F cH (F cI (F cJ (F cK (F My (F cM a4))))))))) Wt
lemma cO:Z iu dn 10 [ft,fj]:=d4 fm (O (G (G (G a9)))) cG (d0 (N (J (I (I b6)))) cN)
lemma cP:Z iu dn 10 [fj]:=d4 ft (O (E (I (I b6)))) cF (d0 (N (E (I (I b6)))) cO)
lemma cQ:Z iu dn 10 []:=d4 fj (O (G (I (I b6)))) cE (d0 (O (J (E (E b6)))) cP)
lemma cR:U iu dn 10:=j4 cQ
lemma Mz:U uy dn 7:=Y (N (G (I (I b6)))) B0
lemma cS:U 954207800 dn 7:=Y (O (I (I (I b6)))) m6
lemma cT:U qo dn 7:=Y (N (I (I (I b6)))) m6
lemma cU:U uw dn 10:=d7 (N (E (G j3))) (F Aa (F Mo (F Q9 (F Z6 (F Ab (F Mz (F cS (F cT a4)))))))) (G (G q1))
lemma Nb:U mz dp 4:=Y (O (J (J (J a7)))) j0
lemma Ag:U 137313 dp 4:=Y (N (J (J (J a7)))) j0
lemma F3:U mh dr 8:=d7 (O (G (G j3))) (F (b5 (N (J (I (G b6)))) K0) (F Na (F (b5 (N (J (I (G b6)))) Nb) (F (b5 (N (J (I (G b6)))) Ag) a4)))) (I (G q1))
lemma cV:U qz dr 8:=Y (O (E (J (J a7)))) F3
lemma cW:U vk dr 9:=d7 (N (G (G j3))) (F cV a4) (J (I q1))
lemma cX:U 38168312035 er 9:=Y (N (E (J (J a7)))) cW
lemma cY:Z ia er 10 []:=c8 (c6 (J (G c5)) (I (I (G e9)))) (F cX a4) (E (I q1))
lemma K1:U vG dm 4:=Y (O (G (J (J a7)))) j0
lemma cZ:U rl dm 5:=d7 (O (I (G j3))) (F K1 a4) (G (I q1))
lemma dB:U 5058579 eb 5:=Y (N (G (J (J a7)))) cZ
lemma Ah:U nn dm 4:=Y (O (I (J (J a7)))) j0
lemma Nc:U nl dm 7:=d7 (N (I (G j3))) (F Q4 (F Ah a4)) (I (I q1))
lemma dC:U ta eb 7:=Y (N (I (J (J a7)))) Nc
lemma Nd:U vV dn 7:=Y (O (J (E (J a7)))) B0
lemma Pi:U vn dp 4:=Y (N (J (E (J a7)))) C5
lemma Pj:U wk dq 4:=Y (O (E (E (J a7)))) Pi
lemma rJ:U 306708498 eb 4:=Y (N (E (E (J a7)))) Pj
lemma Nf:U tz ek 9:=d7 (O (J (I j3))) (F (b5 (O (G (E (J a7)))) dB) (F (b5 (O (G (E (J a7)))) dC) (F (b5 (N (G (E (J a7)))) Nd) (F (b5 (O (G (E (J a7)))) rJ) a4)))) (J (J q2))
lemma dD:U 46892321515 ep 9:=Y (O (I (E (J a7)))) Nf
lemma dE:Z ia ep 10 [fg]:=c8 (c6 (J (G c5)) (J (J (I e9)))) (F dD a4) (E (J q2))
lemma dF:U 45097331370 ed 8:=Y (N (I (E (J a7)))) F3
lemma dG:Z ia ed 10 [fh,fg]:=c8 (c6 (J (G c5)) (E (J (I e9)))) (F dF a4) (G (J q2))
lemma Ng:U rn dr 8:=Y (O (J (G (J a7)))) F3
lemma dH:Z ia dr 10 [ft,fh,fg]:=c8 (c6 (J (G c5)) (G (J (I e9)))) (F Ng a4) (I (J q2))
lemma dI:U 37581107235 dn 5:=Y (N (J (G (J a7)))) r4
lemma dJ:U 704817834 dn 7:=Y (O (E (G (J a7)))) m6
lemma dK:U 44711283305 dn 7:=Y (N (E (G (J a7)))) B0
lemma dL:U 37581109475 dn 7:=Y (O (G (G (J a7)))) m6
set_option maxHeartbeats 0 in
lemma Wu:a5 ia rz qv fk gn 0x1294a93 10 [fm,ft,fh,fg] Gl dn=true:=by decide +kernel
lemma dM:Z ia dn 10 [fm,ft,fh,fg]:=c8 (c6 (J (G c5)) (I (J (I e9)))) (F (a8 4094 Mq) (F dI (F dJ (F dK (F dL a4))))) Wu
lemma dN:Z ia dn 10 [ft,fh,fg]:=d4 fm (O (G (G (G a9)))) dH (d0 (N (G (G (J a7)))) dM)
lemma dP:Z ia dn 10 [fh,fg]:=d4 ft (O (E (I (I b6)))) dG (d0 (N (J (I (E b6)))) dN)
lemma dQ:Z ia dn 10 [fg]:=d4 fh (O (I (G (J a7)))) dE (d0 (O (E (I (E b6)))) dP)
lemma dR:Z ia dn 10 []:=d4 fg (N (I (G (J a7)))) cY (d0 (O (E (E (G a9)))) dQ)
lemma dS:U ia dn 10:=j4 dR
lemma Nh:U vr dn 5:=Y (O (J (I (J a7)))) r4
lemma dT:U 374865942 dn 5:=Y (N (J (I (J a7)))) r4
lemma dU:U 28360310810 dn 7:=Y (O (E (I (J a7)))) m6
lemma dV:U 30541873180 dn 5:=Y (N (E (I (J a7)))) bN
lemma dW:U 27924209690 dn 7:=Y (O (G (I (J a7)))) m6
lemma dX:U rb dn 7:=Y (N (G (I (J a7)))) m6
lemma dY:U 32723435550 dn 8:=Y (O (I (I (J a7)))) Mj
lemma dZ:U vd dn 6:=d7 (N (J (I j3))) a4 (J (E q2))
set_option maxHeartbeats 0 in
lemma Wv:a5 qx 8993226782 23730331648 fk kl 0x27194a92a5252 10 [] Gn dn=true:=by decide +kernel
lemma Ai:U qx dn 10:=d7 (O (E (I j3))) (F Z8 (F Mh (F Nh (F dT (F dU (F dV (F dW (F dX (F dY (F dZ a4)))))))))) Wv
lemma eA:U lr ep 8:=Y (N (I (I (J a7)))) u7
lemma eB:Z iv ep 10 []:=c8 (c6 (O (E (G c5))) (J (E (I e9)))) (F eA a4) (E (E q2))
lemma eC:U lr er 8:=Y (O (J (J (E a7)))) u7
lemma eD:Z iv er 10 [fh]:=c8 (c6 (O (E (G c5))) (E (E (I e9)))) (F eC a4) (G (E q2))
lemma Ni:U lr eh 8:=Y (N (J (J (E a7)))) u7
lemma eE:Z iv eh 10 [fh,fg]:=c8 (c6 (O (E (G c5))) (G (E (I e9)))) (F Ni a4) (I (E q2))
lemma eF:Z iv dr 10 [fj,fh,fg]:=c8 (c6 (O (E (G c5))) (I (E (I e9)))) (F u7 a4) (J (G q2))
lemma eG:U rn dn 7:=Y (O (E (J (E a7)))) m6
lemma eH:c7 9853285 6:=d6 (Y (N (E (J (E a7)))) (b9 x8))
lemma eI:c7 218157901 6:=d6 (Y (O (G (J (E a7)))) (b9 x8))
set_option maxHeartbeats 0 in
lemma Ww:a5 iv tf jh fk io 0x9ce5294a54 10 [fm,fj,fh,fg] Gs dn=true:=by decide +kernel
lemma eJ:Z iv dn 10 [fm,fj,fh,fg]:=c8 (c6 (O (E (G c5))) (J (G (I e9)))) (F Z5 (F Z7 (F B0 (F F2 (F eG (F Nj (F (a8 4094 eH) (F (a8 4094 eI) a4)))))))) Ww
lemma eK:Z iv dn 10 [fj,fh,fg]:=d4 fm (O (G (G (G a9)))) eF (d0 (N (G (J (E a7)))) eJ)
lemma eL:Z iv dn 10 [fh,fg]:=d4 fj (O (G (I (I b6)))) eE (d0 (O (I (J (E a7)))) eK)
lemma eM:Z iv dn 10 [fh]:=d4 fg (N (I (G (J a7)))) eD (d0 (N (I (J (E a7)))) eL)
lemma eN:Z iv dn 10 []:=d4 fh (O (I (G (J a7)))) eB (d0 (O (E (J (E b6)))) eM)
lemma eO:U iv dn 10:=j4 eN
lemma rI:U ra dn 7:=Y (O (J (E (E a7)))) Mn
abbrev Dy:=l8 b8 jy Gt dn
abbrev Wi:=C2 b8 jy ni fq vO
abbrev Yf:List i1:=[⟨0,Nat.sub vN (f7 Dy),Dy⟩]
set_option maxHeartbeats 0 in
lemma Wx:Yf.all (Wi 14)=true:=by decide +kernel
lemma eP:Z b8 dn 14 dn:=L6 (c6 (O (I (E c5))) (E (G (I e9)))) (F Mh (F bJ (F bP (F Ml (F Ad (F Ac (F (a8 4094 cC) (F cR (F cU (F dS (F Ai (F eO (F J6 (F Ph (F rI (F Mm (F R2 a4))))))))))))))))) Wx
lemma eQ:U ut dp 4:=Y (N (J (E (E a7)))) p5
lemma eR:U 37581107200 dp 4:=Y (O (E (E (E a7)))) l6
lemma eS:U 44023582720 dp 4:=Y (N (E (E (E a7)))) p5
lemma eT:U 10750528 dp 4:=Y (O (G (E (E a7)))) l6
lemma F4:U sc dm 4:=d7 (N (E (I j3))) a4 (E (G q2))
lemma eU:U jq dp 7:=Y (N (G (E (E a7)))) R3
lemma Ak:U vJ dm 4:=Y (O (I (E (E a7)))) p5
lemma Al:U vI dm 6:=Y (N (I (E (E a7)))) r5
lemma Ok:U jo dw 8:=Y (O (J (G (E a7)))) C4
lemma rO:Z jk el 9 []:=c8 (c6 (N (E (G c5))) (G (G (I e9)))) (F (b5 (N (J (G (E a7)))) Ok) (F (b5 (O (E (G (E a7)))) K9) (F (b5 (O (E (G (E a7)))) Q2) (F (b5 (O (E (G (E a7)))) F4) (F (b5 (O (E (G (E a7)))) K1) (F (b5 (O (E (G (E a7)))) Ak) (F (b5 (O (E (G (E a7)))) Al) a4))))))) (G (G q2))
lemma Ax:U jx dp 4:=Y (N (E (G (E a7)))) j0
lemma sX:Z jk ef 9 [fg]:=c8 (c6 (N (E (G c5))) (I (G (I e9)))) (F (b5 (O (G (G (E a7)))) G3) (F (b5 (O (G (G (E a7)))) K9) (F (b5 (O (G (G (E a7)))) Q2) (F (b5 (O (G (G (E a7)))) F4) (F (b5 (O (G (G (E a7)))) K1) (F (b5 (O (G (G (E a7)))) Ak) (F (b5 (O (G (G (E a7)))) Al) (F (b5 (N (G (G (E a7)))) Ax) (F (b5 (N (G (G (E a7)))) Pi) a4))))))))) (I (G q2))
set_option maxHeartbeats 0 in
lemma Ye:a5 jk vH uU ir gg 0x4a94a5291 9 [fm,fg] Lk dm=true:=by decide +kernel
lemma sY:Z jk dm 9 [fm,fg]:=c8 (c6 (N (E (G c5))) (J (I (I e9)))) (F G3 (F K9 (F Q2 (F F4 (F K1 (F Ak (F Al a4))))))) Ye
lemma rP:Z jk dm 9 [fg]:=d4 fm (O (I (G (E a7)))) sX (d0 (N (I (G (E a7)))) sY)
lemma rQ:Z jk dm 9 []:=d4 fg (O (J (I (E a7)))) rO (d0 (O (E (E (G a9)))) rP)
lemma eV:U jk dm 9:=j4 rQ
lemma eW:U 50478189504 dp 9:=Y (N (J (I (E a7)))) eV
lemma Am:U sy dp 4:=Y (O (E (I (E a7)))) F4
set_option maxHeartbeats 0 in
lemma Wy:a5 fo ku km fp vM vL 11 [] Gw dp=true:=by decide +kernel
lemma x5:U fo dp 11:=d7 (c6 (G (G c5)) (E (I (I e9)))) (F Mb (F Lx (F (a8 4031 R1) (F Ly (F Y1 (F Ma (F Lu (F Bo (F (a8 4031 Bs) (F (a8 4031 S4) (F Y4 (F eQ (F eR (F eS (F eT (F eU (F eW (F Am a4)))))))))))))))))) Wy
lemma eX:U ma dp 11:=Y (N (E (I (E a7)))) x5
lemma eY:Z b8 dp 14 dp:=g6 g5 g7 (O (G (I (E a7)))) eX
lemma eZ:U wj et 7:=d7 (O (G (I j3))) (F (b5 (N (G (I (E a7)))) Aj) (F (b5 (N (G (I (E a7)))) Pj) a4)) (J (I q2))
lemma fB:U 44034330624 eo 7:=Y (O (I (I (E a7)))) eZ
lemma F5:U fo dw 11:=Y (N (I (I (E a7)))) x5
lemma nC:Z fo ff 11 []:=k8 [] (b5 (O (J (J (G a7)))) F5)
lemma C8:U fo dy 11:=Y (N (J (J (G a7)))) x5
lemma nD:Z fo fd 11 [fg]:=k8 [fg] (b5 (O (E (J (G a7)))) C8)
lemma gH:U 30534534912 dv 6:=Y (N (E (J (G a7)))) bD
lemma gI:U 22900899840 eb 4:=Y (O (G (J (G a7)))) l6
lemma K2:U rr dq 4:=Y (N (G (J (G a7)))) j0
lemma Aq:U nn dq 4:=Y (O (I (J (G a7)))) j0
lemma F7:U nq dq 4:=Y (N (I (J (G a7)))) j0
set_option maxHeartbeats 0 in
lemma Xe:a5 lk rf 21558723072 gb gg 0x5294a5251 9 [] Hm dv=true:=by decide +kernel
lemma Ar:U lk dv 9:=d7 (N (G (I j3))) (F y8 (F gH (F (b5 (O (J (E (G a7)))) gI) (F (b5 (N (J (E (G a7)))) K2) (F (b5 (N (J (E (G a7)))) Aq) (F (b5 (N (J (E (G a7)))) F7) (F (b5 (N (J (E (G a7)))) K4) a4))))))) Xe
lemma Oo:U jq en 9:=Y (O (E (E (G a7)))) Ar
lemma nE:Z fo en 11 [fh,fg]:=c8 (c6 (G (G c5)) (G (I (I e9)))) (F Oo a4) (E (I q2))
lemma Av:U ow dq 4:=Y (N (E (E (G a7)))) l6
lemma nF:U 9814671936 dp 4:=Y (O (G (E (G a7)))) j0
lemma Ay:U mf dz 8:=d7 (O (I (I j3))) (F (b5 (N (G (E (G a7)))) Av) (F (b5 (O (I (E (G a7)))) nF) (F (b5 (N (G (E (G a7)))) Op) a4))) (G (I q2))
lemma nG:U qs eo 8:=Y (N (I (E (G a7)))) Ay
lemma nH:U md eo 8:=Y (O (J (G (G a7)))) Ay
lemma Oq:U iy eo 10:=d7 (N (I (I j3))) (F (a8 2015 Mt) (F fB (F nG (F nH (F (a8 2015 Bu) a4))))) (I (I q2))
lemma Os:U iy fa 10:=Y (N (J (G (G a7)))) Oq
lemma nI:Z fo fa 11 [fj,fh,fg]:=c8 (c6 (G (G c5)) (I (I (I e9)))) (F Os a4) (J (J q3))
lemma nJ:Z fo eu 11 [ft,fj,fh,fg]:=k8 [ft,fj,fh,fg] (b5 (O (E (G (G a7)))) x5)
lemma nK:U ll dx 4:=Y (N (E (G (G a7)))) j0
lemma nL:U ts dx 4:=Y (O (G (G (G a7)))) j0
lemma nM:U pb dx 8:=Y (N (G (G (G a7)))) Q7
lemma nN:U ga dx 9:=Y (O (I (G (G a7)))) J4
set_option maxHeartbeats 0 in
lemma Xu:a5 fo ku km fp kl 0x232b5a359c631 11 [fm,ft,fj,fh,fg] Ka dx=true:=by decide +kernel
lemma nO:Z fo dx 11 [fm,ft,fj,fh,fg]:=c8 (c6 (G (G c5)) (O (J (J f1)))) (F bG (F (a8 4091 R1) (F (a8 4091 Z3) (F (a8 4091 Bs) (F (a8 4091 S3) (F (a8 4091 Z2) (F nK (F nL (F nM (F nN a4)))))))))) Xu
lemma nP:Z fo dx 11 [ft,fj,fh,fg]:=d4 fm (N (I (G (G a7)))) nJ (d0 (O (J (I (G a7)))) nO)
lemma nQ:Z fo dx 11 [fj,fh,fg]:=d4 ft (N (J (I (G a7)))) nI (d0 (O (E (I (G a7)))) nP)
lemma nR:Z fo dx 11 [fh,fg]:=d4 fj (N (E (I (G a7)))) nE (d0 (O (I (J (E a7)))) nQ)
lemma nS:Z fo dx 11 [fg]:=d4 fh (O (G (I (G a7)))) nD (d0 (O (E (I (E b6)))) nR)
lemma nT:Z fo dx 11 []:=d4 fg (N (G (I (G a7)))) nC (d0 (O (E (E (G a9)))) nS)
lemma Az:U fo dx 11:=j4 nT
lemma Bd:U fo dm 11:=Y (O (I (I (G a7)))) Az
lemma fC:Z b8 dm 14 dm:=Qx (c6 (O (I (E c5))) (O (N (J (J f1))))) (F (a8 4093 Mg) (F Y3 (F Q7 (F Bd a4)))) tE
lemma fD:Z b8 dw 14 dw:=g6 g5 g7 (N (I (I (G a7)))) F5
lemma fE:Z b8 dy 14 dy:=g6 g5 g7 (O (J (J (I a7)))) C8
lemma Nk:U vm ds 4:=Y (N (J (J (I a7)))) l6
lemma Nl:U wp ds 4:=Y (O (E (J (I a7)))) F4
lemma Nm:U oz ds 6:=Y (N (E (J (I a7)))) o2
lemma Nn:U mt ds 6:=Y (O (G (J (I a7)))) r5
lemma fF:U qn ds 8:=Y (N (G (J (I a7)))) Q3
lemma No:U ms ds 8:=Y (O (I (J (I a7)))) Y3
lemma fG:U 62292471424 ds 9:=Y (N (I (J (I a7)))) J4
lemma fH:U 63265312384 ds 9:=Y (O (J (E (I a7)))) bC
lemma fI:U qy ds 6:=Y (N (J (E (I a7)))) o2
lemma Np:U pp ds 6:=Y (O (E (E (I a7)))) r5
lemma fJ:U ng ds 9:=d7 (J (J k6)) (F Nn (F Nm (F fI (F Np (F (a8 4087 Qf) (F (a8 4087 Bl) a4)))))) (E (J q3))
lemma fK:c7 6923904 5:=d6 (Y (N (E (E (I a7)))) (b9 s0))
lemma fL:U vQ ds 9:=d7 (O (E (J k6))) (F Nl (F Y5 (F No (F Np (F (a8 4087 fK) a4))))) (G (J q3))
set_option maxHeartbeats 0 in
lemma Wz:a5 sh 9001731200 54263818752 fp 0x10842108421084210 0x118c63295296b4e76 11 [] Hb ds=true:=by decide +kernel
lemma Nq:U sh ds 11:=d7 (N (E (J k6))) (F Mc (F (a8 4087 Bt) (F (a8 4087 tG) (F Nk (F Nl (F Nm (F Nn (F fF (F No (F fG (F fH (F fJ (F fL a4))))))))))))) Wz
lemma fM:Z b8 ds 14 ds:=g6 g5 g7 (O (G (E (I a7)))) Nq
lemma fN:U 20406153235 ek 8:=Y (N (G (E (I a7)))) u7
lemma fP:U ra ek 8:=Y (O (I (E (I a7)))) u7
lemma fQ:U vt dr 7:=d7 (O (G (J k6))) (F (b5 (N (J (I (G b6)))) Nb) a4) (I (J q3))
lemma fR:U 27262977625 ek 7:=Y (N (I (E (I a7)))) fQ
lemma fS:U ux ek 9:=d7 (N (G (J k6))) (F (b5 (N (G (E (J a7)))) Aa) (F (b5 (N (G (E (J a7)))) Mz) (F fR a4))) (J (E q3))
abbrev Dz:=l8 b8 jy He ek
abbrev Wj:=C2 b8 jy ni fq gm
abbrev Yg:List i1:=[⟨0,Nat.sub 0x295ace93 (f7 Dz),Dz⟩]
lemma Xa:Yg.all (Wj 14)=true:=by decide +kernel
lemma fT:Z b8 ek 14 ek:=L6 (c6 (O (I (E c5))) (N (N (J (J f1))))) (F (b5 (N (G (E (J a7)))) Ad) (F Nf (F (b5 (N (G (E (J a7)))) Ai) (F fN (F fP (F fS a4)))))) Xa
lemma fU:U 47256177452 eh 8:=Y (O (J (G (I a7)))) u7
lemma fV:U 41610 ee 4:=Y (N (J (G (I a7)))) j0
lemma Ao:U vz dr 7:=d7 (O (I (J k6))) (F (b5 (N (J (I (G b6)))) K0) (F (b5 (N (J (I (G b6)))) Ag) (F C6 a4))) (E (E q3))
lemma fW:U pm ed 7:=Y (O (E (G (I a7)))) Ao
lemma fX:U 15032443790 ed 7:=Y (N (E (G (I a7)))) Ao
lemma fY:U 10737418890 ee 4:=Y (O (G (G (I a7)))) j0
set_option maxHeartbeats 0 in
lemma Xb:a5 vp 9663726031 6442463744 0x7fffffffffffff gn 0x148c693 9 [] Hg ed=true:=by decide +kernel
lemma fZ:U vp ed 9:=d7 (N (I (J k6))) (F (b5 (N (G (G (I a7)))) R2) (F (b5 (O (I (G (I a7)))) fV) (F fW (F fX (F (b5 (O (I (G (I a7)))) fY) a4))))) Xb
lemma gA:U 31625054045 eh 9:=Y (N (I (G (I a7)))) fZ
abbrev Ea:=l8 b8 jy Hh eh
abbrev Wk:=C2 b8 jy ni fq gg
abbrev Yh:List i1:=[⟨0,Nat.sub 0x52b39ce95 (f7 Ea),Ea⟩]
lemma Xc:Yh.all (Wk 14)=true:=by decide +kernel
lemma gB:Z b8 eh 14 eh:=L6 (c6 (O (I (E c5))) (J (E (J f1)))) (F Ni (F Mw (F (b5 (O (J (I (I a7)))) Ad) (F (b5 (O (J (I (I a7)))) Ac) (F (b5 (O (J (I (I a7)))) Ai) (F fU (F gA a4))))))) Xc
lemma gC:U oj ec 7:=Y (N (J (I (I a7)))) x0
lemma gD:U ie ec 7:=Y (O (E (I (I a7)))) x0
lemma gE:U 749731840 dw 4:=Y (N (E (I (I a7)))) l6
lemma gF:U po dm 5:=d7 (J (E k6)) (F j0 a4) (G (E q3))
set_option maxHeartbeats 0 in
lemma Xd:a5 fz lw jh fr gm 0x2b594a92 10 [] Hj ec=true:=by decide +kernel
lemma Ap:U fz ec 10:=d7 (c6 (N (I (J c5))) (E (E (J f1)))) (F (b5 (O (G (I (I a7)))) Lp) (F (a8 2031 F0) (F gC (F gD (F (b5 (O (G (I (I a7)))) gE) (F (a8 2031 Y0) a4)))))) Xd
lemma Nr:U gl ec 11:=d7 (c6 (O (I (G c5))) (G (E (J f1)))) (F Ap a4) (I (E q3))
lemma gG:Z gh ec 12 []:=c8 (c6 (N (I (G c5))) (I (E (J f1)))) (F Nr a4) (J (G q3))
lemma gJ:U ve dv 10:=d7 (O (E (E k6))) (F Ar a4) (E (G q3))
lemma gK:Z gh dv 12 [fg]:=c8 (c6 (N (I (G c5))) (J (G (J f1)))) (F gJ a4) (G (G q3))
lemma gL:U gy ej 7:=Y (N (G (I (I a7)))) y8
lemma gM:U 44711283264 dy 5:=Y (O (I (I (I a7)))) gF
lemma gN:U nf dy 4:=Y (N (I (I (I a7)))) l6
lemma gO:U ja dm 7:=d7 (N (E (E k6))) (F Q4 a4) (I (G q3))
lemma gP:U ox dy 7:=Y (O (J (J (J b3)))) gO
lemma gQ:U iz dy 6:=Y (N (J (J (J b3)))) r5
lemma Ns:U vX dv 3:=Y (O (E (J (J b3)))) C6
lemma gR:U 323747840 eb 4:=Y (N (E (J (J b3)))) l6
lemma gS:U mu eb 6:=Y (O (G (J (J b3)))) r5
lemma Nt:U ua dv 8:=d7 (O (G (E k6))) (F (b5 (N (J (E (G a7)))) Aj) (F Ns (F (b5 (O (J (E (G a7)))) R4) (F (b5 (O (J (E (G a7)))) gR) (F (b5 (O (J (E (G a7)))) gS) a4))))) (J (I q3))
lemma gT:U 755161920 ej 8:=Y (N (G (J (J b3)))) Nt
lemma gU:U 31625170944 dy 7:=Y (O (I (J (J b3)))) m6
lemma gV:U np dy 7:=Y (N (I (J (J b3)))) Nc
lemma R9:U kk dq 4:=Y (O (J (E (J b3)))) p5
set_option maxHeartbeats 0 in
lemma Xf:a5 gi pn pa fk kl 0x2d69ce549dab3 11 [] Hr ej=true:=by decide +kernel
lemma As:U gi ej 11:=d7 (c6 (J (I c5)) (E (G (J f1)))) (F gL (F (b5 (N (J (E (J b3)))) gM) (F (b5 (N (J (E (J b3)))) gN) (F (b5 (N (J (E (J b3)))) gP) (F (b5 (N (J (E (J b3)))) gQ) (F gT (F (b5 (N (J (E (J b3)))) gU) (F (b5 (N (J (E (J b3)))) gV) (F (b5 (O (E (E (J b3)))) F7) (F (b5 (O (E (E (J b3)))) R9) a4)))))))))) Xf
lemma gW:Z gh ej 12 [fl,fg]:=c8 (c6 (N (I (G c5))) (G (G (J f1)))) (F As a4) (E (I q3))
lemma R5:U oj du 7:=Y (N (E (E (J b3)))) x0
lemma gX:U vj ds 6:=d7 (N (G (E k6))) (F Nk a4) (G (I q3))
lemma R6:U qr dq 6:=Y (O (G (E (J b3)))) gX
lemma Nu:U uo dx 6:=d7 (O (I (E k6))) (F (a8 4091 Q8) a4) (I (I q3))
lemma R7:U qm dq 6:=Y (N (G (E (J b3)))) Nu
lemma gY:U 32723435520 dq 6:=Y (O (I (E (J b3)))) Nu
lemma gZ:U vc du 8:=d7 (N (I (E k6))) (F (b5 (N (I (E (J b3)))) gY) a4) (J (J q4))
lemma Nv:U uu du 8:=Y (O (J (G (J b3)))) gZ
set_option maxHeartbeats 0 in
lemma Xg:a5 ip s7 s3 gc gg 0x52319ce74 9 [] Hw du=true:=by decide +kernel
lemma Nx:U ip du 9:=d7 (c6 (J (J c5)) (I (G (J f1)))) (F (b5 (N (I (E (J b3)))) K2) (F (a8 3823 x7) (F (a8 3823 B2) (F (a8 3823 x6) (F (b5 (N (I (E (J b3)))) K3) (F (b5 (N (J (G (J b3)))) Nw) (F (b5 (N (J (G (J b3)))) F6) a4))))))) Xg
lemma Ny:U ug du 5:=d7 (J (G k6)) a4 (E (J q4))
lemma Nz:U jn du 7:=d7 (O (E (G k6))) (F Ny a4) (G (J q4))
lemma hE:U 40349358400 du 7:=Y (O (E (G (J b3)))) Nz
set_option maxHeartbeats 0 in
lemma Xh:a5 sw 1082278208 39276779520 jd 528 561 9 [] Hz du=true:=by decide +kernel
lemma Oa:U sw du 9:=d7 (N (E (G k6))) (F Nz (F hE a4)) Xh
set_option maxHeartbeats 0 in
lemma Xi:a5 gh lm mb fy rg 0xbca53ad697bdad5 12 [fh,fl,fg] Ia du=true:=by decide +kernel
lemma hH:Z gh du 12 [fh,fl,fg]:=c8 (c6 (N (I (G c5))) (J (I (J f1)))) (F (a8 3823 x9) (F (a8 3823 B4) (F (a8 3823 x7) (F (b5 (N (I (E (J b3)))) K2) (F (b5 (N (J (G (J b3)))) J1) (F R5 (F (b5 (N (I (E (J b3)))) R6) (F (b5 (N (I (E (J b3)))) R7) (F Nv (F Nx (F Oa (F (b5 (N (J (G (J b3)))) F6) a4)))))))))))) Xi
lemma hJ:U 53448278016 ec 7:=Y (N (E (G (J b3)))) x0
lemma Ob:U kg dw 6:=Y (O (G (G (J b3)))) o2
lemma hQ:U kh dw 6:=Y (N (G (G (J b3)))) o2
lemma hU:U 52357496832 dq 4:=Y (O (I (G (J b3)))) l6
set_option maxHeartbeats 0 in
lemma Xj:a5 uz 1350567232 uO gc gn 0x159ce53 10 [] Ib ec=true:=by decide +kernel
lemma hV:U uz ec 10:=d7 (O (G (G k6))) (F (b5 (O (G (I (I a7)))) Qh) (F hJ (F (b5 (O (G (I (I a7)))) Ob) (F (b5 (O (G (I (I a7)))) hQ) (F (b5 (N (I (G (J b3)))) hU) a4))))) Xj
lemma hW:U 57811619840 dz 10:=Y (O (J (I (J b3)))) hV
lemma hX:U jj dz 11:=d7 (c6 (O (E (I c5))) (E (I (J f1)))) (F hW a4) (I (J q4))
lemma hY:Z gh dz 12 [fj,fh,fl,fg]:=c8 (c6 (N (I (G c5))) (G (I (J f1)))) (F hX a4) (J (E q4))
lemma R8:U tc dq 4:=Y (N (J (I (J b3)))) p5
lemma At:U ol dq 4:=Y (O (E (I (J b3)))) l6
lemma Au:U ur dq 4:=Y (N (E (I (J b3)))) l6
lemma hZ:U qn dq 7:=Y (O (G (I (J b3)))) G3
lemma sC:Z jj du 9 []:=c8 (c6 (O (E (I c5))) (I (I (J f1)))) (F (b5 (N (I (E (J b3)))) F7) (F (b5 (N (I (E (J b3)))) R8) (F (a8 3823 G4) (F (a8 3823 x7) (F (b5 (N (I (E (J b3)))) R7) (F (b5 (N (I (E (J b3)))) R6) (F (b5 (N (I (E (J b3)))) C7) (F Nv a4)))))))) (E (E q4))
lemma sD:Z jj dq 9 [fj]:=c8 (c6 (O (E (I c5))) (J (J (E f1)))) (F F7 (F R8 (F (a8 4079 G4) (F (a8 4079 x7) (F R7 (F R6 (F C7 a4))))))) (G (E q4))
lemma sE:Z jj dq 9 []:=d4 fj (N (G (I (J b3)))) sC (d0 (O (J (E (E b6)))) sD)
lemma iA:U jj dq 9:=j4 sE
lemma iB:U qp el 7:=Y (O (I (I (J b3)))) x0
lemma iC:Z gr el 9 []:=c8 (c6 (N (E (I c5))) (E (J (E f1)))) (F iB a4) (I (E q4))
lemma iD:U gy es 7:=Y (N (I (I (J b3)))) y8
lemma iE:Z gr es 9 [fg]:=c8 (c6 (N (E (I c5))) (G (J (E f1)))) (F iD a4) (J (G q4))
lemma iH:U gy ef 7:=Y (O (J (J (E b3)))) y8
lemma iI:Z gr ef 9 [fl,fg]:=c8 (c6 (N (E (I c5))) (I (J (E f1)))) (F iH a4) (E (G q4))
lemma iJ:U qp ex 7:=Y (N (J (J (E b3)))) x0
lemma iK:Z gr ex 9 [fm,fl,fg]:=c8 (c6 (N (E (I c5))) (J (E (E f1)))) (F iJ a4) (G (G q4))
lemma iM:U 26843547200 dm 4:=Y (O (E (J (E b3)))) j0
set_option maxHeartbeats 0 in
lemma Xk:a5 gr re nj fr gm 0x2929d291 9 [fm,fh,fl,fg] Ii dm=true:=by decide +kernel
lemma iN:Z gr dm 9 [fm,fh,fl,fg]:=c8 (c6 (N (E (I c5))) (E (E (E f1)))) (F G3 (F Ah (F Lv (F (a8 4093 Bp) (F (a8 4093 Lr) (F iM a4)))))) Xk
lemma iO:Z gr dm 9 [fm,fl,fg]:=d4 fh (N (J (J (E b6)))) iK (d0 (N (E (J (E b3)))) iN)
lemma iP:Z gr dm 9 [fl,fg]:=d4 fm (O (I (G (E a7)))) iI (d0 (O (G (J (E b3)))) iO)
lemma iQ:Z gr dm 9 [fg]:=d4 fl (N (G (J (E b3)))) iE (d0 (O (I (J (E b3)))) iP)
lemma iR:Z gr dm 9 []:=d4 fg (O (J (I (E a7)))) iC (d0 (O (E (E (G a9)))) iQ)
lemma iS:U gr dm 9:=j4 iR
lemma iT:U gr dq 9:=Y (N (I (J (E b3)))) iS
lemma iU:U 13110400 dw 4:=Y (O (J (E (E b3)))) p5
lemma iV:U vR el 8:=d7 (N (G (G k6))) (F (b5 (N (J (G (E a7)))) Ob) (F (b5 (O (E (G (E a7)))) Q5) (F (b5 (O (E (G (E a7)))) C5) (F (a8 2045 G1) (F (b5 (N (J (G (E a7)))) iU) a4))))) (I (G q4))
lemma iW:Z gj el 9 []:=c8 (c6 (N (E (J c5))) (G (E (E f1)))) (F iV a4) (J (I q4))
lemma iX:Z gj ei 9 [fg]:=c8 (c6 (N (E (J c5))) (I (E (E f1)))) (F Y7 a4) (E (I q4))
lemma iY:U tq es 7:=Y (N (J (E (E b3)))) y8
lemma iZ:Z gj es 9 [fj,fg]:=c8 (c6 (N (E (J c5))) (J (G (E f1)))) (F iY a4) (G (I q4))
lemma jA:U tq ey 7:=Y (O (E (E (E b3)))) y8
lemma jB:Z gj ey 9 [fj,fl,fg]:=c8 (c6 (N (E (J c5))) (E (G (E f1)))) (F jA a4) (I (I q4))
lemma Oc:U 208000 dm 4:=Y (N (E (E (E b3)))) j0
set_option maxHeartbeats 0 in
lemma Xl:a5 gj os oq fr gg 0x5271a5294 9 [ft,fj,fl,fg] Io dm=true:=by decide +kernel
lemma jC:Z gj dm 9 [ft,fj,fl,fg]:=c8 (c6 (N (E (J c5))) (G (G (E f1)))) (F Q5 (F C5 (F J3 (F Q6 (F An (F (a8 4093 G1) (F Oc a4))))))) Xl
lemma jD:Z gj dm 9 [fj,fl,fg]:=d4 ft (O (G (E (E b3)))) jB (d0 (N (G (E (E b3)))) jC)
lemma jE:Z gj dm 9 [fj,fg]:=d4 fl (N (G (J (E b3)))) iZ (d0 (O (I (E (E b3)))) jD)
lemma jF:Z gj dm 9 [fg]:=d4 fj (N (I (I (J b6)))) iX (d0 (O (J (E (G a9)))) jE)
lemma jG:Z gj dm 9 []:=d4 fg (O (J (I (E a7)))) iW (d0 (O (E (E (G a9)))) jF)
lemma jH:U gj dm 9:=j4 jG
lemma jI:U nh eb 9:=Y (N (I (E (E b3)))) jH
lemma jJ:U gi eb 10:=d7 (c6 (J (I c5)) (I (G (E f1)))) (F jI a4) (J (J q5))
lemma jK:Z gi dv 10 []:=k8 [] (b5 (O (J (E (G a7)))) jJ)
lemma Od:U pt du 5:=Y (O (J (G (E b3)))) Ny
set_option maxHeartbeats 0 in
lemma Xm:a5 jg vA wd im 16 18 8 [] Iq du=true:=by decide +kernel
lemma Aw:U jg du 8:=d7 (O (I (G k6))) (F Od a4) Xm
lemma jL:U oy ec 8:=Y (N (J (G (E b3)))) Aw
lemma jM:U uv ec 9:=d7 (N (I (G k6))) (F jL a4) (E (J q5))
lemma jN:Z gi ec 10 [fl]:=c8 (c6 (J (I c5)) (J (I (E f1)))) (F jM a4) (G (J q5))
lemma jO:Z gi ej 10 [fl,fg]:=k8 [fl,fg] (Bq (by decide) (As))
lemma jP:Z gi du 10 [fh,fl,fg]:=c8 (c6 (J (I c5)) (E (I (E f1)))) (F Nx a4) (I (J q5))
lemma jQ:U 27917395584 dm 6:=Y (O (E (G (E b3)))) r5
lemma jR:U 45097331328 dm 6:=Y (N (E (G (E b3)))) o2
lemma jS:U 63250108032 dm 7:=Y (O (G (G (E b3)))) S2
lemma jT:U ri dm 7:=d7 (O (J (I k6))) (F Lw (F Ah (F K1 a4))) (J (E q5))
lemma jU:U 973319808 dm 7:=Y (N (G (G (E b3)))) jT
lemma Oe:U si dm 9:=d7 (N (J (I k6))) (F Oc (F jQ (F jR (F jS (F jU a4))))) (E (E q5))
lemma jV:U 57797729600 dp 9:=Y (O (I (G (E b3)))) Oe
lemma jW:U gi dp 10:=d7 (c6 (J (I c5)) (G (I (E f1)))) (F jV a4) (G (E q5))
lemma jX:Z gi dz 10 [fj,fh,fl,fg]:=k8 [fj,fh,fl,fg] (b5 (O (I (E (G a7)))) jW)
set_option maxHeartbeats 0 in
lemma Xn:a5 gi pn pa fk gg 0x52b5956b1 10 [fm,fj,fh,fl,fg] Ix dq=true:=by decide +kernel
lemma jY:Z gi dq 10 [fm,fj,fh,fl,fg]:=c8 (c6 (J (I c5)) (I (I (E f1)))) (F (a8 4079 Bk) (F F7 (F K4 (F K3 (F K2 (F Aq (F (a8 4079 B2) a4))))))) Xn
lemma jZ:Z gi dq 10 [fj,fh,fl,fg]:=d4 fm (N (I (G (E b3)))) jX (d0 (O (J (I (E b3)))) jY)
lemma kA:Z gi dq 10 [fh,fl,fg]:=d4 fj (N (G (I (J b3)))) jP (d0 (N (J (I (E b3)))) jZ)
lemma kB:Z gi dq 10 [fl,fg]:=d4 fh (O (E (I (E b3)))) jO (d0 (N (E (I (E b3)))) kA)
lemma kC:Z gi dq 10 [fl]:=d4 fg (O (G (I (E b3)))) jN (d0 (N (G (I (E b3)))) kB)
lemma kD:Z gi dq 10 []:=d4 fl (O (I (I (E b3)))) jK (d0 (O (I (G (J b6)))) kC)
lemma kE:U gi dq 10:=j4 kD
lemma kF:Z gl ec 10 []:=k8 [] (Bq (by decide) (Nr))
lemma kG:U 54774205632 em 8:=Y (N (I (I (E b3)))) Nt
lemma kH:Z gp em 9 []:=c8 (c6 (G (I c5)) (O (J (G f1)))) (F kG a4) (I (E q5))
lemma Of:U gp dz 10:=Y (O (J (J (G b3)))) Ap
lemma kI:Z gp dz 9 [fu]:=k8 [fu] (Bq (by decide) (Of))
lemma kJ:U 20724843712 ef 8:=Y (N (J (J (G b3)))) u7
lemma kK:Z gp ef 9 [fs,fu]:=c8 (c6 (G (I c5)) (O (N (J (G f1))))) (F kJ a4) (J (G q5))
lemma Og:U vl dp 4:=Y (O (E (J (G b3)))) l6
lemma rR:Z gp eg 9 [4032,fs,fu]:=c8 (c6 (G (I c5)) (N (N (J (G f1))))) (F (b5 (N (E (J (G b3)))) Y2) (F (b5 (N (E (J (G b3)))) Am) (F (b5 (O (G (J (G b3)))) Y6) (F (b5 (N (E (J (G b3)))) Q1) (F (b5 (N (E (J (G b3)))) Og) (F (b5 (N (E (J (G b3)))) Ax) a4)))))) (E (G q5))
set_option maxHeartbeats 0 in
lemma Yd:a5 gp tm sl fr gm 0x294a4e92 9 [4032,fx,fs,fu] Kq dp=true:=by decide +kernel
lemma rS:Z gp dp 9 [4032,fx,fs,fu]:=c8 (c6 (G (I c5)) (J (E (G f1)))) (F Y2 (F Am (F (a8 4031 P8) (F Q1 (F Og (F Ax a4)))))) Yd
lemma kL:Z gp dp 9 [4032,fs,fu]:=d4 fx (O (I (G (I a9)))) rR (d0 (N (G (J (G b3)))) rS)
lemma kM:Z gp dp 9 [fs,fu]:=d4 4032 (O (E (G (I a9)))) kK (d0 (O (I (J (G b3)))) kL)
lemma kN:Z gp dp 9 [fu]:=d4 fs (N (I (J (G b3)))) kI (d0 (O (J (E (G b3)))) kM)
lemma kO:Z gp dp 9 []:=d4 fu (O (J (I (I a9)))) kH (d0 (N (J (I (I a9)))) kN)
lemma kP:U gp dp 9:=j4 kO
lemma Oh:U fz dy 9:=Y (N (J (E (G b3)))) kP
lemma kQ:U gl dy 10:=d7 (c6 (O (I (G c5))) (E (E (G f1)))) (F Oh a4) (G (G q5))
lemma kR:Z gl ej 10 [fg]:=k8 [fg] (b5 (N (J (E (J b3)))) kQ)
lemma kS:U 13048945 dr 7:=Y (O (E (E (G b3)))) Ao
set_option maxHeartbeats 0 in
lemma Xo:a5 vU 277021809 558110720 jd gm 0x2358d291 9 [] Jb dr=true:=by decide +kernel
lemma kT:U vU dr 9:=d7 (O (E (I k6))) (F (b5 (N (E (G (G a9)))) Ab) (F (b5 (N (J (I (G b6)))) K0) (F (b5 (N (J (I (G b6)))) Ag) (F (b5 (N (E (G (G a9)))) Nd) (F Oi (F kS a4)))))) Xo
lemma kU:U 1023663936 dv 9:=Y (N (E (E (G b3)))) kT
lemma kV:Z gl dv 10 [fh,fg]:=c8 (c6 (O (I (G c5))) (G (E (G f1)))) (F kU a4) (I (G q5))
lemma Oj:U mv dp 8:=Y (O (G (E (G b3)))) C4
lemma kW:U gl dp 10:=d7 (c6 (O (I (G c5))) (I (E (G f1)))) (F Oj a4) (J (I q5))
lemma kX:Z gl dz 10 [fh,fl,fg]:=k8 [fh,fl,fg] (b5 (O (I (E (G a7)))) kW)
lemma kY:Z gl du 10 [fm,fh,fl,fg]:=c8 (c6 (O (I (G c5))) (J (G (G f1)))) (F R5 a4) (E (I q5))
set_option maxHeartbeats 0 in
lemma Xp:a5 gl rt rp fp gv 0x148d295ad6b5 10 [fm,fj,fh,fl,fg] Jf dq=true:=by decide +kernel
lemma kZ:Z gl dq 10 [fm,fj,fh,fl,fg]:=c8 (c6 (O (I (G c5))) (E (G (G f1)))) (F R8 (F At (F Au (F R9 (F Av (F (a8 4079 B4) (F (a8 4079 P8) (F (a8 4079 J2) (F (a8 4079 F0) a4))))))))) Xp
lemma lA:Z gl dq 10 [fm,fh,fl,fg]:=d4 fj (N (G (I (J b3)))) kY (d0 (N (G (E (G b3)))) kZ)
lemma lB:Z gl dq 10 [fh,fl,fg]:=d4 fm (N (I (G (E b3)))) kX (d0 (O (I (E (G b3)))) lA)
lemma lC:Z gl dq 10 [fh,fg]:=d4 fl (O (I (I (E b3)))) kV (d0 (N (I (E (G b3)))) lB)
lemma lD:Z gl dq 10 [fg]:=d4 fh (O (E (I (E b3)))) kR (d0 (O (E (I (E b6)))) lC)
lemma lE:Z gl dq 10 []:=d4 fg (O (G (I (E b3)))) kF (d0 (O (E (E (G a9)))) lD)
lemma lF:U gl dq 10:=j4 lE
lemma lG:U qt dw 8:=Y (O (J (G (G b3)))) C4
lemma lH:Z gq dw 10 []:=c8 (c6 (O (I (I c5))) (G (G (G f1)))) (F (a8 2047 A9) (F lG a4)) (G (I q5))
lemma lI:Z gq dy 10 [fg]:=c8 (c6 (O (I (I c5))) (I (G (G f1)))) (F (a8 3583 A9) (F Oh a4)) (I (I q5))
lemma lJ:Z fz du 9 []:=c8 (c6 (N (I (J c5))) (J (I (G f1)))) (F R5 a4) (O (J r3))
lemma lK:U oj ew 7:=Y (N (J (G (G b3)))) x0
lemma lL:Z fz ew 9 [fs]:=c8 (c6 (N (I (J c5))) (E (I (G f1)))) (F lK a4) (O (N (J r3)))
lemma lM:U 749914880 en 8:=Y (O (E (G (G b3)))) u7
lemma lN:Z fz en 9 [fx,fs]:=c8 (c6 (N (I (J c5))) (G (I (G f1)))) (F lM a4) (N (N (J r3)))
lemma lO:U fz dm 9:=d7 (c6 (N (I (J c5))) (I (I (G f1)))) (F Q3 (F Q4 (F Z0 (F Q5 (F J3 (F Y9 (F j0 a4))))))) (J (E r3))
lemma lP:Z fz ei 9 [ik,fx,fs]:=k8 [ik,fx,fs] (b5 (N (I (J (E b6)))) lO)
set_option maxHeartbeats 0 in
lemma Xq:a5 fz lw jh fr gm 0x29295294 9 [4032,ik,fx,fs] Jm dt=true:=by decide +kernel
lemma lQ:Z fz dt 9 [4032,ik,fx,fs]:=c8 (c6 (N (I (J c5))) (J (J (I f1)))) (F F6 (F P9 (F J1 (F (a8 3839 E9) (F (a8 3839 x9) (F S0 a4)))))) Xq
lemma lR:Z fz dt 9 [ik,fx,fs]:=d4 4032 (N (E (G (G b3)))) lP (d0 (O (G (G (G b3)))) lQ)
lemma lS:Z fz dt 9 [fx,fs]:=d4 ik (N (G (G (G b3)))) lN (d0 (O (I (G (G b3)))) lR)
lemma lT:Z fz dt 9 [fs]:=d4 fx (N (I (G (G b3)))) lL (d0 (O (J (I (G b3)))) lS)
lemma lU:Z fz dt 9 []:=d4 fs (N (J (I (G b3)))) lJ (d0 (O (G (I (J a9)))) lT)
lemma lV:U fz dt 9:=j4 lU
lemma lW:Z gq dt 10 [fh,fg]:=c8 (c6 (O (I (I c5))) (E (J (I f1)))) (F (a8 3839 A9) (F lV a4)) (E (E r3))
lemma lX:Z gq dp 10 [fj,fh,fg]:=c8 (c6 (O (I (I c5))) (G (J (I f1)))) (F Oj (F Y4 a4)) (G (E r3))
set_option maxHeartbeats 0 in
lemma Yc:a5 gq pv pg fk my 0x56b594e9485231 10 [fm,fj,fh,fg] Km dq=true:=by decide +kernel
lemma rM:Z gq dq 10 [fm,fj,fh,fg]:=c8 (c6 (O (I (I c5))) (I (J (I f1)))) (F (a8 4079 D0) (F (a8 4079 J2) (F (a8 4079 G4) (F (a8 4079 A9) (F (a8 4079 F0) (F (a8 4079 x6) (F (a8 4079 E9) (F K3 (F At (F Au (F R9 a4))))))))))) Yc
lemma rN:Z gq a3 10 [fs,fm,fj,fh,fg]:=c8 (c6 (O (I (I c5))) (J (E (I f1)))) (F (b9 D0) (F (b9 J2) (F (b9 G4) (F (b9 A9) (F (b9 F0) (F (b9 x6) (F (b9 E9) a4))))))) (I (E r3))
lemma lY:Z gq a3 10 [fm,fj,fh,fg]:=d4 fs (N (E (I (J a9)))) rM (d0 (O (E (I (G b3)))) rN)
lemma lZ:Z gq a3 10 [fj,fh,fg]:=d4 fm (O (I (J (G a9)))) lX (d0 (N (G (J (E a7)))) lY)
lemma mA:Z gq a3 10 [fh,fg]:=d4 fj (N (J (I (J a9)))) lW (d0 (O (I (J (E a7)))) lZ)
lemma mB:Z gq a3 10 [fg]:=d4 fh (O (E (J (G a9)))) lI (d0 (O (E (I (E b6)))) mA)
lemma mC:Z gq a3 10 []:=d4 fg (N (J (E (G a9)))) lH (d0 (O (E (E (G a9)))) mB)
lemma mD:c7 gq 10:=d6 (j4 mC)
lemma mE:U rj dw 9:=Y (N (E (I (G b3)))) Oe
lemma Ol:U gu dw 10:=d7 (c6 (N (I (I c5))) (E (E (I f1)))) (F Ok (F mE a4)) (J (G r3))
lemma mF:Z gu ec 10 []:=k8 [] (b5 (O (G (I (I a7)))) Ol)
lemma Om:U wm dv 3:=Y (O (G (I (G b3)))) C6
lemma mG:U vS dv 7:=d7 (N (E (I k6))) (F (b5 (O (J (E (G a7)))) R4) (F (b5 (N (J (E (G a7)))) C7) (F Om a4))) (E (G r3))
lemma mH:U rk eb 7:=Y (N (G (I (G b3)))) B0
lemma mI:U rl eb 5:=Y (O (I (I (G b3)))) r4
set_option maxHeartbeats 0 in
lemma Xr:a5 rj 277038400 626268160 fv io 0x9c635ace94 9 [] Jr dv=true:=by decide +kernel
lemma mJ:U rj dv 9:=d7 (O (G (I k6))) (F (b5 (O (J (E (G a7)))) R4) (F (b5 (N (J (E (G a7)))) C7) (F (a8 3055 B4) (F Ns (F Om (F mG (F (b5 (O (J (E (G a7)))) mH) (F (b5 (O (J (E (G a7)))) mI) a4)))))))) Xr
lemma mK:Z gu dv 10 [fg]:=c8 (c6 (N (I (I c5))) (G (E (I f1)))) (F mJ a4) (G (G r3))
lemma mL:Z gu du 10 [fl,fg]:=c8 (c6 (N (I (I c5))) (I (E (I f1)))) (F Oa a4) (I (G r3))
lemma mM:U gu dp 10:=Y (N (I (I (G b3)))) Ol
lemma mN:Z gu dz 10 [fj,fl,fg]:=k8 [fj,fl,fg] (b5 (O (I (E (G a7)))) mM)
lemma Pf:c7 uS 5:=d6 (Y (O (J (J (I b3)))) (b9 J5))
set_option maxHeartbeats 0 in
lemma Xs:a5 gu tn sk fk io 0xa5274a52b5 10 [fm,fj,fl,fg] Ju dq=true:=by decide +kernel
lemma mO:Z gu dq 10 [fm,fj,fl,fg]:=c8 (c6 (N (I (I c5))) (J (G (I f1)))) (F K4 (F C7 (F (a8 4079 x7) (F (a8 4079 B4) (F (a8 4079 P8) (F (a8 4079 E9) (F (a8 4079 On) (F (a8 4079 Pf) a4)))))))) Xs
lemma mP:Z gu dq 10 [fj,fl,fg]:=d4 fm (N (I (G (E b3)))) mN (d0 (N (J (J (I b3)))) mO)
lemma mQ:Z gu dq 10 [fl,fg]:=d4 fj (N (G (I (J b3)))) mL (d0 (O (E (J (I b3)))) mP)
lemma mR:Z gu dq 10 [fg]:=d4 fl (O (I (I (E b3)))) mK (d0 (O (I (J (E b3)))) mQ)
lemma mS:Z gu dq 10 []:=d4 fg (O (G (I (E b3)))) mF (d0 (O (E (E (G a9)))) mR)
lemma mT:U gu dq 10:=j4 mS
abbrev Wf:=l8 gh lm Jv dq
abbrev Wl:=C2 gh lm mb fy ic
abbrev X8:=u0 fy ic sf 12 [fm,fj,fh,fl,fg] gh Wf
abbrev P3:=X8.flatMap (fun s=>u5 gh fy ic 11 (true,s))
abbrev P2:=W7 gh lm mb fy ic 11
set_option maxHeartbeats 0 in
lemma Vs:(P3.take 13).all (P2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vt:((P3.drop 13).take 5).all (P2)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vu:(P3.drop 18).all (P2)=true:=by decide +kernel
lemma Wd:P3.all (P2)=true:=Br Vs (w3 Vt Vu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:X8.all (Wl 12)=true:=T2 gh lm mb fy ic 9 X8 (by decide +kernel) Wd
lemma mU:Z gh dq 12 [fm,fj,fh,fl,fg]:=c8 (c6 (N (I (G c5))) (E (G (I f1)))) (F (a8 4079 F0) (F K3 (F (a8 4079 P8) (F (a8 4079 Bk) (F (a8 4079 D0) (F (a8 4079 B4) (F R6 (F C7 (F K2 (F Aq (F R7 (F (a8 4079 x7) (F (a8 4079 G4) (F F7 (F K4 (F R8 (F At (F Au (F R9 (F Av (F hZ (F iA (F iT (F kE (F lF (F (a8 4079 mD) (F mT (F (a8 4079 Pf) (F (a8 4079 Pe) a4))))))))))))))))))))))))))))) Xt
lemma mV:Z gh dq 12 [fj,fh,fl,fg]:=d4 fm (N (I (G (E b3)))) hY (d0 (O (J (I (E b3)))) mU)
lemma mW:Z gh dq 12 [fh,fl,fg]:=d4 fj (N (G (I (J b3)))) hH (d0 (N (J (I (E b3)))) mV)
lemma mX:Z gh dq 12 [fl,fg]:=d4 fh (O (E (I (E b3)))) gW (d0 (N (E (I (E b3)))) mW)
lemma mY:Z gh dq 12 [fg]:=d4 fl (O (I (I (E b3)))) gK (d0 (O (I (J (E b3)))) mX)
lemma mZ:Z gh dq 12 []:=d4 fg (O (G (I (E b3)))) gG (d0 (O (E (E (G a9)))) mY)
lemma nA:U gh dq 12:=j4 mZ
lemma nB:Z b8 dq 14 dq:=g6 g5 g7 (N (E (J (I b3)))) nA
lemma nU:Z b8 dx 14 dx:=g6 g5 g7 (O (G (J (I b3)))) Az
lemma nV:Z fo eo 11 []:=k8 [] (b5 (N (G (J (I b3)))) F5)
lemma nW:Z fo fe 11 [fg]:=k8 [fg] (b5 (O (I (J (I b3)))) C8)
lemma nX:U la du 8:=Y (N (I (J (I b3)))) Ay
set_option maxHeartbeats 0 in
lemma Xv:a5 fw rv ro fv gg 0x4692a56b1 10 [] Kb du=true:=by decide +kernel
lemma Ba:U fw du 10:=d7 (c6 (G (E c5)) (G (G (I f1)))) (F Aw (F (b5 (N (J (G (J b3)))) J1) (F (b5 (N (J (G (J b3)))) F6) (F Od (F R5 (F (a8 3823 Q8) (F nX a4))))))) Xv
lemma Ot:U it ev 10:=Y (O (J (E (I b3)))) Ba
lemma nY:Z fo ev 11 [fh,fg]:=c8 (c6 (G (G c5)) (I (G (I f1)))) (F Ot a4) (J (I r3))
lemma Ou:U it fb 10:=Y (N (J (E (I b3)))) Ba
lemma nZ:Z fo fb 11 [fj,fh,fg]:=c8 (c6 (G (G c5)) (J (I (I f1)))) (F Ou a4) (E (I r3))
lemma oA:Z fo em 11 [ft,fj,fh,fg]:=k8 [ft,fj,fh,fg] (b5 (O (E (E (I b3)))) x5)
lemma oB:U pl ea 4:=Y (N (E (E (I b3)))) j0
lemma oC:U ll ea 4:=Y (O (G (E (I b3)))) j0
lemma oD:U pd ea 8:=Y (N (G (E (I b3)))) C4
lemma oE:U 49404185472 ea 8:=Y (O (I (E (I b3)))) C4
lemma oF:U ga ea 9:=Y (N (I (E (I b3)))) J4
set_option maxHeartbeats 0 in
lemma Xw:a5 fo ku km fp gv 0x1194ad6ace31 11 [fm,ft,fj,fh,fg] Ke ea=true:=by decide +kernel
lemma oG:Z fo ea 11 [fm,ft,fj,fh,fg]:=c8 (c6 (G (G c5)) (E (I (I f1)))) (F (a8 4063 A9) (F (a8 4063 R1) (F (a8 4063 S4) (F (a8 4063 Bl) (F oB (F oC (F oD (F oE (F oF a4))))))))) Xw
lemma oH:Z fo ea 11 [ft,fj,fh,fg]:=d4 fm (O (J (G (I b3)))) oA (d0 (O (J (I (G a7)))) oG)
lemma oI:Z fo ea 11 [fj,fh,fg]:=d4 ft (N (J (G (I b3)))) nZ (d0 (O (E (I (G a7)))) oH)
lemma oJ:Z fo ea 11 [fh,fg]:=d4 fj (O (E (G (I b3)))) nY (d0 (O (I (J (E a7)))) oI)
lemma oK:Z fo ea 11 [fg]:=d4 fh (N (E (G (I b3)))) nW (d0 (O (E (I (E b6)))) oJ)
lemma oL:Z fo ea 11 []:=d4 fg (O (G (G (I b3)))) nV (d0 (O (E (E (G a9)))) oK)
lemma Bb:U fo ea 11:=j4 oL
lemma oM:Z b8 ea 14 ea:=g6 g5 g7 (N (G (G (I b3)))) Bb
lemma Bc:U fo ee 11:=Y (O (I (G (I b3)))) x5
lemma oN:Z b8 ee 14 ee:=g6 g5 g7 (N (I (G (I b3)))) Bc
lemma oO:Z fo ev 11 []:=k8 [] (b5 (O (J (I (I b3)))) Bb)
lemma Ov:U fo ds 11:=Y (N (J (I (I b3)))) Bb
lemma oP:Z fo ew 11 [fu]:=k8 [fu] (b5 (O (E (I (I b3)))) Ov)
lemma oQ:Z fo en 11 [fx,fu]:=k8 [fx,fu] (b5 (N (E (I (I b3)))) Az)
lemma oR:Z fo ei 11 [ik,fx,fu]:=k8 [ik,fx,fu] (b5 (N (I (J (E b6)))) Bd)
lemma oS:U ts dt 4:=Y (O (G (I (I b3)))) p5
lemma oT:U 47244643072 dt 4:=Y (N (G (I (I b3)))) l6
lemma oU:U rc dt 4:=Y (O (I (I (I b3)))) j0
lemma oV:U 1863680 dt 4:=Y (N (I (I (I b3)))) l6
lemma oW:U 7516221440 dt 4:=Y (O (J (J f0))) l6
lemma oX:U px dt 4:=Y (O (N (J (J f0)))) j0
lemma oY:U ga dt 9:=Y (N (N (J (J f0)))) Y1
lemma Pg:c7 vq 5:=d6 (Y (J (E (J f0))) (b9 J5))
lemma rF:c7 pe 5:=d6 (Y (E (E (J f0))) (b9 J5))
lemma rG:c7 15036112896 5:=d6 (Y (G (E (J f0))) (b9 Pg))
abbrev Wg:=l8 fo ku Kf dt
abbrev Wm:=C2 fo ku km fp jf
abbrev X9:=u0 fp jf vD 11 [4032,ik,fx,fu] fo Wg
abbrev X6:=X9.flatMap (fun s=>u5 fo fp jf 10 (true,s))
abbrev X4:=W7 fo ku km fp jf 10
set_option maxHeartbeats 0 in
lemma Vv:(X6.take 26).all (X4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Vw:(X6.drop 26).all (X4)=true:=by decide +kernel
lemma We:X6.all (X4)=true:=Br Vv Vw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:X9.all (Wm 11)=true:=T2 fo ku km fp jf 8 X9 (by decide +kernel) We
lemma oZ:Z fo dt 11 [4032,ik,fx,fu]:=c8 (c6 (G (G c5)) (G (I (I f1)))) (F (a8 3839 A9) (F (a8 3839 Z3) (F (a8 3839 Z2) (F S0 (F (a8 3839 Bn) (F (a8 3839 s0) (F P9 (F oS (F oT (F Ow (F Ox (F oU (F oV (F oW (F oX (F Oy (F oY (F (a8 3839 Pg) (F (a8 3839 rF) (F (a8 3839 rG) a4)))))))))))))))))))) Xx
lemma pA:Z fo dt 11 [ik,fx,fu]:=d4 4032 (N (E (G (G b3)))) oR (d0 (N (E (G (I a9)))) oZ)
lemma pB:Z fo dt 11 [fx,fu]:=d4 ik (N (G (G (G b3)))) oQ (d0 (N (G (G (I a9)))) pA)
lemma pC:Z fo dt 11 [fu]:=d4 fx (N (I (G (G b3)))) oP (d0 (N (I (G (I a9)))) pB)
lemma pD:Z fo dt 11 []:=d4 fu (I (E (J f0))) oO (d0 (N (J (I (I a9)))) pC)
lemma Oz:U fo dt 11:=j4 pD
lemma pE:Z b8 dt 14 dt:=g6 g5 g7 (J (G (J f0))) Oz
lemma S1:U ma eb 11:=Y (E (G (J f0))) Oz
lemma pF:Z b8 eb 14 eb:=g6 g5 g7 (G (G (J f0))) S1
set_option maxHeartbeats 0 in
lemma Xy:a5 ue 142770281 wf ir gv 0x16b4695aca31 10 [] Kg dr=true:=by decide +kernel
lemma Pc:U ue dr 10:=d7 (N (G (I k6))) (F u7 (F Ng (F (b5 (N (E (G (G a9)))) B0) (F (b5 (N (J (I (G b6)))) Mu) (F (b5 (N (J (I (G b6)))) K0) (F (b5 (N (E (G (G a9)))) J7) (F F3 (F Pa (F Pb a4))))))))) Xy
lemma pG:U uY dr 11:=d7 (O (I (I k6))) (F Pc a4) (G (I r3))
lemma pH:Z b8 dr 14 dr:=g6 g5 g7 (I (G (J f0))) pG
lemma pI:Z b8 ef 14 ef:=g6 g5 g7 (J (I (J f0))) (b5 (N (G (G (E a7)))) x5)
lemma pJ:Z b8 eu 14 eu:=g6 g5 g7 (E (I (J f0))) (b5 (O (E (G (G a7)))) x5)
lemma pK:Z b8 eg 14 eg:=g6 g5 g7 (G (I (J f0))) (b5 (N (E (J (G b3)))) x5)
lemma pL:Z b8 dz 14 dz:=g6 g5 g7 (I (I (J f0))) Of
lemma pM:Z b8 em 14 em:=g6 g5 g7 (J (J (E f0))) (b5 (O (E (E (I b3)))) x5)
lemma pN:U rb ed 8:=Y (E (J (E f0))) F3
lemma pO:U rd ed 8:=Y (G (J (E f0))) F3
lemma Xz:a5 s4 9664249871 6445871104 fr gn 0x118d291 10 [] Ki ed=true:=by decide +kernel
lemma Pd:U s4 ed 10:=d7 (N (I (I k6))) (F Mx (F (b5 (N (G (G (I a7)))) Nh) (F (b5 (N (G (G (I a7)))) Z4) (F pN (F pO a4))))) Xz
lemma pP:Z b8 ed 14 ed:=g6 g5 g7 (I (J (E f0))) Pd
lemma pQ:Z b8 ey 14 ey:=g6 g5 g7 (J (E (E f0))) (b5 (E (E (E f0))) Bc)
lemma pR:Z b8 fa 14 fa:=g6 g5 g7 (G (E (E f0))) Os
lemma pS:Z b8 (B 3959) 14 (B 3959):=g6 g5 g7 (I (E (E f0))) (b5 (J (G (E f0))) Bc)
lemma pT:U jg et 8:=Y (E (G (E f0))) Aw
lemma pU:U 704645760 ee 4:=Y (G (G (E f0))) l6
lemma pV:U ou ee 6:=Y (I (G (E f0))) o2
lemma pW:U lu ee 6:=Y (J (I (E f0))) o2
lemma pX:U 783813504 dq 8:=Y (E (I (E f0))) C4
lemma pY:U 170394240 dq 4:=Y (G (I (E f0))) F4
lemma pZ:U fw et 10:=d7 (c6 (G (E c5)) (I (I (I f1)))) (F (a8 3951 Qg) (F pT (F (b5 (I (I (E f0))) pU) (F (b5 (I (I (E f0))) pV) (F (b5 (I (I (E f0))) pW) (F (b5 (N (G (I (E a7)))) pX) (F (b5 (N (G (I (E a7)))) pY) a4))))))) (I (I r3))
lemma qA:Z b8 et 14 et:=g6 g5 g7 (O (J (G f0))) pZ
lemma qB:Z b8 fb 14 fb:=g6 g5 g7 (O (N (J (G f0)))) Ou
lemma qC:Z b8 ei 14 ei:=g6 g5 g7 (N (N (J (G f0)))) (b5 (N (I (J (E b6)))) Bd)
lemma qD:Z b8 en 14 en:=g6 g5 g7 (J (E (G f0))) Oo
lemma qE:Z b8 ew 14 ew:=g6 g5 g7 (E (E (G f0))) (b5 (O (E (I (I b3)))) Ov)
lemma qF:Z b8 du 14 du:=g6 g5 g7 (G (E (G f0))) Ba
lemma qG:Z b8 ev 14 ev:=g6 g5 g7 (I (E (G f0))) Ot
lemma qH:U 732695275 ep 10:=Y (J (G (G f0))) Pd
lemma qI:Z b8 ep 14 ep:=g6 g5 g7 (E (G (G f0))) qH
lemma qJ:Z b8 ex 14 ex:=g6 g5 g7 (G (G (G f0))) (b5 (N (J (I (J b6)))) C8)
lemma qK:Z b8 fd 14 fd:=g6 g5 g7 (I (G (G f0))) (b5 (O (E (J (G a7)))) C8)
lemma qL:Z b8 ez 14 ez:=g6 g5 g7 (J (I (G f0))) (b5 (E (I (G f0))) C8)
lemma qM:Z b8 ej 14 ej:=g6 g5 g7 (G (I (G f0))) As
lemma qN:Z b8 fe 14 fe:=g6 g5 g7 (I (I (G f0))) (b5 (O (I (J (I b3)))) C8)
lemma qO:Z b8 es 14 es:=g6 g5 g7 (J (J (I f0))) (b5 (E (J (I f0))) S1)
lemma qP:Z b8 (B 3067) 14 (B 3067):=g6 g5 g7 (G (J (I f0))) (b5 (I (J (I f0))) S1)
lemma qQ:Z b8 fc 14 fc:=g6 g5 g7 (J (E (I f0))) (b5 (O (G (E (J b6)))) Nq)
lemma qR:Z b8 dv 14 dv:=g6 g5 g7 (E (E (I f0))) Ar
lemma qS:Z b8 (B 3039) 14 (B 3039):=g6 g5 g7 (G (E (I f0))) (b5 (I (E (I f0))) S1)
lemma qT:U 44722031209 er 10:=Y (J (G (I f0))) Pc
lemma qU:Z b8 er 14 er:=g6 g5 g7 (E (G (I f0))) qT
lemma qV:Z b8 el 14 el:=g6 g5 g7 (G (G (I f0))) (b5 (N (J (G (E a7)))) F5)
lemma qW:Z b8 ff 14 ff:=g6 g5 g7 (I (G (I f0))) (b5 (O (J (J (G a7)))) F5)
lemma qX:Z b8 (B 2039) 14 (B 2039):=g6 g5 g7 (J (I (I f0))) (b5 (E (I (I f0))) F5)
lemma qY:Z b8 ec 14 ec:=g6 g5 g7 (G (I (I f0))) Ap
lemma qZ:Z b8 eo 14 eo:=g6 g5 g7 (I (I (I f0))) Oq
abbrev Um:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Uq:c9 b8 h8 ni fq 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tm:(u0 fq 0 0 14 [] b8 (l8 b8 h8 [] a3)).all (fun s=>Um.any (fun m=>s.ws.map H.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:c7 b8 14:=To Uq g5 Tm (F qZ (F qY (F qX (F qW (F qV (F qU (F fD (F qS (F qR (F qQ (F qP (F qO (F fT (F pF (F qN (F qM (F qL (F qK (F qJ (F qI (F fE (F qG (F qF (F qE (F qD (F qC (F gB (F pE (F qB (F qA (F pS (F pR (F pQ (F pP (F oN (F pM (F pL (F pK (F pJ (F pI (F pH (F eY (F oM (F nB (F fM (F nU (F fC (F eP (F bI a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev O9:List (Nat×Nat):=[(29,20),(28,22),(27,19),(26,18),(25,21),(24,23),(23,14),(22,16),(21,13),(20,12),(19,15),(18,17),(17,2),(16,4),(15,1),(14,0),(13,3),(12,5),(0,32),(4,34),(1,31),(5,30),(3,33),(2,35),(5,8),(4,10),(3,7),(2,6),(1,9),(0,11)]
abbrev z4:Nat:=19491975612
lemma Cz:z4≠0/\z4≠b8:=by decide +kernel
lemma Sr:x3 (Dt.map (fun p=>(z4:ℕ).testBit (6*p.1.val+p.2.val)))=z4:=by decide +kernel
lemma Ty:m2 O9 b8=b8:=by decide +kernel
lemma Tl:m2 O9 z4=h8&&&b8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tk:(F8 b8).image (m2 O9)=F8 b8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,W8 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19491975612:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
  rw [← Sr,g4,Ua,List.map_map]
  congr 1;unfold y7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=H5 (nu2:=1) (Ub z4 C.gates hF Cz.1 Cz.2 12 y7 (F8 b8) Dv Vh hinv C.output hfin) hs (by rw [Qr];exact hN)
 have moved:=Cc O9 b8 z4 14 1 (F8 b8) hb
 rw [Ty,Tl,Tk] at moved
 exact Tq moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Wb (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19491975612:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125030__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def X0:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,6]⟩,⟨.or,[9,12]⟩,⟨.or,[3,7]⟩,⟨.or,[0,8]⟩,⟨.or,[12,14]⟩,⟨.or,[9,15]⟩,⟨.and,[16,17]⟩,⟨.or,[4,18]⟩,⟨.or,[14,15]⟩,⟨.not,[19]⟩,⟨.or,[4,10]⟩,⟨.and,[13,22]⟩,⟨.or,[2,20]⟩,⟨.and,[21,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem Vz:PEqualNP.MetaComplexity.FanInTwo X0:=by
 intro g hg
 simp only [X0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125030__k15_aux
open PEqualNP.Outside.V_meta_125030__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125030__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨X0, Vz, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Wb C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
