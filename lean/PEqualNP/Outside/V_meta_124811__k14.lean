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
namespace PEqualNP.Outside.V_meta_124811__k14_aux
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
def k4:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k4 k (nu - 1) (insert z av))
def m6:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m6 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m6 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m6 u (un - 1) (insert z d) av)
def Cf (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q7 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Cf bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i7:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q7 bop uop false s z s'/\i7 nu zs s') \/
   (0 < nu/\q7 bop uop true s z s'/\i7 (nu - 1) zs s')
variable {bop uop goal}
lemma B3 {k d nu2:ℕ} {av:ad α} (h:k4 bop uop goal k d av) (f:d<=nu2) :
  k4 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma G7 {k n d nu2:ℕ} {av:ad α} (h:k4 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k4 bop uop goal n nu2 av:=by
 have h1:k4 bop uop goal k nu2 av:=B3 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D0 {k nu:ℕ} {av1 av2:ad α} (h:k4 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Q0 {u un:ℕ} {d av1 av2:ad α}
  (h:m6 bop uop u un d av1) (f:av2 ⊆ av1):m6 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Be {u un m mn:ℕ} {d av:ad α}
  (hr:m6 bop uop u un d av) (hb:k4 bop uop goal m mn av) :
  k4 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B3 (D0 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Aq {u un:ℕ} {d av:ad α} (h:m6 bop uop u un d av) :
 m6 bop uop (u+1) un d av:=inl h
lemma As {u un:ℕ} {d av:ad α} (h:m6 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m6 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma At {u un:ℕ} {d av:ad α} (h:m6 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m6 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ao {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m6 bop uop u un h s) (hs:q7 bop uop isU s z s') :
  m6 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Q0 (As hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Q0 (At hr ha hz) (ce z e)
lemma Ap {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i7 bop uop goal d zs s) (g:d<=nu2) :
  i7 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Bc {k nu:ℕ} {av:ad α} (h:k4 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ap i (by omega)⟩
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
lemma Aj {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  k4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D0 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D0 hb f⟩)
lemma o3 {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Nw (D:α->Prop) (hd:D goal)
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
lemma Nx (D:α->Prop) (hd:D goal)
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
lemma Q6 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i7 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def G3 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Cf bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G3 bop uop false ls s z s'/\n2 nu z zs s') \/
   (0 < nu/\G3 bop uop true ls s z s'/\n2 (nu - 1) z zs s')
variable {bop uop goal}
lemma n7 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n2 bop uop goal nu ls zs s) :
  i7 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Oe {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n7 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n7 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Pg {k j:ac} {s0 s1 g8:ad ℕ} {z1 z2:ℕ}
  (h1:q7 bop uop k s0 z1 s1) (h2:q7 bop uop j s1 z2 g8)
  (v:¬ G3 bop uop j z1 s1 z2 g8) :
  (∃ s' ⊆ s0,q7 bop uop k s' z1 g8) \/
  (z2 < z1/\∃ sm,q7 bop uop j s0 z2 sm/\q7 bop uop k sm z1 g8):=by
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
def D8:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D8 xs ys)
 | _,_=>False
lemma Od (d:W ℕ) {xs ys:W ℕ} (h:D8 xs ys) :
  D8 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Ps:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D8 ys xs:=by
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
def r7 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q7 bop uop false s0 z sm/\r7 bop uop un zs sm s) \/
   (0 < un/\q7 bop uop true s0 z sm/\r7 bop uop (un - 1) zs sm s)
lemma Oo {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g8:ad ℕ}
  (h1:r7 bop uop u1 p s0 s1) (h2:r7 bop uop u2 q s1 g8) :
  r7 bop uop (u1+u2) (p++q) s0 g8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Ph {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g8:ad ℕ} {z:ℕ}
  (h1:r7 bop uop un p s0 s1) (h2:q7 bop uop isU s1 z g8) :
  r7 bop uop (un+isU.toNat) (p++[z]) s0 g8:=by
 apply Oo h1
 cases isU with
 | false=>exact ⟨g8,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g8,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma No {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r7 bop uop u1 p s0 s1) (h2:i7 bop uop goal u2 q s1) :
  i7 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Oa {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r7 bop uop un p s0 s) :
  m6 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g8:ad ℕ),
   m6 bop uop u un0 e s1->r7 bop uop un1 p s1 g8 ->
   m6 bop uop (u+p.length) (un0+un1) e g8:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g8 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g8 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ao hr i;have d:=ih (u+1) un0 un1 sm g8 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ao hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g8 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Nr:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r7 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r7 bop uop d L f e/\q7 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Om {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i7 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i7 bop uop goal m ys s')->¬ D8 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r7 bop uop h l s0 s ->
   i7 bop uop goal f k s ->
   n2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q7 bop uop n s z2 d ->
    i7 bop uop goal i k d ->
    G3 bop uop n (l.getLastD 0) s z2 d /\
    n2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:G3 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Nr prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Pg zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:m6 bop uop prev_rev.reverse.length zf ze s' :=
        Q0 (Oa hs0 u) hs'sub
       have w:i7 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k4 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Aj w
       have zi:k4 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B3 (Be zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Bc zi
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
        Ap (No u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:D8 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Od prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r7 bop uop (h+n.toNat) (l++[z2]) s0 d:=Ph x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Pk {k nu:ℕ} {g:ad ℕ} (h:k4 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Bc h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i7 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i7 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Ps t (fun xs=>∃ s ⊆ g,i7 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Om hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Ry {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Sj {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma w9 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Ry L f c h1 h2
lemma h8 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Sj L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Sa {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma K6 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ca {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i5 (a b:ℕ):lor a b=a|||b:=rfl
lemma r8 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g5 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def b4 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma M7 (x l:ℕ):b4 x l=(x/32^l) % 32:=by
 unfold b4;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p0 (x:ℕ):b4 x 0=x % 32:=by rw[M7];simp
lemma o9 (x l:ℕ):b4 x (l+1)=b4 (x/32) l:=by
 rw[M7,M7,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):b4 (x&&&y) l=b4 x l&&&b4 y l:=by
 unfold b4;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p3 (x y l:ℕ):b4 (x|||y) l=b4 x l|||b4 y l:=by
 unfold b4;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Q3:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b4 x l+b4 y l < 32) ->
  x+y < 32^L/\∀ l < L,b4 (x+y) l=b4 x l+b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[p0] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b4 (x/32) l+b4 (y/32) l < 32:=fun l hl=>by
   simpa[o9] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p0,p0,p0,g]
    | succ l=>rw[o9,o9,o9,h];exact f l (dc hl)
lemma l6:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b4 y l<=b4 x l) ->
  x - y < 32^L/\∀ l < L,b4 (x - y) l=b4 x l - b4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[p0] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,b4 (y/32) l<=b4 (x/32) l:=fun l hl=>by
   simpa[o9] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,b4 b l<=b4 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[p0] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[o9] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p0,p0,p0,f]
  | succ l=>rw[o9,o9,o9,i];exact e l (dc hl)
def f4:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f4 L
def k7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*k7 K rest
lemma u6:∀ (L x:ℕ),x < 32^L ->
  (x&&&f4 L=f4 L<->∀ l < L,16<=b4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f4]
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
  rw[e];unfold f4;have hm:(16+32*f4 L) % 32=16:=by omega
  have hd:(16+32*f4 L)/32=f4 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p0];exact h0
    | succ l=>rw[o9];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p0] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o9] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma K8 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  k7 K d < 32^d.length /\
  ∀ l < d.length,b4 (k7 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold k7;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p0];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o9];have g:((16+K - p.2)+32*k7 K e)/32=k7 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma T7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma N1 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Pz {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Ox {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Pj {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Qa {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Qf {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t1 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n4 n
lemma R3 (L:ℕ):n4 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma F6 (L l:ℕ) (hl:l < L):b4 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[p0];omega
  | succ l =>
   rw[o9];have d:(1+32*n4 L)/32=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Nq (L:ℕ):f4 L=16*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f4 n4;rw[ih];omega
lemma Pb (L:ℕ):shiftRight (f4 L) 4=n4 L:=by
 change (f4 L)>>>4=n4 L;rw[Nat.shiftRight_eq_div_pow,Nq];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H0 (x y l:ℕ):b4 (x^^^y) l=b4 x l^^^b4 y l:=by
 unfold b4;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Bn {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ay:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,b4 x l=b4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[p0] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[o9] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Qg {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Qp {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma R6 (a b:ℕ):a<=a|||b:=by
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
lemma R2 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact R6 (a&&&b) a
lemma Az (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact R2 b a
end BitPacked
section MaskOps
def e5 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j6 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Bx (M a b:ℕ):e5 M a b=e5 M b a:=by
 simp[e5,bo,bl,Finset.pair_comm]
lemma r6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G4 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Au {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j6 M' av (a&&&M')) (hb:j6 M' av (b&&&M'))
  (hz:z ∈ e5 M a b) :
  j6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e5 M' a' b'):=by
 simp only[e5,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r6];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Av {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j6 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[G4 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g0 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g0;simp
lemma Ah {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i7 (e5 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g0 M' w=true)).card<=zs.length /\
    k4 (e5 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g0 M' f=false:=by
   cases h:g0 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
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
     intro j l;rw[u7] at j l ⊢;simp only[e5,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g0 M' a=true\/g0 M' b=true\/g0 M' z=true
    . have i:j6 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e5,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r6,h0];left;simp
           . rw[t6,h0,Nat.zero_or];exact p
         . simp only[e5,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r6,h1,bo,bn,cm];exact p
           . rw[t6,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e5,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r6,h0];left;simp
           . rw[t6,h0,cs];exact k
         . simp only[e5,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r6,h1,bn,cm];exact k
           . rw[t6,h1,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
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
      obtain ⟨j,l,y⟩:=t;have hfa':g0 M' a=false:=df.mpr j;have hfb':g0 M' b=false:=df.mpr l;have hfz':g0 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Au av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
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
     rw[zb,Bool.eq_iff_iff,u7,u7,G4 z2];constructor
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
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B3 hb' (by omega)⟩
    . rcases Av z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B3 hb' (by omega)⟩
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
def w6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w6 l
lemma S7 (l:W ac) (i:ℕ):(w6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w6,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w6];cases b
   . simp
   . simp;omega
lemma O2 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r3 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma Vu (d:W (ℕ×ℕ)) (w:ℕ):r3 d w=w6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r3 tl w))) (Nat.mul 2 (r3 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[O2,ih,bL,w6];cases w.testBit pq.1<;>simp
lemma Vt (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[O2,ih,bL,w6];cases w.testBit pq.2<;>simp
lemma Bl {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r3 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[Vu,S7,Bl]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[Vt,S7,Bl]
lemma Sq (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a&&&b)=r3 d a&&&r3 d b:=by
 apply aw;intro r;rw[ar,t5,t5,t5];split_ifs<;>simp
lemma Tt (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a|||b)=r3 d a|||r3 d b:=by
 apply aw;intro r;rw[au,t5,t5,t5];split_ifs<;>simp
lemma So (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma Sx (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma Sr {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r3 d (M^^^a)=(2^d.length - 1)^^^r3 d a:=by
 apply aw;intro r;rw[ay,ax,t5,t5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Sp {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H2 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def T0 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>T0 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!T0 (p,q)).map fun q=>(p,q))
lemma R1 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t9 M d cells<->pq ∈ H2 M d cells:=by
 simp only[t9,H2,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:T0 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma S2 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t9 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[R1] at e;simp only[H2,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure E where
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
structure i8 where
 ls:ℕ
 pz:ℕ
 ws:W E
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:E->ℕ->n6->n6
inductive e0 where
 | nil:e0
 | cons:E->ℕ->ℕ->e0->e0
inductive c6 where
 | nil:c6
 | cons:E->ac->ℕ->c6->c6
section FastEval
def h7 (n:ℕ) (f:ℕ->ac):ac:=f n
def J9 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f0 (n:ℕ) (f:ℕ->ac):h7 n f=f n:=rfl
lemma U9 {α:Type} (n:ℕ) (f:ℕ->α):J9 n f=f n:=rfl
lemma e7 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A0 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma f8 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i1 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A4 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Ss (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only[g5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Se (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A4 ls a s=true:=by
 unfold A4;simp only[g5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only[g5]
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
def e4 (d:ac) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b7 (d:ac) (ws:W E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e4 d w) ih) ws
lemma z7 (d:ac):b7 d []=0:=rfl
lemma n8 (d:ac) (w:E) (ws:W E):b7 d (w::ws)=(e4 d w)|||b7 d ws:=rfl
lemma z3 (d:ac) (l1 l2:W E):b7 d (l1++l2)=b7 d l1|||b7 d l2:=by
 induction l1 with
 | nil=>simp[z7]
 | cons x xs ih=>simp[n8,ih,bk]
lemma R9 (d:ac) (l:W E):b7 d l.reverse=b7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z3,ih,n8,n8,z7,cs,bl]
lemma l7 (d:ac) (ws:W E) (r:ℕ) :
  (b7 d ws).testBit r=ws.any (fun w=>(e4 d w).testBit r):=by
 induction ws with
 | nil=>simp[z7]
 | cons w ws ih=>simp[n8,ih]
def a4 (ws:W E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a8 (ws:W E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E1 (d:ac):W E->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E1 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e4 d w2) g8::e
  | _,[]=>[0]
lemma Rf (d:ac):∀ ws:W E,
  E1 d ws=match ws with | []=>[] | _::tl=>b7 d tl::E1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E1
   simp only[ih];rfl
lemma m2 (ws:W E):a4 ws=b7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a4 ws)=lor w.s0 (b7 false ws);rw[ih]
lemma j4 (ws:W E):a8 ws=b7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a8 ws)=lor w.s1 (b7 true ws);rw[ih]
def q9:W E->n6
 | []=>.nil
 | w::tl=>.cons w (a4 tl) (q9 tl)
def f1:W E->e0
 | []=>.nil
 | w::tl=>.cons w (a8 tl) (a4 tl) (f1 tl)
def D7 (l:n6):W E:=n6.rec (motive:=fun _=>W E) [] (fun w _ _ ih=>w::ih) l
def l4 (l:e0):W E:=e0.rec (motive:=fun _=>W E) [] (fun w _ _ _ ih=>w::ih) l
lemma R0 (ws:W E):D7 (q9 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D7 (q9 tl)=w::tl;rw[ih]
lemma j1 (ws:W E):l4 (f1 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l4 (f1 tl)=w::tl;rw[ih]
def U8 (ws:W E) (k:ℕ->e0->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma N5 (ws:W E) (k:ℕ->e0->ac) :
  U8 ws k=k (a4 ws) (f1 ws):=by
 have go:∀ (l:W E) (k2:ℕ->ℕ->e0->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a4 l) (a8 l) (f1 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f2 (ck:E->ac):W E->c6
 | []=>.nil
 | w::tl=>.cons w (ck w) (a8 tl) (f2 ck tl)
def k6 (l:c6):W E:=c6.rec (motive:=fun _=>W E) [] (fun w _ _ _ ih=>w::ih) l
lemma m3 (ck:E->ac) (ws:W E):k6 (f2 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k6 (f2 ck tl)=w::tl;rw[ih]
def U5 (pz h:ℕ) (ws:W E) (k:ℕ->c6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->c6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma M8 (pz d:ℕ) (ws:W E) (k:ℕ->c6->ac) :
  U5 pz d ws k=k (a4 ws) (f2 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W E) (k2:ℕ->ℕ->c6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->c6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (a4 l) (a8 l) (f2 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f2]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def S9 (ws:W E) (k:ℕ->c6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->c6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Bo (ws:W E) (k:ℕ->c6->ac) :
  S9 ws k=k (a4 ws) (f2 (fun _=>false) ws):=by
 have go:∀ (l:W E) (k2:ℕ->ℕ->c6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->c6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (a4 l) (a8 l) (f2 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def N9 (ws:W E) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma N4 (ws:W E):∀ k,N9 ws k=k (a4 ws) (q9 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N9 tl _=_;rw[ih];rfl
def f3:W E->ℕ
 | []=>0
 | w::tl=>w.s1|||f3 tl
def d8:W E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f3 tl)|||d8 tl
lemma G9 (l1 l2:W E):f3 (l1++l2)=f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp[f3]
 | cons w tl ih=>simp[f3,ih,bk]
lemma M4 (l1 l2:W E):d8 (l1++l2)=(f3 l1&&&f3 l2)|||d8 l1|||d8 l2:=by
 induction l1 with
 | nil=>simp[f3,d8]
 | cons w tl ih =>
  simp only[ci,d8,f3,G9,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f3 tl).testBit r<;>cases (f3 l2).testBit r<;>cases (d8 tl).testBit r<;>cases (d8 l2).testBit r<;>rfl
lemma M0 (l:W E):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,G9,ih];simp[f3,bl]
lemma S4 (l:W E):d8 l.reverse=d8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,M4,M0,ih];simp only[f3,d8,cs,Nat.and_zero];rw[bo,bl]
lemma S5 (ws:W E) (r:ℕ) :
  (f3 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f3]
 | cons w tl ih=>simp[f3,ih]
lemma F8 (ws:W E) (r:ℕ) :
  (d8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d8,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw[S5,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw[S5,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t7 (ws:W E) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W E):∀ s d k,
  t7 ws s d k=k (s|||f3 ws) (d|||(s&&&f3 ws)|||d8 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t7,f3,d8]
 | cons w tl ih =>
  intro s d k;change t7 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f3,i5,bk]
  . simp only[f3,d8,i5,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f3 tl).testBit r<;>cases (d8 tl).testBit r<;>rfl
def By (ws:e0) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e0.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Qi (ws:e0):∀ s d k,By ws s d k=t7 (l4 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m4 (d:ℕ) (w:E):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def x0 (d:ℕ) (w:E):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W E->ℕ
 | []=>0
 | w::tl=>x0 d w|||n5 d tl
lemma L6 (d:ℕ) (l1 l2:W E) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Q9 (d:ℕ) (l:W E):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,L6,ih];simp[n5,bl]
lemma Pn (d:ℕ) (ws:W E) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(x0 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def n9 (d:ℕ) (ws:W E) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma M3 (d:ℕ) (ws:W E):∀ e k,
  n9 d ws e k=(ws.all (m4 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n9,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (n9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (n9 d tl (lor e w.a0) k) (n9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g5,ih,all_cons,m4,x0,n5,i5,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def H5 (d:ℕ) (ws:e0) (e:ℕ) (k:ℕ->ac):ac:=e0.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Qh (d:ℕ) (ws:e0):∀ e k,H5 d ws e k=n9 d (l4 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (H5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (H5 d tl (lor e w.a0) k) (H5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def k8 (f:ℕ) (ws:W E):ac:=t7 ws 0 0 fun _ d=>let e:=xor f d;n9 e ws 0 fun g=>beq g f
lemma G8 (d:ℕ) (ws:W E) :
  k8 d ws=(ws.all (m4 (d^^^d8 ws))&&beq (n5 (d^^^d8 ws) ws) d):=by
 unfold k8;rw[u9,M3];simp
def R4 (k h g f:ℕ) (i j:W E) (e:e0):ac :=
 t7 i g 0 fun s1 d1 =>
 t7 j s1 d1 fun g8 d2 =>
 By e g8 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n9 d i l fun c1 =>
    n9 d j c1 fun c2 =>
    H5 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def d9 (e f d:W E):W E:=e.reverse++(f.reverse++d)
lemma K7 (g:ℕ) (nw:E) (e f:W E) (d:e0) :
  R4 g nw.s0 nw.s1 nw.a0 e f d =
   k8 g (nw::d9 e f (l4 d)):=by
 unfold R4;rw[u9,u9,Qi,u9,G8]
 have i :
   ((((0|||(nw.s1&&&f3 e)|||d8 e) |||
    ((nw.s1|||f3 e)&&&f3 f)|||d8 f) |||
    (((nw.s1|||f3 e)|||f3 f)&&&f3 (l4 d))|||d8 (l4 d))) =
   d8 (nw::d9 e f (l4 d)):=by
  simp only[d9,d8,M4,G9,S4,M0];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f3 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f3 f).testBit r<;>cases (d8 f).testBit r <;>
  cases (f3 (l4 d)).testBit r<;>cases (d8 (l4 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (nw::d9 e f (l4 d)) from congrArg (g^^^·) i]
 set h:=g^^^d8 (nw::d9 e f (l4 d))
 simp only[g5,Qh,M3,d9,all_cons,all_append,all_reverse,
  m4,x0,n5,L6,Q9,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def S8 (ws:c6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=c6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Bk (ws:c6):∀ s d k,S8 ws s d k=t7 (k6 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z6 (d:ℕ) (ws:c6) (e:ℕ) (k:ℕ->ac):ac:=c6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Bj (d:ℕ) (ws:c6):∀ e k,z6 d ws e k=n9 d (k6 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z6 d tl (lor e w.a0) k) (z6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def K3 (j m k l:ℕ) (e:E) (h i:W E) (f:c6):ac :=
 t7 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t7 i s1 d1 fun g8 d2 =>
 S8 f g8 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (n9 d h (lor g e.s0) fun c1 =>
      n9 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (n9 d h (lor g e.a0) fun c1 =>
      n9 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (n9 d h (lor g e.s1) fun c1 =>
      n9 d i c1 fun c2 =>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y6 (i:ℕ) (nw d:E) (f g:W E) (e:c6) :
  K3 i nw.s0 nw.s1 nw.a0 d f g e =
   k8 i (nw::d::d9 f g (k6 e)):=by
 unfold K3;rw[u9,u9,Bk,u9,G8]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f3 f)|||d8 f) |||
    ((lor nw.s1 d.s1|||f3 f)&&&f3 g)|||d8 g) |||
    (((lor nw.s1 d.s1|||f3 f)|||f3 g)&&&f3 (k6 e))|||d8 (k6 e))) =
   d8 (nw::d::d9 f g (k6 e)):=by
  simp only[d9,d8,f3,M4,G9,S4,M0,i0,i5];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f3 f).testBit r <;>
  cases (d8 f).testBit r<;>cases (f3 g).testBit r<;>cases (d8 g).testBit r <;>
  cases (f3 (k6 e)).testBit r<;>cases (d8 (k6 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d8 (nw::d::d9 f g (k6 e)) from congrArg (i^^^·) j]
 set h:=i^^^d8 (nw::d::d9 f g (k6 e))
 simp only[g5,Bj,M3,d9,all_cons,all_append,all_reverse,
  m4,x0,n5,L6,Q9,i5,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def K2 (k h g f:ℕ) (i j:W E) (e:c6):ac :=
 t7 i g 0 fun s1 d1 =>
 t7 j s1 d1 fun g8 d2 =>
 S8 e g8 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n9 d i l fun c1 =>
   n9 d j c1 fun c2 =>
   z6 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma K0 (g:ℕ) (nw:E) (e f:W E) (d:c6) :
  K2 g nw.s0 nw.s1 nw.a0 e f d =
   k8 g (nw::d9 e f (k6 d)):=by
 unfold K2;rw[u9,u9,Bk,u9,G8]
 have i :
   ((((0|||(nw.s1&&&f3 e)|||d8 e) |||
    ((nw.s1|||f3 e)&&&f3 f)|||d8 f) |||
    (((nw.s1|||f3 e)|||f3 f)&&&f3 (k6 d))|||d8 (k6 d))) =
   d8 (nw::d9 e f (k6 d)):=by
  simp only[d9,d8,M4,G9,S4,M0];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f3 e).testBit r<;>cases (d8 e).testBit r <;>
  cases (f3 f).testBit r<;>cases (d8 f).testBit r <;>
  cases (f3 (k6 d)).testBit r<;>cases (d8 (k6 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d8 (nw::d9 e f (k6 d)) from congrArg (g^^^·) i]
 set h:=g^^^d8 (nw::d9 e f (k6 d))
 simp only[g5,Bj,M3,d9,all_cons,all_append,all_reverse,
  m4,x0,n5,L6,Q9,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def T9 (d:ℕ) (ws:W E)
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
lemma Bp (d:ℕ) (ws:W E) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  T9 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m4 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W E) (f:W E) (v1 v2:ℕ),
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
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g5,↓reduceIte] using this
       . simp only[ci,Nat.beq,g5];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold T9;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B8 (z:ℕ) (ws:W E):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Tu (z:ℕ) (ws:W E):B8 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (B8 z xs) true (beq z x.tt)=_;rw[g5,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t8 (d z:ℕ) (ws:W E):ac:=Bool.rec (Bool.rec (Bool.rec true false (B8 z ws)) false (beq z d)) false (beq z 0)
def n0 (z:ℕ) (ws:W E):ac:=Bool.rec (Bool.rec true false (B8 z ws)) false (beq z 0)
def n1 (d z:ℕ) (ws:W E):ac:=Bool.rec (Bool.rec true false (B8 z ws)) false (beq z d)
lemma Bm {d z:ℕ} {ws:W E} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map E.tt) :
  t8 d z ws=true:=by
 unfold t8;simp only[g5,Tu]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Ob {d z:ℕ} {ws:W E} (h:t8 d z ws=true) :
  n0 z ws=true:=by
 unfold t8 at h;unfold n0;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B8 z ws<;>simp_all
lemma Oi {d z:ℕ} {ws:W E} (h:t8 d z ws=true) :
  n1 d z ws=true:=by
 unfold t8 at h;unfold n1;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B8 z ws<;>simp_all
def i4 (xs d:W E) (k:W E->ac):ac:=List.rec (motive:=fun _=>W E->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma j9 (xs:W E):∀ d k,i4 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i4 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W E):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Bv (d:ℕ) (ws:W E):v3 d ws=(ws.map E.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W E):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def y3 (nb:ac) (f d e:ℕ) (ws:W E):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g7 (ws:W E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:W E):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def i9 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j0 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def U0 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (l j:W E):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (a4 l) (a4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i4 l j fun r =>
        let nw:E:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (t8 k tt ws))
    (beq (land f d) d))
  (A4 ls a.tt tt)
def B6 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W E->ac) (ws:W E):W E->W E->ac:=fun l f=>List.rec (motive:=fun _=>W E->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (U0 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G2 (t e d pz:ℕ) (n:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (q k:ℕ) (p s:W E) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i9 d tt i j h g o a b fun nw=>i4 s (D7 l) fun m=>i4 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n0 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def G5 (o u e d pz:ℕ) (n:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (s k:ℕ) (q t:W E) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j0 d tt i j h g p a b fun nw=>i4 t (D7 l) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def G6 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E)
  (p:n6) (f:W E) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (G5 o n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G2 n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt)))
     m [] e))
  p f e
def D5 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (u:ac) (a b:E) (z2 y:ℕ) (z z0:W E) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:E->W E->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i9 e tt o v n l x a b fun nw =>
       i4 z0 (D7 t) fun m=>i4 z m fun r=>k nw r)
      (j0 e tt o v n l x a b fun nw =>
       i4 z0 (D7 t) fun m=>i4 z m fun r=>k nw r)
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
def M5 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (t:n6) (i:W E) (g:ℕ):ac:=n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;D5 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;D5 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) r [] g)) t i g
def z8 (ls:ℕ)
  (n o:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac)
  (l2:e0):ac :=
 let q (a:E) (f:W E) (p:e0) (d e:ℕ):ac :=
  e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:E) (f:W E) (p:e0) (d e:ℕ):ac :=
  e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:E) (f:W E) (p:e0) (d e:ℕ):ac :=
  e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:E) (f:W E) (p:e0) (d e:ℕ):ac :=
  e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:E) (f:W E) (p:e0) (d e:ℕ):ac :=
  e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e0.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v9 (ls:ℕ)
  (k l:E->ac->E->ac->ℕ->ℕ->W E->W E->c6->ℕ->ac)
  (l1:c6):ac :=
 let n (a:E) (ka:ac) (e:W E) (m:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:E) (ka:ac) (e:W E) (m:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:E) (ka:ac) (e:W E) (m:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:E) (ka:ac) (e:W E) (m:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:E) (ka:ac) (e:W E) (m:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (c6.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H1 (d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (n o:W E) (j:c6) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i9 d tt f i h e l a b fun nw=>i4 o (k6 j) fun m=>i4 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n0 tt ws)
def H4 (l d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (o p:W E) (j:c6) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j0 d tt f i h e n a b fun nw=>i4 p (k6 j) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 l tt ws)
def B4 (s f e:ℕ) (p:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (o q:W E) (k:c6) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n t h g l a b fun nw=>i4 q (k6 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n0 tt ws)) (K3 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def B5 (t s f e:ℕ) (p:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (o q:W E) (k:c6) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n u h g l a b fun nw=>i4 q (k6 k) fun m=>i4 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 t tt ws)) (K3 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def S3 (l f e:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (q s:W E) (j:c6) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i9 e tt i n h g o a b fun nw=>i4 s (k6 j) fun m=>i4 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n0 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def S6 (n l f e:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (s t:W E) (j:c6) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j0 e tt i o h g p a b fun nw=>i4 t (k6 j) fun m=>i4 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def C6 (m e d pz:ℕ) (i:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (k f:ℕ) (j l:W E) (h:c6) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H1 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def C9 (j n e d pz:ℕ) (i:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (l f:ℕ) (k m:W E) (h:c6) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (H4 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def L3 (l e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (s p:ℕ) (q r:W E) (i:c6) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B4 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H1 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def L4 (k m e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (t q:ℕ) (r s:W E) (i:c6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (B5 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (H4 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o7 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (s r:ℕ) (p q:W E) (h:c6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (S3 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B4 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B4 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H1 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o8 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (t s:ℕ) (q r:W E) (h:c6) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (S6 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (B5 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (B5 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (H4 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def U2 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:c6) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (C6 l e d pz h ws a b j f i k g tt)
       (L3 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (L3 l e d pz h ws a b a j f i k g tt)
       (o7 l e d pz false h ws a true b true j f i k g tt) kb) ka
def U7 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:c6) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (C9 i m e d pz h ws a b k f j l g tt)
       (L4 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (L4 i m e d pz h ws a b a k f j l g tt)
       (o8 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def R7 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W E->ac) (ws:W E) (l1:c6):ac :=
 let dA:=C6 s o k pz r ws
 let dO:=C9 v s o k pz r ws
 let m (a:E) (e:W E) (l:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:E) (e:W E) (l:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:E) (e:W E) (l:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:E) (e:W E) (l:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:E) (e:W E) (l:c6) (d:ℕ):ac :=
  c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (c6.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E2 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (l1d:c6):ac :=
 Bool.rec
  (let ck (w:E):=beq (land (sub pz w.c) h) h
   let drA:=C6 m h e pz l ws
   let drO:=C9 n m h e pz l ws
   let doA:=U2 m h e pz l ws
   let doO:=U7 n m h e pz l ws
   t7 ws 0 0 fun _ d =>
   T9 (xor m d) ws
    (U5 pz h ws fun _ p=>v9 ls doA doO p)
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
    (R7 n m h e ls pz l ws l1d))
  (U5 pz h ws fun _ p =>
   v9 ls (o7 m h e pz true l ws) (o8 n m h e pz true l ws) p)
  (beq o m)
def G0 (j g e pz:ℕ) (s:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (u p:ℕ) (q t:W E) (k:c6) (tt:ℕ):ac :=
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
        i4 t (k6 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n0 tt ws))
      (K2 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G1 (u j g e pz:ℕ) (s:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (v p:ℕ) (q t:W E) (k:c6) (tt:ℕ):ac :=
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
        i4 t (k6 k) fun m=>i4 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 u tt ws))
      (K2 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def T6 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W E->ac) (ws:W E) (l2:e0):ac :=
 let bOneG (z0:ac) (a b:E) (t l u n:ℕ) (o p:W E) (f:e0) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:E->W E->ac):ac :=
   Bool.rec false
    (Bool.rec
     (i9 g tt x z1 j i q a b fun nw=>i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
     (j0 g tt x z1 j i q a b fun nw=>i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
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
       (R4 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:E) (t l u n:ℕ) (o p:W E) (f:e0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:E) (t l u n:ℕ) (o p:W E) (f:e0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z8 ls za zb l2
def I0 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (j:c6):ac :=
 Bool.rec
  (v9 ls (fun a _ b _=>G0 h e d pz f ws a b)
          (fun a _ b _=>G1 i h e d pz f ws a b) j)
  (U8 ws fun _ l2=>T6 i h e d ls pz f ws l2)
  (beq g h)
def I1 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W E->ac) (ws:W E) (l2:e0):ac :=
 let bOneG (w:ac) (a b:E) (t i:ℕ) (o p:W E) (f:e0) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:E->W E->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i9 g tt h l x q z0 a b fun nw =>
         i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
        (j0 g tt h l x q z0 a b fun nw =>
         i4 p (l4 f) fun m=>i4 o m fun r=>k nw r)
        w)
     (Bool.rec (n0 tt ws) (n1 zb tt ws) w)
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
 let y (a b:E) (t i _ _:ℕ) (o p:W E) (f:e0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:E) (t i _ _:ℕ) (o p:W E) (f:e0) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z8 ls y za l2
def M9 (j i k g e nk:ℕ) (f:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=g7 ws;let d:=succ nk;Bool.rec (Bool.rec false (N9 ws fun h l0=>Bool.rec false (Bool.rec (M5 j k g e d sz ls pz f ws l0 [] 0) (G6 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v3 i ws)
def N6 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=g7 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (U8 ws fun d l2=>Bool.rec (B6 h j g d ls pz true i ws ws []) true (I1 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (S9 ws fun d l1d=>Bool.rec (B6 h j g d ls pz true i ws ws []) true (E2 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (S9 ws fun d m=>Bool.rec (B6 h j g d ls pz false i ws ws []) true (I0 h j g f d ls pz k ws m)) (beq sz e)) (N9 ws fun d l0=>Bool.rec false (G6 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v3 l ws)
def v8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>v4 false d f ws,fun _ _ ws=>v4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>y3 false h d f ws,fun _ _ ws=>y3 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun ih0 ih1=>(M9 h d i g e (succ (succ k2)) ih0,N6 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j5 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W E):ac:=if nb then (v8 g d e h f k).2 ls pz ws else (v8 g d e h f k).1 ls pz ws
lemma L1 (f e g h d k:ℕ) :
  v8 f e g h d (k+3) =
   (M9 f e h d (shiftRight d 4) (k+2)
    (v8 f e g h d (k+2)).1,
    N6 f e h d (shiftRight d 4) (k+2)
    (v8 f e g h d (k+2)).1
    (v8 f e g h d (k+2)).2):=by
 rfl
def A3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E):W i8:=if chkT then (if beq (b7 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k8 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j7 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E)
  (a b:E) (sa sb pmCut:ℕ) (r u:W E) (h:ac):W i8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n1 v tt ws else n0 tt ws) then [] else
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
 let nw:E:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (b7 d u)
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
def j8 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E) (a:E) (sa:ℕ) (j:W E) :
  W E->W E->ℕ->W i8
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e4 d b
  let r:=d9 j k g
  j7 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j7 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i2 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W i8
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e4 d a
  j8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i2 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def D4 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W E) (a:E) (f:ℕ) (r k:W E):W i8 :=
 let tt:=xor h a.tt
 if !A4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t8 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:E:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (b7 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W i8
 | [],_,_=>[]
 | a::post,h,d =>
  D4 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def m7 (f g e nk:ℕ) (p:ac×i8):W (ac×i8) :=
 let sz:=g7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (b7 false p.2.ws) g then
   (i2 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i2 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma l9 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m0 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E) (f:i8->ac) :
  (A3 d chkT chkS ls pz c).any f =
   if chkT then (beq (b7 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (k8 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A3;cases chkT<;>cases chkS<;>cases beq (b7 false c) d<;>cases k8 d c<;>simp
lemma K4 (nw a b:E) (e f d:W E) :
  b7 false (nw::a::b::d9 e f d) =
   lor (a4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[d9,m2,n8,z3,R9,e4,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b7 false e).testBit r<;>cases (b7 false f).testBit r<;>cases (b7 false d).testBit r<;>rfl
lemma y7 (nw a:E) (e f d:W E) :
  b7 false (nw::a::d9 e f d) =
   lor (lor (lor (lor (a4 e) (a4 f)) (a4 d)) nw.s0) a.s0:=by
 simp only[d9,m2,n8,z3,R9,e4,i5];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b7 false e).testBit r<;>cases (b7 false f).testBit r<;>cases (b7 false d).testBit r<;>rfl
lemma Pi (o l e d ls pz:ℕ) (j:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (k:ℕ) (m n f:W E) :
  (Bool.rec false
   (G2 l e (shiftRight e 4) pz j ws a b k (a4 f) m n (q9 f) (land a.tt b.tt))
   (i1 ls a.tt b.tt (land a.tt b.tt))) =
  (j7 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (d9 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G2 i9 j7 d9;simp only[g5,j9,R0,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor k (b7 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n0 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n0 (land a.tt b.tt) ws<;>simp[i,g,m0]
lemma Pp (g m e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (l:ℕ) (n o f:W E) :
  (Bool.rec false
   (G5 g m e (shiftRight e 4) pz k ws a b l (a4 f) n o (q9 f) (lor a.tt b.tt))
   (i1 ls a.tt b.tt (lor a.tt b.tt))) =
  (j7 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (d9 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold G5 j0 j7 d9;simp only[g5,j9,R0,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor l (b7 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n1 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 g (lor a.tt b.tt) ws<;>simp[j,i,m0]
lemma L5 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) :
  ∀ m g n,
   G6 i l d (shiftRight d 4) ls pz f ws (q9 m) g n =
    (i2 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (G5 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (G2 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt)))
    (q9 m) k j =
   (j8 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>Bool.rec false (G5 i l d (shiftRight d 4) pz f ws a b j (a4 h) g k (q9 h) tt) (i1 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt=>Bool.rec false (G2 l d (shiftRight d 4) pz f ws a b j (a4 h) g k (q9 h) tt) (i1 ls a.tt b.tt tt))=_;rw[e7,e7,ih];simp only[j8,e4,aq];rw[Bool.or_assoc];congr 1
   . rw[f0];simpa only[d9,bd] using Pi i l d e ls pz f ws a b j g k h
   . congr 1;rw[f0];simpa only[d9,bd] using Pp i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold G6
  change Bool.rec (motive:=fun _=>ac) (G6 i l d (shiftRight d 4) ls pz f ws (q9 q) (a::g) (lor n a.s0)) true _=_;rw[e7,ih];simp only[i2,e4,aq];congr 1;exact o a g q [] n
lemma Bi (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (y:sz<=e) :
  ∀ r i n,
   M5 h o d (shiftRight d 4) e sz ls pz l ws (q9 r) i n =
    (i2 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:E) (j:ℕ) (i k f:W E),
   (Bool.rec false
    (h7 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (h7 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h7 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        D5 h o d (shiftRight d 4) e sz pz l ws g a b j (a4 f) i k (q9 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i1 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j7 h o d false e sz ls pz ws a b a.s0 b.s0 j (d9 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold D5 i9 j0 j7 d9
  simp only[f0,g5,A0,j9,R0,m2,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n0 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,l9,m0,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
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
        cases n1 h (lor a.tt b.tt) ws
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
  conv_lhs=>unfold M5
  change Bool.rec (motive:=fun _=>ac) (M5 h o d (shiftRight d 4) e sz ls pz l ws (q9 u) (a::i) (lor n a.s0)) true _=_;rw[e7,ih];simp only[i2,e4,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h7 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (h7 (lor a.lo b.lo) fun p=>h7 (lor a.hi b.hi) fun q =>
            D5 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt))) true (h7 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (h7 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (h7 (land a.lo b.lo) fun p=>h7 (land a.hi b.hi) fun q =>
            D5 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt)))
     (q9 rem2) k j =
    (j8 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) _)) true (h7 (land a.tt b.tt) _)=_;rw[e7,e7,ih2];simp only[j8,e4,aq,bd];congr 1
    . rw[f0];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,d9] at hF;exact hF
    . congr 1;rw[f0];have hT:=v true a b j i k f;simp only[↓reduceIte,d9] at hT;exact hT
  exact z u [] n
lemma S1 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W E->ac) (ws:W E)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   B6 i l e j ls pz d k ws o g=true ->
    (v5 i l e f sz ls pz ws o g (a4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (B6 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e7,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold D4;simp only[U0,g5,j9,m2] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A4 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t8 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A0,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             l9,List.any_cons,bc,bq,p,ak,
             <- u,m2,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b7 false g) (b7 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (b7 false g) (b7 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a4 (a::g)=lor (a4 g) a.s0:=by
     change a.s0|||a4 g=a4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev E9 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (a:E) (pre:W E) (l:e0) (mid:W E) (pm1 pm0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev J3 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (a:E) (pre:W E) (l:e0) (mid:W E) (pm1 pm0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev J2 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (a:E) (pre:W E) (l:e0) (mid:W E) (pm1 pm0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h7 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I4 (ls:ℕ) (doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (a:E) (pre:W E) (l:e0) (mid:W E) (pm1 pm0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I3 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (a:E) (pre:W E) (l:e0) (mid:W E) (pm1 pm0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h7 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (h7 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev O4 (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (l:e0) (pre:W E) (pre1 pre0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (E9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev O5 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (l:e0) (pre:W E) (pre1 pre0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (J2 ls doAnd doOr a pre rest [] pre1 pre0) (J3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (E9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev O6 (ls:ℕ) (doAnd doOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac) (l:e0) (pre:W E) (pre1 pre0:ℕ):ac :=
 e0.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma L9 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W E->ac) (ws:W E)
  (p u:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) (land a.tt b.tt)=true ->
   (j7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (a8 d) (a8 e)) (d9 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) (lor a.tt b.tt)=true ->
   (j7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (a8 d) (a8 e)) (d9 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  z8 ls p u (f1 ws)=true ->
   (i2 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:E) (xs:W E),lor (a8 xs) x.s1=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s1=x.s1|||a8 xs;exact bl _ _
 have t:∀ (x:E) (xs:W E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact bl _ _
 have j:∀ (d e:W E) (b:E),lor (lor (a8 d) (a8 e)) b.s1=lor (a8 d) (a8 (b::e)):=fun d e b=>by
  change (a8 d|||a8 e)|||b.s1=a8 d|||(b.s1|||a8 e);rw[bk,bl (a8 e) b.s1]
 have q:∀ (d e:W E) (b:E),lor (lor (a4 d) (a4 e)) b.s0=lor (a4 d) (a4 (b::e)):=fun d e b=>by
  change (a4 d|||a4 e)|||b.s0=a4 d|||(b.s0|||a4 e);rw[bk,bl (a4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z8;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   E9 p u a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>u a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) tt)) true (h7 (land a.tt b.tt) fun tt=>p a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) tt)=true at h;rw[e7,e7,f0,f0,af,af] at h;simp only[j8,e4,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   J3 ls p u a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[j8,e4,aq,af];rcases h with h1 | h2
   . simp only[f0,g5,A0] at h1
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
   J2 ls p u a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e7,e7,af,af] at h;simp only[j8,e4,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f0,g5] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f0] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (R6 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I4 ls u a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[j8,e4,aq,af];rcases h with h1 | h2
   . simp only[f0,g5] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   I3 ls p u a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true ->
   (j8 v z o true k sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e7,e7,af,af] at h;simp only[j8,e4,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f0,g5] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f0] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (R6 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   O4 p u (f1 g) d (a8 d) (a4 d)=true ->
   (i2 v z o true k sz ls pz ws g d (a8 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i2,e4,aq,af];rcases h with h1 | h2
   . left;have z2:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zk:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   O5 ls p u (f1 g) d (a8 d) (a4 d)=true ->
   (i2 v z o true k sz ls pz ws g d (a8 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i2,e4,aq,af];rcases h with h1 | h2
   . left;have z2:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zk:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g5] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g5] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   O6 ls p u (f1 g) d (a8 d) (a4 d)=true ->
   (i2 v z o true k sz ls pz ws g d (a8 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e7,af] at h;simp only[i2,e4,aq,af];rcases h with h1 | h2
   . left;have z2:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zk:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g5] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g5] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g5] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e7,af] at h;simp only[i2,e4,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:a8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=a8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma K9 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W E->ac) (ws:W E)
  (zy:(ws.map E.tt).Nodup)
  (q w:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (a8 d) (a8 e)) (d9 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (a8 d) (a8 e)) (d9 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) (lor a.tt b.tt)=true) :
  (i2 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   z8 ls q w (f1 ws)=true:=by
 have n:∀ (x:E) (xs:W E),lor (a8 xs) x.s1=a8 (x::xs):=fun x xs=>by
  change a8 xs|||x.s1=x.s1|||a8 xs;exact bl _ _
 have v:∀ (x:E) (xs:W E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact bl _ _
 have j:∀ (d e:W E) (b:E),lor (lor (a8 d) (a8 e)) b.s1=lor (a8 d) (a8 (b::e)):=fun d e b=>by
  change (a8 d|||a8 e)|||b.s1=a8 d|||(b.s1|||a8 e);rw[bk,bl (a8 e) b.s1]
 have r:∀ (d e:W E) (b:E),lor (lor (a4 d) (a4 e)) b.s0=lor (a4 d) (a4 (b::e)):=fun d e b=>by
  change (a4 d|||a4 e)|||b.s0=a4 d|||(b.s0|||a4 e);rw[bk,bl (a4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z8;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   E9 q w a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j8,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h7 (lor a.tt b.tt) fun tt=>w a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) tt)) true (h7 (land a.tt b.tt) fun tt=>q a b (lor (a8 d) (a8 e)) (a8 f) (lor (a4 d) (a4 e)) (a4 f) d e (f1 f) tt)=true;rw[e7,e7,f0,f0,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f0] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have qa:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   J3 ls q w a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j8,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with (h1 | h2) | h3
   . left;simp only[f0,g5,A0];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (R2 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f0,g5,A0];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have qb:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   J2 ls q w a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j8,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e7,e7,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f0,g5];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Az a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f0] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I4 ls w a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j8,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (R2 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f0,g5];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j8 z z2 p true l sz ls pz ws a a.s1 d g e (lor (a8 d) (a8 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I3 ls q w a d (f1 g) e (lor (a8 d) (a8 e)) (lor (a4 d) (a4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j8,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e7,e7,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f0,g5];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Az a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f0] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i2 z z2 p true l sz ls pz ws g d (a8 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   O4 q w (f1 g) d (a8 d) (a4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i2,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zs:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i2 z z2 p true l sz ls pz ws g d (a8 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   O5 ls q w (f1 g) d (a8 d) (a4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i2,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zs:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g5]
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
   (i2 z z2 p true l sz ls pz ws g d (a8 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   O6 ls q w (f1 g) d (a8 d) (a4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i2,e4,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e7,af];rcases h with h1 | h2
   . left;have zg:a8 d=lor (a8 d) (a8 []):=by change a8 d=a8 d|||0;simp
     have zs:a4 d=lor (a4 d) (a4 []):=by change a4 d=a4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g5]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g5]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e7,af];simp only[i2,e4,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have qc:a8 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qd:a4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=a8 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map E.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- qc,<- qd];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma L2 (ck:E->ac) (ls:ℕ)
  (n o:E->ac->E->ac->ℕ->ℕ->W E->W E->c6->ℕ->ac)
  (fAnd fOr:E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->e0->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (a8 h) d e (f2 ck h) tt =
   fAnd a b f (a8 h) (lor (a4 d) (a4 e)) (a4 h) d e (f1 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (a8 h) d e (f2 ck h) tt =
   fOr a b f (a8 h) (lor (a4 d) (a4 e)) (a4 h) d e (f1 h) tt)
  (ws:W E) :
  v9 ls n o (f2 ck ws)=z8 ls fAnd fOr (f1 ws):=by
 have m:∀ (x:E) (xs:W E),lor (a4 xs) x.s0=a4 (x::xs):=fun x xs=>by
  change a4 xs|||x.s0=x.s0|||a4 xs;exact bl _ _
 have k:∀ (d e:W E) (b:E),lor (lor (a4 d) (a4 e)) b.s0=lor (a4 d) (a4 (b::e)):=fun d e b=>by
  change (a4 d|||a4 e)|||b.s0=a4 d|||(b.s0|||a4 e);rw[bk,bl (a4 e) b.s0]
 have w:∀ d:W E,a4 d=lor (a4 d) (a4 []):=fun d=>by change a4 d=a4 d|||0;simp
 have z0:∀ a:E,a.s0=a4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:E) (ka:ac) (d:W E) (g:c6):=c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:E) (ka:ac) (d:W E) (g:c6):=c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:E) (ka:ac) (d:W E) (g:c6):=c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:E) (ka:ac) (d:W E) (g:c6):=c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:E) (ka:ac) (d:W E) (g:c6):=c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f2 ck g) e f=E9 fAnd fOr a d (f1 g) e f (lor (a4 d) (a4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f2,f1,E9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f2 ck g) e f=J3 ls fAnd fOr a d (f1 g) e f (lor (a4 d) (a4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f2,f1,J3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f2 ck g) e f=J2 ls fAnd fOr a d (f1 g) e f (lor (a4 d) (a4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f2,f1,J2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f2 ck g) e f=I4 ls fOr a d (f1 g) e f (lor (a4 d) (a4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f2,f1,I4] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f2 ck g) e f=I3 ls fAnd fOr a d (f1 g) e f (lor (a4 d) (a4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f2,f1,I3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f2 ck g) d i=O4 fAnd fOr (f1 g) d i (a4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f2,f1,O4];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f2 ck g) d i=O5 ls fAnd fOr (f1 g) d i (a4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f2,f1,O5];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,c6.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f2 ck g) d i=O6 ls fAnd fOr (f1 g) d i (a4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f2,f1,O6];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v9 z8;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B0 (j e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (i f:ℕ) (k l:W E) (g:c6) (tt:ℕ) :
  C6 j e d pz h ws a b i f k l g tt =
  o7 j e d pz false h ws a false b false i f k l g tt:=by
 unfold C6 o7;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g5]
lemma B1 (i k e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (j f:ℕ) (l m:W E) (g:c6) (tt:ℕ) :
  C9 i k e d pz h ws a b j f l m g tt =
  o8 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold C9 o8;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g5]
lemma D1 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:c6) (tt:ℕ) :
  U2 l e d pz h ws a ka b kb j f i k g tt =
  o7 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold U2
 cases ka<;>cases kb
 . exact B0 ..
 . simp[L3,o7,g5]
 . simp[L3,o7,g5]
 . rfl
lemma D3 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:c6) (tt:ℕ) :
  U7 i m e d pz h ws a ka b kb k f j l g tt =
  o8 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold U7
 cases ka<;>cases kb
 . exact B1 ..
 . simp[L4,o8,g5]
 . simp[L4,o8,g5]
 . rfl
lemma Aw (g h e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (l1:c6) :
  R7 g h e d ls pz f ws l1 =
  v9 ls (fun a _ b _=>C6 h e d pz f ws a b)
         (fun a _ b _=>C9 g h e d pz f ws a b) l1:=by
 unfold R7 v9;rfl
lemma Q1 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {k f:ℕ} {j l:W E} {g:c6} {tt:ℕ} :
  o7 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o7 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o7;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
lemma Q2 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {l f:ℕ} {k m:W E} {g:c6} {tt:ℕ} :
  o8 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o8 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o8;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
abbrev d7 (guard:ℕ) (isOr:ac) (a b:E):E :=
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
abbrev z5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W E->ac) (ws:W E) (isOr:ac) (a b:E) (pre mid post:W E):ac :=
 h7 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (h7 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h7 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h7 (xor zlo zhi) fun zs1 =>
    h7 (lor (lor (lor (a8 pre) (a8 mid)) (a8 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->W E->ac):ac :=
      Bool.rec false (h7 (land zlo zs1) fun zs0=>h7 (xor zs1 zs0) fun za0=>Bool.rec (i9 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l4 (f1 post)) fun m=>i4 pre m fun r=>k nw r) (j0 (shiftRight guard 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i4 mid (l4 (f1 post)) fun m=>i4 pre m fun r=>k nw r) isOr) (Bool.rec (n0 tt ws) (n1 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (h7 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (k8 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (h7 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (h7 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Sg (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (zk:succ sz=e) :
  E2 m j d (shiftRight d 4) (a4 ws) ls pz l ws (f2 (fun _=>false) ws)=true ->
   (i2 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':E->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i1 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o8 m j d (shiftRight d 4) pz (beq (a4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (a8 g) (a8 i)) (a8 f) g i (f2 ck' f) (lor a.tt b.tt)
    else o7 j d (shiftRight d 4) pz (beq (a4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (a8 g) (a8 i)) (a8 f) g i (f2 ck' f) (land a.tt b.tt))=true ->
   (j7 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (a8 g) (a8 i)) (d9 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o7,o8,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f5 h;rw[e7,e7,e7,af,af,af] at h;unfold j7
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1
     first | unfold H1 at h1 | unfold H4 at h1
     obtain ⟨hf,h1⟩:=f5 h1;simp only[j4] at hb
     (first | unfold i9 at h1 | unfold j0 at h1)
     simp only[j9,m3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f5 h2;obtain ⟨hb,h2⟩:=f5 h2;simp only[j4] at hb
     first | unfold B4 at h2 | unfold B5 at h2
     obtain ⟨zh,h2⟩:=f5 h2;obtain ⟨u,h2⟩:=f5 h2;simp only[j4] at u;obtain ⟨r,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     (first | unfold i9 at h2 | unfold j0 at h2);simp only[j9,m3] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=y6 j (d7 d false a b) a g i (f2 ck' f);simp only[d7,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=y6 j (d7 d true a b) a g i (f2 ck' f);simp only[d7,↓reduceIte,m3] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f5 h3;obtain ⟨hb,h3⟩:=f5 h3;simp only[j4] at hb
     first | unfold B4 at h3 | unfold B5 at h3
     obtain ⟨zg,h3⟩:=f5 h3;obtain ⟨u,h3⟩:=f5 h3;simp only[j4] at u;obtain ⟨r,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     (first | unfold i9 at h3 | unfold j0 at h3);simp only[j9,m3] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=y6 j (d7 d false a b) b g i (f2 ck' f);simp only[d7,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=y6 j (d7 d true a b) b g i (f2 ck' f);simp only[d7,↓reduceIte,m3] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f5 h4;have z1:a4 ws=j:=beq_eq.mp zf
     first | unfold S3 at h4 | unfold S6 at h4
     obtain ⟨z0,h4⟩:=f5 h4;obtain ⟨y,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold i9 at h4 | unfold j0 at h4);simp only[j9,m3] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hc:=(K4 (d7 d false a b) a b g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(K4 (d7 d true a b) a b g i f).symm;simp only[d7,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:E):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':E->ac) (fA fO:E->ac->E->ac->ℕ->ℕ->W E->W E->c6->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o7 j d (shiftRight d 4) pz (beq (a4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o8 m j d (shiftRight d 4) pz (beq (a4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v9 ls fA fO (f2 ck' ws)=true ->
    (i2 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[L2 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f2 ck' (l4 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f2 ck' (l4 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at z
  exact L9 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j1,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j1,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E2
 cases n:beq (a4 ws) j
 . rw[u9];dsimp only;rw[Bp]
   cases ws.filter (fun w=>!m4 (xor j (0|||(0&&&f3 ws)|||d8 ws)) w) with
   | nil =>
    rw[M8];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,D3];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D1] at h;exact h) | (rw[B0] at h;exact Q1 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D3] at h;exact h) | (rw[B1] at h;exact Q2 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D1] at h;exact h) | (rw[B0] at h;exact Q1 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D3] at h;exact h) | (rw[B1] at h;exact Q2 h))
     | cons u3 tl3 =>
      rw[Aw];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B0] at h;exact Q1 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B1] at h;exact Q2 h)
 . rw[M8];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Sf (l j e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) :
  I0 l j e (shiftRight e 4) (a4 ws) ls pz k ws (f2 (fun _=>false) ws)=true ->
   (i2 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold I0
 cases beq (a4 ws) j
 . intro x
   rw[L2 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>G0 j e (shiftRight e 4) pz k ws a b y p g i (f2 (fun _=>false) (l4 f)) tt)
    (fun a b y p _ _ g i f tt=>G1 l j e (shiftRight e 4) pz k ws a b y p g i (f2 (fun _=>false) (l4 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws] at x
   refine L9 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[G0,G1] at h;simp only[j1] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨z,h⟩:=f5 h;obtain ⟨m,h⟩:=f5 h;obtain ⟨n,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[j4] at hb m;rw[e7] at m
    (first | unfold i9 at h | unfold j0 at h);simp only[j9,m3] at h
    unfold j7
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j4,aq,bc,l9,m0,af,bq]
    first
    | (have hd:=K0 j (d7 e false a b) g i (f2 (fun _=>false) f);simp only[d7,ae,↓reduceIte,m3] at hd;rw[hd] at n)
    | (have hd:=K0 j (d7 e true a b) g i (f2 (fun _=>false) f);simp only[d7,↓reduceIte,m3] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[N5];unfold T6;refine L9 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f5 h;rw[e7,af] at h;unfold j7
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j4]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f5 h1;simp only[j4] at hb;obtain ⟨m,h1⟩:=f5 h1;simp only[j4] at m;obtain ⟨n,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
      (first | unfold i9 at h1 | unfold j0 at h1);simp only[j9,j1] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
      first
      | (have hd:=K7 j (d7 e false a b) g i (f1 f);simp only[d7,ae,↓reduceIte,j1] at hd;rw[hd] at n)
      | (have hd:=K7 j (d7 e true a b) g i (f1 f);simp only[d7,↓reduceIte,j1] at hd;rw[hd] at n)
      rw[e7] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e7,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f5 h2;obtain ⟨z1,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold i9 at h2 | unfold j0 at h2);simp only[j9,j1] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(y7 (d7 e false a b) a g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y7 (d7 e true a b) a g i f).symm;simp only[d7,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f5 h3;obtain ⟨z0,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold i9 at h3 | unfold j0 at h3);simp only[j9,j1] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(y7 (d7 e false a b) b g i f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y7 (d7 e true a b) b g i f).symm;simp only[d7,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Sh (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (hsz:succ sz < d) :
  I1 m n f (shiftRight f 4) ls pz (beq (succ (succ sz)) d) k ws (f1 ws)=true ->
   (i2 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i1 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z5 m n f d sz pz k ws l a b i j e=true ->
   (j7 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (a8 i) (a8 j)) (d9 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z5,ae,↓reduceIte] at g h;rw[f0] at h;obtain ⟨z,h⟩:=f5 h;rw[f0,f0,f0,f0,e7,e7,e7,af,af,af] at h;unfold j7
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j4]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only[j4] at hb;rw[f0,f0] at h1;(first | unfold i9 at h1 | unfold j0 at h1);simp only[j9,j1] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only[j4] at hb;rw[f0] at h2;obtain ⟨y,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw[f0,f0] at h2;(first | unfold i9 at h2 | unfold j0 at h2);simp only[j9,j1] at h2;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only[j4] at hb;rw[f0] at h3;obtain ⟨x,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw[f0,f0] at h3;(first | unfold i9 at h3 | unfold j0 at h3);simp only[j9,j1] at h3;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f0] at h4;obtain ⟨q,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw[f0,f0] at h4;(first | unfold i9 at h4 | unfold j0 at h4);simp only[j9,j1] at h4;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f5 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold I1
 exact L9 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z5,f0,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z5,f0,↓reduceIte] using h))
lemma Ru (f i m g e k2:ℕ) (p:ac×i8) :
  j5 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v3 i p.2.ws||(m7 f g e (succ (succ k2)) p).any
    (fun q=>j5 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j5 m7;simp only[s,ae,↓reduceIte,aj,an,L1];unfold M9;simp only[e7,N4,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f5 d;obtain ⟨o,d⟩:=f5 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Bi f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[L5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j5 m7;simp only[s,↓reduceIte,ai,ao,L1];unfold N6;simp only[e7,N4,N5,Bo,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f5 d;have hle_all:g7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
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
           . left;exact Sh f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact S1 f g e (b7 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Sg f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m2] using hb)
           . right;exact S1 f g e (b7 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Sf f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m2] using hb)
         . right
           have y:false=ble (succ (g7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact S1 f g e (b7 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f5 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[L5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma A9 (f d g i e k2:ℕ) (ps:W (ac×i8))
  (k:ps.all (fun p=>!v3 d p.2.ws)=true)
  (j:(ps.flatMap (m7 f i e (succ (succ k2)))).all
   (fun q=>!j5 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Ru f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m7 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma F7 (g d f h e k2:ℕ) (rs:W i8)
  (j:rs.all (fun s=>!v3 d s.ws)=true)
  (i:(rs.flatMap (fun s=>m7 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j5 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j5 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=A9 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g1 (ws:W E):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x3 (f d e k:ℕ) (l:W E):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g1 l)) d) d&&beq (b7 (!beq l.length (k+1)) l) f&&(if beq l.length k then k8 f l else true)
end FastEval
section Soundness
def H6 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,b4 x l<=1/\(b4 x l=1->P l)
structure d0 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r3 pairs w.tt
 hhi:w.hi=r0 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma m9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (hw:d0 M e d w) :
  H6 w.c d.length (fun l=>g0 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=T7 i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d0 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d0 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d0 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t5,t4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Qe {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d0 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Sv {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d0 M e d a) (hb:d0 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r6,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Sq]
 . rw[ha.hhi,hb.hhi,So]
 . refine ⟨t1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r6];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r6,uP (h2 he).1,vP (h2 he).2,cm]
lemma Tv {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d0 M e d a) (hb:d0 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t6,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Tt]
 . rw[ha.hhi,hb.hhi,Sx]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6];rcases h2 he with h | h
   . rw[uP h,bl,y9 (by rw[bn,cm])]
   . rw[vP h,y9 (by rw[bn,cm])]
lemma Sw {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:E}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d0 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d0 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Sr (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Sp (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t5,t4]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G4 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G4 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Rd {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d0 M o e a) (hb:d0 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=b4 pz l)
  (v:∀ l < e.length,b4 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:E),d0 M o e w->∀ l < e.length,¬(b4 w.a l=1/\b4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Bn (R3 _) (m9 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Bn (R3 _) (m9 hb).1;have x:a.c < 32^e.length:=(m9 ha).1;have hbc_lt:b.c < 32^e.length:=(m9 hb).1
 have j:=Q3 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((m9 ha).2 l hl).1;have:=((m9 hb).2 l hl).1;have:=(N1 (by omega:b4 a.c l<=1) (by omega:b4 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=t1 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 32^e.length:=t1 (t1 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,b4 d l<=1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Qg h1 h2 h3 h4 h5 h6
    have t:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw[ha.hnc,ha.hc,H0,F6 _ _ hl,p3]
    have s:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw[hb.hnc,hb.hc,H0,F6 _ _ hl,p3]
    have z:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw[ha.hc,p3]
    have y:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw[hb.hc,p3]
    simpa[d,zc,p3,u8,t,s,z,y] using u
   have i:=l6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ay e.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=t1 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 32^e.length:=t1 (u5 ha.ha.1) (t1 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b4 d l<=1/\b4 d l+b4 (a.c&&&b.c) l=b4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Qp h1 h2 h3 h4 h5 h6
    have t:b4 a.nc l=1^^^(b4 a.a l|||b4 a.b l):=by
     rw[ha.hnc,ha.hc,H0,F6 _ _ hl,p3]
    have s:b4 b.nc l=1^^^(b4 b.a l|||b4 b.b l):=by
     rw[hb.hnc,hb.hc,H0,F6 _ _ hl,p3]
    have z:b4 a.c l=b4 a.a l|||b4 a.b l:=by rw[ha.hc,p3]
    have y:b4 b.c l=b4 b.a l|||b4 b.b l:=by rw[hb.hc,p3]
    simpa[d,zc,p3,u8,t,s,z,y] using u
   have i:=l6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ay e.length _ _ i.1 h.1 (fun l hl=>by
    change b4 (pz - d) l=b4 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Og {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d0 M e d a) (hb:d0 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b4 (a.c&&&b.c) l<=b4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,p3]
 . exact Ox h1 h2 h3 h4
 . exact Pj h1 h2 h3 h4
lemma Sl (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e5,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Su (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma D6 (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e5,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Sb (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e5,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma C5 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W E} (k:∀ w ∈ ws,d0 M e i w)
  (h:i7 (e5 M) (g2 M) f nu zs (ws.map E.tt).toFinset) :
  b7 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Nw (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Sl M e[r].1 e[r].2) (Su M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m5 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e4 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m5 (k w hw)] at j;simp[hr] at j
lemma Q7 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W E} (i:∀ w ∈ ws,d0 M d f w)
  (h:i7 (e5 M) (g2 M) e 0 zs (ws.map E.tt).toFinset) :
  b7 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Nx (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (D6 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m8 (i w hw)] at g;simp[hr] at g
lemma B2 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (n:(ws.map E.tt).Nodup)
  (l:∀ w ∈ ws,d0 M d g w)
  (h:i7 (e5 M) (g2 M) e nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  b7 false ws=2^d.length - 1:=by
 have f:=o3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l7,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Q6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (D6 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m8 (l w hw)] at i;simp[hr] at i
lemma P8 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i7 (e5 M) (g2 M) j nu zs s->s.card=zs.length ->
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
      obtain ⟨w,hw,hd⟩:=Q6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (D6 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases D6 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases D6 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Sb M d[r].1 d[r].2 a b w hz z1 with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=Q6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (D6 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ar {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W E) (h:∀ w ∈ ws,d0 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  k8 (2^e.length - 1) ws=true:=by
 rw[G8,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d8 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m8 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,l.1,l.2]
  have k:(d8 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=F8 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=F8 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,m.1,m.2]
  have k:(d8 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=F8 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=F8 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m4;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Pn,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x0;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x0;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x0 at n;split_ifs at n
       . rw[m5 (h w hw)] at n;simp[hr] at n
       . rw[v6 (h w hw)] at n;simp[hr] at n
       . rw[m8 (h w hw)] at n;simp[hr] at n
lemma Q4 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (m:(ws.map E.tt).Nodup)
  (j:∀ w ∈ ws,d0 M f l w)
  (h:i7 (e5 M) (g2 M) d nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  k8 (2^f.length - 1) ws=true:=by
 have g:=o3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B2 hp m j h (Nat.le_refl _) (by omega);refine Ar ws j (ws.map E.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l7,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m8 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    P8 hp zs nu (ws.map E.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ar ws j R S hR hS n q
lemma Po {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:E} {r:W E} (z0:((nw::r).map E.tt).Nodup)
  (s:∀ w ∈ nw::r,d0 M d p w)
  (h:i7 (e5 M) (g2 M) j nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (b7 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (b7 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B2 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map E.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l7,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m8 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact P8 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d0 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(b7 true r).testBit i=false:=fun i hi=>by
  rw[l7];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m8 e];simp[hi,m,l]
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m8 e];simp[hi]
 . right;apply aw;intro i;rw[i5,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v6 e];simp[hi,m,l]
       . left;rw[l7,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v6 e];simp[hi]
lemma Bf {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:E} {r:W E} (z2:((nw::kw::r).map E.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d0 M d s w)
  (h:i7 (e5 M) (g2 M) j nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A5 (2^d.length - 1) (b7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B2 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map E.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l7,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m8 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact P8 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d0 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(b7 true r).testBit i=false:=fun i hi=>by
  rw[l7];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i5,i5,au,au,ax]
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
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l7,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m5 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v6 e,v6 f];simp[hi]
    . rw[v6 e,m8 f];simp[hi]
    . rw[m8 e,v6 f];simp[hi]
    . rw[m8 e,m8 f];simp[hi]
 unfold A5;simp only[e7,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Q8 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (j:(ws.map E.tt).Nodup)
  (h:i7 (e5 M) (g2 M) d nb.toNat zs (ws.map E.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=K6 j h;simp[v4,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb E.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e5,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,e7,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,e7,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[v4,e7,af,beq_eq,i5];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=K6 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v4,e7,hx,t]
lemma Ba {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (qf:(ws.map E.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i7 (e5 M) (g2 M) e nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  y3 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Q8 qf h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y3,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,e7,af,beq_eq] at zw;simp only[y3,e7,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o3 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 g8,
      za.toNat+o.toNat<=nb.toNat /\
      q7 (e5 M) (g2 M) za (ws.map E.tt).toFinset z1 s1 /\
      q7 (e5 M) (g2 M) o s1 z2 g8/\g8={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g8,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨g8,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,g8,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,g8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,g8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,g8,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g8,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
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
       have zb:=j a (qu ▸ zu x (by simp));simp only[e5,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e5,bi,bh,bj] at zc;rcases qh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[e5,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[y3,e7,af,beq_eq,i0,i5];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[y3,e7,af,beq_eq,i0,i5,r8];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e5,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[y3,e7,af,beq_eq,i0,i5,r8];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e5,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[y3,e7,af,beq_eq,i0,i5]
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
def g9 (ws:W E) (l:ℕ):ℕ:=(ws.map fun w=>b4 w.c l).sum
lemma On {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (k:(ws.map E.tt).Nodup) (i:∀ w ∈ ws,d0 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g9 ws l<=((ws.map E.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d0 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m9 g).2 l hl;simp only[g9,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map E.tt).toFinset.filter (fun t=>g0 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g0 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g9 at iht;omega
  . have n:b4 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q8 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W E):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b4 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m6 (e5 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j6 e av (w.tt&&&e)) /\
   b4 pz l+lb_l+g9 ws l=16+u+k
lemma Pa {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W E}
  (h:q8 d e k nu2 pz ws) (hle:f<=nu2) :
  q8 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma C7 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W E}
  (z2:(ws.map E.tt).Nodup) (y:∀ w ∈ ws,d0 M n d w)
  (j:q8 avM_fn d k nu pz ws)
  (z0:i7 (e5 M) (g2 M) e nu zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f4 d.length=f4 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map E.tt).toFinset,j6 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ah f q o zs nu (ws.map E.tt).toFinset av z0 i;have g:=Be r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (G7 g (by omega) z)
 have hfc:=On z2 y hl;omega
lemma Oj {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W E} {a b:E} :
  ∀ (l1 j:W E) (e:ℕ) (f:W E) (c:i8),
   (c ∈ j7 k m i d g sz ls pz ws a b (e4 d a) (e4 d b)
      (lor e (b7 d l1)) (d9 l (l1.reverse++j) f) f false \/
    c ∈ j7 k m i d g sz ls pz ws a b (e4 d a) (e4 d b)
      (lor e (b7 d l1)) (d9 l (l1.reverse++j) f) f true) ->
   c ∈ j8 k m i d g sz ls pz ws a (e4 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j8,bp,List.reverse_nil,z7,i5,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j8,bp];right;apply ih (y::j) (lor e (e4 d y)) f c;simpa[be,bd,n8,i5,bk] using hc
lemma Ok {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W E} {a b:E} :
  ∀ (l0 i:W E) (e:ℕ) (l1 f:W E) (c:i8),
   (c ∈ j7 j k h d g sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor e (b7 d l0)) (b7 d l1)) (d9 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j7 j k h d g sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor e (b7 d l0)) (b7 d l1)) (d9 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i2 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i2,bp,List.reverse_nil,z7,i5,cs] at hc ⊢;left;exact Oj l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i2,bp];right;apply ih (y::i) (lor e (e4 d y)) l1 f c;simpa[be,bd,n8,i5,bk] using hc
lemma Pt {i j g:ℕ} {f sz ls pz:ℕ} {ws:W E} {a:E} :
  ∀ (l0 h:W E) (d:ℕ) (e:W E) (c:i8),
   c ∈ D4 i j g f sz ls pz ws a (lor d (b7 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,z7,i5,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n8,e4,i5,bk] using hc
lemma Bq {l1 l2:W E} (hp:l1.Perm l2) (l:ℕ):g9 l1 l=g9 l2 l :=
 (hp.map _).sum_eq
lemma Nv {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W E} {a b nw:E} (m:ac)
  (j:d0 M zh e a) (n:d0 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e5 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q8 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=b4 pz l)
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
  q8 y e k nu pz' qd /\
  (z0 < 32^e.length/\∀ l < e.length,b4 z0 l<=30 /\
   b4 z0 l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l):=by
 have g:=m9 j;have h:=m9 n;have zn:a.c&&&b.c < 32^e.length:=u5 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t1 (t1 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t1 (u5 j.ha.1) (t1 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b4 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,p3]
  . exact Qa h1 h2 h3 h4
  . exact Qf h1 h2 h3 h4
 have zg:∀ l < e.length,b4 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (N1 h1 h2).1
 have zm:=Q3 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l6 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Og j n m
 have d:∀ l < e.length,b4 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=b4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b4 ((pz+(a.c&&&b.c)) - nw.c) l+b4 nw.c l=b4 pz l+b4 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b4 (a.c&&&b.c) l<=b4 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m6 (e5 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j6 zo av' (w.tt&&&zo)) /\
    b4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g9 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b4 a.c l+b4 b.c l+g9 r l:=by
   rw[Bq v l];simp only[g9,bL,da];omega
  have hsum_nwr:g9 (nw::r) l=b4 nw.c l+g9 r l:=by
   simp only[g9,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b4 a.c l=0/\b4 b.c l=0
  . rcases Au av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Aq zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:b4 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,As zc ha' hb' hab' hz',?_,?_⟩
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
      . have qa:b4 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:b4 a.c l=1\/b4 b.c l=1:=by omega
    have za:j6 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r6,h0];left;simp
         . rw[t6,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r6,h1,bo,bn,cm];exact f b p
         . rw[t6,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r6,h0];left;simp
         . rw[t6,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r6,h1,bn,cm];exact f a q
         . rw[t6,h1,y9 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Pz zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::b::r) l=b4 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g9 (nw::a::r) l=b4 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l6 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g9 (nw::a::b::r) l=b4 a.c l+b4 b.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Oc {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W E} {a nw:E}
  (zd:d0 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q8 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=b4 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q8 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,b4 z l<=30/\b4 z l=b4 pz l - b4 a.c l):=by
 have g:=m9 zd
 have e:=l6 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m6 (e5 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j6 z1 av' (w.tt&&&z1)) /\
    b4 (pz - a.c) l+lb_l+g9 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g9 ws l=b4 a.c l+g9 r l:=by
   rw[Bq v l];simp only[g9,bL,da]
  have hsum_nwr:g9 (nw::r) l=b4 a.c l+g9 r l:=by
   simp only[g9,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b4 a.c l=0
  . rcases Av (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Aq t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,At t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':b4 a.c l=1:=by omega
    have q:j6 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,G4 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
   have hsc:g9 (nw::a::r) l=b4 a.c l+g9 (nw::r) l:=by
    simp only[g9,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Q5 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z1:∀ w ∈ ws,d0 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (a4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B6 M (2^d.length - 1) i (a4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (B6 M (2^d.length - 1) i (a4 ws) ls pz e l ws m (a::f)) true _=true;rw[e7,af];rcases h with h1 | h2
  . left;unfold D4 at h1
    cases hp':A4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t8 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,l9,List.any_cons,bc,bq,z,ak,<- ze,m2,af] at h1;simp only[U0,g5,A0,j9,m2]
    have p:beq (lor (b7 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(b7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l7,m5 o]
      have h1:ws.any (fun w=>(e4 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (b7 false f) (b7 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (b7 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i5,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i5,v,ax];simp[hr]
        rw[<- hx] at t
        have q:b7 false ws|||a.s1=((b7 false f|||b7 false m)|||a.a0)|||a.s0:=by
         rw[y,z3,R9,n8,<- Qe o];apply aw;intro j;simp only[au,e4]
         cases (b7 false f).testBit j<;>cases (b7 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a4 (a::f)=lor (a4 f) a.s0:=by
     change a.s0|||a4 f=a4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma K1 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=b4 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,b4 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,b4 c l<=1)
  (h1:beq (land (sub pz δ) (f4 L)) (f4 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f4 L)) (f4 L)=true) :
  beq (land (sub pz c) (f4 L)) (f4 L)=true:=by
 have d:=l6 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=b4 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=l6 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=b4 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=l6 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Ax {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,b4 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,b4 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,b4 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,b4 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀ l < L,b4 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i5,i0,p3,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma N0 {M:ℕ} {e d:W (ℕ×ℕ)} {w:E} (hw:d0 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,b4 w.nc l<=1:=by
 have hc:=m9 hw;have h1:n4 d.length < 32^d.length:=R3 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H0,F6 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b4 w.c l<;>decide
lemma An {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W E} {a b:E} (f:ac)
  (k:∀ w ∈ ws,d0 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i5,i0,r8,au,ar,ay] at g;rw[<- g]
 cases d:(a4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a4 ws).testBit r=true:=by
     rw[m2,l7,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a4 ws).testBit r=true:=by
     rw[m2,l7,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i5,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Px {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:d0 M d e a) (hb:d0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i5,r8,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Py {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:d0 M d e a) (hb:d0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i5,r8,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma L8 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ d9 e f d):w ∈ ws:=by
 rw[g];unfold d9 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma K5 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W E} {a b k:E} {isOr:ac}
  (l:∀ w ∈ ws,d0 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:b7 false (d7 guard isOr a b::k::d9 i j h)=2^d.length - 1) :
  a4 ws=2^d.length - 1:=by
 rw[m2];have ha:d0 M d f a:=l a (g ▸ by simp)
 have hb:d0 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l7]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(b7 false (d7 guard isOr a b::k::d9 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l7,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Px ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,L8 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr]
lemma Np (ws:W E) (r:ℕ) :
  (d8 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d8,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d8,au,ar,af,ah,S5,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma C4 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W E} {a b i w:E} {p:ac}
  (zt:(ws.map E.tt).Nodup) (zh:∀ u ∈ ws,d0 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ d9 k l d)
  (v:m4 ((2^e.length - 1)^^^d8 ws) w=false) :
  k8 (2^e.length - 1) (d7 n p a b::i::d9 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d0 M e q a:=zh a (z ▸ by simp)
 have hb:d0 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=L8 z t;have s:d0 M e q w:=zh w zc
 have j:(a::b::d9 k l d).map E.tt |>.Nodup:=by
  have hp:List.Perm (a::b::d9 k l d) ws:=by
   rw[z];unfold d9;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map E.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(d9 k l d).map E.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d7 n p a b::i::d9 k l d
 have za:∀ r,w.s1.testBit r=true->(d8 ws).testBit r=false->(d8 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d8 g).testBit r=true:=by cases h:(d8 g).testBit r<;>simp_all
  rw[Np] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>F8 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d7 n p a b).s1.testBit r=false:=by
   cases h:(d7 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Py ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d7 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:d9 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (L8 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (L8 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m4 (o^^^d8 g) w=false:=by
  unfold m4 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d8 ws) f) 0=false->beq (land (o^^^d8 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d8 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d8 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d8 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m5 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d8 g)&&&f).testBit r=false:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d8 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G8]
 have zf:g.all (m4 (o^^^d8 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma C8 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ d9 e f d:=by
 rw[g] at hw;unfold d9;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ai {ws:W E} (d:(ws.map E.tt).Nodup)
  {x y:E} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Oz {ws l n j:W E} {a b u1 u2:E}
  (g:(ws.map E.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:E->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ d9 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C8 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C8 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map E.tt).Nodup:=g.sublist (List.filter_sublist.map E.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ai g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ai g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Oy {ws k l i:W E} {a b u1 u2 u3:E} {us:W E}
  (m:(ws.map E.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:E->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ d9 k l i,P w=true:=by
 have d:((ws.filter P).map E.tt).Nodup:=m.sublist (List.filter_sublist.map E.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C8 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C8 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,C8 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Qc {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W E->ac) (ws:W E)
  (ze:(ws.map E.tt).Nodup) (za:∀ w ∈ ws,d0 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=b4 pz l)
  (qm:succ sz=j) :
  (i2 M (2^zd.length - 1) (f4 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   E2 M (2^zd.length - 1) (f4 n.length) (shiftRight (f4 n.length) 4) (a4 ws) ls pz t ws (f2 (fun _=>false) ws)=true:=by
 let e:=f4 n.length;let k:=2^zd.length - 1;let ck (w:E):=beq (land (sub pz w.c) e) e;have qb:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have qa:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have qe:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qd:beq (succ sz) j=true:=beq_eq.mpr qm;have qc:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':E->ac) (m:ac) (f:E->E->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((k8 k (d7 e m a b::a::d9 g i d)=true \/
    k8 k (d7 e m a b::b::d9 g i d)=true)->f a b=true) ->
   (j7 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (a8 g) (a8 i)) (d9 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o8 M k e (shiftRight e 4) pz (beq (a4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (a8 g) (a8 i)) (a8 d) g i (f2 ck' d) (lor a.tt b.tt)
    else o7 k e (shiftRight e 4) pz (beq (a4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (a8 g) (a8 i)) (a8 d) g i (f2 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,b4 a.c l<=1:=⟨(m9 q).1,fun l hl=>((m9 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,b4 b.c l<=1:=⟨(m9 p).1,fun l hl=>((m9 p).2 l hl).1⟩;have hδ_and:=Ax ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (N0 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (N0 q);have hδ_or:=Ax ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (N0 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (N0 q)
  cases m<;>(
   unfold j7 at h
   simp only[ae,↓reduceIte,qb,qa,zz,qe,qd,qc,
    aj,ak,an,ao,ap,j4] at h
   first
   | (
    cases u:i1 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n0 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases u:i1 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨u,?_⟩;simp only[o7,o8,ae,↓reduceIte];apply f8 z;rw[e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j4] at hb;apply f8 hb
     first | unfold H1 | unfold H4
     apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,m3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inl (by simpa[d7] using zg))
     have qo:ck a=true:=by
      first
      | exact K1 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact K1 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply f8 (by simp[qi,qo]);simp only[<- j4] at hb;apply f8 hb
     first | unfold B4 | unfold B5
     apply f8 zx;simp only[<- j4] at zq;apply f8 zq
     first
     | (have hd:=y6 k (d7 e false a b) a g i (f2 ck' d);simp only[d7,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=y6 k (d7 e true a b) a g i (f2 ck' d);simp only[d7,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply f8 zg;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,m3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have qi:f a b=true:=zk (inr (by simpa[d7] using zg))
     have qn:ck b=true:=by
      first
      | exact K1 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact K1 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply f8 (by simp[qi,qn]);simp only[<- j4] at hb;apply f8 hb
     first | unfold B4 | unfold B5
     apply f8 zv;simp only[<- j4] at zq;apply f8 zq
     first
     | (have hd:=y6 k (d7 e false a b) b g i (f2 ck' d);simp only[d7,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=y6 k (d7 e true a b) b g i (f2 ck' d);simp only[d7,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply f8 zg;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,m3];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(K4 (d7 e false a b) a b g i d).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=An false za zn zm (beq_eq.mp zl);have zo:beq (a4 ws) k=true:=beq_eq.mpr y;apply f8 zo;unfold S3;apply f8 zw;rw[y] at zl;apply f8 zl)
     | (have hc:=(K4 (d7 e true a b) a b g i d).symm;simp only[d7,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=An true za zn zm (beq_eq.mp zl);have zo:beq (a4 ws) k=true:=beq_eq.mpr y;apply f8 zo;unfold S6;apply f8 zw;rw[y] at zl;apply f8 zl)
     apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,m3];exact hn)
 have r:∀ (ck':E->ac) (f:E->E->ac)
   (fA fO:E->ac->E->ac->ℕ->ℕ->W E->W E->c6->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (k8 k (d7 e m a b::a::d9 g i d)=true \/
     k8 k (d7 e m a b::b::d9 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o7 k e (shiftRight e 4) pz (beq (a4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o8 M k e (shiftRight e 4) pz (beq (a4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i2 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v9 ls fA fO (f2 ck' ws)=true:=by
  intro ck' f fA fO zk qq qp v
  rw[L2 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f2 ck' (l4 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f2 ck' (l4 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
  exact K9 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j1,ae,↓reduceIte] using qq a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j1,↓reduceIte] using qp a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E2 M k e (shiftRight e 4) (a4 ws) ls pz t ws (f2 (fun _=>false) ws)=true;unfold E2
 cases zb:beq (a4 ws) k
 . rw[u9];simp only[Nat.zero_or,Nat.zero_and,r8];rw[Bp]
   cases hf:ws.filter (fun w=>!m4 (k^^^d8 ws) w) with
   | nil =>
    rw[M8];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D3];exact id) v
   | cons u1 ql =>
    cases ql with
    | nil =>
     have qh:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (k8 k (d7 e m a b::a::d9 g i d)=true \/
        k8 k (d7 e m a b::b::d9 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m4 (k^^^d8 ws) w):=by rw[hf];simp
      have zs:=C8 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m4 (k^^^d8 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[C4 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[C4 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qh
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D1,B0];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D3,B1];all_goals exact id) v
    | cons u2 qk =>
     cases qk with
     | nil =>
      have qg:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k8 k (d7 e m a b::a::d9 g i d)=true \/
         k8 k (d7 e m a b::b::d9 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra qj;obtain ⟨w,zi,zp⟩:=Oz ze o (fun w=>!m4 (k^^^d8 ws) w) hf qj;have zh:m4 (k^^^d8 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C4 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ qg
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D1,B0];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D3,B1];all_goals exact id) v
     | cons u3 tl3 =>
      have qf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k8 k (d7 e m a b::a::d9 g i d)=true \/
         k8 k (d7 e m a b::b::d9 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Oy ze o (fun w=>!m4 (k^^^d8 ws) w) hf;have zh:m4 (k^^^d8 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C4 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Aw];exact r (fun _=>false) (fun _ _=>false) _ _ qf (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B1];exact id) v
 . rw[M8];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Qb {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W E->ac) (ws:W E)
  (ze:(ws.map E.tt).Nodup) (z0:∀ w ∈ ws,d0 M n za w) :
  (i2 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   I0 M (2^n.length - 1) guard (shiftRight guard 4) (a4 ws) ls pz m ws (f2 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I0
 cases z1:beq (a4 ws) l
 . rw[L2 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G0 l guard (shiftRight guard 4) pz m ws a b z2 q i j (f2 (fun _=>false) (l4 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G1 M l guard (shiftRight guard 4) pz m ws a b z2 q i j (f2 (fun _=>false) (l4 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
   refine K9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j4] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G0 | unfold G1
    simp only[j1];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j4] at hb;apply f8 hb;apply f8 g;simp only[<- j4] at o;rw[<- e7] at o;apply f8 o
      first
      | (have hd:=K0 l (d7 guard false a b) i j (f2 (fun _=>false) f);simp only[d7,ae,↓reduceIte,m3] at hd;rw[<- hd] at p)
      | (have hd:=K0 l (d7 guard true a b) i j (f2 (fun _=>false) f);simp only[d7,↓reduceIte,m3] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,m3];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a4 ws=l:=by
       first
       | exact K5 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
       | exact K5 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a4 ws=l:=by
       first
       | exact K5 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
       | exact K5 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d7] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[N5];unfold T6;refine K9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j4] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f8 g;rw[e7,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j4] at hb;apply f8 hb;simp only[<- j4] at o;rw[<- e7] at o;apply f8 o
      first
      | (have hd:=K7 l (d7 guard false a b) i j (f1 f);simp only[d7,ae,↓reduceIte,j1] at hd;rw[<- hd] at p)
      | (have hd:=K7 l (d7 guard true a b) i j (f1 f);simp only[d7,↓reduceIte,j1] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,j1];exact hn
    . right;rw[e7,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y7 (d7 guard false a b) a i j f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y7 (d7 guard true a b) a i j f).symm;simp only[d7,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zd;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,j1];exact hn
    . right;rw[e7,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y7 (d7 guard false a b) b i j f).symm;simp only[d7,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y7 (d7 guard true a b) b i j f).symm;simp only[d7,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zc;apply f8 hf;(first | unfold i9 | unfold j0);simp only[j9,j1];exact hn)
lemma Qd (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z0:(ws.map E.tt).Nodup) (hsz:succ sz < d) :
  (i2 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I1 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f1 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j7 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (a8 j) (a8 k)) (d9 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z5 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j7 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j4] at h
   first
   | (
    cases f:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n0 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases f:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨f,?_⟩;simp only[z5,ae,↓reduceIte];rw[f0];apply f8 n;rw[f0,f0,f0,f0,e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j4] at hb;apply f8 hb;apply f8 hf;rw[f0,f0]
     (first | unfold i9 | unfold j0);simp only[j9,j1];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j4] at hb;apply f8 hb;rw[f0];apply f8 z;apply f8 hf;rw[f0,f0]
     (first | unfold i9 | unfold j0);simp only[j9,j1];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j4] at hb;apply f8 hb;rw[f0];apply f8 y;apply f8 hf;rw[f0,f0]
     (first | unfold i9 | unfold j0);simp only[j9,j1];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f0];apply f8 r;apply f8 hf;rw[f0,f0]
     (first | unfold i9 | unfold j0);simp only[j9,j1]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f8 z1 hn)
 unfold I1
 exact K9 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z5,f0,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z5,f0,↓reduceIte] using hd⟩)
lemma Pw {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i8)
  (p:(st0.ws.map E.tt).Nodup) (g:∀ w ∈ st0.ws,d0 M pairs lanes w)
  (n:st0.pz < 32^lanes.length) (r:∀ l < lanes.length,16<=b4 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(m7 M (2^pairs.length - 1) (f4 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j5 M target f (2^pairs.length - 1) (f4 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j5 M target f (2^pairs.length - 1) (f4 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w4];exact ble_eq.mpr t
 cases nb
 . unfold j5 m7;simp only[ae,↓reduceIte,aj,an,L1];unfold M9;simp only[g5,A0,N4,m2,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=succ (k+2):=by
          rw[w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Bi M (2^pairs.length - 1) (f4 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[L5 M (2^pairs.length - 1) (f4 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j5 m7;simp only[↓reduceIte,ai,ao,L1];unfold N6;simp only[g5,A0,N4,N5,Bo,m2,o,af];intro h;rcases h with hg | d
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
           . left;exact Qd M (2^pairs.length - 1) (f4 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m2];exact Q5 (f4 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m2];exact Qc (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m2];exact Q5 (f4 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m2];exact Qb (f4 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m2];exact Q5 (f4 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[L5 M (2^pairs.length - 1) (f4 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Rg {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (xh:(ws.map E.tt).Nodup) (xd:∀ w ∈ ws,d0 M n f w)
  (qz:q8 qj f (k+3) nb.toNat pz ws)
  (yh:n2 (e5 M) (g2 M) y nb.toNat ls zs (ws.map E.tt).toFinset)
  (uc:zs.length<=k+3) (un:ws.map E.tt≠[y]) :
  ∃ (c:i8) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     b7 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i2 M (2^n.length - 1) (f4 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i2 M (2^n.length - 1) (f4 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v5 M (2^n.length - 1) (f4 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d0 M n f w) /\
    q8 qj f (k+2) nb'.toNat c.pz c.ws /\
    n2 (e5 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have u3:=n7 yh
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=K6 xh yh;exact absurd (by simp[hx]) un
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f4 f.length
  have qx:∀ l < f.length,16<=b4 pz l :=
   (u6 f.length pz qz.1).mp (C7 qp xh xd qz u3 uc)
  have hle':zs'.length<=k+2:=by simp only[bg] at uc;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i7 (e5 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W E),
    (m.map E.tt).Nodup->(∀ w ∈ m,d0 M n f w) ->
    (m.map E.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A3 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A3;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Q4 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B2 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yh with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yw,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩ |
            ⟨uk,⟨A,g,⟨a_tt,rfl,hz⟩,xa,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=n7 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o3 zx;rw[bv qt] at ql;have xc:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));have yv:b_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xq,rfl⟩:=az.mp xc;obtain ⟨wb,xp,rfl⟩:=az.mp yv;have yy:wa≠wb:=fun he=>yw (congrArg E.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:E} {l0 l1 t:W E},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n2 (e5 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W E,(m.map E.tt).Nodup->(∀ w ∈ m,d0 M n f w) ->
       (m.map E.tt).toFinset=insert z g->b7 d m=z0) ->
      ∃ c ∈ i2 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d0 M n f w) /\
        q8 qj f (k+2) nu_out c.pz c.ws /\
        n2 (e5 M) (g2 M) y nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yr qk yd hz' yg qh yu;have q:=n7 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map E.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xn:b.tt ∉ r.map E.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map E.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have yo:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d0 M n f a:=xd a (ze.mem_iff.mpr (by simp));have qe:d0 M n f b:=xd b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d0 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yt:t8 M z ws=true :=
      Bm z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yq:i1 ls a.tt b.tt z=true:=Ss ls a.tt b.tt z yg
     have u1:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=u1;let xu:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xz:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xg:=xu^^^xz;let xt:=xu&&&xg;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let uf:=xg^^^xt;let znc:=n4 f.length^^^zc;let nw:E:=⟨z,xu,xz,xt,xg,uf,za,zb,zc,znc⟩
     have zr:d0 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xu xz xg xt za zb zc nw ⊢
      . subst zw;exact Sv zg qe
      . subst zw;exact Tv zg qe
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xm:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xi:=Nv (nw:=nw) e zg qe zw rfl hz' ze (Pa qz yr) qx o zu;have zm:=xi.1;have zn:=xi.2.1
     have xo:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map E.tt).Nodup/\(∀ w ∈ m,d0 M n f w) /\
       (m.map E.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map E.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yd ▸ by simp[he])
      have ya:z≠b.tt:=fun he=>qq (yd ▸ by simp[he])
      cases qa:o<;>cases xw:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::r).map E.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,ya,qc],bf.mpr ⟨xn,qf⟩⟩
        have zp:((nw::b::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xw
        have z1:((nw::a::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xw
        have z1:((nw::a::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,ya,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xn,qf⟩⟩⟩
        have zp:((nw::a::b::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xo;have hstep_inv':q8 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=C7 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have xs:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b4 zi l<=b4 zd l:=by
       rw[zq];have zt:=m9 zg;have qs:=m9 qe
       have yx:∀ j < f.length,15<=b4 zd j:=by
        intro j hj;have hq:b4 zd j+b4 nw.c j=b4 pz j+b4 (a.c&&&b.c) j:=(xi.2.2 j hj).2;have:=qx j hj;have:=(m9 zr).2 j hj |>.1;omega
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
     have yk:b7 d m=z0:=yu m hnc u zh
     have zz:lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d t)=b7 d r:=by
      simp[r,z3,bk]
     have yz:⟨z,zi,m⟩ ∈ j7 M z0 gd d (k+3) ws.length ls pz ws a b (e4 d a) (e4 d b)
       (lor (lor 0 (b7 d l0)) (b7 d l1)) r t e:=by
      unfold j7
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i5,<- zw] using yq
      have hfr':(if e then n1 M z ws else n0 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ob yt
       . exact Oi yt
      have ue:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yf:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Rd ue zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xl:beq (land zd gd) gd=true:=beq_eq.mpr qv;simp only[hpor',yf,xl,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d t)) (if d then xg else xt) =
        e4 d nw|||b7 d r:=by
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
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have uh:gd>>>4=n4 f.length:=Pb f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xu,xz,xg,xt,uf,za,zb,zc,znc,uh]
      have u2:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have y1:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have y2:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xy:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e4 d nw|||b7 d r:=by
       cases e<;>simpa[xu,xz,xg,xt,i0,i5,r8] using qn
      rw[xb,u2,xy,zz,y2,y1];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xw:zu<;>simp only[qa,xw] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e4 d nw|||b7 d r) z0=true:=by simpa[beq_eq,n8] using yk
        have ug:(!(d&&beq ws.length (k+3))||(beq (lor (b7 d r) nw.s0) z0||beq (lor (b7 d r) nw.a0) z0))=true:=by
         cases yl:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,ub⟩:=ag.mp yl;have hlen0':=beq_eq.mp ub;exact Po hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ug,Bool.and_self,↓reduceIte]
        exact qb nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e4 d nw|||b7 d r) (e4 d b)) z0=true:=by
         rw[beq_eq,i5,<- yk,n8,n8];apply aw;intro i;simp only[au]
         cases (e4 d nw).testBit i<;>cases (b7 d r).testBit i<;>cases (e4 d b).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (b7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Bf hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,yb,Bool.or_true,Bool.and_self,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xx:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e4 d nw|||b7 d r) (e4 d a)) z0=true:=by
         rw[beq_eq,i5,<- yk,n8,n8];apply aw;intro i;simp only[au]
         cases (e4 d nw).testBit i<;>cases (b7 d r).testBit i<;>cases (e4 d a).testBit i<;>rfl
        have yb:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (b7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yl:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xj⟩:=ag.mp yl;have hlen1':=beq_eq.mp xj;exact Bf hp hnc u (zh ▸ q) hle' (by simp;omega)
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
       apply Ok l0 [] 0 l1 t ⟨z,zi,m⟩;have uj:d9 (l0.reverse++[]) l1.reverse t=r:=by simp[d9,r]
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
    . have xf:b7 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact Q7 hp xd u3
         | true=>simp at hnb0
       . exact B2 hp xh xd u3 uc (beq_eq.mp x2)
      have zk:n2 (e5 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb E.tt,<- bR xh,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have ud:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Oe zl ud
      have qr:∀ (m:W E),(m.map E.tt).Nodup->(∀ w ∈ m,d0 M n f w) ->
        (m.map E.tt).toFinset=insert z g->b7 false m=z0:=fun m _ u zh =>
       Q7 hp u (zh ▸ n7 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=Ca xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Bx M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,false,by simp[qm,xf,hc,z0,gd],rest_ex⟩
    . have ul:nb=true:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst ul
      have xe:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=Ca xq xp yy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>C5 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Bx M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>C5 hp u (zh ▸ zx));exact ⟨c,true,by simp[xe,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at uk
    | true =>
     have zk:n2 (e5 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=n7 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=o3 qu;rw[bv qt] at ql;have xc:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,ym,rfl⟩:=az.mp xc;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yn:ws.length<=k+3:=by
      rw[<- cb E.tt,<- bR xh,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yt:t8 M z ws=true :=
      Bm z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yp:A4 ls a.tt z=true:=Se ls a.tt z (by
      rcases xa with h0 | hm | ua
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr ua))
     obtain ⟨l0,t,qk⟩:=List.append_of_mem ym;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact List.perm_middle
     have xr:((a::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp xh;have qo:a.tt ∉ r.map E.tt:=(bf.mp xr).1;have qf:(r.map E.tt).Nodup:=(bf.mp xr).2;have yo:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d0 M n f a:=xd a ym;have qd:∀ w ∈ r,d0 M n f w:=fun w hw=>xd w (ze.mem_iff.mpr (by simp[hw]));let nw:E:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d0 M n f nw:=by
      subst qy;exact Sw (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xm:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xm,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have ys:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact ⟨hr,ys⟩
      . rintro ⟨hv,ys⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 ys
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xi:=Oc (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xi.1;have zn:=xi.2.1;have qc:z ∉ r.map E.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map E.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d0 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map E.tt).toFinset=insert z g:=by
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
      rw[<- cb E.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=C7 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have xs:=(u6 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xs
      . exact xs
      . have zt:=m9 zg
        have ye:=l6 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xi.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[ye.2 l hl] at xs;omega
     have xk:b7 false m=z0:=Q7 hp u (zh ▸ qu)
     have zz:lor (lor 0 (b7 false l0)) (b7 false t)=b7 false r:=by
      simp[r,z3]
     have um:⟨z,zi,m⟩ ∈ D4 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (b7 false l0)) r t:=by
      unfold D4;have hpor':A4 ls a.tt (xor M a.tt)=true:=by simpa[r8,<- qy] using yp
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr qv;have hfr':t8 M (xor M a.tt) ws=true:=by simpa[r8,<- qy] using yt
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xb:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (b7 false l0)) (b7 false t)) a.a0 =
        e4 false nw|||b7 false r:=by
       rw[zz,i5,bl];rfl
      rw[xb,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xk ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr yn;have zj:beq (e4 false nw|||b7 false r) z0=true:=by simpa[beq_eq,n8] using xk
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e4 false nw|||b7 false r) a.s0) z0=true:=by
         rw[beq_eq,i5,<- xk,n8,n8];apply aw;intro i;simp only[au]
         change ((e4 false nw).testBit i||(b7 false r).testBit i||(e4 false a).testBit i) =
             ((e4 false nw).testBit i||((e4 false a).testBit i||(b7 false r).testBit i))
         cases (e4 false nw).testBit i<;>cases (b7 false r).testBit i<;>cases (e4 false a).testBit i<;>rfl
        simp only[zo,qg,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have yj:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yc:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Pt l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using um
      rwa [<- qk] at yc
     have yi:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[yi,yj,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Bd {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,d0 M pairs lanes w) ->
   q8 avM_fn lanes k nb.toNat pz ws ->
   n2 (e5 M) (g2 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   j5 M target (M^^^target) (2^pairs.length - 1) (f4 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=K6 e d
  cases nb<;>simp[j5,v8,Bv,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j5 v8;simp only[ae,↓reduceIte];exact Q8 e (n7 d) f
   . unfold j5 v8;simp only[↓reduceIte];exact Q8 e (n7 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j5 v8;simp only[ae,↓reduceIte];exact Ba e (fun w hw=>(m w hw).sub) z y (n7 d) f
    . unfold j5 v8;simp only[↓reduceIte];exact Ba e (fun w hw=>(m w hw).sub) z y (n7 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o3 (n7 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,16<=b4 pz l :=
     (u6 lanes.length pz j.1).mp (C7 t e m j (n7 d) f)
    apply Pw (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map E.tt=[target]
    . left;simp[Bv,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Rg hp t e m j d f hg;unfold m7;simp only[w4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (b7 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*x8 tt rest
def x9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*x9 tt rest
lemma Oq (tt:ℕ) (d:W (ℕ×ℕ)) :
  H6 (x8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x8;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p0];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*x8 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o9]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*x8 tt e)/32 =
       x8 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Os (tt:ℕ) (d:W (ℕ×ℕ)) :
  H6 (x9 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x9;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p0];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*x9 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o9]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*x9 tt e)/32 =
       x9 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma H3 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (o:∀ w ∈ ws,d0 M h d w) (i:ws.length<=31) :
  g1 ws < 32^d.length /\
  ∀ l < d.length,b4 (g1 ws) l=g9 ws l/\g9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g1,g9,M7],by simp[g9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d0 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=m9 k
  have j:=Q3 d.length w.c (g1 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b4 (w.c+g1 e) l=b4 w.c l+g9 e l /\
   b4 w.c l+g9 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i6:ℕ:=36
def b5:ℕ:=68719476735
def h9:ℕ:=43178921963
lemma Sc:b5=2^i6 - 1:=by decide +kernel
lemma z4 (r:ℕ):b5.testBit r=decide (r < i6):=by
 rw[Sc,ax]
def Cb:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Vb (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y4:W (W ac):=Cb.map Vb
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E7 (M:ℕ):ad ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c9 (M k:ℕ):Prop:=¬ k4 (e5 M) (g2 M) (h9&&&M) k 1 (E7 M)
def D9 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:E):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r3 e w.tt)&&beq w.hi (r0 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x8 w.tt d)&&beq w.b (x9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def E8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=r3 e w
 let hi:=r0 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x8 w d
 let b:=x9 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma M6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (h:D9 M e d w=true):d0 M e d w:=by
 unfold D9 at h;simp only[ah,cj,beq_eq,i0,i5,r8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Oq w.tt d
 . rw[hb];exact Os w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g6 (E:W (W ac)) (i:ℕ):ℕ:=w6 (E.map fun w=>w.getD i false)
lemma Qj (E:W (W ac)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases E[r]?<;>simp
lemma v7 (E:W (W ac)) (i r:ℕ) :
  (g6 E i).testBit r=(E.getD r []).getD i false:=by
 rw[g6,S7,Qj]
lemma T5 {E:W (W ac)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma T4 {E:W (W ac)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Ql {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Qk {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Bt (E:W (W ac)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < E.length
 . simp[h]
 . simp[h]
lemma U1 {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g6 (E.map (fun w=>step w g)) i=g6 E i:=by
 apply aw;intro r;rw[v7,v7,Bt]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];rw[Ql (by rw[hl _ (T5 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[T4 (cy h)]
lemma Ri {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):g6 E i=0:=by
 apply aw;intro r;rw[v7,cp]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (T5 h)];exact hi)
 . rw[T4 (cy h)];rfl
lemma Sk {E:W (W ac)} (hN:E.length=i6) (i r:ℕ) (hr:i6<=r) :
  (g6 E i).testBit r=false:=by
 rw[v7,T4 (by omega)];rfl
lemma Bz {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x&&&b5=x:=by
 apply aw;intro r;rw[ar,z4]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
lemma Cc {x:ℕ} (hx:∀ r,i6<=r->x.testBit r=false):x|||b5=b5:=by
 apply aw;intro r;rw[au,z4]
 by_cases h:r < i6<;>simp[h];exact hx r (cy h)
def U4 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y0 {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (i6<=r->z.testBit r=false)) :
  g6 (E.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v7,Bt]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];have:=Qk (w:=E.getD r []) (g:=g);rw[hl _ (T5 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ce:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w3 (gs:W Gate):ℕ:=(gs.filter fun g=>Ce g.op).length
lemma Ns (C:Circuit):w3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Rk {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i6) (av:ad ℕ) (d:∀ i,j6 b5 av (g6 E i))
  (g:Gate) (hg:U4 g) :
  ∃ z,(j6 b5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e5 b5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 b5 a)) /\
   g6 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Sk hN;have m:∀ r,i6<=r->b5.testBit r=false:=fun r hr=>by rw[z4];simp;omega
 have hmk':∀ r,r < i6->b5.testBit r=true:=fun r hr=>by rw[z4];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b5,inl (inr (inl rfl)),y0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b5,inl (inr (inl rfl)),y0 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 E i,inl (d i),y0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨g6 E i,inl (d i),y0 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨b5^^^g6 E i,?_,y0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b5^^^g6 E i=0
        . exact inl (inl f)
        . by_cases e:b5^^^g6 E i=b5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 E i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 E i&&&g6 E j,?_,y0 hl hN _ _ ?_⟩
    . by_cases f:g6 E i&&&g6 E j=0
      . exact inl (inl f)
      . by_cases e:g6 E i&&&g6 E j=b5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Bz (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Bz (hi i)];exact d i
            . by_cases he:g6 E i=g6 E j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g6 E i|||g6 E j,?_,y0 hl hN _ _ ?_⟩
    . by_cases f:g6 E i|||g6 E j=0
      . exact inl (inl f)
      . by_cases e:g6 E i|||g6 E j=b5
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Cc (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Cc (hi i)] at e;exact absurd rfl e
            . by_cases he:g6 E i=g6 E j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b5^^^g6 E i,?_,y0 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b5^^^g6 E i=0
        . exact inl (inl f)
        . by_cases e:b5^^^g6 E i=b5
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 E i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H7 (gs:W Gate) (E:W (W ac)):W (W ac):=gs.foldl (fun E g=>E.map (fun w=>step w g)) E
lemma Rv (gs:W Gate) :
  ∀ E,H7 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp[H7]
 | cons g gs ih=>intro E;show H7 gs (E.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Rw (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,U4 g)
  (m:tgt≠0) (l:tgt≠b5) :
  ∀ (L:ℕ) (E:W (W ac)) (av:ad ℕ),(∀ w ∈ E,w.length=L)->E.length=i6 ->
   (∀ i,j6 b5 av (g6 E i))->∀ o,g6 (H7 gs E) o=tgt ->
   k4 (e5 b5) (g2 b5) tgt gs.length (w3 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN d o ho;obtain ⟨z,hz,f⟩:=Rk hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(E.map (fun w=>step w g)).length=i6:=by simp[hN]
  have e:w3 gs<=w3 (g::gs):=by
   unfold w3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j6 b5 av (g6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[U1 hl g hi];exact d i
    exact inl (B3 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j6 b5 (insert z av) (g6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[U1 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B3 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j6 b5 (insert z av) (g6 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[U1 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w3 (g::gs)=w3 gs+1:=by
     unfold w3;rw[List.filter_cons,ite_eq_left (by simp[Ce,j])];simp
    have h:w3 (g::gs) - 1=w3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Tw:y4.length=i6:=by decide +kernel
lemma Cd:∀ w ∈ y4,w.length=12:=by decide +kernel
lemma Bg:h9≠0/\h9≠b5/\h9&&&b5=h9:=by decide +kernel
lemma Sn:(List.range 12).all (fun i =>
 let x:=g6 y4 i
 beq x 0||beq x b5||(a6.map (fun u=>land u b5)).contains x)=true:=by decide +kernel
def M2 (i j w:Nat):Nat:=J9 (Nat.pow 2 i) fun pi=>J9 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma nZ (i j w:Nat):M2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold M2;rw[U9,U9,O2,O2];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Pf (i j w k:Nat) :
  (M2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[nZ]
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
def l8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>M2 i j (l8 xs w)
def S0:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (S0 xs)
lemma F9 (xs:W (Nat×Nat)) (w k:Nat) :
  (l8 xs w).testBit k=w.testBit (S0 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Pf i j _ k).trans (ih _)
lemma Pd (xs:W (Nat×Nat)):Function.Injective (l8 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(S0 xs).surjective k;simpa only[F9] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Pc (xs:W (Nat×Nat)) (a b:Nat) :
  l8 xs (a&&&b)=l8 xs a&&&l8 xs b:=by
 apply aw;intro j;simp only[F9,ar]
lemma Pl (xs:W (Nat×Nat)) (a b:Nat) :
  l8 xs (a|||b)=l8 xs a|||l8 xs b:=by
 apply aw;intro j;simp only[F9,au]
lemma Pe (xs:W (Nat×Nat)) (a b:Nat) :
  l8 xs (a^^^b)=l8 xs a^^^l8 xs b:=by
 apply aw;intro j;simp only[F9,ay]
lemma Ot (xs:W (Nat×Nat)):l8 xs 0=0:=by
 apply aw;intro j;simp[F9]
lemma Al (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k4 (e5 m) (g2 m) g k nu s ->
  k4 (e5 (l8 xs m)) (g2 (l8 xs m))
   (l8 xs g) k nu (s.image (l8 xs)):=by
 let f:=l8 xs;have fi:Function.Injective f:=Pd xs;have z0:f 0=0:=Ot xs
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
      . exact bh.mpr (inl (Pc xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Pl xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Pe xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def k9 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k4 (e5 M) (g2 M) (h9&&&M) k 1 (k9 M A)
def z9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z9 xs (am/2) else z9 xs (am/2)
def B (am:ℕ):W ℕ:=z9 a6 am
lemma Ow {M k:ℕ} (h:c9 M k):U M a6 k:=h
lemma Bb {M k:ℕ} (h:U M a6 k):c9 M k:=h
lemma Rz {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):k9 M A ⊆ k9 M A':=by
 intro x hx;simp only[k9,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Am {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (D0 hb (Rz h))
lemma Ol {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':U M A' k):U M A k :=
 Am (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma M1 (L:W ℕ):∀ (am a:ℕ),a ∈ z9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z9] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Nu (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k :=
 Am (fun a ha=>M1 a6 am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ k9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n2 (e5 M) (g2 M) (h9&&&M) 1 0 zs S
lemma P7 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Pk hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Pv (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[k9,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def H9 (M:ℕ) (d:W ℕ) (l:W E):ac:=d.all (fun r=>(l.map E.tt).contains (land r M))
def m1 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W E :=
 let e:=t9 M d (List.range i6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (E8 e f)
def x7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W E)
  (A:W ℕ):ac :=
 let g:=t9 M d (List.range i6)
 beq (land M b5) M &&
 beq d (land h9 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f4 e.length) &&
 beq j (k7 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K)) &&
 decide (f.map E.tt).Nodup &&
 f.all (D9 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map E.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def c8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t9 M d (List.range i6)
 beq (land M b5) M &&
 beq d (land h9 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f4 e.length) &&
 beq i (k7 K e) &&
 ble K 14 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
def n3 (M d f g:ℕ):ac :=
 let e:=t9 M d (List.range i6)
 beq (land M b5) M &&
 beq d (land h9 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b8 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f4 d.length) &&
 beq f (k7 K d) &&
 ble K 14 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (1+K))
lemma c0 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:n3 M d e i=true)
  (hl:b8 M g h K f=true) :
  c8 M d e i g h K f=true:=by
 unfold c8;unfold n3 at hb;unfold b8 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Pq (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W E)
  (A:W ℕ) :
  x7 M d g j h i K f e A =
   (c8 M d g j h i K f &&
   decide (e.map E.tt).Nodup &&
   e.all (D9 M (t9 M d (List.range i6)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Bs:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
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
lemma Pr:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Va (d e:W (ℕ×ℕ)) (w:ℕ):(E8 d e w).tt=w:=rfl
lemma Rs (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (E8 d e)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Va]
lemma Bw (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m1 M d e A).map E.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Rs _ _ _
lemma Rj {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D9 M d e (E8 d e y)=true:=by
 unfold D9 E8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Bu {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:E}
  (hw:w ∈ m1 M d e A) :
  ∃ x ∈ A,w=E8 (t9 M d (List.range i6)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[m1,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Bs _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R8 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:c8 M d f j g i K e=true) :
  x7 M d f j g i K e (m1 M d e A) A=true:=by
 rw[Pq,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Bw];exact Pr _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Bu hw;exact Rj (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m1 M d e A).map E.tt).contains (land x M))=true
   rw[Bw]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Bs _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Bu hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Sa ha hl
lemma Nz {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:U M A k2):U M A k1 :=
 fun hb=>h (G7 hb d (le_refl 1))
lemma Ov {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Nn {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (D0 (G7 (Aj (n7 d)) f (le_refl 1)) hS)
lemma Br {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W E}
  {A zu:W ℕ}
  (zr:x7 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>H9 M zu l&&x3 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n2 (e5 M) (g2 M) d 1 0 zs (l.map E.tt).toFinset) :
  V M A K zu:=by
 unfold x7 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r8,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=t9 M d (List.range i6)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=S2 M d (List.range i6)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=h9&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map E.tt).Nodup:=by
  have ql:(l.map E.tt).Sublist (z.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d0 M i e w:=fun w hw =>
  M6 (zj w (ca.mp hw).1)
 have zq:(l.map E.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[k9,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':n2 (e5 M) (g2 M) d 1 0 zs (l.map E.tt).toFinset:=zq ▸ qe;have htr':=n7 hpor'
 have zt:l.length<=K+1:=by
  have:=o3 htr';rw[bR za,cb] at this;omega
 have qp:=K8 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H3 j (by omega)
 have zb:=l6 e.length (k7 K e) (g1 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q8 (fun M'=>k9 M' A) e K 1 (o - g1 l) l:=by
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
 have qo:(o - g1 l)&&&m=m:=by
  rw[qa];exact C7 (avM_fn:=fun M'=>k9 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=C5 v j htr';rw[hl,z7] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=df.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,R1,H2,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:x3 zv m o K l=true:=by
  unfold x3;simp only[xj,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact C5 v j htr'
    . simp only[ai];exact B2 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact Q4 v za j htr' t h
    . rfl
 have zw:H9 M zu l=true:=by
  simp only[H9,bt,i0,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>H9 M zu l&&x3 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
lemma Of {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W E}
  {A:W ℕ}
  (zt:x7 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:x3 zn o j K f=true ->
   !j5 M d ze zn o K true 0 (sub j (g1 f)) f=true) :
  V M A K A:=by
 unfold x7 at zt
 simp only[ah,cj,beq_eq,ble_eq,i0,r8,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=t9 M d (List.range i6)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=S2 M d (List.range i6)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=h9&&&p.1:=by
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
 have m:∀ w ∈ f,d0 M s e w:=fun w hw=>M6 (zm w hw)
 have qg:(f.map E.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[k9,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':n2 (e5 M) (g2 M) d 1 0 zs (f.map E.tt).toFinset:=qg ▸ qa;have htr':=n7 hpor'
 have zu:f.length<=K+1:=by
  have:=o3 htr';rw[bR g,cb] at this;omega
 have qj:=K8 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=H3 m (by omega)
 have zc:=l6 e.length (k7 K e) (g1 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q8 (fun M'=>k9 M' A) e K 1 (j - g1 f) f:=by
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
 have qi:(j - g1 f)&&&o=o:=by
  rw[zj];exact C7 (avM_fn:=fun M'=>k9 M' A) v g m zi htr' z
 have xd:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=C5 r m htr';rw[hl,z7] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i6,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i6
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have qf:M.testBit b=false:=df.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,xb,xa⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,R1,H2,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,xb,xa⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xc:x3 zn o j K f=true:=by
  unfold x3;simp only[xd,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact C5 r m htr'
    . simp only[ai];exact B2 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact Q4 r g m htr' z h
    . rfl
 have h1:=Bd (avM_fn:=fun M'=>k9 M' A) qo qn r v K true 0
  (j - g1 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xc;change !j5 M d ze zn o K true 0 (j - g1 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Ny {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c8 M d f j g h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g1 (m1 M d e A)),m1 M d e A⟩]:W i8).all
   (fun s=>!j5 M d f j g K true s.ls s.pz s.ws)=true) :
  V M A K A :=
 Of (R8 k) hL (fun _=>by simpa using i)
lemma Oh {K m:ℕ}
  (d:a6.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true)
  (h:V b5 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n2 (e5 b5) (g2 b5) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b5=x/\x≠0/\x≠b5:=by
  have hp:=bt.mp d x (M1 a6 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:h9&&&b5=h9:=Bg.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma c4 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Ol h h'
lemma b3 (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k:=Nu am h
lemma oQ {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:U M A k2):U M A k1:=Nz d h
lemma d6 {M k:ℕ} (h:c9 M k):U M a6 k:=h
lemma e6 {M k:ℕ} (h:U M a6 k):c9 M k:=h
lemma d5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=Pv w hA h1 h2
lemma d4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:V M A K req'):V M A K d:=Ov e h
lemma w5 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=Nn d h
lemma l5 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=P7 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def N8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ag {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ N8 M A<->x ∈ k9 M A:=by
 simp only[N8,k9,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (l8 xs M) M'&&beq (l8 xs (land h9 M)) (land h9 M')&&(N8 M A).all (fun x=>(N8 M' A').contains (l8 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:U M' A' k):U M A k:=by
 unfold X at d;simp only[ah,beq_eq,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Al xs M (h9&&&M) k 1 (k9 M A) hb;rw[hM,hT] at hb';apply h;apply D0 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ag.mp (e x (Ag.mpr hx))
lemma R5:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z9
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (M1 xs (m/2) x e),R5 xs (m/2) d.2⟩
  . exact R5 xs (m/2) d.2
def f7 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b5) M_sub&&!beq (land h9 M_sub) 0&&!beq (land h9 M_sub) M_sub&&ble K ((A.filter (fun u=>g0 M_sub u)).length+K_sub)
lemma g3 {M_sub K_sub K m:ℕ}
  (p:a6.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true)
  (z1:a6.Nodup)
  (d:f7 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  V b5 (B m) K (B m):=by
 unfold f7 at d;simp only[ah,cj,beq_eq,ble_eq,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:h9&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:h9&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:h9&&&b5=h9:=Bg.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b5=x/\x≠0/\x≠b5:=by
  have hp:=bt.mp p x (M1 a6 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[k9,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n7 k
 have g:∀ t ∈ (B m).toFinset,j6 M_sub (k9 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ah j z0 z zs 1 (B m).toFinset (k9 M_sub (B m)) y g;have q:(B m).Nodup:=R5 a6 m z1
 have f:((B m).toFinset.filter (fun w=>g0 M_sub w=true)) =
   ((B m).filter (fun w=>g0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g0 M_sub w=true)).card =
   ((B m).filter (fun w=>g0 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (G7 z2 e (le_refl 1))
def D2 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W E->W ℕ->ℕ->ℕ->ℕ->W E->W i8
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W i8) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W i8) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (k8 e l) (beq len K))
       (beq (b7 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W i8) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W i8)
       (Bool.rec (motive:=fun _=>W i8) []
        (D2 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W i8) []
       (J9 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W i8) []
         (J9 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W i8) []
           (D2 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def p4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W E):W i8:=D2 h e K g M d (E1 true d) 0 f 0 []
lemma Rh (l1 l2:W E):g1 (l1++l2)=g1 l1+g1 l2:=by
 induction l1 with
 | nil=>simp[g1]
 | cons w ws ih=>change w.c+g1 (ws++l2)=(w.c+g1 ws)+g1 l2;omega
lemma Rx {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d0 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t5,t4];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma P9 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W E} (g:∀ w ∈ ws,d0 M e f w) (r:ℕ) (hr:e.length<=r) :
  (b7 d ws).testBit r=false:=by
 rw[l7];simp only[List.any_eq_false];intro w hw;have h1:=Rx (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Ak {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W E} (g:∀ w ∈ ws,d0 M d f w) (h:b7 false ws=2^d.length - 1) :
  b7 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l7,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l7,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[P9 g r i,ax];simp[hr]
lemma Ae {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d0 M d e w) (g:∀ w ∈ ws,d0 M d e w)
  (f:b7 true (l1++l2)=2^d.length - 1) :
  lor (b7 true l1) (b7 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((b7 true l1)|||(b7 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l7,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b7 true ws).testBit r=true:=by
      rw[l7,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[P9 h r j,P9 g r j,ax];simp[hr]
lemma Op {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W E} (m:∀ w ∈ p,d0 M l d w) (o:∀ w ∈ q,d0 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k7 K d - g1 (p++q))&&&f4 d.length=f4 d.length) :
  (k7 K d - g1 p)&&&f4 d.length=f4 d.length:=by
 have u:=K8 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d0 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H3 n (by omega);have j:=H3 m (by simp at t;omega)
 have i:=l6 d.length (k7 K d) (g1 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l6 d.length (k7 K d) (g1 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g9 p f<=g9 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g9]
  | cons w ws ih=>simp only[ci,g9];exact Nat.add_le_add_left ih _
 omega
lemma Af {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W E),
   l2.Sublist ws ->
   ((d.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d0 M e lanes w) ->
   H9 M zb (d.reverse++l2)=true ->
   x3 (2^e.length - 1) (f4 lanes.length) (k7 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k7 K lanes - g1 (d.reverse++l2),d.reverse++l2⟩:i8) ∈
    D2 (2^e.length - 1) (f4 lanes.length) K zb M ws (E1 true ws)
     d.length (k7 K lanes - g1 d.reverse) (b7 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x3 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:b7 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ak o hnc
  unfold D2
  have zi:(!d.isEmpty&&beq (b7 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (k8 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (b7 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g5]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k7 K lanes - g1 d.reverse,d.reverse⟩:i8) ∈
   Bool.rec (motive:=fun _=>W i8) [] [⟨0,k7 K lanes - g1 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (k8 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (b7 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d0 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d0 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d0 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d0 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x3 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:b7 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ak zm hnc
  rw[Rf true (w::ws)];unfold D2;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map E.tt hsub').subset za)
   have k:lor (b7 true d.reverse) (b7 true ws)=2^e.length - 1 :=
    Ae hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map E.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map E.tt)
   have hwf':∀ x ∈ d.reverse++ws,d0 M e lanes x:=fun x hx=>by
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
   have zd:g1 (w::d).reverse=g1 d.reverse+w.c:=by
    rw[be,Rh];change g1 d.reverse+(w.c+0)=_;omega
   have zf:sub (k7 K lanes - g1 d.reverse) w.c =
     k7 K lanes - g1 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d0 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d0 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k7 K lanes - g1 (w::d).reverse)&&&f4 lanes.length =
     f4 lanes.length:=by
    apply Op zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (b7 true d.reverse) w.s1=b7 true (w::d).reverse:=by
    rw[be,z3];change (b7 true d.reverse)|||w.s1=(b7 true d.reverse)|||(w.s1|||0);simp
   have k:lor (b7 true (w::d).reverse) (b7 true ws)=2^e.length - 1:=by
    apply Ae hsub' m j;rw[n];exact l
   simp only[s,g5,↓reduceIte,U9,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map E.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d0 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Pm {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W E}
  {A zr:W ℕ}
  (zc:x7 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(p4 zf k g K zr M m).all
   (fun s=>!j5 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  V M A K zr:=by
 have zz:=zc;unfold x7 at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,r8,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=t9 M e (List.range i6)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=S2 M e (List.range i6)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k4 (e5 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (k9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=h9&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d0 M z0 d w:=fun w hw=>M6 (zd w hw);apply Br zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g1 l,l⟩:i8) ∈ p4 zf k g K zr M m:=by
  unfold p4;rw[zi,r,t]
  have h1:=Af qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g1,b7] using h1
 have zg:∀ w ∈ l,d0 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map E.tt).Nodup:=n.sublist (j.map E.tt);have htr':=n7 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o3 htr';rw[bR zj,cb] at this;omega
 have qa:=K8 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H3 zg (by omega)
 have y:=l6 d.length (k7 K d) (g1 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q8 (fun M'=>k9 M' A) d K 1 (g - g1 l) l:=by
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
 have h1:=Bd (avM_fn:=fun M'=>k9 M' A) qg qf zn o K true 0
  (g - g1 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g1 l,l⟩ ze;change !j5 M e z1 zf k K true 0 (g - g1 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:c8 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(p4 j f h K k M (m1 M d e A)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K k :=
 Pm (R8 l) hL i
lemma c7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c8 M d g j f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(p4 j f h K [] M (m1 M d e A)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K :=
 P7 (c5 k hL i)
lemma r5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:c8 M d g j f h K e=true)
  (hL:∀ p ∈ e,c9 p.1 (p.2 - 1))
  (i:(p4 j f h K [] M (m1 M d e a6)).all
   (fun s=>!j5 M d g j f K true s.ls s.pz s.ws)=true) :
  c9 M K :=
 Bb (c7 k (fun p hp=>Ow (hL p hp)) i)
lemma Nt {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W E}
  (hI:g=m1 M d e A)
  (l:c8 M d f k h i K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (j:([⟨0,sub i (g1 g),g⟩]:W i8).all
   (fun s=>!j5 M d f k h K true s.ls s.pz s.ws)=true) :
  V M A K A:=by
 subst hI;exact Ny l hL j
lemma Ou {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W E}
  (hI:j=m1 M d e A)
  (m:c8 M d g k f h K e=true)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(p4 k f h K l M j).all
   (fun s=>!j5 M d g k f K true s.ls s.pz s.ws)=true) :
  V M A K l:=by
 subst hI;exact c5 m hL i
abbrev E0 (cell target ngoal m60 guard k:ℕ) (s:i8):ac :=
 !j5 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev B7 (cell target ngoal m60 guard k:ℕ) (q:ac×i8):ac :=
 !j5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (p4 M60 GD BI K req M (m1 M T L A)).all (E0 M T NG M60 GD K)
lemma Qq {K u t:ℕ} {masks:W ℕ}
  (z1:c8 b5 h9 t u 0 0 K []=true)
  (v:a6.all (fun x=>(land x b5==x)&&(x != 0)&&(x != b5))=true)
  (z0:(p4 u 0 0 K [] b5 (m1 b5 h9 [] a6)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=true)
  (every:∀ m ∈ masks,V b5 (B m) K (B m)) :
  c9 b5 K:=by
 have d:=R8 (A:=a6) z1;have z:=d;unfold x7 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,r8,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t9 b5 h9 (List.range i6)
 have k:∀ w ∈ m1 b5 h9 [] a6,d0 b5 r [] w :=
  fun w hw=>M6 (g w hw)
 apply Bb;apply P7;apply Br z a3;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m1 b5 h9 [] a6):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g1 l,l⟩:i8) ∈
   p4 u 0 0 K [] b5 (m1 b5 h9 [] a6):=by
  unfold p4
  have h1:=Af (lanes:=[]) z2 (fun _ h=>by cases h)
   (m1 b5 h9 [] a6) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f4,k7] using y)
  rw[q];simpa[g1,b7,f4,k7] using h1
 have h:=bt.mp z0 ⟨0,0 - g1 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Oh v (every m hm) zs hz hp
abbrev dg:=[(51266908207,12)]
abbrev dh:=[(801042479,11)]
abbrev di:=[(50164064302,10)]
abbrev dj:=[(46903767083,10)]
abbrev dk:=[(46903767040,10)]
abbrev dl:=[(42540466215,10)]
abbrev dm:=[(46903767040,9)]
abbrev dn:=[(766955565,10)]
abbrev dp:=[(664694823,10)]
abbrev dq:=B 4094
abbrev dr:=B 4079
abbrev ds:=B 4091
abbrev dt:=B 3070
abbrev du:=B 3071
abbrev dv:=B 3583
abbrev dw:=B 4087
abbrev dx:=B 4093
abbrev dy:=B 4063
abbrev dz:=B 4031
abbrev ea:=B 3967
abbrev eb:=B 3069
abbrev ec:=B 3581
abbrev ed:=B 3839
abbrev ee:=B 3579
abbrev ef:=B 2047
abbrev eg:=B 3959
abbrev eh:=B 3567
abbrev ei:=B 3551
abbrev ej:=B 3575
abbrev ek:=B 3838
abbrev el:=B 3063
abbrev em:=B 3963
abbrev en:=B 3835
abbrev eo:=B 3582
abbrev ep:=B 3999
abbrev er:=B 4030
abbrev es:=B 3935
abbrev et:=B 3831
abbrev eu:=B 4023
abbrev ev:=B 3966
abbrev ew:=B 3067
abbrev ex:=B 4027
abbrev ey:=B 3951
abbrev ez:=B 2046
abbrev fa:=B 3055
abbrev fb:=B 2043
abbrev fc:=B 3807
abbrev fd:=B 2031
abbrev fe:=B 4029
abbrev ff:=B 3965
abbrev fg:=B 3837
abbrev fh:=B 3039
abbrev fj:=B 2045
abbrev fk:=B 4015
abbrev fl:=B 3823
abbrev fm:=B 2039
abbrev fo:=B 2015
abbrev fp:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fq:=34905131040
abbrev fr:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fs:=51266908207
abbrev ft:=67645734912
abbrev fu:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fv:=8726282760
abbrev fw:=2181570690
abbrev fx:=17452565520
abbrev fy:=16515072
abbrev fz:=0x7ffffffffffffffffffffffff
abbrev ga:=4363141380
abbrev gb:=1056964608
abbrev gc:=0xffffffffffffffffffffffff
abbrev gf:=1090785345
abbrev gg:=64356331579
abbrev gh:=46903767040
abbrev gi:=43178917931
abbrev gj:=68719472703
abbrev gk:=0xffffffffffffffff
abbrev gl:=0x7fffffffffffffff
abbrev gm:=258048
abbrev gn:=0x21084210842108421084210
abbrev gp:=0x2001c11822432842c55064c748854958a5cb38c51269881e
abbrev gq:=16361779215
abbrev gr:=0x8408c17827c38048857c68878488c978a80b8cc80d7ce88f8507918927938d48157d68576d87596da75b75c81e85f8a08a18e2
abbrev gu:=8087990276
abbrev gv:=0x5405c14824c35045854c65875485c948a50b5cc50d4ce58f5504915925935d45d56d87596da75b75c85e8df8608e18e2
abbrev gw:=801042479
abbrev gx:=664694823
abbrev gy:=0xfffffffffffffffffffffffff
abbrev gz:=0x7ffffffff
abbrev ia:=51254587439
abbrev ib:=0x42108421084210842108421084210
abbrev ic:=25540554772
abbrev ie:=0x1084210
abbrev ig:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ii:=596520960
abbrev ij:=1039650877
abbrev ik:=0x8408c17828037c48858068878487898ca7cb78c7cd80e84f8908d18528d37948157d68976d87596da75c81e89f8608e2
abbrev il:=43111809067
abbrev im:=11998638080
abbrev io:=119275527
abbrev ip:=46903590912
abbrev iq:=937393655
abbrev ir:=766955565
abbrev it:=117440519
abbrev iu:=0x5408412423c46c55868872883c940a70b50c80d40e6915d28d37146d56967578d87d989a85b81c7dd7de8a0
abbrev iv:=64356331520
abbrev iw:=50164064302
abbrev ix:=46903590955
abbrev iy:=0x2108421084210
abbrev iz:=698781696
abbrev ja:=46903767083
abbrev jb:=46892494891
abbrev jc:=391905303
abbrev jd:=0x5405c15024834c45854865875085495ca4cb54c4cd50e48f5905d15d35d66d875975c85e8df8e2
abbrev je:=119304199
abbrev jf:=51266911215
abbrev jg:=43111809024
abbrev jh:=38177341440
abbrev ji:=3791958016
abbrev jj:=0x21084210
abbrev jk:=49073541165
abbrev jl:=45801971754
abbrev jm:=21244522512
abbrev jn:=0x6014821833047856c75483ca84b70d58e8916938177dd
abbrev jo:=64340865083
abbrev jp:=42540466215
abbrev jq:=187432960
abbrev jr:=117469191
abbrev js:=0x78c7cd80e84f8908d1
abbrev jt:=1005563963
abbrev ju:=494260253
abbrev jv:=51266715695
abbrev jw:=596520995
abbrev jx:=391906775
abbrev jy:=0x1fffffffffffffffffffff0000000000000000000000001ffff0000
abbrev jz:=44711280640
abbrev kc:=971476992
abbrev kd:=855846963
abbrev ke:=0xfffffffffffffff
abbrev kf:=0xfffff
abbrev kg:=0x842108421084210
abbrev kh:=0x84210
abbrev kk:=5058579
abbrev kl:=323747859
abbrev km:=0xffffffffffffff
abbrev kn:=0x2002812421832c41c53864073c830944a34b50c58d54e48f5d04d18128938547958d67d76987196da75c85e8df8608e2
abbrev ko:=0xc06c13c224354484524660730848a78b6cc64d64e60f4d07d16126936546d56568178587597da79b81c8dd81f8e2
abbrev kp:=647651328
abbrev kq:=587345955
abbrev kr:=187478016
abbrev ks:=64340623419
abbrev kt:=43178921963
abbrev ku:=38177341475
abbrev kv:=28998217755
abbrev kx:=0x8408c18027837c48857868878088498ca7cb84c7cd80e78f8908d17928d38148557d68976d875975c85e89f8e2
abbrev ky:=0x5405c14824c35845054c65075485c958a48b5cc48d4ce50f5905515125535d45d56d87596da75b85e8df8608e1
abbrev kz:=16912
abbrev la:=0x8406c13c224454578660730884978a48b7cc64d64e6cf6104d18126936546d57d66578d875981c89e81f8e0
abbrev lc:=0x6013021834847856066473486494ca7cb48c70d40e4cf59089169359471581779875989a7db81c8dd8a08e1
abbrev ld:=0x5406c13c22448454c66473486c964a7cb58c70d40e6cf65089161359461679779875989a85b7dc8dd89f8e0
abbrev lf:=1863687
abbrev lg:=255590415
abbrev lh:=229244971
abbrev li:=0x108421084210
abbrev lj:=16361717775
abbrev lk:=0x421084210
abbrev ll:=238551040
abbrev lm:=220725259
abbrev ln:=6656025
abbrev lp:=0x6c08410c22433c454568680724838a50b64c7cd84e80f7d04d17528d35548d67996da79c89f
abbrev lq:=46892494848
abbrev lr:=44711448617
abbrev lu:=43167907883
abbrev lv:=1022607360
abbrev lw:=0xffffffff
abbrev lx:=0x7927d38148558968d7
abbrev ly:=0x4c05814825435045c51c628728834c40d40e7d28937948558168d781879989a85b7dc8dd
abbrev lz:=973316154
abbrev ma:=844460052
abbrev mb:=571797508
abbrev md:=102236166
abbrev me:=92930083
abbrev mf:=0x5405c15024835844c54864c750854958a5cb54c5cd50e48f5904d16d875985e8df
abbrev mg:=822284337
abbrev mh:=637689894
abbrev mi:=620908581
abbrev mj:=528347167
abbrev ml:=45801971712
abbrev mm:=43620925440
abbrev mo:=43100799019
abbrev mq:=307494932
abbrev mr:=228720681
abbrev ms:=16357847055
abbrev mt:=119275975
abbrev mu:=100687878
abbrev mv:=100663686
abbrev mw:=0xfffffffff
abbrev mx:=0x8402413c25446c57c63484ca64b80c5106917927d38148557966178d88dc89e
abbrev my:=0x6014821837843056c754884a3cb78c70d58e84f8908916938168177dc7dd8e2
abbrev mz:=0x1411431442c72c92ca48c5cd50e4cf5505915935d575975b75c8df8e18e2
abbrev nd:=0xc01411442462c72ca54c5cd50e48f4d05915935d66d875975c85e8df8e2
abbrev nf:=971477049
abbrev ng:=937390135
abbrev nh:=889412981
abbrev ni:=698613760
abbrev nj:=460173339
abbrev nl:=3791912960
abbrev nm:=0x3ffff
abbrev nn:=84410371
abbrev np:=44711448576
abbrev nq:=34865156
abbrev nr:=16110120975
abbrev nt:=11814088704
abbrev nv:=0x5404c14825035845c55064c754848958a5cb3cc3ce6d86da85e860
abbrev nx:=889409589
abbrev ny:=783998976
abbrev nz:=749912064
abbrev oa:=738377772
abbrev ob:=630456357
abbrev oc:=571764740
abbrev od:=570699776
abbrev oe:=255651855
abbrev og:=8810659851
abbrev oh:=8086679556
abbrev oi:=7635468295
abbrev oj:=7551119364
abbrev ol:=0x5004c14825435845c54864c750854958a5cb38c51269881e
abbrev oo:=55616471091
abbrev oq:=49073356845
abbrev os:=43100667947
abbrev ot:=41439723558
abbrev ou:=35987128353
abbrev ov:=3408717
abbrev ow:=29444124699
abbrev ox:=27917393946
abbrev oy:=26843648025
abbrev oz:=11995754496
abbrev oS:=0x6c08412423c454568680738a50b70c88d5917528d3799
abbrev oT:=869216307
abbrev oU:=839065650
abbrev oV:=647653760
abbrev oW:=436314138
abbrev oX:=0x7fffffffffffff
abbrev oY:=0x42108421084210
abbrev oZ:=92933603
abbrev pa:=51254394927
abbrev pb:=45812981760
abbrev pc:=43178920939
abbrev pd:=38168166435
abbrev pe:=27924209664
abbrev pf:=21244522496
abbrev pg:=15267323918
abbrev ph:=0x7fffffffffffffffffffffffffffffffffff
abbrev pk:=0x78c7cd80e84f8908d17927d38148558968d7
abbrev pl:=0x4804c15025435845c54864c750854958a5cb
abbrev pm:=810930196
abbrev pn:=766771245
abbrev po:=749731840
abbrev pp:=671252520
abbrev pt:=587345920
abbrev pu:=553783329
abbrev pv:=3461133
abbrev pw:=234938382
abbrev px:=234881038
abbrev py:=161611776
abbrev pA:=0xfffffffffffffffffffffffffffffffffff
abbrev pB:=0xc00c22462483cc3ce5525546d86da85e860
abbrev pC:=84411843
abbrev pD:=83886083
abbrev pE:=51118083
abbrev pF:=33583108
abbrev pG:=25821219
abbrev pH:=25821184
abbrev pI:=16908323
abbrev pJ:=0x8421084210
abbrev pK:=0x6318c6312956b6a5ed6956b2aca75
abbrev pL:=0x401c634c6526136946d57167577de
abbrev pM:=988520448
abbrev pN:=903086133
abbrev pO:=251719695
abbrev pP:=203889
abbrev pQ:=0x4210040000400004000000008021
abbrev pR:=0x4200802100001000210040000000
abbrev pS:=0x4200002008001000010000000000
abbrev pT:=0x4010840000000084010842008420
abbrev pU:=0x4000040000400000000802000000
abbrev pV:=68702957631
abbrev pW:=67612434494
abbrev pX:=66521911357
abbrev pY:=63250345658
abbrev pZ:=63250341946
abbrev qa:=62159818752
abbrev qb:=57797509173
abbrev qc:=54539059200
abbrev qd:=50163875886
abbrev qe:=47982837760
abbrev qf:=46892318763
abbrev qg:=43178786859
abbrev qh:=43111677995
abbrev qi:=43111677952
abbrev qj:=43084021802
abbrev qk:=41449684992
abbrev ql:=29451202587
abbrev qm:=21240066064
abbrev qn:=21239955472
abbrev qo:=20166320144
abbrev qp:=16357785615
abbrev qq:=15270993920
abbrev qr:=11998638091
abbrev qs:=11998593035
abbrev qt:=0x210842008020084000040100401
abbrev qu:=0x210040000000000000000000001
abbrev qv:=0x10802000021084210002008000
abbrev qw:=8743550987
abbrev qx:=8087928836
abbrev qy:=6543138822
abbrev qz:=3791695872
abbrev qA:=3255087104
abbrev qB:=1073737791
abbrev qC:=1022607420
abbrev qD:=1006878780
abbrev qE:=0x800100420000200040100000
abbrev qF:=0x338c62d2b5296bdef7bdef7
abbrev qG:=0x2108400004010000008421
abbrev qH:=0x2108400000010000000000
abbrev qI:=0x2100000000000000000000
abbrev qJ:=0x2008421004200842108421
abbrev qK:=0x2000401000000040100020
abbrev qL:=0x2000021004200002008000
abbrev qM:=0x2000020000000002108421
abbrev qN:=973319866
abbrev qO:=971243577
abbrev qP:=872631552
abbrev qQ:=869216256
abbrev qR:=843427856
abbrev qS:=838938640
abbrev qT:=822287473
abbrev qU:=755159085
abbrev qV:=738197548
abbrev qW:=732868608
abbrev qX:=715825152
abbrev qY:=698781737
abbrev qZ:=654471207
abbrev ra:=596523200
abbrev rb:=553785441
abbrev rc:=538234884
abbrev rd:=537169920
abbrev re:=528220191
abbrev rf:=494143325
abbrev rg:=477216768
abbrev rh:=392000983
abbrev ri:=318844947
abbrev rj:=307621908
abbrev rk:=274059284
abbrev rl:=221564941
abbrev rm:=220200969
abbrev rn:=162136107
abbrev ro:=119275968
abbrev rp:=117469639
abbrev rq:=0x108400084210842108421
abbrev rr:=0x100020084210840000001
abbrev rt:=6657625
abbrev ru:=1864135
abbrev rv:=0x8020000000802100400
abbrev rx:=0x8000080000802008400
lemma f9:a6.all (fun x=>(Nat.land x b5==x)&&(x != 0)&&(x != b5))=true:=by decide +kernel
lemma g4:a6.Nodup:=by decide +kernel
abbrev Nk:List (ℕ×ℕ):=[]
abbrev Nl:List (ℕ×ℕ):=[]
abbrev Lr:=[(io,6)]
abbrev Ls:List (ℕ×ℕ):=[]
abbrev Lt:=[(lf,4)]
abbrev Lu:List (ℕ×ℕ):=[]
abbrev Lv:=[(ii,6)]
abbrev Ma:List (ℕ×ℕ):=[]
abbrev Mb:=[(it,4)]
abbrev Lw:=[(io,6),(lf,4),(jr,5)]
abbrev Lx:List (ℕ×ℕ):=[]
abbrev Ly:=[(it,5)]
abbrev Dj:=[(io,7)]
abbrev Id:=[(je,8)]
abbrev Co:List (ℕ×ℕ):=[]
abbrev Cz:=[(51130368,5)]
abbrev Iz:=[(io,6),(mi,6),(ii,7)]
abbrev Jg:=[(mh,7),(kp,7)]
abbrev Jh:=[(ob,6),(ii,6),(io,6),(mh,6),(mi,6),(kp,6),(jw,7),(je,7),(562434048,4)]
abbrev Lz:=[(px,5),(io,7)]
abbrev Mc:=[(kl,5),(ln,4)]
abbrev Md:=[(je,7),(pw,5),(kr,5),(lg,7)]
abbrev Me:=[(jw,7),(kl,5),(ii,6),(mg,5),(oU,4),(kk,4)]
abbrev Mf:=[(kr,5),(nt,4),(oz,4)]
abbrev Mg:=[(jr,5)]
abbrev Cj:=[(pE,4)]
abbrev Ck:=[(kl,6)]
abbrev Hx:=[(kc,8)]
abbrev Dr:List (ℕ×ℕ):=[]
abbrev Dt:=[(ri,5),(mg,6),(oU,5)]
abbrev Iv:=[(kd,8)]
abbrev Iw:=[(ln,4),(kl,5),(nj,7),(nf,8),(oT,8),(lz,7),(pM,7),(qO,6)]
abbrev Mh:=[(mt,7),(jc,7)]
abbrev Mi:=[(rg,4),(ln,4),(rl,5)]
abbrev Mj:=[(pw,5),(jr,5)]
abbrev Mk:=[(jr,5),(pg,7),(pO,6)]
abbrev Ia:=[(im,8)]
abbrev Ib:=[(kr,5),(pw,5),(oe,8),(je,7),(im,7),(pg,7),(qq,7),(nr,7),(ms,8),(pv,4)]
abbrev Ml:=[(pu,4)]
abbrev Mm:=[(pd,6)]
abbrev Mn:=[(119275520,4)]
abbrev Mo:=[(kq,6),(596377635,5)]
abbrev Iq:=[(ku,8)]
abbrev Ir:=[(ip,7),(ku,7)]
abbrev Mp:=[(kr,5),(iz,6),(mm,5),(ip,8)]
abbrev Df:=[(704815146,6)]
abbrev Im:=[(pp,5),(qs,6),(ix,8),(gh,9),(jl,8)]
abbrev In:=[(pp,5),(qs,6),(ix,8),(gh,9)]
abbrev Ch:=[(lr,8),(iz,7)]
abbrev Ci:=[(jo,10),(jt,10)]
abbrev Cl:=[(jc,8)]
abbrev Cm:=[(jb,9)]
abbrev Cn:=[(it,5)]
abbrev Cp:=[(mg,6),(pt,5)]
abbrev Cq:=[(im,8)]
abbrev Cr:=[(qr,9)]
abbrev Cs:List (ℕ×ℕ):=[]
abbrev Ct:=[(553785408,5)]
abbrev Cu:=[(iz,6),(ii,6),(im,7),(kr,5),(43631411200,6),(lq,7)]
abbrev Cv:=dm
abbrev Cw:=dj
abbrev Cx:=[(jw,8)]
abbrev Ep:=[(jz,5),(jq,5),(ni,5)]
abbrev Io:=[(ip,9)]
abbrev Db:=[(jz,5),(jq,5),(jh,7)]
abbrev Eh:List (ℕ×ℕ):=[]
abbrev Ip:=[(jq,5),(ip,8),(ii,7),(iz,7),(35995779072,5),(35987263488,5),(lq,8)]
abbrev Ii:=[(ii,6),(jq,5),(jb,8),(ml,5),(gh,10)]
abbrev Ij:=[(ii,6),(jq,5),(jb,8),(ml,5)]
abbrev Cy:=dj
abbrev Da:=[(ii,7)]
abbrev Dc:=[(qQ,8),(ku,8)]
abbrev Ie:=[(jh,6),(ml,5),(jz,5),(lq,7),(ip,8)]
abbrev Ja:=[(jh,6),(ml,5),(jz,5),(lq,7),(jh,7)]
abbrev Jb:=[(jh,6),(ml,5),(jz,5),(lq,7)]
abbrev Dd:=dm
abbrev De:=dj
abbrev Dg:=[(mu,5),(ot,6),(oa,6),(jl,8)]
abbrev Dh:=dm
abbrev Hw:=[(jl,8)]
abbrev It:=dj
abbrev Iu:=[(jh,6),(nf,8),(lr,7)]
abbrev Di:=[(ob,6),(iz,6),(oa,6),(nz,6),(np,6),(47983017984,6),(jh,6),(ot,6),(mt,7),(jp,9),(gx,9),(41449687424,7),(gg,11),(qb,7),(kr,5),(pw,5),(ru,5),(ln,4)]
abbrev Dk:=[(lg,8),(jc,8)]
abbrev Dl:=[(1039401021,9),(lv,8),(nx,8),(kc,8)]
abbrev Dm:=[(kc,8),(lv,8),(pN,7),(ju,7),(352407573,4)]
abbrev Dn:=[(pX,11)]
abbrev Do:=[(ij,11)]
abbrev Dp:=[(im,7),(kl,5),(nj,7),(ln,4),(kv,7),(ow,7),(oW,4)]
abbrev Ik:=[(ln,4),(jc,7),(oe,8),(oW,4),(443129856,4),(nj,7),(ju,7)]
abbrev Il:=[(jc,7),(oe,8)]
abbrev Ic:=[(lv,8)]
abbrev Ds:=[(939753528,6),(ln,5),(834928689,6)]
abbrev Ix:=[(nf,9)]
abbrev Iy:=[(ju,7),(qO,6),(mg,5),(ln,4),(nx,7),(pN,7),(kc,7),(qD,7)]
abbrev Hu:=[(jc,7),(gx,9),(nx,7),(kk,4),(oT,8),(kd,7)]
abbrev Hv:=[(jc,7),(gx,9),(nx,7),(kk,4),(oT,8)]
abbrev Ht:=[(kc,8)]
abbrev Is:=dk
abbrev Je:=[(pM,7),(pe,4),(qa,7),(im,7)]
abbrev Dz:=[(qD,7),(lv,7),(954433592,6)]
abbrev Jf:=[(pM,7),(426086400,4),(pe,4),(jh,6),(qa,7),(kc,7),(63265546240,8),(qc,4),(61069295616,5),(62174760960,8),(27263078400,4)]
abbrev Dq:=[(jt,10),(jo,10),(lz,7),(kv,7),(ql,9),(mj,9),(ij,10),(ng,10),(ln,4),(oy,4),(iv,10),(pW,10)]
abbrev Du:=[(oo,8)]
abbrev Dv:=[(ln,5),(ox,5),(20406075411,5)]
abbrev Dw:=[(20719861779,5),(oy,5),(ri,5),(62159818809,9),(ks,9),(kd,8),(lz,8),(ow,8),(oW,5)]
abbrev Dx:=[(jo,11)]
abbrev Dy:=[(ij,11)]
abbrev Ea:=[(kv,7),(mj,9),(jt,10),(jc,7),(jo,10),(pN,7),(lz,7),(ij,10),(kp,6),(ot,6),(kl,5),(oT,8),(qk,6),(oo,7),(31625170973,7),(iv,10),(pW,10),(qc,4),(ln,4),(oU,4),(kk,4),(pe,4),(rg,4)]
abbrev Eb:=[(oa,7),(iz,7),(mi,7),(nz,7),(pn,8)]
abbrev Ec:=dn
abbrev Ed:=dh
abbrev Ee:List (ℕ×ℕ):=[]
abbrev Ef:=[(ip,8),(kr,6),(iz,7),(pb,8),(jq,5)]
abbrev Eg:=di
abbrev Ei:=[(po,5),(ll,5),(102260736,5),(647495680,5),(kp,7)]
abbrev Ej:=[(qZ,9)]
abbrev Ek:=dl
abbrev El:List (ℕ×ℕ):=[]
abbrev Em:=[(jz,5),(29444014107,7)]
abbrev En:=[(jz,5),(mm,5),(lz,8),(np,7),(ks,9)]
abbrev Eo:=[(gq,11)]
abbrev Eq:=[(ip,9)]
abbrev Er:=[(ix,10)]
abbrev Es:=[(qV,5),(mi,6)]
abbrev Et:=[(mi,6),(ob,6),(qV,5),(qY,7),(qU,7)]
abbrev Eu:=[(mm,5),(pp,5),(ox,5)]
abbrev Ev:=[(ms,9)]
abbrev Ew:=[(pd,6),(kq,6),(lr,7),(jl,8)]
abbrev Ex:=[(lj,9)]
abbrev Ey:=[(io,7)]
abbrev Ez:=[(jr,6)]
abbrev Fa:=[(jl,8),(jw,8),(ku,8),(jk,9),(gq,10)]
abbrev Fb:=dg
abbrev Fc:=[(lr,8),(jl,8),(pd,6),(kq,6),(pu,5)]
abbrev Fd:=[(nh,10)]
abbrev Fe:List (ℕ×ℕ):=[]
abbrev Ff:List (ℕ×ℕ):=[]
abbrev Fg:=[(352408917,7),(pP,5),(352322901,5),(822086769,5),(822287424,6),(872418612,6),(qP,6),(qT,8),(352408896,5)]
abbrev Fh:=[(jx,10)]
abbrev Fi:=[(rh,11)]
abbrev Fj:=[(oV,9)]
abbrev Fk:=[(jx,10)]
abbrev Fl:=[(ra,9)]
abbrev Fm:=[(qP,6),(qT,8),(369100182,6),(374867328,6),(323749075,8),(oV,8)]
abbrev Fn:=dh
abbrev Fo:=[(gq,11)]
abbrev Fp:=[(ii,7),(nt,4),(np,6),(iz,6),(im,7),(pt,5)]
abbrev Fq:=di
abbrev Fr:=[(ia,11)]
abbrev Fs:=[(kp,6),(mh,6),(ii,6),(je,8)]
abbrev Ft:=dp
abbrev Fu:=dh
abbrev Fv:=dk
abbrev Ih:=[(gx,9),(ir,9)]
abbrev Jc:=[(gx,9),(ni,5),(ll,5)]
abbrev Jd:=[(nz,6),(oe,8),(qY,7),(oa,6),(gx,9),(pn,7)]
abbrev Fw:=[(qq,7),(pg,7),(je,7),(jb,8),(nr,7),(kp,6),(gq,10),(gx,9),(gh,9),(iw,9),(gw,10),(pv,4)]
abbrev Fx:=dg
abbrev Fy:=dh
abbrev Fz:=dk
abbrev Ga:=[(ny,9)]
abbrev Gb:=[(mu,5)]
abbrev Gc:List (ℕ×ℕ):=[]
abbrev Gd:=[(im,8),(ii,6),(jh,6),(pb,8),(jq,5),(45812809728,5),(qX,6),(3272355840,6),(nt,5)]
abbrev Ge:=dk
abbrev Gf:=[(ja,11)]
abbrev Gg:=[(qW,9)]
abbrev Gh:List (ℕ×ℕ):=[]
abbrev Gi:=[(qX,6),(kp,6),(pb,8),(jq,5),(gx,9),(jp,9),(gh,9),(po,5),(ni,5),(ll,5),(nr,7)]
abbrev Gj:=dg
abbrev Gk:=[(jk,10)]
abbrev Gl:=[(lj,10)]
abbrev Gm:=[(lf,4),(je,7),(mi,6),(kp,7),(mh,7)]
abbrev Gn:=dl
abbrev Go:=[(jv,11)]
abbrev Gp:=dl
abbrev Gq:=[(ni,5),(ob,6)]
abbrev Gr:=[(jz,5),(oi,8),(jh,7),(jk,9),(ou,5)]
abbrev If:=[(lj,9)]
abbrev Ig:=[(jp,9)]
abbrev Gs:=[(jb,8),(gh,9),(jp,9),(jh,6),(ot,6),(ou,5),(qe,5),(iw,9),(lj,8),(jv,10)]
abbrev Gt:=dg
abbrev Gu:=dn
abbrev Gv:=[(ob,6),(lr,7),(iz,6),(ii,7),(ku,8),(jq,5)]
abbrev Gw:=dg
abbrev Gx:=[(ni,5),(681738240,5)]
abbrev Gy:=[(iz,8)]
abbrev Gz:=[(oi,9)]
abbrev Ha:=[(qk,6),(kp,6),(mh,6),(ix,8),(je,8),(jp,9),(jb,8),(jq,5),(ml,5),(px,5)]
abbrev Hb:=dg
abbrev Hc:=[(ny,9)]
abbrev Hd:=dp
abbrev He:=dp
abbrev Hy:=dn
abbrev Hz:=[(nz,6),(ob,6),(je,7),(rl,5),(kp,7),(ll,5),(mh,7)]
abbrev Hf:=dh
abbrev Hg:=[(ll,5),(jq,5),(221511693,5)]
abbrev Hh:=[(qe,5),(jz,5),(oq,8),(qd,8),(qp,8)]
abbrev Hi:=[(pa,10)]
abbrev Hj:=[(jk,10),(iw,10)]
abbrev Hk:=[(mm,5),(iz,6),(oz,5),(kr,6),(im,8),(704815104,5)]
abbrev Hl:=di
abbrev Hm:=di
abbrev Hn:=[(qp,8),(oq,7),(qd,8),(pp,5),(mm,5),(jk,9)]
abbrev Ho:=[(ia,11)]
abbrev Hp:List (ℕ×ℕ):=[]
abbrev Hq:=[(ov,5),(469763868,5),(477103872,5),(6555225,5)]
abbrev Hr:=[(939757112,8)]
abbrev Hs:=[(27917289114,5),(436209306,5),(63250108090,8),(qN,9),(45801974400,8),(61069299200,8),(61069069824,5)]
lemma a9:(((((((((((X (Y 0x1411431442c72c92ca44d44f4505d35d55d675975b75c8df8e18e2) ob io a6 a6)&&(X (Y gv) iz io a6 a6))&&((X (Y nd) oa io a6 a6)&&(X (Y jd) nz io a6 a6)))&&((X (Y gr) np io a6 a6)&&(X (Y kx) 47983017984 io a6 a6)))&&((X (Y js) jh ii a6 a6)&&(X (Y 0x2001c11822432842c53863473083c940a44b80c7cd78e84f8908d17927d38148558968d769881e) ot ii a6 a6)))&&(((((X (Y gp) mh ii a6 a6)&&(X (Y mz) mi io a6 a6))&&((X (Y 0x8020638c51269881e) kp ii a6 a6)&&(X (Y 0x6006011823034847856c63072483c954a84b70c48d54e40f5908916526137146556167d76986d981d81e81f8608a1) it pE a6 a6)))&&((X (Y 0x3404413023833c440544640734830938a3cb40c3cd44e4d25d35d45d55d665875975a75b75c7de8df8e08e18e2) 562434048 md a6 a6)&&(X (Y 0x6006816426c370474520738d51381f) it it dr dq)))&&((X (Y jn) je jc ea dr)&&(X (Y 0x6806016426c37047456466876086c970a74b38c38d6126536946d571675769869981e81f) 51130368 mu dr dq))))&&(((((X (Y 0x6803812038045056c63c784a54b64c7d04d17528d679c) ii ii dz dr)&&(X (Y 0x6003011824837846056c63c724854984a48b64c3ce4cf7d06517526537545d58d661769875b81c81e8608e1) mh ii ed dr))&&((X (Y 0x6003016021837844856c63c76c884a54b64c64e7d04d17527548d669881c81e) kp ii ed dr)&&(a6.all (fun a=>a==ga||ed.contains a))))&&(([gf,fw,ga].all (fun r=>(ga::[gf,fw]).contains r))&&(a6.all (fun a=>a==gf||dz.contains a))))&&(([gf,fw].all (fun r=>(gf::[fw]).contains r))&&(a6.all (fun a=>a==fw||ea.contains a)))))&&((((([fw].all (fun r=>(fw::[]).contains r))&&(X (Y js) jp gx a6 a6))&&((X (Y 0x6c06816426037047452462073cc38d55251385e81f) px it dr dq)&&(X (Y 0x8406c13c22445457c66473486c964a4cb80c68d6905117926138148557d67978d875981a85b8dc79d89e8df) lr lg ef dr)))&&((X (Y 0xc11022472883cd40e5535946d971a85f8a0) ln lf a6 a6)&&(X (Y 0x60148218330478548668750850938a80b70d58e58f8916d35548576da7dd860) kl jr a6 a6)))&&((X (Y 0x5406c12423c484550668738a80b58c70d8916137977dd) nj nj du ds)&&(X (Y 0xc02463cc5526d885e) pw jr a6 a6))))&&((((((((X (Y 0x6c06016426837047456866c760864970a74b3cc3cd3ce6526936d461571675785e85f860) kr jr a6 a6)&&(X (Y jn) lg mt a6 a6))&&((X (Y ld) nf oe a6 a6)&&(X (Y lc) mg jr a6 a6)))&&((X (Y 0x401411021431c62c72882c964c74d70e60f6906d17526d36946557166176d86d971a75b7de8df8a08e1) oU lf a6 a6)&&(X (Y 0x10210328828940e40f59459571a71b8a08a1) kk lf a6 a6)))&&((X (Y 0x4c05414825035845c55465074c848958a5cb34c3cd3ce7d28537948158968d77987d981a85b89c8dd7de85f860) nt lf a6 a6)&&(X (Y 0x1ca24724b2483503cd3d13ce7d68537928978d48156446c160070574268385c8197987dd89a8db8e28df823860) oz kk a6 a6)))&&(((((X (Y 0x30060118230348478538668738950a80b40c70d50e48f5908916d359585789875981a79b85c8dd85e8df8a1) lz im du ds)&&(X (Y 0x30060130248318478538668730850930a80b40c70d58f8915926d359485789875979a85b81c8dd81e8df8a0) pM im du ds))&&((X (Y 0x6014821833047856c75483ca84b70d58e8916126536546d57167d77987597da85b89c8dd8e0) qO rp du ds)&&(X (Y ky) kc jc el dt)))&&((X (Y pL) ri kk dt dt)&&(X (Y 0x1411421432c72c82c948c5cd4ce50f5905515535d475975a75b8df8e08e1) mg kl dt dt)))&&((X (Y 0x401411421431c62c72c82c964c74d60e68f7106d17526d36546157166976d869975a75b7de8df8e08e1) oU kk dt dt)&&(du.all (fun a=>a==63||dt.contains a)))))&&((((([63,fy].all (fun r=>(63::[fy]).contains r))&&(du.all (fun a=>a==fy||el.contains a)))&&(([fy].all (fun r=>(fy::[]).contains r))&&(X (Y jn) jc je a6 a6)))&&((X (Y 0x3806812022035048053c66c724854a84b40c70d54e50f59089159261379789875985a81b79c8dd8df) kd im du ds)&&(X (Y 0x1c02011822432842c54c650748854958a5cb34c38d6526936146d57167576586997de81f) pg im ds ds)))&&((X (Y 0x400811c620734c38d6526936146d57167576986997de81f) qq im ds ds)&&(X (Y 0xc16066c768864970a74b3cd55385f) rl ru a6 a6))))&&(((((X (Y 0x6806c17026036447457066076486896ca74b38c3cd40e40f5125535945956586996da71b81e85f8a08a1) rg lf a6 a6)&&(X (Y ly) nr ju ds ds))&&((X (Y 0xc12473cd5536d985f) pv lf a6 a6)&&(X (Y 0x5408410c22433c46c550680724838a68b48c78d54e50f4906115928937178987d985a81b79c7dd8df) im kd ee dt)))&&((ds.all (fun a=>a==fv||ee.contains a))&&([fv].all (fun r=>(fv::[]).contains r))))&&((X (Y 0x8406c13c22445458066873883c938a50b88c70d40e5917926138948558167978d875981a85b89c79d7de8a0) jo gq du ds)&&(X (Y ko) pp it dv dq)))))&&((((((((X (Y 0x1411421431442c72c82c92ca48c5cd4ce50f5505915935d45955d675975a75b75c8df8e08e18e2) pu pE a6 a6)&&(X (Y pk) pd kq dq dq))&&((X (Y oS) qs qf dv dq)&&(X (Y lp) ip jw a6 a6)))&&((X (Y js) ku jw a6 a6)&&(X (Y jn) 119275520 md a6 a6)))&&((X (Y 0x1c01812c22032442852882c934c44e44f4506526137546956d671771a75b7de8e08e18e2) 596377635 ro a6 a6)&&(X (Y js) ku jw dq dq)))&&(((((a6.all (fun a=>a==63||dq.contains a))&&([63].all (fun r=>(63::[]).contains r)))&&((X (Y la) mm it dv dq)&&(X (Y lp) ip jw dv dq)))&&((X (Y pB) 704815146 kq dq dq)&&(eo.all (fun a=>dv.contains a))))&&((eo.all (fun a=>dq.contains a))&&(dv.all (fun a=>a==63||eo.contains a)))))&&(((((X (Y 0x5406c13c22448454c66473486c964a7cb50c68d69081161361679779875981a85b7dc8dd8e2) iz io ef dr)&&(X (Y ik) jb jx es dt))&&((X (Y 0x1404417422c35c48c54463476483494ca7cb5cc40d70e4cf5908917527136946556968178d88198da89b75c79d7de8a08e1) mg jr ef dq)&&(X (Y 0x1404417422c35c48c574638768868950a80b44c64e64f4d07d18126536d46956968578d87d98da75b81c79d85e8e2) pt mu ef dq)))&&((fb.all (fun a=>ef.contains a))&&(X (Y 0x6c08410c22433c454568680724838a50b64c7cd84e80f7d04d17128938148557d67d77996da79c79d8df860) im kd eg fb)))&&((X (Y 0x3404413023833c44051c62c72c82c92ca44c40d40e44f4d25d35d45d55d665875975a75b75c7de8df8e08e18e2) 553785408 mv ds dq)&&(X (Y 0x5404814c25035845c58467877c880988a8cb3cc3cd3ce5125536d86d96da81e85f) 43631411200 rb ds ds))))&&(((((X (Y 0x45b40f4213953493038da88e4204147c878275970d45f8d374760115810c11e1121465dd5918a341788b10589c290) qb je a6 a6)&&(X (Y 0x8c58cb46345778200832061a19448e8400c63de6d825254c7c404a36265c1d64d05433c93e13d53417c74df353) lq qb a6 a6))&&((em.all (fun a=>ds.contains a))&&(ev.all (fun a=>dq.contains a))))&&((X (Y 0x404c16421c33447c51c65476c83ca84b64c50d68e6cf6908115125937146d569689769871979d7de89f8a0) jq mv ea dq)&&(X (Y ik) jb jx a6 a6)))&&((X (Y la) ml jr a6 a6)&&(X (Y 0x6c06017426436847056466c770860974a68b60c64d68e6cf7107516d26137546556967178587998da7db81c89d) jz it dr dq)))))&&((((((((X (Y 0x6c06016426837047456866c760864970a74b64c68d6ce60f7107516126536946d57167576d86d96da85e85f860) jq it dr dq)&&(X (Y 0x6c06017426436847056466c770860974a68b60c64d68e6cf7107516d26137546556967176586d971a75c85e85f8e08e2) ni it dr dq))&&((eh.all (fun a=>dr.contains a))&&(X (Y js) jh ii dr dr)))&&((X (Y gv) iz io dr dr)&&(X (Y 0x4c05c14825035445855c65874c848950a54b58c54d5ce4cf4905117d28d379481585689765875975a75b75c81e81f8608a18e2) 35995779072 md dr dr)))&&((X (Y 0x3404413023833c440544640734830938a3cb40c3cd44e7d28d379481585689765875975a75b75c8de89f8a08e1) 35987263488 md dr dr)&&(X (Y ik) lq jc dr dr)))&&(((((dr.all (fun a=>a==fv||eh.contains a))&&(ey.all (fun a=>ea.contains a)))&&((ey.all (fun a=>dr.contains a))&&(ea.all (fun a=>a==gb||ey.contains a))))&&(([63,gm,fy,gb,ft,fx,fq].all (fun r=>(gb::[63,gm,fy,ft,fx,fq]).contains r))&&(ea.all (fun a=>a==63||ev.contains a))))&&(([63,gm,fy,ft,fx,fq].all (fun r=>(63::[gm,fy,ft,fx,fq]).contains r))&&(ea.all (fun a=>a==gm||em.contains a)))))&&((((([gm,fy,ft,fx,fq].all (fun r=>(gm::[fy,ft,fx,fq]).contains r))&&(ea.all (fun a=>a==fy||eg.contains a)))&&(([fy,ft,fx,fq].all (fun r=>(fy::[ft,fx,fq]).contains r))&&(ea.all (fun a=>a==ft||es.contains a))))&&(([ft,fx,fq].all (fun r=>(ft::[fx,fq]).contains r))&&(X (Y 0x6808012022033845056c68472483ca54b70c88d3ce5917528d35547996da860) ku ip dz dr)))&&((X (Y gr) jz it dy dq)&&(ei.all (fun a=>dy.contains a)))))&&(((((ei.all (fun a=>dv.contains a))&&(X (Y 0x6808012033845056c68473ca54b64c7cd80e84f7d04d17528d38d679979c89f) jh ii dz dr))&&((ep.all (fun a=>dy.contains a))&&(ep.all (fun a=>dz.contains a))))&&((dy.all (fun a=>a==gf||ep.contains a))&&([gf,fv].all (fun r=>(gf::[fv]).contains r))))&&((dy.all (fun a=>a==fv||ei.contains a))&&(X (Y ol) gh iw dw dq)))))=true:=by decide +kernel
lemma a7:(((((((((((X (Y gr) lr mt a6 a6)&&(a6.all (fun a=>a==gm||ds.contains a)))&&(([63,gm,fy,ft,gf,fw,fv,fx,fq].all (fun r=>(gm::[63,fy,ft,gf,fw,fv,fx,fq]).contains r))&&([63,fy,ft,gf,fw,fv,fx,fq].all (fun r=>(63::[fy,ft,gf,fw,fv,fx,fq]).contains r))))&&((a6.all (fun a=>a==fy||dw.contains a))&&([fy,ft,gf,fw,fv,fx,fq].all (fun r=>(fy::[ft,gf,fw,fv,fx,fq]).contains r))))&&((a6.all (fun a=>a==ft||dy.contains a))&&([ft,gf,fw,fv,fx,fq].all (fun r=>(ft::[gf,fw,fv,fx,fq]).contains r))))&&((((([gf,fw,fv,fx,fq].all (fun r=>(gf::[fw,fv,fx,fq]).contains r))&&(a6.all (fun a=>a==fv||dv.contains a)))&&(([fw,fv,fx,fq].all (fun r=>(fv::[fw,fx,fq]).contains r))&&([fw,fx,fq].all (fun r=>(fw::[fx,fq]).contains r))))&&((a6.all (fun a=>a==fx||du.contains a))&&([fx,fq].all (fun r=>(fx::[fq]).contains r))))&&((a6.all (fun a=>a==fq||ef.contains a))&&([fq].all (fun r=>(fq::[]).contains r)))))&&(((((X (Y 0x6c08410c22433c45456067876c860930a48b64c7cd84e78f7d04d17528d35547558d669881985c85e89f860) 50175934464 jw a6 a6)&&(X (Y 0x21b24f1e12d518928320e6607546087021cd8d378788118c4524002d1585290) 41449687424 50175934464 a6 a6))&&((X (Y 0x1412c744d5d37598df) 1039401021 re dr dr)&&(X (Y mf) lv jc dr dr)))&&((X (Y 0x1411432c72c948c5cd50e4cf5905515535d575975b8df8e1) nx jc dr dr)&&(X (Y ky) kc jc dr dr)))&&((fa.all (fun a=>dr.contains a))&&(f7 ij 10 13 fa))))&&(((((X (Y mf) lv jc el dt)&&(X (Y 0x6014821833047856066474c864934a7cb70d58e70f89169369581779875981a7db89c8dd8e1) pN je a6 a6))&&((X (Y 0x1814826033047854c864934a7cb58e70f89169581785d) ju ju du ds)&&(X (Y 0x18720620b30d38c3911160130920571540d57046016806457426c375975869d79f81e823) 352407573 kk a6 a6)))&&((el.all (fun a=>du.contains a))&&(X (Y lx) pX ij fh el)))&&((X (Y 0x4c01c17c21c33446455062078087c938a68b58c38d88e88f7115137947956177987d985a81b89c81d85f8e0) kv ju du ds)&&(X (Y 0x4c05014825435845c51c620734c38d7d28137948558968d77987d981a85b89c8dd7de81f) kv ju ds ds))))&&((((((((X (Y 0x6006816426c370474520738d7928137d48558968d7) ow ju ds ds)&&(X (Y 0x400c11021c624728834c3cd40e6526d37146156967576d86d97de85f8a0) oW lf a6 a6))&&((X (Y 0x6006c17026436847456066476886c970a74b3cd40e5535946d971a85f8a0) 426086400 lf a6 a6)&&(X (Y 0x4c05415824835045c55464875084c958a5cb34c3cd40e6526d37146156967576586d97de85f8a0) 443129856 lf a6 a6)))&&(([gm].all (fun r=>(gm::[]).contains r))&&(X (Y 0x4c05415824835045c55464875084c958a5cb34c3cd40e7d28538947958168d77d885981a79b89c8dd85e85f8a0) pe lf a6 a6)))&&((X (Y lc) nx je a6 a6)&&(X (Y 0x8406c13c22445457c66473486c964a4cb88c70d40e6cf6505917926138948557d67978d87597da85b8dc79d81e8e2) qa je a6 a6)))&&(((((X (Y ld) kc je a6 a6)&&(X (Y 0xc06c13c224354484524660730848a78b54c70d40e48f59089169359481785875989a79b81c8dd8df) qD je a6 a6))&&((X (Y 0x5406c13c224484548660730854948a78b58c70d40e54f49089151269381781875989a85b79c8dd89e8df8a0) lv je a6 a6)&&(X (Y 0xc01410c21432462c72482c954c5cd48e4cf5905114d25135545d56d87596da75b85e8df8608e1) 939753528 kl dt dt)))&&((X (Y 0xc10c22472483cd3ce5535546d96da85f860) ln kk dt dt)&&(X (Y 0x1411421432c72c82c944d44e44f5d35d45d575975a75b8df8e08e1) 834928689 kl dt dt)))&&((ew.all (fun a=>du.contains a))&&(ds.all (fun a=>a==fx||ew.contains a)))))&&((((([fx].all (fun r=>(fx::[]).contains r))&&(X (Y 0x8557928d78967d3814) oy ln a6 a6))&&((ew.all (fun a=>ds.contains a))&&(X (Y 0x8406c13c254354424578660730848984a78b88c70d40e58f5508518126935548978d875985a89b81c79d7de) 63265546240 ms du ds)))&&((X (Y 0x4c05c15824835045455c65475084c958a48b64c74d70e60f6906d17d28d38947958168577987d981a85b89c8dd8de85f) qc lf a6 a6)&&(X (Y 0x8406c13c224454578660730884978a48b88c70d40e84f7905917d26537146d56166578d87598da7dc81e8df) 61069295616 jr a6 a6)))&&((X (Y 0xc06c13c254324484554660730848954a78b48c70d40e58f5508916d26537146556167d785875989a7db79c8dd85e89f8e0) 954433592 pO du ds)&&(X (Y 0x4c05014825435845c55064874c854958a5cb34c38d7d28137948558968d76586997de81f) 62174760960 qC du du))))&&(((((X (Y 0x6006c17026436847456066476886c970a74b3cd40e7928538947d58168d76d971a) 27263078400 lf a6 a6)&&(du.all (fun a=>a==gm||ew.contains a)))&&(([gm,fy,gb].all (fun r=>(gm::[fy,gb]).contains r))&&(du.all (fun a=>a==gb||fa.contains a))))&&(([fy,gb].all (fun r=>(gb::[fy]).contains r))&&(X (Y gp) pW iv du du)))&&((X (Y 0x401c67cc78d80e84f8908d16526136946d57167577987d981a85b89c8dd) 20719861779 kk dt dt)&&(X (Y 0xc10c22472483cd3ce7928537d48158968d779881985a7db89c8dd) oy kk dt dt)))))&&((((((((X (Y 0x400c10c21c624724834c3cd3ce7d28537948158968d78588197da79b89c8dd81e81f860) ox kk dt dt)&&(X (Y lx) 62159818809 nf dt dt))&&((X (Y pk) oo kd dt dt)&&(X (Y pB) lz kd dt dt)))&&((X (Y 0x78c7cd80e84f8908d17987d981a85b89c8dd) 20406075411 kk dt dt)&&(X (Y pL) ow kv dt dt)))&&((X (Y 0x400c10c21c624724834c3cd3ce6526d36146957167576d86997de85f860) oW kk dt dt)&&(X (Y 0x8020680c7cd78e84f8908d1512698) qk ii a6 a6)))&&(((((X (Y 0x8006812022033845058466c72483ca54b88c70d3ce5917926138548158967978d875981a85b89c79d7de860) oo im du ds)&&(X (Y 0x1817826033044857c864934a4cb88e70f5917927d381469589681785a85d8e0) 31625170973 ju du ds))&&(([63,gm,fy,gb,ft].all (fun r=>(gb::[63,gm,fy,ft]).contains r))&&([63,gm,fy,ft].all (fun r=>(63::[gm,fy,ft]).contains r))))&&(([gm,fy,ft].all (fun r=>(gm::[fy,ft]).contains r))&&([fy,ft].all (fun r=>(fy::[ft]).contains r))))&&((du.all (fun a=>a==ft||fh.contains a))&&([ft].all (fun r=>(ft::[]).contains r)))))&&(((((f7 gj 12 13 du)&&(X (Y nd) oa io dr dr))&&((X (Y mz) mi io dr dr)&&(X (Y jd) nz io dr dr)))&&((X (Y 0x1411442c72ca44d4505d35d675975c8df8e2) pn lg dr dr)&&(X (Y 0x5402413c28446c54c63487ca64b50c8106917966178dc) ir ir ef dr)))&&((ez.all (fun a=>ef.contains a))&&(X (Y nv) kr jr dw dq))))&&(((((X (Y pl) pb jl dw dq)&&(X (Y 0x5404c14825035845c55064c754848958a5cb48c4cd50e54f5905d15525546d86da85e860) jq it dw dq))&&((ej.all (fun a=>dv.contains a))&&(ej.all (fun a=>dw.contains a))))&&((X (Y gp) iw gh eo ej)&&(X (Y 0x806815022033848052066c75483ca84b50c60d48e54f5107916926536546d56167d78187597da85b79c8dd7de8e2) po mv ed dq)))&&((X (Y 0x806815022033848052066c75483ca84b50c60d48e54f51079171359489769871a7dd81e8a0) ll mv ed dq)&&(X (Y pl) 102260736 mu dw dq)))))&&((((((((X (Y 0x404c16421c33447c54c64876084c930a78b48c54d6ce4cf4d08517d25d37547958568d765875975b75c81d85f8e2) 647495680 md ed dr)&&(et.all (fun a=>ed.contains a)))&&((et.all (fun a=>dw.contains a))&&(X (Y 0x2401c12021832842c55464c750848958a5cb3cc5526d885e) qZ ny ek et)))&&((X (Y js) jp gx ek ek)&&(X (Y 0x1401421432c62c82c974c64d60e68f7106d15d25d45d56d875a8de8e08e1) lz kd eh fb)))&&((X (Y gr) np io dr dr)&&(X (Y 0x6001813026037844856c62473c860984a54b70c84d40e78f8905916526138546d57d661769879989a71b81c85d85e81f8e2) 29444014107 rt ei eb)))&&(((((X (Y 0x1402c644c5d28d87d981a85b89c79d) ks ks eh ei)&&(eh.all (fun a=>dv.contains a)))&&((X (Y iu) gq jo ev eh)&&(X (Y oS) ix ix er eh)))&&((X (Y 0xc01411442462c72ca3cc44d4505525d35d66d875975c85e8df8e2) qV it dq dq)&&(X (Y gv) qY mt a6 a6)))&&((X (Y lx) jk ir dq dq)&&(X (Y 0x8400c12425433c46c578684778848930a60b88c3cd88e58f7117d25538546578187d979a85b89c79d8de85f) ox kk ee dt))))&&(((((ee.all (fun a=>dv.contains a))&&(X (Y 0x2408415423c46c52868875883c940a70b58c80d50e54f5106917128d35d46d56967578987d98da85b81c7dd7de8e2) ms pZ ek ee))&&((X (Y iu) lj jb dv dq)&&(X (Y 0x2002412821832c41c53863c740830944a34b50c54d58e48f5d04d14d25935545d56986d971a71b75c81e85f8a08a18e2) io iz er ej)))&&((dq.all (fun a=>a==gf||er.contains a))&&([gf,fw,ga,fv].all (fun r=>(gf::[fw,ga,fv]).contains r))))&&((dq.all (fun a=>a==fv||eo.contains a))&&([fw,ga,fv].all (fun r=>(fv::[fw,ga]).contains r)))))&&(((((dq.all (fun a=>a==fw||ev.contains a))&&([fw,ga].all (fun r=>(fw::[ga]).contains r)))&&((dq.all (fun a=>a==ga||ek.contains a))&&([ga].all (fun r=>(ga::[]).contains r))))&&(([gf,fw,ga,fv,fq].all (fun r=>(gf::[fw,ga,fv,fq]).contains r))&&([fw,ga,fv,fq].all (fun r=>(fw::[ga,fv,fq]).contains r))))&&(([ga,fv,fq].all (fun r=>(ga::[fv,fq]).contains r))&&([fv,fq].all (fun r=>(fv::[fq]).contains r))))))=true:=by decide +kernel
lemma b6:(((((((((((dq.all (fun a=>a==fq||ez.contains a))&&(f7 jf 12 13 dq))&&((X (Y 0x69b64f6a161574970339a34e6603144484027cd7938c78814588cc75e1922c62808dd8d12d758541c890296) ll mm dr dv)&&(X (Y 0x59070d58e29110f88c5dc75929a2dd15b8d84968d38941970157928ca2c71880497c68df7a00a1004141002) pu ll ef dr)))&&((ez.all (fun a=>dq.contains a))&&(X (Y 0x2002811c21832442c55065874c848954a5cb38c40d40e40f8128937d47958568d769871971a71b85e81f8608a1) nh jb fj ez)))&&((X (Y 0x6806416c260370474520624838c3ce6d265361469571675781e860) 352408917 rt eb eb)&&(X (Y 0x6806416c27437046052062482c96cc64d74e60f7106917526536146957166d781e8608e1) 352322901 pP eb eb)))&&(((((X (Y 0x1402c674c64d68e6cf7106116126536946d57167577588de) 822086769 pP eb eb)&&(X (Y 0x1802811c22032442c524728840d40e40f59359459571971a71b89f8a08a1) 822287424 kq dx dq))&&((X (Y 0x2002811821c32442c53864073083493ca44b38c51259359569871971b81e89f8a1) 872418612 kq dx dq)&&(X (Y 0x2002811821c32442c524728938c40d40f51259359569871971b81e89f8a1) qP kq dx dq)))&&((X (Y 0x1c02812021832442c54c658750848954a5cb34c40d40f7d28938147958568d765871971b) qT jl dx dq)&&(X (Y 0x6006416c26837047452483ce6126536946d57167576da860) 352408896 104025 eb eb)))&&((eb.all (fun a=>dx.contains a))&&(X (Y 0xc11432472c948c54d50e5cf5904d15d35d56d975b85f8e1) jx nh eb eb))))&&(((((X (Y 0x6003016021837844856c63c76c884a54b70c40d78e84f8905917525937548d669879981c89f) oV ip fg eh)&&(X (Y kn) jx jb ff ez))&&((X (Y 0x6803812038045056c63c784a54b70c40d80e84f8905917525938d671979c89f) ra ip fe eh)&&(X (Y 0x1c02811822432c42053464073083c944a38b64c70d60e6cf7506914d25935945d669869975a75c7de89f8a08e2) 369100182 kq dx dq)))&&((X (Y 0x1c02811822432c42052862c72c82ca64c70d60e6cf7506917127536546d569661775869971a75c7de89f8a08e2) 374867328 kq dx dq)&&(X (Y kn) 323749075 jl dx dq)))&&((X (Y 0x2001c11822432842c538c51269881e) oV jw dx dq)&&(dx.all (fun a=>a==gf||fe.contains a)))))&&((((([gf,fw,ga,fx,fq].all (fun r=>(gf::[fw,ga,fx,fq]).contains r))&&(dx.all (fun a=>a==fw||ff.contains a)))&&(([fw,ga,fx,fq].all (fun r=>(fw::[ga,fx,fq]).contains r))&&(dx.all (fun a=>a==ga||fg.contains a))))&&(([ga,fx,fq].all (fun r=>(ga::[fx,fq]).contains r))&&(dx.all (fun a=>a==fx||eb.contains a))))&&((dx.all (fun a=>a==fq||fj.contains a))&&(f7 iq 11 13 dx))))&&((((((((X (Y iu) gq jo ee dt)&&(X (Y 0x60130218348478530668738838950a80b60c64d64e68f4d07d16126d36946556568577987597da81b85c8dd85f8e2) pt mu dz dq))&&((ex.all (fun a=>dz.contains a))&&(ex.all (fun a=>ds.contains a))))&&((X (Y gp) iw gh en ex)&&(em.all (fun a=>ea.contains a))))&&((X (Y gp) iw gh ds ds)&&(X (Y 0x6014821833047856c75483ca84b60c64d4ce6cf6507d169369681779875981a85b7dc8dd8e2) pn mt a6 a6)))&&(((((X (Y gv) ni it dw dq)&&(X (Y 0x5404c15024835845c54864c750854958a5cb54c4cd50e48f5905d16d885e) ll it dw dq))&&(([63,fy].all (fun r=>(fy::[63]).contains r))&&(ds.all (fun a=>a==gf||ex.contains a))))&&((ds.all (fun a=>a==fw||em.contains a))&&(ds.all (fun a=>a==ga||en.contains a))))&&((ds.all (fun a=>a==fq||fb.contains a))&&(f7 jf 12 13 ds))))&&(((((fm.all (fun a=>ef.contains a))&&(X (Y 0x8c07818028837c48455c64875085894ca54b74c60d68e70f6506d18528d38147d57968977d889981a8db85c79d8de8df8a18e2) 45812809728 pP eg eb))&&((X (Y nv) qX kq dw dq)&&(X (Y ol) 3272355840 qy dw dq)))&&((X (Y 0x8400c13c25432446c58063c738850938a68b78c84d78e48f8106117d25538547d665789885981a7db79c79d8de8a0) nt pv eg ej)&&(eg.all (fun a=>dw.contains a))))&&((eg.all (fun a=>ea.contains a))&&(X (Y 0x8020638c51269881e) qW ny eu et))))&&(((((X (Y jd) po it dw dq)&&(X (Y ly) nr ju dw dq))&&((dw.all (fun a=>a==gf||eu.contains a))&&(dw.all (fun a=>a==fw||eg.contains a))))&&((dw.all (fun a=>a==ga||et.contains a))&&(dw.all (fun a=>a==fv||ej.contains a))))&&((dw.all (fun a=>a==fq||fm.contains a))&&(f7 jf 12 13 dw)))))&&((((((((f7 ir 9 13 dr)&&(X (Y mx) jk ir ef dr))&&((fo.all (fun a=>ef.contains a))&&(X (Y 0x1814823037846053062475483c984a6cb48c54d50e50f81069179285359481589671779889985a81b7dc89d81f8e2) lj nh ei eb)))&&((en.all (fun a=>ed.contains a))&&(X (Y js) jp gx fc en)))&&((X (Y js) jp gx es em)&&(X (Y my) oi jc ep dt)))&&(((((eu.all (fun a=>dw.contains a))&&(X (Y lx) jk ir ep eu))&&((X (Y 0x6017821833044856066477c864934a4cb78c68d80e7cf8105116126d38546557d66577598da85c85f8a08e1) ou it dz dq)&&(X (Y 0x7c08c17828038448858c68877c878980a84b88c84d8ce7cf7908118528138948d57d679765875975a75b75c81e81f8608a18e2) ou mv dy dq)))&&((X (Y kx) qe it dy dq)&&(X (Y gp) iw gh dy dy)))&&((X (Y my) lj jx a6 a6)&&(X (Y 0x6017821833044856c78483ca54b60c64d7ce6cf6504d17926938148557d68177987598da85b8dc81d8df8a0) oq mt a6 a6))))&&(((((dy.all (fun a=>a==fw||es.contains a))&&(dy.all (fun a=>a==ga||fc.contains a)))&&((dy.all (fun a=>a==fq||fo.contains a))&&(f7 jf 12 13 dy)))&&((fk.all (fun a=>dr.contains a))&&(er.all (fun a=>dq.contains a))))&&((X (Y 0x6014821833047856c75483ca84b48c68d50e54f51081171359489771a7dd8a0) jq mv dz dq)&&(dz.all (fun a=>a==63||er.contains a)))))&&((((([63,gm,fy,gb,ft].all (fun r=>(63::[gm,fy,gb,ft]).contains r))&&(dz.all (fun a=>a==gm||ex.contains a)))&&(([gm,fy,gb,ft].all (fun r=>(gm::[fy,gb,ft]).contains r))&&(dz.all (fun a=>a==fy||eu.contains a))))&&(([fy,gb,ft].all (fun r=>(fy::[gb,ft]).contains r))&&(dz.all (fun a=>a==gb||fk.contains a))))&&(([gb,ft].all (fun r=>(gb::[ft]).contains r))&&(dz.all (fun a=>a==ft||ep.contains a))))))&&((((((((f7 gj 12 13 dz)&&(es.all (fun a=>dy.contains a)))&&((X (Y 0x5c04417421432c48c54863076085c948a78b4cc64e44f4d07d15126536947556168177587d96da8db81c85d85e8e2) 681738240 it ef dq)&&(fd.all (fun a=>dr.contains a))))&&((fd.all (fun a=>ef.contains a))&&(X (Y 0x5402413c28446c558628740884988a70b50c40d81069159379661779889981a85b7dc89d8e2) oi kc ey fd)))&&((X (Y 0x1c06423434c47c52463476c83c954a84b3cc60e4907915527148976d881d85e) px mv ea dq)&&(f7 gj 12 13 ea)))&&(((((fl.all (fun a=>dr.contains a))&&(ed.all (fun a=>a==gb||fl.contains a)))&&(([63,gm,fy,gb].all (fun r=>(gb::[63,gm,fy]).contains r))&&(ed.all (fun a=>a==63||ek.contains a))))&&(([63,gm,fy].all (fun r=>(63::[gm,fy]).contains r))&&(ed.all (fun a=>a==gm||en.contains a))))&&(([gm,fy].all (fun r=>(gm::[fy]).contains r))&&(ed.all (fun a=>a==fy||et.contains a)))))&&(((((f7 qB 11 13 ed)&&(X (Y 0x1813027834846057862473c884954a6cb3cd80f5106917928538147d58566577987d981a89b85c85d89f8e1) 221511693 pP ej eb))&&((X (Y 0x1411442c72ca44d4507928d38148557d689775975c89f8e2) oq lg ei ej)&&(X (Y 0x6c08412423c35443c560678760830948a6cb64c7cd78e7cf4d08517528d36d48555d67d769881979b79c81d89f8e1) qd jw dv dq)))&&((X (Y 0x2408413c26c35446c528688740870958a54b88c7cd7ce64f4d08515528d38547555d66d78d88197da7db85c81d7de8a08e1) qp jl dv dq)&&(X (Y lx) jk ir dr dr)))&&((X (Y gp) iw gh dr dr)&&(X (Y 0x8406c10c22433c454580668724838a50b7cc64d6ce68f6504d17926138548157d67978987197dd8de) oz kk ee dt))))&&(((((X (Y 0x5406c10c22433c484550668724838a80b58c70d3ce8916135547976da7dd860) kr kl ee dt)&&(X (Y ko) 704815104 mu dv dq))&&((X (Y gp) iw gh ee ee)&&(X (Y mx) jk ir dv dq)))&&(([63,gm,gb,ft].all (fun r=>(63::[gm,gb,ft]).contains r))&&(dv.all (fun a=>a==gm||ee.contains a))))&&(([gm,gb,ft].all (fun r=>(gm::[gb,ft]).contains r))&&(dv.all (fun a=>a==gb||eh.contains a))))))=true:=by decide +kernel
lemma f6:((((((((dv.all (fun a=>a==ft||ei.contains a))&&((f7 pV 11 13 dv)&&(f7 ir 9 13 ef)))&&((f7 ix 9 13 er)&&((f7 ra 8 13 fe)&&(f7 gh 9 13 ex))))&&((f7 qW 8 13 eu)&&((f7 ir 9 13 fk)&&(f7 fs 11 13 ep))))&&((f7 gq 10 13 ev)&&((f7 jx 9 13 ff)&&(f7 gx 9 13 em))))&&(((((f7 gh 9 13 eg)&&((f7 oi 8 13 ey)&&(f7 jp 9 13 es)))&&((f7 qZ 8 13 ek)&&((f7 oV 8 13 fg)&&(f7 gx 9 13 en))))&&((f7 ny 8 13 et)&&((f7 ir 9 13 fl)&&(f7 jp 9 13 fc))))&&((f7 iw 9 13 eo)&&((X (Y 0x401021c628834c40e7d27938948558168d77987d981a85b89c8dd7de8a0) 27917289114 ov ec ec)&&(X (Y 0x401021c628834c40e6526137146d56967577de8a0) 436209306 ov ec ec)))))&&(((((X (Y 0x6806017026c364474520620728838c38d40e7126936546d561675765871971a81e81f8a0) 469763868 ov ec ec)&&((X (Y 0x6806017026c364474520620728870c68d64e6cf61075151251359465871971a81e81f8a0) 477103872 ov ec ec)&&(X (Y 0x10228840e59471a8a0) 6555225 ov ec ec)))&&((X (Y 0x8c07817c28438848052c62c72c844c44d44e7526136546d57166978188d979a85b89c7dd) 63250108090 rf ec ec)&&((X (Y 0x1802811c22432042c54865874c854950a5cb40d40e7928937d48558168d771971a89f8a0) 939757112 jl dx dq)&&(ec.all (fun a=>dx.contains a)))))&&((X (Y 0x1801c12022432842c5) 45801974400 jl dx dq)&&((X (Y 0x1802811c22432042c520728840d40e59359471971a89f8a0) 61069299200 jl dx dq)&&(X (Y 0x8c07818828437c48052c62c72882ca80c8cd7ce84f7908917526137146d565669789881979a85b8dc7dd) 61069069824 ov ec ec))))&&((f7 pY 10 13 ec)&&((f7 gh 9 13 ee)&&(f7 gh 9 13 ej)))))&&(((((f7 ip 8 13 eh)&&((f7 pa 9 13 ei)&&(f7 jo 10 13 dt)))&&((f7 jx 9 13 eb)&&((f7 gj 12 13 ew)&&(f7 ij 10 13 el))))&&((f7 pX 10 13 fh)&&((f7 ir 9 13 ez)&&(f7 nh 9 13 fj))))&&((((f7 ir 9 13 fb)&&(f7 ir 9 13 fm))&&(f7 iz 7 13 fd))&&(f7 jk 9 13 fo))))=true:=by decide +kernel
lemma j2:((((((((c8 io nn nq kf 0 0 5 Nk)&&(c8 ii pH od kf 0 0 5 Nl))&&((c8 mt 84410819 nq lw 16 16 6 Lr)&&(c8 lf 524291 1339396 nm 0 0 3 Ls)))&&((c8 ru 524739 1339396 mw 16 16 4 Lt)&&(c8 md 67633154 34603012 511 0 0 3 Lu)))&&((c8 jw pG od gz 16 16 6 Lv)&&(c8 pE 17301507 33816576 255 0 0 3 Ma)))&&(((((c8 jr pD pF kf 16 16 4 Mb)&&(c8 je nn 34893828 gz kz 18000 6 Lw))&&((c8 it pD 33554436 255 0 0 4 Lx)&&(c8 io nn nq kf 16 17 6 Ly)))&&((c8 jc nn mq gz 16 16 7 Dj)&&(c8 mu 67108866 33579012 255 0 0 4 Co)))&&((c8 ii pH od kf 16 17 6 Cz)&&(c8 lg lm nq lw 528 530 7 Lz))))&&(((((c8 nj 153616395 306556944 gl 528 593 6 Mc)&&(c8 oe lm 34926596 gk kh 0x84a50 7 Md))&&((c8 oT pG 843395088 gl jj 0x27394650 7 Me)&&(c8 im 8743550976 qA gz kz 19025 6 Mf)))&&((c8 rp 83886531 pF gz 16 16 5 Mg)&&(c8 kl 17301507 306446352 kf 16 17 5 Cj)))&&((c8 jc nn mq gz 16 17 7 Ck)&&(c8 kk 524291 4534288 nm 0 0 4 Dr))))&&(((((c8 kd pI qS gz kz 18994 7 Dt)&&(c8 jx pC mq gl 528 528 7 Mh))&&((c8 ju rm rk ke kz 18002 6 Mi)&&(c8 pO 218103819 33615876 mw 528 528 5 Mj)))&&((c8 ms 8808038411 7549808644 gl kz 17938 7 Mk)&&(c8 kq pI 570437632 kf 16 17 5 Ml)))&&((c8 qf os 3791650816 lw 16 15 5 Mm)&&(c8 ro 84410816 34865152 nm 16 16 4 Mn))))=true:=by decide +kernel
lemma j3:((((((((c8 jw pG od gz 528 593 7 Mo)&&(c8 jl qj 2717949952 gz 16 17 7 Df))&&((c8 jx pC mq gl 16 16 8 Cl)&&(c8 jr pD pF kf 16 16 5 Cn)))&&((c8 kd pI qS gz 528 593 7 Cp)&&(c8 qr qw qA km 16 16 8 Cq)))&&((c8 mv 67109250 33554436 255 0 0 4 Cs)&&(c8 rb 16910433 536875008 4095 16 16 5 Ct)))&&(((((c8 ip qi nl gz kz 20083 8 Ep)&&(c8 ip qi nl gz kz 16978 7 Db))&&((c8 md 67633154 34603012 511 0 0 4 Eh)&&(c8 qQ pH 843395072 lw 16 16 7 Da)))&&((c8 iw 43151130666 7012933636 gk kh 0x84a53 8 Dg)&&(c8 re lm mq km 528 528 8 Dk)))&&((c8 ql qw 20707651600 gc lk 0x5231a4671 8 Dp)&&(c8 mj lm rj gc lk 0x4634a4234 8 Ik))))&&(((((c8 mj lm rj gc 528 529 8 Il)&&(c8 nf 161611817 809865232 gk kz 19058 8 Ds))&&((c8 ng me ma gc jj 0x251aca12 9 Hu)&&(c8 ng me ma gc ie 0x11aca12 9 Hv)))&&((c8 qC 211943464 810663956 gl kz 17936 7 Dz)&&(c8 ks os qn km 16 16 8 Du)))&&((c8 kv 8592556043 20405661712 ke kz 19026 7 Dv)&&(c8 jo mo qm fz li 0x1594a518d6b5 10 Dw))))&&(((((c8 iz py rd kf 0 0 6 Ee)&&(c8 ny 212467712 571531264 mw ie 0x119ce73 8 Ei))&&((c8 rt 2098761 4558864 mw 0 0 6 El)&&(c8 ks os qn km 528 563 8 Em)))&&((c8 jo mo qm fz ie 0x119cab5 10 En)&&(c8 qU 218234921 536924164 gz 528 529 6 Es)))&&((c8 pZ qj qo gl kz 20083 8 Eu)&&(c8 jb mo qz gl kh 0x84652 8 Ew))))=true:=by decide +kernel
lemma o2:(((((((c8 jb mo qz gl ie 0x149ce31 9 Fc)&&(c8 pP 134241 69648 nm 0 0 4 Fe))&&(c8 104025 1609 102416 kf 0 0 4 Ff))&&(c8 nh 84020577 805392404 gl li 0x148ce73a5292 9 Fg))&&((((c8 rh pC 307589140 fz 16 16 10 Fh)&&(c8 qy 67108866 6476029956 4095 16 16 5 Gb))&&(c8 pv 2097161 1363972 nm 0 0 4 Gc))&&((c8 ju rm rk ke 0 0 6 Gh)&&(c8 iz py rd kf 528 594 7 Gx))))&&((((c8 kc py 809865216 gz 16 16 8 Gy)&&(c8 qB lh 844492820 ph 16 16 11 Hf))&&(c8 lg lm nq lw kz 19026 7 Hg))&&(c8 pa 43167776811 8086618116 0x3fffffffffffff ie 0x118c694 9 Hh)))&&((((c8 pV lu 25535049748 pA 16 16 11 Ho)&&(c8 ov 2097993 1310724 nm 0 0 4 Hp))&&(c8 rf 220202825 273940500 ke kh 0x94a52 7 Hq))&&((c8 qN 134352554 838967312 gl 16 16 8 Hr)&&(c8 pY 43084025514 qo fz lk 0x56528cab5 10 Hs))))=true:=by decide +kernel
lemma b9:(((((((n3 gx me oc gk)&&(n3 jt rn qR gy))&&(n3 gq og oj fz))&&(n3 ix qh nl oX))&&((((n3 gh jg ji gk)&&(n3 ja il ji gc))&&(n3 gg il jm fp))&&((n3 b5 kt ic fr)&&(n3 ij mr pm fz))))&&((((n3 gj gi ic fu)&&(n3 iv jg pf gc))&&(n3 ir mr rc gl))&&(n3 gw lh mb fz)))&&((((n3 fs gi gu fp)&&(n3 jf pc gu ig))&&(n3 iq oZ ma fp))&&((n3 ia lu oh gy)&&(n3 jv qg qx gc))))=true:=by decide +kernel
lemma e8:((((((((((b8 gx 16 16 8 Id)&&(b8 gx kz 18002 8 Iz))&&(b8 gx 528 561 8 Jg))&&(b8 gx li 0x148c65294a52 8 Jh))&&((((b8 jt 16 17 9 Hx)&&(b8 jt 16 17 9 Iv))&&(b8 jt pJ 0x9ca518ca95 9 Iw))&&(b8 gq 16 17 9 Ia)))&&((((b8 gq iy 0x2b194a5294694 9 Ib)&&(b8 ix 16 15 7 Iq))&&(b8 ix 528 528 7 Ir))&&(b8 gh kh 0x84e53 8 Mp)))&&((((b8 ja ie 0x1184674 9 Im)&&(b8 ja kh 0x84674 9 In))&&(b8 gg 528 626 10 Ch))&&(b8 gg 528 528 10 Ci)))&&(((((((b8 gg 16 17 10 Cm)&&(b8 gg 16 17 10 Cr))&&(b8 gh jj 0x2329c652 8 Cu))&&(b8 ja 16 16 9 Cv))&&((((b8 gg 16 16 10 Cw)&&(b8 gg 16 18 10 Cx))&&(b8 gh 16 16 9 Io))&&(b8 gh lk 0x469494a34 9 Ip)))&&((((b8 gg ie 0x10acab4 10 Ii)&&(b8 gg kh 0xacab4 10 Ij))&&(b8 gg 16 16 10 Cy))&&(b8 gg 528 594 10 Dc)))&&((((b8 gh ie 0x108ce72 8 Ie)&&(b8 gh ie 0x118ce72 8 Ja))&&(b8 gh kh 0x8ce72 8 Jb))&&(b8 ja 16 16 9 Dd))))&&(((((((b8 gg 16 16 10 De)&&(b8 gg 16 17 10 Dh))&&(b8 gg 16 18 10 Hw))&&(b8 gg 16 16 10 It))&&((((b8 gg kz 20052 10 Iu)&&(b8 b5 gn qF 13 Di))&&(b8 ij kh 0x94a51 10 Dl))&&(b8 ij ie 0x169ce52 10 Dm)))&&((((b8 gj 16 17 12 Dn)&&(b8 gj 16 17 12 Do))&&(b8 ij 16 17 9 Ic))&&(b8 ij 16 16 9 Ix)))&&((((b8 ij pJ 0x94a52ad272 9 Iy)&&(b8 iv 16 17 9 Ht))&&(b8 iv 16 15 9 Is))&&(b8 iv kh 0x94ab2 9 Je))))&&(((((((b8 iv oY 0x5634ac6529d6b2 9 Jf)&&(b8 gj kg 0x94b1894a73ad652 12 Dq))&&(b8 gj 16 17 12 Dx))&&(b8 gj 16 17 12 Dy))&&((((b8 gj ib pK 12 Ea)&&(b8 ir ie 0x1194a52 9 Eb))&&(b8 gw 16 16 10 Ec))&&(b8 fs 16 16 11 Ed)))&&((((b8 gh ie 0x148ca71 9 Ef)&&(b8 fs 16 17 11 Eg))&&(b8 gx 16 16 9 Ej))&&(b8 fs 16 17 11 Ek)))&&((((b8 fs 16 16 11 Eo)&&(b8 ix 16 16 9 Eq))&&(b8 fs 16 17 11 Er))&&(b8 ir ie 0x118ce52 8 Et))))=true:=by decide +kernel
lemma e9:((((((((((b8 gq 16 16 9 Ev)&&(b8 gq 16 16 9 Ex))&&(b8 gq 16 18 9 Ey))&&(b8 gq 16 19 9 Ez))&&((((b8 fs ie 0x1194e73 11 Fa)&&(b8 jf 16 16 12 Fb))&&(b8 iq 16 17 11 Fd))&&(b8 iq 16 16 11 Fi)))&&((((b8 iq 16 18 11 Fj)&&(b8 iq 16 17 11 Fk))&&(b8 iq 16 18 11 Fl))&&(b8 iq jj 0x273ad675 11 Fm)))&&((((b8 fs 16 16 11 Fn)&&(b8 fs 16 16 11 Fo))&&(b8 gh jj 0x2929ceb2 9 Fp))&&(b8 ia 16 16 10 Fq)))&&(((((((b8 fs 16 16 11 Fr)&&(b8 gx kh 0x8ce73 9 Fs))&&(b8 gw 16 16 10 Ft))&&(b8 fs 16 16 11 Fu))&&((((b8 fs 16 17 11 Fv)&&(b8 gw 528 528 9 Ih))&&(b8 gw kz 21136 9 Jc))&&(b8 gw jj 0x2509ca33 9 Jd)))&&((((b8 fs kg 0xbc652946b49d294 11 Fw)&&(b8 jf 16 16 12 Fx))&&(b8 fs 16 16 11 Fy))&&(b8 fs 16 17 11 Fz)))&&((((b8 fs 16 18 11 Ga)&&(b8 gh li 0x149ce948ce71 9 Gd))&&(b8 ja 16 16 10 Ge))&&(b8 fs 16 16 11 Gf))))&&(((((((b8 fs 16 18 11 Gg)&&(b8 fs oY 0x52d6b4a52b4eb5 11 Gi))&&(b8 jf 16 16 12 Gj))&&(b8 fs 16 17 11 Gk))&&((((b8 fs 16 17 11 Gl)&&(b8 gx ie 0x1294e55 9 Gm))&&(b8 jv 16 16 10 Gn))&&(b8 fs 16 16 11 Go)))&&((((b8 fs 16 17 11 Gp)&&(b8 ir 528 595 8 Gq))&&(b8 fs ie 0x1695276 11 Gr))&&(b8 jv 16 16 9 If)))&&((((b8 jv 16 16 9 Ig)&&(b8 fs iy 0x23395ad5aca53 11 Gs))&&(b8 jf 16 16 12 Gt))&&(b8 fs 16 17 11 Gu))))&&(((((((b8 fs jj 0x2d3a5695 11 Gv)&&(b8 gj 16 16 12 Gw))&&(b8 fs 16 18 11 Gz))&&(b8 fs iy 0x2d6b4e539d6b5 11 Ha))&&((((b8 gj 16 16 12 Hb)&&(b8 gw 16 17 10 Hc))&&(b8 gw 16 16 10 Hd))&&(b8 gw 16 16 10 He)))&&((((b8 gw 16 16 10 Hy)&&(b8 gw lk 0x4eb3ace94 10 Hz))&&(b8 ia 16 16 10 Hi))&&(b8 ia 528 528 10 Hj)))&&((((b8 gh jj 0x2919d274 9 Hk)&&(b8 ia 16 16 10 Hl))&&(b8 ia 16 16 10 Hm))&&(b8 ia jj 0x235aca72 10 Hn))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 io nn nq kf 0 0 5 [] Nk a6)&&(a5 ii pH od kf 0 0 5 [] Nl a6))&&(a5 mt 84410819 nq lw 16 16 6 [] Lr a6))&&(a5 lf 524291 1339396 nm 0 0 3 [] Ls a6))&&((((a5 ru 524739 1339396 mw 16 16 4 [] Lt a6)&&(a5 md 67633154 34603012 511 0 0 3 [] Lu a6))&&(a5 jw pG od gz 16 16 6 [] Lv a6))&&(a5 pE 17301507 33816576 255 0 0 3 [] Ma a6)))&&((((a5 jr pD pF kf 16 16 4 [] Mb a6)&&(a5 je nn 34893828 gz kz 18000 6 [] Lw a6))&&(a5 it pD 33554436 255 0 0 4 [] Lx dq))&&(a5 io nn nq kf 16 17 6 [] Ly dr)))&&((((a5 jc nn mq gz 16 16 7 [] Dj dr)&&(a5 gx me oc gk 16 16 8 [] Id ea))&&(a5 mu 67108866 33579012 255 0 0 4 [] Co dq))&&(a5 ii pH od kf 16 17 6 [] Cz dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 gx me oc gk kz 18002 8 [fw] Iz dz)&&(a5 gx me oc gk 528 561 8 [gf,fw] Jg ed))&&(a5 gx me oc gk li 0x148c65294a52 8 [gf,fw,ga] Jh a6))&&(a5 lg lm nq lw 528 530 7 [] Lz dr))&&((((a5 nj 153616395 306556944 gl 528 593 6 [] Mc ds)&&(a5 oe lm 34926596 gk kh 0x84a50 7 [] Md a6))&&(a5 oT pG 843395088 gl jj 0x27394650 7 [] Me a6))&&(a5 im 8743550976 qA gz kz 19025 6 [] Mf ds)))&&((((a5 rp 83886531 pF gz 16 16 5 [] Mg ds)&&(a5 kl 17301507 306446352 kf 16 17 5 [] Cj dt))&&(a5 jc nn mq gz 16 17 7 [] Ck dt))&&(a5 jt rn qR gy 16 17 9 [] Hx el)))&&((((a5 kk 524291 4534288 nm 0 0 4 [] Dr dt)&&(a5 kd pI qS gz kz 18994 7 [] Dt dt))&&(a5 jt rn qR gy 16 17 9 [fy] Iv dt))&&(a5 jx pC mq gl 528 528 7 [] Mh a6)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 ju rm rk ke kz 18002 6 [] Mi ds)&&(a5 pO 218103819 33615876 mw 528 528 5 [] Mj ds))&&(a5 ms 8808038411 7549808644 gl kz 17938 7 [] Mk ds))&&(a5 gq og oj fz 16 17 9 [] Ia ee))&&((((a5 kq pI 570437632 kf 16 17 5 [] Ml dq)&&(a5 qf os 3791650816 lw 16 15 5 [] Mm dq))&&(a5 ro 84410816 34865152 nm 16 16 4 [] Mn a6))&&(a5 jw pG od gz 528 593 7 [] Mo dq)))&&((((a5 ix qh nl oX 16 15 7 [] Iq dq)&&(a5 ix qh nl oX 528 528 7 [63] Ir a6))&&(a5 gh jg ji gk kh 0x84e53 8 [] Mp dv))&&(a5 ja il ji gc ie 0x1184674 9 [] Im eo)))&&((((a5 ja il ji gc kh 0x84674 9 [63] In dv)&&(a5 gg il jm fp 528 626 10 [] Ch ef))&&(a5 gg il jm fp 528 528 10 [fq] Ci du))&&(a5 jx pC mq gl 16 16 8 [] Cl dt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 gg il jm fp 16 17 10 [fx,fq] Cm es)&&(a5 jr pD pF kf 16 16 5 [] Cn dq))&&(a5 kd pI qS gz 528 593 7 [] Cp fb))&&(a5 qr qw qA km 16 16 8 [] Cq eg))&&((((a5 gg il jm fp 16 17 10 [ft,fx,fq] Cr eg)&&(a5 mv 67109250 33554436 255 0 0 4 [] Cs dq))&&(a5 rb 16910433 536875008 4095 16 16 5 [] Ct ds))&&(a5 gh jg ji gk jj 0x2329c652 8 [] Cu ds)))&&((((a5 ja il ji gc 16 16 9 [] Cv ds)&&(a5 gg il jm fp 16 16 10 [fy,ft,fx,fq] Cw em))&&(a5 gg il jm fp 16 18 10 [gm,fy,ft,fx,fq] Cx ev))&&(a5 ip qi nl gz kz 20083 8 [] Ep eh)))&&((((a5 gh jg ji gk 16 16 9 [] Io eh)&&(a5 ip qi nl gz kz 16978 7 [] Db dr))&&(a5 md 67633154 34603012 511 0 0 4 [] Eh dr))&&(a5 gh jg ji gk lk 0x469494a34 9 [fv] Ip dr)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 gg il jm fp ie 0x10acab4 10 [63,gm,fy,ft,fx,fq] Ii ey)&&(a5 gg il jm fp kh 0xacab4 10 [63,gm,fy,gb,ft,fx,fq] Ij ea))&&(a5 gg il jm fp 16 16 10 [fw,fx,fq] Cy dv))&&(a5 qQ pH 843395072 lw 16 16 7 [] Da dz))&&((((a5 gg il jm fp 528 594 10 [fw,fv,fx,fq] Dc dz)&&(a5 gh jg ji gk ie 0x108ce72 8 [] Ie ei))&&(a5 gh jg ji gk ie 0x118ce72 8 [fv] Ja ep))&&(a5 gh jg ji gk kh 0x8ce72 8 [gf,fv] Jb dy)))&&((((a5 ja il ji gc 16 16 9 [] Dd dy)&&(a5 gg il jm fp 16 16 10 [gf,fw,fv,fx,fq] De dy))&&(a5 iw 43151130666 7012933636 gk kh 0x84a53 8 [] Dg dq))&&(a5 gg il jm fp 16 17 10 [ft,gf,fw,fv,fx,fq] Dh dw)))&&((((a5 gg il jm fp 16 18 10 [fy,ft,gf,fw,fv,fx,fq] Hw dq)&&(a5 gg il jm fp 16 16 10 [63,fy,ft,gf,fw,fv,fx,fq] It ds))&&(a5 re lm mq km 528 528 8 [] Dk dr))&&(a5 ij mr pm fz kh 0x94a51 10 [] Dl fa)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 gj gi ic fu 16 17 12 [] Dn fh)&&(a5 gj gi ic fu 16 17 12 [ft] Do el))&&(a5 ql qw 20707651600 gc lk 0x5231a4671 8 [] Dp ds))&&(a5 mj lm rj gc lk 0x4634a4234 8 [] Ik ds))&&((((a5 mj lm rj gc 528 529 8 [gm] Il a6)&&(a5 ij mr pm fz 16 17 9 [] Ic el))&&(a5 nf 161611817 809865232 gk kz 19058 8 [] Ds dt))&&(a5 ij mr pm fz 16 16 9 [fy] Ix dt)))&&((((a5 ng me ma gc ie 0x11aca12 9 [fx] Hv ds)&&(a5 iv jg pf gc 16 17 9 [] Ht el))&&(a5 iv jg pf gc 16 15 9 [fy] Is fa))&&(a5 qC 211943464 810663956 gl kz 17936 7 [] Dz du)))&&((((a5 ks os qn km 16 16 8 [] Du dt)&&(a5 kv 8592556043 20405661712 ke kz 19026 7 [] Dv dt))&&(a5 jo mo qm fz li 0x1594a518d6b5 10 [] Dw dt))&&(a5 gj gi ic fu 16 17 12 [gm,fy,ft] Dx dt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 gj gi ic fu 16 17 12 [63,gm,fy,ft] Dy fa)&&(a5 ir mr rc gl ie 0x1194a52 9 [] Eb dr))&&(a5 gw lh mb fz 16 16 10 [] Ec ef))&&(a5 fs gi gu fp 16 16 11 [] Ed ez))&&((((a5 iz py rd kf 0 0 6 [] Ee ej)&&(a5 gh jg ji gk ie 0x148ca71 9 [] Ef ej))&&(a5 fs gi gu fp 16 17 11 [fq] Eg eo))&&(a5 ny 212467712 571531264 mw ie 0x119ce73 8 [] Ei et)))&&((((a5 gx me oc gk 16 16 9 [] Ej ek)&&(a5 fs gi gu fp 16 17 11 [fv,fq] Ek ek))&&(a5 rt 2098761 4558864 mw 0 0 6 [] El eb))&&(a5 ks os qn km 528 563 8 [] Em ei)))&&((((a5 jo mo qm fz ie 0x119cab5 10 [] En eh)&&(a5 fs gi gu fp 16 16 11 [ga,fv,fq] Eo ev))&&(a5 ix qh nl oX 16 16 9 [] Eq eh))&&(a5 fs gi gu fp 16 17 11 [fw,ga,fv,fq] Er er)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 qU 218234921 536924164 gz 528 529 6 [] Es dq)&&(a5 ir mr rc gl ie 0x118ce52 8 [] Et dq))&&(a5 pZ qj qo gl kz 20083 8 [] Eu ee))&&(a5 gq og oj fz 16 16 9 [] Ev ek))&&((((a5 jb mo qz gl kh 0x84652 8 [] Ew dq)&&(a5 gq og oj fz 16 16 9 [fw,ga] Ex eo))&&(a5 gq og oj fz 16 18 9 [fw,ga,fv] Ey er))&&(a5 gq og oj fz 16 19 9 [gf,fw,ga,fv] Ez dq)))&&((((a5 jf pc gu ig 16 16 12 [] Fb dq)&&(a5 jb mo qz gl ie 0x149ce31 9 [] Fc ez))&&(a5 iq oZ ma fp 16 17 11 [] Fd fj))&&(a5 pP 134241 69648 nm 0 0 4 [] Fe eb)))&&((((a5 104025 1609 102416 kf 0 0 4 [] Ff eb)&&(a5 rh pC 307589140 fz 16 16 10 [] Fh eb))&&(a5 iq oZ ma fp 16 16 11 [fq] Fi eb))&&(a5 iq oZ ma fp 16 18 11 [fx,fq] Fj fg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 iq oZ ma fp 16 17 11 [ga,fx,fq] Fk ff)&&(a5 iq oZ ma fp 16 18 11 [fw,ga,fx,fq] Fl fe))&&(a5 fs gi gu fp 16 16 11 [] Fn fb))&&(a5 fs gi gu fp 16 16 11 [fq] Fo ee))&&((((a5 ia lu oh gy 16 16 10 [] Fq en)&&(a5 fs gi gu fp 16 16 11 [fv,fq] Fr en))&&(a5 gw lh mb fz 16 16 10 [] Ft em))&&(a5 fs gi gu fp 16 16 11 [ga,fv,fq] Fu em)))&&((((a5 fs gi gu fp 16 17 11 [fw,ga,fv,fq] Fv ex)&&(a5 gw lh mb fz 528 528 9 [] Ih dq))&&(a5 gw lh mb fz kz 21136 9 [63] Jc dw))&&(a5 gw lh mb fz jj 0x2509ca33 9 [63,fy] Jd a6)))&&((((a5 jf pc gu ig 16 16 12 [] Fx ds)&&(a5 fs gi gu fp 16 16 11 [] Fy fm))&&(a5 fs gi gu fp 16 17 11 [fq] Fz ej))&&(a5 fs gi gu fp 16 18 11 [fv,fq] Ga et)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a5 qy 67108866 6476029956 4095 16 16 5 [] Gb dq)&&(a5 pv 2097161 1363972 nm 0 0 4 [] Gc ej))&&(a5 ja il ji gc 16 16 10 [] Ge eg))&&(a5 fs gi gu fp 16 16 11 [ga,fv,fq] Gf eg))&&((((a5 fs gi gu fp 16 18 11 [fw,ga,fv,fq] Gg eu)&&(a5 ju rm rk ke 0 0 6 [] Gh dq))&&(a5 jf pc gu ig 16 16 12 [] Gj dw))&&(a5 fs gi gu fp 16 17 11 [] Gk fo)))&&((((a5 fs gi gu fp 16 17 11 [fq] Gl ei)&&(a5 jv qg qx gc 16 16 10 [] Gn fc))&&(a5 fs gi gu fp 16 16 11 [fv,fq] Go fc))&&(a5 fs gi gu fp 16 17 11 [ga,fv,fq] Gp es)))&&((((a5 ir mr rc gl 528 595 8 [] Gq eu)&&(a5 jv qg qx gc 16 16 9 [] If dv))&&(a5 jv qg qx gc 16 16 9 [fv] Ig a6))&&(a5 jf pc gu ig 16 16 12 [] Gt dy)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 fs gi gu fp 16 17 11 [ft] Gu fk)&&(a5 gj gi ic fu 16 16 12 [] Gw dz))&&(a5 iz py rd kf 528 594 7 [] Gx fd))&&(a5 kc py 809865216 gz 16 16 8 [] Gy fd))&&((((a5 fs gi gu fp 16 18 11 [ft] Gz ey)&&(a5 gj gi ic fu 16 16 12 [] Hb ea))&&(a5 gw lh mb fz 16 17 10 [] Hc et))&&(a5 gw lh mb fz 16 16 10 [fy] Hd en)))&&((((a5 gw lh mb fz 16 16 10 [gm,fy] He ek)&&(a5 gw lh mb fz 16 16 10 [63,gm,fy] Hy fl))&&(a5 qB lh 844492820 ph 16 16 11 [] Hf ed))&&(a5 lg lm nq lw kz 19026 7 [] Hg ej)))&&((((a5 ia lu oh gy 16 16 10 [] Hi ei)&&(a5 ia lu oh gy 528 528 10 [] Hj dr))&&(a5 ia lu oh gy 16 16 10 [gb,ft] Hl ee))&&(a5 ia lu oh gy 16 16 10 [gm,gb,ft] Hm eo)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma O3:((((a5 pV lu 25535049748 pA 16 16 11 [] Ho dv)&&(a5 ov 2097993 1310724 nm 0 0 4 [] Hp ec))&&(a5 rf 220202825 273940500 ke kh 0x94a52 7 [] Hq ec))&&(a5 qN 134352554 838967312 gl 16 16 8 [] Hr ec))=true:=by decide +kernel
lemma s0:c9 io 5:=r5 (O (I (I j2))) a3 (I (I p7))
lemma s1:c9 ob 5:=e6 (Z (O (I (I (I a9)))) (d6 s0))
lemma g8:c9 iz 5:=e6 (Z (N (I (I (I a9)))) (d6 s0))
lemma Ac:c9 oa 5:=e6 (Z (O (H (I (I a9)))) (d6 s0))
lemma Ad:c9 nz 5:=e6 (Z (N (H (I (I a9)))) (d6 s0))
lemma Nm:c9 np 5:=e6 (Z (O (G (I (I a9)))) (d6 s0))
lemma oR:c9 47983017984 5:=e6 (Z (N (G (I (I a9)))) (d6 s0))
lemma u4:c9 ii 5:=r5 (N (I (I j2))) a3 (H (I p7))
lemma A8:c9 jh 5:=e6 (Z (O (F (I (I a9)))) (d6 u4))
lemma P6:c9 ot 5:=e6 (Z (N (F (I (I a9)))) (d6 u4))
lemma C2:c9 mt 6:=r5 (O (H (I j2))) (J s0 a3) (G (I p7))
lemma Z0:c9 mh 5:=e6 (Z (O (I (H (I a9)))) (d6 u4))
lemma J4:c9 mi 5:=e6 (Z (N (I (H (I a9)))) (d6 s0))
lemma F0:c9 kp 5:=e6 (Z (O (H (H (I a9)))) (d6 u4))
lemma r4:c9 lf 3:=r5 (N (H (I j2))) a3 (F (I p7))
lemma Mq:c9 ru 4:=r5 (O (G (I j2))) (J r4 a3) (I (H p7))
lemma Mr:c9 md 3:=r5 (N (G (I j2))) a3 (H (H p7))
lemma J5:c9 jw 6:=r5 (O (F (I j2))) (J u4 a3) (G (H p7))
lemma Z2:c9 pE 3:=r5 (N (F (I j2))) a3 (F (H p7))
lemma oD:c9 it 3:=e6 (Z (N (H (H (I a9)))) (d6 Z2))
lemma x6:c9 jr 4:=r5 (O (I (H j2))) (J oD a3) (I (G p7))
lemma t0:c9 je 6:=r5 (N (I (H j2))) (J s0 (J r4 (J x6 a3))) (H (G p7))
lemma oA:c9 562434048 3:=e6 (Z (O (G (H (I a9)))) (d6 Mr))
lemma o6:U it dq 4:=c7 (O (H (H j2))) a3 (G (G p7))
lemma oC:U it dr 4:=Z (N (G (H (I a9)))) o6
lemma A7:U io dr 6:=c7 (N (H (H j2))) (J oC a3) (F (G p7))
lemma E6:U jc dr 7:=c7 (O (G (H j2))) (J A7 a3) (I (F p7))
lemma Y1:U je ea 7:=Z (O (F (H (I a9)))) E6
lemma mH:V gx ea 8 []:=c5 (c0 (I (I b9)) (I (I (I e8)))) (J Y1 a3) (H (F p7))
lemma B9:U mu dq 4:=c7 (N (G (H j2))) a3 (G (F p7))
lemma Xu:U 51130368 dr 4:=Z (N (F (H (I a9)))) B9
lemma E4:U ii dr 6:=c7 (O (F (H j2))) (J Xu a3) (F (F p7))
lemma O9:U ii dz 6:=Z (O (I (G (I a9)))) E4
lemma nP:V gx dz 8 [fw]:=c5 (c0 (I (I b9)) (H (I (I e8)))) (J (b3 4031 s0) (J (b3 4031 J4) (J O9 a3))) (I (I p8))
lemma Y8:U mh ed 6:=Z (N (I (G (I a9)))) E4
lemma P0:U kp ed 6:=Z (O (H (G (I a9)))) E4
lemma nX:V gx ed 8 [gf,fw]:=c5 (c0 (I (I b9)) (G (I (I e8)))) (J Y8 (J P0 a3)) (H (I p8))
lemma nY:V gx a6 8 [gf,fw,ga]:=c5 (c0 (I (I b9)) (F (I (I e8)))) (J (d6 s1) (J (d6 u4) (J (d6 s0) (J (d6 Z0) (J (d6 J4) (J (d6 F0) (J (d6 J5) (J (d6 t0) (J (d6 oA) a3))))))))) (G (I p8))
lemma nQ:V gx a6 8 [gf,fw]:=d5 ga (N (H (G (I a9)))) nX (d4 (O (G (G (I a9)))) nY)
lemma mI:V gx a6 8 [fw]:=d5 gf (N (G (G (I a9)))) nP (d4 (O (F (G (I a9)))) nQ)
lemma mJ:V gx a6 8 []:=d5 fw (N (F (G (I a9)))) mH (d4 (O (I (F (I a9)))) mI)
lemma y5:c9 gx 8:=e6 (l5 mJ)
lemma J6:c9 jp 8:=e6 (Z (N (I (F (I a9)))) (d6 y5))
lemma oB:U px dr 4:=Z (O (H (F (I a9)))) o6
lemma Z1:U lg dr 7:=c7 (N (F (H j2))) (J oB (J A7 a3)) (F (I p8))
lemma Ms:U lr ef 7:=Z (N (H (F (I a9)))) Z1
lemma x5:c9 ln 3:=e6 (Z (O (G (F (I a9)))) (d6 r4))
lemma J7:c9 kl 4:=e6 (Z (N (G (F (I a9)))) (d6 x6))
lemma Z3:U nj ds 6:=c7 (O (I (G j2))) (J (b3 4091 J7) (J (b3 4091 x5) a3)) (I (H p8))
lemma oE:U nj du 6:=Z (O (F (F (I a9)))) Z3
lemma P3:c9 pw 4:=e6 (Z (N (F (F (I a9)))) (d6 x6))
lemma F1:c9 kr 4:=e6 (Z (O (I (I (H a9)))) (d6 x6))
lemma oF:c9 lg 6:=e6 (Z (N (I (I (H a9)))) (d6 C2))
lemma J8:c9 oe 7:=r5 (N (I (G j2))) (J t0 (J P3 (J F1 (J oF a3)))) (H (H p8))
lemma Mt:c9 nf 7:=e6 (Z (O (H (I (H a9)))) (d6 J8))
lemma Mu:c9 mg 4:=e6 (Z (N (H (I (H a9)))) (d6 x6))
lemma Mv:c9 oU 3:=e6 (Z (O (G (I (H a9)))) (d6 r4))
lemma F2:c9 kk 3:=e6 (Z (N (G (I (H a9)))) (d6 r4))
lemma P4:c9 oT 7:=r5 (O (H (G j2))) (J J5 (J J7 (J u4 (J Mu (J Mv (J F2 a3)))))) (G (H p8))
lemma Mw:c9 nt 3:=e6 (Z (O (F (I (H a9)))) (d6 r4))
lemma lN:c9 oz 3:=e6 (Z (N (F (I (H a9)))) (d6 F2))
lemma w7:U im ds 6:=c7 (N (H (G j2))) (J (b3 4091 F1) (J (b3 4091 Mw) (J (b3 4091 lN) a3))) (F (H p8))
lemma Z4:U lz du 6:=Z (O (I (H (H a9)))) w7
lemma Z5:U pM du 6:=Z (N (I (H (H a9)))) w7
lemma oG:U rp ds 5:=c7 (O (G (G j2))) (J (b3 4091 x6) a3) (I (G p8))
lemma Mx:U qO du 5:=Z (O (H (H (H a9)))) oG
lemma I5:U kl dt 5:=c7 (N (G (G j2))) (J (b3 3070 Z2) a3) (H (G p8))
lemma O7:U jc dt 7:=c7 (O (F (G j2))) (J I5 a3) (G (G p8))
lemma W4:U kc el 7:=Z (N (H (H (H a9)))) O7
lemma lW:V jt el 9 []:=c5 (c0 (H (I b9)) (I (H (I e8)))) (J W4 a3) (F (G p8))
lemma x4:U kk dt 4:=c7 (N (F (G j2))) a3 (I (F p8))
lemma Ka:U ri dt 4:=Z (O (G (H (H a9)))) x4
lemma Zj:U mg dt 5:=Z (N (G (H (H a9)))) I5
lemma Zk:U oU dt 4:=Z (O (F (H (H a9)))) x4
lemma I7:U kd dt 7:=c7 (O (I (F j2))) (J Ka (J Zj (J Zk a3))) (H (F p8))
lemma nL:V jt dt 9 [fy]:=c5 (c0 (H (I b9)) (H (H (I e8)))) (J I7 a3) (G (F p8))
set_option maxHeartbeats 0 in
lemma Wv:a5 jt rn qR gy pJ 0x9ca518ca95 9 [63,fy] Iw du=true:=by decide +kernel
lemma nM:V jt du 9 [63,fy]:=c5 (c0 (H (I b9)) (G (H (I e8)))) (J (b3 3071 x5) (J (b3 3071 J7) (J oE (J (b3 3071 Mt) (J (b3 3071 P4) (J Z4 (J Z5 (J Mx a3)))))))) Wv
lemma lX:V jt du 9 [fy]:=d5 63 (N (F (H (H a9)))) nL (d4 (O (I (G (H a9)))) nM)
lemma lY:V jt du 9 []:=d5 fy (N (I (G (H a9)))) lW (d4 (O (H (G (H a9)))) lX)
lemma Z6:U jt du 9:=l5 lY
lemma F3:c9 jc 6:=e6 (Z (N (H (G (H a9)))) (d6 t0))
lemma My:c9 jx 7:=r5 (N (I (F j2))) (J C2 (J F3 a3)) (F (F p8))
lemma oH:U kd du 6:=Z (O (G (G (H a9)))) w7
lemma Z7:U pg ds 6:=Z (N (G (G (H a9)))) w7
lemma Mz:U qq ds 6:=Z (O (F (G (H a9)))) w7
lemma Na:c9 rl 4:=e6 (Z (N (F (G (H a9)))) (d6 Mq))
lemma Nb:c9 rg 3:=e6 (Z (O (I (F (H a9)))) (d6 r4))
lemma C3:U ju ds 6:=c7 (O (H (F j2))) (J (b3 4091 Nb) (J (b3 4091 x5) (J (b3 4091 Na) a3))) (I (I p9))
lemma Nc:U nr ds 6:=Z (N (I (F (H a9)))) C3
lemma Nd:U pO ds 5:=c7 (N (H (F j2))) (J (b3 4091 P3) (J (b3 4091 x6) a3)) (H (I p9))
lemma Nf:U ms ds 7:=c7 (O (G (F j2))) (J (b3 4091 x6) (J Z7 (J Nd a3))) (G (I p9))
lemma Ng:c9 pv 3:=e6 (Z (O (H (F (H a9)))) (d6 r4))
lemma Lo:U im ee 7:=Z (N (H (F (H a9)))) I7
lemma mB:V gq ee 9 []:=c5 (c0 (G (I b9)) (F (H (I e8)))) (J Lo a3) (F (I p9))
set_option maxHeartbeats 0 in
lemma Wt:a5 gq og oj fz iy 0x2b194a5294694 9 [fv] Ib ds=true:=by decide +kernel
lemma mC:V gq ds 9 [fv]:=c5 (c0 (G (I b9)) (I (G (I e8)))) (J (b3 4091 F1) (J (b3 4091 P3) (J (b3 4091 J8) (J (b3 4091 t0) (J w7 (J Z7 (J Mz (J Nc (J Nf (J (b3 4091 Ng) a3)))))))))) Wt
lemma mD:V gq ds 9 []:=d5 fv (O (G (F (H a9)))) mB (d4 (N (G (F (H a9)))) mC)
lemma Nh:U gq ds 9:=l5 mD
lemma Z8:U jo du 9:=Z (O (F (F (H a9)))) Nh
lemma P5:U pp dv 4:=Z (N (F (F (H a9)))) o6
lemma oI:c9 pu 3:=e6 (Z (O (I (I (G a9)))) (d6 Z2))
lemma w8:U kq dq 5:=c7 (N (G (F j2))) (J (b3 4094 oI) a3) (I (H p9))
lemma Z9:U pd dq 5:=Z (N (I (I (G a9)))) w8
lemma oJ:U qf dq 5:=c7 (O (F (F j2))) (J Z9 a3) (H (H p9))
lemma Ni:U qs dv 5:=Z (O (H (I (G a9)))) oJ
lemma oK:c9 ip 6:=e6 (Z (N (H (I (G a9)))) (d6 J5))
lemma oL:c9 ku 6:=e6 (Z (O (G (I (G a9)))) (d6 J5))
lemma oM:c9 119275520 3:=e6 (Z (N (G (I (G a9)))) (d6 Mr))
lemma oN:c9 ro 4:=r5 (N (F (F j2))) (J oM a3) (G (H p9))
lemma oO:c9 596377635 4:=e6 (Z (O (F (I (G a9)))) (d6 oN))
lemma F5:U jw dq 7:=c7 (O (I (I j3))) (J w8 (J (b3 4094 oO) a3)) (F (H p9))
lemma Ko:U ku dq 7:=Z (N (F (I (G a9)))) F5
lemma nE:V ix dq 7 []:=c5 (c0 (F (I b9)) (H (G (I e8)))) (J Ko a3) (I (G p9))
lemma nF:V ix a6 7 [63]:=c5 (c0 (F (I b9)) (G (G (I e8)))) (J (d6 oK) (J (d6 oL) a3)) (H (G p9))
lemma nG:V ix a6 7 []:=d5 63 (O (I (H (G a9)))) nE (d4 (N (I (H (G a9)))) nF)
lemma Aa:c9 ix 7:=e6 (l5 nG)
lemma F4:U mm dv 4:=Z (O (H (H (G a9)))) o6
lemma Ab:U ip dv 7:=Z (N (H (H (G a9)))) F5
lemma Nj:U gh dv 8:=c7 (c0 (I (H b9)) (F (G (I e8)))) (J (b3 3583 F1) (J (b3 3583 g8) (J F4 (J Ab a3)))) (G (G p9))
lemma Ya:U 704815146 dq 5:=Z (O (G (H (G a9)))) w8
set_option maxHeartbeats 0 in
lemma Vv:a5 jl qj 2717949952 gz 16 17 7 [] Df dq=true:=by decide +kernel
lemma u0:U jl dq 7:=c7 (N (I (I j3))) (J Ya a3) Vv
lemma mY:V ja eo 9 []:=c5 (c0 (H (H b9)) (I (F (I e8)))) (J (c4 (N (G (H (G a9)))) P5) (J (c4 (N (G (H (G a9)))) Ni) (J (b3 3582 Aa) (J (c4 (N (G (H (G a9)))) Nj) (J (c4 (O (F (H (G a9)))) u0) a3))))) (F (G p9))
lemma mZ:V ja dv 9 [63]:=c5 (c0 (H (H b9)) (H (F (I e8)))) (J P5 (J Ni (J (b3 3583 Aa) (J Nj a3)))) (I (F p9))
lemma nA:V ja dv 9 []:=d5 63 (N (F (H (G a9)))) mY (d4 (N (I (H (G a9)))) mZ)
lemma oP:U ja dv 9:=l5 nA
lemma Wz:U iz ef 6:=Z (O (I (G (G a9)))) A7
lemma Xa:V gg ef 10 []:=c5 (c0 (G (H b9)) (G (F (I e8)))) (J Ms (J Wz a3)) (H (F p9))
lemma Xb:V gg du 10 [fq]:=c5 (c0 (G (H b9)) (F (F (I e8)))) (J Z8 (J Z6 a3)) (G (F p9))
lemma Xc:U jx dt 8:=c7 (O (H (I j3))) (J O7 a3) (F (F p9))
lemma Xd:U jb es 8:=Z (N (I (G (G a9)))) Xc
lemma Xe:V gg es 10 [fx,fq]:=c5 (c0 (G (H b9)) (I (I (H e8)))) (J Xd a3) (I (I q0))
lemma V8:U jr dq 5:=c7 (N (H (I j3))) (J o6 a3) (H (I q0))
lemma Xf:U mg ef 5:=Z (O (H (G (G a9)))) V8
lemma Xg:U pt ef 4:=Z (N (H (G (G a9)))) B9
lemma Ji:U kd fb 7:=c7 (O (G (I j3))) (J (c4 (O (G (G (G a9)))) Xf) (J (c4 (O (G (G (G a9)))) Xg) a3)) (G (I q0))
lemma Jj:U im eg 7:=Z (N (G (G (G a9)))) Ji
lemma Xh:U qr eg 8:=c7 (N (G (I j3))) (J Jj a3) (F (I q0))
lemma Xi:V gg eg 10 [ft,fx,fq]:=c5 (c0 (G (H b9)) (H (I (H e8)))) (J Xh a3) (I (H q0))
lemma C0:U mv dq 4:=c7 (O (F (I j3))) a3 (H (H q0))
lemma Xj:U 553785408 ds 4:=Z (O (F (G (G a9)))) C0
lemma Xk:U rb ds 5:=c7 (N (F (I j3))) (J Xj a3) (G (H q0))
lemma Xl:U 43631411200 ds 5:=Z (N (F (G (G a9)))) Xk
lemma Lq:c9 qb 6:=e6 (Z (O (I (F (G a9)))) (d6 t0))
lemma P2:c9 lq 6:=e6 (Z (N (I (F (G a9)))) (d6 Lq))
lemma V9:U gh ds 8:=c7 (c0 (I (H b9)) (G (I (H e8)))) (J (b3 4091 g8) (J (b3 4091 u4) (J w7 (J (b3 4091 F1) (J Xl (J (b3 4091 P2) a3)))))) (F (H q0))
lemma Jk:U ja ds 9:=c7 (c0 (H (H b9)) (F (I (H e8)))) (J V9 a3) (I (G q0))
lemma Xm:V gg em 10 [fy,ft,fx,fq]:=c5 (c0 (G (H b9)) (I (H (H e8)))) (J (c4 (O (H (F (G a9)))) Jk) a3) (H (G q0))
lemma Xn:V gg ev 10 [gm,fy,ft,fx,fq]:=c5 (c0 (G (H b9)) (H (H (H e8)))) (J (c4 (N (H (F (G a9)))) F5) a3) (G (G q0))
lemma O8:U jq ea 4:=Z (O (G (F (G a9)))) C0
lemma I6:c9 jb 7:=e6 (Z (N (G (F (G a9)))) (d6 My))
lemma E3:c9 ml 4:=e6 (Z (O (F (F (G a9)))) (d6 x6))
lemma W0:U jz dr 4:=Z (N (F (F (G a9)))) o6
lemma W1:U jq dr 4:=Z (O (I (I (F a9)))) o6
lemma Km:U ni dr 4:=Z (N (I (I (F a9)))) o6
lemma J0:U ip eh 8:=c7 (O (I (H j3))) (J (c4 (O (H (I (F a9)))) W0) (J (c4 (O (H (I (F a9)))) W1) (J (c4 (O (H (I (F a9)))) Km) a3))) (F (G q0))
lemma nB:V gh eh 9 []:=c5 (c0 (I (H b9)) (G (H (H e8)))) (J J0 a3) (I (F q0))
lemma Xw:U jh dr 6:=Z (N (H (I (F a9)))) E4
lemma Jl:U ip dr 7:=c7 (N (I (H j3))) (J W0 (J W1 (J Xw a3))) (H (F q0))
lemma Kg:U iz dr 6:=Z (O (G (I (F a9)))) A7
lemma X6:U md dr 4:=c7 (O (H (H j3))) a3 (G (F q0))
lemma iQ:U 35995779072 dr 4:=Z (N (G (I (F a9)))) X6
lemma iR:U 35987263488 dr 4:=Z (O (F (I (F a9)))) X6
lemma iS:U lq dr 7:=Z (N (F (I (F a9)))) E6
lemma nC:V gh dr 9 [fv]:=c5 (c0 (I (H b9)) (F (H (H e8)))) (J W1 (J Jl (J E4 (J Kg (J iQ (J iR (J iS a3))))))) (F (F q0))
lemma nD:V gh dr 9 []:=d5 fv (O (I (H (F a9)))) nB (d4 (N (G (F (H a9)))) nC)
lemma Y9:U gh dr 9:=l5 nD
lemma mT:V gg ey 10 [63,gm,fy,ft,fx,fq]:=c5 (c0 (G (H b9)) (I (G (H e8)))) (J (b3 3951 u4) (J (c4 (N (I (H (F a9)))) O8) (J (b3 3951 I6) (J (b3 3951 E3) (J (c4 (O (H (H (F a9)))) Y9) a3))))) (I (I q1))
lemma mU:V gg ea 10 [63,gm,fy,gb,ft,fx,fq]:=c5 (c0 (G (H b9)) (H (G (H e8)))) (J (b3 3967 u4) (J O8 (J (b3 3967 I6) (J (b3 3967 E3) a3)))) (H (I q1))
lemma Xo:V gg ea 10 [63,gm,fy,ft,fx,fq]:=d5 gb (N (H (H (F a9)))) mT (d4 (O (G (H (F a9)))) mU)
lemma Xp:V gg ea 10 [gm,fy,ft,fx,fq]:=d5 63 (N (G (H (F a9)))) Xn (d4 (O (F (H (F a9)))) Xo)
lemma Xq:V gg ea 10 [fy,ft,fx,fq]:=d5 gm (N (F (H (F a9)))) Xm (d4 (O (I (G (F a9)))) Xp)
lemma Xr:V gg ea 10 [ft,fx,fq]:=d5 fy (N (I (G (F a9)))) Xi (d4 (O (H (G (F a9)))) Xq)
lemma Xs:V gg ea 10 [fx,fq]:=d5 ft (N (H (G (F a9)))) Xe (d4 (O (G (G (F a9)))) Xr)
lemma Xt:V gg dv 10 [fw,fx,fq]:=c5 (c0 (G (H b9)) (G (G (H e8)))) (J oP a3) (G (I q1))
lemma Xv:U qQ dz 7:=c7 (N (H (H j3))) (J O9 a3) (F (I q1))
lemma Jm:U ku dz 7:=Z (N (G (G (F a9)))) Jl
lemma Xx:V gg dz 10 [fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (F (G (H e8)))) (J Xv (J Jm a3)) (I (H q1))
lemma E5:U jz dy 4:=Z (O (F (G (F a9)))) o6
lemma mK:V gh ei 8 []:=c5 (c0 (I (H b9)) (I (F (H e8)))) (J (b3 3551 A8) (J (b3 3551 E3) (J (c4 (N (F (G (F a9)))) E5) (J (b3 3551 P2) (J (c4 (O (I (F (F a9)))) Ab) a3))))) (H (H q1))
lemma Lh:U jh dz 6:=Z (N (I (F (F a9)))) E4
lemma nR:V gh ep 8 [fv]:=c5 (c0 (I (H b9)) (H (F (H e8)))) (J (b3 3999 A8) (J (b3 3999 E3) (J (c4 (O (H (F (F a9)))) E5) (J (b3 3999 P2) (J (c4 (N (H (F (F a9)))) Lh) a3))))) (G (H q1))
lemma nS:V gh dy 8 [gf,fv]:=c5 (c0 (I (H b9)) (G (F (H e8)))) (J (b3 4063 A8) (J (b3 4063 E3) (J E5 (J (b3 4063 P2) a3)))) (F (H q1))
lemma mL:V gh dy 8 [fv]:=d5 gf (O (G (F (F a9)))) nR (d4 (N (G (F (F a9)))) nS)
lemma mM:V gh dy 8 []:=d5 fv (O (F (F (F a9)))) mK (d4 (N (G (F (H a9)))) mL)
lemma W2:U gh dy 8:=l5 mM
lemma Xy:U ja dy 9:=c7 (c0 (H (H b9)) (F (F (H e8)))) (J W2 a3) (I (G q1))
lemma Xz:V gg dy 10 [gf,fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (I (I (G e8)))) (J Xy a3) (H (G q1))
lemma Yb:U iw dq 8:=c7 (O (G (H j3))) (J B9 (J (b3 4094 P6) (J (b3 4094 Ac) (J u0 a3)))) (G (G q1))
lemma Jn:U gh dw 8:=Z (N (F (F (F a9)))) Yb
lemma Yc:V gg dw 10 [ft,gf,fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (H (I (G e8)))) (J Jn a3) (F (G q1))
lemma W3:c9 lr 6:=e6 (Z (O (I (I (I a7)))) (d6 C2))
lemma lU:V gg dq 10 [fy,ft,gf,fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (G (I (G e8)))) (J u0 a3) (I (F q1))
lemma nJ:V gg ds 10 [63,fy,ft,gf,fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (F (I (G e8)))) (J Jk a3) (H (F q1))
set_option maxHeartbeats 0 in
lemma Wu:a5 gg il jm fp kz 20052 10 [63,gm,fy,ft,gf,fw,fv,fx,fq] Iu a6=true:=by decide +kernel
lemma nK:V gg a6 10 [63,gm,fy,ft,gf,fw,fv,fx,fq]:=c5 (c0 (G (H b9)) (I (H (G e8)))) (J (d6 A8) (J (d6 Mt) (J (d6 W3) a3))) Wu
lemma lV:V gg a6 10 [63,fy,ft,gf,fw,fv,fx,fq]:=d5 gm (N (I (I (I a7)))) nJ (d4 (O (H (I (I a7)))) nK)
lemma Yd:V gg a6 10 [fy,ft,gf,fw,fv,fx,fq]:=d5 63 (O (I (H (G a9)))) lU (d4 (N (H (I (I a7)))) lV)
lemma Ye:V gg a6 10 [ft,gf,fw,fv,fx,fq]:=d5 fy (O (G (I (I a7)))) Yc (d4 (N (G (I (I a7)))) Yd)
lemma Yf:V gg a6 10 [gf,fw,fv,fx,fq]:=d5 ft (O (F (I (I a7)))) Xz (d4 (N (F (I (I a7)))) Ye)
lemma Yg:V gg a6 10 [fw,fv,fx,fq]:=d5 gf (N (G (G (I a9)))) Xx (d4 (O (I (H (I a7)))) Yf)
lemma Yh:V gg a6 10 [fw,fx,fq]:=d5 fv (N (I (H (I a7)))) Xt (d4 (O (H (H (I a7)))) Yg)
lemma Yi:V gg a6 10 [fx,fq]:=d5 fw (N (F (G (I a9)))) Xs (d4 (N (H (H (I a7)))) Yh)
lemma Yj:V gg a6 10 [fq]:=d5 fx (O (G (H (I a7)))) Xb (d4 (N (G (H (I a7)))) Yi)
lemma Yk:V gg a6 10 []:=d5 fq (O (F (H (I a7)))) Xa (d4 (N (F (H (I a7)))) Yj)
lemma Yl:c9 gg 10:=e6 (l5 Yk)
lemma fS:c9 50175934464 6:=e6 (Z (O (I (G (I a7)))) (d6 J5))
lemma lI:c9 41449687424 6:=e6 (Z (N (I (G (I a7)))) (d6 fS))
def V1:List E:=[⟨63,0xfffffffffffff0000000000000000ffff,0x1801800c0100600300180300600060020006001000c003000000000000000000800000008406c63,0xfffffffffffff0000000000000000939c,0x1801800c0100600300180300600060020006001000c003fffffffffffff0000080000000840939c,0x1801800c0100600300180300600060020006001000c003000000000000000000800000008400000,0x400080000042108020,0,0x400080000042108020,0x2108021004210800000401⟩,⟨4032,jy,0,jy,jy,0,qJ,0,qJ,0x100000080010000000000⟩,⟨0x3f000,0xffe000000000000000000000000000000000000000000007e00000000,0x3e01e00f01e07807c01e03c00000f803c007801e00f003c007c00f00f00f0044102020be14891084,0xffe000000000000000000000000000000000000000000004000000000,0x3e01e00f01e07807c01e03cffe00f803c007801e00f003c007c00f00f00f0044102020c014891084,0x3e01e00f01e07807c01e03c00000f803c007801e00f003c007c00f00f00f00441020208014891084,0x20080210840000001,0,0x20080210840000001,0x2108401004000002108420⟩,⟨0xfc0000,0x1fffffffff00000000000000000000000000000000000000000001fff8000000000,0x1c00e007006018000000000003807000c0038006007000c003800700700300000204fc70021020008,0x1fffffffff000000000000000000000000000000000000000000010388000000000,0x1c00e0070060181fffffffff03807000c0038006007000c0038007007003000002050388021020008,0x1c00e007006018000000000003807000c0038006007000c0038007007003000002040000021020008,rv,0,rv,0x2100401084210040008021⟩,⟨0x3f000000,0x7fffffffe0000000000000000000000000000000000000000000000003fffe0000000000000,0x6007000000000001800e00c00c018003001c0038018007000c003801801c00839c390084140108100,0x7fffffffe000000000000000000000000000000000000000000000000063c60000000000000,0x6007007fffffffe1800e00c00c018003001c0038018007000c003801801c008063c70084140108100,0x6007000000000001800e00c00c018003001c0038018007000c003801801c008000010084140108100,qI,0,qI,0x8421084210842108421⟩,⟨0xfc0000000,0x7fffff8000000000000000000000000000000000000000000000000000000ffc00000000000000000,0x780380e01e00f00700f01e001c01e001c00e003800f003c00e00e00f7820400100082240210,0x7fffff800000000000000000000000000000000000000000000000000000008400000000000000000,0x7ffffff80380e01e00f00700f01e001c01e001c00e003800f003c00e00e0008420400100082240210,0x780380e01e00f00700f01e001c01e001c00e003800f003c00e00e0000020400100082240210,qG,0,qG,0x21080200842100000⟩,⟨0x41041041,0xffe000000000000000000000000000003fff0000000000fff000007e000000007001f,0x420220910a200020410210410821084442088422211000010844112110001080046241020007001c,0xffe000000000000000000000000000003fff0000000000fff00000380000000000003,0x420220910a2ffe204102104108210844420884222113fff1084411211fff10800382410200000003,0x420220910a2000204102104108210844420884222110000108441121100010800002410200000000,rx,0,rx,0x2100421004210040100021⟩,⟨0x82082082,0x7ff00000000000000000fffc0000000000fff000000000001f80003803e0,0x204104102104208488224000240481090844108840000904240888200024121084080188400380380,0x7ff00000000000000000fffc0000000000fff00000000000070000000060,0x2041041021042084882247ff24048109084410884fffc9042408882fff24121084080070400000060,0x204104102104208488224000240481090844108840000904240888200024121084080000400000000,qM,0,qM,0x108401084210840000000⟩,⟨0x104104104,0x3ff00000000000000000000000001fff000000000000000000000003f800000003c00000,0x88848a24400492811408a09412822309281220004225049411102442241242023804820803c02421,0x3ff00000000000000000000000001fff000000000000000000000001c000000000000000,0x88848a247ff492811408a0941282230928123fff422504941110244224124201c004820800002421,0x88848a24400492811408a09412822309281220004225049411102442241242000004820800002421,qK,0,qK,0x108020084210802008401⟩,⟨0x208208208,0x7fffffc00000000fff8000000000001fffe00000000000003fff00000007fc0001e00004001c00,0x10000000008020020000010000004002000000080040010002000000400400440000201004001000,0x7fffffc00000000fff8000000000001fffe00000000000003fff00000007b80001c00000000c00,0x107fffffc08020020fff8100000040021fffe00800400100023fff00400407b80001c01000000c00,0x10000000008020020000010000004002000000080040010002000000400400000000001000000000,rr,0,rr,0x2008401000000002108420⟩,⟨0x410410410,0x1ffe000000000000000000000000000000000000000f8000000,0x521291448a519451428514628a514840010a451518c8a2a28a421488c88a8841081090420f8004842,0x1ffe00000000000000000000000000000000000000000000000,0x521291448a519451428514628a51485fff0a451518c8a2a28a421488c88a884108109042000004842,0x521291448a519451428514628a514840010a451518c8a2a28a421488c88a884108109042000004842,rq,0,rq,0x2000021000000000000000⟩,⟨0x820820820,0x7ff800000000001fff000000ffffffe00000000000000000fffc000000000f800001e007f0000e000,0x400000000000000080080000000020010002001000400000020010010008210210004100008000,0x7ff800000000001fff000000ffffffe00000000000000000fffc000000000f000000e003e00006000,0x7ffc00000000001fff080080ffffffe20010002001000400fffc200100100f021020e003e00006000,0x400000000000000080080000000020010002001000400000020010010000210200000000000000,qH,0,qH,0x21084200842108421⟩]
set_option maxHeartbeats 0 in
lemma Vd:V1=m1 b5 kt Di (B 4095):=by decide +kernel
abbrev Vo:=E0 b5 kt ic fr gn
abbrev V3:List i8:=[⟨0,Nat.sub qF (g1 V1),V1⟩]
abbrev i3:=V3.flatMap (fun s=>m7 b5 fr gn 12 (true,s))
abbrev k5:=B7 b5 kt ic fr gn 12
abbrev o5:=B7 b5 kt ic fr gn 11
set_option maxHeartbeats 0 in
lemma Tx:(i3.take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ty:((i3.drop 1).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tz:((i3.drop 2).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ua:((i3.drop 3).take 6).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ub:((i3.drop 9).take 5).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uc:((i3.drop 14).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ud:((i3.drop 15).take 10).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ue:((i3.drop 25).take 5).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uf:((i3.drop 30).take 6).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ug:((i3.drop 36).take 1).all (k5)=true:=by decide +kernel
abbrev T1:=((i3.drop 37).take 1).flatMap (m7 b5 fr gn 11)
set_option maxHeartbeats 0 in
lemma Qr:(T1.take 16).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qs:(T1.drop 16).all (o5)=true:=by decide +kernel
lemma Rl:T1.all (o5)=true:=w9 Qr Qs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:((i3.drop 37).take 1).all (k5)=true:=A9 b5 kt ic fr gn 9 ((i3.drop 37).take 1) (by decide +kernel) Rl
abbrev T2:=((i3.drop 38).take 1).flatMap (m7 b5 fr gn 11)
set_option maxHeartbeats 0 in
lemma Qt:(T2.take 19).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qu:(T2.drop 19).all (o5)=true:=by decide +kernel
lemma Rm:T2.all (o5)=true:=w9 Qt Qu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:((i3.drop 38).take 1).all (k5)=true:=A9 b5 kt ic fr gn 9 ((i3.drop 38).take 1) (by decide +kernel) Rm
set_option maxHeartbeats 0 in
lemma Ta:((i3.drop 39).take 2).all (k5)=true:=by decide +kernel
abbrev N2:=((i3.drop 41).take 1).flatMap (m7 b5 fr gn 11)
set_option maxHeartbeats 0 in
lemma Qv:(N2.take 17).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qw:((N2.drop 17).take 7).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qx:(N2.drop 24).all (o5)=true:=by decide +kernel
lemma Rn:N2.all (o5)=true:=w9 Qv (h8 Qw Qx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:((i3.drop 41).take 1).all (k5)=true:=A9 b5 kt ic fr gn 9 ((i3.drop 41).take 1) (by decide +kernel) Rn
set_option maxHeartbeats 0 in
lemma Tc:((i3.drop 42).take 7).all (k5)=true:=by decide +kernel
abbrev N3:=((i3.drop 49).take 1).flatMap (m7 b5 fr gn 11)
set_option maxHeartbeats 0 in
lemma Qy:(N3.take 13).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Qz:((N3.drop 13).take 8).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ra:(N3.drop 21).all (o5)=true:=by decide +kernel
lemma Ro:N3.all (o5)=true:=w9 Qy (h8 Qz Ra)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:((i3.drop 49).take 1).all (k5)=true:=A9 b5 kt ic fr gn 9 ((i3.drop 49).take 1) (by decide +kernel) Ro
set_option maxHeartbeats 0 in
lemma Te:((i3.drop 50).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tf:((i3.drop 51).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tg:((i3.drop 52).take 4).all (k5)=true:=by decide +kernel
abbrev T3:=((i3.drop 56).take 1).flatMap (m7 b5 fr gn 11)
set_option maxHeartbeats 0 in
lemma Rb:(T3.take 24).all (o5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rc:(T3.drop 24).all (o5)=true:=by decide +kernel
lemma Rp:T3.all (o5)=true:=w9 Rb Rc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Th:((i3.drop 56).take 1).all (k5)=true:=A9 b5 kt ic fr gn 9 ((i3.drop 56).take 1) (by decide +kernel) Rp
set_option maxHeartbeats 0 in
lemma Ti:((i3.drop 57).take 10).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tj:((i3.drop 67).take 6).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tk:((i3.drop 73).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tl:((i3.drop 74).take 1).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tm:((i3.drop 75).take 8).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tn:((i3.drop 83).take 15).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma To:((i3.drop 98).take 2).all (k5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tp:(i3.drop 100).all (k5)=true:=by decide +kernel
lemma Vg:i3.all (k5)=true:=w9 Tx (h8 Ty (h8 Tz (h8 Ua (h8 Ub (h8 Uc (h8 Ud (h8 Ue (h8 Uf (h8 Ug (h8 Sy (h8 Sz (h8 Ta (h8 Tb (h8 Tc (h8 Td (h8 Te (h8 Tf (h8 Tg (h8 Th (h8 Ti (h8 Tj (h8 Tk (h8 Tl (h8 Tm (h8 Tn (h8 To Tp))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vw:V3.all (Vo 13)=true:=F7 b5 kt ic fr gn 10 V3 (by decide +kernel) Vg
lemma Ym:V b5 (B 4095) 13 (B 4095):=Nt Vd (c0 (O (F (H b9))) (H (H (G e8)))) (J (b3 4095 s1) (J (b3 4095 g8) (J (b3 4095 Ac) (J (b3 4095 Ad) (J (b3 4095 Nm) (J (b3 4095 oR) (J (b3 4095 A8) (J (b3 4095 P6) (J (b3 4095 C2) (J (b3 4095 J6) (J (b3 4095 y5) (J (b3 4095 lI) (J (b3 4095 Yl) (J (b3 4095 Lq) (J (b3 4095 F1) (J (b3 4095 P3) (J (b3 4095 Mq) (J (b3 4095 x5) a3)))))))))))))))))) Vw
lemma Yn:U re dr 8:=c7 (N (G (H j3))) (J Z1 (J E6 a3)) (G (F q1))
lemma Yo:U 1039401021 dr 8:=Z (O (H (G (I a7)))) Yn
lemma Yp:U lv dr 7:=Z (N (H (G (I a7)))) E6
lemma Yq:U nx dr 7:=Z (O (G (G (I a7)))) E6
lemma Yr:U kc dr 7:=Z (N (G (G (I a7)))) E6
lemma Jo:U ij fa 10:=c7 (c0 (N (F (H b9))) (G (H (G e8)))) (J (c4 (O (F (G (I a7)))) Yo) (J (c4 (O (F (G (I a7)))) Yp) (J (c4 (O (F (G (I a7)))) Yq) (J (c4 (O (F (G (I a7)))) Yr) a3)))) (F (F q1))
lemma Ys:V b5 fa 13 fa:=g3 f9 g4 (N (F (G (I a7)))) Jo
lemma Jp:U lv el 7:=Z (O (I (F (I a7)))) O7
lemma W5:c9 pN 6:=e6 (Z (N (I (F (I a7)))) (d6 t0))
lemma Jq:U ju du 6:=Z (O (H (F (I a7)))) C3
lemma lK:c9 352407573 3:=e6 (Z (N (H (F (I a7)))) (d6 F2))
set_option maxHeartbeats 0 in
lemma Vx:a5 ij mr pm fz ie 0x169ce52 10 [] Dm el=true:=by decide +kernel
lemma W6:U ij el 10:=c7 (c0 (N (F (H b9))) (F (H (G e8)))) (J W4 (J Jp (J (b3 3063 W5) (J (c4 (O (G (F (I a7)))) Jq) (J (b3 3063 lK) a3))))) Vx
lemma Jr:U pX fh 10:=Z (N (G (F (I a7)))) W6
lemma Yt:V gj fh 12 []:=c5 (c0 (I (G b9)) (I (G (G e8)))) (J Jr a3) (I (I q2))
lemma Yu:V gj el 12 [ft]:=c5 (c0 (I (G b9)) (H (G (G e8)))) (J W6 a3) (H (I q2))
lemma Js:U kv du 6:=Z (O (F (F (I a7)))) C3
lemma Yv:U kv ds 6:=Z (N (F (F (I a7)))) C3
lemma Yw:U ow ds 6:=Z (O (I (I (H a7)))) C3
lemma Jt:c9 oW 3:=e6 (Z (N (I (I (H a7)))) (d6 r4))
lemma Yx:U ql ds 8:=c7 (O (F (H j3))) (J w7 (J (b3 4091 J7) (J Z3 (J (b3 4091 x5) (J Yv (J Yw (J (b3 4091 Jt) a3))))))) (G (I q2))
lemma Yy:c9 426086400 3:=e6 (Z (O (H (I (H a7)))) (d6 r4))
lemma Yz:c9 443129856 3:=e6 (Z (N (H (I (H a7)))) (d6 r4))
lemma mV:V mj ds 8 []:=c5 (N (F (H j3))) (J (b3 4091 x5) (J (b3 4091 F3) (J (b3 4091 J8) (J (b3 4091 Jt) (J (b3 4091 Yz) (J Z3 (J C3 a3))))))) (F (I q2))
lemma mW:V mj a6 8 [gm]:=c5 (O (I (G j3))) (J (d6 F3) (J (d6 J8) a3)) (I (H q2))
lemma mX:V mj a6 8 []:=d5 gm (N (I (I (I a7)))) mV (d4 (O (G (I (H a7)))) mW)
lemma Ju:c9 mj 8:=e6 (l5 mX)
lemma W7:c9 pe 3:=e6 (Z (N (G (I (H a7)))) (d6 r4))
lemma W8:c9 nx 6:=e6 (Z (O (F (I (H a7)))) (d6 t0))
lemma Jv:c9 qa 6:=e6 (Z (N (F (I (H a7)))) (d6 t0))
lemma Jw:c9 kc 6:=e6 (Z (O (I (H (H a7)))) (d6 t0))
lemma Jx:c9 qD 6:=e6 (Z (N (I (H (H a7)))) (d6 t0))
lemma Za:c9 lv 6:=e6 (Z (O (H (H (H a7)))) (d6 t0))
lemma mE:V ij el 9 []:=c5 (c0 (N (F (H b9))) (G (G (G e8)))) (J Jp a3) (H (H q2))
lemma Zg:U 939753528 dt 5:=Z (N (H (H (H a7)))) I5
lemma Kb:U ln dt 4:=Z (O (G (H (H a7)))) x4
lemma Zh:U 834928689 dt 5:=Z (N (G (H (H a7)))) I5
lemma Kc:U nf dt 8:=c7 (N (I (G j3))) (J Zg (J Kb (J Zh a3))) (G (H q2))
lemma nN:V ij dt 9 [fy]:=c5 (c0 (N (F (H b9))) (F (G (G e8)))) (J Kc a3) (F (H q2))
set_option maxHeartbeats 0 in
lemma Ww:a5 ij mr pm fz pJ 0x94a52ad272 9 [63,fy] Iy du=true:=by decide +kernel
lemma nO:V ij du 9 [63,fy]:=c5 (c0 (N (F (H b9))) (I (F (G e8)))) (J Jq (J Mx (J (b3 3071 Mu) (J (b3 3071 x5) (J (b3 3071 W8) (J (b3 3071 W5) (J (b3 3071 Jw) (J (b3 3071 Jx) a3)))))))) Ww
lemma mF:V ij du 9 [fy]:=d5 63 (N (F (H (H a9)))) nN (d4 (O (I (G (H a9)))) nO)
lemma mG:V ij du 9 []:=d5 fy (N (I (G (H a9)))) mE (d4 (O (H (G (H a9)))) mF)
lemma Jy:U ij du 9:=l5 mG
set_option maxHeartbeats 0 in
lemma Wr:a5 ng me ma gc jj 0x251aca12 9 [] Hu ew=true:=by decide +kernel
lemma lR:V ng ew 9 []:=c5 (O (H (G j3))) (J (b3 3067 F3) (J (b3 3067 y5) (J (b3 3067 W8) (J (b3 3067 F2) (J (b3 3067 P4) (J (c4 (O (F (H (H a7)))) oH) a3)))))) Wr
lemma lS:V ng ds 9 [fx]:=c5 (N (H (G j3))) (J (b3 4091 F3) (J (b3 4091 y5) (J (b3 4091 W8) (J (b3 4091 F2) (J (b3 4091 P4) a3))))) (I (G q2))
lemma lT:V ng ds 9 []:=d5 fx (N (F (H (H a7)))) lR (d4 (O (I (G (H a7)))) lS)
lemma Zb:U ng ds 9:=l5 lT
lemma lJ:c9 oy 3:=e6 (Z (N (I (G (H a7)))) (d6 x5))
lemma lO:V iv el 9 []:=c5 (c0 (H (G b9)) (H (F (G e8)))) (J W4 a3) (H (G q2))
lemma nH:V iv fa 9 [fy]:=c5 (c0 (H (G b9)) (G (F (G e8)))) (J (c4 (O (F (G (I a7)))) Y9) a3) (G (G q2))
set_option maxHeartbeats 0 in
lemma Wx:a5 iv jg pf gc kh 0x94ab2 9 [fy,gb] Je ew=true:=by decide +kernel
lemma nV:V iv ew 9 [fy,gb]:=c5 (c0 (H (G b9)) (F (F (G e8)))) (J (c4 (O (F (H (H a7)))) Z5) (J (b3 3067 W7) (J (b3 3067 Jv) (J (c4 (O (H (G (H a7)))) w7) a3)))) Wx
lemma Zw:U 63265546240 du 7:=Z (N (H (G (H a7)))) Nf
lemma Ke:c9 qc 3:=e6 (Z (O (G (G (H a7)))) (d6 r4))
lemma Zx:c9 61069295616 4:=e6 (Z (N (G (G (H a7)))) (d6 x6))
lemma Zy:U 954433592 du 5:=Z (O (F (G (H a7)))) Nd
lemma Zz:U qC du 7:=c7 (O (G (G j3))) (J (b3 3071 Jx) (J (b3 3071 Za) (J Zy a3))) (F (G q2))
lemma aA:U 62174760960 du 7:=Z (N (F (G (H a7)))) Zz
lemma aB:c9 27263078400 3:=e6 (Z (O (I (F (H a7)))) (d6 r4))
set_option maxHeartbeats 0 in
lemma Wy:a5 iv jg pf gc oY 0x5634ac6529d6b2 9 [gm,fy,gb] Jf du=true:=by decide +kernel
lemma nW:V iv du 9 [gm,fy,gb]:=c5 (c0 (H (G b9)) (I (I (F e8)))) (J Z5 (J (b3 3071 Yy) (J (b3 3071 W7) (J (b3 3071 A8) (J (b3 3071 Jv) (J (b3 3071 Jw) (J Zw (J (b3 3071 Ke) (J (b3 3071 Zx) (J aA (J (b3 3071 aB) a3))))))))))) Wy
lemma nI:V iv du 9 [fy,gb]:=d5 gm (N (I (F (H a7)))) nV (d4 (O (H (F (H a7)))) nW)
lemma lP:V iv du 9 [fy]:=d5 gb (N (H (F (H a7)))) nH (d4 (O (G (F (H a7)))) nI)
lemma lQ:V iv du 9 []:=d5 fy (N (I (G (H a9)))) lO (d4 (O (H (G (H a9)))) lP)
lemma X0:U iv du 9:=l5 lQ
lemma Kf:U pW du 9:=Z (N (G (F (H a7)))) X0
abbrev Vl:=m1 gj gi Dq ew
abbrev Vp:=E0 gj gi ic fu kg
abbrev V4:=p4 fu kg 0x94b1894a73ad652 12 [] gj Vl
abbrev I2:=V4.flatMap (fun s=>m7 gj fu kg 11 (true,s))
abbrev H8:=B7 gj gi ic fu kg 11
set_option maxHeartbeats 0 in
lemma Uh:(I2.take 4).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ui:((I2.drop 4).take 5).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uj:((I2.drop 9).take 9).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uk:(I2.drop 18).all (H8)=true:=by decide +kernel
lemma Vh:I2.all (H8)=true:=w9 Uh (h8 Ui (h8 Uj Uk))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vy:V4.all (Vp 12)=true:=F7 gj gi ic fu kg 9 V4 (by decide +kernel) Vh
lemma Jz:U gj ew 12:=c7 (c0 (I (G b9)) (H (I (F e8)))) (J (c4 (O (F (H (H a7)))) Z6) (J (c4 (O (F (H (H a7)))) Z8) (J (c4 (O (F (H (H a7)))) Z4) (J (c4 (O (F (H (H a7)))) Js) (J (c4 (O (H (G (H a7)))) Yx) (J (b3 3067 Ju) (J (c4 (O (F (H (H a7)))) Jy) (J (c4 (O (H (G (H a7)))) Zb) (J (b3 3067 x5) (J (b3 3067 lJ) (J (c4 (O (F (H (H a7)))) X0) (J (c4 (O (F (H (H a7)))) Kf) a3)))))))))))) Vy
lemma Zc:V gj ew 12 [fy,ft]:=w5 [fy,ft] Jz
lemma Zd:U 20719861779 dt 4:=Z (O (F (F (H a7)))) x4
lemma Ze:U oy dt 4:=Z (N (F (F (H a7)))) x4
lemma Zf:U ox dt 4:=Z (O (I (I (G a7)))) x4
lemma Zi:U 62159818809 dt 8:=Z (N (I (I (G a7)))) Kc
lemma Zl:U oo dt 7:=Z (O (H (I (G a7)))) I7
lemma Zm:U ks dt 8:=c7 (N (G (G j3))) (J Zl a3) (I (F q2))
lemma Zn:U lz dt 7:=Z (N (H (I (G a7)))) I7
lemma Zo:U 20406075411 dt 4:=Z (O (G (I (G a7)))) x4
lemma Zp:U kv dt 7:=c7 (O (F (G j3))) (J Kb (J Zf (J Zo a3))) (H (F q2))
lemma Zq:U ow dt 7:=Z (N (G (I (G a7)))) Zp
lemma Zr:U oW dt 4:=Z (O (F (I (G a7)))) x4
lemma W9:U jo dt 10:=c7 (N (F (G j3))) (J Zd (J Ze (J Ka (J Zi (J Zm (J I7 (J Zn (J Zq (J Zr a3))))))))) (G (F q2))
lemma Zs:V gj dt 12 [gm,fy,ft]:=c5 (c0 (I (G b9)) (G (I (F e8)))) (J W9 a3) (F (F q2))
lemma Zt:V gj fa 12 [63,gm,fy,ft]:=c5 (c0 (I (G b9)) (F (I (F e8)))) (J Jo a3) (I (I q3))
lemma Kd:c9 qk 5:=e6 (Z (N (F (I (G a7)))) (d6 u4))
lemma Zu:U oo du 6:=Z (O (I (H (G a7)))) w7
lemma Zv:U 31625170973 du 6:=Z (N (I (H (G a7)))) C3
def Cg:List E:=[⟨63,0x7ffffffffffff800000000000ffff,0x600600300401800c00600c0180000000000000000040000006c63,0x7ffffffffffff800000000000939c,0x600600300401800c00600c01fffffffffffff800004000000939c,0x600600300401800c00600c0180000000000000000040000000000,pS,0,pS,0x10840100420084200842108421⟩,⟨0x3f000,0x3ff800000000000000000000003f0000,0xf807803c0781e01f00780f000003e00780780780220810105f1084,0x3ff80000000000000000000000200000,0xf807803c0781e01f00780f3ff803e0078078078022081010601084,0xf807803c0781e01f00780f000003e0078078078022081010401084,qL,0,qL,0x4210840108400080010840100421⟩,⟨0xfc0000,0x7ffffffffc0000000000000000000000fffc00000,0x7003801c01806000000000000e01c003803801800001027e3800008,0x7ffffffffc000000000000000000000081c400000,0x7003801c0180607ffffffffc0e01c0038038018000010281c400008,0x7003801c01806000000000000e01c00380380180000102000000008,qE,0,qE,0x4210042008001084010802008421⟩,⟨0x3f000000,0x1ffffffff8000000000000000000000000001ffff000000000,0x1801c000000000006003803003006001c00c00e0041ce1c804208100,0x1ffffffff800000000000000000000000000031e3000000000,0x1801c01ffffffff86003803003006001c00c00e004031e3804208100,0x1801c000000000006003803003006001c00c00e00400000804208100,qu,0,qu,0x4000802108421084210842108420⟩,⟨0xfc0000000,0x1fffffe0000000000000000000000000000000007fe0000000000000,0x1e00e03807803c01c03c07801e007007007bc1020008000210,0x1fffffe0000000000000000000000000000000000420000000000000,0x1ffffffe00e03807803c01c03c07801e007007000421020008000210,0x1e00e03807803c01c03c07801e007007000001020008000210,pT,0,pT,0x200002108421000200000100001⟩,⟨0x41041001,0x3ff80000000000000000000007ff800003f00000001f,0x108088244288000810408410420842208908800084002312081001c,0x3ff80000000000000000000007ff800001c000000003,0x10808824428bff8810408410420842208908fff884001c120810003,0x1080882442880008104084104208422089088000840000120810000,pR,0,pR,0x10040008420084000802108421⟩,⟨0x82082002,0x1ffc0000000007ff800000000000fc003e0,0x810410408410821220890000901204441000120908420400c420380,0x1ffc0000000007ff8000000000003800060,0x810410408410821220891ffc9012044417ff9209084204003820060,0x8104104084108212208900009012044410001209084204000020000,pU,0,pU,0x210802108021084210040108421⟩,⟨0x104104004,0xffc0000000000000000000000000000001fc0000000000,0x22212289100124a04502282504a08881221120921011c0241042421,0xffc0000000000000000000000000000000e00000000000,0x222122891ffd24a04502282504a0888122112092100e00241042421,0x22212289100124a04502282504a0888122112092100000241042421,qt,0,qt,0x4000000100401000210802008020⟩,⟨0x208208008,0x1ffffff000000003ffe000000001fff80000003fe0000f0001c00,0x400000000200800800000400000100000020020022000010081000,0x1ffffff000000003ffe000000001fff80000003dc0000e0000c00,0x41ffffff020080083ffe040000011fff80200203dc0000e0080c00,0x400000000200800800000400000100000020020000000000080000,qv,0,qv,0x4200040108400000000840100421⟩,⟨0x820820020,0x1ffe000000000007ffc000003fffffe0000000007c00000f003fe000,0x10000000000000002002000000001000800800410810800208000,0x1ffe000000000007ffc000003fffffe00000000078000007001f6000,0x1fff000000000007ffc200203fffffe10008008078108107001f6000,0x10000000000000002002000000001000800800010810000000000,pQ,0,pQ,0x802108021080210842100400⟩]
set_option maxHeartbeats 0 in
lemma Ve:Cg=m1 gj gi Ea du:=by decide +kernel
abbrev Vq:=E0 gj gi ic fu ib
abbrev V5:=p4 fu ib pK 12 [63,gm,fy,gb,ft] gj Cg
abbrev p5:=V5.flatMap (fun s=>m7 gj fu ib 11 (true,s))
abbrev r9:=B7 gj gi ic fu ib 11
abbrev U3:=B7 gj gi ic fu ib 10
set_option maxHeartbeats 0 in
lemma Ul:(p5.take 8).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Um:((p5.drop 8).take 2).all (r9)=true:=by decide +kernel
abbrev T8:=((p5.drop 10).take 1).flatMap (m7 gj fu ib 10)
set_option maxHeartbeats 0 in
lemma Rq:(T8.take 22).all (U3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rr:(T8.drop 22).all (U3)=true:=by decide +kernel
lemma Sd:T8.all (U3)=true:=w9 Rq Rr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Un:((p5.drop 10).take 1).all (r9)=true:=A9 gj gi ic fu ib 8 ((p5.drop 10).take 1) (by decide +kernel) Sd
set_option maxHeartbeats 0 in
lemma Uo:((p5.drop 11).take 3).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Up:((p5.drop 14).take 1).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uq:((p5.drop 15).take 6).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ur:((p5.drop 21).take 1).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Us:((p5.drop 22).take 4).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ut:((p5.drop 26).take 1).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uu:((p5.drop 27).take 1).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tq:((p5.drop 28).take 3).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Tr:((p5.drop 31).take 8).all (r9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ts:(p5.drop 39).all (r9)=true:=by decide +kernel
lemma Vi:p5.all (r9)=true:=w9 Ul (h8 Um (h8 Un (h8 Uo (h8 Up (h8 Uq (h8 Ur (h8 Us (h8 Ut (h8 Uu (h8 Tq (h8 Tr Ts)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Vz:V5.all (Vq 12)=true:=F7 gj gi ic fu ib 9 V5 (by decide +kernel) Vi
lemma aC:V gj du 12 [63,gm,fy,gb,ft]:=Ou Ve (c0 (I (G b9)) (I (H (F e8)))) (J Js (J (b3 3071 Ju) (J Z6 (J (b3 3071 F3) (J Z8 (J (b3 3071 W5) (J Z4 (J Jy (J (b3 3071 F0) (J (b3 3071 P6) (J (b3 3071 J7) (J (b3 3071 P4) (J (b3 3071 Kd) (J Zu (J Zv (J X0 (J Kf (J (b3 3071 Ke) (J (b3 3071 x5) (J (b3 3071 Mv) (J (b3 3071 F2) (J (b3 3071 W7) (J (b3 3071 Nb) a3))))))))))))))))))))))) Vz
lemma aD:V gj du 12 [63,gm,fy,ft]:=d5 gb (N (H (F (H a7)))) Zt (d4 (O (H (H (G a7)))) aC)
lemma aE:V gj du 12 [gm,fy,ft]:=d5 63 (N (F (H (H a9)))) Zs (d4 (N (H (H (G a7)))) aD)
lemma aG:V gj du 12 [fy,ft]:=d5 gm (N (I (F (H a7)))) Zc (d4 (O (G (H (G a7)))) aE)
lemma aH:V gj du 12 [ft]:=d5 fy (N (I (G (H a9)))) Yu (d4 (N (G (H (G a7)))) aG)
lemma aI:V gj du 12 []:=d5 ft (O (F (H (G a7)))) Yt (d4 (N (F (H (G a7)))) aH)
lemma aJ:U gj du 12:=l5 aI
lemma aK:V b5 du 13 du:=g3 f9 g4 (O (I (G (G a7)))) aJ
lemma aL:U oa dr 6:=Z (N (I (G (G a7)))) A7
lemma aM:U mi dr 6:=Z (O (H (G (G a7)))) A7
lemma aO:U nz dr 6:=Z (N (H (G (G a7)))) A7
lemma aP:U pn dr 7:=Z (O (G (G (G a7)))) Z1
lemma A6:U ir dr 9:=c7 (c0 (G (G b9)) (H (H (F e8)))) (J aL (J Kg (J aM (J aO (J aP a3))))) (H (I q3))
lemma I8:U ir ef 9:=Z (N (G (G (G a7)))) A6
lemma X1:U gw ef 10:=c7 (c0 (F (G b9)) (G (H (F e8)))) (J I8 a3) (G (I q3))
lemma aQ:V fs ez 11 []:=c5 (c0 (I (F b9)) (F (H (F e8)))) (J (c4 (O (F (G (G a7)))) X1) a3) (F (I q3))
lemma aR:U kr dw 5:=Z (N (F (G (G a7)))) V8
lemma Kh:U iz ej 6:=c7 (O (I (F j3))) a3 (I (H q3))
lemma X2:U pb dw 7:=Z (O (I (F (G a7)))) u0
lemma X3:U jq dw 4:=Z (N (I (F (G a7)))) o6
lemma X4:U gh ej 9:=c7 (c0 (I (H b9)) (I (G (F e8)))) (J (c4 (O (H (F (G a7)))) Ab) (J (c4 (N (H (F (G a7)))) aR) (J Kh (J (c4 (N (H (F (G a7)))) X2) (J (c4 (N (H (F (G a7)))) X3) a3))))) (H (H q3))
lemma X5:U iw eo 9:=Z (O (G (F (G a7)))) X4
lemma aS:V fs eo 11 [fq]:=c5 (c0 (I (F b9)) (H (G (F e8)))) (J X5 a3) (G (H q3))
lemma aT:U po ed 4:=Z (N (G (F (G a7)))) C0
lemma Ki:U ll ed 4:=Z (O (F (F (G a7)))) C0
lemma aU:U 102260736 dw 4:=Z (N (F (F (G a7)))) B9
lemma aV:U 647495680 ed 4:=Z (O (I (I (F a7)))) X6
lemma I9:U ny et 8:=c7 (N (I (F j3))) (J (c4 (N (I (I (F a7)))) aT) (J (c4 (N (I (I (F a7)))) Ki) (J (c4 (O (H (I (F a7)))) aU) (J (c4 (N (I (I (F a7)))) aV) (J (c4 (N (I (I (F a7)))) P0) a3))))) (F (H q3))
lemma Kj:U qZ ek 8:=Z (N (H (I (F a7)))) I9
lemma Kk:U gx ek 9:=c7 (c0 (I (I b9)) (G (G (F e8)))) (J Kj a3) (I (G q3))
lemma aW:U jp ek 9:=Z (O (G (I (F a7)))) Kk
lemma aX:V fs ek 11 [fv,fq]:=c5 (c0 (I (F b9)) (F (G (F e8)))) (J aW a3) (H (G q3))
lemma aY:U lz eh 7:=Z (N (G (I (F a7)))) Ji
lemma aZ:U np dr 6:=Z (O (F (I (F a7)))) A7
lemma Kl:U rt eb 6:=c7 (O (H (F j3))) a3 (G (G q3))
lemma bA:U 29444014107 ei 6:=Z (N (F (I (F a7)))) Kl
lemma bB:U ks ei 8:=c7 (N (H (F j3))) (J (c4 (N (F (G (F a9)))) E5) (J bA a3)) (F (G q3))
lemma bC:U ks eh 8:=Z (O (I (H (F a7)))) bB
lemma bD:U jo eh 10:=c7 (O (G (F j3))) (J (c4 (O (H (I (F a9)))) W0) (J (c4 (N (I (H (F a7)))) F4) (J aY (J (c4 (O (H (I (F a9)))) aZ) (J bC a3))))) (I (F q3))
lemma X7:U gq ev 10:=Z (O (H (H (F a7)))) bD
lemma bE:V fs ev 11 [ga,fv,fq]:=c5 (c0 (I (F b9)) (I (F (F e8)))) (J X7 a3) (H (F q3))
lemma bF:U ix eh 9:=c7 (c0 (F (I b9)) (H (F (F e8)))) (J J0 a3) (G (F q3))
lemma Kn:U ix er 9:=Z (N (H (H (F a7)))) bF
lemma bG:V fs er 11 [fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (G (F (F e8)))) (J Kn a3) (F (F q3))
lemma Kp:U qV dq 4:=Z (O (G (H (F a7)))) o6
lemma Kq:c9 qY 6:=e6 (Z (N (G (H (F a7)))) (d6 C2))
lemma bH:U qU dq 6:=c7 (N (G (F j3))) (J Kp (J (b3 4094 J4) a3)) (I (I q4))
lemma X8:U ir dq 8:=c7 (c0 (G (G b9)) (F (F (F e8)))) (J (b3 4094 J4) (J (b3 4094 s1) (J Kp (J (b3 4094 Kq) (J bH a3))))) (H (I q4))
lemma bI:U jk dq 8:=Z (O (F (H (F a7)))) X8
lemma bJ:U ox ee 4:=Z (N (F (H (F a7)))) x4
lemma bK:U pZ ee 8:=c7 (O (F (F j3))) (J (c4 (O (I (G (F a7)))) F4) (J (c4 (O (I (G (F a7)))) P5) (J bJ a3))) (G (I q4))
lemma bM:U ms ek 8:=Z (N (I (G (F a7)))) bK
lemma bN:V gq ek 9 []:=c5 (c0 (G (I b9)) (I (I (I e9)))) (J bM a3) (F (I q4))
lemma bO:V gq ev 9 [ga]:=w5 [ga] (oQ (by decide) (X7))
lemma bP:U jb dq 8:=c7 (N (F (F j3))) (J Z9 (J w8 (J (b3 4094 W3) (J u0 a3)))) (I (H q4))
lemma Kr:U lj dv 8:=Z (O (H (G (F a7)))) bP
lemma bQ:V gq eo 9 [fw,ga]:=c5 (c0 (G (I b9)) (H (I (I e9)))) (J (c4 (N (G (H (G a9)))) Kr) a3) (H (H q4))
lemma bS:U io er 6:=Z (N (H (G (F a7)))) Kh
lemma bT:V gq er 9 [fw,ga,fv]:=c5 (c0 (G (I b9)) (G (I (I e9)))) (J bS a3) (G (H q4))
lemma bU:V gq dq 9 [gf,fw,ga,fv]:=c5 (c0 (G (I b9)) (F (I (I e9)))) (J V8 a3) (F (H q4))
lemma bV:V gq dq 9 [fw,ga,fv]:=d5 gf (O (G (G (F a7)))) bT (d4 (N (G (G (F a7)))) bU)
lemma bW:V gq dq 9 [fw,ga]:=d5 fv (O (F (G (F a7)))) bQ (d4 (N (F (G (F a7)))) bV)
lemma bX:V gq dq 9 [ga]:=d5 fw (O (I (F (F a7)))) bO (d4 (N (I (F (F a7)))) bW)
lemma bY:V gq dq 9 []:=d5 ga (O (H (F (F a7)))) bN (d4 (N (H (F (F a7)))) bX)
lemma bZ:U gq dq 9:=l5 bY
set_option maxHeartbeats 0 in
lemma Wa:a5 fs gi gu fp ie 0x1194e73 11 [gf,fw,ga,fv,fq] Fa dq=true:=by decide +kernel
lemma cA:V fs dq 11 [gf,fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (I (H (I e9)))) (J u0 (J F5 (J Ko (J bI (J bZ a3))))) Wa
lemma cB:V fs dq 11 [fw,ga,fv,fq]:=d5 gf (O (G (G (F a7)))) bG (d4 (O (G (F (F a7)))) cA)
lemma cC:V fs dq 11 [ga,fv,fq]:=d5 fw (O (I (F (F a7)))) bE (d4 (N (G (F (F a7)))) cB)
lemma cD:V fs dq 11 [fv,fq]:=d5 ga (O (H (F (F a7)))) aX (d4 (O (F (F (F a7)))) cC)
lemma cE:V fs dq 11 [fq]:=d5 fv (O (F (G (F a7)))) aS (d4 (N (F (F (F a7)))) cD)
lemma cF:V fs dq 11 []:=d5 fq (O (I (I (I b6)))) aQ (d4 (N (F (H (I a7)))) cE)
lemma X9:U fs dq 11:=l5 cF
lemma cG:U jf dq 12:=c7 (c0 (H (F b9)) (H (H (I e9)))) (J X9 a3) (I (G q4))
lemma cH:V b5 dq 13 dq:=g3 f9 g4 (N (I (I (I b6)))) cG
lemma lL:U ll dr 4:=Z (O (H (I (I b6)))) F4
lemma lM:U pu ef 4:=Z (N (H (I (I b6)))) lL
lemma Ks:U jb ez 9:=c7 (I (I o2)) (J (c4 (O (F (G (G a7)))) Ms) (J (c4 (O (G (I (I b6)))) u0) (J (c4 (O (G (I (I b6)))) Z9) (J (c4 (O (G (I (I b6)))) w8) (J (c4 (O (F (G (G a7)))) lM) a3))))) (H (G q4))
lemma Kt:U nh fj 9:=Z (N (G (I (I b6)))) Ks
lemma cI:V iq fj 11 []:=c5 (c0 (G (F b9)) (G (H (I e9)))) (J Kt a3) (G (G q4))
lemma cJ:U 352408917 eb 6:=Z (O (F (I (I b6)))) Kl
lemma J1:U pP eb 4:=c7 (H (I o2)) a3 (F (G q4))
lemma cK:U 352322901 eb 4:=Z (N (F (I (I b6)))) J1
lemma cL:U 822086769 eb 4:=Z (O (I (H (I b6)))) J1
lemma cM:U 822287424 dx 5:=Z (N (I (H (I b6)))) w8
lemma cN:U 872418612 dx 5:=Z (O (H (H (I b6)))) w8
lemma Ku:U qP dx 5:=Z (N (H (H (I b6)))) w8
lemma Kv:U qT dx 7:=Z (O (G (H (I b6)))) u0
lemma cO:U 104025 eb 4:=c7 (G (I o2)) a3 (I (F q4))
lemma cP:U 352408896 eb 4:=Z (N (G (H (I b6)))) cO
set_option maxHeartbeats 0 in
lemma Wb:a5 nh 84020577 805392404 gl li 0x148ce73a5292 9 [] Fg eb=true:=by decide +kernel
lemma Kw:U nh eb 9:=c7 (F (I o2)) (J cJ (J J1 (J cK (J cL (J (c4 (O (F (H (I b6)))) cM) (J (c4 (O (F (H (I b6)))) cN) (J (c4 (O (F (H (I b6)))) Ku) (J (c4 (O (F (H (I b6)))) Kv) (J cP a3))))))))) Wb
lemma Kx:U jx eb 9:=Z (N (F (H (I b6)))) Kw
lemma cQ:U rh eb 10:=c7 (I (H o2)) (J Kx a3) (H (F q4))
lemma cR:V iq eb 11 [fq]:=c5 (c0 (G (F b9)) (F (H (I e9)))) (J cQ a3) (G (F q4))
lemma Ky:U oV fg 8:=Z (O (I (G (I b6)))) J0
lemma cS:V iq fg 11 [fx,fq]:=c5 (c0 (G (F b9)) (I (G (I e9)))) (J Ky a3) (F (F q4))
lemma Kz:U jx ff 9:=Z (N (I (G (I b6)))) Ks
lemma cT:V iq ff 11 [ga,fx,fq]:=c5 (c0 (G (F b9)) (H (G (I e9)))) (J Kz a3) (I (I q5))
lemma La:U ra fe 8:=Z (O (H (G (I b6)))) J0
lemma cU:V iq fe 11 [fw,ga,fx,fq]:=c5 (c0 (G (F b9)) (G (G (I e9)))) (J La a3) (H (I q5))
lemma cV:U 369100182 dx 5:=Z (N (H (G (I b6)))) w8
lemma cW:U 374867328 dx 5:=Z (O (G (G (I b6)))) w8
lemma cX:U 323749075 dx 7:=Z (N (G (G (I b6)))) u0
lemma cY:U oV dx 7:=Z (O (F (G (I b6)))) F5
set_option maxHeartbeats 0 in
lemma Wc:a5 iq oZ ma fp jj 0x273ad675 11 [gf,fw,ga,fx,fq] Fm dx=true:=by decide +kernel
lemma cZ:V iq dx 11 [gf,fw,ga,fx,fq]:=c5 (c0 (G (F b9)) (F (G (I e9)))) (J Ku (J Kv (J cV (J cW (J cX (J cY a3)))))) Wc
lemma dB:V iq dx 11 [fw,ga,fx,fq]:=d5 gf (N (F (G (I b6)))) cU (d4 (O (I (F (I b6)))) cZ)
lemma dC:V iq dx 11 [ga,fx,fq]:=d5 fw (N (I (F (I b6)))) cT (d4 (O (H (F (I b6)))) dB)
lemma dD:V iq dx 11 [fx,fq]:=d5 ga (N (H (F (I b6)))) cS (d4 (O (G (F (I b6)))) dC)
lemma dE:V iq dx 11 [fq]:=d5 fx (N (G (F (I b6)))) cR (d4 (N (G (H (I a7)))) dD)
lemma dF:V iq dx 11 []:=d5 fq (O (F (F (I b6)))) cI (d4 (N (F (H (I a7)))) dE)
lemma dG:U iq dx 11:=l5 dF
lemma dH:V b5 dx 13 dx:=g3 f9 g4 (N (F (F (I b6)))) dG
lemma dI:V fs fb 11 []:=c5 (c0 (I (F b9)) (I (F (I e9)))) (J (c4 (O (G (G (G a9)))) X1) a3) (G (I q5))
lemma dJ:U gq ee 10:=Z (O (I (I (H b6)))) W9
lemma dK:V fs ee 11 [fq]:=c5 (c0 (I (F b9)) (H (F (I e9)))) (J dJ a3) (F (I q5))
lemma dL:U pt dz 4:=Z (N (I (I (H b6)))) B9
set_option maxHeartbeats 0 in
lemma Wd:a5 gh jg ji gk jj 0x2929ceb2 9 [] Fp ex=true:=by decide +kernel
lemma Y0:U gh ex 9:=c7 (c0 (I (H b9)) (G (F (I e9)))) (J (c4 (O (H (I (H b6)))) O9) (J (b3 4027 Mw) (J (b3 4027 Nm) (J (b3 4027 g8) (J (c4 (N (H (I (H b6)))) w7) (J (c4 (O (H (I (H b6)))) dL) a3)))))) Wd
lemma dM:U iw en 9:=Z (O (G (I (H b6)))) Y0
lemma dN:U ia en 10:=c7 (c0 (O (F (F b9))) (F (F (I e9)))) (J dM a3) (I (H q5))
lemma dP:V fs en 11 [fv,fq]:=c5 (c0 (I (F b9)) (I (I (H e9)))) (J dN a3) (H (H q5))
set_option maxHeartbeats 0 in
lemma We:a5 gx me oc gk kh 0x8ce73 9 [] Fs em=true:=by decide +kernel
lemma Y2:U gx em 9:=c7 (c0 (I (I b9)) (H (I (H e9)))) (J (b3 3963 F0) (J (b3 3963 Z0) (J (b3 3963 u4) (J (c4 (N (G (I (H b6)))) Y1) a3)))) We
lemma dQ:U gw em 10:=c7 (c0 (F (G b9)) (G (I (H e9)))) (J Y2 a3) (G (H q5))
lemma dR:V fs em 11 [ga,fv,fq]:=c5 (c0 (I (F b9)) (F (I (H e9)))) (J dQ a3) (F (H q5))
lemma dS:V fs ex 11 [fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (I (H (H e9)))) (J Y0 a3) (I (G q5))
lemma dT:U iw ds 8:=Z (O (F (I (H b6)))) V9
lemma dU:c9 pn 6:=e6 (Z (N (F (I (H b6)))) (d6 C2))
lemma mQ:V gw dq 9 []:=c5 (c0 (F (G b9)) (H (H (H e9)))) (J (b3 4094 y5) (J X8 a3)) (H (G q5))
lemma Y4:U ni dw 4:=Z (O (I (H (H b6)))) o6
lemma Y5:U ll dw 4:=Z (N (I (H (H b6)))) o6
lemma nT:V gw dw 9 [63]:=c5 (c0 (F (G b9)) (G (H (H e9)))) (J (b3 4087 y5) (J Y4 (J Y5 a3))) (G (G q5))
lemma nU:V gw a6 9 [63,fy]:=c5 (c0 (F (G b9)) (F (H (H e9)))) (J (d6 Ad) (J (d6 J8) (J (d6 Kq) (J (d6 Ac) (J (d6 y5) (J (d6 dU) a3)))))) (F (G q5))
lemma mR:V gw a6 9 [63]:=d5 fy (O (G (I (I a7)))) nT (d4 (O (H (H (H b6)))) nU)
lemma mS:V gw a6 9 []:=d5 63 (O (I (H (G a9)))) mQ (d4 (N (I (H (G a9)))) mR)
lemma dV:c9 gw 9:=e6 (l5 mS)
set_option maxHeartbeats 0 in
lemma Wf:a5 fs gi gu fp kg 0xbc652946b49d294 11 [gf,fw,ga,fv,fq] Fw ds=true:=by decide +kernel
lemma dW:V fs ds 11 [gf,fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (I (G (H e9)))) (J Mz (J Z7 (J (b3 4091 t0) (J (b3 4091 I6) (J Nc (J (b3 4091 F0) (J Nh (J (b3 4091 y5) (J V9 (J dT (J (b3 4091 dV) (J (b3 4091 Ng) a3)))))))))))) Wf
lemma dX:V fs ds 11 [fw,ga,fv,fq]:=d5 gf (N (H (H (H b6)))) dS (d4 (O (G (F (F a7)))) dW)
lemma dY:V fs ds 11 [ga,fv,fq]:=d5 fw (O (G (H (H b6)))) dR (d4 (N (G (F (F a7)))) dX)
lemma dZ:V fs ds 11 [fv,fq]:=d5 ga (N (G (H (H b6)))) dP (d4 (O (F (F (F a7)))) dY)
lemma eA:V fs ds 11 [fq]:=d5 fv (O (G (F (H a9)))) dK (d4 (N (F (F (F a7)))) dZ)
lemma eB:V fs ds 11 []:=d5 fq (O (F (H (H b6)))) dI (d4 (N (F (H (I a7)))) eA)
lemma Y3:U fs ds 11:=l5 eB
lemma eC:U jf ds 12:=c7 (c0 (H (F b9)) (H (G (H e9)))) (J Y3 a3) (I (F q5))
lemma eD:V b5 ds 13 ds:=g3 f9 g4 (N (F (H (H b6)))) eC
lemma eE:V fs fm 11 []:=c5 (c0 (I (F b9)) (G (G (H e9)))) (J (c4 (O (I (G (H b6)))) X1) a3) (H (F q5))
lemma eF:V fs ej 11 [fq]:=c5 (c0 (I (F b9)) (F (G (H e9)))) (J X4 a3) (G (F q5))
lemma eG:V fs et 11 [fv,fq]:=c5 (c0 (I (F b9)) (I (F (H e9)))) (J I9 a3) (F (F q5))
lemma eH:U 45812809728 eg 4:=Z (N (I (G (H b6)))) J1
lemma Lb:U qX dw 5:=Z (O (H (G (H b6)))) w8
lemma eI:U qy dq 5:=c7 (H (H o2)) (J B9 a3) (I (I q6))
lemma eJ:U 3272355840 dw 5:=Z (N (H (G (H b6)))) eI
lemma eK:U pv ej 4:=c7 (G (H o2)) a3 (H (I q6))
lemma eL:U nt eg 4:=Z (O (G (G (H b6)))) eK
set_option maxHeartbeats 0 in
lemma Wg:a5 gh jg ji gk li 0x149ce948ce71 9 [] Gd eg=true:=by decide +kernel
lemma Lc:U gh eg 9:=c7 (c0 (I (H b9)) (H (F (H e9)))) (J Jj (J (b3 3959 u4) (J (b3 3959 A8) (J (c4 (N (G (G (H b6)))) X2) (J (c4 (O (F (G (H b6)))) O8) (J eH (J (c4 (N (G (G (H b6)))) Lb) (J (c4 (N (G (G (H b6)))) eJ) (J eL a3))))))))) Wg
lemma eM:U ja eg 10:=c7 (c0 (H (H b9)) (G (F (H e9)))) (J Lc a3) (G (I q6))
lemma eN:V fs eg 11 [ga,fv,fq]:=c5 (c0 (I (F b9)) (F (F (H e9)))) (J eM a3) (F (I q6))
lemma Ld:U qW eu 8:=Z (N (F (G (H b6)))) I9
lemma eO:V fs eu 11 [fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (I (I (G e9)))) (J Ld a3) (I (H q6))
lemma eP:U po dw 4:=Z (O (I (F (H b6)))) o6
lemma eQ:U ju dq 6:=c7 (O (F (H o2))) a3 (H (H q6))
lemma eR:U nr dw 6:=Z (N (I (F (H b6)))) eQ
set_option maxHeartbeats 0 in
lemma Wh:a5 fs gi gu fp oY 0x52d6b4a52b4eb5 11 [gf,fw,ga,fv,fq] Gi dw=true:=by decide +kernel
lemma eS:V fs dw 11 [gf,fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (H (I (G e9)))) (J Lb (J (b3 4087 F0) (J X2 (J X3 (J (b3 4087 y5) (J (b3 4087 J6) (J Jn (J eP (J Y4 (J Y5 (J eR a3))))))))))) Wh
lemma eT:V fs dw 11 [fw,ga,fv,fq]:=d5 gf (O (H (F (H b6)))) eO (d4 (O (G (F (F a7)))) eS)
lemma eU:V fs dw 11 [ga,fv,fq]:=d5 fw (N (H (F (H b6)))) eN (d4 (N (G (F (F a7)))) eT)
lemma eV:V fs dw 11 [fv,fq]:=d5 ga (O (G (F (H b6)))) eG (d4 (O (F (F (F a7)))) eU)
lemma eW:V fs dw 11 [fq]:=d5 fv (N (G (F (H b6)))) eF (d4 (N (F (F (F a7)))) eV)
lemma eX:V fs dw 11 []:=d5 fq (O (F (F (H b6)))) eE (d4 (N (F (H (I a7)))) eW)
lemma Y6:U fs dw 11:=l5 eX
lemma eY:U jf dw 12:=c7 (c0 (H (F b9)) (G (I (G e9)))) (J Y6 a3) (G (H q6))
lemma eZ:V b5 dw 13 dw:=g3 f9 g4 (N (F (F (H b6)))) eY
lemma fB:V b5 dr 13 dr:=g3 f9 g4 (O (I (I (G b6)))) A6
lemma Le:U jk ef 9:=Z (N (I (I (G b6)))) A6
lemma fC:V fs fo 11 []:=c5 (c0 (I (F b9)) (F (I (G e9)))) (J (c4 (O (H (I (G b6)))) Le) a3) (F (H q6))
lemma fD:U lj ei 9:=Z (N (H (I (G b6)))) Kw
lemma fE:V fs ei 11 [fq]:=c5 (c0 (I (F b9)) (I (H (G e9)))) (J fD a3) (I (G q6))
set_option maxHeartbeats 0 in
lemma Wi:a5 gx me oc gk ie 0x1294e55 9 [] Gm en=true:=by decide +kernel
lemma Y7:U gx en 9:=c7 (c0 (I (I b9)) (H (H (G e9)))) (J (b3 3835 r4) (J (b3 3835 t0) (J (b3 3835 J4) (J (c4 (O (G (I (G b6)))) P0) (J (c4 (O (G (I (G b6)))) Y8) a3))))) Wi
lemma Lf:U jp fc 9:=Z (N (G (I (G b6)))) Y7
lemma fF:U jv fc 10:=c7 (c0 (N (F (F b9))) (G (H (G e9)))) (J Lf a3) (H (G q6))
lemma fG:V fs fc 11 [fv,fq]:=c5 (c0 (I (F b9)) (F (H (G e9)))) (J fF a3) (G (G q6))
lemma Lg:U jp es 9:=Z (O (F (I (G b6)))) Y2
lemma fH:V fs es 11 [ga,fv,fq]:=c5 (c0 (I (F b9)) (I (G (G e9)))) (J Lg a3) (F (G q6))
lemma fI:U oi ep 7:=Z (N (F (I (G b6)))) O7
lemma fJ:U ir eu 8:=c7 (c0 (G (G b9)) (H (G (G e9)))) (J (c4 (O (I (H (G b6)))) Y4) (J (b3 4023 s1) a3)) (I (F q6))
lemma fK:U jk ep 8:=Z (N (I (H (G b6)))) fJ
lemma fL:U ou dz 4:=Z (O (H (H (G b6)))) o6
set_option maxHeartbeats 0 in
lemma Wj:a5 fs gi gu fp ie 0x1695276 11 [fw,ga,fv,fq] Gr ep=true:=by decide +kernel
lemma fM:V fs ep 11 [fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (G (G (G e9)))) (J (c4 (O (H (F (F a9)))) E5) (J fI (J (c4 (N (H (F (F a9)))) Lh) (J fK (J (c4 (N (H (F (F a9)))) fL) a3))))) Wj
lemma fN:U ou dy 4:=Z (N (H (H (G b6)))) C0
lemma Li:U qe dy 4:=Z (O (G (H (G b6)))) o6
lemma fP:U iw dy 8:=Z (N (G (H (G b6)))) W2
lemma fQ:c9 lj 7:=e6 (Z (O (F (H (G b6)))) (d6 My))
lemma fR:c9 oq 6:=e6 (Z (N (F (H (G b6)))) (d6 C2))
lemma mN:V jv dv 9 []:=c5 (c0 (N (F (F b9))) (F (G (G e9)))) (J Kr a3) (H (F q6))
lemma mO:V jv a6 9 [fv]:=c5 (c0 (N (F (F b9))) (I (F (G e9)))) (J (d6 J6) a3) (G (F q6))
lemma mP:V jv a6 9 []:=d5 fv (N (I (H (I a7)))) mN (d4 (N (G (F (H a9)))) mO)
lemma fT:c9 jv 9:=e6 (l5 mP)
abbrev Vm:=m1 fs gi Gs dy
abbrev Vr:=E0 fs gi gu fp iy
abbrev V6:=p4 fp iy 0x23395ad5aca53 11 [gf,fw,ga,fv,fq] fs Vm
abbrev V2:=V6.flatMap (fun s=>m7 fs fp iy 10 (true,s))
abbrev V0:=B7 fs gi gu fp iy 10
set_option maxHeartbeats 0 in
lemma Uv:(V2.take 20).all (V0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uw:(V2.drop 20).all (V0)=true:=by decide +kernel
lemma Vj:V2.all (V0)=true:=w9 Uv Uw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:V6.all (Vr 11)=true:=F7 fs gi gu fp iy 8 V6 (by decide +kernel) Vj
lemma fU:V fs dy 11 [gf,fw,ga,fv,fq]:=c5 (c0 (I (F b9)) (H (F (G e9)))) (J (b3 4063 I6) (J W2 (J (b3 4063 J6) (J (b3 4063 A8) (J (b3 4063 P6) (J fN (J Li (J fP (J (b3 4063 fQ) (J (b3 4063 fT) a3)))))))))) Wk
lemma fV:V fs dy 11 [fw,ga,fv,fq]:=d5 gf (O (G (F (F a9)))) fM (d4 (O (G (F (F a7)))) fU)
lemma fW:V fs dy 11 [ga,fv,fq]:=d5 fw (O (I (G (G b6)))) fH (d4 (N (G (F (F a7)))) fV)
lemma fX:V fs dy 11 [fv,fq]:=d5 ga (N (I (G (G b6)))) fG (d4 (O (F (F (F a7)))) fW)
lemma fY:V fs dy 11 [fq]:=d5 fv (O (F (F (F a9)))) fE (d4 (N (F (F (F a7)))) fX)
lemma fZ:V fs dy 11 []:=d5 fq (O (H (G (G b6)))) fC (d4 (N (F (H (I a7)))) fY)
lemma P1:U fs dy 11:=l5 fZ
lemma gA:U jf dy 12:=c7 (c0 (H (F b9)) (G (F (G e9)))) (J P1 a3) (F (F q6))
lemma gB:V b5 dy 13 dy:=g3 f9 g4 (N (H (G (G b6)))) gA
lemma gC:V fs ep 11 []:=w5 [] (c4 (O (H (F (F a9)))) P1)
lemma gD:V fs fk 11 [ft]:=c5 (c0 (I (F b9)) (F (F (G e9)))) (J (c4 (O (G (G (G b6)))) A6) a3) (I (I p6))
lemma gE:V fs eu 11 [gb,ft]:=w5 [gb,ft] (c4 (O (I (H (G b6)))) Y6)
lemma gF:V fs ex 11 [fy,gb,ft]:=w5 [fy,gb,ft] (c4 (N (H (I (H b6)))) Y3)
lemma gG:V fs er 11 [gm,fy,gb,ft]:=w5 [gm,fy,gb,ft] (c4 (N (G (G (G b6)))) X9)
lemma gH:U jq dz 4:=Z (O (F (G (G b6)))) C0
set_option maxHeartbeats 0 in
lemma Wl:a5 fs gi gu fp jj 0x2d3a5695 11 [63,gm,fy,gb,ft] Gv dz=true:=by decide +kernel
lemma gI:V fs dz 11 [63,gm,fy,gb,ft]:=c5 (c0 (I (F b9)) (I (I (F e9)))) (J (b3 4031 s1) (J (b3 4031 W3) (J (b3 4031 g8) (J O9 (J Jm (J gH a3)))))) Wl
lemma gJ:V fs dz 11 [gm,fy,gb,ft]:=d5 63 (N (F (G (G b6)))) gG (d4 (O (I (F (G b6)))) gI)
lemma gK:V fs dz 11 [fy,gb,ft]:=d5 gm (N (I (F (G b6)))) gF (d4 (O (H (F (G b6)))) gJ)
lemma gL:V fs dz 11 [gb,ft]:=d5 fy (N (H (F (G b6)))) gE (d4 (O (G (F (G b6)))) gK)
lemma gM:V fs dz 11 [ft]:=d5 gb (N (G (F (G b6)))) gD (d4 (O (F (F (G b6)))) gL)
lemma gN:V fs dz 11 []:=d5 ft (N (F (F (G b6)))) gC (d4 (N (F (H (G a7)))) gM)
lemma gO:U fs dz 11:=l5 gN
lemma gP:U gj dz 12:=c7 (c0 (I (G b9)) (H (I (F e9)))) (J gO a3) (H (I p6))
lemma gQ:V b5 dz 13 dz:=g3 f9 g4 (O (I (I (F b6)))) gP
lemma gR:V fs es 11 []:=w5 [] (c4 (N (I (I (F b6)))) P1)
lemma gS:U 681738240 ef 4:=Z (O (H (I (F b6)))) o6
lemma Lj:U iz fd 7:=c7 (N (F (H o2))) (J (c4 (N (H (I (F b6)))) Km) (J (c4 (O (G (I (F b6)))) gS) a3)) (G (I p6))
lemma gT:U kc fd 8:=c7 (I (G o2)) (J Lj a3) (F (I p6))
lemma Lk:U oi ey 8:=Z (N (G (I (F b6)))) gT
lemma gU:V fs ey 11 [ft]:=c5 (c0 (I (F b9)) (G (I (F e9)))) (J Lk a3) (I (H p6))
lemma gV:V fs eg 11 [gb,ft]:=w5 [gb,ft] (c4 (N (G (G (H b6)))) Y6)
lemma gW:V fs em 11 [fy,gb,ft]:=w5 [fy,gb,ft] (c4 (O (H (F (G a9)))) Y3)
lemma gX:V fs ev 11 [gm,fy,gb,ft]:=w5 [gm,fy,gb,ft] (c4 (N (H (F (G a9)))) X9)
lemma gY:U px ea 4:=Z (O (F (I (F b6)))) C0
abbrev Vn:=m1 fs gi Ha ea
abbrev Vs:=E0 fs gi gu fp iy
abbrev V7:=p4 fp iy 0x2d6b4e539d6b5 11 [63,gm,fy,gb,ft] fs Vn
abbrev O1:=V7.flatMap (fun s=>m7 fs fp iy 10 (true,s))
abbrev O0:=B7 fs gi gu fp iy 10
set_option maxHeartbeats 0 in
lemma Ux:(O1.take 18).all (O0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uy:((O1.drop 18).take 16).all (O0)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Uz:(O1.drop 34).all (O0)=true:=by decide +kernel
lemma Vk:O1.all (O0)=true:=w9 Ux (h8 Uy Uz)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wm:V7.all (Vs 11)=true:=F7 fs gi gu fp iy 8 V7 (by decide +kernel) Vk
lemma gZ:V fs ea 11 [63,gm,fy,gb,ft]:=c5 (c0 (I (F b9)) (F (I (F e9)))) (J (b3 3967 Kd) (J (b3 3967 F0) (J (b3 3967 Z0) (J (b3 3967 Aa) (J Y1 (J (b3 3967 J6) (J (b3 3967 I6) (J O8 (J (b3 3967 E3) (J gY a3)))))))))) Wm
lemma hE:V fs ea 11 [gm,fy,gb,ft]:=d5 63 (N (G (H (F a9)))) gX (d4 (O (I (F (G b6)))) gZ)
lemma hH:V fs ea 11 [fy,gb,ft]:=d5 gm (N (F (H (F a9)))) gW (d4 (O (H (F (G b6)))) hE)
lemma hJ:V fs ea 11 [gb,ft]:=d5 fy (N (I (G (F a9)))) gV (d4 (O (G (F (G b6)))) hH)
lemma hQ:V fs ea 11 [ft]:=d5 gb (N (H (H (F a9)))) gU (d4 (O (F (F (G b6)))) hJ)
lemma hU:V fs ea 11 []:=d5 ft (N (H (G (F a9)))) gR (d4 (N (F (H (G a7)))) hQ)
lemma hV:U fs ea 11:=l5 hU
lemma hW:U gj ea 12:=c7 (c0 (I (G b9)) (I (H (F e9)))) (J hV a3) (H (H p6))
lemma hX:V b5 ea 13 ea:=g3 f9 g4 (N (F (I (F b6)))) hW
lemma hY:V gw et 10 []:=c5 (c0 (F (G b9)) (H (H (F e9)))) (J I9 a3) (G (H p6))
lemma hZ:V gw en 10 [fy]:=c5 (c0 (F (G b9)) (G (H (F e9)))) (J Y7 a3) (F (H p6))
lemma iA:V gw ek 10 [gm,fy]:=c5 (c0 (F (G b9)) (F (H (F e9)))) (J Kk a3) (I (G p6))
lemma lZ:V gw fl 10 [63,gm,fy]:=c5 (c0 (F (G b9)) (I (G (F e9)))) (J (c4 (O (I (H (F b6)))) A6) a3) (H (G p6))
set_option maxHeartbeats 0 in
lemma Ws:a5 gw lh mb fz lk 0x4eb3ace94 10 [63,gm,fy,gb] Hz ed=true:=by decide +kernel
lemma mA:V gw ed 10 [63,gm,fy,gb]:=c5 (c0 (F (G b9)) (H (G (F e9)))) (J (b3 3839 Ad) (J (b3 3839 s1) (J (b3 3839 t0) (J (b3 3839 Na) (J P0 (J Ki (J Y8 a3))))))) Ws
lemma iB:V gw ed 10 [63,gm,fy]:=d5 gb (N (I (H (F b6)))) lZ (d4 (O (H (H (F b6)))) mA)
lemma iC:V gw ed 10 [gm,fy]:=d5 63 (N (H (H (F b6)))) iA (d4 (O (G (H (F b6)))) iB)
lemma iD:V gw ed 10 [fy]:=d5 gm (N (G (H (F b6)))) hZ (d4 (O (F (H (F b6)))) iC)
lemma iE:V gw ed 10 []:=d5 fy (N (F (H (F b6)))) hY (d4 (O (H (G (H a9)))) iD)
lemma iH:U gw ed 10:=l5 iE
lemma iI:U qB ed 11:=c7 (H (G o2)) (J iH a3) (G (G p6))
lemma iJ:V b5 ed 13 ed:=g3 f9 g4 (O (I (G (F b6)))) iI
lemma iK:U 221511693 ej 4:=Z (N (I (G (F b6)))) J1
lemma iM:U lg ej 7:=c7 (G (G o2)) (J (c4 (N (H (F (G a7)))) Y5) (J (c4 (N (H (F (G a7)))) X3) (J iK a3))) (F (G p6))
lemma iN:U oq ei 7:=Z (O (H (G (F b6)))) iM
lemma Ll:U qd dv 7:=Z (N (H (G (F b6)))) F5
lemma Lm:U qp dv 7:=Z (O (G (G (F b6)))) u0
set_option maxHeartbeats 0 in
lemma Wn:a5 pa 43167776811 8086618116 0x3fffffffffffff ie 0x118c694 9 [] Hh ei=true:=by decide +kernel
lemma Ln:U pa ei 9:=c7 (F (G o2)) (J (c4 (N (F (G (F a9)))) Li) (J (c4 (N (F (G (F a9)))) E5) (J iN (J (c4 (O (I (F (F a9)))) Ll) (J (c4 (O (I (F (F a9)))) Lm) a3))))) Wn
lemma iO:V ia ei 10 []:=c5 (c0 (O (F (F b9))) (G (G (F e9)))) (J Ln a3) (I (F p6))
lemma iP:U jk dr 9:=Z (N (G (G (F b6)))) A6
lemma iT:U iw dr 9:=Z (O (F (G (F b6)))) Y9
lemma iU:U ia dr 10:=c7 (c0 (O (F (F b9))) (F (G (F e9)))) (J iP (J iT a3)) (H (F p6))
lemma iV:V ia eh 10 [ft]:=w5 [ft] (c4 (O (H (I (F a9)))) iU)
lemma iW:U oz ee 4:=Z (N (F (G (F b6)))) x4
lemma iX:U kr ee 5:=Z (O (I (F (F b6)))) I5
lemma iY:U 704815104 dv 4:=Z (N (I (F (F b6)))) B9
set_option maxHeartbeats 0 in
lemma Wo:a5 gh jg ji gk jj 0x2919d274 9 [] Hk ee=true:=by decide +kernel
lemma Lp:U gh ee 9:=c7 (c0 (I (H b9)) (I (F (F e9)))) (J (c4 (O (I (G (F a7)))) F4) (J (b3 3579 g8) (J iW (J iX (J Lo (J (c4 (O (I (G (F a7)))) iY) a3)))))) Wo
lemma iZ:U iw ee 9:=Z (O (H (F (F b6)))) Lp
lemma jA:V ia ee 10 [gb,ft]:=c5 (c0 (O (F (F b9))) (H (F (F e9)))) (J iZ a3) (G (F p6))
lemma jB:V ia eo 10 [gm,gb,ft]:=c5 (c0 (O (F (F b9))) (G (F (F e9)))) (J X5 a3) (F (F p6))
lemma jC:U jk dv 8:=Z (N (H (F (F b6)))) X8
set_option maxHeartbeats 0 in
lemma Wp:a5 ia lu oh gy jj 0x235aca72 10 [63,gm,gb,ft] Hn dv=true:=by decide +kernel
lemma jD:V ia dv 10 [63,gm,gb,ft]:=c5 (c0 (O (F (F b9))) (F (F (F e9)))) (J Lm (J (b3 3583 fR) (J Ll (J P5 (J F4 (J jC a3)))))) Wp
lemma jE:V ia dv 10 [gm,gb,ft]:=d5 63 (N (F (H (G a9)))) jB (d4 (O (G (F (F b6)))) jD)
lemma jF:V ia dv 10 [gb,ft]:=d5 gm (N (G (F (F b6)))) jA (d4 (O (F (F (F b6)))) jE)
lemma jG:V ia dv 10 [ft]:=d5 gb (N (F (F (F b6)))) iV (d4 (O (F (F (G b6)))) jF)
lemma jH:V ia dv 10 []:=d5 ft (O (I (I f6))) iO (d4 (N (F (H (G a7)))) jG)
lemma jI:U ia dv 10:=l5 jH
lemma jJ:U pV dv 11:=c7 (I (F o2)) (J jI a3) (I O3)
lemma jK:V b5 dv 13 dv:=g3 f9 g4 (O (N (I (I f6)))) jJ
lemma jL:V b5 ef 13 ef:=g3 f9 g4 (N (N (I (I f6)))) I8
lemma jM:V b5 er 13 er:=g3 f9 g4 (O (H (I f6))) Kn
lemma jN:V b5 fe 13 fe:=g3 f9 g4 (O (N (H (I f6)))) La
lemma jO:V b5 ex 13 ex:=g3 f9 g4 (N (N (H (I f6)))) Y0
lemma jP:V b5 eu 13 eu:=g3 f9 g4 (O (G (I f6))) Ld
lemma jQ:V b5 fk 13 fk:=g3 f9 g4 (O (N (G (I f6)))) (c4 (O (G (G (G b6)))) A6)
lemma jR:V b5 ep 13 ep:=g3 f9 g4 (N (N (G (I f6)))) (c4 (O (H (F (F a9)))) P1)
lemma jS:V b5 ev 13 ev:=g3 f9 g4 (O (F (I f6))) X7
lemma jT:V b5 ff 13 ff:=g3 f9 g4 (O (N (F (I f6)))) Kz
lemma jU:V b5 em 13 em:=g3 f9 g4 (N (N (F (I f6)))) Y2
lemma jV:V b5 eg 13 eg:=g3 f9 g4 (O (I (H f6))) Lc
lemma jW:V b5 ey 13 ey:=g3 f9 g4 (O (N (I (H f6)))) Lk
lemma jX:V b5 es 13 es:=g3 f9 g4 (N (N (I (H f6)))) Lg
lemma jY:V b5 ek 13 ek:=g3 f9 g4 (O (H (H f6))) Kj
lemma jZ:V b5 fg 13 fg:=g3 f9 g4 (O (N (H (H f6)))) Ky
lemma kA:V b5 en 13 en:=g3 f9 g4 (N (N (H (H f6)))) Y7
lemma kB:V b5 et 13 et:=g3 f9 g4 (O (G (H f6))) I9
lemma kC:V b5 fl 13 fl:=g3 f9 g4 (O (N (G (H f6)))) (c4 (O (I (H (F b6)))) A6)
lemma kD:V b5 fc 13 fc:=g3 f9 g4 (N (N (G (H f6)))) Lf
lemma kE:V b5 eo 13 eo:=g3 f9 g4 (O (F (H f6))) X5
lemma C1:U ov ec 4:=c7 (H (F o2)) a3 (H O3)
lemma kF:U 27917289114 ec 4:=Z (O (N (F (H f6)))) C1
lemma kG:U 436209306 ec 4:=Z (N (N (F (H f6)))) C1
lemma kH:U 469763868 ec 4:=Z (O (I (G f6))) C1
lemma kI:U 477103872 ec 4:=Z (O (N (I (G f6)))) C1
lemma kJ:U 6555225 ec 4:=Z (N (N (I (G f6)))) C1
lemma kK:U rf ec 7:=c7 (G (F o2)) (J C1 (J kH (J kI (J kJ a3)))) (G O3)
lemma kL:U 63250108090 ec 7:=Z (O (H (G f6))) kK
lemma kM:U 939757112 dx 7:=Z (O (N (H (G f6)))) u0
lemma kN:U qN ec 8:=c7 (O (F (F o2))) (J (c4 (N (N (H (G f6)))) kM) a3) (F O3)
lemma kO:U 45801974400 dx 7:=Z (O (G (G f6))) u0
lemma kP:U 61069299200 dx 7:=Z (O (N (G (G f6)))) u0
lemma kQ:U 61069069824 ec 4:=Z (N (N (G (G f6)))) C1
set_option maxHeartbeats 0 in
lemma Wq:a5 pY 43084025514 qo fz lk 0x56528cab5 10 [] Hs ec=true:=by decide +kernel
lemma kR:U pY ec 10:=c7 (N (F (F o2))) (J kF (J kG (J kL (J kN (J (c4 (N (N (H (G f6)))) kO) (J (c4 (N (N (H (G f6)))) kP) (J kQ a3))))))) Wq
lemma kS:V b5 ec 13 ec:=g3 f9 g4 (O (F (G f6))) kR
lemma kT:V b5 ee 13 ee:=g3 f9 g4 (O (N (F (G f6)))) Lp
lemma kU:V b5 ej 13 ej:=g3 f9 g4 (N (N (F (G f6)))) X4
lemma kV:V b5 eh 13 eh:=g3 f9 g4 (O (I (F f6))) J0
lemma kW:V b5 ei 13 ei:=g3 f9 g4 (O (N (I (F f6)))) Ln
lemma kX:V b5 dt 13 dt:=g3 f9 g4 (N (N (I (F f6)))) W9
lemma kY:V b5 eb 13 eb:=g3 f9 g4 (O (H (F f6))) Kx
lemma kZ:V b5 ew 13 ew:=g3 f9 g4 (O (N (H (F f6)))) Jz
lemma lA:V b5 el 13 el:=g3 f9 g4 (N (N (H (F f6)))) W6
lemma lB:V b5 fh 13 fh:=g3 f9 g4 (O (G (F f6))) Jr
lemma lC:V b5 ez 13 ez:=g3 f9 g4 (O (N (G (F f6)))) (c4 (O (F (G (G a7)))) I8)
lemma lD:V b5 fj 13 fj:=g3 f9 g4 (N (N (G (F f6)))) Kt
lemma lE:V b5 fb 13 fb:=g3 f9 g4 (I (F (F f6))) (c4 (O (G (G (G a9)))) I8)
lemma lF:V b5 fm 13 fm:=g3 f9 g4 (H (F (F f6))) (c4 (O (I (G (H b6)))) I8)
lemma lG:V b5 fd 13 fd:=g3 f9 g4 (G (F (F f6))) Lj
lemma lH:V b5 fo 13 fo:=g3 f9 g4 (F (F (F f6))) (c4 (O (H (I (G b6)))) Le)
abbrev Si:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:c8 b5 h9 ic fr 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(p4 fr 0 0 13 [] b5 (m1 b5 h9 [] a6)).all (fun s=>Si.any (fun m=>s.ws.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:c9 b5 13:=Qq Sm f9 Qo (J lH (J lG (J lF (J lE (J lD (J lC (J jL (J lB (J Ys (J lA (J kZ (J kY (J kX (J aK (J kW (J kV (J kU (J kT (J kS (J kE (J jK (J kD (J kC (J kB (J kA (J jZ (J jY (J iJ (J jX (J jW (J jV (J jU (J jT (J jS (J hX (J jR (J jQ (J jP (J jO (J jN (J jM (J gQ (J gB (J fB (J eZ (J eD (J dH (J cH (J Ym a3)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev N7:List (Nat×Nat):=[(32,8),(14,2),(26,31),(26,13),(26,19),(26,7),(7,1),(2,34),(8,16),(8,22),(20,10),(19,28),(2,4),(16,35),(16,17),(4,23),(14,11),(13,29),(10,5),(11,30),(10,12),(2,18),(8,6),(7,24),(6,0),(5,33),(4,15),(0,21),(2,9),(1,27),(0,3)]
abbrev y8:Nat:=6661853679
lemma Bh:y8≠0/\y8≠b5:=by decide +kernel
lemma Pu:w6 (Cb.map (fun p=>(y8:ℕ).testBit (6*p.1.val+p.2.val)))=y8:=by decide +kernel
lemma Rt:l8 N7 b5=b5:=by decide +kernel
lemma Qn:l8 N7 y8=h9&&&b5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:(E7 b5).image (l8 N7)=E7 b5:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,U4 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6661853679:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j6 b5 (E7 b5) (g6 y4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Sn i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g6 y4 i=0
      . exact Or.inl hx0
      . by_cases hx1:g6 y4 i=b5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Ri Cd (Nat.le_of_not_lt h))
 have hfin:g6 (H7 C.gates y4) C.output=y8:=by
  rw [← Pu,g6,Rv,List.map_map]
  congr 1;unfold y4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=G7 (nu2:=1) (Rw y8 C.gates hF Bh.1 Bh.2 12 y4 (E7 b5) Cd Tw hinv C.output hfin) hs (by rw [Ns];exact hN)
 have moved:=Al N7 b5 y8 13 1 (E7 b5) hb
 rw [Rt,Qn,Qm] at moved
 exact Re moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Vf (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6661853679:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124811__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def U6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[7,11]⟩,⟨.or,[2,10]⟩,⟨.or,[3,13]⟩,⟨.or,[4,7]⟩,⟨.or,[0,15]⟩,⟨.and,[4,12]⟩,⟨.and,[1,6]⟩,⟨.or,[16,18]⟩,⟨.or,[2,8]⟩,⟨.or,[19,20]⟩,⟨.and,[14,19]⟩,⟨.or,[17,22]⟩,⟨.not,[23]⟩,⟨.and,[21,24]⟩],25⟩
theorem Vc:PEqualNP.MetaComplexity.FanInTwo U6:=by
 intro g hg
 simp only [U6,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124811__k14_aux
open PEqualNP.Outside.V_meta_124811__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124811__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨U6, Vc, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Vf C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
