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
namespace PEqualNP.Outside.V_meta_124802__k15_aux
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
def m7:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m7 u (un - 1) (insert z d) av)
def Fa (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q3 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fa bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q3 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q3 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma C1 {k d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av) (f:d<=nu2) :
  k5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma P4 {k n d nu2:ℕ} {av:ad α} (h:k5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k5 bop uop goal n nu2 av:=by
 have h1:k5 bop uop goal k nu2 av:=C1 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma E3 {k nu:ℕ} {av1 av2:ad α} (h:k5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma W8 {u un:ℕ} {d av1 av2:ad α}
  (h:m7 bop uop u un d av1) (f:av2 ⊆ av1):m7 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ea {u un m mn:ℕ} {d av:ad α}
  (hr:m7 bop uop u un d av) (hb:k5 bop uop goal m mn av) :
  k5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C1 (E3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Dm {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av) :
 m7 bop uop (u+1) un d av:=inl h
lemma Do {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m7 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dp {u un:ℕ} {d av:ad α} (h:m7 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m7 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Dj {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m7 bop uop u un h s) (hs:q3 bop uop isU s z s') :
  m7 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using W8 (Do hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using W8 (Dp hr ha hz) (ce z e)
lemma Dk {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dy {k nu:ℕ} {av:ad α} (h:k5 bop uop goal k nu av) :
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
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Dk i (by omega)⟩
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
lemma Df {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,E3 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,E3 hb f⟩)
lemma n9 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Va (D:α->Prop) (hd:D goal)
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
lemma Vb (D:α->Prop) (hd:D goal)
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
lemma X4 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=n9 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=n9 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def I0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fa bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (I0 bop uop false ls s z s'/\n2 nu z zs s') \/
   (0 < nu/\I0 bop uop true ls s z s'/\n2 (nu - 1) z zs s')
variable {bop uop goal}
lemma n6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n2 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Vg {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=n9 (n6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=n9 (n6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Wi {k j:ac} {s0 s1 i3:ad ℕ} {z1 z2:ℕ}
  (h1:q3 bop uop k s0 z1 s1) (h2:q3 bop uop j s1 z2 i3)
  (v:¬ I0 bop uop j z1 s1 z2 i3) :
  (∃ s' ⊆ s0,q3 bop uop k s' z1 i3) \/
  (z2 < z1/\∃ sm,q3 bop uop j s0 z2 sm/\q3 bop uop k sm z1 i3):=by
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
def F1:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F1 xs ys)
 | _,_=>False
lemma Vf (d:W ℕ) {xs ys:W ℕ} (h:F1 xs ys) :
  F1 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Wu:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F1 ys xs:=by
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
   (q3 bop uop false s0 z sm/\r0 bop uop un zs sm s) \/
   (0 < un/\q3 bop uop true s0 z sm/\r0 bop uop (un - 1) zs sm s)
lemma Vs {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i3:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:r0 bop uop u2 q s1 i3) :
  r0 bop uop (u1+u2) (p++q) s0 i3:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Wj {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i3:ad ℕ} {z:ℕ}
  (h1:r0 bop uop un p s0 s1) (h2:q3 bop uop isU s1 z i3) :
  r0 bop uop (un+isU.toNat) (p++[z]) s0 i3:=by
 apply Vs h1
 cases isU with
 | false=>exact ⟨i3,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i3,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Ut {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Vc {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r0 bop uop un p s0 s) :
  m7 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i3:ad ℕ),
   m7 bop uop u un0 e s1->r0 bop uop un1 p s1 i3 ->
   m7 bop uop (u+p.length) (un0+un1) e i3:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i3 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i3 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Dj hr i;have d:=ih (u+1) un0 un1 sm i3 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Dj hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i3 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Uw:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r0 bop uop d L f e/\q3 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Vq {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ F1 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r0 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q3 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    I0 bop uop n (l.getLastD 0) s z2 d /\
    n2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:I0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Uw prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Wi zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m7 bop uop prev_rev.reverse.length zf ze s' :=
        W8 (Vc hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Df w
       have zi:k5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C1 (Ea zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Dy zi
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
        Dk (Ut u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:F1 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Vf prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r0 bop uop (h+n.toNat) (l++[z2]) s0 d:=Wj x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Wm {k nu:ℕ} {g:ad ℕ} (h:k5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Dy h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Wu t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Vq hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Yd {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Yn {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Up {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Yd L f c h1 h2
lemma Uq {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Yn L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Yf {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma N9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Eu {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma P9 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o7 (x:ℕ):c7 x 0=x % 64:=by rw[P9];simp
lemma o6 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[P9,P9,Nat.div_div_eq_div_mul,cn,co]
lemma t7 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o8 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o7] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[o6] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o7,o7,o7,g]
    | succ l=>rw[o6,o6,o6,h];exact f l (dc hl)
lemma l7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o7] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[o6] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o7] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o6] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o7,o7,o7,f]
  | succ l=>rw[o6,o6,o6,i];exact e l (dc hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def k8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k8 K rest
lemma t5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32<=c7 x l):=by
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
    | zero=>rw[o7];exact h0
    | succ l=>rw[o6];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o7] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o6] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma O1 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  k8 K d < 64^d.length /\
  ∀ l < d.length,c7 (k8 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k8;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o7];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o6];have g:((32+K - p.2)+64*k8 K e)/64=k8 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ac {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Q3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Xa {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Vz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Wl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Xb {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xg {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n3:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n3 n
lemma Y1 (L:ℕ):n3 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n3;rw[cn,co];omega
lemma H3 (L l:ℕ) (hl:l < L):c7 (n3 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n3
  cases l with
  | zero=>rw[o7];omega
  | succ l =>
   rw[o6];have d:(1+64*n3 L)/64=n3 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Uv (L:ℕ):f7 L=32*n3 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f7 n3;rw[ih];omega
lemma Wd (L:ℕ):shiftRight (f7 L) 5=n3 L:=by
 change (f7 L)>>>5=n3 L;rw[Nat.shiftRight_eq_div_pow,Uv];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma I6 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Eh {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Du:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o7] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o6] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Xh {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Xo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Y4 (a b:ℕ):a<=a|||b:=by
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
lemma Y0 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Y4 (a&&&b) a
lemma Dv (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Y0 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Er (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma I1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Dq {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j7 M' av (a&&&M')) (hb:j7 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j7 M' av (z&&&M') \/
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
       . rw[ha1,bl,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Dr {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j7 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[I1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma t6 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dd {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e8 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k5 (e8 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (t6 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,j7 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[t6] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j7 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (t6 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,Nat.zero_or];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (t6 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bn,cm];exact k
           . rw[r8,h1,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (t6 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Dq av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,t6,t6,I1 z2];constructor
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
    . have i:j7 M' av (z&&&M'):=by
       rcases (t6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C1 hb' (by omega)⟩
    . rcases Dr z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C1 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w3:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w3 l
lemma Z5 (l:W ac) (i:ℕ):(w3 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w3]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w3,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w3];cases b
   . simp
   . simp;omega
lemma R3 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma iX (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w3 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[R3,ih,bL,w3];cases w.testBit pq.1<;>simp
lemma iW (d:W (ℕ×ℕ)) (w:ℕ):q6 d w=w3 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q6 tl w))) (Nat.mul 2 (q6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[R3,ih,bL,w3];cases w.testBit pq.2<;>simp
lemma Ef {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[iX,Z5,Ef]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[iW,Z5,Ef]
lemma Yv (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma Zg (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma Yt (d:W (ℕ×ℕ)) (a b:ℕ):q6 d (a&&&b)=q6 d a&&&q6 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma Zb (d:W (ℕ×ℕ)) (a b:ℕ):q6 d (a|||b)=q6 d a|||q6 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma Yw {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Yu {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q6 d (M^^^a)=(2^d.length - 1)^^^q6 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def I8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Z8 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def s7 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Z8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Z8 (p,q)).map fun q=>(p,q))
lemma X9 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ s7 M d cells<->pq ∈ I8 M d cells:=by
 simp only[s7,I8,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Z8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Z0 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ s7 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[X9] at e;simp only[I8,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i1 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n5 where
 | nil:n5
 | cons:J->ℕ->n5->n5
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d5 where
 | nil:d5
 | cons:J->ac->ℕ->d5->d5
section FastEval
def h9 (n:ℕ) (f:ℕ->ac):ac:=f n
def N0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):h9 n f=f n:=rfl
lemma Am {α:Type} (n:ℕ) (f:ℕ->α):N0 n f=f n:=rfl
lemma e9 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i2 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A7 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma Yx (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=true:=by
 unfold i2;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Yi (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A7 ls a s=true:=by
 unfold A7;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o2 (ls a b s:ℕ):i2 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i2;simp only[g3]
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
def c9 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma z9 (d:ac):c9 d []=0:=rfl
lemma n7 (d:ac) (w:J) (ws:W J):c9 d (w::ws)=(e7 d w)|||c9 d ws:=rfl
lemma z5 (d:ac) (l1 l2:W J):c9 d (l1++l2)=c9 d l1|||c9 d l2:=by
 induction l1 with
 | nil=>simp[z9]
 | cons x xs ih=>simp[n7,ih,bk]
lemma Y7 (d:ac) (l:W J):c9 d l.reverse=c9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z5,ih,n7,n7,z9,cs,bl]
lemma l8 (d:ac) (ws:W J) (r:ℕ) :
  (c9 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[z9]
 | cons w ws ih=>simp[n7,ih]
def b6 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b9 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def F3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=F3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i3::_=>lor (e7 d w2) i3::e
  | _,[]=>[0]
lemma Xs (d:ac):∀ ws:W J,
  F3 d ws=match ws with | []=>[] | _::tl=>c9 d tl::F3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F3
   simp only[ih];rfl
lemma m2 (ws:W J):b6 ws=c9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b6 ws)=lor w.s0 (c9 false ws);rw[ih]
lemma j6 (ws:W J):b9 ws=c9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b9 ws)=lor w.s1 (c9 true ws);rw[ih]
def q5:W J->n5
 | []=>.nil
 | w::tl=>.cons w (b6 tl) (q5 tl)
def f4:W J->e6
 | []=>.nil
 | w::tl=>.cons w (b9 tl) (b6 tl) (f4 tl)
def F0 (l:n5):W J:=n5.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l5 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma X8 (ws:W J):F0 (q5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F0 (q5 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l5 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l5 (f4 tl)=w::tl;rw[ih]
def Al (ws:W J) (k:ℕ->e6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma Q5 (ws:W J) (k:ℕ->e6->ac) :
  Al ws k=k (b6 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b6 l) (b9 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d5
 | []=>.nil
 | w::tl=>.cons w (ck w) (b9 tl) (f5 ck tl)
def k7 (l:d5):W J:=d5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m3 (ck:J->ac) (ws:W J):k7 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k7 (f5 ck tl)=w::tl;rw[ih]
def Ai (pz h:ℕ) (ws:W J) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma Q0 (pz d:ℕ) (ws:W J) (k:ℕ->d5->ac) :
  Ai pz d ws k=k (b6 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d5->ac),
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
    l k2=k2 (b6 l) (b9 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Z7 (ws:W J) (k:ℕ->d5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Ei (ws:W J) (k:ℕ->d5->ac) :
  Z7 ws k=k (b6 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b6 l) (b9 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Q8 (ws:W J) (k:ℕ->n5->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n5->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma Q4 (ws:W J):∀ k,Q8 ws k=k (b6 ws) (q5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Q8 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e0:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e0 tl
lemma I5 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma P6 (l1 l2:W J):e0 (l1++l2)=(f6 l1&&&f6 l2)|||e0 l1|||e0 l2:=by
 induction l1 with
 | nil=>simp[f6,e0]
 | cons w tl ih =>
  simp only[ci,e0,f6,I5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e0 tl).testBit r<;>cases (e0 l2).testBit r<;>rfl
lemma P1 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,I5,ih];simp[f6,bl]
lemma Z2 (l:W J):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,P6,P1,ih];simp only[f6,e0,cs,Nat.and_zero];rw[bo,bl]
lemma Z3 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma H4 (ws:W J) (r:ℕ) :
  (e0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e0,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z3,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z3,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma t8 (ws:W J):∀ s d k,
  r9 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e0 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f6,e0]
 | cons w tl ih =>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,e0,i7,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e0 tl).testBit r<;>rfl
def Es (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Xj (ws:e6):∀ s d k,Es ws s d k=r9 (l5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m4 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w7 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n4 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w7 d w|||n4 d tl
lemma O8 (d:ℕ) (l1 l2:W J) :
  n4 d (l1++l2)=n4 d l1|||n4 d l2:=by
 induction l1 with
 | nil=>simp[n4]
 | cons w tl ih=>simp[n4,ih,bk]
lemma X7 (d:ℕ) (l:W J):n4 d l.reverse=n4 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O8,ih];simp[n4,bl]
lemma Wp (d:ℕ) (ws:W J) (r:ℕ) :
  (n4 d ws).testBit r=ws.any (fun w=>(w7 d w).testBit r):=by
 induction ws with
 | nil=>simp[n4]
 | cons w tl ih=>simp[n4,ih]
def n8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma P5 (d:ℕ) (ws:W J):∀ e k,
  n8 d ws e k=(ws.all (m4 d)&&k (e|||n4 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n8,n4]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (n8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (n8 d tl (lor e w.a0) k) (n8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m4,w7,n4,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def J1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Xi (d:ℕ) (ws:e6):∀ e k,J1 d ws e k=n8 d (l5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (J1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (J1 d tl (lor e w.a0) k) (J1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def k9 (f:ℕ) (ws:W J):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;n8 e ws 0 fun g=>beq g f
lemma I4 (d:ℕ) (ws:W J) :
  k9 d ws=(ws.all (m4 (d^^^e0 ws))&&beq (n4 (d^^^e0 ws) ws) d):=by
 unfold k9;rw[t8,P5];simp
def Y2 (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun i3 d2 =>
 Es e i3 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n8 d i l fun c1 =>
    n8 d j c1 fun c2 =>
    J1 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A8 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma O0 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  Y2 g nw.s0 nw.s1 nw.a0 e f d =
   k9 g (nw::e5 e f (l5 d)):=by
 unfold Y2;rw[t8,t8,Xj,t8,I4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e0 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e0 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l5 d))|||e0 (l5 d))) =
   e0 (nw::e5 e f (l5 d)):=by
  simp only[e5,e0,P6,I5,Z2,P1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f6 (l5 d)).testBit r<;>cases (e0 (l5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e5 e f (l5 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e5 e f (l5 d))
 simp only[g3,Xi,P5,e5,all_cons,all_append,all_reverse,
  m4,w7,n4,O8,X7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Z6 (ws:d5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ee (ws:d5):∀ s d k,Z6 ws s d k=r9 (k7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (d:ℕ) (ws:d5) (e:ℕ) (k:ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ed (d:ℕ) (ws:d5):∀ e k,z8 d ws e k=n8 d (k7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z8 d tl (lor e w.a0) k) (z8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def N6 (j m k l:ℕ) (e:J) (h i:W J) (f:d5):ac :=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r9 i s1 d1 fun i3 d2 =>
 Z6 f i3 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (n8 d h (lor g e.s0) fun c1 =>
      n8 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (n8 d h (lor g e.a0) fun c1 =>
      n8 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (n8 d h (lor g e.s1) fun c1 =>
      n8 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:J) (f g:W J) (e:d5) :
  N6 i nw.s0 nw.s1 nw.a0 d f g e =
   k9 i (nw::d::e5 f g (k7 e)):=by
 unfold N6;rw[t8,t8,Ee,t8,I4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e0 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e0 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k7 e))|||e0 (k7 e))) =
   e0 (nw::d::e5 f g (k7 e)):=by
  simp only[e5,e0,f6,P6,I5,Z2,P1,i0,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e0 f).testBit r<;>cases (f6 g).testBit r<;>cases (e0 g).testBit r <;>
  cases (f6 (k7 e)).testBit r<;>cases (e0 (k7 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (nw::d::e5 f g (k7 e)) from congrArg (i^^^·) j]
 set h:=i^^^e0 (nw::d::e5 f g (k7 e))
 simp only[g3,Ed,P5,e5,all_cons,all_append,all_reverse,
  m4,w7,n4,O8,X7,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def N5 (k h g f:ℕ) (i j:W J) (e:d5):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun i3 d2 =>
 Z6 e i3 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n8 d i l fun c1 =>
   n8 d j c1 fun c2 =>
   z8 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma N3 (g:ℕ) (nw:J) (e f:W J) (d:d5) :
  N5 g nw.s0 nw.s1 nw.a0 e f d =
   k9 g (nw::e5 e f (k7 d)):=by
 unfold N5;rw[t8,t8,Ee,t8,I4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e0 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e0 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k7 d))|||e0 (k7 d))) =
   e0 (nw::e5 e f (k7 d)):=by
  simp only[e5,e0,P6,I5,Z2,P1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f6 (k7 d)).testBit r<;>cases (e0 (k7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (nw::e5 e f (k7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e0 (nw::e5 e f (k7 d))
 simp only[g3,Ed,P5,e5,all_cons,all_append,all_reverse,
  m4,w7,n4,O8,X7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Ad (d:ℕ) (ws:W J)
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
lemma Ej (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ad d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m4 d w) with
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
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ad;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma Zh (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def s6 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)) false (beq z 0)
def n0 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z 0)
def n1 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)
lemma Eg {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  s6 d z ws=true:=by
 unfold s6;simp only[g3,Zh]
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
lemma Vd {d z:ℕ} {ws:W J} (h:s6 d z ws=true) :
  n0 z ws=true:=by
 unfold s6 at h;unfold n0;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Vm {d z:ℕ} {ws:W J} (h:s6 d z ws=true) :
  n1 d z ws=true:=by
 unfold s6 at h;unfold n1;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i5 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k4 (xs:W J):∀ d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def u4 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Ep (d:ℕ) (ws:W J):u4 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[u4];rfl
  | cons _ _=>simp[u4]
def u6 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x9 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g8 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma v7 (ws:W J):g8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g8 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Ae (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b6 l) (b6 j)) a.a0;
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
     (s6 k tt ws))
    (beq (land f d) d))
  (A7 ls a.tt tt)
def C4 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Ae k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def H9 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n5) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i5 s (F0 l) fun m=>i5 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n0 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def I2 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n5) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i5 t (F0 l) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def I3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n5) (f:W J) (e:ℕ):ac :=
 n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (I2 o n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (H9 n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E8 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n5) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i5 z0 (F0 t) fun m=>i5 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i5 z0 (F0 t) fun m=>i5 z m fun r=>k nw r)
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
def P7 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n5) (i:W J) (g:ℕ):ac:=n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E8 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E8 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) r [] g)) t i g
def A0 (ls:ℕ)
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
def v5 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac)
  (l1:d5):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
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
     (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def I7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i5 o (k7 j) fun m=>i5 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n0 tt ws)
def J0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d5) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i5 p (k7 j) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 l tt ws)
def C2 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i5 q (k7 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n0 tt ws)) (N6 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (beq (land i f) f)
def C3 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i5 q (k7 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 t tt ws)) (N6 s h g l d o q k)) (A8 s j h l d.s0 d.a0)) (beq (land i f) f)
def Z1 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i5 s (k7 j) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n0 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Z4 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i5 t (k7 j) fun m=>i5 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D9 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (I7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def E2 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d5) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (J0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def O5 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C2 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (I7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def O6 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (J0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o4 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z1 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C2 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C2 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (I7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o5 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z4 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (J0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Ag (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (D9 l e d pz h ws a b j f i k g tt)
       (O5 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (O5 l e d pz h ws a b a j f i k g tt)
       (o4 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Ak (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d5) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E2 i m e d pz h ws a b k f j l g tt)
       (O6 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (O6 i m e d pz h ws a b a k f j l g tt)
       (o5 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Y5 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d5):ac :=
 let dA:=D9 s o k pz r ws
 let dO:=E2 v s o k pz r ws
 let m (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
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
     (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def F4 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d5):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=D9 m h e pz l ws
   let drO:=E2 n m h e pz l ws
   let doA:=Ag m h e pz l ws
   let doO:=Ak n m h e pz l ws
   r9 ws 0 0 fun _ d =>
   Ad (xor m d) ws
    (Ai pz h ws fun _ p=>v5 ls doA doO p)
    (fun v1 =>
     v5 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v5 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Y5 n m h e ls pz l ws l1d))
  (Ai pz h ws fun _ p =>
   v5 ls (o4 m h e pz true l ws) (o5 n m h e pz true l ws) p)
  (beq o m)
def H6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d5) (tt:ℕ):ac :=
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
        i5 t (k7 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n0 tt ws))
      (N5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def H8 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d5) (tt:ℕ):ac :=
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
        i5 t (k7 k) fun m=>i5 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 u tt ws))
      (N5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ab (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i5 p (l5 f) fun m=>i5 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i5 p (l5 f) fun m=>i5 o m fun r=>k nw r)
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
       (Y2 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A0 ls za zb l2
def J7 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d5):ac :=
 Bool.rec
  (v5 ls (fun a _ b _=>H6 h e d pz f ws a b)
          (fun a _ b _=>H8 i h e d pz f ws a b) j)
  (Al ws fun _ l2=>Ab i h e d ls pz f ws l2)
  (beq g h)
def J8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i5 p (l5 f) fun m=>i5 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i5 p (l5 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (Bool.rec (n0 tt ws) (n1 zb tt ws) w)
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
 A0 ls y za l2
def Q1 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g8 ws;let d:=succ nk;Bool.rec (Bool.rec false (Q8 ws fun h l0=>Bool.rec false (Bool.rec (P7 j k g e d sz ls pz f ws l0 [] 0) (I3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u4 i ws)
def Q6 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g8 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Al ws fun d l2=>Bool.rec (C4 h j g d ls pz true i ws ws []) true (J8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Z7 ws fun d l1d=>Bool.rec (C4 h j g d ls pz true i ws ws []) true (F4 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Z7 ws fun d m=>Bool.rec (C4 h j g d ls pz false i ws ws []) true (J7 h j g f d ls pz k ws m)) (beq sz e)) (Q8 ws fun d l0=>Bool.rec false (I3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u4 l ws)
def v4 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u4 d ws,fun _ _ ws=>u4 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u6 false d f ws,fun _ _ ws=>u6 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x9 false h d f ws,fun _ _ ws=>x9 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(Q1 h d i g e (succ (succ k2)) ih0,Q6 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k6 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (v4 g d e h f k).2 ls pz ws else (v4 g d e h f k).1 ls pz ws
lemma O3 (f e g h d k:ℕ) :
  v4 f e g h d (k+3) =
   (Q1 f e h d (shiftRight d 5) (k+2)
    (v4 f e g h d (k+2)).1,
    Q6 f e h d (shiftRight d 5) (k+2)
    (v4 f e g h d (k+2)).1
    (v4 f e g h d (k+2)).2):=by
 rfl
def A5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i1:=if chkT then (if beq (c9 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if k9 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j8 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i1 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n1 v tt ws else n0 tt ws) then [] else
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
  then A5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A8 g other j n a.s0 a.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A8 g other j n b.s0 b.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def j9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  j8 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j8 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  j9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  j9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E7 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i1 :=
 let tt:=xor h a.tt
 if !A7 ls a.tt tt then [] else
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
def u7 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::post,h,d =>
  E7 g i f e sz ls pz ws a d (h.reverse++post) post ++
  u7 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u5 (f g e nk:ℕ) (p:ac×i1):W (ac×i1) :=
 let sz:=g8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c9 false p.2.ws) g then
   (i4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u7 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma l9 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m0 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i1->ac) :
  (A5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c9 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (k9 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases chkT<;>cases chkS<;>cases beq (c9 false c) d<;>cases k9 d c<;>simp
lemma N7 (nw a b:J) (e f d:W J) :
  c9 false (nw::a::b::e5 e f d) =
   lor (b6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m2,n7,z5,Y7,e7,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma z3 (nw a:J) (e f d:W J) :
  c9 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (b6 e) (b6 f)) (b6 d)) nw.s0) a.s0:=by
 simp only[e5,m2,n7,z5,Y7,e7,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma Wk (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (H9 l e (shiftRight e 5) pz j ws a b k (b6 f) m n (q5 f) (land a.tt b.tt))
   (i2 ls a.tt b.tt (land a.tt b.tt))) =
  (j8 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold H9 j0 j8 e5;simp only[g3,k4,X8,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor k (c9 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n0 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n0 (land a.tt b.tt) ws<;>simp[i,g,m0]
lemma Wr (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (I2 g m e (shiftRight e 5) pz k ws a b l (b6 f) n o (q5 f) (lor a.tt b.tt))
   (i2 ls a.tt b.tt (lor a.tt b.tt))) =
  (j8 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold I2 j1 j8 e5;simp only[g3,k4,X8,m2,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor l (c9 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n1 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 g (lor a.tt b.tt) ws<;>simp[j,i,m0]
lemma O7 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   I3 i l d (shiftRight d 5) ls pz f ws (q5 m) g n =
    (i4 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h9 (lor a.tt b.tt) fun tt=>Bool.rec false (I2 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt=>Bool.rec false (H9 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt)))
    (q5 m) k j =
   (j9 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>Bool.rec false (I2 i l d (shiftRight d 5) pz f ws a b j (b6 h) g k (q5 h) tt) (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt=>Bool.rec false (H9 l d (shiftRight d 5) pz f ws a b j (b6 h) g k (q5 h) tt) (i2 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[j9,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Wk i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using Wr i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold I3
  change Bool.rec (motive:=fun _=>ac) (I3 i l d (shiftRight d 5) ls pz f ws (q5 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Ec (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   P7 h o d (shiftRight d 5) e sz ls pz l ws (q5 r) i n =
    (i4 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (h9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (h9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        E8 h o d (shiftRight d 5) e sz pz l ws g a b j (b6 f) i k (q5 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i2 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j8 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E8 j0 j1 j8 e5
  simp only[f3,g3,A4,k4,X8,m2,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i2 ls a.tt b.tt (land a.tt b.tt)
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
  . cases i2 ls a.tt b.tt (lor a.tt b.tt)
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
  conv_lhs=>unfold P7
  change Bool.rec (motive:=fun _=>ac) (P7 h o d (shiftRight d 5) e sz ls pz l ws (q5 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (h9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (h9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (h9 (lor a.lo b.lo) fun p=>h9 (lor a.hi b.hi) fun q =>
            E8 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (h9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (h9 (land a.lo b.lo) fun p=>h9 (land a.hi b.hi) fun q =>
            E8 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt)))
     (q5 rem2) k j =
    (j9 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) _)) true (h9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[j9,e7,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Y9 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C4 i l e j ls pz d k ws o g=true ->
    (u7 i l e f sz ls pz ws o g (b6 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C4 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[u7,aq,af];rcases h with h1 | h2
  . left;unfold E7;simp only[Ae,g3,k4,m2] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A7 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:s6 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             l9,List.any_cons,bc,bq,p,ak,
             <- u,m2,af]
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
    have r:b6 (a::g)=lor (b6 g) a.s0:=by
     change a.s0|||b6 g=b6 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev H2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev M3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (h9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev M2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (h9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev K3 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev K2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (h9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev R4 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (H2 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev R5 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (M2 ls doAnd doOr a pre rest [] pre1 pre0) (M3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (H2 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev R6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (K2 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (K3 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma P0 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) (land a.tt b.tt)=true ->
   (j8 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (j8 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A0 ls p u (f4 ws)=true ->
   (i4 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (b9 xs) x.s1=b9 (x::xs):=fun x xs=>by
  change b9 xs|||x.s1=x.s1|||b9 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b6 xs) x.s0=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s0=x.s0|||b6 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b9 d) (b9 e)) b.s1=lor (b9 d) (b9 (b::e)):=fun d e b=>by
  change (b9 d|||b9 e)|||b.s1=b9 d|||(b.s1|||b9 e);rw[bk,bl (b9 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b6 d) (b6 e)) b.s0=lor (b6 d) (b6 (b::e)):=fun d e b=>by
  change (b6 d|||b6 e)|||b.s0=b6 d|||(b.s0|||b6 e);rw[bk,bl (b6 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A0;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   H2 p u a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>u a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) tt)) true (h9 (land a.tt b.tt) fun tt=>p a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) tt)=true at h;rw[e9,e9,f3,f3,af,af] at h;simp only[j9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o2 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o2 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M3 ls p u a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[j9,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A4] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   M2 ls p u a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[j9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Y4 a.tt b.tt);exact zf a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K3 ls u a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[j9,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K2 ls p u a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true ->
   (j9 v z o true k sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[j9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Y4 a.tt b.tt);exact zf a b d e f l (o2 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   R4 p u (f4 g) d (b9 d) (b6 d)=true ->
   (i4 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zk:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   R5 ls p u (f4 g) d (b9 d) (b6 d)=true ->
   (i4 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zk:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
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
   R6 ls p u (f4 g) d (b9 d) (b6 d)=true ->
   (i4 v z o true k sz ls pz ws g d (b9 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zk:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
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
      . right;have zu:b9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma O2 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j8 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j8 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b9 d) (b9 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i4 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A0 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (b9 xs) x.s1=b9 (x::xs):=fun x xs=>by
  change b9 xs|||x.s1=x.s1|||b9 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b6 xs) x.s0=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s0=x.s0|||b6 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b9 d) (b9 e)) b.s1=lor (b9 d) (b9 (b::e)):=fun d e b=>by
  change (b9 d|||b9 e)|||b.s1=b9 d|||(b.s1|||b9 e);rw[bk,bl (b9 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b6 d) (b6 e)) b.s0=lor (b6 d) (b6 (b::e)):=fun d e b=>by
  change (b6 d|||b6 e)|||b.s0=b6 d|||(b.s0|||b6 e);rw[bk,bl (b6 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A0;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   H2 q w a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[j9,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>w a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) tt)) true (h9 (land a.tt b.tt) fun tt=>q a b (lor (b9 d) (b9 e)) (b9 f) (lor (b6 d) (b6 e)) (b6 f) d e (f4 f) tt)=true;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M3 ls q w a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[j9,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o2 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Y0 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o2 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M2 ls q w a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[j9,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o2 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dv a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K3 ls w a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j9,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o2 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Y0 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o2 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (j9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b9 d) (b9 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K2 ls q w a d (f4 g) e (lor (b9 d) (b9 e)) (lor (b6 d) (b6 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[j9,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o2 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dv a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   R4 q w (f4 g) d (b9 d) (b6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zs:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   R5 ls q w (f4 g) d (b9 d) (b6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zs:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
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
   (i4 z z2 p true l sz ls pz ws g d (b9 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   R6 ls q w (f4 g) d (b9 d) (b6 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b9 d=lor (b9 d) (b9 []):=by change b9 d=b9 d|||0;simp
     have zs:b6 d=lor (b6 d) (b6 []):=by change b6 d=b6 d|||0;simp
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
      . right;have xa:b9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma O4 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b9 h) d e (f5 ck h) tt =
   fAnd a b f (b9 h) (lor (b6 d) (b6 e)) (b6 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b9 h) d e (f5 ck h) tt =
   fOr a b f (b9 h) (lor (b6 d) (b6 e)) (b6 h) d e (f4 h) tt)
  (ws:W J) :
  v5 ls n o (f5 ck ws)=A0 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b6 xs) x.s0=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s0=x.s0|||b6 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b6 d) (b6 e)) b.s0=lor (b6 d) (b6 (b::e)):=fun d e b=>by
  change (b6 d|||b6 e)|||b.s0=b6 d|||(b.s0|||b6 e);rw[bk,bl (b6 e) b.s0]
 have w:∀ d:W J,b6 d=lor (b6 d) (b6 []):=fun d=>by change b6 d=b6 d|||0;simp
 have z0:∀ a:J,a.s0=b6 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=H2 fAnd fOr a d (f4 g) e f (lor (b6 d) (b6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,H2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=M3 ls fAnd fOr a d (f4 g) e f (lor (b6 d) (b6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,M3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=M2 ls fAnd fOr a d (f4 g) e f (lor (b6 d) (b6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,M2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=K3 ls fOr a d (f4 g) e f (lor (b6 d) (b6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,K3] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=K2 ls fAnd fOr a d (f4 g) e f (lor (b6 d) (b6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,K2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=R4 fAnd fOr (f4 g) d i (b6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,R4];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=R5 ls fAnd fOr (f4 g) d i (b6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,R5];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=R6 ls fAnd fOr (f4 g) d i (b6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,R6];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v5 A0;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B8 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d5) (tt:ℕ) :
  D9 j e d pz h ws a b i f k l g tt =
  o4 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D9 o4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B9 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d5) (tt:ℕ) :
  E2 i k e d pz h ws a b j f l m g tt =
  o5 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold E2 o5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma E4 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d5) (tt:ℕ) :
  Ag l e d pz h ws a ka b kb j f i k g tt =
  o4 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Ag
 cases ka<;>cases kb
 . exact B8 ..
 . simp[O5,o4,g3]
 . simp[O5,o4,g3]
 . rfl
lemma E6 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d5) (tt:ℕ) :
  Ak i m e d pz h ws a ka b kb k f j l g tt =
  o5 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Ak
 cases ka<;>cases kb
 . exact B9 ..
 . simp[O6,o5,g3]
 . simp[O6,o5,g3]
 . rfl
lemma Ds (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d5) :
  Y5 g h e d ls pz f ws l1 =
  v5 ls (fun a _ b _=>D9 h e d pz f ws a b)
         (fun a _ b _=>E2 g h e d pz f ws a b) l1:=by
 unfold Y5 v5;rfl
lemma W9 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d5} {tt:ℕ} :
  o4 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o4 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma X0 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d5} {tt:ℕ} :
  o5 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o5 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d9 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
 h9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (h9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h9 (xor zlo zhi) fun zs1 =>
    h9 (lor (lor (lor (b9 pre) (b9 mid)) (b9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (h9 (land zlo zs1) fun zs0=>h9 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l5 (f4 post)) fun m=>i5 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l5 (f4 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (Bool.rec (n0 tt ws) (n1 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (h9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (k9 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (h9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (h9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Yk (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  F4 m j d (shiftRight d 5) (b6 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i2 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o5 m j d (shiftRight d 5) pz (beq (b6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o4 j d (shiftRight d 5) pz (beq (b6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (j8 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o4,o5,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e9,e9,e9,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold I7 at h1 | unfold J0 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k4,m3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb
     first | unfold C2 at h2 | unfold C3 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j6] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k4,m3] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=y9 j (d9 d false a b) a g i (f5 ck' f);simp only[d9,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=y9 j (d9 d true a b) a g i (f5 ck' f);simp only[d9,↓reduceIte,m3] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb
     first | unfold C2 at h3 | unfold C3 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j6] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k4,m3] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hd:=y9 j (d9 d false a b) b g i (f5 ck' f);simp only[d9,ae,↓reduceIte,m3] at hd;rw[hd] at r)
     | (have hd:=y9 j (d9 d true a b) b g i (f5 ck' f);simp only[d9,↓reduceIte,m3] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b6 ws=j:=beq_eq.mp zf
     first | unfold Z1 at h4 | unfold Z4 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k4,m3] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af]
     first
     | (have hc:=(N7 (d9 d false a b) a b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(N7 (d9 d true a b) a b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o4 j d (shiftRight d 5) pz (beq (b6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o5 m j d (shiftRight d 5) pz (beq (b6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v5 ls fA fO (f5 ck' ws)=true ->
    (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[O4 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l5 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l5 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact P0 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold F4
 cases n:beq (b6 ws) j
 . rw[t8];dsimp only;rw[Ej]
   cases ws.filter (fun w=>!m4 (xor j (0|||(0&&&f6 ws)|||e0 ws)) w) with
   | nil =>
    rw[Q0];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,E4];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E6];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E4] at h;exact h) | (rw[B8] at h;exact W9 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E6] at h;exact h) | (rw[B9] at h;exact X0 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E4] at h;exact h) | (rw[B8] at h;exact W9 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E6] at h;exact h) | (rw[B9] at h;exact X0 h))
     | cons u3 tl3 =>
      rw[Ds];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B8] at h;exact W9 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B9] at h;exact X0 h)
 . rw[Q0];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma Yj (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  J7 l j e (shiftRight e 5) (b6 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i4 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold J7
 cases beq (b6 ws) j
 . intro x
   rw[O4 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>H6 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l5 f)) tt)
    (fun a b y p _ _ g i f tt=>H8 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine P0 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[H6,H8] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j6] at hb m;rw[e9] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k4,m3] at h
    unfold j8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6,aq,bc,l9,m0,af,bq]
    first
    | (have hd:=N3 j (d9 e false a b) g i (f5 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m3] at hd;rw[hd] at n)
    | (have hd:=N3 j (d9 e true a b) g i (f5 (fun _=>false) f);simp only[d9,↓reduceIte,m3] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[Q5];unfold Ab;refine P0 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e9,af] at h;unfold j8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j6] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j6] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k4,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
      first
      | (have hd:=O0 j (d9 e false a b) g i (f4 f);simp only[d9,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=O0 j (d9 e true a b) g i (f4 f);simp only[d9,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k4,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(z3 (d9 e false a b) a g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d9 e true a b) a g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k4,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq]
        first
        | (have hc:=(z3 (d9 e false a b) b g i f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d9 e true a b) b g i f).symm;simp only[d9,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Yl (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  J8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i4 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z7 m n f d sz pz k ws l a b i j e=true ->
   (j8 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b9 i) (b9 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z7,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j6] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k4,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j6] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k4,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j6] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k4,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k4,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,l9,m0,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold J8
 exact P0 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z7,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z7,f3,↓reduceIte] using h))
lemma Xz (f i m g e k2:ℕ) (p:ac×i1) :
  k6 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (u4 i p.2.ws||(u5 f g e (succ (succ k2)) p).any
    (fun q=>k6 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold k6 u5;simp only[s,ae,↓reduceIte,aj,an,O3];unfold Q1;simp only[e9,Q4,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g8 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ec f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[O7 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k6 u5;simp only[s,↓reduceIte,ai,ao,O3];unfold Q6;simp only[e9,Q4,Q5,Ei,m2,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g8 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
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
           . left;exact Yl f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Y9 f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g8 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact Yk f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m2] using hb)
           . right;exact Y9 f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g8 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Yj f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m2] using hb)
         . right
           have y:false=ble (succ (g8 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g8 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Y9 f g e (c9 false p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[O7 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Vh (f d g i e k2:ℕ) (ps:W (ac×i1))
  (k:ps.all (fun p=>!u4 d p.2.ws)=true)
  (j:(ps.flatMap (u5 f i e (succ (succ k2)))).all
   (fun q=>!k6 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!k6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:u4 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:k6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Xz f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u5 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Dl (g d f h e k2:ℕ) (rs:W i1)
  (j:rs.all (fun s=>!u4 d s.ws)=true)
  (i:(rs.flatMap (fun s=>u5 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!k6 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!k6 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Vh g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f8 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def w8 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f8 l)) d) d&&beq (c9 (!beq l.length (k+1)) l) f&&(if beq l.length k then k9 f l else true)
end FastEval
section Soundness
def J2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d7 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q7 pairs w.tt
 hhi:w.hi=q6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:J2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:J2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n3 lanes.length^^^w.c
lemma m9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d7 M e d w) :
  J2 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ac i g;refine ⟨h1,fun he=>(t6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d7 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d7 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d7 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Xf {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d7 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Yz {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d7 M e d a) (hb:d7 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d7 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Yv]
 . rw[ha.hhi,hb.hhi,Yt]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ac u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t4 ha.hb.1,fun l hl=>?_⟩;rw[t7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Q3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9,uP (h2 he).1,vP (h2 he).2,cm]
lemma Zi {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d7 M e d a) (hb:d7 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d7 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Zg]
 . rw[ha.hhi,hb.hhi,Zb]
 . refine ⟨t4 ha.ha.1,fun l hl=>?_⟩;rw[t7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Q3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ac u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,z4 (by rw[bn,cm])]
   . rw[vP h,z4 (by rw[bn,cm])]
lemma Za {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d7 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d7 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Yw (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Yu (fun pq h=>(j pq h).2)]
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
   dsimp only;rw[I1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Xq {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d7 M o e a) (hb:d7 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d7 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Eh (Y1 _) (m9 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Eh (Y1 _) (m9 hb).1;have x:a.c < 64^e.length:=(m9 ha).1;have hbc_lt:b.c < 64^e.length:=(m9 hb).1
 have j:=X1 e.length pz (a.c&&&b.c) m (t4 x) (fun l hl=>by
  rw[t7];have:=v l hl;have:=((m9 ha).2 l hl).1;have:=((m9 hb).2 l hl).1;have:=(Q3 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=r5 (t4 ha.ha.1) (t4 hb.ha.1);have k:zc < 64^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (t4 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Xh h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,I6,H3 _ _ hl,o8]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,I6,H3 _ _ hl,o8]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o8]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o8]
    simpa[d,zc,o8,t7,t,s,z,y] using u
   have i:=l7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Du e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=r5 (t4 ha.hb.1) (t4 hb.hb.1);have k:zc < 64^e.length:=r5 (t4 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Xo h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,I6,H3 _ _ hl,o8]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,I6,H3 _ _ hl,o8]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o8]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o8]
    simpa[d,zc,o8,t7,t,s,z,y] using u
   have i:=l7 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l7 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Du e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Vk {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d7 M e d a) (hb:d7 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,t7,o8]
 . exact Vz h1 h2 h3 h4
 . exact Wl h1 h2 h3 h4
lemma Yp (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yy (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E9 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yg (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D8 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d7 M e i w)
  (h:i9 (e8 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c9 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Va (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Yp M e[r].1 e[r].2) (Yy M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m5 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m5 (k w hw)] at j;simp[hr] at j
lemma X5 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d7 M d f w)
  (h:i9 (e8 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c9 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Vb (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E9 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m8 (i w hw)] at g;simp[hr] at g
lemma C0 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d7 M d g w)
  (h:i9 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c9 false ws=2^d.length - 1:=by
 have f:=n9 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=X4 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E9 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m8 (l w hw)] at i;simp[hr] at i
lemma W6 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e8 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=n9 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=X4 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E9 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E9 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases E9 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Yg M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=n9 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=X4 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E9 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Dn {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d7 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  k9 (2^e.length - 1) ws=true:=by
 rw[I4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e0 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m8 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,l.1,l.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v0 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m5 (h w hw)];simp[hr,m.1,m.2]
  have k:(e0 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m5 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m4;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Wp,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w7;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m8 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w7;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m5 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v0 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w7 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w7 at n;split_ifs at n
       . rw[m5 (h w hw)] at n;simp[hr] at n
       . rw[v0 (h w hw)] at n;simp[hr] at n
       . rw[m8 (h w hw)] at n;simp[hr] at n
lemma X2 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d7 M f l w)
  (h:i9 (e8 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  k9 (2^f.length - 1) ws=true:=by
 have g:=n9 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C0 hp m j h (Nat.le_refl _) (by omega);refine Dn ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l8,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m8 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    W6 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Dn ws j R S hR hS n q
lemma Wq {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d7 M d p w)
  (h:i9 (e8 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c9 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c9 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=n9 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=C0 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l8,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m8 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact W6 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d7 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[l8];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m8 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m8 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v0 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v0 e];simp[hi]
lemma Eb {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d7 M d s w)
  (h:i9 (e8 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A8 (2^d.length - 1) (c9 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=n9 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=C0 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l8,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m8 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact W6 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d7 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[l8];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m5 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c9 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m8 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m8 f];simp[hi,p,o]
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m5 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v0 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v0 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m5 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v0 e,v0 f];simp[hi]
    . rw[v0 e,m8 f];simp[hi]
    . rw[m8 e,v0 f];simp[hi]
    . rw[m8 e,m8 f];simp[hi]
 unfold A8;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma X6 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e8 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  u6 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=N9 j h;simp[u6,ha]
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
     . rcases hz.1 with he | he<;>simp[u6,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[u6,e9,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[u6,e9,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=N9 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[u6,e9,hx,t]
lemma Dw {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e8 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x9 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=X6 xd h h1
   cases ws with
   | nil=>simp[u6] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x9,u6] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[u6,e9,af,beq_eq] at zw;simp only[x9,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[u6] at zw
 . have zy:zs.length=2:=by omega
   have ze:=n9 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i3,
      za.toNat+o.toNat<=nb.toNat /\
      q3 (e8 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q3 (e8 M) (g2 M) o s1 z2 i3/\i3={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i3,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i3,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i3,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i3,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i3,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i3,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i3,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       simp only[x9,e9,af,beq_eq,i0,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[x9,e9,af,beq_eq,i0,i7,r3];rcases zn with he | he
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
        simp only[x9,e9,af,beq_eq,i0,i7,r3];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[x9,e9,af,beq_eq,i0,i7]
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
def h8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma Vr {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d7 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[h8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d7 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(m9 g).2 l hl;simp only[h8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold h8 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q4 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m7 (e8 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j7 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+h8 ws l=32+u+k
lemma Wc {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q4 d e k nu2 pz ws) (hle:f<=nu2) :
  q4 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E0 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d7 M n d w)
  (j:q4 avM_fn d k nu pz ws)
  (z0:i9 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f7 d.length=f7 d.length:=by
 rw[t5 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dd f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ea r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (P4 g (by omega) z)
 have hfc:=Vr z2 y hl;omega
lemma Vn {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i1),
   (c ∈ j8 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c9 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ j8 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c9 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ j9 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,j9,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,j9,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,n7,i7,bk] using hc
lemma Vo {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i1),
   (c ∈ j8 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j8 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact Vn l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,n7,i7,bk] using hc
lemma Wv {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i1),
   c ∈ E7 i j g f sz ls pz ws a (lor d (c9 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ u7 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,u7,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,u7,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n7,e7,i7,bk] using hc
lemma Ek {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):h8 l1 l=h8 l2 l :=
 (hp.map _).sum_eq
lemma Uz {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d7 M zh e a) (n:d7 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q4 y e (k+1) nu pz ws)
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
  q4 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=m9 j;have h:=m9 n;have zn:a.c&&&b.c < 64^e.length:=t4 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (t4 j.hb.1)
  . exact r5 (t4 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,t7,o8]
  . exact Xb h1 h2 h3 h4
  . exact Xg h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[t7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (Q3 h1 h2).1
 have zm:=X1 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l7 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Vk j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m7 (e8 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j7 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c7 a.c l+c7 b.c l+h8 r l:=by
   rw[Ek v l];simp only[h8,bL,da];omega
  have hsum_nwr:h8 (nw::r) l=c7 nw.c l+h8 r l:=by
   simp only[h8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Dq av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Dm zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[t7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Do zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[t7,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:j7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (t6 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
     . rcases (t6 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bn,cm];exact f a q
         . rw[r8,h1,z4 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Xa zz zy).2 zs;rw[t7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::b::r) l=c7 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::a::r) l=c7 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l7 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l7 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h8 (nw::a::b::r) l=c7 a.c l+c7 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Ve {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d7 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q4 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q4 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=m9 zd
 have e:=l7 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m7 (e8 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j7 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c7 a.c l+h8 r l:=by
   rw[Ek v l];simp only[h8,bL,da]
  have hsum_nwr:h8 (nw::r) l=c7 a.c l+h8 r l:=by
   simp only[h8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Dr (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dm t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Dp t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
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
    have q:j7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,I1 (y _ zb)];rcases (t6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
   have hsc:h8 (nw::a::r) l=c7 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma X3 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d7 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (u7 M (2^d.length - 1) i g sz ls pz ws n f (b6 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C4 M (2^d.length - 1) i (b6 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[u7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C4 M (2^d.length - 1) i (b6 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold E7 at h1
    cases hp':A7 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':s6 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,l9,List.any_cons,bc,bq,z,ak,<- ze,m2,af] at h1;simp only[Ae,g3,A4,k4,m2]
    have p:beq (lor (c9 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c9 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l8,m5 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c9 false f) (c9 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c9 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c9 false ws|||a.s1=((c9 false f|||c9 false m)|||a.a0)|||a.s0:=by
         rw[y,z5,Y7,n7,<- Xf o];apply aw;intro j;simp only[au,e7]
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
    have za:b6 (a::f)=lor (b6 f) a.s0:=by
     change a.s0|||b6 f=b6 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma N4 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f7 L)) (f7 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f7 L)) (f7 L)=true) :
  beq (land (sub pz c) (f7 L)) (f7 L)=true:=by
 have d:=l7 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (t5 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=l7 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (t5 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=l7 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t5 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dt {L x1 y1 x2 y2:ℕ}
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
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,i0,o8,t7];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma Q2 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d7 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=m9 hw;have h1:n3 d.length < 64^d.length:=Y1 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[I6,H3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Di {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d7 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b6 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,i0,r3,au,ar,ay] at g;rw[<- g]
 cases d:(b6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b6 ws).testBit r=true:=by
     rw[m2,l8,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b6 ws).testBit r=true:=by
     rw[m2,l8,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Wy {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d7 M d e a) (hb:d7 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i7,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Wz {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d7 M d e a) (hb:d7 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i7,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma O9 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma N8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d7 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c9 false (d9 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  b6 ws=2^d.length - 1:=by
 rw[m2];have ha:d7 M d f a:=l a (g ▸ by simp)
 have hb:d7 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l8]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c9 false (d9 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l8,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Wy ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,O9 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m8 (l w hw)];simp[hr]
lemma Uu (ws:W J) (r:ℕ) :
  (e0 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e0,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e0,au,ar,af,ah,Z3,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D6 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d7 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m4 ((2^e.length - 1)^^^e0 ws) w=false) :
  k9 (2^e.length - 1) (d9 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d7 M e q a:=zh a (z ▸ by simp)
 have hb:d7 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=O9 z t;have s:d7 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d9 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(e0 ws).testBit r=false->(e0 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e0 g).testBit r=true:=by cases h:(e0 g).testBit r<;>simp_all
  rw[Uu] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>H4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d9 n p a b).s1.testBit r=false:=by
   cases h:(d9 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Wz ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d9 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (O9 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (O9 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m4 (o^^^e0 g) w=false:=by
  unfold m4 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e0 ws) f) 0=false->beq (land (o^^^e0 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e0 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e0 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e0 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m5 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e0 g)&&&f).testBit r=false:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e0 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[I4]
 have zf:g.all (m4 (o^^^e0 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma E1 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma De {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Wb {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E1 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E1 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- De g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- De g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Wa {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E1 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E1 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,E1 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Xd {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d7 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f7 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   F4 M (2^zd.length - 1) (f7 n.length) (shiftRight (f7 n.length) 5) (b6 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f7 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((k9 k (d9 e m a b::a::e5 g i d)=true \/
    k9 k (d9 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (j8 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o5 M k e (shiftRight e 5) pz (beq (b6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o4 k e (shiftRight e 5) pz (beq (b6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(m9 q).1,fun l hl=>((m9 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(m9 p).1,fun l hl=>((m9 p).2 l hl).1⟩;have hδ_and:=Dt ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (Q2 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (Q2 q);have hδ_or:=Dt ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (Q2 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (Q2 q)
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i2 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n0 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases u:i2 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨u,?_⟩;simp only[o4,o5,ae,↓reduceIte];apply g0 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb
     first | unfold I7 | unfold J0
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,m3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d9] using zg))
     have xm:ck a=true:=by
      first
      | exact N4 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact N4 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j6] at hb;apply g0 hb
     first | unfold C2 | unfold C3
     apply g0 zx;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d9 e false a b) a g i (f5 ck' d);simp only[d9,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d9 e true a b) a g i (f5 ck' d);simp only[d9,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,m3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d9] using zg))
     have xl:ck b=true:=by
      first
      | exact N4 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact N4 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j6] at hb;apply g0 hb
     first | unfold C2 | unfold C3
     apply g0 zv;simp only[<- j6] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d9 e false a b) b g i (f5 ck' d);simp only[d9,ae,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d9 e true a b) b g i (f5 ck' d);simp only[d9,↓reduceIte,m3] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,m3];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(N7 (d9 e false a b) a b g i d).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Di false za zn zm (beq_eq.mp zl);have zo:beq (b6 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z1;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(N7 (d9 e true a b) a b g i d).symm;simp only[d9,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Di true za zn zm (beq_eq.mp zl);have zo:beq (b6 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z4;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,m3];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (k9 k (d9 e m a b::a::e5 g i d)=true \/
     k9 k (d9 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o4 k e (shiftRight e 5) pz (beq (b6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o5 M k e (shiftRight e 5) pz (beq (b6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i4 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v5 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[O4 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l5 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l5 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact O2 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change F4 M k e (shiftRight e 5) (b6 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold F4
 cases zb:beq (b6 ws) k
 . rw[t8];simp only[Nat.zero_or,Nat.zero_and,r3];rw[Ej]
   cases hf:ws.filter (fun w=>!m4 (k^^^e0 ws) w) with
   | nil =>
    rw[Q0];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E4];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E6];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (k9 k (d9 e m a b::a::e5 g i d)=true \/
        k9 k (d9 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m4 (k^^^e0 ws) w):=by rw[hf];simp
      have zs:=E1 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m4 (k^^^e0 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D6 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D6 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E4,B8];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E6,B9];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k9 k (d9 e m a b::a::e5 g i d)=true \/
         k9 k (d9 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Wb ze o (fun w=>!m4 (k^^^e0 ws) w) hf xh;have zh:m4 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D6 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E4,B8];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E6,B9];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (k9 k (d9 e m a b::a::e5 g i d)=true \/
         k9 k (d9 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Wa ze o (fun w=>!m4 (k^^^e0 ws) w) hf;have zh:m4 (k^^^e0 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[D6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D6 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Ds];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B9];exact id) v
 . rw[Q0];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Xc {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d7 M n za w) :
  (i4 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   J7 M (2^n.length - 1) guard (shiftRight guard 5) (b6 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold J7
 cases z1:beq (b6 ws) l
 . rw[O4 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>H6 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l5 f)) tt)
    (fun a b z2 q _ _ i j f tt=>H8 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine O2 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold H6 | unfold H8
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;apply g0 g;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=N3 l (d9 guard false a b) i j (f5 (fun _=>false) f);simp only[d9,ae,↓reduceIte,m3] at hd;rw[<- hd] at p)
      | (have hd:=N3 l (d9 guard true a b) i j (f5 (fun _=>false) f);simp only[d9,↓reduceIte,m3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,m3];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b6 ws=l:=by
       first
       | exact N8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact N8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b6 ws=l:=by
       first
       | exact N8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
       | exact N8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d9] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[Q5];unfold Ab;refine O2 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n0 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,l9,m0,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g0 hb;simp only[<- j6] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=O0 l (d9 guard false a b) i j (f4 f);simp only[d9,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=O0 l (d9 guard true a b) i j (f4 f);simp only[d9,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,j3];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d9 guard false a b) a i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d9 guard true a b) a i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,j3];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d9 guard false a b) b i j f).symm;simp only[d9,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d9 guard true a b) b i j f).symm;simp only[d9,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k4,j3];exact hn)
lemma Xe (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   J8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j8 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b9 j) (b9 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z7 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i2 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n0 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   | (
    cases f:i2 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,l9,m0,af] at h)
   refine ⟨f,?_⟩;simp only[z7,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k4,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k4,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k4,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k4,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold J8
 exact O2 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z7,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z7,f3,↓reduceIte] using hd⟩)
lemma Wx {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i1)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d7 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u4 target st0.ws||(u5 M (2^pairs.length - 1) (f7 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k6 M target f (2^pairs.length - 1) (f7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   k6 M target f (2^pairs.length - 1) (f7 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g8 st0.ws) (succ (succ (k+2)))=true:=by
  rw[v7];exact ble_eq.mpr t
 cases nb
 . unfold k6 u5;simp only[ae,↓reduceIte,aj,an,O3];unfold Q1;simp only[g3,A4,Q4,m2,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g8 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g8 st0.ws<=succ (k+2):=by
          rw[v7] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ec M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O7 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k6 u5;simp only[↓reduceIte,ai,ao,O3];unfold Q6;simp only[g3,A4,Q4,Q5,Ei,m2,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g8 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g8 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[v7] at s
       cases j:beq (g8 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[v7,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g8 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[v7,beq_eq.mpr he] at i;cases i
           have x:succ (g8 st0.ws) < succ (k+2):=by rw[v7];omega
           rcases d with hb | hu
           . left;exact Xe M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m2];exact X3 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v7];omega) (ble_eq.mpr (by rw[v7];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g8 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m2];exact Xd (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m2];exact X3 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[v7];omega) (ble_eq.mpr (by rw[v7];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g8 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m2];exact Xc (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g8 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g8 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m2];exact X3 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O7 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Xt {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d7 M n f w)
  (xx:q4 xh f (k+3) nb.toNat pz ws)
  (ue:n2 (e8 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:i1) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c9 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i4 M (2^n.length - 1) (f7 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i4 M (2^n.length - 1) (f7 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ u7 M (2^n.length - 1) (f7 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d7 M n f w) /\
    q4 xh f (k+2) nb'.toNat c.pz c.ws /\
    n2 (e8 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n6 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=N9 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f7 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (t5 f.length pz xx.1).mp (E0 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e8 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=X2 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C0 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n6 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=n9 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n2 (e8 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c9 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d7 M n f w) /\
        q4 xh f (k+2) nu_out c.pz c.ws /\
        n2 (e8 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n6 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d7 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d7 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d7 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:s6 M z ws=true :=
      Eg z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i2 ls a.tt b.tt z=true:=Yx ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n3 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d7 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact Yz zg xc
      . subst zw;exact Zi zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Uz (nw:=nw) e zg xc zw rfl hz' ze (Wc xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d7 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q4 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E0 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[t5 f.length zd zn];intro l hl;have yq:=(t5 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=m9 zg;have xq:=m9 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(m9 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l7 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l7 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l7 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l7 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c9 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)=c9 d r:=by
      simp[r,z5,bk]
     have uw:⟨z,zi,m⟩ ∈ j8 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (c9 d l0)) (c9 d l1)) r t e:=by
      unfold j8
      have hpor':i2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i7,<- zw] using un
      have hfr':(if e then n1 M z ws else n0 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Vd uq
       . exact Vm uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Xq vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)) (if d then ye else yr) =
        e7 d nw|||c9 d r:=by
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
       have vf:gd>>>5=n3 f.length:=Wd f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||c9 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i7,r3] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||c9 d r) z0=true:=by simpa[beq_eq,n7] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c9 d r) nw.s0) z0||beq (lor (c9 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Wq hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c9 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,n7,n7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A8 z0 (c9 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Eb hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c9 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,n7,n7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A8 z0 (c9 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Eb hp hnc u (zh ▸ q) hle' (by simp;omega)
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
       apply Vo l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    . have yd:c9 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact X5 hp yb uz
         | true=>simp at hnb0
       . exact C0 hp yf yb uz va (beq_eq.mp xz)
      have zk:n2 (e8 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Vg zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d7 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c9 false m=z0:=fun m _ u zh =>
       X5 hp u (zh ▸ n6 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Eu yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Er M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Eu yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D8 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Er M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D8 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n2 (e8 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n6 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=n9 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:s6 M z ws=true :=
      Eg z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A7 ls a.tt z=true:=Yi ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d7 M n f a:=yb a uj;have xb:∀ w ∈ r,d7 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d7 M n f nw:=by
      subst xw;exact Za (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=Ve (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d7 M n f w:=by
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
     have zf:zi&&&gd=gd:=E0 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[t5 f.length (pz - a.c) zn];intro l hl;have yq:=(t5 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=m9 zg
        have ub:=l7 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c9 false m=z0:=X5 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c9 false l0)) (c9 false t)=c9 false r:=by
      simp[r,z5]
     have vk:⟨z,zi,m⟩ ∈ E7 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c9 false l0)) r t:=by
      unfold E7;have hpor':A7 ls a.tt (xor M a.tt)=true:=by simpa[r3,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':s6 M (xor M a.tt) ws=true:=by simpa[r3,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c9 false l0)) (c9 false t)) a.a0 =
        e7 false nw|||c9 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||c9 false r) z0=true:=by simpa[beq_eq,n7] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||c9 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,n7,n7];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(c9 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(c9 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (c9 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ u7 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ u7 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Wv l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Dz {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d7 M pairs lanes w) ->
   q4 avM_fn lanes k nb.toNat pz ws ->
   n2 (e8 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k6 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=N9 e d
  cases nb<;>simp[k6,v4,Ep,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k6 v4;simp only[ae,↓reduceIte];exact X6 e (n6 d) f
   . unfold k6 v4;simp only[↓reduceIte];exact X6 e (n6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k6 v4;simp only[ae,↓reduceIte];exact Dw e (fun w hw=>(m w hw).sub) z y (n6 d) f
    . unfold k6 v4;simp only[↓reduceIte];exact Dw e (fun w hw=>(m w hw).sub) z y (n6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=n9 (n6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (t5 lanes.length pz j.1).mp (E0 t e m j (n6 d) f)
    apply Wx (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Ep,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Xt hp t e m j d f hg;unfold u5;simp only[v7]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c9 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x6 tt rest
def x7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x7 tt rest
lemma Vu (tt:ℕ) (d:W (ℕ×ℕ)) :
  J2 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o7];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x6 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x6 tt e)/64 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Vv (tt:ℕ) (d:W (ℕ×ℕ)) :
  J2 (x7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o7];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x7 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[o6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x7 tt e)/64 =
       x7 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma I9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d7 M h d w) (i:ws.length<=63) :
  f8 ws < 64^d.length /\
  ∀ l < d.length,c7 (f8 ws) l=h8 ws l/\h8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f8,h8,P9],by simp[h8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d7 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=m9 k
  have j:=X1 d.length w.c (f8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+f8 e) l=c7 w.c l+h8 e l /\
   c7 w.c l+h8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c8:ℕ:=68719476735
def g4:ℕ:=6314802653
lemma Yh:c8=2^i8 - 1:=by decide +kernel
lemma z6 (r:ℕ):c8.testBit r=decide (r < i8):=by
 rw[Yh,ax]
def Ev:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Zo (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y0:W (W ac):=Ev.map Zo
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Cu (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ k5 (e8 M) (g2 M) (g4&&&M) k 1 (Cu M)
def F2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q7 e w.tt)&&beq w.hi (q6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x6 w.tt d)&&beq w.b (x7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n3 d.length) w.c)
def H1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q7 e w
 let hi:=q6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x6 w d
 let b:=x7 w d
 let c:=lor a b
 let nc:=xor (n3 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then t9 xs d else t9 xs (x::d)
lemma P8 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:F2 M e d w=true):d7 M e d w:=by
 unfold F2 at h;simp only[ah,cj,beq_eq,i0,i7,r3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Vu w.tt d
 . rw[hb];exact Vv w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w3 (J.map fun w=>w.getD i false)
lemma Xk (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v3 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Z5,Xk]
lemma Aa {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Z9 {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Xm {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Xl {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma En (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Af {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v3,v3,En]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Xm (by rw[hl _ (Aa h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Z9 (cy h)]
lemma Xv {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v3,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Aa h)];exact hi)
 . rw[Z9 (cy h)];rfl
lemma Yo {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=false:=by
 rw[v3,Z9 (by omega)];rfl
lemma Et {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&c8=x:=by
 apply aw;intro r;rw[ar,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Ew {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||c8=c8:=by
 apply aw;intro r;rw[au,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Ah (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x8 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v3,En]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Xl (w:=J.getD r []) (g:=g);rw[hl _ (Aa h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ey:GateOp->ac
 | GateOp.not=>true
 | _=>false
def v6 (gs:W Gate):ℕ:=(gs.filter fun g=>Ey g.op).length
lemma Ux (C:Circuit):v6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Xx {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j7 c8 av (g5 J i))
  (g:Gate) (hg:Ah g) :
  ∃ z,(j7 c8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c8 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Yo hN;have m:∀ r,i8<=r->c8.testBit r=false:=fun r hr=>by rw[z6];simp;omega
 have hmk':∀ r,r < i8->c8.testBit r=true:=fun r hr=>by rw[z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c8,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c8,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v3,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v3,GateOp.eval],hi i r⟩
  . refine ⟨c8^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g5 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Et (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Et (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v3,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Ew (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Ew (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v3,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c8^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g5 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def J3 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma Ya (gs:W Gate) :
  ∀ J,J3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[J3]
 | cons g gs ih=>intro J;show J3 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Yb (gs:W Gate) (hg:∀ g ∈ gs,Ah g)
  (m:g4≠0) (l:g4≠c8) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j7 c8 av (g5 J i))->∀ o,g5 (J3 gs J) o=g4 ->
   k5 (e8 c8) (g2 c8) g4 gs.length (v6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Xx hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:v6 gs<=v6 (g::gs):=by
   unfold v6;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j7 c8 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Af hl g hi];exact d i
    exact inl (C1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j7 c8 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Af hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j7 c8 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Af hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:v6 (g::gs)=v6 gs+1:=by
     unfold v6;rw[List.filter_cons,ite_eq_left (by simp[Ey,j])];simp
    have h:v6 (g::gs) - 1=v6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Zj:y0.length=i8:=by decide +kernel
lemma Ex:∀ w ∈ y0,w.length=12:=by decide +kernel
lemma H7:g4≠0/\g4≠c8/\g4&&&c8=g4:=by decide +kernel
lemma Ys:(List.range 12).all (fun i =>
 let x:=g5 y0 i
 beq x 0||beq x c8||(a3.map (fun u=>land u c8)).contains x)=true:=by decide +kernel
lemma Yr:w3 (Ev.map (fun p=>(6314802653:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def P3 (i j w:Nat):Nat:=N0 (Nat.pow 2 i) fun pi=>N0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma qg (i j w:Nat):P3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold P3;rw[Am,Am,R3,R3];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Wh (i j w k:Nat) :
  (P3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[qg]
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
def m6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>P3 i j (m6 xs w)
def Y8:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Y8 xs)
lemma H5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m6 xs w).testBit k=w.testBit (Y8 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Wh i j _ k).trans (ih _)
lemma Wf (xs:W (Nat×Nat)):Function.Injective (m6 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Y8 xs).surjective k;simpa only[H5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma We (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a&&&b)=m6 xs a&&&m6 xs b:=by
 apply aw;intro j;simp only[H5,ar]
lemma Wn (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a|||b)=m6 xs a|||m6 xs b:=by
 apply aw;intro j;simp only[H5,au]
lemma Wg (xs:W (Nat×Nat)) (a b:Nat) :
  m6 xs (a^^^b)=m6 xs a^^^m6 xs b:=by
 apply aw;intro j;simp only[H5,ay]
lemma Vw (xs:W (Nat×Nat)):m6 xs 0=0:=by
 apply aw;intro j;simp[H5]
lemma Vi (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k5 (e8 m) (g2 m) g k nu s ->
  k5 (e8 (m6 xs m)) (g2 (m6 xs m))
   (m6 xs g) k nu (s.image (m6 xs)):=by
 let f:=m6 xs;have fi:Function.Injective f:=Wf xs;have z0:f 0=0:=Vw xs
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
      . exact bh.mpr (inl (We xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Wn xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Wg xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l4 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k5 (e8 M) (g2 M) (g4&&&M) k 1 (l4 M A)
def A3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A3 xs (am/2) else A3 xs (am/2)
def B (am:ℕ):W ℕ:=A3 a3 am
lemma Vy {M k:ℕ} (h:d0 M k):V M a3 k:=h
lemma Dx {M k:ℕ} (h:V M a3 k):d0 M k:=h
lemma Ye {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l4 M A ⊆ l4 M A':=by
 intro x hx;simp only[l4,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Dh {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (E3 hb (Ye h))
lemma Vp {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Dh (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma P2 (L:W ℕ):∀ (am a:ℕ),a ∈ A3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Uy (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k :=
 Dh (fun a ha=>P2 a3 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n2 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma W5 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Wm hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Ww (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l4,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def J6 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m1 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=s7 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t9 raw []).map (H1 e f)
def x5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=s7 M d (List.range i8)
 beq (land M c8) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f7 e.length) &&
 beq j (k8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (F2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=s7 M d (List.range i8)
 beq (land M c8) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f7 e.length) &&
 beq i (k8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j2 (M d f g:ℕ):ac :=
 let e:=s7 M d (List.range i8)
 beq (land M c8) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b3 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f7 d.length) &&
 beq f (k8 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b5 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:b3 M g h K f=true) :
  d8 M d e i g h K f=true:=by
 unfold d8;unfold j2 at hb;unfold b3 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Ws (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x5 M d g j h i K f e A =
   (d8 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (F2 M (s7 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Em:∀ (xs d:W ℕ) (y:ℕ),y ∈ t9 xs d<->y ∈ xs\/y ∈ d:=by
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
lemma Wt:∀ (xs d:W ℕ),d.Nodup->(t9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[t9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[t9,ite_eq_left hc];exact ih d h
  . rw[t9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma Zm (d e:W (ℕ×ℕ)) (w:ℕ):(H1 d e w).tt=w:=rfl
lemma Xy (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (H1 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,Zm]
lemma Eq (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m1 M d e A).map J.tt =
   t9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xy _ _ _
lemma Xw {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  F2 M d e (H1 d e y)=true:=by
 unfold F2 H1;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Eo {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ m1 M d e A) :
  ∃ x ∈ A,w=H1 (s7 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[m1,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Em _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Y6 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d8 M d f j g i K e=true) :
  x5 M d f j g i K e (m1 M d e A) A=true:=by
 rw[Ws,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Eq];exact Wt _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Eo hw;exact Xw (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m1 M d e A).map J.tt).contains (land x M))=true
   rw[Eq]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Em _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Eo hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Yf ha hl
lemma Vx {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Us {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (E3 (P4 (Df (n6 d)) f (le_refl 1)) hS)
lemma El {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x5 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>J6 M zu l&&w8 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n2 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=s7 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z0 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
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
 have j:∀ w ∈ l,d7 M i e w:=fun w hw =>
  P8 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l4,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n2 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n6 hpor'
 have zt:l.length<=K+1:=by
  have:=n9 htr';rw[bR za,cb] at this;omega
 have xn:=O1 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=I9 j (by omega)
 have zb:=l7 e.length (k8 K e) (f8 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q4 (fun M'=>l4 M' A) e K 1 (o - f8 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l4 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f8 l)&&&m=m:=by
  rw[x1];exact E0 (avM_fn:=fun M'=>l4 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D8 v j htr';rw[hl,z9] at h1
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
      simp only[i,X9,I8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:w8 zv m o K l=true:=by
  unfold w8;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D8 v j htr'
    . simp only[ai];exact C0 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact X2 v za j htr' t h
    . rfl
 have zw:J6 M zu l=true:=by
  simp only[J6,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>J6 M zu l&&w8 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Vj {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x5 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:w8 zn o j K f=true ->
   !k6 M d ze zn o K true 0 (sub j (f8 f)) f=true) :
  U M A K A:=by
 unfold x5 at zt
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=s7 M d (List.range i8)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z0 M d (List.range i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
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
 have m:∀ w ∈ f,d7 M s e w:=fun w hw=>P8 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l4,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n2 (e8 M) (g2 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=n6 hpor'
 have zu:f.length<=K+1:=by
  have:=n9 htr';rw[bR g,cb] at this;omega
 have xh:=O1 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=I9 m (by omega)
 have zc:=l7 e.length (k8 K e) (f8 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q4 (fun M'=>l4 M' A) e K 1 (j - f8 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l4 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f8 f)&&&o=o:=by
  rw[zj];exact E0 (avM_fn:=fun M'=>l4 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=D8 r m htr';rw[hl,z9] at h1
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
      simp only[s,X9,I8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:w8 zn o j K f=true:=by
  unfold w8;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact D8 r m htr'
    . simp only[ai];exact C0 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact X2 r g m htr' z h
    . rfl
 have h1:=Dz (avM_fn:=fun M'=>l4 M' A) xm xl r v K true 0
  (j - f8 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k6 M d ze zn o K true 0 (j - f8 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma D7 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d8 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f8 (m1 M d e A)),m1 M d e A⟩]:W i1).all
   (fun s=>!k6 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Vj (Y6 k) hL (fun _=>by simpa using i)
lemma Vl {K m:ℕ}
  (d:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (h:U c8 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n2 (e8 c8) (g2 c8) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp d x (P2 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g4&&&c8=g4:=H7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a7 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Vp h h'
lemma a8 (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k:=Uy am h
lemma c6 {M k:ℕ} (h:d0 M k):V M a3 k:=h
lemma d6 {M k:ℕ} (h:V M a3 k):d0 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Ww w hA h1 h2
lemma c0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Vx e h
lemma u8 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Us d h
lemma i6 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=W5 h
lemma N {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def Q7 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dc {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Q7 M A<->x ∈ l4 M A:=by
 simp only[Q7,l4,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m6 xs M) M'&&beq (m6 xs (land g4 M)) (land g4 M')&&(Q7 M A).all (fun x=>(Q7 M' A').contains (m6 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Vi xs M (g4&&&M) k 1 (l4 M A) hb;rw[hM,hT] at hb';apply h;apply E3 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Dc.mp (e x (Dc.mpr hx))
lemma Y3:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A3
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (P2 xs (m/2) x e),Y3 xs (m/2) d.2⟩
  . exact Y3 xs (m/2) d.2
def g6 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c8) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma g9 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (z1:a3.Nodup)
  (d:g6 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c8 (B m) K (B m):=by
 unfold g6 at d;simp only[ah,cj,beq_eq,ble_eq,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&c8=g4:=H7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp p x (P2 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l4,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n6 k
 have g:∀ t ∈ (B m).toFinset,j7 M_sub (l4 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Dd j z0 z zs 1 (B m).toFinset (l4 M_sub (B m)) y g;have q:(B m).Nodup:=Y3 a3 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=true)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=true)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (P4 z2 e (le_refl 1))
def E5 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i1
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W i1) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W i1) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (k9 e l) (beq len K))
       (beq (c9 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W i1) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W i1)
       (Bool.rec (motive:=fun _=>W i1) []
        (E5 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W i1) []
       (N0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W i1) []
         (N0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W i1) []
           (E5 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i1:=E5 h e K g M d (F3 true d) 0 f 0 []
lemma Xu (l1 l2:W J):f8 (l1++l2)=f8 l1+f8 l2:=by
 induction l1 with
 | nil=>simp[f8]
 | cons w ws ih=>change w.c+f8 (ws++l2)=(w.c+f8 ws)+f8 l2;omega
lemma Yc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d7 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma W7 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d7 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c9 d ws).testBit r=false:=by
 rw[l8];simp only[List.any_eq_false];intro w hw;have h1:=Yc (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Dg {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d7 M d f w) (h:c9 false ws=2^d.length - 1) :
  c9 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l8,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l8,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[W7 g r i,ax];simp[hr]
lemma Da {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d7 M d e w) (g:∀ w ∈ ws,d7 M d e w)
  (f:c9 true (l1++l2)=2^d.length - 1) :
  lor (c9 true l1) (c9 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c9 true l1)|||(c9 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z5,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l8,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c9 true ws).testBit r=true:=by
      rw[l8,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[W7 h r j,W7 g r j,ax];simp[hr]
lemma Vt {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d7 M l d w) (o:∀ w ∈ q,d7 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k8 K d - f8 (p++q))&&&f7 d.length=f7 d.length) :
  (k8 K d - f8 p)&&&f7 d.length=f7 d.length:=by
 have u:=O1 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d7 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=I9 n (by omega);have j:=I9 m (by simp at t;omega)
 have i:=l7 d.length (k8 K d) (f8 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l7 d.length (k8 K d) (f8 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t5 d.length _ i.1] at hg;rw[t5 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h8 p f<=h8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[ci,h8];exact Nat.add_le_add_left ih _
 omega
lemma Db {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d7 M e lanes w) ->
   J6 M zb (d.reverse++l2)=true ->
   w8 (2^e.length - 1) (f7 lanes.length) (k8 K lanes) K (d.reverse++l2)=true ->
   (⟨0,k8 K lanes - f8 (d.reverse++l2),d.reverse++l2⟩:i1) ∈
    E5 (2^e.length - 1) (f7 lanes.length) K zb M ws (F3 true ws)
     d.length (k8 K lanes - f8 d.reverse) (c9 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold w8 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c9 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Dg o hnc
  unfold E5
  have zi:(!d.isEmpty&&beq (c9 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (k9 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c9 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k8 K lanes - f8 d.reverse,d.reverse⟩:i1) ∈
   Bool.rec (motive:=fun _=>W i1) [] [⟨0,k8 K lanes - f8 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (k9 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c9 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d7 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d7 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d7 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d7 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold w8 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:c9 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Dg zm hnc
  rw[Xs true (w::ws)];unfold E5;simp only[bp]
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
    Da hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d7 M e lanes x:=fun x hx=>by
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
   have zd:f8 (w::d).reverse=f8 d.reverse+w.c:=by
    rw[be,Xu];change f8 d.reverse+(w.c+0)=_;omega
   have zf:sub (k8 K lanes - f8 d.reverse) w.c =
     k8 K lanes - f8 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d7 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d7 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k8 K lanes - f8 (w::d).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Vt zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c9 true d.reverse) w.s1=c9 true (w::d).reverse:=by
    rw[be,z5];change (c9 true d.reverse)|||w.s1=(c9 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c9 true (w::d).reverse) (c9 true ws)=2^e.length - 1:=by
    apply Da hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Am,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d7 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Wo {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x5 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(u0 zf k g K zr M m).all
   (fun s=>!k6 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x5 at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=s7 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Z0 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k5 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d7 M z0 d w:=fun w hw=>P8 (zd w hw);apply El zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f8 l,l⟩:i1) ∈ u0 zf k g K zr M m:=by
  unfold u0;rw[zi,r,t]
  have h1:=Db xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f8,c9] using h1
 have zg:∀ w ∈ l,d7 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=n9 htr';rw[bR zj,cb] at this;omega
 have x1:=O1 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=I9 zg (by omega)
 have y:=l7 d.length (k8 K d) (f8 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q4 (fun M'=>l4 M' A) d K 1 (g - f8 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l4 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Dz (avM_fn:=fun M'=>l4 M' A) xe xd zn o K true 0
  (g - f8 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f8 l,l⟩ ze;change !k6 M e z1 zf k K true 0 (g - f8 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d8 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u0 j f h K k M (m1 M d e A)).all
   (fun s=>!k6 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Wo (Y6 l) hL i
lemma e4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d8 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u0 j f h K [] M (m1 M d e A)).all
   (fun s=>!k6 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 W5 (b8 k hL i)
lemma w6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d8 M d g j f h K e=true)
  (hL:∀ p ∈ e,d0 p.1 (p.2 - 1))
  (i:(u0 j f h K [] M (m1 M d e a3)).all
   (fun s=>!k6 M d g j f K true s.ls s.pz s.ws)=true) :
  d0 M K :=
 Dx (e4 k (fun p hp=>Vy (hL p hp)) i)
abbrev A6 (cell target ngoal m60 guard k:ℕ) (s:i1):ac :=
 !k6 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Ez (cell target ngoal m60 guard k:ℕ) (q:ac×i1):ac :=
 !k6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u0 M60 GD BI K req M (m1 M T L A)).all (A6 M T NG M60 GD K)
lemma Xp {K u t:ℕ} {masks:W ℕ}
  (z1:d8 c8 g4 t u 0 0 K []=true)
  (v:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=true)
  (z0:(u0 u 0 0 K [] c8 (m1 c8 g4 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c8 (B m) K (B m)) :
  d0 c8 K:=by
 have d:=Y6 (A:=a3) z1;have z:=d;unfold x5 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=s7 c8 g4 (List.range i8)
 have k:∀ w ∈ m1 c8 g4 [] a3,d7 c8 r [] w :=
  fun w hw=>P8 (g w hw)
 apply Dx;apply W5;apply El z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m1 c8 g4 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f8 l,l⟩:i1) ∈
   u0 u 0 0 K [] c8 (m1 c8 g4 [] a3):=by
  unfold u0
  have h1:=Db (lanes:=[]) z2 (fun _ h=>by cases h)
   (m1 c8 g4 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f7,k8] using y)
  rw[q];simpa[f8,c9,f7,k8] using h1
 have h:=bt.mp z0 ⟨0,0 - f8 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Vl v (every m hm) zs hz hp
abbrev dg:=[(15036112896,8)]
abbrev dh:=[(15267323904,8)]
abbrev di:=[(704817834,9)]
abbrev dj:=[(732871360,10)]
abbrev dk:=[(732868608,8),(255651840,7)]
abbrev dl:=B 4094
abbrev dm:=B 4091
abbrev dn:=B 4093
abbrev dp:=B 4079
abbrev dq:=B 3967
abbrev dr:=B 4087
abbrev ds:=B 4031
abbrev dt:=B 3839
abbrev du:=B 4063
abbrev dv:=B 3583
abbrev dw:=B 3963
abbrev dx:=B 4023
abbrev dy:=B 3831
abbrev dz:=B 3070
abbrev ea:=B 3959
abbrev eb:=B 2047
abbrev ec:=B 3807
abbrev ed:=B 3835
abbrev ee:=B 3579
abbrev ef:=B 3966
abbrev eg:=B 3965
abbrev eh:=B 3838
abbrev ei:=B 2046
abbrev ej:=B 4030
abbrev ek:=B 4027
abbrev el:=B 3935
abbrev em:=B 3582
abbrev en:=B 3071
abbrev eo:=B 3837
abbrev ep:=B 3823
abbrev er:=B 3567
abbrev es:=B 2043
abbrev et:=B 4015
abbrev eu:=B 3951
abbrev ev:=B 3069
abbrev ew:=B 2045
abbrev ex:=B 3055
abbrev ey:=B 4029
abbrev ez:=B 3581
abbrev fa:=B 3067
abbrev fb:=B 3999
abbrev fc:=B 2039
abbrev fd:=B 3575
abbrev fe:=B 3551
abbrev ff:=B 2015
abbrev fg:=B 3063
abbrev fh:=4363141380
abbrev fj:=2181570690
abbrev fk:=8726282760
abbrev fl:=34905131040
abbrev fm:=1056964608
abbrev fo:=0xfffffffffffffffffffffffff
abbrev fp:=1090785345
abbrev fq:=17452565520
abbrev fr:=0x7fffffffffffffff
abbrev fs:=67645734912
abbrev ft:=16361780160
abbrev fu:=16515072
abbrev fv:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fw:=258048
abbrev fx:=16361779200
abbrev fy:=0xffffffffffffffffffffffff
abbrev fz:=0xffffffffffffffff
abbrev ga:=0x7ffffffffffffffffffffffff
abbrev gb:=771943342
abbrev gc:=50176125824
abbrev gf:=0x20820820
abbrev gg:=0xfffffffffffffff
abbrev gh:=721599211
abbrev gi:=801045440
abbrev gj:=33806219200
abbrev gk:=990101243
abbrev gl:=0x7ffffffff
abbrev gm:=0x20820
abbrev gn:=50176122880
abbrev gp:=32220243840
abbrev gq:=66537656189
abbrev gr:=15036112910
abbrev gu:=51266908207
abbrev gv:=0xffffffffffffffffffffffffffffffffffff
abbrev gw:=0x820820
abbrev gx:=973319866
abbrev gy:=51266911168
abbrev gz:=50164064302
abbrev ia:=15036113806
abbrev ib:=10856481280
abbrev ic:=0x20820820820820
abbrev ie:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ig:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ii:=0x820820820
abbrev ij:=5505298880
abbrev ik:=16361779215
abbrev il:=255652800
abbrev im:=0x8120778c80d7ce84f8908d1513699
abbrev io:=58902405174
abbrev ip:=771940398
abbrev iq:=1040445374
abbrev ir:=46903767040
abbrev it:=32715573150
abbrev iu:=15036112896
abbrev iv:=0xfffffffff
abbrev iw:=0x20820820820820820820820820820820820820820820
abbrev ix:=956538489
abbrev iy:=0x20820820820
abbrev iz:=50164067200
abbrev ja:=10740080640
abbrev jb:=0x4804c15025435845c5
abbrev jc:=704815146
abbrev jd:=234939264
abbrev je:=234938382
abbrev jf:=453097179
abbrev jg:=16361718720
abbrev jh:=755161965
abbrev ji:=218157888
abbrev jj:=15267323904
abbrev jk:=766958400
abbrev jl:=688036457
abbrev jm:=255651840
abbrev jn:=221512512
abbrev jo:=15267324800
abbrev jp:=10856480768
abbrev jq:=0x820820820820
abbrev jr:=251720655
abbrev js:=187433664
abbrev jt:=5505298432
abbrev ju:=174762
abbrev jv:=0x78c84f8d18907ce80d4d465a1c8042
abbrev jw:=419534400
abbrev jx:=255591375
abbrev jy:=47982840620
abbrev jz:=15036113792
abbrev kc:=14176800768
abbrev kd:=0x7ffffffffffffffffffffff
abbrev ke:=698784320
abbrev kf:=6314802653
abbrev kg:=436315776
abbrev kh:=187478016
abbrev kk:=16357847040
abbrev kl:=0x6126536946d5716757
abbrev km:=715825152
abbrev kn:=184594443
abbrev ko:=0x820820820820820820820
abbrev kp:=7516221440
abbrev kq:=58254
abbrev kr:=51254590400
abbrev ks:=45207962112
abbrev kt:=664697319
abbrev ku:=3728256
abbrev kv:=3727374
abbrev kx:=766774080
abbrev ky:=732868608
abbrev kz:=721423083
abbrev la:=318844947
abbrev lc:=56706990132
abbrev ld:=49085153325
abbrev lf:=47994372096
abbrev lg:=2928640
abbrev lh:=15036056448
abbrev li:=11995754496
abbrev lj:=11995710144
abbrev lk:=0x8593da0dc25855d3600621de4e340228058530848b511
abbrev ll:=0x5220a339f6a121e11741371529205164f1cc7432c0258
abbrev lm:=0x51339f80d6992070813e146342231e
abbrev ln:=4968163712
abbrev lp:=0x1803017824831846052c64478c85c960a74b44c7ce4cf45065161265389459575671771885a75b8de8a18e2
abbrev lq:=0x20820820820820820
abbrev lr:=732871360
abbrev lu:=704817792
abbrev lv:=687868521
abbrev lw:=673462720
abbrev lx:=637692326
abbrev ly:=255651855
abbrev lz:=127582720
abbrev ma:=0x7fffffffffffff
abbrev mb:=66537656128
abbrev md:=62404674082
abbrev me:=51266908160
abbrev mf:=49404373888
abbrev mg:=16110120975
abbrev mh:=15267267456
abbrev mi:=939539673
abbrev mj:=771754926
abbrev ml:=671103177
abbrev mm:=671099276
abbrev mo:=234939278
abbrev mq:=100844066
abbrev mr:=3728270
abbrev ms:=0xfffff
abbrev mt:=0x28040170210358488530760828948a78b64e40f4d07d16126536947156968176da85d8608a1
abbrev mu:=47982837804
abbrev mv:=47256177408
abbrev mw:=1039654720
abbrev mx:=0x820820820820820820820820
abbrev my:=0x10328940f59571b8a1
abbrev mz:=855846963
abbrev nd:=801042479
abbrev nf:=721596459
abbrev ng:=184550091
abbrev nh:=0xffffffffffffff
abbrev ni:=50561570
abbrev nj:=50496034
abbrev nl:=1005567680
abbrev nm:=801042432
abbrev nn:=784001920
abbrev np:=704817834
abbrev nq:=65431146300
abbrev nr:=60222865952
abbrev nt:=49073544000
abbrev nv:=42530402304
abbrev nx:=40349356032
abbrev ny:=29444126400
abbrev nz:=218157901
abbrev oa:=201376512
abbrev ob:=16361717760
abbrev oc:=13962051584
abbrev od:=10905231360
abbrev oe:=0x6006417426c37046852c844e5d48e0
abbrev og:=0x3003c13823434044456066c768864970a74b48c54d50e4cf5905d155385f
abbrev oh:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev oi:=903303168
abbrev oj:=749734700
abbrev ol:=6314790237
abbrev oo:=151031817
abbrev oq:=1040191422
abbrev os:=58902405120
abbrev ot:=53435433009
abbrev ou:=50175937408
abbrev ov:=49085156160
abbrev ow:=45224739328
abbrev ox:=45224738850
abbrev oy:=45207961600
abbrev oz:=45198000162
abbrev pa:=28034843136
abbrev pb:=25082032128
abbrev pc:=15267323918
abbrev pd:=11184768
abbrev pe:=0x820820820820820820
abbrev pf:=0x6006126416537422c844e1545da8e06c36d55c42ca45075615c8e2
abbrev pg:=939535512
abbrev ph:=800852975
abbrev pk:=698616384
abbrev pl:=436209280
abbrev pm:=234881934
abbrev pn:=6042171840
abbrev po:=6042169357
abbrev pp:=5771376064
abbrev pt:=4968161280
abbrev pu:=4966064140
abbrev pv:=12250030
abbrev pw:=108186
abbrev px:=6923904
abbrev py:=57811402805
abbrev ra:=53797928994
abbrev rb:=45156564992
abbrev rc:=44711283305
abbrev rd:=41439879168
abbrev re:=38168309760
abbrev rf:=35987130432
abbrev rg:=30072112896
abbrev rh:=28017951234
abbrev ri:=27262977600
abbrev rj:=25088061440
abbrev rk:=23622410240
abbrev rl:=22906404864
abbrev rm:=16110121920
abbrev rn:=11998638080
abbrev ro:=10856480770
abbrev rp:=10739040770
abbrev rq:=10739040258
abbrev rr:=0x820820820820820
abbrev rt:=0x7434418c22c05c47154138942923d985a2587ce1cc21e
abbrev ru:=0x259259679e59e58e38e78a39e3a249659a69a69a38e4
abbrev rv:=822284337
abbrev rx:=788721711
abbrev ry:=738200364
abbrev rz:=732695232
abbrev sc:=664694823
abbrev sd:=503441310
abbrev se:=469763840
abbrev sf:=0x5435014c24805c558469984f80d7ce78c8d1890207
abbrev sg:=0x3fffffffffffff
abbrev sh:=0x218e3924924862
abbrev si:=0x1802412021c32842c548c54d50e4cf5905d16d985f
abbrev sj:=5505298445
abbrev sk:=5104476180
abbrev sl:=4697621916
abbrev sn:=4297073036
abbrev so:=3994560
abbrev sp:=3408704
abbrev sq:=1747202048
abbrev sr:=0xffffffff
abbrev ss:=0x3ffffffffffff
abbrev su:=64440241980
abbrev sv:=62159588985
abbrev sw:=57811402752
abbrev sx:=55848206388
abbrev sy:=51266718656
abbrev s2:=47982840576
abbrev s3:=30534534940
abbrev s4:=24702185472
abbrev s5:=23628177430
abbrev s8:=23622410262
abbrev s9:=20719939603
abbrev ta:=16110120960
abbrev tb:=15036056462
abbrev tc:=15032443776
abbrev td:=12888048384
abbrev te:=11717420
abbrev tf:=0x59c55b4d951a4985dd
abbrev tg:=0x4804c15025435845c548c4cd50e54f5905d1
abbrev th:=989859579
abbrev ti:=939535772
abbrev tj:=939531353
abbrev tk:=906194358
abbrev tm:=771943296
abbrev tn:=749914880
abbrev tp:=715827840
abbrev tq:=698781696
abbrev tr:=671095117
abbrev ts:=630458725
abbrev tu:=596520960
abbrev tv:=402666713
abbrev tw:=2884288
abbrev tx:=136589760
abbrev ty:=127549474
abbrev tz:=119063040
abbrev ua:=100909602
abbrev ub:=0xfffffffffffffffffffffffffffffffffff
abbrev uc:=0x401c634c4d26587de1442ca4505d675c8e2
abbrev ud:=0x228a2
abbrev ue:=24966
abbrev uf:=0x269a69a69a69a79e78e38e48618628a2
abbrev ug:=0x20820820820820820820820820820820
abbrev uh:=84066848
abbrev ui:=50430466
abbrev uj:=41610
abbrev uk:=3933135
abbrev ul:=33784354
abbrev um:=17007136
abbrev uo:=1597446
abbrev uq:=0x48c4cf5d159050e54d7e165b1c9043
abbrev ur:=0x4804c15825435045c528840e71a8a0
abbrev ut:=0x1c865a4d40427ce84f8908d178c80d
abbrev uu:=971480640
abbrev uv:=906190902
abbrev uw:=766771245
abbrev ux:=749734656
abbrev uy:=673454400
abbrev uz:=671096844
abbrev va:=654473703
abbrev vb:=419534425
abbrev vc:=285282321
abbrev vd:=134230477
abbrev ve:=117490178
abbrev vf:=100843554
abbrev vg:=68719476672
abbrev vh:=65446874940
abbrev vi:=64340627195
abbrev vj:=63250345658
abbrev vk:=62415
abbrev vl:=58888249398
abbrev vm:=50478382016
abbrev vn:=50176122926
abbrev vo:=49085337600
abbrev vp:=49085153280
abbrev vq:=45801802368
abbrev vr:=45107298816
abbrev vs:=40802344960
abbrev vt:=40349358400
abbrev vu:=39258687744
abbrev vv:=34443771904
abbrev vw:=32212379550
abbrev vx:=27924211328
abbrev vy:=27918975488
abbrev vz:=25088062935
abbrev wc:=25088061463
abbrev wd:=25087967232
abbrev we:=23991509014
abbrev wf:=23628177408
abbrev wg:=22554083328
abbrev wh:=21480161280
abbrev wi:=14180208640
abbrev wj:=12888096768
abbrev wk:=10856432128
abbrev wl:=10740040320
abbrev wm:=0x8648a48e2
abbrev wn:=0x8248a48e2
abbrev wo:=7989150
abbrev wp:=3195648
abbrev wq:=0x3ffff
abbrev wr:=93504000
abbrev wt:=7635496960
abbrev wu:=7633661952
abbrev wv:=6442475904
abbrev ww:=5641601024
abbrev wx:=5505286592
abbrev wy:=4301268352
abbrev wz:=4297075072
abbrev xd:=4297072652
abbrev xe:=10750528
abbrev xf:=106522
abbrev xg:=0x929a699659a69a28a38e4924
abbrev xh:=0x8618629249249249258a4924
abbrev xi:=0x24861864
abbrev xj:=946085184
abbrev xk:=939527580
abbrev xl:=872415284
abbrev xm:=834928640
abbrev xn:=822083633
abbrev xo:=715655808
abbrev xp:=704815104
abbrev xq:=687868480
abbrev xr:=687865897
abbrev xt:=673460237
abbrev xu:=673460224
abbrev xv:=637689894
abbrev xw:=537147845
abbrev xx:=255652815
abbrev xy:=136589325
abbrev xz:=136577485
abbrev ya:=127582242
abbrev yc:=127582208
abbrev yd:=119062530
abbrev ye:=119013890
abbrev yf:=100663842
abbrev yg:=0x9269a69a69a69a4921862
abbrev yh:=3993615
abbrev yi:=241338
abbrev yj:=183084
abbrev yk:=166440
abbrev yl:=(ji,6)
abbrev ym:=(1690,5)
abbrev yn:=(lg,5)
abbrev yo:=(kq,7)
abbrev yp:=(jc,6)
abbrev yq:=(2860,5)
abbrev yr:=(gx,10)
abbrev yu:=(fx,10)
abbrev yv:=(jn,6)
abbrev yw:=(ja,5)
abbrev yx:=(mb,11)
abbrev yy:=(gb,10)
abbrev yz:=(ue,5)
abbrev zd:=(li,6)
abbrev ze:=(ku,6)
abbrev zf:=(jm,7)
abbrev zg:=(je,6)
abbrev zh:=(ip,9)
abbrev zi:=(kh,7)
abbrev zj:=(ju,7)
abbrev zk:=(jd,6)
abbrev zl:=(sp,5)
abbrev zm:=(pw,7)
abbrev zn:=(oo,5)
abbrev zo:=(la,7)
abbrev zp:=(kv,6)
abbrev zq:=(ku,7)
abbrev zr:=(kp,5)
abbrev zt:=(kn,7)
abbrev zu:=(kg,7)
abbrev zv:=(jg,9)
abbrev zw:=(jc,7)
abbrev zx:=(3640,5)
lemma g7:a3.all (fun x=>(Nat.land x c8==x)&&(x != 0)&&(x != c8))=true:=by decide +kernel
lemma h7:a3.Nodup:=by decide +kernel
abbrev Un:List (ℕ×ℕ):=[]
abbrev Uo:List (ℕ×ℕ):=[]
abbrev Tj:List (ℕ×ℕ):=[]
abbrev Tk:=[zo,(vc,5)]
abbrev Tl:=[(wh,5)]
abbrev Tm:List (ℕ×ℕ):=[]
abbrev Tn:List (ℕ×ℕ):=[]
abbrev To:=[(rk,5)]
abbrev Tp:=[(oa,5)]
abbrev Tq:=[(je,8),zw]
abbrev Ix:List (ℕ×ℕ):=[]
abbrev Tr:=[(je,7),yp]
abbrev Ts:=[(29444015808,9),(pb,9),(486659904,9)]
abbrev Tt:=[(kv,8),yw,(uo,5)]
abbrev Tu:=[yw,(uo,5),zp]
abbrev Tv:=[(ji,8),(kk,9),(jo,9),(lj,7)]
abbrev Tw:List (ℕ×ℕ):=[]
abbrev Tx:=[zn]
abbrev Ty:=[(px,8)]
abbrev Tz:=[(px,8)]
abbrev Ua:=[(jj,8),(32715573120,9),(30534649600,9),(pb,9)]
abbrev Iq:=[(jj,8),(pb,9),(kg,8),(jd,7),(pl,5)]
abbrev Ir:List (ℕ×ℕ):=[]
abbrev Is:=[(44711283264,8),(688036416,8),(kc,7),(rf,5),(nx,6)]
abbrev It:=[(ny,11)]
abbrev Iu:=[(20719939584,7),zu,(jw,7),zd]
abbrev Iv:=[zu,(pl,5),(pb,9),(jo,9),(lj,7),(kk,9),(ny,10),(31625172800,10),yl]
abbrev Iw:List (ℕ×ℕ):=[]
abbrev Iy:List (ℕ×ℕ):=[]
abbrev Iz:List (ℕ×ℕ):=[]
abbrev Ja:=[(yj,5)]
abbrev Jb:=[(nx,6)]
abbrev Jc:=[(rl,7)]
abbrev Jd:=[ze,zk,yl,(js,6),yv,(jm,8),zi]
abbrev Je:=[zq,zk,yl,(js,6),yv,zf,zl,(tw,5)]
abbrev Jf:=[ze,zk,yl,(js,7),(jn,7),zf]
abbrev Jg:=[ze,(jd,7),(js,6),yv,zf,yl]
abbrev Jh:=[ze,zk,yl,(js,6),yv,zf]
abbrev Ji:=[(iu,8),zq,zv,(td,5),zl,(wp,5),(lh,7),(oc,5),zf]
abbrev Jj:=[(iu,8),zq,yn,(ob,8),(tw,5),(wl,5),(lh,7)]
abbrev Jk:=[(oc,5),yn]
abbrev Jl:=[zl,yn,(tw,5)]
abbrev Jm:=[(lx,9),(620910949,9),(587348195,9)]
abbrev Jn:=[(rm,11)]
abbrev Jo:=[(jz,9),(px,7),(wh,5)]
abbrev Jp:=dg
abbrev Jq:=dg
abbrev Jr:=[(23628178816,9)]
abbrev Js:=[(kk,9)]
abbrev Jt:=dh
abbrev Ju:=[(xp,5),(lu,7)]
abbrev Jv:=[(rn,9)]
abbrev Jw:=[zi,(jm,8),(od,5),yw,zr,yn,(kc,6),zd,(jj,8)]
abbrev Jx:=[zp]
abbrev Jy:List (ℕ×ℕ):=[]
abbrev Jz:=[zi,(jm,8),(od,5),yw,zr,yn,(kc,6),zd,(kk,8)]
abbrev Ka:=[zi,(jm,8),(od,5),yw,zr,yn,(kc,6),zd]
abbrev Kb:=[(jz,8)]
abbrev Kc:=[(oc,5),yw,yn,zf]
abbrev Kd:=[(gr,9),zr,yn,(yh,7)]
abbrev Ke:=[(jz,9),yu,(rm,10),(lh,7),zq,(oc,5),(td,5),yw,(wl,5),zl,(wp,5),yn,(tw,5),zf]
abbrev Kf:=[zp,zq,(wp,5)]
abbrev Kg:=[(jz,9),(mv,7),(pd,7)]
abbrev Kh:=[(ux,7)]
abbrev Ki:=[(jl,9),(rv,7),(jw,7)]
abbrev Kj:=[(jl,9),(ng,6),(587345955,7),(lu,6)]
abbrev Kk:=[(ix,10),(gh,10)]
abbrev Kl:=di
abbrev Km:=[(jd,8)]
abbrev Kn:=di
abbrev Ko:=[zn]
abbrev Kp:=[(xq,5),(ng,6)]
abbrev Kq:=[zt,zn,(jl,9),(lu,6),yp]
abbrev Kr:=[(kn,8),zn,(jl,8),(lu,6),yp]
abbrev Ks:=[zt,zn,(jl,8),(lu,6),yp]
abbrev Kt:=[(kn,8)]
abbrev Ku:=[(la,8)]
abbrev Kv:=[zl,(tw,5)]
abbrev Ls:=[(kq,6)]
abbrev Kw:=[zo,(jw,7),(112347,7)]
abbrev Kx:=[zo,zm,(jw,6),zu,zt]
abbrev Ky:=[zo,(jw,6),zt]
abbrev Kz:=[(gh,10),(jf,10)]
abbrev La:=[yo,(715,5)]
abbrev Lb:=[(mj,9),ym,(se,5)]
abbrev Lc:=[(th,10)]
abbrev Ld:=[(ju,8)]
abbrev Le:=[(xe,5)]
abbrev Lf:=[(pk,8)]
abbrev Lg:=[(kz,9)]
abbrev Lh:=di
abbrev Li:=[(nf,9)]
abbrev Lj:=[ze,zp,(kq,6)]
abbrev Lk:=[(yk,5),(715,5),yp,zj,(nf,8)]
abbrev Ll:=di
abbrev Lm:=[(yi,9)]
abbrev Ln:=[(ju,8)]
abbrev Lo:=[zj,zx,zw,ym,zm]
abbrev Lp:=[zj,zx,yp,ym,(pw,6)]
abbrev Lq:=[(gh,10),yr]
abbrev Lr:=[(gh,10)]
abbrev Lt:=[(mr,8),(5858710,7)]
abbrev Lu:=[(jw,6),(jl,8)]
abbrev Lv:=[(jw,6),(xq,5)]
abbrev Lw:=[(vb,7),zx,(2665,5)]
abbrev Lx:List (ℕ×ℕ):=[]
abbrev Ly:=[(lv,6),(jw,6),(vb,7)]
abbrev Lz:=[zo,(gx,9),(ix,9),(vc,5)]
abbrev Ma:=[(mu,7),(44711280681,7),(40358903808,7),(uw,7)]
abbrev Mb:=[yr]
abbrev Mc:=[(jl,9)]
abbrev Md:=[(kz,9)]
abbrev Me:=[(mz,8),(nf,8),(np,8),(ix,9),(jw,6),(ng,6)]
abbrev Mf:=[(jo,9),(jz,9)]
abbrev Mg:=[(lf,8)]
abbrev Mh:=[(ky,9)]
abbrev Mi:=[(km,7),(tu,6),(re,6)]
abbrev Mj:=[yn,zi,(tq,7),(re,6),(tu,6)]
abbrev Mk:=[(kh,8)]
abbrev Ml:=[zi,(re,6),yn,(od,5),(km,7)]
abbrev Mm:=[(ou,10),(iz,10)]
abbrev Mn:=[(iz,10),(nn,10)]
abbrev Mo:=[(km,8)]
abbrev Mp:=[(rd,8)]
abbrev Mq:=dh
abbrev Mr:=dg
abbrev Ms:=[(od,5),yw,(km,7)]
abbrev Mt:=[(gn,10)]
abbrev Mu:=[(mf,10)]
abbrev Mv:=[(iz,10)]
abbrev Mw:=[(gn,10)]
abbrev Mx:=[(jo,9)]
abbrev My:=[(iz,10)]
abbrev Mz:=[(ob,8)]
abbrev Na:=[zf,yw,(oc,5),yn]
abbrev Nb:=[(kc,7),zd]
abbrev Nc:=[(kc,6)]
abbrev Nd:=[(jm,8)]
abbrev Nf:=[(kc,6),zd,(wu,5)]
abbrev Ng:=[(mr,8),(pd,7),(ju,6),(te,7)]
abbrev Nh:=[(mr,8),(pd,6),(ju,6),(te,7)]
abbrev Ni:=[(lf,6),zk,ze,(47994374912,8),(tc,5),(s2,6),(lh,6),(mv,6),(xo,6),(lu,6),(pd,6),(km,6),(tp,8),(iz,9),(ou,9),(nn,9)]
abbrev Nj:=[yl,(tn,7),(kx,8)]
abbrev Nk:=[(uu,9),yv,yl,(oi,7),(tn,7),(jk,9)]
abbrev Nl:=[(uu,9),yv,yl,(oi,7),(tn,7)]
abbrev Nm:=[(869216256,9),(mf,10),yx,(me,11),(uu,9),(64356093632,10),(lf,6),(km,6),(xe,5)]
abbrev Nn:=[(td,5),(lh,7)]
abbrev No:=[(iu,8),(wp,5),(mr,9),(tb,9)]
abbrev Np:=[(tw,5)]
abbrev Nq:=[(rv,7),zo,(204850,5)]
abbrev Nr:=[(973082298,8),(xl,5),ym,zx]
abbrev Ns:=[(mz,9),(yi,9),(th,10),(rv,7),zo,(vc,5),(204850,5),zx,ym,(pw,6)]
abbrev Nt:=[(jj,8),(kh,8),(gr,9)]
abbrev Nu:=[(je,7),zt,(jm,8),zn,(uo,5),(yh,7)]
abbrev Nv:=[(jj,8),(gr,9),(ly,10),(je,7),(uo,5)]
abbrev Nw:=[zr]
abbrev Nx:=[zi,zt,(kv,8),(je,8),yn]
abbrev Ny:=[(ly,11)]
abbrev Nz:=[(mg,11)]
abbrev Oa:=[(pc,9),yu,(mg,10),(ly,10),(je,7),zi,zt,(od,5),yw,zn,(uo,5)]
abbrev Ob:List (ℕ×ℕ):=[]
abbrev Oc:=[(pm,7),(jn,7),(js,7),(uk,8),(ng,6)]
abbrev Od:=[(mj,9),(kz,9),(3670926,7),(oj,9),(rz,9),(jx,10),(uw,7),(xo,6)]
abbrev Oe:=[(kr,12)]
abbrev Of:=[(ft,12)]
abbrev Og:List (ℕ×ℕ):=[]
abbrev Oh:=[(lf,8),(iz,10),(vs,5),(39268122624,5),(vu,5),(wj,5),(wv,5),(49392315264,8),(s2,6)]
abbrev Oi:=[(me,12)]
abbrev Oj:=[(rd,8),(jj,8),(iu,8),(km,6),(lf,6)]
abbrev Ok:=[(gn,11)]
abbrev Ol:=[(kx,9)]
abbrev Om:=[(kx,9)]
abbrev On:=[(lx,9)]
abbrev Oo:=[(lx,9)]
abbrev Op:=[(lx,8),(ts,8),(596523200,8)]
abbrev Oq:=[(11998593728,9)]
abbrev Os:=[(jg,10)]
abbrev Ot:=dh
abbrev Ou:=dh
abbrev Ov:=dg
abbrev Ow:=[(rn,9)]
abbrev Ox:=[zd,(fx,9),(il,9),zv,(mh,6)]
abbrev Oy:=[(221565760,9)]
abbrev Oz:=[(wi,9)]
abbrev Pa:=dh
abbrev Pb:=dg
abbrev Pc:=dg
abbrev Pd:=[yl,(il,9),zv,(fx,9),ze]
abbrev Pe:=[yu,(so,8),zv,(lj,6),yl,(js,7),(jn,7)]
abbrev Pf:=[yu,(so,8),zv,(lj,6),yl]
abbrev Pg:=[yu]
abbrev Ph:=[(jo,9)]
abbrev Pi:=[(jz,9)]
abbrev Pj:=[yu]
abbrev Pk:=[(jn,7),(js,7),(jz,8),(jo,8)]
abbrev Pl:=[(kk,9)]
abbrev Pm:=[(fx,9),(il,9),zv,(lj,6),yl,(wu,5),ze,(tc,5),zk]
abbrev Pn:=[(ov,10),(46903593664,10),yu,(vm,11),(nv,8),(rf,5),zd,(kr,11)]
abbrev Po:=[(ke,9),(oa,5),yv,(kx,8),yl]
abbrev Pp:=[(ke,9),(oa,5),yv,yl]
abbrev Pq:=[(jk,10),(lr,10)]
abbrev Pr:=dk
abbrev Ps:=dk
abbrev Ib:=[(nm,9),zl,zq,(lr,10),(kx,8)]
abbrev Ic:=[(nm,9),zl,zq,(lr,10)]
abbrev Pt:=[(rz,9),(jk,10)]
abbrev Pu:=dj
abbrev Pv:=dj
abbrev Pw:=[(ob,8),(mh,6),(lh,6),(lj,6)]
abbrev Px:=[(il,10)]
abbrev Py:=[(kx,8),(nn,9),(jk,9),(il,9),yv,yl,ze,zf,(tu,6)]
abbrev Pz:=dj
abbrev Qa:=[(ke,9)]
abbrev Qb:=[(nn,10)]
abbrev Qc:=[(ky,8),(tp,8),(il,9),(tu,6),yv,yl,(pd,6)]
abbrev Qd:=[(gn,10),(vo,10),yu,(sy,11),(kr,11),(46903769792,11),(ob,8),(iz,9),(nt,9),(42540625920,9),(vu,5),(wj,5),zr,(s2,6),(mv,6),(re,6),(mh,6),(lh,6),zd,(lj,6),(lf,6)]
abbrev Qe:=[(pk,8),(tq,7),(xe,5)]
abbrev Qf:=[yr]
abbrev Qg:=[(51266715695,11),(vs,5),zr,zg,zp,(ky,8),(me,11)]
abbrev Qh:=[(gr,9),zh]
abbrev Fh:=[yo,(gr,9),(uj,5),yz]
abbrev Fi:=[yo,(gr,8),(uj,5),yz,(3670926,7)]
abbrev Fj:=[yo,(gr,8),(uj,5),yz,(mr,8)]
abbrev Fk:=[yo,(gr,8),(uj,5),yz]
abbrev Fl:=[(mv,6),(jz,8)]
abbrev Fm:=[ym,(kq,6),(tc,5)]
abbrev Fn:=[(rx,10),(tq,7),(sc,9),(ly,9)]
abbrev Fo:=[yu,(nd,11)]
abbrev Fp:=[(783999022,10)]
abbrev Fq:=[(nv,9),(nd,11)]
abbrev Fr:=[(pc,8)]
abbrev Fs:=[(je,7)]
abbrev Ft:List (ℕ×ℕ):=[]
abbrev Fu:List (ℕ×ℕ):=[]
abbrev Fv:=[(mu,7)]
abbrev Fw:=[(mu,6),zg,yp]
abbrev Fx:=[(uv,9),(os,10)]
abbrev Fy:=[(56720621620,9)]
abbrev Fz:=[(lc,7),(204850,5),(we,8)]
abbrev Ga:=[(vl,10)]
abbrev Gb:=[(xv,8)]
abbrev Gc:=[(sx,5),(xl,5),(we,8),(s5,8)]
abbrev Gd:=[(me,11),(nf,8),(gz,9),(ld,9),zp,(vn,11)]
abbrev Ge:=[(me,11),(nf,8),(gz,9),(ld,9),zp]
abbrev Gf:=[zh]
abbrev Gg:=[(mj,9)]
abbrev Gh:=[yo,yp,yz,zj,yq,(ry,8)]
abbrev Gi:=[yo,yp,yz,zj,yq,(xv,8)]
abbrev Gj:=[yo,yp,yz,zj,yq,zh]
abbrev Gk:=[yo,yp,yz,zj,yq,(mj,9)]
abbrev Gl:=[yo,yp,yz,zj,yq]
abbrev Gm:=[zg,(mo,8)]
abbrev Gn:=[ym,(30534534912,7)]
abbrev Go:=[(pm,7),(mh,6)]
abbrev Gp:=[(15267267470,9)]
abbrev Gq:=[(pm,8)]
abbrev Gr:=[(mh,6),(se,5),(pm,7)]
abbrev Hc:=[(mj,9),(ju,6),zk]
abbrev Gt:=[(lu,7),yo,zh]
abbrev Hd:=[(np,8),(mo,8),yp,zk,(ju,6),(ry,6),(yj,5)]
abbrev Gs:=[(gc,11),(gj,11),(fx,9),(gu,12),(jy,9),(32220120990,10),(py,10),(su,10),(os,10),yy]
abbrev Gu:=[zh,yr,(tk,10),yy,(sd,10),zw,(kg,8),zm,(xf,5),zg,(pl,5)]
abbrev Gv:=[zh,yr,(tk,10),yy,(sd,10),zw,zu,zm,(xf,5),(kq,8),zg,ym]
abbrev Gw:=[zh,yr,(tk,10),yy,(sd,10),zw,zu,zm,(xf,5),(mj,9),zg,ym]
abbrev Gx:=[zh,yr,(tk,10),yy,(sd,10),zw,zu,zm,(xf,5),(tm,9),(je,8)]
abbrev Gy:=[zh,zw,(xf,5),zu,zm,(uv,9),(sd,10),yr,zg]
abbrev Gz:=[(rx,10),yx,(vm,11),(nl,11),(tq,7),(sw,8),(nv,8),(rj,10)]
abbrev Ha:=[yy,(jk,10),(pb,9),(gu,12),(rc,9)]
abbrev Hb:=[(wc,12)]
abbrev He:=[yy,(nl,11),(gc,11),(oj,9),(ia,10),(kt,11)]
abbrev Hf:=[(755159085,9)]
abbrev Hg:=[(lv,8)]
abbrev Hh:=[(ry,8)]
abbrev Hi:=[(lv,8)]
abbrev Hj:=[(2665,5),yq,(nz,8)]
abbrev Hk:=[(715,5),(ng,7)]
abbrev Hl:=[(715,5)]
abbrev Hm:=[(mo,9)]
abbrev Hn:=[(kq,8)]
abbrev Ho:=[(vk,8),(nz,8),(ng,7)]
abbrev Hp:=[zg,(715,5),(uj,5),yo,(nz,8)]
abbrev Hq:=[yo,(nz,8),(vk,8),(jx,9),(uj,5),zg,(jr,10)]
abbrev Hr:=[(65446874880,9),(nq,9)]
abbrev Hs:=[yx,(630456357,7),(sv,9),(vh,10),(xr,5),(sx,5)]
abbrev Ht:=[(py,10),yx]
abbrev Hu:=[(oj,9),(31632656192,10)]
abbrev Hv:=[(jy,9),(su,10)]
abbrev Hw:=[(rc,9),yx]
abbrev Hx:=[yx,(nq,9),(sv,9),(ld,9),(lc,6),(lv,6),(s3,7),yq]
abbrev Hy:=[yx,(nq,9),(sv,9),(ld,9),(lc,6),(lv,6),(s3,7)]
abbrev Hz:=[(15267324814,10),(ia,10),yr,(xx,11),(vn,11),(59993190455,12),(gq,12),(s5,8),(mz,8),(nf,8),(jx,9),(nq,9),ym,yq,(2665,5),(jh,10)]
abbrev Ia:=[yy,yx,(nl,11),(sw,8),(mz,8),(ky,8),(mo,8),(mr,8),(ou,9),zv,(vi,10),(lc,6),(sy,11),(27917395610,7),(gc,11),(gu,12),(5858710,7),(gj,11),(gk,11),(59993190400,11),(gp,9),(112347,7),(nt,9),(te,7),(vb,7),(gz,9),(nq,9),(mw,10),(ix,9)]
lemma a9:(((((((((((X (Y 0x15f0cd0470811190132e024e08829a1944623d00ca2443dc31685114b85d79785e6cc2460c03d83d254f0c9) yk rk dl dq)&&(X (Y 0x401c16423437c44c53462476c83c984a54b4cc54d74e44f8d05d15d25536147966586d975b81c7de85f8e1) 11182080 yk dq dl))&&((X (Y 0x3d345f3994073015e151b58948381d88b785708602184) ja 11182080 dm dq)&&(X (Y 0x18c24f2d12901ce20d6126d575771665469319e2612e32a22201df1c8042) oa ja dn dm)))&&((X (Y 0x6c868970a74b6066475540c23ce860) oa oa dp dn)&&(X (Y 0x79c81b89985a7d88dd48a5095875484c65cb7d68557938148928d779084f88d80e7cc8d17c48037818428808c5) wg pl du dp)))&&((X (Y 0x7a06224a331f1a101e61471671741329511200e69061100d20f08c6446850011c365a75c6192db1882ca187) ot rl ds du)&&(X (Y 0x71e88c2864181005926a068e6637d11cb35d0454d742271035f64d6e16cf) la ot en ds)))&&(((((X (Y 0x1630620e001e11f0a165c6da5cb4ca5484865875093503ce) 715 wg dl du)&&(X (Y 0x1806011827833044852c67474888c944a5cb74c64d60e7cf6504d16935d48156168d86d979a85b7dc81d8a1) rf 715 ds dl))&&((X (Y 0x19e18c00622020e0882638510cb6dd3c55570e22503ca6dc8445563df0cd8476d9241553) 150995529 rf ds ds)&&(X (Y 0x10070628c59241889e64764d68868e10340970f59529b8a174b751) vc 150995529 en ds)))&&((dz.all (fun a=>en.contains a))&&(X (Y 0x58340170228088551539369421281771669b3d925885d38f1cc7d18212de209) yi s9 dz dz)))&&((X (Y 0x6806017426c37046452062072c880c78d8ce84f8907d17526936546d57166178d88197da85b89c79d81e81f8e0) 29444015808 yi ex dz)&&(X (Y 0x55c59b4d951a4985dd84a8897c78087868cb3d08848437c18027808c5862) wh oa dr dp))))&&(((((dy.all (fun a=>dr.contains a))&&(X (Y 0x5563d086224a6dc0c4) iu wf dy dy))&&((X (Y 0x6d985f0c124754d50e4cf59048c5d1) iu iu ed dy)&&(X (Y 0x4df4c74d95603ce8480c225a6d46e23d054a0c485c2562633d16cb0c555d85785e3cc2460c06d855256154955b) kv s8 dq dq)))&&((X (Y 0x2401cc2122982de3c139341945f6c228840e69471a7606d511b1617165e2757) je kv dm dq)&&(X (Y 0x8d380d85988778175568f70960351158b485408302184) 39268122624 11182080 du dq)))&&((X (Y 0x15f0cd0871190132e024e29a1944623d024a0c43dc31685185d79785e6cc2460c03d83d254f) ju s8 dl dq)&&(X (Y og) km ju dm dl))))&&(((((er.all (fun a=>dp.contains a))&&(X (Y 0x1802412021c32842c560c6cd68e64f71075155385f) je jd dw er))&&((X (Y pf) jc kv dq dq)&&(dw.all (fun a=>dq.contains a))))&&((X (Y 0x24b8636dd3d15570c524a8626dc3d05560c4) kc nx a3 a3)&&(X (Y 0x34c35134e4d24d74d41de2611a32a22e021f0580db01d11c15a0992061cb080045) ju kc a3 a3)))&&((X (Y og) km ju a3 a3)&&(X (Y 0x590470db0c951782339109d68b20521a08811c10a018006) kv km a3 a3))))&&((((((((X (Y pf) jc kv a3 a3)&&(dm.all (fun a=>a==fj||dw.contains a)))&&(([fj,fh,fl].all (fun r=>(fj::[fh,fl]).contains r))&&(dm.all (fun a=>a==fl||es.contains a))))&&(([fh,fl].all (fun r=>(fl::[fh]).contains r))&&(dm.all (fun a=>a==fh||ed.contains a))))&&(([fh].all (fun r=>(fh::[]).contains r))&&(X (Y 0x20038180280368450530778878960a48b7ce7cf6504d16126538946957167177987d985a81b81c85d8e08a1) gr ip dq dm)))&&(((((X (Y 0x18060c6122410c76cd3d355985f20268e69454f6d52847107162c5751757) jo gr dv dq)&&(X (Y 0x2221d018a25c1962c46a164f60961574351e4cc4865c07ce5088c20515cb4c7) kk jo dp dv))&&((X (Y 0x71b8a110328940f595) pb kk dp dp)&&(X (Y 0x6406017426c37046851c62c834c44e6126536946d571675765875a7de8e0) 486659904 yi ex dz)))&&((ex.all (fun a=>dp.contains a))&&(X (Y 0x401c634c4d26587de) ji jd er er)))&&((X (Y 0x3003c14023434443853063474483c938a40b48c54d58e4cf5d05115945d66d971a75c85f8a08e2) uo yk dm dl)&&(X (Y 0x4d951a55b59c4985dd4df5205615a249e5e34c750854958a4865cb) kv je dw dw))))&&(((((dw.all (fun a=>dm.contains a))&&([fj].all (fun r=>(fj::[]).contains r)))&&((X (Y 0x6017823031844853066c78483c93ca54b48c74d8ce44f5505d16126537d47556d665771989a75b89f8e18e2) nv gr eb dm)&&(X (Y 0x86324b3d16dd5570c586224a3d06dc5560c4) kk nv dv eb)))&&((X (Y 0x1802411c22032842c520724860c6cd64e68f7107517928537d48158968d779881985a7db89c8dd85f860) jo gr dp dm)&&(X (Y 0x6006417026c37446852882ca40e4506126537546d56967178a08e2) jd ju dp dl)))&&((X (Y 0x61961a18718849349489084f78d7ce80c8d18848438017827c08c5) lj jd dp dp)&&(er.all (fun a=>dv.contains a)))))&&(((((X (Y kl) jj iu ep dy)&&(X (Y 0x121571160940530d5) xn xm ds ds))&&((X (Y 0x1e14c1060580800d20a08ce8887da85416340b35d3d71221dc25605f6d30e1) ue xn dl ds)&&(X (Y 0x8de44c2c61587405d209a8623d024a0dc6c455685f3cd2476d90c15530db) xr xn eb ds)))&&((X (Y 0x3c536341731d38b06111501b08989379980771268650a) oo xr dm eb)&&(ee.all (fun a=>dm.contains a))))&&((X (Y 0x2412032801c21842c52072096df6a171e66062276369969b3d339541235431645738d38f) rg kn dy ee)&&(X (Y 0x51346331e3e139f422360207081699) px rg ea dy)))))&&((((((((X (Y 0x8120778c80d7ce84f8908d16126936546d57167577987d981a85b89c8dd) 32715573120 7989120 ep ea)&&(X (Y 0x8120778c80d7ce84f8908d16126936546d5716757) 30534649600 vx ep ea))&&((X (Y 0x31e0063a00883e38510cb6dd24555742210a85f3cd2476d90c15533e10c9) jw ot ds ds)&&(X (Y uc) lu jw dq ds)))&&((X (Y 0x590db51782339109d20b68511c018) kq lu dq dq)&&(X (Y 0x11f0cd0871590132a024e2da1948508dc7966d161754c) kq kq dl dq)))&&((ep.all (fun a=>dp.contains a))&&(X (Y 0x78c08120780d51369939f84f8908d1) iu iu ea dy)))&&(((((X (Y kl) jj iu eu ea)&&(X (Y 0x401c634c4d26587de) kg jw dq ds))&&((X (Y 0x4d951a59c5dd49855b) kg px eu ea)&&(eu.all (fun a=>dp.contains a))))&&((X (Y 0x6013031827844856c73c93063c884a54b65f36161e6e06624e369939b3183da39c51d51345545445638d40f) 419532800 uj ds dl)&&(X (Y 0x3510457e36574dd1cb6d540d10189f71359928738c08081e692518206716) 44711283264 rg et dy)))&&((X (Y 0x18832079a48e61400249e31835f3594cd28b42389d5917171055a241c3e13db54f) 688036416 rg et dy)&&(X (Y 0x6016c36407027446857878497c68888ca80b65f6e161e7606a272371a75c4935945d630d40e450) kc ju dp dl))))&&(((((et.all (fun a=>dp.contains a))&&(et.all (fun a=>ds.contains a)))&&((X (Y 0x20a51669c0843a28101c84d465a0423607ce1cb4d765d0453637d13e131e) ny nt et et)&&(X (Y 0x6006417026c368474528840e6126536946d571675771a8a0) kg kq dp dl)))&&((X (Y 0x6017036c06827446453074093c638844a34b6df76171e6a06626233d945b41839a35c31d4935955925d6) 20719939584 ju dp dl)&&(X (Y 0x61961a18718849349430d30e00100279f7a0) jw kg dp dp)))&&((X (Y jv) li kc a3 a3)&&(X (Y im) 31625172800 ny dp dp))))&&(((((X (Y 0x19e2612e32a22201df) ji kc a3 a3)&&(dp.all (fun a=>a==fp||et.contains a)))&&(([fp,fj,fh,fk,fq].all (fun r=>(fp::[fj,fh,fk,fq]).contains r))&&(dp.all (fun a=>a==fj||eu.contains a))))&&(([fj,fh,fk,fq].all (fun r=>(fj::[fh,fk,fq]).contains r))&&(dp.all (fun a=>a==fh||ep.contains a))))&&(([fh,fk,fq].all (fun r=>(fh::[fk,fq]).contains r))&&(dp.all (fun a=>a==fk||er.contains a))))))&&(((((((([fk,fq].all (fun r=>(fk::[fq]).contains r))&&(dp.all (fun a=>a==fq||ex.contains a)))&&(([fq].all (fun r=>(fq::[]).contains r))&&(X (Y 0x55c3d985a2580dd48a30778800b4138941177ce0518c2) ft gj dv dp)))&&((fd.all (fun a=>dv.contains a))&&(X (Y tf) ku jd dr dp)))&&((X (Y 0x5174964d44d549369161064e74f70d6cc6636e27206a161f75e20b18a1c81c918771d61a65b085004042043001) ob oi ea dy)&&(X (Y 0x18060c7922410c76cd8533d955f0c22483ce5546da8602436cf8552847108962c57518d7) mh kv a3 a3)))&&(((((X (Y 0x69939f3603e142231e4633413823c340430044520738d513) jd mh a3 a3)&&(X (Y tf) ku jd a3 a3))&&((X (Y 0x3a281020a09c6965043e10db0d535e7cc1c60586524c051a0947e33511cb4dd05764535f) kq ri a3 a3)&&(X (Y 0x2002411821c32842c568c6cd60e64f7107516126536946d57167576986d981e85f) ng kq a3 a3)))&&((X (Y 0x4c15434805025845c54df56149e5205a25e3) js ng a3 a3)&&(X (Y 0x69920751338d08181f) jn js a3 a3)))&&((X (Y 0x59c55b4d951a5d849d2c644c1408de) xo js a3 a3)&&(X (Y 0x5533df84d2590c76c15d54618cf2db1497435173a381121d08b68521a08842229c10a31e198006) yj vq a3 a3))))&&(((((X (Y oe) tn te a3 a3)&&(X (Y 0x30860918a48b00678741a71b01c59d1188994545954961528d33c200384140f31080d8a17a2) oi tn a3 a3))&&((X (Y 0x49600461018a7a231c5520c06cc24685e3d84d70456511cb7e335d68e6cf) jm oi a3 a3)&&(X (Y 0x1e48c0a050e1635d112259005f4cd0e154f) ts vt a3 a3)))&&((X (Y 0x30860948a00b7873da55c0dd8594540d55d61570128d33428438c40457807c145035180d7e2) 178923 ts a3 a3)&&(X (Y 0x6c06016427437046857466c760868970a64b54c48d4ce5cf5905116927536d465571661785e85f8608e1) uw 178923 a3 a3)))&&((X (Y 0x31414955d331b45939a3d835d41c7a18df1892c7) yh uw a3 a3)&&(X (Y jb) pd ju a3 a3))))&&(((((X (Y 0x6a252339f22109e6947167174132951126506511cf04c2026c42851c124324075c2db298189) 56707203124 wd dt du)&&(X (Y 0x4083da4543023602862582d240c2801de58a55c5d64502c44e254b6dd6d73d12456635470d92533cd6c16df85b0d5) jm 56707203124 dm dt))&&((X (Y 0x31c35b3d941a39845d48a4c95475885065cb51649439030e0040430027a27e17a0) kh kg dm dp)&&(X (Y 0x3003c13823434044454865475084c958a5cb6d985f) lg 715 dm dl)))&&((X (Y 0x48c50f5d15904ce54d7928158d78967d485369b65a2091c8083042) oc lg dr dm)&&(X (Y 0x2e319e2611df2a22202d118c24f1cd29020e) sp oc dr dr)))&&((X (Y tg) tw 715 dr dl)&&(X (Y 0x18c24f2d129020e1cd19e2612e32a22201df) js kh dn dm)))))=true:=by decide +kernel
lemma a6:(((((((((((X (Y 0x2cc24f1912901ce20d7526d561771665469319e2612e32a22201df2c61c8140042) ux kh dn dm)&&(X (Y 0x18b51a55b59c49d5d84d90053117a3) jn ux dn dn))&&((a3.all (fun a=>a==fm||dp.contains a))&&([4032,fw,fu,fm].all (fun r=>(fm::[4032,fw,fu]).contains r))))&&((a3.all (fun a=>a==4032||dn.contains a))&&([4032,fw,fu].all (fun r=>(4032::[fw,fu]).contains r))))&&((a3.all (fun a=>a==fu||dr.contains a))&&([fw,fu].all (fun r=>(fu::[fw]).contains r))))&&(((((a3.all (fun a=>a==fw||dm.contains a))&&([fw].all (fun r=>(fw::[]).contains r)))&&((X (Y im) jg il a3 a3)&&(X (Y sf) td uj dr dl)))&&((X (Y tf) wp oa dr dp)&&(X (Y sf) mv ju dr dl)))&&((X (Y 0x4d74d63513507e37e21cb1ca65d65c045044) lh mv dr dr)&&(X (Y uq) lg lg dr dm))))&&(((((X (Y uq) ja ja dr dm)&&(X (Y 0x2d118c24f1cd29020e) wl ja dr dr))&&((ea.all (fun a=>dr.contains a))&&(dx.all (fun a=>dr.contains a))))&&((X (Y 0xd93da85c25855d05f3600e10621de4e310140228058528730848b40d511593) lx ta ew dx)&&(X (Y 0x1c03426434c47c530860948a78b68f5108117927d38147555d68d775c85d8e2) 620910949 so ew dx)))&&((X (Y 0x20038168350480530760948a78b64f4d07d17927d38147555d68d775c85d8e2) 587348195 so ew dx)&&(X (Y 0x437c13421c04c56444d58d34542d27567db8593da2588dd7dc34f80d20c81089f29e1c9287) rm va dx ew))))&&(((((X (Y 0x51a55b59c5dd4984d9) jz jo dr dp)&&(X (Y ur) px kq dr dl))&&((X (Y 0x20c68f09151080d2526d50d76d66948531de6610636622d875b15d0dc09a0592c900b00a105) fx gp dv dr)&&(X (Y 0x2ca5d675c1448e245024b5576dd0c58633d1) s4 ta dx dx)))&&((X (Y ll) 23628178816 s4 ev dx)&&(X (Y lp) gp fx dv dp)))&&((ez.all (fun a=>dv.contains a))&&(X (Y 0xc124760c6cd68e64f7107516126536946d57167576d985f) jj iu ee ea))))&&((((((((X (Y 0x8320965f6a161e6e072276351538f) jj jj ed ee)&&(X (Y uc) xp 419532800 dq ds))&&((X (Y 0x2d68d47554531521d07ce64f04c2e32a22a07211df11e14b18a10860904700661c61a0d8002) rn tm dw dw)&&(X (Y 0x6126d5757716694653) od ja dm dm)))&&((X (Y 0x81e68c2063980805127e36511cb35d0454d77e23501ca65c0444d664d6cf) wv rf dt ds)&&(X (Y 0x30836045a4143c21de2d82922408d98938417176c5544) kp wv dm dt)))&&((X (Y 0x20038180368450528640768888970a58b58c44d50e8cf7505d17125936947956167177587197db89e8df8e2) sx yj a3 a3)&&(X (Y 0x60178230318448570788840958b6cd84e5516126537d46d57166577598da8df) kk gr ds dl)))&&(((((ek.all (fun a=>dm.contains a))&&(ek.all (fun a=>ds.contains a)))&&((dm.all (fun a=>a==fp||ek.contains a))&&([fp,fj,fh,fk].all (fun r=>(fp::[fj,fh,fk]).contains r))))&&((dm.all (fun a=>a==fk||ee.contains a))&&([fj,fh,fk].all (fun r=>(fk::[fj,fh]).contains r))))&&(([fj,fh].all (fun r=>(fj::[fh]).contains r))&&(X (Y im) fx fx du dm))))&&(((((X (Y lk) iz fx dq du)&&(X (Y lm) iz iz dt dq))&&((X (Y 0x49848051a5028a341128b59d70511711c5844d94c155b543) gp iz dt dt)&&(eo.all (fun a=>dt.contains a))))&&((X (Y lp) gp fx dq dm)&&(eg.all (fun a=>dq.contains a))))&&((X (Y kl) pc gr dl dl)&&(X (Y 0x2411c31802022842c585f3d935b31839a41c45d553) jo pc dn dl))))&&(((((X (Y 0x51a55b59c5dd4984d9) jz jo dn dn)&&(X (Y 0x29c21b2591da1982dd1c920751551338f38d08308182181f) se pl dn dp))&&((dn.all (fun a=>a==fj||eg.contains a))&&(dn.all (fun a=>a==fh||eo.contains a))))&&((dn.all (fun a=>a==fk||ez.contains a))&&(dn.all (fun a=>a==fq||ev.contains a))))&&((X (Y 0x5220a339f6a121e6945560d73d36d52523d005164f1cc6826c46c56417032806dd2d824a24b) fx gp ds dn)&&(dx.all (fun a=>ds.contains a))))))&&((((((((dr.all (fun a=>a==fp||dx.contains a))&&(dr.all (fun a=>a==fj||ea.contains a)))&&(([fj,fh,fk].all (fun r=>(fj::[fh,fk]).contains r))&&(dr.all (fun a=>a==fh||dy.contains a))))&&(([fh,fk].all (fun r=>(fh::[fk]).contains r))&&(dr.all (fun a=>a==fk||fd.contains a))))&&(([fk].all (fun r=>(fk::[]).contains r))&&(X (Y 0x1411421442c72c82ca44d44e4505d35d45d675975a75c8df8e08e2) 2665 715 dl dl)))&&(((((X (Y 0x1802411c22032842c520724848c54d4ce50f5905d17928537d48158968d76d96da) rm mg dr dm)&&(X (Y 0x28040188270358530778860948b7ce64f4d18d475585a) kr ft eb dr))&&((g6 kr 11 14 ff)&&(ff.all (fun a=>eb.contains a))))&&((g6 kr 11 14 (B 2031))&&((B 2031).all (fun a=>eb.contains a))))&&((X (Y 0x5483c93ca0cb8466c751a39b55c09d8185194d43553960577d27c230384400578080180e44f3107918cc7cd8e17a2) ky mr ea dy)&&(X (Y 0x1001411032862c728970c74d68e60f6d06515925d35956d871b89e8df8a1) 869216256 ky fc ea))))&&(((((X (Y jb) pd ju dr dl)&&(X (Y 0x3004813021837846053c65473c884a6cb38c50d8106915127d66576988dc81e) kz oj dv dn))&&((X (Y 0x8020638c51269881e) mj kz dv dv)&&(X (Y 0xa1160dc1440a205018801425a2c21a01ce48b15755d0234d13070533d931f6090d5621786) ke mj dp dv)))&&((X (Y 0x120d515711609405301e0e11631220a005f) jl ke dp dp)&&(X (Y 0x7606226a365f6e171e1540160970530d511268e71075164d6cf60c75a61c2c818a) rv rl dp du)))&&((X (Y 0x6806016c27437046453863073c844940a34b6cc68d74e64f7106116527536146957166d781e81f8608e1) 587345955 ju dp dl)&&(X (Y 0x6006417426c36847052c82ca44e4506126537146d57566978e08e2) lu kq a3 a3))))&&(((((X (Y 0x18030148260378418520638750868980a48b38c4ce64f7d04d15d47558d669875a85c81e8e0) np ky es ea)&&(X (Y 0x1802412c21c32042856066c774864968a70b60c6cd68e64f7107515535d45d675a75c85f8e08e2) np mo dw er))&&((X (Y 0x120d515711609405301e0e11631220a005f0060c914b10a088047) kn kh dm dm)&&(X (Y 0x10a1168e144f14975b2d55c30060128e044e5c875a1542c2047053) ot ri a3 a3)))&&((X (Y 0x81e38c206698080512) lc ot a3 a3)&&(X (Y 0x74868970a6cb60664715a09b11c0dd0180598d48158968577927d384e8cf89081178c7cd) mu ux dp dn)))&&((X (Y 0x1882ca18b61a75c61d4945d649700214400530e4503117a08e27a3) xq se dn dn)&&(X (Y 0x8020638c51269881e) mj kz dn dn)))))&&((((((((X (Y 0x85925a3dc5580dd1e03624de0632c24445c038a50658c) jy mj dt dn)&&(X (Y 0x35f32078e18800261a4947a231018a00461c49646331e3e1) jl jy ds dt))&&(([fp,fj,fk,fl].all (fun r=>(fk::[fp,fj,fl]).contains r))&&([fp,fj,fl].all (fun r=>(fp::[fj,fl]).contains r))))&&(([fj,fl].all (fun r=>(fj::[fl]).contains r))&&([fl].all (fun r=>(fl::[]).contains r))))&&((X (Y 0x2002812421c31842c524624724828968c70d6ce64f6107516d261365471569675765869971a71b81e89f8608a1) la px fa ea)&&(X (Y 0x3804013023433c44453063c738840934a44b68c70d60e64f6d07516127136946556d67576986d971b81e89f8a1) la kq dm dl)))&&(((((X (Y 0x10228840e59471a8a0) 112347 vk a3 a3)&&(X (Y 0x10228840e59471a8a0) pw kq a3 a3))&&((X (Y 0x4223e131e3a046335f) jw ri a3 a3)&&(X (Y 0x8a040e28810271a594) pw kq dq dq)))&&(([fp,fj,fk,fq].all (fun r=>(fj::[fp,fk,fq]).contains r))&&([fp,fk,fq].all (fun r=>(fp::[fk,fq]).contains r))))&&((dm.all (fun a=>a==fq||fa.contains a))&&([fk,fq].all (fun r=>(fq::[fk]).contains r)))))&&(((((X (Y 0x2802411821c32042c520628840c3cd40e5925535947186d971a89e85f8a0) 1690 715 dn dl)&&(X (Y 0x61a7a000218830e494) th oq dn dn))&&((X (Y 0x4804c15c25435045852c82ca44e4506126537546d56967178e08e2) ju jd em er)&&(X (Y 0x5485c948a50b5864c75da51b59c55d4984d94960c21430043ce44f3108608e17a2) xe se dr dn)))&&((X (Y 0x7e05c55844c248050154365a1c834e) kz kx ej dx)&&(X (Y 0x60060148218378430568648750850980a38b6cc68d54e50f8505117526d35d48d66586da75b7dc7de8e08e1) np ky ei ea)))&&((X (Y 0x1801c12022432842c54864c750854958a5cb) nf ky ef ea)&&(X (Y 0x60148278318430570758888940b74d5ce8cf6938157db) sw mr a3 a3))))&&(((((X (Y 0x31e4803607ce1c865a4c20544635c54225843e1543) mz sw a3 a3)&&(X (Y 0x8623d024a0c46dc556) nf mz a3 a3))&&((dl.all (fun a=>a==fj||ef.contains a))&&([fp,fj,fk,fl].all (fun r=>(fj::[fp,fk,fl]).contains r))))&&((dl.all (fun a=>a==fl||ei.contains a))&&([fp,fk,fl].all (fun r=>(fl::[fp,fk]).contains r))))&&((dl.all (fun a=>a==fp||ej.contains a))&&([fp,fk].all (fun r=>(fp::[fk]).contains r))))))=true:=by decide +kernel
lemma b7:(((((((((((dl.all (fun a=>a==fk||em.contains a))&&(X (Y 0x1001411021442862c72882ca40c44d40e4505925d35945d671875971a75c89e8df8a08e2) 3640 715 dl dl))&&((X (Y 0x10010228628840c40e59259471871a89e8a0) 1690 715 dl dl)&&(ef.all (fun a=>dl.contains a))))&&((ef.all (fun a=>dq.contains a))&&([fj,fk,fq,fl].all (fun r=>(fj::[fk,fq,fl]).contains r))))&&(([fk,fq,fl].all (fun r=>(fk::[fq,fl]).contains r))&&(dl.all (fun a=>a==fq||dz.contains a))))&&((((([fq,fl].all (fun r=>(fq::[fl]).contains r))&&(X (Y 0x2c04415c27438c430748860978a4ce64f7d069581685c) gh gh eb dl))&&((X (Y 0x2801cc2122582de4013933d945f58255a5e010328940f59511b161704762745) 5858710 yh a3 a3)&&(X (Y 0x6006417426c37046852c844e6126536946d571675775a8e0) gx wo a3 a3)))&&((X (Y 0x3d13853e335731d40b84f8037d579b88978d68131f65361970780c08039e69209810689020471621c80e502) s3 112347 a3 a3)&&(X (Y 0x61a35f3203e142239e463002188494) vb s3 a3 a3)))&&((a3.all (fun a=>a==63||dl.contains a))&&([63,4032,fw].all (fun r=>(63::[4032,fw]).contains r)))))&&((((([4032,fw].all (fun r=>(4032::[fw]).contains r))&&(X (Y 0x61a61c7a07a200200418818a30e310494496) 44711280681 mu dp dp))&&((X (Y 0x6cc60f69171064e74d5525174d461e6e166372276069f6d824620b1c80c0085042) 40358903808 km dp dm)&&(X (Y 0x4577522d54538d61543e36de2612df2620e031160c18f74d6d000e00b6862091470ca0886c5700681084658) gx ld dq dp)))&&((X (Y 0x6006417426c36847052c82ca44e4505d45d671a75c8e08e2) tp mr a3 a3)&&(X (Y 0x1160d5053094012157) np tp a3 a3)))&&((a3.all (fun a=>a==fk||dv.contains a))&&([63,4032,fw,fm,fp,fj,fk,fq,fl].all (fun r=>(fk::[63,4032,fw,fm,fp,fj,fq,fl]).contains r)))))&&(((((a3.all (fun a=>a==fp||ds.contains a))&&([63,4032,fw,fm,fp,fj,fq,fl].all (fun r=>(fp::[63,4032,fw,fm,fj,fq,fl]).contains r)))&&((a3.all (fun a=>a==fj||dq.contains a))&&([63,4032,fw,fm,fj,fq,fl].all (fun r=>(fj::[63,4032,fw,fm,fq,fl]).contains r))))&&((a3.all (fun a=>a==fq||en.contains a))&&([63,4032,fw,fm,fq,fl].all (fun r=>(fq::[63,4032,fw,fm,fl]).contains r))))&&((a3.all (fun a=>a==fl||eb.contains a))&&([63,4032,fw,fm,fl].all (fun r=>(fl::[63,4032,fw,fm]).contains r)))))&&(((((((([63,4032,fw,fm].all (fun r=>(63::[4032,fw,fm]).contains r))&&([4032,fw,fm].all (fun r=>(4032::[fw,fm]).contains r)))&&(([fw,fm].all (fun r=>(fw::[fm]).contains r))&&([fm].all (fun r=>(fm::[]).contains r))))&&((X (Y jb) nl gk a3 a3)&&(X (Y ut) mb nl a3 a3)))&&((X (Y 0x59c55b49851a5dd4d9) jz jo dv dv)&&(X (Y 0x31e48c60648042058e70829a8821144635d174b5c53624d064a1dc7c40563df54d6c72598410d3) lf ju ec em)))&&(((((X (Y jv) ky vp dw ec)&&(X (Y 0x1c836065a4ce7d404231e48c4df4cd4635d14225903e154f) tu nx a3 a3))&&((X (Y 0x31e4634223601c87ce65a4d40423e1) re nx a3 a3)&&(es.all (fun a=>dm.contains a))))&&((X (Y 0x4864c75081435c944f2d575b8e11442ca4505d675c8e25cb) tq jw ds ds)&&(X (Y 0x4c15434805025845c54c754948650858a5cb4df56149e5205a25e3) kh kn ee ee)))&&(([fj,fl].all (fun r=>(fl::[fj]).contains r))&&(X (Y jv) vo ir du dm))))&&(((((X (Y lk) nn vo dq du)&&(X (Y lm) ou nn dt dq))&&((X (Y jv) km lf dw ec)&&(X (Y 0x38f3917928158578968d47d361e6a16e372276065f20920b083085) rd iu es ed)))&&(([fj,fh,fk,fl].all (fun r=>(fh::[fj,fk,fl]).contains r))&&([fj,fk,fl].all (fun r=>(fk::[fj,fl]).contains r))))&&((X (Y lk) iz fx eb dr)&&(X (Y im) gn gn du dm))))&&(((((X (Y 0x1442ca4506126536946d57567178e2) iz gp dn dn)&&(X (Y lm) lf km a3 a3))&&((X (Y lm) 47994374912 tp a3 a3)&&(X (Y 0x404c11c23436447c51c650738968a80b34c54d6d08514d261679765889d7de) tc yj a3 a3)))&&((X (Y 0x8623d024a0c46dc55685e3cc2460c06d8552) mu lc a3 a3)&&(X (Y 0x75b8e11c12022c328418024544f5d5) s2 mu a3 a3)))&&((X (Y 0x5dd59c51a4984d955b) lh mh a3 a3)&&(X (Y 0x51351646331e3e139f36242040d39020720a08108469969c) mv pd a3 a3)))))&&((((((((X (Y im) ob jm du dm)&&(X (Y 0x3a26a351f0a121e3566570551d271110f28c2022846051c100318061b2d8189) wu sx a3 a3))&&(([fw,fu,fm,fs,fk].all (fun r=>(fw::[fu,fm,fs,fk]).contains r))&&([fu,fm,fs,fk].all (fun r=>(fk::[fu,fm,fs]).contains r))))&&(([fu,fm,fs].all (fun r=>(fm::[fu,fs]).contains r))&&([fu,fs].all (fun r=>(fu::[fs]).contains r))))&&((a3.all (fun a=>a==fs||du.contains a))&&([fs].all (fun r=>(fs::[]).contains r))))&&(((((X (Y my) rj fx a3 a3)&&(X (Y ll) gp rj a3 a3))&&((X (Y 0x7577166946d5653612) 32715696000 gp a3 a3)&&(X (Y 0x2ca75c5d61444508e2) iz 32715696000 a3 a3)))&&(([fu].all (fun r=>(fu::[]).contains r))&&(X (Y oe) nn pv a3 a3)))&&((X (Y ut) ou nn a3 a3)&&([4032,fw,fu,fm,fs,fj,fh,fk,fl].all (fun r=>(4032::[fw,fu,fm,fs,fj,fh,fk,fl]).contains r)))))&&((((([fw,fu,fm,fs,fj,fh,fk,fl].all (fun r=>(fm::[fw,fu,fs,fj,fh,fk,fl]).contains r))&&([fw,fu,fs,fj,fh,fk,fl].all (fun r=>(fs::[fw,fu,fj,fh,fk,fl]).contains r)))&&(([fw,fu,fj,fh,fk,fl].all (fun r=>(fl::[fw,fu,fj,fh,fk]).contains r))&&([fw,fu,fj,fh,fk].all (fun r=>(fu::[fw,fj,fh,fk]).contains r))))&&(([fw,fj,fh,fk].all (fun r=>(fw::[fj,fh,fk]).contains r))&&(a3.all (fun a=>a==fh||dt.contains a))))&&((X (Y 0x2d27558d31564541de66106236020c68f09060900a703) me gc a3 a3)&&(X (Y jb) uu ix a3 a3))))&&(((((X (Y 0x1801813024837846052c66074485c98ca74b44c44d50f8106916127536947557d665765875b85c8de8df8e1) kx jl dt dm)&&(X (Y 0x4221163e10d531e0123607ce1c865a0544c2463157) vi mw a3 a3))&&((X (Y 0x4805025c55844c1543) 64356093632 vi a3 a3)&&(fc.all (fun a=>dr.contains a))))&&((g6 vg 13 14 fc)&&(g6 kr 11 14 es)))&&((es.all (fun a=>eb.contains a))&&(g6 kr 11 14 ew)))))&&((((((((ew.all (fun a=>eb.contains a))&&(X (Y 0x41911a71b89c29859d39f0a01210a221e5233c10c224054530724828948b3ce40f4d1554595) rx ia ei dy))&&((g6 rx 10 14 ei)&&(g6 kr 11 14 eb)))&&((X (Y rt) gj ft en dr)&&(g6 gj 11 14 (B 3039))))&&(((B 3039).all (fun a=>en.contains a))&&(g6 gj 11 14 ex)))&&(((((X (Y 0x8120738d51369981f) jn js dx dx)&&(X (Y 0x64a0567dc1c44e23507481548da2c25e044e6cb0d785d2455633d160701379918149f30d5496d50db843486612018780) lc jn dz dx))&&((X (Y 0x35f32078e18800261a4944224633e1) rv lc dz dz)&&(X (Y 0x41f10d88728171959312028e40888271a5944621508ca2c475c5d631e00c0063e10cf0c9) 204850 rk en dq)))&&((X (Y 0x7006417426c36046852862c840c44e6126536946d571675771875a89e8e0) 973082298 uk dz dx)&&(X (Y 0x8814910a0cb00604775b0940d511615701205314344f8e1) xl se dl dn)))&&((dz.all (fun a=>dl.contains a))&&(X (Y 0x18861a49400230e7a0) th oq dz dz))))&&(((((X (Y jb) nl gk fg dz)&&(g6 nl 11 14 fg))&&((ed.all (fun a=>dm.contains a))&&(X (Y 0x8412432405426c43c578718948860a30b89f6216de5a07224237194da35d4133153d25d435645744e) mg va ek ew)))&&((X (Y kl) pc gr dm dm)&&(X (Y my) wc ik dm dm)))&&((g6 wc 11 14 fa)&&(fa.all (fun a=>dm.contains a)))))&&(((((g6 gj 11 14 ev)&&(ev.all (fun a=>en.contains a)))&&((g6 gk 11 14 dz)&&(g6 gj 11 14 en)))&&((g6 ft 11 14 fe)&&(fe.all (fun a=>dv.contains a))))&&((X (Y 0x8533df54d2590c76c13d53e10db0c98173a351121d08b6853943a009a08889642229c10a79231e198006) 3670926 lu dv dq)&&(X (Y 0x70a8966c885425a0c25603ce74b8d76477d3606792) oj jy dv dt)))))=true:=by decide +kernel
lemma c5:(((((((((((X (Y 0x4805025c55844c1543) rz kz dv dv)&&(X (Y 0x1c32412021802c52844d535b3d939a31845d41c7e1) pm kq dn dl))&&((X (Y si) uk vk dn dl)&&(X (Y 0x6014821833047856c75483ca84b70d58e8916938177dd) jx jx dv dn)))&&((g6 ph 11 14 er)&&(g6 ph 11 14 fd)))&&((g6 ik 11 14 ee)&&(g6 ph 11 14 ez)))&&(((((g6 ph 11 14 em)&&(em.all (fun a=>dv.contains a)))&&((g6 ph 11 14 dv)&&(X (Y 0x802015028036843852064c87c964a34b38c5ce8cf7505127956168187d979a85b85c8dd8a1) vs yk dt dl)))&&((X (Y 0x8038180220350468580630778880948a60b38c7ce7cf4d06517927d38548158166d78587d989a79b81c81d89e8e0) kp ue dt dl)&&(X (Y 0x7887da8ce8948421d82cc29224074d7136c14173c5544) vu kp du dt)))&&((X (Y jv) wj ja du dm)&&(X (Y 0x3604e20636611de4545d61570537552d245009168f20c14470328075c2582ca) 49392315264 wt ec dw))))&&(((((ec.all (fun a=>dt.contains a))&&(ec.all (fun a=>du.contains a)))&&((X (Y 0x10040188270328458528630778860948b40c7ce64f4d15928d475571885a89e) me gc ec ec)&&(X (Y 0x1421431442c82c92ca44e44f4507927d38d48158568977987d989a8db81c85d8608a18e2) rd iu el ea)))&&((X (Y 0x78c84f8d18907ce80d6126d57577166546931c8042) jj iu el ed)&&(X (Y 0xc22483ce7927d38548158968d76da) iu iu el ea)))&&((X (Y tg) rz kz dn dn)&&(X (Y 0x69920751338d08181f) kx rz dn dn))))&&(((((X (Y 0x4568d47551532d288e70f10d28c6a109f21e6090070d9) ov ov ds dn)&&(X (Y 0x20008180268338450520778860930a48b78c80d7ce64f8104d15138d47558d669985a85c8a0) 46903593664 jk ds dn))&&((X (Y 0x76016245f5e12de69409675739369521264e05064f1cc7027032806da258248) lx s4 eo dx)&&(X (Y 0xa03a20a369f52121e0543566976536551d214e45009174d68f2cc10270174328075a75c6d92582882ca247) lx s4 eg dx)))&&((X (Y 0x1801c12022c32442852892ca48c4cd50e5cf5505915955d675b75c8e18e2) ts nz dn dl)&&(X (Y 0x1802011c22c32442853063873484493ca40b48c50d4ce5cf5505915d55d669975b75c81f8e18e2) 596523200 nz dn dl)))&&((X (Y 0x1c07c13427c36444c578730878960a48b80d80f6905118d38d575679885981a7db7dc8dd89f) vm kt ds dn)&&(X (Y 0x1432c944f5d575b8e11442ca4505d675c8e2) nv kk ds ds))))&&((((((((X (Y 0x3063473883c940a44b) 11998593728 rn eg dw)&&(dq.all (fun a=>a==fw||dw.contains a)))&&(([4032,fw,fu,fm,fs].all (fun r=>(fw::[4032,fu,fm,fs]).contains r))&&(dq.all (fun a=>a==fu||ea.contains a))))&&(([4032,fu,fm,fs].all (fun r=>(fu::[4032,fm,fs]).contains r))&&(dq.all (fun a=>a==fs||el.contains a))))&&(([4032,fm,fs].all (fun r=>(fs::[4032,fm]).contains r))&&(dq.all (fun a=>a==fm||eu.contains a))))&&((((([4032,fm].all (fun r=>(fm::[4032]).contains r))&&(dq.all (fun a=>a==4032||eg.contains a)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(X (Y im) wi rn ec dw)))&&((X (Y 0x2611df22019e2e32a2) 221565760 wi eo ec)&&(dt.all (fun a=>a==fw||ed.contains a))))&&(([4032,fw,fu,fm,fs,fj].all (fun r=>(fw::[4032,fu,fm,fs,fj]).contains r))&&(dt.all (fun a=>a==fu||dy.contains a)))))&&((((([4032,fu,fm,fs,fj].all (fun r=>(fu::[4032,fm,fs,fj]).contains r))&&(dt.all (fun a=>a==fm||ep.contains a)))&&(([4032,fm,fs,fj].all (fun r=>(fm::[4032,fs,fj]).contains r))&&(dt.all (fun a=>a==fs||ec.contains a))))&&(([4032,fs,fj].all (fun r=>(fs::[4032,fj]).contains r))&&(dt.all (fun a=>a==4032||eo.contains a))))&&(([4032,fj].all (fun r=>(4032::[fj]).contains r))&&(X (Y 0x1801813024836047851c63484c964a7cb34c50f69081165261369459571689771b85d7de8a1) so nz ds dl))))&&(((((X (Y 0x7a000261a18849430e) lj mh a3 a3)&&(ey.all (fun a=>ds.contains a)))&&((ey.all (fun a=>dn.contains a))&&(ds.all (fun a=>a==4032||ey.contains a))))&&(([4032,fj,fh].all (fun r=>(4032::[fj,fh]).contains r))&&([4032,fw,fu,fm,fs,fp,fj,fh,fk].all (fun r=>(fk::[4032,fw,fu,fm,fs,fp,fj,fh]).contains r))))&&(([4032,fw,fu,fm,fs,fp,fj,fh].all (fun r=>(4032::[fw,fu,fm,fs,fp,fj,fh]).contains r))&&([fw,fu,fm,fs,fp,fj,fh].all (fun r=>(fw::[fu,fm,fs,fp,fj,fh]).contains r))))))&&(((((((([fu,fm,fs,fp,fj,fh].all (fun r=>(fu::[fm,fs,fp,fj,fh]).contains r))&&([fm,fs,fp,fj,fh].all (fun r=>(fm::[fs,fp,fj,fh]).contains r)))&&(([fs,fp,fj,fh].all (fun r=>(fs::[fp,fj,fh]).contains r))&&([fp,fj,fh].all (fun r=>(fp::[fj,fh]).contains r))))&&(([fj,fh].all (fun r=>(fh::[fj]).contains r))&&(X (Y rt) gj ft a3 a3)))&&((X (Y 0x75c8e21442ca4505d6) kr gj a3 a3)&&(fb.all (fun a=>ds.contains a))))&&(((((fb.all (fun a=>du.contains a))&&(ep.all (fun a=>dt.contains a)))&&((X (Y jb) lr gh dp dp)&&(X (Y 0x5434c15024805c5584) ky nf a3 a3)))&&((X (Y jb) lr gh dr dl)&&(dy.all (fun a=>dt.contains a))))&&(([fm,fh].all (fun r=>(fh::[fm]).contains r))&&(X (Y jb) lr gh eb eb))))&&(((((X (Y 0x2c04411427438c45c53072c860978a48b44e64f7d04d15d469581675a85c8e0) lr gh dv dp)&&(el.all (fun a=>du.contains a)))&&((X (Y im) il jg ed el)&&([4032,fw,fu,fm,fk,fl].all (fun r=>(fw::[4032,fu,fm,fk,fl]).contains r))))&&((X (Y jb) lr gh dm dm)&&(X (Y 0x18861a01478e4823201168901578d10537cd0d584f) ke jy ds dt)))&&(([4032,fw,fu,fm,fp,fj,fh,fk,fl].all (fun r=>(fj::[4032,fw,fu,fm,fp,fh,fk,fl]).contains r))&&([4032,fw,fu,fm,fp,fh,fk,fl].all (fun r=>(fp::[4032,fw,fu,fm,fh,fk,fl]).contains r)))))&&((((([4032,fw,fu,fm,fh,fk,fl].all (fun r=>(fw::[4032,fu,fm,fh,fk,fl]).contains r))&&([4032,fu,fm,fh,fk,fl].all (fun r=>(fh::[4032,fu,fm,fk,fl]).contains r)))&&(([4032,fu,fm,fk,fl].all (fun r=>(fk::[4032,fu,fm,fl]).contains r))&&([4032,fu,fm,fl].all (fun r=>(fl::[4032,fu,fm]).contains r))))&&(([4032,fu,fm].all (fun r=>(4032::[fu,fm]).contains r))&&([fu,fm].all (fun r=>(fu::[fm]).contains r))))&&((X (Y im) sy gi a3 a3)&&(X (Y 0x4e30623601de66158540228070355d3da25848b308454) 46903769792 sy a3 a3)))))&&((((((((X (Y 0x45339f3d93074017556a160970352348b58578888200a) nt jg a3 a3)&&(X (Y 0x7807c18028438848c57867c780884988a8cb) 42540625920 sc du dl))&&((X (Y 0x7e204465c1ca4573563943124133d5) kp wg du du)&&(du.all (fun a=>a==fp||fb.contains a))))&&(([fp,fj,fh,fk,fl].all (fun r=>(fp::[fj,fh,fk,fl]).contains r))&&(du.all (fun a=>a==fj||el.contains a))))&&(([fj,fh,fk,fl].all (fun r=>(fj::[fh,fk,fl]).contains r))&&(du.all (fun a=>a==fh||ec.contains a))))&&((((([fh,fk,fl].all (fun r=>(fh::[fk,fl]).contains r))&&(du.all (fun a=>a==fk||fe.contains a)))&&(([fk,fl].all (fun r=>(fk::[fl]).contains r))&&(du.all (fun a=>a==fl||ff.contains a))))&&((g6 gy 12 14 ec)&&(g6 gj 11 14 ep)))&&((g6 ft 11 14 dy)&&(g6 ik 11 14 ed))))&&(((((X (Y 0x29628489021250080c08639e6982575458510cb3e36dd0942020d52431d31c17cd) jy ke eo dx)&&(g6 jy 9 14 eo))&&((X (Y 0x5434c14825005c558461a84f7cd78e80c8d1890188) jy ke eh dx)&&(g6 jy 9 14 eh)))&&((X (Y 0x2006813828033845052466c73c884980a54b54c74d44e8cf5105d18127138955d685885989a79b8dc81d85f) 51266715695 vj dt dl)&&(X (Y kl) je kv a3 a3)))&&((X (Y mt) uv gr dq dm)&&(X (Y 0x24a8626dc3d05560c4) ip uv dq dq))))&&(((((em.all (fun a=>dl.contains a))&&(eh.all (fun a=>dl.contains a)))&&((dl.all (fun a=>a==fh||eh.contains a))&&([fj,fh,fk].all (fun r=>(fh::[fj,fk]).contains r))))&&(([fj,fk].all (fun r=>(fk::[fj]).contains r))&&(X (Y si) ia ia dn dl)))&&((X (Y 0x8d27554532d615416381e6a139f2220a038c64f1d004e14b08660904708a0087456806c36416046c269871b) rx ia ds dn)&&(X (Y 0x2403c10c26c384454530724860978a48b3ce64f7d04d15547558d67987d985a71b89c8dd8a0) sc mf ds dn)))))=true:=by decide +kernel
lemma d4:((((((((((X (Y 0x2403c10c26c354484530724860948a78b3ce64f4d07d15547158977987d985a75b89c8dd8e0) ly vw ds dn)&&((X (Y 0x1801816023037844852463076c83c984a54b6cc60d68e68f8105116d26936546157d669785879971a81b89c7dd85e81f8e2) 783999022 mf dq dr)&&(X (Y 0xc01412462c76cc74d68e60f7106515525d385e8df) nd nd eb dq)))&&([63,fw,fm,fs,fh].all (fun r=>(fm::[63,fw,fs,fh]).contains r)))&&(([63,fw,fs,fh].all (fun r=>(fh::[63,fw,fs]).contains r))&&([63,fw,fs].all (fun r=>(fs::[63,fw]).contains r))))&&(((([63,fw].all (fun r=>(fw::[63]).contains r))&&(([63].all (fun r=>(63::[]).contains r))&&(X (Y 0x1806014827831843052466c754884978a3cb3cc74d5ce8cf8d05526938158166d87db7dc8a1) ld wo a3 a3)))&&(X (Y 0x7813026031844856068473c86c96ca54b80d68f6905118d375575689971b8a1) os gn dt dm))&&((X (Y 0x1c865a4d47ce04236078c8908d184f) os os dq dt)&&(X (Y 0x18879a31460e0024a028689841270c10059e41c8968901cb7dd3576510454e34d97cd85b3d584f) 56720621620 s9 eh dz))))&&((((X (Y my) s5 gr dl dl)&&((X (Y 0x6947167576536d5612) we s5 dl dl)&&(X (Y 0x5034c15c25404855845d549481b7d98da85879d89c38f44e44c8e17a02092c82c6) xv iu ei dy)))&&([fj,fh,fq,fl].all (fun r=>(fl::[fj,fh,fq]).contains r)))&&(([fj,fh,fq].all (fun r=>(fq::[fj,fh]).contains r))&&(X (Y 0x8625563d00c46dc24a) vn io dl dl))))&&(((([63,fp,fj,fh,fl].all (fun r=>(63::[fp,fj,fh,fl]).contains r))&&(([fp,fj,fh,fl].all (fun r=>(fl::[fp,fj,fh]).contains r))&&(X (Y 0x801411442062c72ca38c44d4505125d35d669875975c81e8df8e2) 2860 715 dl dl)))&&(X (Y 0x11609250038c20681e6981570d5053) ry pk eh dx))&&((ei.all (fun a=>dl.contains a))&&([fj,fh,fk,fl].all (fun r=>(fk::[fj,fh,fl]).contains r)))))&&(((((((X (Y kl) mo mr a3 a3)&&((X (Y 0x81e38c206698080512) ry lv a3 a3)&&(X (Y 0x5573d18630cb10a0881490470066dd) 30534534912 lc ev dz)))&&(ev.all (fun a=>dn.contains a)))&&((eo.all (fun a=>dn.contains a))&&(X (Y 0x89e40c2867181005927e23501ca65c0444d6) 755161920 tm ek dw)))&&((((X (Y 0x3d985a55c2580dd41f8a05615a229e12330128224348418018538758854950a58650b40e4d04cc4d14945d6) 15267267470 755161920 eg ek)&&((X (Y 0x89985a7db81c7988dd81f8a14013c23433843004453873484093ca30644b58d54e4cf51048c5d1) pm rg ez dy)&&([fj,fh,fk,fq].all (fun r=>(fk::[fj,fh,fq]).contains r))))&&([fj,fh,fq].all (fun r=>(fj::[fh,fq]).contains r)))&&(([fh,fq].all (fun r=>(fh::[fq]).contains r))&&(X (Y 0x85925a55b0dc5583dd8df2e05e11623de4631412825835804052c750950638b44d4cf5cc495) su it dt dn))))&&((((X (Y 0x1cb4d765d0457e3351) 32220120990 su dt dt)&&((X (Y 0x20068138280338450528670740888938a58b58c74d44e8cf5105d17126537547d569665765879b75c89e89f8e08e2) py gx dt dl)&&(X (Y oe) gb gb dp dl)))&&([63,4032,fw,fm,fj,fh,fk].all (fun r=>(fj::[63,4032,fw,fm,fh,fk]).contains r)))&&(([63,4032,fw,fm,fh,fk].all (fun r=>(fk::[63,4032,fw,fm,fh]).contains r))&&([63,4032,fw,fm,fh].all (fun r=>(fh::[63,4032,fw,fm]).contains r)))))&&(((([63,4032,fw,fm].all (fun r=>(4032::[63,fw,fm]).contains r))&&(([63,fw,fm].all (fun r=>(fw::[63,fm]).contains r))&&([63,fm].all (fun r=>(fm::[63]).contains r))))&&(g6 gn 10 14 el))&&((X (Y mt) tk mg dq dm)&&(X (Y 0x10058170228388440588648760888978a30b40c5cd74e40f8d071251369461581675781869971b7dc81f8a1) sd ld dq dp)))))&&(((((((X (Y 0x590470db0c95978a341111d70b2855948a040e29a108702018006) xf xp dq dq)&&((eu.all (fun a=>dq.contains a))&&(X (Y ur) kq px ef ea)))&&(eg.all (fun a=>dn.contains a)))&&(([63,4032,fw,fm].all (fun r=>(fw::[63,4032,fm]).contains r))&&([63,4032,fm].all (fun r=>(4032::[63,fm]).contains r))))&&((((dq.all (fun a=>a==63||ef.contains a))&&(([63,fm].all (fun r=>(63::[fm]).contains r))&&(g6 iq 11 14 eu)))&&(g6 ft 11 14 ea))&&((g6 ly 10 14 dw)&&(g6 iq 11 14 eg))))&&((((g6 iq 11 14 ef)&&((g6 iq 11 14 dq)&&(g6 gy 12 14 fb)))&&(g6 gj 11 14 et))&&((g6 ke 9 14 dx)&&(g6 mg 10 14 ek))))&&((((X (Y 0x5c34c15024805455842d51d321419225729675b44f8e12c9) jl ke ey dx)&&((g6 jl 9 14 ey)&&(X (Y jb) jl ke ej dx)))&&(g6 jl 9 14 ej))&&((X (Y ll) rj gp ds dn)&&(g6 gy 12 14 du)))))&&(((((((X (Y 0x78c84f8d189080e7cd0120d5157116094053) rc ke dp dp)&&((g6 ft 11 14 dr)&&(g6 vz 12 14 dm)))&&(X (Y kl) 15267324814 ia dl dl))&&((X (Y 0x2403c10c26c354484530724860948a78b3ce64f4d07d17927d38547555d68d77987d975a71b8dc89d8e08a1) 755159085 tb ei dy)&&(X (Y 0x3c03413823034044456c664768860970a74b54c4cd50e48f5905d155285e) lv pk em dx)))&&((((X (Y 0x8c55e38435617c14df78049e8845a2802520) lv pk ej dx)&&(([fp,fh,fk,fl].all (fun r=>(fp::[fh,fk,fl]).contains r))&&(X (Y 0x3003413823c340444548c4cd50e54f5905d1) ng js ej dx)))&&(ej.all (fun a=>dl.contains a)))&&(([fp].all (fun r=>(fp::[]).contains r))&&(X (Y 0x3d985a55b0dc25855d41f8a05a112229e0e338110250320058530728848948b40e4cf4d15d5) mo mz eh dz))))&&((((X (Y my) 59993190455 gu a3 a3)&&((X (Y 0x2c01414427438c45c52c730860978a48b44d68f8105115d36557d675985c8df) 630456357 ju eb dl)&&(X (Y 0x8d184f7cd80c08039e512698206890) nq ix a3 a3)))&&(X (Y 0x7a000261a18849430e) sv nq a3 a3))&&((X (Y 0x6006817426c37046452072c878c80d8ce84f8907d15135d475975a8df8e0) 65446874880 wo a3 a3)&&(X (Y 0x7038815821004052846d58536d47123d725675b8d93da41845d2dc80d44e24c2108e18e089e1e22092c8286) py jr en dl))))&&((((X (Y 0x48060148278318430558670758888940b54c6cd78e84f8908514d26536147d57166d769981b79d81e81f8e1) 31632656192 jf dv dm)&&((X (Y 0x18861a49430e0027a0) rc jy ds dt)&&([63,fp,fh,fk,fq,fl].all (fun r=>(63::[fp,fh,fk,fq,fl]).contains r))))&&(([fp,fh,fk,fq,fl].all (fun r=>(fp::[fh,fk,fq,fl]).contains r))&&([fh,fk,fq,fl].all (fun r=>(fh::[fk,fq,fl]).contains r))))&&((X (Y my) 59993190400 me a3 a3)&&(X (Y 0x1802061cc2922582de1c13874133d945f2c280844e89485a8e08c32c944f1158db16128488a89c5e22c58dd) 27917395610 jm a3 a3)))))=true:=by decide +kernel
lemma j4:((((((((d8 rk 4294975488 19327434752 255 0 0 4 Un)&&(d8 pl 402654336 33554944 255 0 0 4 Uo))&&((d8 rl ww 17264803840 ms 0 0 6 Tj)&&(d8 s9 1342189585 19377750018 iv 2080 2273 8 Tk)))&&((d8 wf 4299169792 19329007616 wq 32 34 7 Tl)&&(d8 s8 4294975508 19327434754 ms 32 33 6 To)))&&((d8 jd 134226304 100712960 ms 32 34 7 Tp)&&(d8 nx 5905584128 vv ms 0 0 5 Ix)))&&(((((d8 xm 809762816 25165824 255 0 0 4 Tw)&&(d8 kn 134230025 50364418 ms 32 34 7 Tx))&&((d8 7989120 6301056 1688064 iv 32 32 8 Ty)&&(d8 vx 6300800 27917910528 gl 32 32 8 Tz)))&&((d8 uj 8328 33282 511 0 0 4 Ir)&&(d8 nt 6039804224 43033739776 fz gf 0x249638a2 10 Is)))&&((d8 ny 1476408512 27967717888 fz gw 0x8e28a2 9 Iu)&&(d8 oi 809766912 93536256 gl 0 0 7 Iw))))&&(((((d8 ri 1476396096 25786581504 ms 0 0 5 Iy)&&(d8 vq 671090816 45130711552 ms 0 0 4 Iz))&&((d8 te 2099468 9617952 gl 32 33 6 Ja)&&(d8 vt 5905586496 vv gl 32 32 6 Jb)))&&((d8 wd ww 19446366208 gl 32 32 7 Jc)&&(d8 ta 5371080704 10739040256 iv 2080 2275 8 Jk)))&&((d8 so 2372032 1622528 gl gm 0x238e3 8 Jl)&&(d8 va 536885701 117588002 fr gm 0x21861 10 Jm))))&&(((((d8 tm 671099264 100844032 iv 2080 2147 8 Ju)&&(d8 lx 536881540 100810786 iv 0 0 7 Jy))&&((d8 mg 5371080717 rq fr gw 0x8a4920 9 Kd)&&(d8 mr 2105740 1622530 iv gm 0x23862 8 Kf)))&&((d8 mf wz vr gg gm 0x228a0 9 Kg)&&(d8 oj 673188108 76546592 gl 32 33 8 Kh)))&&((d8 mo 134226316 100712962 iv 32 32 8 Km)&&(d8 jl 671094857 16941600 gl 32 34 7 Ko))))=true:=by decide +kernel
lemma j5:((((((((d8 kz 671090889 50332194 gl 2080 2211 8 Kp)&&(d8 uk 2359757 1573378 sr 2080 2210 7 Kv))&&((d8 vk 12749 49666 sr 32 32 6 Ls)&&(d8 vk 12749 49666 sr 2080 2208 7 La)))&&((d8 oq xk yf ss gm 0x24920 9 Lb)&&(d8 pk 673450048 25166336 wq 32 34 7 Le)))&&((d8 kx 673450304 93323776 gl 32 32 8 Lf)&&(d8 mr 2105740 1622530 iv gm 0x21861 7 Lj)))&&(((((d8 wo 6301084 1688066 fr 2080 2144 8 Lt)&&(d8 lv 671090761 16777760 wq 0 0 5 Lx))&&((d8 ld 6042157069 43042996256 fr gw 0x8a28a2 9 Ma)&&(d8 vp 6042157056 43042996224 iv 32 32 8 Mg)))&&((d8 pv 2107788 10142242 fr gw 0x862860 8 Ng)&&(d8 pv 2107788 10142242 fr gw 0x8628a0 8 Nh)))&&((d8 mw xj 93569536 ga ii 0x8228a38e0 9 Nk)&&(d8 mw xj 93569536 ga gf 0x228a38e0 9 Nl))))&&(((((d8 vg 6314802624 62404674048 oh ic 0x289e78e48a28e4 13 Nm)&&(d8 tb 4297064844 10738991618 iv 2080 2147 8 Nn))&&((d8 js 136577216 50856448 ms 32 33 6 Np)&&(d8 mz 805318673 50528290 iv gm 0x23861 8 Nq)))&&((d8 oq xk yf ss gw 0x924921 9 Nr)&&(d8 ly xy yd fz ii 0x8a49218a2 9 Nu)))&&((d8 wt 5368983552 2266513408 gl 32 34 7 Nw)&&(d8 ly xy yd fz gf 0x258a28e3 10 Nx))))&&(((((d8 nz 134222157 83935744 gl 0 0 7 Ob)&&(d8 ph 673450445 127402530 ga jq 0x9648628a48a2 11 Od))&&((d8 sc 537145349 ty gg 0 0 8 Og)&&(d8 ov 6042159424 43042996736 fr 32 32 9 Ol)))&&((d8 jg wx wk fz 32 32 9 Oq)&&(d8 nm xu yc sg 2080 2144 8 Pr)))&&((d8 nm xu yc sg 2080 2144 8 Ps)&&(d8 jg wx wk fz gw 0x8e38e1 9 Pw))))=true:=by decide +kernel
lemma x3:(((((d8 ke 673454144 25330176 gl gm 0x248a1 9 Qe)&&(d8 vj pg 62310810146 ga 32 32 10 Qf))&&((d8 mf wz vr gg 2080 2082 8 Fl)&&((d8 vw 4294976924 27917402626 fz gm 0x238a3 8 Fm)&&(d8 nd xt ya ga gw 0x8618e0 10 Fn))))&&((d8 nd xt ya ga 32 32 10 Fp)&&(d8 vl 5100281876 53787967522 gg gm 0x21922 9 Fz)))&&((d8 vz 5641614805 19446448130 ub 32 32 12 Hb)&&((d8 xx 136589773 119063042 ga iy 0x209258628a3 10 Hq)&&(d8 vh 5240786204 60206088736 fy 2080 2080 9 Hr))))=true:=by decide +kernel
lemma b4:((((((((j2 ip uz vf gl)&&(j2 gj pp pa fo))&&((j2 gr xd rq gl)&&(j2 il tx tz fz)))&&((j2 ft ij ib fo)&&(j2 gp wy vy fr)))&&((j2 fx jt jp fr)&&(j2 ix tj um gg)))&&(((((j2 gh ml nj fr)&&(j2 gk mi ni fy))&&((j2 jf tv ui gg)&&(j2 gx pg ul fr)))&&((j2 gc ln ks fy)&&(j2 ir sq rb fr)))&&((j2 gn pt oy ma)&&(j2 jk uy wr fz))))&&(((((j2 ia sn rp nh)&&(j2 ik sj ro fo))&&((j2 jx xz ye fr)&&(j2 gy pn ow ie)))&&((j2 kt xw ty fo)&&(j2 gi lw lz fo)))&&((j2 gu po ox ig)&&(j2 gz pu oz gg))))&&(((((j2 io sk ra kd)&&(j2 gb mm mq fz))&&((j2 it sl rh fr)&&(j2 c8 kf md fv)))&&((j2 iq ti ua ga)&&(j2 jh tr uh fr)))&&((j2 jr vd ve fr)&&(j2 gq ol nr gv))))=true:=by decide +kernel
lemma f0:((((((((((b3 ip 0 0 8 Tm)&&(b3 ip 0 0 8 Tn))&&(b3 ip 2080 2144 8 Tq))&&(b3 ip 2080 2209 8 Tr))&&((((b3 gj gm ud 11 Ts)&&(b3 gr gm 0x238e0 8 Tt))&&(b3 gr gm 0x228e3 8 Tu))&&(b3 gj gw 0x9228a3 11 Tv)))&&((((b3 gj gw 0x8a28a3 11 Ua)&&(b3 gj gf 0x269238a3 11 Iq))&&(b3 gj 32 32 11 It))&&(b3 gj ic 0x258618a48a29a4 11 Iv)))&&((((b3 il iy 0x218228a28a2 8 Jd)&&(b3 il jq 0x8e38628a28a1 8 Je))&&(b3 il ii 0x8618628a2 8 Jf))&&(b3 il ii 0x8a18a2862 8 Jg)))&&(((((((b3 il ii 0x8628a28a2 8 Jh)&&(b3 ft ic 0x249a49a69a2923 11 Ji))&&(b3 ft iy 0x249a68e6923 11 Jj))&&(b3 ft 32 32 11 Jn))&&((((b3 gp gm 0x248a0 9 Jo)&&(b3 fx 32 33 9 Jp))&&(b3 fx 32 33 9 Jq))&&(b3 gp 32 32 9 Jr)))&&((((b3 fx 32 32 9 Js)&&(b3 fx 32 33 9 Jt))&&(b3 fx 32 32 9 Jv))&&(b3 fx ic sh 9 Jw)))&&((((b3 gr 32 33 7 Jx)&&(b3 fx ic sh 9 Jz))&&(b3 fx jq 0x8e3924924862 9 Ka))&&(b3 gp 32 33 9 Kb))))&&(((((((b3 fx gw 0x8a4924 9 Kc)&&(b3 ft ko yg 11 Ke))&&(b3 ix gm 0x228a0 9 Ki))&&(b3 gh gw 0x8e28e0 9 Kj))&&((((b3 gk 2080 2080 10 Kk)&&(b3 gh 32 32 9 Kl))&&(b3 gh 32 32 9 Kn))&&(b3 gh gf 0x238e0922 9 Kq)))&&((((b3 gh gf 0x238e1921 9 Kr)&&(b3 gh gf 0x238e1922 9 Ks))&&(b3 jf 32 33 9 Kt))&&(b3 jf 32 33 9 Ku)))&&((((b3 jf gm ud 9 Kw)&&(b3 jf gf 0x228a38a2 9 Kx))&&(b3 jf gm 0x228e2 9 Ky))&&(b3 gk 2080 2080 10 Kz))))&&(((((((b3 gk 32 32 10 Lc)&&(b3 gh 32 33 9 Ld))&&(b3 gh 32 32 9 Lg))&&(b3 gh 32 32 9 Lh))&&((((b3 gh 32 32 9 Li)&&(b3 gh gf 0x218a3924 9 Lk))&&(b3 gx 32 32 9 Ll))&&(b3 gx 32 32 9 Lm)))&&((((b3 gx 32 33 9 Ln)&&(b3 gx gf 0x22922922 9 Lo))&&(b3 gx gf 0x23923922 9 Lp))&&(b3 gk 2080 2080 10 Lq)))&&((((b3 gk 32 32 10 Lr)&&(b3 ix 2080 2082 8 Lu))&&(b3 ix 2080 2274 8 Lv))&&(b3 ix gm 0x238e1 8 Lw))))=true:=by decide +kernel
lemma f1:((((((((((b3 ix gm 0x218a2 8 Ly)&&(b3 gk gw 0x961863 10 Lz))&&(b3 gk 32 32 10 Mb))&&(b3 gk 32 33 10 Mc))&&((((b3 gk 32 33 10 Md)&&(b3 gk ii 0x9248628a2 10 Me))&&(b3 gc 2080 2145 10 Mf))&&(b3 ir 32 32 9 Mh)))&&((((b3 ir gm 0x238e2 9 Mi)&&(b3 ir gf 0x238e28a4 9 Mj))&&(b3 ir 32 33 9 Mk))&&(b3 ir gf 0x229248e2 9 Ml)))&&((((b3 gc 2080 2080 10 Mm)&&(b3 gc 2080 2080 10 Mn))&&(b3 gn 32 33 9 Mo))&&(b3 gn 32 33 9 Mp)))&&(((((((b3 gn 32 33 9 Mq)&&(b3 gn 32 33 9 Mr))&&(b3 gn gm 0x22924 9 Ms))&&(b3 gc 32 32 10 Mt))&&((((b3 gc 32 32 10 Mu)&&(b3 gc 32 32 10 Mv))&&(b3 gc 32 32 10 Mw))&&(b3 gc 32 33 10 Mx)))&&((((b3 gc 32 32 10 My)&&(b3 fx 32 32 8 Mz))&&(b3 fx gw 0x8e38e1 8 Na))&&(b3 fx 2080 2209 8 Nb)))&&((((b3 fx 32 34 8 Nc)&&(b3 fx 32 32 8 Nd))&&(b3 fx gm 0x238a2 8 Nf))&&(b3 gc mx xh 10 Ni))))&&(((((((b3 jk gm 0x20862 8 Nj)&&(b3 ia gw 0x861962 10 No))&&(b3 gk rr 0x9669a69a49218a2 11 Ns))&&(b3 ik gm 0x228e3 11 Nt))&&((((b3 ik gf 0x269218a3 11 Nv)&&(b3 ik 32 32 11 Ny))&&(b3 ik 32 32 11 Nz))&&(b3 ik lq 0x269a69a4924861862 11 Oa)))&&((((b3 jx gf 0x238628a2 9 Oc)&&(b3 gy 32 32 12 Oe))&&(b3 gy 32 32 12 Of))&&(b3 gc ic 0x258e69a69a6863 11 Oh)))&&((((b3 gy 32 32 12 Oi)&&(b3 gn gf 0x249228a2 10 Oj))&&(b3 gy 32 33 12 Ok))&&(b3 jk 32 32 9 Om))))&&(((((((b3 kt 32 33 10 On)&&(b3 kt 32 33 10 Oo))&&(b3 kt gm ud 10 Op))&&(b3 ft 32 32 10 Os))&&((((b3 ft 32 34 10 Ot)&&(b3 ft 32 34 10 Ou))&&(b3 ft 32 34 10 Ov))&&(b3 ft 32 33 10 Ow)))&&((((b3 ft gf xi 10 Ox)&&(b3 ft 32 33 10 Oy))&&(b3 ft 32 33 10 Oz))&&(b3 ft 32 34 10 Pa)))&&((((b3 ft 32 34 10 Pb)&&(b3 ft 32 34 10 Pc))&&(b3 ft gf xi 10 Pd))&&(b3 ft iy 0x238e49218a0 10 Pe))))=true:=by decide +kernel
lemma f2:((((((((((b3 ft gf 0x249218a0 10 Pf)&&(b3 ft 32 32 10 Pg))&&(b3 ft 32 33 10 Ph))&&(b3 ft 32 33 10 Pi))&&((((b3 ft 32 32 10 Pj)&&(b3 ft gw 0x8a28e3 10 Pk))&&(b3 ft 32 33 10 Pl))&&(b3 ft ic 0x24964964921861 10 Pm)))&&((((b3 gy jq 0x8669e48628a2 12 Pn)&&(b3 jk gf 0x23863920 9 Po))&&(b3 jk gw 0x8e3920 9 Pp))&&(b3 gi 2080 2080 10 Pq)))&&((((b3 gi gf 0x22823961 10 Ib)&&(b3 gi gw 0x823961 10 Ic))&&(b3 gi 2080 2081 10 Pt))&&(b3 gi 32 32 10 Pu)))&&(((((((b3 gi 32 32 10 Pv)&&(b3 gi 32 32 10 Px))&&(b3 gi ic 0x248e4924861862 10 Py))&&(b3 gi 32 32 10 Pz))&&((((b3 gi 32 33 10 Qa)&&(b3 gi 32 32 10 Qb))&&(b3 gi iy 0x249249218a2 10 Qc))&&(b3 gy ug uf 12 Qd)))&&((((b3 gu iy 0x208e59669a0 11 Qg)&&(b3 gu 2080 2210 11 Qh))&&(b3 ia gw 0x924822 9 Fh))&&(b3 ia gf 0x22924862 9 Fi)))&&((((b3 ia gf 0x21924862 9 Fj)&&(b3 ia gw 0x924862 9 Fk))&&(b3 gu 2080 2081 11 Fo))&&(b3 gu 2080 2082 11 Fq))))&&(((((((b3 gz 32 32 8 Fr)&&(b3 gz 32 33 8 Fs))&&(b3 gz 0 0 8 Ft))&&(b3 gz 0 0 8 Fu))&&((((b3 gz 32 33 8 Fv)&&(b3 gz gm ud 8 Fw))&&(b3 io 2080 2081 10 Fx))&&(b3 io 32 33 10 Fy)))&&((((b3 io 32 32 10 Ga)&&(b3 io 32 34 10 Gb))&&(b3 io gw 0x8a2965 10 Gc))&&(b3 gu ii 0x8258a28e0 11 Gd)))&&((((b3 gu gf 0x258a28e0 11 Ge)&&(b3 gb 32 32 9 Gf))&&(b3 gb 32 32 9 Gg))&&(b3 gb ii wm 9 Gh))))&&(((((((b3 gb ii wm 9 Gi)&&(b3 gb ii wn 9 Gj))&&(b3 gb ii wn 9 Gk))&&(b3 gb gf 0x248a48e2 9 Gl))&&((((b3 gb 2080 2147 9 Gm)&&(b3 it 2080 2212 9 Gn))&&(b3 it 2080 2274 9 Go))&&(b3 it 32 32 9 Gp)))&&((((b3 it 32 33 9 Gq)&&(b3 it gm 0x22923 9 Gr))&&(b3 gb gm 0x238e0 9 Hc))&&(b3 gb gm 0x208a2 9 Gt)))&&((((b3 gb iy 0x248e38e3861 9 Hd)&&(b3 c8 rr 0x9249249258a58e3 14 Gs))&&(b3 iq lq 0x26966923921861862 11 Gu))&&(b3 iq pe 0x9a58e6924921861862 11 Gv))))=true:=by decide +kernel
lemma l6:(((((((b3 iq pe 0x9a58a6924921861862 11 Gw)&&((b3 iq lq 0x238a6924921861862 11 Gx)&&(b3 iq ic 0x258618a4926922 11 Gy)))&&(b3 c8 jq 0x9269a78e38e4 14 Gz))&&((b3 c8 gf 0x258a5924 14 Ha)&&(b3 c8 ii 0x8e49638e4 14 He)))&&((((b3 jh 32 32 9 Hf)&&((b3 jh 32 33 9 Hg)&&(b3 jh 32 33 9 Hh)))&&((b3 jh 32 33 9 Hi)&&(b3 jh gm 0x21924 9 Hj)))&&((b3 jx 2080 2147 8 Hk)&&(b3 jx 32 35 8 Hl))))&&((((b3 jr 32 32 9 Hm)&&((b3 jr 32 33 9 Hn)&&(b3 jr gm 0x22861 9 Ho)))&&(b3 jr gf 0x218a4923 9 Hp))&&((b3 gq ii 0x9a6862920 11 Hs)&&(b3 gq 2080 2081 11 Ht))))&&((((b3 gq 2080 2146 11 Hu)&&((b3 gq 2080 2146 11 Hv)&&(b3 gq 2080 2082 11 Hw)))&&((b3 gq jq 0x9a49658a28a0 11 Hx)&&(b3 gq iy 0x249658a28a0 11 Hy)))&&((b3 c8 mx xg 14 Hz)&&(b3 c8 iw ru 14 Ia))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 rk 4294975488 19327434752 255 0 0 4 [] Un dq)&&(a5 pl 402654336 33554944 255 0 0 4 [] Uo dp))&&(a5 rl ww 17264803840 ms 0 0 6 [] Tj du))&&(a5 wf 4299169792 19329007616 wq 32 34 7 [] Tl dy))&&((((a5 ip uz vf gl 0 0 8 [] Tm ed)&&(a5 ip uz vf gl 0 0 8 [fh] Tn es))&&(a5 s8 4294975508 19327434754 ms 32 33 6 [] To dq))&&(a5 jd 134226304 100712960 ms 32 34 7 [] Tp er)))&&((((a5 ip uz vf gl 2080 2144 8 [fh,fl] Tq dw)&&(a5 nx 5905584128 vv ms 0 0 5 [] Ix a3))&&(a5 gj pp pa fo gm ud 11 [] Ts ex))&&(a5 gr xd rq gl gm 0x238e0 8 [] Tt dw)))&&((((a5 gj pp pa fo gw 0x9228a3 11 [fq] Tv er)&&(a5 xm 809762816 25165824 255 0 0 4 [] Tw ds))&&(a5 kn 134230025 50364418 ms 32 34 7 [] Tx ee))&&(a5 7989120 6301056 1688064 iv 32 32 8 [] Ty ea)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 vx 6300800 27917910528 gl 32 32 8 [] Tz ea)&&(a5 gj pp pa fo gw 0x8a28a3 11 [fk,fq] Ua ep))&&(a5 gj pp pa fo gf 0x269238a3 11 [fh,fk,fq] Iq eu))&&(a5 uj 8328 33282 511 0 0 4 [] Ir dl))&&((((a5 nt 6039804224 43033739776 fz gf 0x249638a2 10 [] Is et)&&(a5 gj pp pa fo 32 32 11 [fj,fh,fk,fq] It et))&&(a5 oi 809766912 93536256 gl 0 0 7 [] Iw dy))&&(a5 ri 1476396096 25786581504 ms 0 0 5 [] Iy a3)))&&((((a5 vq 671090816 45130711552 ms 0 0 4 [] Iz a3)&&(a5 te 2099468 9617952 gl 32 33 6 [] Ja a3))&&(a5 vt 5905586496 vv gl 32 32 6 [] Jb a3))&&(a5 wd ww 19446366208 gl 32 32 7 [] Jc du)))&&((((a5 il tx tz fz iy 0x218228a28a2 8 [] Jd dm)&&(a5 il tx tz fz jq 0x8e38628a28a1 8 [fw] Je dr))&&(a5 il tx tz fz ii 0x8618628a2 8 [fw,fu] Jf dn))&&(a5 il tx tz fz ii 0x8a18a2862 8 [4032,fw,fu] Jg dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((a5 il tx tz fz ii 0x8628a28a2 8 [4032,fw,fu,fm] Jh a3)&&((a5 ta 5371080704 10739040256 iv 2080 2275 8 [] Jk dx)&&(a5 so 2372032 1622528 gl gm 0x238e3 8 [] Jl dx)))&&((((a5 ft ij ib fo 32 32 11 [fj,fh,fk] Jn dx)&&(a5 fx jt jp fr 32 33 9 [fk] Jp dy))&&(a5 fx jt jp fr 32 33 9 [fh,fk] Jq ea))&&(a5 gp wy vy fr 32 32 9 [] Jr ev)))&&((a5 fx jt jp fr 32 32 9 [] Js dp)&&((a5 fx jt jp fr 32 33 9 [] Jt ed)&&(a5 tm 671099264 100844032 iv 2080 2147 8 [] Ju dw))))&&((((a5 fx jt jp fr 32 32 9 [fh] Jv dw)&&(a5 fx jt jp fr ic sh 9 [fj,fh] Jw ee))&&(a5 gr xd rq gl 32 33 7 [] Jx dl))&&(a5 lx 536881540 100810786 iv 0 0 7 [] Jy dn)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((a5 fx jt jp fr ic sh 9 [fj,fh,fk] Jz ek)&&((a5 mg 5371080717 rq fr gw 0x8a4920 9 [] Kd dm)&&(a5 mr 2105740 1622530 iv gm 0x23862 8 [] Kf dy)))&&((((a5 gh ml nj fr gw 0x8e28e0 9 [] Kj dp)&&(a5 gk mi ni fy 2080 2080 10 [] Kk dp))&&(a5 gh ml nj fr 32 32 9 [] Kl es))&&(a5 mo 134226316 100712962 iv 32 32 8 [] Km er)))&&((((a5 gh ml nj fr 32 32 9 [fl] Kn dw)&&(a5 jl 671094857 16941600 gl 32 34 7 [] Ko dm))&&(a5 gh ml nj fr gf 0x238e0922 9 [fj,fl] Kq ek))&&(a5 gh ml nj fr gf 0x238e1921 9 [fp,fj,fl] Kr ee)))&&((((a5 jf tv ui gg 32 33 9 [] Kt ee)&&(a5 jf tv ui gg 32 33 9 [fk] Ku fa))&&(a5 uk 2359757 1573378 sr 2080 2210 7 [] Kv dx))&&(a5 vk 12749 49666 sr 32 32 6 [] Ls a3)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 jf tv ui gg gm ud 9 [fk,fq] Kw ek)&&(a5 jf tv ui gg gf 0x228a38a2 9 [fp,fk,fq] Kx dw))&&(a5 gk mi ni fy 2080 2080 10 [fm] Kz dm))&&(a5 vk 12749 49666 sr 2080 2208 7 [] La dl))&&((((a5 gk mi ni fy 32 32 10 [fw,fm] Lc dn)&&(a5 gh ml nj fr 32 33 9 [] Ld em))&&(a5 pk 673450048 25166336 wq 32 34 7 [] Le dx))&&(a5 kx 673450304 93323776 gl 32 32 8 [] Lf dx)))&&((((a5 gh ml nj fr 32 32 9 [fk] Lg ej)&&(a5 gh ml nj fr 32 32 9 [fp,fk] Lh ei))&&(a5 gh ml nj fr 32 32 9 [fp,fk,fl] Li ef))&&(a5 mr 2105740 1622530 iv gm 0x21861 7 [] Lj a3)))&&((((a5 gh ml nj fr gf 0x218a3924 9 [fp,fj,fk,fl] Lk dl)&&(a5 gx pg ul fr 32 32 9 [] Ll ei))&&(a5 gx pg ul fr 32 32 9 [fl] Lm dz))&&(a5 gx pg ul fr 32 33 9 [fq,fl] Ln em)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 gx pg ul fr gf 0x22922922 9 [fk,fq,fl] Lo ef)&&(a5 gk mi ni fy 2080 2080 10 [4032,fw,fm] Lq dl))&&(a5 gk mi ni fy 32 32 10 [63,4032,fw,fm] Lr eb))&&(a5 ix tj um gg 2080 2082 8 [] Lu dm))&&((((a5 ix tj um gg 2080 2274 8 [fw] Lv dn)&&(a5 ix tj um gg gm 0x238e1 8 [4032,fw] Lw dl))&&(a5 lv 671090761 16777760 wq 0 0 5 [] Lx a3))&&(a5 gk mi ni fy 32 32 10 [63,4032,fw,fm,fq,fl] Mb dq)))&&((((a5 gk mi ni fy 32 33 10 [63,4032,fw,fm,fj,fq,fl] Mc ds)&&(a5 gk mi ni fy 32 33 10 [63,4032,fw,fm,fp,fj,fq,fl] Md dv))&&(a5 gc ln ks fy 2080 2145 10 [] Mf dv))&&(a5 vp 6042157056 43042996224 iv 32 32 8 [] Mg ec)))&&((((a5 ir sq rb fr 32 32 9 [] Mh dw)&&(a5 ir sq rb fr gf 0x238e28a4 9 [fj,fl] Mj ek))&&(a5 ir sq rb fr 32 33 9 [fp,fj,fl] Mk ee))&&(a5 gc ln ks fy 2080 2080 10 [fk] Mm dt)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 gc ln ks fy 2080 2080 10 [fh,fk] Mn dq)&&(a5 gn pt oy ma 32 33 9 [] Mo dw))&&(a5 gn pt oy ma 32 33 9 [fj] Mp es))&&(a5 gn pt oy ma 32 33 9 [fj,fl] Mq ee))&&((((a5 gn pt oy ma 32 33 9 [fj,fk,fl] Mr ed)&&(a5 gc ln ks fy 32 32 10 [fj,fh,fk] Mt dm))&&(a5 gc ln ks fy 32 32 10 [fw,fj,fh,fk] Mu dr))&&(a5 gc ln ks fy 32 32 10 [fw,fu,fj,fh,fk] Mv eb)))&&((((a5 gc ln ks fy 32 32 10 [fw,fu,fj,fh,fk,fl] Mw du)&&(a5 gc ln ks fy 32 33 10 [fw,fu,fs,fj,fh,fk,fl] Mx dp))&&(a5 gc ln ks fy 32 32 10 [fw,fu,fm,fs,fj,fh,fk,fl] My dn))&&(a5 fx jt jp fr 32 32 8 [] Mz du)))&&((((a5 fx jt jp fr gw 0x8e38e1 8 [fs] Na dr)&&(a5 fx jt jp fr 2080 2209 8 [fu,fs] Nb dp))&&(a5 fx jt jp fr 32 34 8 [fu,fm,fs] Nc dv))&&(a5 fx jt jp fr 32 32 8 [fu,fm,fs,fk] Nd dm)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w4:(((((a5 fx jt jp fr gm 0x238a2 8 [fw,fu,fm,fs,fk] Nf a3)&&(a5 pv 2107788 10142242 fr gw 0x862860 8 [] Ng dr))&&((a5 pv 2107788 10142242 fr gw 0x8628a0 8 [fu] Nh a3)&&((a5 jk uy wr fz gm 0x20862 8 [] Nj dt)&&(a5 mw xj 93569536 ga ii 0x8228a38e0 9 [] Nk dt))))&&((a5 mw xj 93569536 ga gf 0x228a38e0 9 [fh] Nl a3)&&((a5 tb 4297064844 10738991618 iv 2080 2147 8 [] Nn dy)&&(a5 ia sn rp nh gw 0x861962 10 [] No dy))))&&((a5 js 136577216 50856448 ms 32 33 6 [] Np dx)&&((a5 mz 805318673 50528290 iv gm 0x23861 8 [] Nq dz)&&(a5 ik sj ro fo gm 0x228e3 11 [] Nt ee))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 ik sj ro fo gf 0x269218a3 11 [fk] Nv ed)&&(a5 wt 5368983552 2266513408 gl 32 34 7 [] Nw dw))&&(a5 ik sj ro fo 32 32 11 [fh,fk] Ny dw))&&(a5 ik sj ro fo 32 32 11 [fj,fh,fk] Nz ek))&&((((a5 jx xz ye fr gf 0x238628a2 9 [] Oc dn)&&(a5 gy pn ow ie 32 32 12 [] Oe ff))&&(a5 gy pn ow ie 32 32 12 [fl] Of fe))&&(a5 gy pn ow ie 32 32 12 [fk,fl] Oi ec)))&&((((a5 gy pn ow ie 32 33 12 [fh,fk,fl] Ok el)&&(a5 ov 6042159424 43042996736 fr 32 32 9 [] Ol dn))&&(a5 jk uy wr fz 32 32 9 [] Om dn))&&(a5 kt xw ty fo 32 33 10 [] On eo)))&&((((a5 kt xw ty fo 32 33 10 [fh] Oo eg)&&(a5 jg wx wk fz 32 32 9 [] Oq eg))&&(a5 ft ij ib fo 32 32 10 [] Os eg))&&(a5 ft ij ib fo 32 34 10 [4032] Ot eu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 ft ij ib fo 32 34 10 [4032,fm] Ou el)&&(a5 ft ij ib fo 32 34 10 [4032,fm,fs] Ov ea))&&(a5 ft ij ib fo 32 33 10 [4032,fu,fm,fs] Ow dw))&&(a5 ft ij ib fo 32 33 10 [fj] Oy eo))&&((((a5 ft ij ib fo 32 33 10 [4032,fj] Oz ec)&&(a5 ft ij ib fo 32 34 10 [4032,fs,fj] Pa ep))&&(a5 ft ij ib fo 32 34 10 [4032,fm,fs,fj] Pb dy))&&(a5 ft ij ib fo 32 34 10 [4032,fu,fm,fs,fj] Pc ed)))&&((((a5 ft ij ib fo gf 0x249218a0 10 [4032,fj,fh] Pf ds)&&(a5 ft ij ib fo 32 32 10 [fp,fj,fh] Pg du))&&(a5 ft ij ib fo 32 33 10 [fs,fp,fj,fh] Ph dp))&&(a5 ft ij ib fo 32 33 10 [fm,fs,fp,fj,fh] Pi dr)))&&((((a5 ft ij ib fo 32 32 10 [fu,fm,fs,fp,fj,fh] Pj dm)&&(a5 ft ij ib fo gw 0x8a28e3 10 [fw,fu,fm,fs,fp,fj,fh] Pk dn))&&(a5 ft ij ib fo 32 33 10 [4032,fw,fu,fm,fs,fp,fj,fh] Pl dv))&&(a5 jk uy wr fz gf 0x23863920 9 [] Po ep)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o9:(((((((a5 jk uy wr fz gw 0x8e3920 9 [fh] Pp dp)&&(a5 gi lw lz fo 2080 2080 10 [] Pq dp))&&(a5 nm xu yc sg 2080 2144 8 [] Pr dy))&&(a5 nm xu yc sg 2080 2144 8 [fh] Ps dr))&&((((a5 gi lw lz fo gf 0x22823961 10 [fm] Ib dy)&&(a5 gi lw lz fo gw 0x823961 10 [fm,fh] Ic dr))&&(a5 gi lw lz fo 2080 2081 10 [fu,fm] Pt dn))&&(a5 gi lw lz fo 32 32 10 [4032,fu,fm] Pu eb)))&&((((a5 gi lw lz fo 32 32 10 [4032,fu,fm,fl] Pv dv)&&(a5 gi lw lz fo 32 32 10 [4032,fu,fm,fk,fl] Px ed))&&(a5 gi lw lz fo 32 32 10 [4032,fu,fm,fh,fk,fl] Pz dm))&&(a5 gi lw lz fo 32 33 10 [4032,fw,fu,fm,fh,fk,fl] Qa ds)))&&((((a5 gi lw lz fo 32 32 10 [4032,fw,fu,fm,fp,fh,fk,fl] Qb dq)&&(a5 vj pg 62310810146 ga 32 32 10 [] Qf dl))&&(a5 gu po ox ig iy 0x208e59669a0 11 [] Qg dt))&&(a5 gu po ox ig 2080 2210 11 [fh] Qh dq)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v8:(((((a5 ia sn rp nh gw 0x924822 9 [] Fh ef)&&(a5 ia sn rp nh gf 0x22924862 9 [fj] Fi em))&&((a5 ia sn rp nh gf 0x21924862 9 [fj,fk] Fj eh)&&((a5 mf wz vr gg 2080 2082 8 [] Fl dn)&&(a5 vw 4294976924 27917402626 fz gm 0x238a3 8 [] Fm dn))))&&((a5 nd xt ya ga gw 0x8618e0 10 [] Fn ds)&&((a5 gu po ox ig 2080 2081 11 [fj,fh] Fo ds)&&(a5 nd xt ya ga 32 32 10 [] Fp dq))))&&((a5 gu po ox ig 2080 2082 11 [fp,fj,fh] Fq eb)&&((a5 gz pu oz gg 32 32 8 [] Fr dl)&&(a5 gz pu oz gg 32 33 8 [63] Fs dm))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p0:(((((((a5 gz pu oz gg 0 0 8 [63,fw,fs] Fu dt)&&(a5 gz pu oz gg 32 33 8 [63,fw,fs,fh] Fv dp))&&(a5 io sk ra kd 2080 2081 10 [] Fx dq))&&(a5 io sk ra kd 32 33 10 [fj] Fy eh))&&((((a5 vl 5100281876 53787967522 gg gm 0x21922 9 [] Fz dz)&&(a5 io sk ra kd 32 32 10 [fj,fh] Ga dz))&&(a5 io sk ra kd 32 34 10 [fj,fh,fq] Gb ei))&&(a5 gu po ox ig ii 0x8258a28e0 11 [fp,fj,fh,fl] Gd dl)))&&((((a5 gu po ox ig gf 0x258a28e0 11 [63,fp,fj,fh,fl] Ge a3)&&(a5 gb mm mq fz 32 32 9 [] Gf dm))&&(a5 gb mm mq fz 32 32 9 [] Gg dn))&&(a5 gb mm mq fz ii wm 9 [] Gh eh)))&&((((a5 gb mm mq fz ii wm 9 [fh] Gi ei)&&(a5 gb mm mq fz ii wn 9 [fh,fl] Gj ef))&&(a5 gb mm mq fz ii wn 9 [fj,fh,fl] Gk em))&&(a5 gb mm mq fz gf 0x248a48e2 9 [fj,fh,fk,fl] Gl dl)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 it sl rh fr 2080 2212 9 [] Gn ev)&&(a5 it sl rh fr 32 32 9 [fh,fq] Gp eg))&&(a5 it sl rh fr 32 33 9 [fj,fh,fq] Gq ez))&&(a5 gb mm mq fz gm 0x208a2 9 [] Gt dq))&&((((a5 iq ti ua ga lq 0x26966923921861862 11 [] Gu eu)&&(a5 iq ti ua ga pe 0x9a58e6924921861862 11 [fm] Gv ef))&&(a5 iq ti ua ga pe 0x9a58a6924921861862 11 [63,fm] Gw eg))&&(a5 iq ti ua ga lq 0x238a6924921861862 11 [63,4032,fm] Gx dw)))&&((((a5 vz 5641614805 19446448130 ub 32 32 12 [] Hb dm)&&(a5 jh tr uh fr 32 32 9 [] Hf ei))&&(a5 jh tr uh fr 32 33 9 [fl] Hg em))&&(a5 jh tr uh fr 32 33 9 [fk,fl] Hh eh)))&&((((a5 jh tr uh fr 32 33 9 [fh,fk,fl] Hi ej)&&(a5 jx xz ye fr 2080 2147 8 [] Hk ej))&&(a5 jx xz ye fr 32 35 8 [fp] Hl dl))&&(a5 jr vd ve fr 32 32 9 [] Hm eh)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma y3:(((((a5 jr vd ve fr 32 33 9 [fh] Hn ef)&&(a5 jr vd ve fr gm 0x22861 9 [fj,fh] Ho ej))&&((a5 xx 136589773 119063042 ga iy 0x209258628a3 10 [] Hq dl)&&(a5 vh 5240786204 60206088736 fy 2080 2080 9 [] Hr a3)))&&((a5 gq ol nr gv 2080 2081 11 [fl] Ht en)&&(a5 gq ol nr gv 2080 2146 11 [fq,fl] Hu dv)))&&((a5 gq ol nr gv 2080 2146 11 [fk,fq,fl] Hv dt)&&((a5 gq ol nr gv 2080 2082 11 [fh,fk,fq,fl] Hw ds)&&(a5 gq ol nr gv iy 0x249658a28a0 11 [63,fp,fh,fk,fq,fl] Hy a3))))=true:=by decide +kernel
lemma s0:V rk dq 4:=e4 (N (E (E j4))) a4 (E (E p4))
lemma s1:V yk dl 4:=Z (N (E (E (E a9)))) s0
lemma i3:V 11182080 dq 4:=Z (O (E (E (E a9)))) s1
lemma w5:V ja dm 4:=Z (N (F (E (E a9)))) i3
lemma q18:V oa dn 4:=Z (O (F (E (E a9)))) w5
lemma N1:V oa dp 4:=Z (N (G (E (E a9)))) q18
lemma N2:V pl dp 4:=e4 (O (E (E j4))) a4 (F (E p4))
lemma Ur:V wg du 4:=Z (O (G (E (E a9)))) N2
lemma Cv:V rl du 6:=e4 (N (F (E j4))) a4 (G (E p4))
lemma Ub:V ot ds 6:=Z (N (H (E (E a9)))) Cv
lemma V3:V la en 6:=Z (O (H (E (E a9)))) Ub
lemma t1:V 715 dl 4:=Z (N (E (F (E a9)))) Ur
lemma V9:V rf ds 4:=Z (O (E (F (E a9)))) t1
lemma q12:V 150995529 ds 4:=Z (N (F (F (E a9)))) V9
lemma Ca:V vc en 4:=Z (O (F (F (E a9)))) q12
set_option maxHeartbeats 0 in
lemma qh:a5 s9 1342189585 19377750018 iv 2080 2273 8 [] Tk dz=true:=by decide +kernel
lemma Uc:V s9 dz 8:=e4 (O (F (E j4))) (I (a7 (N (G (F (E a9)))) V3) (I (a7 (N (G (F (E a9)))) Ca) a4)) qh
lemma V4:V yi dz 8:=Z (O (G (F (E a9)))) Uc
lemma qk:V 29444015808 ex 8:=Z (N (H (F (E a9)))) V4
lemma Ud:V wh dr 4:=Z (O (H (F (E a9)))) N1
lemma ql:V wf dy 7:=e4 (N (G (E j4))) (I (a7 (N (E (G (E a9)))) Ud) a4) (H (E p4))
lemma B7:V iu dy 7:=Z (O (E (G (E a9)))) ql
lemma V5:V iu ed 7:=Z (N (F (G (E a9)))) B7
lemma qm:U ip ed 8 []:=b8 (b5 (N (E (E b4))) (E (E (E f0)))) a4 (E (F p4))
lemma qn:U ip es 8 [fh]:=b8 (b5 (N (E (E b4))) (F (E (E f0)))) a4 (F (F p4))
lemma Ue:V s8 dq 6:=e4 (O (G (E j4))) (I s0 a4) (G (F p4))
lemma Uf:V kv dq 6:=Z (O (F (G (E a9)))) Ue
lemma M4:V je dm 6:=Z (N (G (G (E a9)))) Uf
lemma qo:V 39268122624 du 4:=Z (O (G (G (E a9)))) i3
lemma q1:V ju dl 6:=Z (N (H (G (E a9)))) Ue
lemma V6:V km dm 6:=Z (O (H (G (E a9)))) q1
lemma V7:V jd er 7:=e4 (N (H (E j4))) (I (a7 (N (E (H (E a9)))) N1) a4) (H (F p4))
lemma V8:V je dw 7:=Z (O (E (H (E a9)))) V7
lemma D2:V jc dq 6:=Z (N (F (H (E a9)))) Uf
lemma qp:U ip dw 8 [fh,fl]:=b8 (b5 (N (E (E b4))) (G (E (E f0)))) (I V8 (I (a7 (O (F (H (E a9)))) D2) a4)) (E (G p4))
lemma K4:d0 nx 5:=w6 (O (H (E j4))) a4 (F (G p4))
lemma B1:d0 kc 5:=d6 (Z (N (G (H (E a9)))) (c6 K4))
lemma F6:d0 ju 5:=d6 (Z (O (G (H (E a9)))) (c6 B1))
lemma K5:d0 km 5:=d6 (Z (N (H (H (E a9)))) (c6 F6))
lemma w9:d0 kv 5:=d6 (Z (O (H (H (E a9)))) (c6 K5))
lemma t0:d0 jc 5:=d6 (Z (N (E (E (F a9)))) (c6 w9))
set_option maxHeartbeats 0 in
lemma qi:a5 ip uz vf gl 2080 2209 8 [fj,fh,fl] Tr dm=true:=by decide +kernel
lemma qq:U ip dm 8 [fj,fh,fl]:=b8 (b5 (N (E (E b4))) (H (E (E f0)))) (I M4 (I (a8 4091 t0) a4)) qi
lemma qr:U ip dm 8 [fh,fl]:=c4 fj (O (E (E (F a9)))) qp (c0 (N (F (E (F a9)))) qq)
lemma qs:U ip dm 8 [fh]:=c4 fl (O (F (E (F a9)))) qn (c0 (N (G (E (F a9)))) qr)
lemma qt:U ip dm 8 []:=c4 fh (O (G (E (F a9)))) qm (c0 (N (H (E (F a9)))) qs)
lemma Ug:V ip dm 8:=i6 qt
lemma Cw:V gr dq 8:=Z (O (H (E (F a9)))) Ug
lemma Cx:V jo dv 8:=Z (N (E (F (F a9)))) Cw
lemma Cy:V kk dp 8:=Z (O (E (F (F a9)))) Cx
lemma M5:V pb dp 8:=Z (N (F (F (F a9)))) Cy
lemma qu:V 486659904 ex 8:=Z (O (F (F (F a9)))) V4
lemma qv:U gj ex 11 []:=b8 (b5 (O (E (E b4))) (E (F (E f0)))) (I qk (I (a7 (N (G (F (F a9)))) M5) (I qu a4))) (G (G p4))
lemma qw:V ji er 7:=Z (O (G (F (F a9)))) V7
lemma M6:V uo dm 4:=Z (N (H (F (F a9)))) s1
lemma Uh:V kv dw 7:=Z (O (H (F (F a9)))) V8
lemma qx:U gr dw 8 []:=b8 (b5 (N (F (E b4))) (F (F (E f0)))) (I Uh (I (a7 (N (E (G (F a9)))) w5) (I (a7 (N (E (G (F a9)))) M6) a4))) (H (G p4))
set_option maxHeartbeats 0 in
lemma qj:a5 gr xd rq gl gm 0x228e3 8 [fj] Tu dm=true:=by decide +kernel
lemma qy:U gr dm 8 [fj]:=b8 (b5 (N (F (E b4))) (G (F (E f0)))) (I w5 (I M6 (I (a8 4091 w9) a4))) qj
lemma qz:U gr dm 8 []:=c4 fj (O (E (E (F a9)))) qx (c0 (O (E (G (F a9)))) qy)
lemma D4:V gr dm 8:=i6 qz
lemma Ui:V nv eb 8:=Z (N (F (G (F a9)))) D4
lemma Uj:V kk dv 8:=Z (O (F (G (F a9)))) Ui
lemma M7:V jo dp 8:=Z (N (G (G (F a9)))) D4
lemma W4:V jd dp 6:=Z (O (G (G (F a9)))) q1
lemma Qk:V lj dp 6:=Z (N (H (G (F a9)))) W4
lemma q10:U gj er 11 [fq]:=b8 (b5 (O (E (E b4))) (H (F (E f0)))) (I qw (I (a7 (O (H (G (F a9)))) Uj) (I (a7 (N (E (H (E a9)))) M7) (I (a7 (N (E (H (E a9)))) Qk) a4)))) (E (H p4))
lemma Uk:V jj ep 7:=Z (N (E (H (F a9)))) B7
lemma q11:V xm ds 4:=e4 (N (E (F j4))) a4 (F (H p4))
lemma Ul:V xn ds 4:=Z (O (E (H (F a9)))) q11
lemma x4:V ue dl 4:=Z (N (F (H (F a9)))) Ul
lemma Rf:V xr eb 4:=Z (O (F (H (F a9)))) Ul
lemma D0:V oo dm 4:=Z (N (G (H (F a9)))) Rf
lemma W0:V kn ee 7:=e4 (O (E (F j4))) (I (a7 (O (G (H (F a9)))) D0) a4) (G (H p4))
lemma W1:V rg dy 7:=Z (N (H (H (F a9)))) W0
lemma M8:V px ea 7:=Z (O (H (H (F a9)))) W1
lemma q13:V 7989120 ea 8:=e4 (N (F (F j4))) (I M8 a4) (H (H p4))
lemma q14:V 32715573120 ep 8:=Z (N (E (E (G a9)))) q13
lemma q15:V vx ea 8:=e4 (O (F (F j4))) (I M8 a4) (E (E p5))
lemma q16:V 30534649600 ep 8:=Z (O (E (E (G a9)))) q15
lemma W2:V jw ds 6:=Z (N (F (E (G a9)))) Ub
lemma W3:V lu dq 6:=Z (O (F (E (G a9)))) W2
lemma Cz:V kq dq 6:=Z (N (G (E (G a9)))) W3
lemma q2:V kq dl 6:=Z (O (G (E (G a9)))) Cz
lemma q17:U gj ep 11 [fk,fq]:=b8 (b5 (O (E (E b4))) (E (G (E f0)))) (I Uk (I q14 (I q16 (I (a7 (N (H (E (G a9)))) M5) a4)))) (F (E p5))
lemma D5:V iu ea 7:=Z (O (H (E (G a9)))) B7
lemma Um:V jj eu 7:=Z (N (E (F (G a9)))) D5
lemma M9:V kg dq 6:=Z (O (E (F (G a9)))) W2
lemma Qi:V kg eu 7:=Z (N (F (F (G a9)))) M8
lemma kV:U gj eu 11 [fh,fk,fq]:=b8 (b5 (O (E (E b4))) (F (G (E f0)))) (I Um (I (a7 (O (F (F (G a9)))) M5) (I Qi (I (a7 (O (F (F (G a9)))) W4) (I (a7 (O (F (F (G a9)))) N2) a4))))) (G (E p5))
lemma B0:V uj dl 4:=e4 (N (G (F j4))) a4 (H (E p5))
lemma kW:V 419532800 ds 4:=Z (N (G (F (G a9)))) B0
lemma kX:V 44711283264 et 7:=Z (O (G (F (G a9)))) W1
lemma kY:V 688036416 et 7:=Z (N (H (F (G a9)))) W1
lemma Qj:V kc dp 6:=Z (O (H (F (G a9)))) q1
lemma kZ:V nt et 10:=e4 (O (G (F j4))) (I kX (I kY (I (a7 (N (E (G (G a9)))) Qj) (I (a7 (O (E (G (G a9)))) V9) (I (a8 4015 K4) a4))))) (E (F p5))
lemma lA:V ny et 10:=Z (N (F (G (G a9)))) kZ
lemma lB:U gj et 11 [fj,fh,fk,fq]:=b8 (b5 (O (E (E b4))) (G (G (E f0)))) (I lA a4) (F (F p5))
lemma R7:V kg dp 6:=Z (O (F (G (G a9)))) q2
lemma lC:V 20719939584 dp 6:=Z (N (G (G (G a9)))) q1
lemma Ql:V jw dp 6:=Z (O (G (G (G a9)))) R7
lemma y7:d0 li 5:=d6 (Z (N (H (G (G a9)))) (c6 B1))
lemma iY:a5 ny 1476408512 27967717888 fz gw 0x8e28a2 9 [] Iu dp=true:=by decide +kernel
lemma Qm:V ny dp 9:=e4 (N (H (F j4))) (I lC (I R7 (I Ql (I (a8 4079 y7) a4)))) iY
lemma lD:V 31625172800 dp 9:=Z (O (H (G (G a9)))) Qm
lemma o3:d0 ji 5:=d6 (Z (N (E (H (G a9)))) (c6 B1))
set_option maxHeartbeats 0 in
lemma iZ:a5 gj pp pa fo ic 0x258618a48a29a4 11 [fp,fj,fh,fk,fq] Iv dp=true:=by decide +kernel
lemma lE:U gj dp 11 [fp,fj,fh,fk,fq]:=b8 (b5 (O (E (E b4))) (H (G (E f0)))) (I R7 (I N2 (I M5 (I M7 (I Qk (I Cy (I Qm (I lD (I (a8 4079 o3) a4))))))))) iZ
lemma lF:U gj dp 11 [fj,fh,fk,fq]:=c4 fp (O (E (H (G a9)))) lB (c0 (N (F (H (G a9)))) lE)
lemma lG:U gj dp 11 [fh,fk,fq]:=c4 fj (O (F (H (G a9)))) kV (c0 (N (G (H (G a9)))) lF)
lemma lH:U gj dp 11 [fk,fq]:=c4 fh (O (G (H (G a9)))) q17 (c0 (N (H (H (G a9)))) lG)
lemma lI:U gj dp 11 [fq]:=c4 fk (O (H (H (G a9)))) q10 (c0 (N (E (E (H a9)))) lH)
lemma lJ:U gj dp 11 []:=c4 fq (O (E (E (H a9)))) qv (c0 (N (F (E (H a9)))) lI)
lemma R8:V gj dp 11:=i6 lJ
lemma Ay:V ft dv 11:=Z (O (F (E (H a9)))) R8
lemma lK:U ft fd 11 []:=u8 [] (a7 (N (G (E (H a9)))) Ay)
lemma C6:V ku dr 6:=Z (O (G (E (H a9)))) W4
lemma lL:V oi dy 7:=e4 (O (H (F j4))) a4 (G (F p5))
lemma lM:V ob ea 7:=Z (N (H (E (H a9)))) lL
lemma B2:d0 mh 5:=d6 (Z (O (H (E (H a9)))) (c6 w9))
lemma y4:d0 jd 5:=d6 (Z (N (E (F (H a9)))) (c6 B2))
lemma y5:d0 ku 5:=d6 (Z (O (E (F (H a9)))) (c6 y4))
lemma Az:d0 ri 5:=w6 (N (E (G j4))) a4 (H (F p5))
lemma F7:d0 kq 5:=d6 (Z (N (F (F (H a9)))) (c6 Az))
lemma K6:d0 ng 5:=d6 (Z (O (F (F (H a9)))) (c6 F7))
lemma F8:d0 js 5:=d6 (Z (N (G (F (H a9)))) (c6 K6))
lemma x0:d0 jn 5:=d6 (Z (O (G (F (H a9)))) (c6 F8))
lemma Qn:d0 xo 5:=d6 (Z (N (H (F (H a9)))) (c6 F8))
lemma lN:d0 vq 4:=w6 (O (E (G j4))) a4 (E (G p5))
lemma R9:d0 yj 4:=d6 (Z (O (H (F (H a9)))) (c6 lN))
lemma S0:d0 te 6:=w6 (N (F (G j4))) (I R9 a4) (F (G p5))
lemma S1:d0 tn 6:=d6 (Z (N (E (G (H a9)))) (c6 S0))
lemma Ba:d0 oi 6:=d6 (Z (O (E (G (H a9)))) (c6 S1))
lemma u9:d0 jm 6:=d6 (Z (N (F (G (H a9)))) (c6 Ba))
lemma lO:d0 vt 6:=w6 (O (F (G j4))) (I K4 a4) (G (G p5))
lemma lP:d0 ts 6:=d6 (Z (O (F (G (H a9)))) (c6 lO))
lemma lQ:d0 178923 6:=d6 (Z (N (G (G (H a9)))) (c6 lP))
lemma Bb:d0 uw 6:=d6 (Z (O (G (G (H a9)))) (c6 lQ))
lemma Bc:d0 yh 6:=d6 (Z (N (H (G (H a9)))) (c6 Bb))
lemma S2:d0 pd 5:=d6 (Z (O (H (G (H a9)))) (c6 F6))
lemma lR:V wd du 7:=e4 (N (G (G j4))) (I Cv a4) (H (G p5))
lemma lS:V 56707203124 dt 7:=Z (N (E (H (H a9)))) lR
lemma C7:V jm dm 7:=Z (O (E (H (H a9)))) lS
lemma v9:V kh dm 6:=Z (N (F (H (H a9)))) R7
lemma lT:U il dm 8 []:=b8 (b5 (O (F (E b4))) (E (H (E f0)))) (I (a8 4091 y5) (I (a8 4091 y4) (I (a8 4091 o3) (I (a8 4091 F8) (I (a8 4091 x0) (I C7 (I v9 a4))))))) (E (H p5))
lemma y6:V lg dm 4:=Z (O (F (H (H a9)))) t1
lemma F9:V oc dr 4:=Z (N (G (H (H a9)))) y6
lemma C8:V sp dr 4:=Z (O (G (H (H a9)))) F9
lemma G0:V tw dr 4:=Z (N (H (H (H a9)))) t1
lemma lU:U il dr 8 [fw]:=b8 (b5 (O (F (E b4))) (F (H (E f0)))) (I C6 (I (a8 4087 y4) (I (a8 4087 o3) (I (a8 4087 F8) (I (a8 4087 x0) (I (a8 4087 u9) (I C8 (I G0 a4)))))))) (F (H p5))
lemma S3:V js dn 6:=Z (O (H (H (H a9)))) v9
lemma Bd:V ux dn 6:=Z (N (E (E (E a6)))) v9
lemma S4:V jn dn 6:=Z (O (E (E (E a6)))) Bd
lemma lV:U il dn 8 [fw,fu]:=b8 (b5 (O (F (E b4))) (G (H (E f0)))) (I (a8 4093 y5) (I (a8 4093 y4) (I (a8 4093 o3) (I S3 (I S4 (I (a8 4093 u9) a4)))))) (G (H p5))
lemma lW:U il dp 8 [4032,fw,fu]:=b8 (b5 (O (F (E b4))) (H (H (E f0)))) (I (a8 4079 y5) (I W4 (I (a8 4079 F8) (I (a8 4079 x0) (I (a8 4079 u9) (I (a8 4079 o3) a4)))))) (H (H p5))
lemma lX:U il a3 8 [4032,fw,fu,fm]:=b8 (b5 (O (F (E b4))) (E (E (F f0)))) (I (c6 y5) (I (c6 y4) (I (c6 o3) (I (c6 F8) (I (c6 x0) (I (c6 u9) a4)))))) (N (E r4))
lemma lY:U il a3 8 [4032,fw,fu]:=c4 fm (N (F (E (E a6)))) lW (c0 (O (F (E (E a6)))) lX)
lemma lZ:U il a3 8 [fw,fu]:=c4 4032 (N (G (E (E a6)))) lV (c0 (O (G (E (E a6)))) lY)
lemma mA:U il a3 8 [fw]:=c4 fu (N (H (E (E a6)))) lU (c0 (O (H (E (E a6)))) lZ)
lemma mB:U il a3 8 []:=c4 fw (N (E (F (E a6)))) lT (c0 (O (E (F (E a6)))) mA)
lemma G1:d0 il 8:=d6 (i6 mB)
lemma B3:d0 jg 8:=d6 (Z (N (F (F (E a6)))) (c6 G1))
lemma Be:V td dr 4:=Z (O (F (F (E a6)))) B0
lemma S5:V wp dr 4:=Z (N (G (F (E a6)))) N1
lemma Qo:V mv dr 6:=Z (O (G (F (E a6)))) q1
lemma S6:V lh dr 6:=Z (N (H (F (E a6)))) Qo
set_option maxHeartbeats 0 in
lemma jA:a5 ft ij ib fo ic 0x249a49a69a2923 11 [fk] Ji dy=true:=by decide +kernel
lemma mC:U ft dy 11 [fk]:=b8 (b5 (N (G (E b4))) (F (E (F f0)))) (I B7 (I (a7 (N (E (G (E a9)))) C6) (I (a8 3831 B3) (I (a7 (N (E (G (E a9)))) Be) (I (a7 (N (E (G (E a9)))) C8) (I (a7 (N (E (G (E a9)))) S5) (I (a7 (N (E (G (E a9)))) S6) (I (a7 (N (E (G (E a9)))) F9) (I (a8 3831 u9) a4))))))))) jA
lemma G2:V lg dr 4:=Z (O (H (F (E a6)))) y6
lemma S7:V ja dr 4:=Z (N (E (G (E a6)))) w5
lemma Qp:V wl dr 4:=Z (O (E (G (E a6)))) S7
set_option maxHeartbeats 0 in
lemma jB:a5 ft ij ib fo iy 0x249a68e6923 11 [fh,fk] Jj ea=true:=by decide +kernel
lemma mD:U ft ea 11 [fh,fk]:=b8 (b5 (N (G (E b4))) (G (E (F f0)))) (I D5 (I (a7 (N (F (G (E a6)))) C6) (I (a7 (N (F (G (E a6)))) G2) (I lM (I (a7 (N (F (G (E a6)))) G0) (I (a7 (N (F (G (E a6)))) Qp) (I (a7 (N (F (G (E a6)))) S6) a4))))))) jB
lemma Qq:V ta dx 8:=e4 (O (G (G j4))) (I (a7 (O (F (G (E a6)))) F9) (I (a7 (O (F (G (E a6)))) G2) a4)) (N (O (E r4)))
lemma mE:V lx ew 8:=Z (N (G (G (E a6)))) Qq
lemma Qr:V so dx 8:=e4 (N (H (G j4))) (I (a7 (O (F (G (E a6)))) C8) (I (a7 (O (F (G (E a6)))) G2) (I (a7 (O (F (G (E a6)))) G0) a4))) (O (O (E r4)))
lemma mF:V 620910949 ew 8:=Z (O (G (G (E a6)))) Qr
lemma mG:V 587348195 ew 8:=Z (N (H (G (E a6)))) Qr
set_option maxHeartbeats 0 in
lemma jC:a5 va 536885701 117588002 fr gm 0x21861 10 [] Jm ew=true:=by decide +kernel
lemma Qs:V va ew 10:=e4 (O (H (G j4))) (I mE (I mF (I mG a4))) jC
lemma mH:V rm dx 10:=Z (O (H (G (E a6)))) Qs
lemma mI:U ft dx 11 [fj,fh,fk]:=b8 (b5 (N (G (E b4))) (H (E (F f0)))) (I mH a4) (E (F r4))
lemma S8:V jz dr 8:=Z (N (E (H (E a6)))) M7
lemma mJ:V px dr 6:=Z (O (E (H (E a6)))) q2
set_option maxHeartbeats 0 in
lemma jD:a5 gp wy vy fr gm 0x248a0 9 [] Jo dr=true:=by decide +kernel
lemma mK:V gp dr 9:=e4 (b5 (O (G (E b4))) (E (F (F f0)))) (I S8 (I mJ (I Ud a4))) jD
lemma mL:V fx dv 9:=Z (N (F (H (E a6)))) mK
lemma mM:U fx fd 9 []:=u8 [] (a7 (N (G (E (H a9)))) mL)
lemma mN:U fx dy 9 [fk]:=b8 (b5 (N (H (E b4))) (F (F (F f0)))) (I B7 a4) (F (F r4))
lemma mO:U fx ea 9 [fh,fk]:=b8 (b5 (N (H (E b4))) (G (F (F f0)))) (I D5 a4) (G (F r4))
lemma Bf:V s4 dx 8:=Z (O (F (H (E a6)))) Qq
lemma mP:V 23628178816 ev 8:=Z (N (G (H (E a6)))) Bf
lemma mQ:U gp ev 9 []:=b8 (b5 (O (G (E b4))) (H (F (F f0)))) (I mP a4) (H (F r4))
lemma mR:V fx dp 9:=e4 (b5 (N (H (E b4))) (E (G (F f0)))) (I Cy a4) (N (G r4))
lemma mS:V gp dv 9:=Z (O (G (H (E a6)))) mR
lemma mT:U gp ez 9 [fq]:=u8 [fq] (a7 (N (H (H (E a6)))) mS)
lemma S9:V jj ee 7:=Z (O (H (H (E a6)))) D5
lemma Qt:V jj ed 7:=Z (N (E (E (F a6)))) S9
lemma mU:U fx ed 9 []:=b8 (b5 (N (H (E b4))) (F (G (F f0)))) (I Qt a4) (N (O (G r4)))
lemma Qu:V xp dq 4:=Z (O (E (E (F a6)))) kW
lemma Bg:V tm dw 8:=e4 (N (E (H j4))) (I (a7 (O (F (H (E a9)))) Qu) (I (a7 (O (F (H (E a9)))) W3) a4)) (O (O (G r4)))
lemma T0:V rn dw 8:=Z (N (F (E (F a6)))) Bg
lemma mV:U fx dw 9 [fh]:=b8 (b5 (N (H (E b4))) (G (G (F f0)))) (I T0 a4) (E (H r4))
lemma G3:V od dm 4:=Z (O (F (E (F a6)))) w5
lemma Qv:V wv dt 4:=Z (N (G (E (F a6)))) V9
lemma K7:V kp dm 4:=Z (O (G (E (F a6)))) Qv
lemma mW:U fx ee 9 [fj,fh]:=b8 (b5 (N (H (E b4))) (H (G (F f0)))) (I (a7 (O (G (H (F a9)))) v9) (I (a7 (O (G (H (F a9)))) C7) (I (a7 (O (G (H (F a9)))) G3) (I (a7 (O (G (H (F a9)))) w5) (I (a7 (O (G (H (F a9)))) K7) (I (a7 (O (G (H (F a9)))) y6) (I (a8 3579 B1) (I (a8 3579 y7) (I S9 a4))))))))) (F (H r4))
lemma Bh:d0 sx 4:=d6 (Z (N (H (E (F a6)))) (c6 R9))
lemma G4:V gr dl 7:=e4 (b5 (N (F (E b4))) (E (H (F f0)))) (I (a8 4094 w9) a4) (G (H r4))
lemma Qw:V kk ds 7:=Z (O (H (E (F a6)))) G4
lemma mX:V lx dn 7:=e4 (O (E (H j4))) a4 (H (H r4))
lemma mY:U fx ek 9 [fj,fh,fk]:=b8 (b5 (N (H (E b4))) (F (H (F f0)))) (I (a7 (N (E (F (F a6)))) v9) (I (a7 (N (E (F (F a6)))) C7) (I (a7 (N (E (F (F a6)))) G3) (I (a7 (N (E (F (F a6)))) w5) (I (a7 (N (E (F (F a6)))) K7) (I (a7 (N (E (F (F a6)))) y6) (I (a8 4027 B1) (I (a8 4027 y7) (I (a7 (O (E (F (F a6)))) Qw) a4))))))))) (N (E q8))
set_option maxHeartbeats 0 in
lemma jE:a5 fx jt jp fr jq 0x8e3924924862 9 [fp,fj,fh,fk] Ka dm=true:=by decide +kernel
lemma mZ:U fx dm 9 [fp,fj,fh,fk]:=b8 (b5 (N (H (E b4))) (G (H (F f0)))) (I v9 (I C7 (I G3 (I w5 (I K7 (I y6 (I (a8 4091 B1) (I (a8 4091 y7) a4)))))))) jE
lemma nA:U fx dm 9 [fj,fh,fk]:=c4 fp (N (F (F (F a6)))) mY (c0 (O (F (F (F a6)))) mZ)
lemma nB:U fx dm 9 [fj,fh]:=c4 fk (N (G (F (F a6)))) mW (c0 (O (G (F (F a6)))) nA)
lemma nC:U fx dm 9 [fh]:=c4 fj (O (E (E (F a9)))) mV (c0 (N (H (F (F a6)))) nB)
lemma nD:U fx dm 9 []:=c4 fh (O (G (E (F a9)))) mU (c0 (N (H (E (F a9)))) nC)
lemma T1:V fx dm 9:=i6 nD
lemma T2:V fx du 9:=Z (O (H (F (F a6)))) T1
lemma Qx:V iz dq 9:=Z (N (E (G (F a6)))) T2
lemma Bi:V iz dt 9:=Z (O (E (G (F a6)))) Qx
lemma nE:V gp dt 9:=Z (N (F (G (F a6)))) Bi
lemma nF:U gp eo 9 [fk,fq]:=u8 [fk,fq] (a7 (O (F (G (F a6)))) nE)
lemma nG:V gp dq 9:=Z (N (G (G (F a6)))) T1
lemma nH:U gp eg 9 [fh,fk,fq]:=u8 [fh,fk,fq] (a7 (O (G (G (F a6)))) nG)
lemma Qy:V pc dl 7:=Z (N (H (G (F a6)))) G4
lemma Qz:V jo dn 7:=Z (O (H (G (F a6)))) Qy
lemma Bj:V jz dn 7:=Z (N (E (H (F a6)))) Qz
lemma K8:V se dn 4:=Z (O (E (H (F a6)))) N2
set_option maxHeartbeats 0 in
lemma jF:a5 gp wy vy fr 32 33 9 [fj,fh,fk,fq] Kb dn=true:=by decide +kernel
lemma nI:U gp dn 9 [fj,fh,fk,fq]:=b8 (b5 (O (G (E b4))) (H (H (F f0)))) (I Bj a4) jF
lemma nJ:U gp dn 9 [fh,fk,fq]:=c4 fj (N (F (H (F a6)))) nH (c0 (N (G (H (G a9)))) nI)
lemma nK:U gp dn 9 [fk,fq]:=c4 fh (O (F (H (F a6)))) nF (c0 (N (H (H (G a9)))) nJ)
lemma nL:U gp dn 9 [fq]:=c4 fk (N (G (H (F a6)))) mT (c0 (N (E (E (H a9)))) nK)
lemma nM:U gp dn 9 []:=c4 fq (O (G (H (F a6)))) mQ (c0 (N (F (E (H a9)))) nL)
lemma Bk:V gp dn 9:=i6 nM
lemma T3:V fx ds 9:=Z (N (H (H (F a6)))) Bk
lemma nN:U fx dx 9 [fj,fh,fk]:=u8 [fj,fh,fk] (a7 (O (H (H (F a6)))) T3)
set_option maxHeartbeats 0 in
lemma jG:a5 fx jt jp fr gw 0x8a4924 9 [fp,fj,fh,fk] Kc dr=true:=by decide +kernel
lemma nO:U fx dr 9 [fp,fj,fh,fk]:=b8 (b5 (N (H (E b4))) (E (E (G f0)))) (I F9 (I S7 (I G2 (I (a8 4087 u9) a4)))) jG
lemma nP:U fx dr 9 [fj,fh,fk]:=c4 fp (N (E (E (G a6)))) nN (c0 (O (F (F (F a6)))) nO)
lemma nQ:U fx dr 9 [fh,fk]:=c4 fj (O (E (E (G a6)))) mO (c0 (N (F (E (G a6)))) nP)
lemma nR:U fx dr 9 [fk]:=c4 fh (O (F (E (G a6)))) mN (c0 (N (G (E (G a6)))) nQ)
lemma nS:U fx dr 9 []:=c4 fk (O (G (E (G a6)))) mM (c0 (N (H (E (G a6)))) nR)
lemma Ra:V fx dr 9:=i6 nS
lemma Bl:V 2665 dl 4:=Z (O (H (E (G a6)))) t1
lemma Bm:V mg dm 9:=e4 (N (F (H j4))) (I D4 (I K7 (I y6 (I (a8 4091 Bc) a4)))) (N (O (E q8)))
lemma nT:V rm dr 9:=Z (N (E (F (G a6)))) Bm
abbrev iU:=m1 ft ij Ke dr
abbrev iV:=A6 ft ij ib fo ko
abbrev Ax:=u0 fo ko yg 11 [fp,fj,fh,fk] ft iU
abbrev Aw:=Ax.flatMap (fun s=>u5 ft fo ko 10 (true,s))
abbrev An:=Ez ft ij ib fo ko 10
set_option maxHeartbeats 0 in
lemma Zk:(Aw.take 16).all (An)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zl:(Aw.drop 16).all (An)=true:=by decide +kernel
lemma aT:Aw.all (An)=true:=Up Zk Zl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:Ax.all (iV 11)=true:=Dl ft ij ib fo ko 8 Ax (by decide +kernel) aT
lemma nU:U ft dr 11 [fp,fj,fh,fk]:=b8 (b5 (N (G (E b4))) (F (E (G f0)))) (I S8 (I Ra (I nT (I S6 (I C6 (I F9 (I Be (I S7 (I Qp (I C8 (I S5 (I G2 (I G0 (I (a8 4087 u9) a4)))))))))))))) jH
lemma nV:U ft dr 11 [fj,fh,fk]:=c4 fp (N (E (E (G a6)))) mI (c0 (O (F (F (F a6)))) nU)
lemma nW:U ft dr 11 [fh,fk]:=c4 fj (O (E (E (G a6)))) mD (c0 (N (F (E (G a6)))) nV)
lemma nX:U ft dr 11 [fk]:=c4 fh (O (F (E (G a6)))) mC (c0 (N (G (E (G a6)))) nW)
lemma nY:U ft dr 11 []:=c4 fk (O (G (E (G a6)))) lK (c0 (N (H (E (G a6)))) nX)
lemma K9:V ft dr 11:=i6 nY
lemma G5:V kr eb 11:=Z (O (E (F (G a6)))) K9
lemma nZ:U c8 ff 14 ff:=g9 g7 h7 (N (F (F (G a6)))) (a7 (O (F (F (G a6)))) G5)
lemma oA:U c8 (B 2031) 14 (B 2031):=g9 g7 h7 (N (G (F (G a6)))) (a7 (O (G (F (G a6)))) G5)
lemma Rb:V mr dy 8:=e4 (O (F (H j4))) (I (a8 3831 w9) (I (a7 (N (E (G (E a9)))) C6) (I (a7 (N (E (G (E a9)))) S5) a4))) (O (O (E q8)))
lemma T4:V ky ea 8:=Z (N (H (F (G a6)))) Rb
lemma oB:V 869216256 fc 8:=Z (O (H (F (G a6)))) T4
lemma Rc:V pd dr 6:=Z (N (E (G (G a6)))) q1
lemma jI:a5 mf wz vr gg gm 0x228a0 9 [] Kg dr=true:=by decide +kernel
lemma Bn:V mf dr 9:=e4 (N (G (H j4))) (I S8 (I Qo (I Rc a4))) jI
set_option maxHeartbeats 0 in
lemma jJ:a5 oj 673188108 76546592 gl 32 33 8 [] Kh dn=true:=by decide +kernel
lemma Rd:V oj dn 8:=e4 (O (G (H j4))) (I Bd a4) jJ
lemma T5:V kz dv 8:=Z (O (E (G (G a6)))) Rd
lemma T6:V mj dv 8:=Z (N (F (G (G a6)))) T5
lemma T7:V ke dp 8:=Z (O (F (G (G a6)))) T6
lemma Re:V jl dp 8:=Z (N (G (G (G a6)))) T7
lemma oC:V rv dp 6:=Z (O (G (G (G a6)))) Cv
set_option maxHeartbeats 0 in
lemma jK:a5 ix tj um gg gm 0x228a0 9 [] Ki dp=true:=by decide +kernel
lemma oD:V ix dp 9:=e4 (b5 (O (H (E b4))) (G (E (G f0)))) (I Re (I oC (I Ql a4))) jK
lemma oE:V 587345955 dp 6:=Z (N (H (G (G a6)))) q1
lemma L1:d0 lu 5:=d6 (Z (O (H (G (G a6)))) (c6 F7))
lemma Bo:V gh dp 9:=e4 (b5 (N (E (F b4))) (H (E (G f0)))) (I Re (I (a8 4079 K6) (I oE (I (a8 4079 L1) a4)))) (E (F q8))
lemma oF:U gk dp 10 []:=b8 (b5 (O (E (F b4))) (E (F (G f0)))) (I oD (I Bo a4)) (F (F q8))
lemma oG:V np es 8:=Z (N (E (H (G a6)))) T4
lemma oH:U gh es 9 []:=b8 (b5 (N (E (F b4))) (F (F (G f0)))) (I oG a4) (G (F q8))
lemma oI:V mo er 8:=e4 (N (H (H j4))) (I V7 a4) (H (F q8))
lemma oJ:V np dw 8:=Z (O (E (H (G a6)))) oI
lemma oK:U gh dw 9 [fl]:=b8 (b5 (N (E (F b4))) (G (F (G f0)))) (I oJ a4) (E (G q8))
lemma C9:V kn dm 6:=Z (N (F (H (G a6)))) v9
lemma oL:d0 ot 5:=d6 (Z (O (F (H (G a6)))) (c6 Az))
lemma T8:d0 lc 5:=d6 (Z (N (G (H (G a6)))) (c6 oL))
lemma T9:V jl dm 7:=e4 (O (H (H j4))) (I D0 a4) (F (G q8))
lemma Bp:V mu dp 6:=Z (O (G (H (G a6)))) Bd
lemma Rg:V xq dn 4:=Z (N (H (H (G a6)))) K8
set_option maxHeartbeats 0 in
lemma jL:a5 kz 671090889 50332194 gl 2080 2211 8 [] Kp dn=true:=by decide +kernel
lemma Rh:V kz dn 8:=e4 (N (E (E j5))) (I Rg (I (a8 4093 K6) a4)) jL
lemma U0:V mj dn 8:=Z (O (H (H (G a6)))) Rh
lemma G6:V jy dt 8:=Z (N (E (E (H a6)))) U0
lemma Ri:V jl ds 8:=Z (O (E (E (H a6)))) G6
lemma oM:U gh ek 9 [fj,fl]:=b8 (b5 (N (E (F b4))) (H (F (G f0)))) (I (a7 (N (E (F (F a6)))) C9) (I (a7 (N (E (F (F a6)))) D0) (I (a7 (O (E (F (F a6)))) Ri) (I (a8 4027 L1) (I (a8 4027 t0) a4))))) (G (G q8))
lemma oN:U gh ee 9 [fp,fj,fl]:=b8 (b5 (N (E (F b4))) (E (G (G f0)))) (I W0 (I (a7 (O (G (H (F a9)))) D0) (I (a7 (O (G (H (F a9)))) T9) (I (a8 3579 L1) (I (a8 3579 t0) a4))))) (H (G q8))
set_option maxHeartbeats 0 in
lemma jM:a5 gh ml nj fr gf 0x238e1922 9 [fp,fj,fk,fl] Ks dm=true:=by decide +kernel
lemma oO:U gh dm 9 [fp,fj,fk,fl]:=b8 (b5 (N (E (F b4))) (F (G (G f0)))) (I C9 (I D0 (I T9 (I (a8 4091 L1) (I (a8 4091 t0) a4))))) jM
lemma oP:U gh dm 9 [fp,fj,fl]:=c4 fk (N (G (F (F a6)))) oN (c0 (N (F (E (H a6)))) oO)
lemma oQ:U gh dm 9 [fj,fl]:=c4 fp (N (F (F (F a6)))) oM (c0 (O (F (E (H a6)))) oP)
lemma oR:U gh dm 9 [fl]:=c4 fj (O (E (E (F a9)))) oK (c0 (N (G (E (H a6)))) oQ)
lemma oS:U gh dm 9 []:=c4 fl (O (F (E (F a9)))) oH (c0 (O (G (E (H a6)))) oR)
lemma Rj:V gh dm 9:=i6 oS
lemma oT:U jf ee 9 []:=b8 (b5 (N (F (F b4))) (G (G (G f0)))) (I W0 a4) (E (H q8))
lemma oU:V la fa 7:=Z (N (H (E (H a6)))) M8
lemma oV:U jf fa 9 [fk]:=b8 (b5 (N (F (F b4))) (H (G (G f0)))) (I oU a4) (F (H q8))
lemma Bq:V la dm 6:=Z (O (H (E (H a6)))) q2
lemma oW:V uk dx 7:=e4 (O (E (E j5))) (I (a7 (O (F (G (E a6)))) C8) (I (a7 (O (F (G (E a6)))) G0) a4)) (G (H q8))
lemma qF:d0 vk 6:=w6 (N (F (E j5))) (I F7 a4) (H (H q8))
lemma Bx:d0 112347 6:=d6 (Z (N (E (F (H a6)))) (c6 qF))
lemma oX:U jf ek 9 [fk,fq]:=b8 (b5 (N (F (F b4))) (E (H (G f0)))) (I (a7 (N (E (F (F a6)))) Bq) (I (a7 (O (E (F (F a6)))) W2) (I (a8 4027 Bx) a4))) (E (E p6))
lemma Rk:d0 pw 5:=d6 (Z (O (E (F (H a6)))) (c6 F7))
lemma G7:d0 jw 5:=d6 (Z (N (F (F (H a6)))) (c6 Az))
lemma D1:V pw dq 6:=Z (O (F (F (H a6)))) Cz
lemma oY:U jf dw 9 [fp,fk,fq]:=b8 (b5 (N (F (F b4))) (F (H (G f0)))) (I (a7 (N (E (G (F a9)))) Bq) (I (a7 (O (F (H (E a9)))) D1) (I (a8 3963 G7) (I (a7 (O (F (H (E a9)))) M9) (I (a7 (N (E (G (F a9)))) C9) a4))))) (F (E p6))
set_option maxHeartbeats 0 in
lemma jN:a5 jf tv ui gg gm 0x228e2 9 [fp,fj,fk,fq] Ky dm=true:=by decide +kernel
lemma oZ:U jf dm 9 [fp,fj,fk,fq]:=b8 (b5 (N (F (F b4))) (G (H (G f0)))) (I Bq (I (a8 4091 G7) (I C9 a4))) jN
lemma pA:U jf dm 9 [fp,fk,fq]:=c4 fj (O (E (E (F a9)))) oY (c0 (N (G (F (H a6)))) oZ)
lemma pB:U jf dm 9 [fk,fq]:=c4 fp (N (F (F (F a6)))) oX (c0 (O (G (F (H a6)))) pA)
lemma pC:U jf dm 9 [fk]:=c4 fq (N (H (F (H a6)))) oV (c0 (O (H (F (H a6)))) pB)
lemma pD:U jf dm 9 []:=c4 fk (N (G (F (F a6)))) oT (c0 (N (H (E (G a6)))) pC)
lemma Rl:V jf dm 9:=i6 pD
lemma pE:U gk dm 10 [fm]:=b8 (b5 (O (E (F b4))) (H (H (G f0)))) (I Rj (I Rl a4)) (G (E p6))
lemma U1:V 1690 dn 4:=Z (N (E (G (H a6)))) t1
lemma Br:V vk dl 7:=e4 (O (F (E j5))) (I q2 (I t1 a4)) (H (E p6))
set_option maxHeartbeats 0 in
lemma jO:a5 oq xk yf ss gm 0x24920 9 [] Lb dn=true:=by decide +kernel
lemma pF:V oq dn 9:=e4 (N (G (E j5))) (I U0 (I U1 (I K8 a4))) jO
lemma pG:V th dn 9:=Z (O (E (G (H a6)))) pF
lemma pH:U gk dn 10 [fw,fm]:=b8 (b5 (O (E (F b4))) (E (E (H f0)))) (I pG a4) (E (F p6))
lemma Bs:V ju em 7:=Z (N (F (G (H a6)))) V7
lemma pI:U gh em 9 []:=b8 (b5 (N (E (F b4))) (F (E (H f0)))) (I Bs a4) (F (F p6))
lemma Bt:V xe dr 4:=Z (O (F (G (H a6)))) K8
lemma L2:V pk dx 7:=e4 (O (G (E j5))) (I (a7 (O (F (G (E a6)))) Bt) a4) (G (F p6))
lemma pJ:V kx dx 8:=e4 (N (H (E j5))) (I L2 a4) (H (F p6))
lemma pK:V kz ej 8:=Z (N (G (G (H a6)))) pJ
lemma pL:U gh ej 9 [fk]:=b8 (b5 (N (E (F b4))) (G (E (H f0)))) (I pK a4) (E (G p6))
lemma Rm:V np ei 8:=Z (O (G (G (H a6)))) T4
lemma pM:U gh ei 9 [fp,fk]:=b8 (b5 (N (E (F b4))) (H (E (H f0)))) (I Rm a4) (F (G p6))
lemma pN:V nf ef 8:=Z (N (H (G (H a6)))) T4
lemma pO:U gh ef 9 [fp,fk,fl]:=b8 (b5 (N (E (F b4))) (E (F (H f0)))) (I pN a4) (G (G p6))
lemma B4:d0 mr 7:=w6 (O (H (E j5))) (I y5 (I w9 (I F7 a4))) (H (G p6))
lemma Bu:d0 sw 7:=d6 (Z (O (H (G (H a6)))) (c6 B4))
lemma U2:d0 mz 7:=d6 (Z (N (E (H (H a6)))) (c6 Bu))
lemma G8:d0 nf 7:=d6 (Z (O (E (H (H a6)))) (c6 U2))
lemma pP:U gh dl 9 [fp,fj,fk,fl]:=b8 (b5 (N (E (F b4))) (F (F (H f0)))) (I s1 (I t1 (I (a8 4094 t0) (I q1 (I (a8 4094 G8) a4))))) (E (H p6))
lemma pQ:U gh dl 9 [fp,fk,fl]:=c4 fj (N (F (H (H a6)))) pO (c0 (O (F (H (H a6)))) pP)
lemma pR:U gh dl 9 [fp,fk]:=c4 fl (N (G (H (H a6)))) pM (c0 (O (G (H (H a6)))) pQ)
lemma pS:U gh dl 9 [fk]:=c4 fp (N (H (H (H a6)))) pL (c0 (O (H (H (H a6)))) pR)
lemma pT:U gh dl 9 []:=c4 fk (N (E (E (E b7)))) pI (c0 (N (H (E (G a6)))) pS)
lemma Bv:V gh dl 9:=i6 pT
lemma pU:U gx ei 9 []:=b8 (b5 (O (F (F b4))) (G (F (H f0)))) (I Rm a4) (F (H p6))
lemma pV:U gx dz 9 [fl]:=b8 (b5 (O (F (F b4))) (H (F (H f0)))) (I V4 a4) (G (H p6))
lemma pW:U gx em 9 [fq,fl]:=b8 (b5 (O (F (F b4))) (E (G (H f0)))) (I Bs a4) (H (H p6))
lemma L3:V 3640 dl 4:=Z (O (E (E (E b7)))) t1
lemma G9:V 1690 dl 4:=Z (N (F (E (E b7)))) t1
lemma pX:U gx ef 9 [fk,fq,fl]:=b8 (b5 (O (F (F b4))) (F (G (H f0)))) (I (a7 (O (F (E (E b7)))) q1) (I (a7 (O (F (E (E b7)))) L3) (I (a7 (N (G (E (E b7)))) D2) (I (a7 (O (F (E (E b7)))) G9) (I (a7 (N (G (E (E b7)))) D1) a4))))) (E (E p7))
set_option maxHeartbeats 0 in
lemma jP:a5 gx pg ul fr gf 0x23923922 9 [fj,fk,fq,fl] Lp dl=true:=by decide +kernel
lemma pY:U gx dl 9 [fj,fk,fq,fl]:=b8 (b5 (O (F (F b4))) (G (G (H f0)))) (I q1 (I L3 (I (a8 4094 t0) (I G9 (I (a8 4094 Rk) a4))))) jP
lemma pZ:U gx dl 9 [fk,fq,fl]:=c4 fj (N (F (H (H a6)))) pX (c0 (O (G (E (E b7)))) pY)
lemma qA:U gx dl 9 [fq,fl]:=c4 fk (N (E (E (E b7)))) pW (c0 (N (H (E (E b7)))) pZ)
lemma qB:U gx dl 9 [fl]:=c4 fq (O (H (E (E b7)))) pV (c0 (N (E (F (E b7)))) qA)
lemma qC:U gx dl 9 []:=c4 fl (N (G (H (H a6)))) pU (c0 (O (G (E (H a6)))) qB)
lemma U3:V gx dl 9:=i6 qC
lemma qD:U gk dl 10 [4032,fw,fm]:=b8 (b5 (O (E (F b4))) (H (G (H f0)))) (I Bv (I U3 a4)) (F (E p7))
lemma Rn:V gh eb 9:=Z (O (E (F (E b7)))) Bv
lemma qE:U gk eb 10 [63,4032,fw,fm]:=b8 (b5 (O (E (F b4))) (E (H (H f0)))) (I Rn a4) (G (E p7))
lemma Ro:d0 5858710 6:=d6 (Z (N (F (F (E b7)))) (c6 Bc))
set_option maxHeartbeats 0 in
lemma jQ:a5 wo 6301084 1688066 fr 2080 2144 8 [] Lt a3=true:=by decide +kernel
lemma Bw:d0 wo 8:=w6 (N (E (F j5))) (I B4 (I Ro a4)) jQ
lemma qG:d0 gx 8:=d6 (Z (O (F (F (E b7)))) (c6 Bw))
lemma qH:U ix dm 8 []:=b8 (b5 (O (H (E b4))) (F (H (H f0)))) (I (a8 4091 G7) (I T9 a4)) (H (E p7))
lemma qI:U ix dn 8 [fw]:=b8 (b5 (O (H (E b4))) (G (H (H f0)))) (I (a8 4093 G7) (I Rg a4)) (E (F p7))
lemma By:d0 s3 6:=d6 (Z (N (G (F (E b7)))) (c6 Bx))
lemma Bz:d0 vb 6:=d6 (Z (O (G (F (E b7)))) (c6 By))
lemma qJ:U ix dl 8 [4032,fw]:=b8 (b5 (O (H (E b4))) (H (H (H f0)))) (I (a8 4094 Bz) (I L3 (I Bl a4))) (F (F p7))
lemma U4:d0 lv 5:=w6 (O (E (F j5))) a4 (G (F p7))
set_option maxHeartbeats 0 in
lemma jR:a5 ix tj um gg gm 0x218a2 8 [63,4032,fw] Ly a3=true:=by decide +kernel
lemma qK:U ix a3 8 [63,4032,fw]:=b8 (b5 (O (H (E b4))) (E (E (E f1)))) (I (c6 U4) (I (c6 G7) (I (c6 Bz) a4))) jR
lemma qL:U ix a3 8 [4032,fw]:=c4 63 (N (H (F (E b7)))) qJ (c0 (O (H (F (E b7)))) qK)
lemma qM:U ix a3 8 [fw]:=c4 4032 (N (G (E (E a6)))) qI (c0 (N (E (G (E b7)))) qL)
lemma qN:U ix a3 8 []:=c4 fw (N (E (F (E a6)))) qH (c0 (O (E (F (E a6)))) qM)
lemma L4:d0 ix 8:=d6 (i6 qN)
set_option maxHeartbeats 0 in
lemma jS:a5 gk mi ni fy gw 0x961863 10 [63,4032,fw,fm,fl] Lz en=true:=by decide +kernel
lemma qO:U gk en 10 [63,4032,fw,fm,fl]:=b8 (b5 (O (E (F b4))) (F (E (E f1)))) (I V3 (I (a8 3071 qG) (I (a8 3071 L4) (I Ca a4)))) jS
lemma qP:V 44711280681 dp 6:=Z (O (E (G (E b7)))) Bp
lemma qQ:V 40358903808 dp 6:=Z (N (F (G (E b7)))) V6
set_option maxHeartbeats 0 in
lemma jT:a5 ld 6042157069 43042996256 fr gw 0x8a28a2 9 [] Ma dp=true:=by decide +kernel
lemma Rp:V ld dp 9:=e4 (N (F (F j5))) (I Bp (I qP (I qQ (I (a8 4079 Bb) a4)))) jT
lemma H0:V gx dq 9:=Z (O (F (G (E b7)))) Rp
lemma qR:U gk dq 10 [63,4032,fw,fm,fq,fl]:=b8 (b5 (O (E (F b4))) (G (E (E f1)))) (I H0 a4) (H (F p7))
lemma qS:U gk ds 10 [63,4032,fw,fm,fj,fq,fl]:=b8 (b5 (O (E (F b4))) (H (E (E f1)))) (I Ri a4) (E (G p7))
lemma qT:U gk dv 10 [63,4032,fw,fm,fp,fj,fq,fl]:=b8 (b5 (O (E (F b4))) (E (F (E f1)))) (I T5 a4) (F (G p7))
lemma U5:d0 tp 7:=d6 (Z (N (G (G (E b7)))) (c6 B4))
lemma Rq:d0 np 7:=d6 (Z (O (G (G (E b7)))) (c6 U5))
set_option maxHeartbeats 0 in
lemma jU:a5 gk mi ni fy ii 0x9248628a2 10 [63,4032,fw,fm,fp,fj,fk,fq,fl] Me a3=true:=by decide +kernel
lemma qU:U gk a3 10 [63,4032,fw,fm,fp,fj,fk,fq,fl]:=b8 (b5 (O (E (F b4))) (F (F (E f1)))) (I (c6 U2) (I (c6 G8) (I (c6 Rq) (I (c6 L4) (I (c6 G7) (I (c6 K6) a4)))))) jU
lemma qV:U gk a3 10 [63,4032,fw,fm,fp,fj,fq,fl]:=c4 fk (N (H (G (E b7)))) qT (c0 (O (H (G (E b7)))) qU)
lemma qW:U gk a3 10 [63,4032,fw,fm,fj,fq,fl]:=c4 fp (N (E (H (E b7)))) qS (c0 (O (E (H (E b7)))) qV)
lemma qX:U gk a3 10 [63,4032,fw,fm,fq,fl]:=c4 fj (N (F (H (E b7)))) qR (c0 (O (F (H (E b7)))) qW)
lemma qY:U gk a3 10 [63,4032,fw,fm,fl]:=c4 fq (N (G (H (E b7)))) qO (c0 (O (G (H (E b7)))) qX)
lemma qZ:U gk a3 10 [63,4032,fw,fm]:=c4 fl (N (H (H (E b7)))) qE (c0 (O (H (H (E b7)))) qY)
lemma rA:U gk a3 10 [4032,fw,fm]:=c4 63 (N (H (F (E b7)))) qD (c0 (N (E (E (F b7)))) qZ)
lemma rB:U gk a3 10 [fw,fm]:=c4 4032 (N (G (E (E a6)))) pH (c0 (O (E (E (F b7)))) rA)
lemma rC:U gk a3 10 [fm]:=c4 fw (N (E (F (E a6)))) pE (c0 (N (F (E (F b7)))) rB)
lemma rD:U gk a3 10 []:=c4 fm (N (F (E (E a6)))) oF (c0 (O (F (E (F b7)))) rC)
lemma Rr:d0 gk 10:=d6 (i6 rD)
lemma U6:d0 nl 10:=d6 (Z (N (G (E (F b7)))) (c6 Rr))
lemma B5:d0 mb 10:=d6 (Z (O (G (E (F b7)))) (c6 U6))
lemma rE:V jz dv 8:=Z (N (H (E (F b7)))) Cx
lemma rF:U gc dv 10 []:=b8 (b5 (N (G (F b4))) (G (F (E f1)))) (I Cx (I rE a4)) (G (G p7))
lemma Cb:V lf ec 7:=Z (O (H (E (F b7)))) Bs
lemma rG:V vp ec 8:=e4 (O (F (F j5))) (I Cb a4) (H (G p7))
lemma rH:V ky dw 8:=Z (N (E (F (F b7)))) rG
lemma rI:U ir dw 9 []:=b8 (b5 (O (G (F b4))) (H (F (E f1)))) (I rH a4) (E (H p7))
lemma U9:d0 tu 5:=d6 (Z (O (E (F (F b7)))) (c6 K4))
lemma U8:d0 re 5:=d6 (Z (N (F (F (F b7)))) (c6 K4))
set_option maxHeartbeats 0 in
lemma jV:a5 ir sq rb fr gm 0x238e2 9 [fj] Mi es=true:=by decide +kernel
lemma rJ:U ir es 9 [fj]:=b8 (b5 (O (G (F b4))) (E (G (E f1)))) (I (a7 (O (F (F (F b7)))) V6) (I (a8 2043 U9) (I (a8 2043 U8) a4))) jV
lemma U7:V tq ds 6:=Z (N (G (F (F b7)))) W2
lemma rK:U ir ek 9 [fj,fl]:=b8 (b5 (O (G (F b4))) (F (G (E f1)))) (I (a7 (N (E (F (F a6)))) y6) (I (a7 (N (E (F (F a6)))) v9) (I (a7 (O (E (F (F a6)))) U7) (I (a8 4027 U8) (I (a8 4027 U9) a4))))) (F (H p7))
lemma Rs:V kh ee 7:=Z (O (G (F (F b7)))) W0
lemma rL:U ir ee 9 [fp,fj,fl]:=b8 (b5 (O (G (F b4))) (G (G (E f1)))) (I Rs a4) (G (H p7))
lemma jW:a5 ir sq rb fr gf 0x229248e2 9 [fp,fj,fk,fl] Ml dm=true:=by decide +kernel
lemma rM:U ir dm 9 [fp,fj,fk,fl]:=b8 (b5 (O (G (F b4))) (H (G (E f1)))) (I v9 (I (a8 4091 U8) (I y6 (I G3 (I V6 a4))))) jW
lemma rN:U ir dm 9 [fp,fj,fl]:=c4 fk (N (G (F (F a6)))) rL (c0 (N (F (E (H a6)))) rM)
lemma rO:U ir dm 9 [fj,fl]:=c4 fp (N (F (F (F a6)))) rK (c0 (O (F (E (H a6)))) rN)
lemma rP:U ir dm 9 [fj]:=c4 fl (O (F (E (F a9)))) rJ (c0 (N (H (F (F b7)))) rO)
lemma rQ:U ir dm 9 []:=c4 fj (O (E (E (F a9)))) rI (c0 (O (E (G (F a9)))) rP)
lemma rR:V ir dm 9:=i6 rQ
lemma Rt:V vo du 9:=Z (O (H (F (F b7)))) rR
lemma Cc:V nn dq 9:=Z (N (E (G (F b7)))) Rt
lemma rS:V ou dt 9:=Z (O (E (G (F b7)))) Cc
lemma rT:U gc dt 10 [fk]:=b8 (b5 (N (G (F b4))) (E (H (E f1)))) (I rS (I Bi a4)) (H (H p7))
lemma rU:U gc dq 10 [fh,fk]:=b8 (b5 (N (G (F b4))) (F (H (E f1)))) (I Qx (I Cc a4)) (E (E p8))
lemma rV:V km dw 7:=Z (N (F (G (F b7)))) Cb
lemma rW:U gn dw 9 []:=b8 (b5 (N (H (F b4))) (G (H (E f1)))) (I rV a4) (F (E p8))
lemma rX:V rd es 7:=Z (O (F (G (F b7)))) V5
lemma rY:U gn es 9 [fj]:=b8 (b5 (N (H (F b4))) (H (H (E f1)))) (I rX a4) (G (E p8))
lemma rZ:U gn ee 9 [fj,fl]:=b8 (b5 (N (H (F b4))) (E (E (F f1)))) (I S9 a4) (H (E p8))
lemma sA:U gn ed 9 [fj,fk,fl]:=b8 (b5 (N (H (F b4))) (F (E (F f1)))) (I V5 a4) (E (F p8))
set_option maxHeartbeats 0 in
lemma jX:a5 gn pt oy ma gm 0x22924 9 [fj,fh,fk,fl] Ms dm=true:=by decide +kernel
lemma sB:U gn dm 9 [fj,fh,fk,fl]:=b8 (b5 (N (H (F b4))) (G (E (F f1)))) (I G3 (I w5 (I V6 a4))) jX
lemma sC:U gn dm 9 [fj,fk,fl]:=c4 fh (O (G (E (F a9)))) sA (c0 (N (G (G (F b7)))) sB)
lemma sD:U gn dm 9 [fj,fl]:=c4 fk (N (G (F (F a6)))) rZ (c0 (O (G (G (F b7)))) sC)
lemma sE:U gn dm 9 [fj]:=c4 fl (O (F (E (F a9)))) rY (c0 (N (H (F (F b7)))) sD)
lemma sF:U gn dm 9 []:=c4 fj (O (E (E (F a9)))) rW (c0 (O (E (G (F a9)))) sE)
lemma Cd:V gn dm 9:=i6 sF
lemma sG:U gc dm 10 [fj,fh,fk]:=b8 (b5 (N (G (F b4))) (H (E (F f1)))) (I Cd a4) (F (F p8))
lemma sH:U gc dr 10 [fw,fj,fh,fk]:=b8 (b5 (N (G (F b4))) (E (F (F f1)))) (I Bn a4) (G (F p8))
lemma sI:V iz eb 9:=Z (N (H (G (F b7)))) Ra
lemma sJ:U gc eb 10 [fw,fu,fj,fh,fk]:=b8 (b5 (N (G (F b4))) (F (F (F f1)))) (I sI a4) (H (F p8))
lemma Ru:V gn du 9:=Z (O (H (G (F b7)))) Cd
lemma sK:U gc du 10 [fw,fu,fj,fh,fk,fl]:=b8 (b5 (N (G (F b4))) (G (F (F f1)))) (I Ru a4) (E (G p8))
lemma sL:U gc dp 10 [fw,fu,fs,fj,fh,fk,fl]:=b8 (b5 (N (G (F b4))) (H (F (F f1)))) (I M7 a4) (F (G p8))
lemma sM:V iz dn 9:=Z (N (E (H (F b7)))) Bk
lemma sN:U gc dn 10 [fw,fu,fm,fs,fj,fh,fk,fl]:=b8 (b5 (N (G (F b4))) (E (G (F f1)))) (I sM a4) (G (G p8))
lemma V0:d0 lf 5:=d6 (Z (O (E (H (F b7)))) (c6 K5))
lemma sO:d0 47994374912 7:=d6 (Z (N (F (H (F b7)))) (c6 U5))
lemma Ce:d0 tc 4:=d6 (Z (O (F (H (F b7)))) (c6 R9))
lemma Rv:d0 mu 5:=d6 (Z (N (G (H (F b7)))) (c6 T8))
lemma Cf:d0 s2 5:=d6 (Z (O (G (H (F b7)))) (c6 Rv))
lemma Cg:d0 lh 5:=d6 (Z (N (H (H (F b7)))) (c6 B2))
lemma Ch:d0 mv 5:=d6 (Z (O (H (H (F b7)))) (c6 S2))
lemma Ci:V ob du 7:=Z (N (E (E (G b7)))) C7
lemma sP:U fx du 8 []:=b8 (b5 (N (H (E b4))) (F (G (F f1)))) (I Ci a4) (H (G p8))
lemma sQ:U fx dr 8 [fs]:=b8 (b5 (N (H (E b4))) (G (G (F f1)))) (I (a8 4087 u9) (I S7 (I F9 (I G2 a4)))) (E (H p8))
lemma sR:U fx dp 8 [fu,fs]:=b8 (b5 (N (H (E b4))) (H (G (F f1)))) (I Qj (I (a8 4079 y7) a4)) (F (H p8))
lemma sS:U fx dv 8 [fu,fm,fs]:=b8 (b5 (N (H (E b4))) (E (H (F f1)))) (I (a8 3583 B1) a4) (G (H p8))
lemma sT:U fx dm 8 [fu,fm,fs,fk]:=b8 (b5 (N (H (E b4))) (F (H (F f1)))) (I C7 a4) (H (H p8))
lemma Rw:d0 wu 4:=d6 (Z (O (E (E (G b7)))) (c6 Bh))
lemma sU:U fx a3 8 [fw,fu,fm,fs,fk]:=b8 (b5 (N (H (E b4))) (G (H (F f1)))) (I (c6 B1) (I (c6 y7) (I (c6 Rw) a4))) (N (E w4))
lemma sV:U fx a3 8 [fu,fm,fs,fk]:=c4 fw (N (E (F (E a6)))) sT (c0 (N (F (E (G b7)))) sU)
lemma sW:U fx a3 8 [fu,fm,fs]:=c4 fk (N (H (G (E b7)))) sS (c0 (O (F (E (G b7)))) sV)
lemma sX:U fx a3 8 [fu,fs]:=c4 fm (N (F (E (E a6)))) sR (c0 (N (G (E (G b7)))) sW)
lemma sY:U fx a3 8 [fs]:=c4 fu (N (H (E (E a6)))) sQ (c0 (O (G (E (G b7)))) sX)
lemma sZ:U fx a3 8 []:=c4 fs (N (H (E (G b7)))) sP (c0 (O (H (E (G b7)))) sY)
lemma L5:d0 fx 8:=d6 (i6 sZ)
lemma tA:d0 rj 8:=d6 (Z (N (E (F (G b7)))) (c6 L5))
lemma Rx:d0 gp 8:=d6 (Z (O (E (F (G b7)))) (c6 tA))
lemma tB:d0 32715696000 8:=d6 (Z (N (F (F (G b7)))) (c6 Rx))
lemma Ry:d0 iz 8:=d6 (Z (O (F (F (G b7)))) (c6 tB))
lemma tC:U pv dr 8 []:=b8 (N (G (F j5))) (I (a8 4087 B4) (I Rc (I (a8 4087 F6) (I (a8 4087 S0) a4)))) (O (E w4))
lemma tD:U pv a3 8 [fu]:=b8 (O (G (F j5))) (I (c6 B4) (I (c6 S2) (I (c6 F6) (I (c6 S0) a4)))) (N (F w4))
lemma tE:U pv a3 8 []:=c4 fu (N (H (E (E a6)))) tC (c0 (N (G (F (G b7)))) tD)
lemma tF:d0 pv 8:=d6 (i6 tE)
lemma Cj:d0 nn 8:=d6 (Z (O (G (F (G b7)))) (c6 tF))
lemma Rz:d0 ou 8:=d6 (Z (N (H (F (G b7)))) (c6 Cj))
set_option maxHeartbeats 0 in
lemma jY:a5 gc ln ks fy mx xh 10 [4032,fw,fu,fm,fs,fj,fh,fk,fl] Ni a3=true:=by decide +kernel
lemma tG:U gc a3 10 [4032,fw,fu,fm,fs,fj,fh,fk,fl]:=b8 (b5 (N (G (F b4))) (H (H (F f1)))) (I (c6 V0) (I (c6 y4) (I (c6 y5) (I (c6 sO) (I (c6 Ce) (I (c6 Cf) (I (c6 Cg) (I (c6 Ch) (I (c6 Qn) (I (c6 L1) (I (c6 S2) (I (c6 K5) (I (c6 U5) (I (c6 Ry) (I (c6 Rz) (I (c6 Cj) a4)))))))))))))))) jY
lemma tH:U gc a3 10 [fw,fu,fm,fs,fj,fh,fk,fl]:=c4 4032 (N (G (E (E a6)))) sN (c0 (O (H (F (G b7)))) tG)
lemma tI:U gc a3 10 [fw,fu,fs,fj,fh,fk,fl]:=c4 fm (N (F (E (E a6)))) sL (c0 (N (E (G (G b7)))) tH)
lemma tJ:U gc a3 10 [fw,fu,fj,fh,fk,fl]:=c4 fs (N (H (E (G b7)))) sK (c0 (O (E (G (G b7)))) tI)
lemma tK:U gc a3 10 [fw,fu,fj,fh,fk]:=c4 fl (N (H (H (E b7)))) sJ (c0 (N (F (G (G b7)))) tJ)
lemma tL:U gc a3 10 [fw,fj,fh,fk]:=c4 fu (N (H (E (E a6)))) sH (c0 (O (F (G (G b7)))) tK)
lemma tM:U gc a3 10 [fj,fh,fk]:=c4 fw (N (E (F (E a6)))) sG (c0 (N (G (G (G b7)))) tL)
lemma tN:U gc a3 10 [fh,fk]:=c4 fj (N (F (H (E b7)))) rU (c0 (N (F (E (G a6)))) tM)
lemma tO:U gc a3 10 [fk]:=c4 fh (O (G (G (G b7)))) rT (c0 (N (G (E (G a6)))) tN)
lemma tP:U gc a3 10 []:=c4 fk (N (H (G (E b7)))) rF (c0 (N (H (E (G a6)))) tO)
lemma V1:d0 gc 10:=d6 (i6 tP)
lemma L6:d0 me 10:=d6 (Z (N (H (G (G b7)))) (c6 V1))
lemma Ck:d0 uu 8:=d6 (Z (O (H (G (G b7)))) (c6 L4))
lemma V2:V kx dt 7:=Z (N (E (H (G b7)))) T9
lemma Sa:V jk dt 8:=e4 (b5 (O (H (F b4))) (E (E (G f1)))) (I (a8 3839 o3) (I (a8 3839 S1) (I V2 a4))) (N (O (F w4)))
lemma tQ:U mw dt 9 []:=b8 (N (H (F j5))) (I (a8 3839 Ck) (I (a8 3839 x0) (I (a8 3839 o3) (I (a8 3839 Ba) (I (a8 3839 S1) (I Sa a4)))))) (O (O (F w4)))
lemma tR:U mw a3 9 [fh]:=b8 (O (H (F j5))) (I (c6 Ck) (I (c6 x0) (I (c6 o3) (I (c6 Ba) (I (c6 S1) a4))))) (N (G w4))
lemma tS:U mw a3 9 []:=c4 fh (O (G (G (G b7)))) tQ (c0 (N (H (E (F a9)))) tR)
lemma Sb:d0 mw 9:=d6 (i6 tS)
lemma Sc:d0 vi 9:=d6 (Z (O (E (H (G b7)))) (c6 Sb))
lemma tT:d0 64356093632 9:=d6 (Z (N (F (H (G b7)))) (c6 Sc))
set_option maxHeartbeats 0 in
lemma jZ:a5 vg 6314802624 62404674048 oh ic 0x289e78e48a28e4 13 [] Nm fc=true:=by decide +kernel
lemma tU:V vg fc 13:=e4 (N (E (G j5))) (I oB (I (a7 (O (F (H (G b7)))) Bn) (I (a8 2039 B5) (I (a8 2039 L6) (I (a8 2039 Ck) (I (a8 2039 tT) (I (a8 2039 V0) (I (a8 2039 K5) (I (a7 (O (F (H (G b7)))) Bt) a4))))))))) jZ
lemma tV:U c8 fc 14 fc:=g9 g7 h7 (N (G (H (G b7)))) tU
lemma tW:U c8 es 14 es:=g9 g7 h7 (O (G (H (G b7)))) (a7 (N (H (H (G b7)))) G5)
lemma tX:U c8 ew 14 ew:=g9 g7 h7 (O (H (H (G b7)))) (a7 (N (E (E (H b7)))) G5)
lemma Sd:V tb dy 8:=e4 (O (E (G j5))) (I (a7 (N (E (G (E a9)))) Be) (I (a7 (N (E (G (E a9)))) S6) a4)) (N (O (G w4)))
lemma tY:V ia dy 10:=e4 (b5 (N (E (G b4))) (F (E (G f1)))) (I B7 (I (a7 (N (E (G (E a9)))) S5) (I Rb (I Sd a4)))) (O (O (G w4)))
lemma tZ:V rx ei 10:=Z (O (E (E (H b7)))) tY
lemma uA:U c8 ei 14 ei:=g9 g7 h7 (N (F (E (H b7)))) tZ
lemma uB:U c8 eb 14 eb:=g9 g7 h7 (O (F (E (H b7)))) G5
lemma Cl:V gj en 11:=Z (N (G (E (H b7)))) K9
lemma uC:U c8 (B 3039) 14 (B 3039):=g9 g7 h7 (O (G (E (H b7)))) (a7 (N (H (E (H b7)))) Cl)
lemma uD:U c8 ex 14 ex:=g9 g7 h7 (O (H (E (H b7)))) (a7 (N (G (F (F a9)))) R8)
lemma Se:V js dx 6:=e4 (N (F (G j5))) (I (a7 (O (F (G (E a6)))) G0) a4) (N (H w4))
lemma uE:V jn dx 6:=Z (N (E (F (H b7)))) Se
lemma Cm:V lc dz 6:=Z (O (E (F (H b7)))) uE
lemma Sf:V rv dz 6:=Z (N (F (F (H b7)))) Cm
lemma Cn:V 204850 en 4:=Z (O (F (F (H b7)))) s0
lemma Sg:V mz dz 8:=e4 (O (F (G j5))) (I Sf (I (a7 (N (G (F (E a9)))) V3) (I (a7 (N (G (F (E a9)))) Cn) a4))) (N (O (H w4)))
lemma uF:V 973082298 dz 7:=Z (N (G (F (H b7)))) oW
lemma Sh:V xl dl 4:=Z (O (G (F (H b7)))) K8
set_option maxHeartbeats 0 in
lemma kA:a5 oq xk yf ss gw 0x924921 9 [] Nr dz=true:=by decide +kernel
lemma uG:V oq dz 9:=e4 (N (G (G j5))) (I uF (I (a7 (N (H (F (H b7)))) Sh) (I (a7 (N (H (F (H b7)))) G9) (I (a7 (N (H (F (H b7)))) L3) a4)))) kA
lemma uH:V th dz 9:=Z (O (H (F (H b7)))) uG
set_option maxHeartbeats 0 in
lemma kB:a5 gk mi ni fy rr 0x9669a69a49218a2 11 [] Ns dz=true:=by decide +kernel
lemma Si:V gk dz 11:=e4 (b5 (O (E (F b4))) (G (E (G f1)))) (I Sg (I V4 (I uH (I Sf (I (a7 (N (G (F (E a9)))) V3) (I (a7 (N (G (F (E a9)))) Ca) (I (a7 (N (G (F (E a9)))) Cn) (I (a7 (N (H (F (H b7)))) L3) (I (a7 (N (H (F (H b7)))) G9) (I (a8 3070 Rk) a4)))))))))) kB
lemma uI:V nl fg 11:=Z (N (E (G (H b7)))) Si
lemma uJ:U c8 fg 14 fg:=g9 g7 h7 (O (E (G (H b7)))) uI
lemma uK:U ik ee 11 []:=b8 (b5 (O (E (G b4))) (H (E (G f1)))) (I S9 (I Rs (I (a7 (O (G (H (F a9)))) D4) a4))) (O (O (H w4)))
set_option maxHeartbeats 0 in
lemma kC:a5 ly xy yd fz ii 0x8a49218a2 9 [] Nu dm=true:=by decide +kernel
lemma Sj:V ly dm 9:=e4 (O (G (G j5))) (I M4 (I C9 (I C7 (I D0 (I M6 (I (a8 4091 Bc) a4)))))) kC
lemma uL:U ik ed 11 [fk]:=b8 (b5 (O (E (G b4))) (E (F (G f1)))) (I Qt (I (a7 (N (F (G (H b7)))) D4) (I (a7 (N (F (G (H b7)))) Sj) (I (a7 (N (F (G (H b7)))) M4) (I (a7 (N (F (G (H b7)))) M6) a4))))) (E (E p9))
lemma uM:V wt dw 7:=e4 (N (H (G j5))) (I (a7 (N (E (G (F a9)))) K7) a4) (F (E p9))
set_option maxHeartbeats 0 in
lemma kD:a5 ly xy yd fz gf 0x258a28e3 10 [] Nx dw=true:=by decide +kernel
lemma Sk:V ly dw 10:=e4 (O (H (G j5))) (I (a7 (N (E (G (F a9)))) v9) (I (a7 (N (E (G (F a9)))) C9) (I Uh (I V8 (I (a7 (N (E (G (F a9)))) y6) a4))))) kD
lemma uN:U ik dw 11 [fh,fk]:=b8 (b5 (O (E (G b4))) (F (F (G f1)))) (I Sk a4) (G (E p9))
lemma Sl:V mg ek 10:=Z (O (F (G (H b7)))) Qs
lemma uO:U ik ek 11 [fj,fh,fk]:=b8 (b5 (O (E (G b4))) (G (F (G f1)))) (I Sl a4) (H (E p9))
lemma uQ:V pc dm 8:=Z (N (G (G (H b7)))) D4
set_option maxHeartbeats 0 in
lemma kE:a5 ik sj ro fo lq 0x269a69a4924861862 11 [fp,fj,fh,fk] Oa dm=true:=by decide +kernel
lemma uR:U ik dm 11 [fp,fj,fh,fk]:=b8 (b5 (O (E (G b4))) (H (F (G f1)))) (I uQ (I T1 (I Bm (I Sj (I M4 (I v9 (I C9 (I G3 (I w5 (I D0 (I M6 a4))))))))))) kE
lemma uS:U ik dm 11 [fj,fh,fk]:=c4 fp (N (F (F (F a6)))) uO (c0 (O (F (F (F a6)))) uR)
lemma uT:U ik dm 11 [fh,fk]:=c4 fj (O (E (E (F a9)))) uN (c0 (N (F (E (G a6)))) uS)
lemma uU:U ik dm 11 [fk]:=c4 fh (O (G (E (F a9)))) uL (c0 (N (G (E (G a6)))) uT)
lemma uV:U ik dm 11 []:=c4 fk (N (G (F (F a6)))) uK (c0 (N (H (E (G a6)))) uU)
lemma Co:V ik dm 11:=i6 uV
lemma Sm:V wc dm 11:=Z (O (G (G (H b7)))) Co
lemma uW:U c8 fa 14 fa:=g9 g7 h7 (N (H (G (H b7)))) (a7 (O (H (G (H b7)))) Sm)
lemma uX:U c8 ev 14 ev:=g9 g7 h7 (N (E (H (H b7)))) (a7 (O (E (H (H b7)))) Cl)
lemma uY:U c8 dz 14 dz:=g9 g7 h7 (N (F (H (H b7)))) Si
lemma uZ:U c8 en 14 en:=g9 g7 h7 (O (F (H (H b7)))) Cl
lemma vA:U c8 fe 14 fe:=g9 g7 h7 (N (G (H (H b7)))) (a7 (O (G (H (H b7)))) Ay)
lemma Sn:V 3670926 dv 6:=Z (N (H (H (H b7)))) W3
lemma So:V oj dv 8:=Z (O (H (H (H b7)))) G6
set_option maxHeartbeats 0 in
lemma kF:a5 nz 134222157 83935744 gl 0 0 7 [] Ob dl=true:=by decide +kernel
lemma D3:V nz dl 7:=e4 (N (E (H j5))) a4 kF
lemma vB:V rz dv 8:=Z (N (E (E (E c5)))) T5
lemma Cp:V pm dn 6:=Z (O (E (E (E c5)))) q2
lemma vC:V uk dn 7:=Z (N (F (E (E c5)))) Br
lemma vD:V jx dn 9:=e4 (b5 (N (F (G b4))) (E (G (G f1)))) (I Cp (I S4 (I S3 (I vC (I (a8 4093 K6) a4))))) (E (F p9))
lemma vE:V jx dv 9:=Z (O (F (E (E c5)))) vD
set_option maxHeartbeats 0 in
lemma kG:a5 ph 673450445 127402530 ga jq 0x9648628a48a2 11 [] Od dv=true:=by decide +kernel
lemma L7:V ph dv 11:=e4 (O (E (H j5))) (I T6 (I T5 (I Sn (I So (I vB (I vE (I (a8 3583 Bb) (I (a8 3583 Qn) a4)))))))) kG
lemma vF:U c8 er 14 er:=g9 g7 h7 (N (G (E (E c5)))) (a7 (O (H (G (F a9)))) L7)
lemma vG:U c8 fd 14 fd:=g9 g7 h7 (O (G (E (E c5)))) (a7 (N (G (E (H a9)))) L7)
lemma vH:U c8 ee 14 ee:=g9 g7 h7 (N (H (E (E c5)))) (a7 (O (G (H (F a9)))) Co)
lemma vI:U c8 ez 14 ez:=g9 g7 h7 (O (H (E (E c5)))) (a7 (N (H (H (E a6)))) L7)
lemma vJ:U c8 em 14 em:=g9 g7 h7 (N (E (F (E c5)))) (a7 (O (E (F (E c5)))) L7)
lemma vK:U c8 dv 14 dv:=g9 g7 h7 (N (F (F (E c5)))) L7
lemma vL:U gy ff 12 []:=b8 (b5 (O (F (G b4))) (F (G (G f1)))) (I (a7 (O (F (F (G a6)))) G5) a4) (F (F p9))
lemma vM:U gy fe 12 [fl]:=b8 (b5 (O (F (G b4))) (G (G (G f1)))) (I (a7 (O (G (H (H b7)))) Ay) a4) (G (F p9))
set_option maxHeartbeats 0 in
lemma kH:a5 sc 537145349 ty gg 0 0 8 [] Og dl=true:=by decide +kernel
lemma vN:V sc dl 8:=e4 (N (F (H j5))) a4 kH
lemma Sp:V vs dt 4:=Z (O (F (F (E c5)))) s1
lemma Sq:V kp dt 4:=Z (N (G (F (E c5)))) x4
lemma Sr:V vu du 4:=Z (O (G (F (E c5)))) Sq
lemma Ss:V wj du 4:=Z (N (H (F (E c5)))) w5
lemma vO:V 49392315264 ec 7:=Z (O (H (F (E c5)))) uM
set_option maxHeartbeats 0 in
lemma kI:a5 gc ln ks fy ic 0x258e69a69a6863 11 [] Oh ec=true:=by decide +kernel
lemma vQ:V gc ec 11:=e4 (b5 (N (G (F b4))) (H (G (G f1)))) (I Cb (I (a7 (N (E (G (E c5)))) Bi) (I (a7 (N (E (G (E c5)))) Sp) (I (a7 (O (E (G (E c5)))) qo) (I (a7 (O (E (G (E c5)))) Sr) (I (a7 (O (E (G (E c5)))) Ss) (I (a7 (N (E (G (E c5)))) Qv) (I vO (I (a8 3807 Cf) a4))))))))) kI
lemma vR:V me ec 11:=Z (N (F (G (E c5)))) vQ
lemma vS:U gy ec 12 [fk,fl]:=b8 (b5 (O (F (G b4))) (E (H (G f1)))) (I vR a4) (H (F p9))
lemma vT:V rd el 7:=Z (O (F (G (E c5)))) D5
lemma Su:V jj el 7:=Z (N (G (G (E c5)))) V5
lemma vU:V iu el 7:=Z (O (G (G (E c5)))) D5
set_option maxHeartbeats 0 in
lemma kJ:a5 gn pt oy ma gf 0x249228a2 10 [] Oj el=true:=by decide +kernel
lemma Sv:V gn el 10:=e4 (b5 (N (H (F b4))) (F (H (G f1)))) (I vT (I Su (I vU (I (a8 3935 K5) (I (a8 3935 V0) a4))))) kJ
lemma vV:U gy el 12 [fh,fk,fl]:=b8 (b5 (O (F (G b4))) (G (H (G f1)))) (I Sv a4) (E (G p9))
lemma Sw:V rz dn 8:=Z (N (H (G (E c5)))) Rh
lemma Sx:V kx dn 8:=Z (O (H (G (E c5)))) Sw
lemma vW:V ov dn 9:=e4 (O (F (H j5))) (I Sx a4) (F (G p9))
lemma vX:V ov ds 9:=Z (N (E (H (E c5)))) vW
lemma Sy:V jk dn 9:=e4 (b5 (O (H (F b4))) (H (H (G f1)))) (I Sx a4) (G (G p9))
lemma vY:V 46903593664 ds 9:=Z (O (E (H (E c5)))) Sy
lemma vZ:V lx eo 8:=Z (N (F (H (E c5)))) Bf
lemma wA:U kt eo 10 []:=b8 (b5 (N (G (G b4))) (E (E (H f1)))) (I vZ a4) (H (G p9))
lemma wB:V lx eg 8:=Z (O (F (H (E c5)))) Bf
lemma wC:U kt eg 10 [fh]:=b8 (b5 (N (G (G b4))) (F (E (H f1)))) (I wB a4) (E (H p9))
lemma wD:V ts dn 7:=Z (N (G (H (E c5)))) D3
lemma wE:V 596523200 dn 7:=Z (O (G (H (E c5)))) D3
set_option maxHeartbeats 0 in
lemma kK:a5 kt xw ty fo gm ud 10 [fj,fh] Op dn=true:=by decide +kernel
lemma wF:U kt dn 10 [fj,fh]:=b8 (b5 (N (G (G b4))) (G (E (H f1)))) (I mX (I wD (I wE a4))) kK
lemma wG:U kt dn 10 [fh]:=c4 fj (N (F (H (F a6)))) wC (c0 (N (H (F (F a6)))) wF)
lemma wH:U kt dn 10 []:=c4 fh (O (F (H (F a6)))) wA (c0 (N (H (E (F a9)))) wG)
lemma Sz:V kt dn 10:=i6 wH
lemma Ta:V vm ds 10:=Z (N (H (H (E c5)))) Sz
lemma Tb:V nv ds 7:=Z (O (H (H (E c5)))) Qw
lemma wI:V 11998593728 eg 8:=Z (N (E (E (F c5)))) T0
lemma wJ:V jg eg 9:=e4 (N (G (H j5))) (I wI a4) (F (H p9))
lemma wK:U ft eg 10 []:=b8 (b5 (N (G (E b4))) (H (E (H f1)))) (I wJ a4) (G (H p9))
lemma wL:U ft eu 10 [4032]:=b8 (b5 (N (G (E b4))) (E (F (H f1)))) (I Um a4) (H (H p9))
lemma wM:U ft el 10 [4032,fm]:=b8 (b5 (N (G (E b4))) (F (F (H f1)))) (I Su a4) (E (E q0))
lemma wN:U ft ea 10 [4032,fm,fs]:=b8 (b5 (N (G (E b4))) (G (F (H f1)))) (I D5 a4) (F (E q0))
lemma wO:U ft dw 10 [4032,fu,fm,fs]:=b8 (b5 (N (G (E b4))) (H (F (H f1)))) (I T0 a4) (G (E q0))
set_option maxHeartbeats 0 in
lemma kL:a5 ft ij ib fo gf xi 10 [4032,fw,fu,fm,fs] Ox dq=true:=by decide +kernel
lemma wP:U ft dq 10 [4032,fw,fu,fm,fs]:=b8 (b5 (N (G (E b4))) (E (G (H f1)))) (I (a8 3967 y7) (I (a8 3967 L5) (I (a8 3967 G1) (I (a8 3967 B3) (I (a8 3967 B2) a4))))) kL
lemma wQ:U ft dq 10 [4032,fu,fm,fs]:=c4 fw (O (E (E (F c5)))) wO (c0 (N (F (E (F c5)))) wP)
lemma wR:U ft dq 10 [4032,fm,fs]:=c4 fu (O (F (E (F c5)))) wN (c0 (N (G (E (F c5)))) wQ)
lemma wS:U ft dq 10 [4032,fm]:=c4 fs (O (G (E (F c5)))) wM (c0 (N (H (E (F c5)))) wR)
lemma wT:U ft dq 10 [4032]:=c4 fm (O (H (E (F c5)))) wL (c0 (N (E (F (F c5)))) wS)
lemma wU:U ft dq 10 []:=c4 4032 (O (E (F (F c5)))) wK (c0 (N (F (F (F c5)))) wT)
lemma Tc:V wi ec 8:=Z (O (F (F (F c5)))) T0
lemma wV:V 221565760 eo 8:=Z (N (G (F (F c5)))) Tc
lemma wW:U ft eo 10 [fj]:=b8 (b5 (N (G (E b4))) (F (G (H f1)))) (I wV a4) (H (E q0))
lemma wX:U ft ec 10 [4032,fj]:=b8 (b5 (N (G (E b4))) (G (G (H f1)))) (I Tc a4) (E (F q0))
lemma wY:U ft ep 10 [4032,fs,fj]:=b8 (b5 (N (G (E b4))) (H (G (H f1)))) (I Uk a4) (F (F q0))
lemma wZ:U ft dy 10 [4032,fm,fs,fj]:=b8 (b5 (N (G (E b4))) (E (H (H f1)))) (I B7 a4) (G (F q0))
lemma xA:U ft ed 10 [4032,fu,fm,fs,fj]:=b8 (b5 (N (G (E b4))) (F (H (H f1)))) (I V5 a4) (H (F q0))
set_option maxHeartbeats 0 in
lemma kM:a5 ft ij ib fo gf xi 10 [4032,fw,fu,fm,fs,fj] Pd dt=true:=by decide +kernel
lemma xB:U ft dt 10 [4032,fw,fu,fm,fs,fj]:=b8 (b5 (N (G (E b4))) (G (H (H f1)))) (I (a8 3839 o3) (I (a8 3839 G1) (I (a8 3839 B3) (I (a8 3839 L5) (I (a8 3839 y5) a4))))) kM
lemma xC:U ft dt 10 [4032,fu,fm,fs,fj]:=c4 fw (O (G (F (F c5)))) xA (c0 (N (H (F (F c5)))) xB)
lemma xD:U ft dt 10 [4032,fm,fs,fj]:=c4 fu (O (H (F (F c5)))) wZ (c0 (N (E (G (F c5)))) xC)
lemma xE:U ft dt 10 [4032,fs,fj]:=c4 fm (O (E (G (F c5)))) wY (c0 (N (F (G (F c5)))) xD)
lemma xF:U ft dt 10 [4032,fj]:=c4 fs (O (F (G (F c5)))) wX (c0 (N (G (G (F c5)))) xE)
lemma xG:U ft dt 10 [fj]:=c4 4032 (O (G (G (F c5)))) wW (c0 (N (H (G (F c5)))) xF)
lemma Td:V so ds 7:=Z (O (H (G (F c5)))) D3
lemma L9:d0 lj 5:=d6 (Z (N (E (H (F c5)))) (c6 B2))
set_option maxHeartbeats 0 in
lemma kN:a5 ft ij ib fo iy 0x238e49218a0 10 [fj,fh] Pe ey=true:=by decide +kernel
lemma xH:U ft ey 10 [fj,fh]:=b8 (b5 (N (G (E b4))) (H (H (H f1)))) (I (a7 (O (E (H (F c5)))) T3) (I (a7 (O (E (H (F c5)))) Td) (I (a8 4029 B3) (I (a8 4029 L9) (I (a8 4029 o3) (I (a7 (N (F (H (F c5)))) S3) (I (a7 (N (F (H (F c5)))) S4) a4))))))) kN
lemma xI:U ft ds 10 [4032,fj,fh]:=b8 (b5 (N (G (E b4))) (E (E (E f2)))) (I T3 (I Td (I (a8 4031 B3) (I (a8 4031 L9) (I (a8 4031 o3) a4))))) (E (G q0))
lemma xJ:U ft ds 10 [fj,fh]:=c4 4032 (O (F (H (F c5)))) xH (c0 (N (G (H (F c5)))) xI)
lemma xK:U ft du 10 [fp,fj,fh]:=b8 (b5 (N (G (E b4))) (F (E (E f2)))) (I T2 a4) (F (G q0))
lemma xL:U ft dp 10 [fs,fp,fj,fh]:=b8 (b5 (N (G (E b4))) (G (E (E f2)))) (I M7 a4) (G (G q0))
lemma xM:U ft dr 10 [fm,fs,fp,fj,fh]:=b8 (b5 (N (G (E b4))) (H (E (E f2)))) (I S8 a4) (H (G q0))
lemma xN:U ft dm 10 [fu,fm,fs,fp,fj,fh]:=b8 (b5 (N (G (E b4))) (E (F (E f2)))) (I T1 a4) (E (H q0))
lemma xO:U ft dn 10 [fw,fu,fm,fs,fp,fj,fh]:=b8 (b5 (N (G (E b4))) (F (F (E f2)))) (I S4 (I S3 (I Bj (I Qz a4)))) (F (H q0))
lemma xP:U ft dv 10 [4032,fw,fu,fm,fs,fp,fj,fh]:=b8 (b5 (N (G (E b4))) (G (F (E f2)))) (I Uj a4) (G (H q0))
set_option maxHeartbeats 0 in
lemma kO:a5 ft ij ib fo ic 0x24964964921861 10 [4032,fw,fu,fm,fs,fp,fj,fh,fk] Pm a3=true:=by decide +kernel
lemma xQ:U ft a3 10 [4032,fw,fu,fm,fs,fp,fj,fh,fk]:=b8 (b5 (N (G (E b4))) (H (F (E f2)))) (I (c6 L5) (I (c6 G1) (I (c6 B3) (I (c6 L9) (I (c6 o3) (I (c6 Rw) (I (c6 y5) (I (c6 Ce) (I (c6 y4) a4))))))))) kO
lemma xR:U ft a3 10 [4032,fw,fu,fm,fs,fp,fj,fh]:=c4 fk (N (H (G (E b7)))) xP (c0 (O (G (H (F c5)))) xQ)
lemma xS:U ft a3 10 [fw,fu,fm,fs,fp,fj,fh]:=c4 4032 (N (G (E (E a6)))) xO (c0 (N (H (H (F c5)))) xR)
lemma xT:U ft a3 10 [fu,fm,fs,fp,fj,fh]:=c4 fw (N (E (F (E a6)))) xN (c0 (O (H (H (F c5)))) xS)
lemma xU:U ft a3 10 [fm,fs,fp,fj,fh]:=c4 fu (N (H (E (E a6)))) xM (c0 (N (E (E (G c5)))) xT)
lemma xV:U ft a3 10 [fs,fp,fj,fh]:=c4 fm (N (F (E (E a6)))) xL (c0 (O (E (E (G c5)))) xU)
lemma xW:U ft a3 10 [fp,fj,fh]:=c4 fs (N (H (E (G b7)))) xK (c0 (N (F (E (G c5)))) xV)
lemma xX:U ft a3 10 [fj,fh]:=c4 fp (N (E (H (E b7)))) xJ (c0 (O (F (E (G c5)))) xW)
lemma xY:U ft a3 10 [fj]:=c4 fh (O (G (G (G b7)))) xG (c0 (N (G (E (G c5)))) xX)
lemma xZ:U ft a3 10 []:=c4 fj (N (F (H (E b7)))) wU (c0 (O (E (G (F a9)))) xY)
lemma yA:d0 ft 10:=d6 (i6 xZ)
lemma Cq:d0 gj 10:=d6 (Z (O (G (E (G c5)))) (c6 yA))
lemma Te:d0 kr 10:=d6 (Z (N (H (E (G c5)))) (c6 Cq))
set_option maxHeartbeats 0 in
lemma kP:a5 gy pn ow ie jq 0x8669e48628a2 12 [fj,fh,fk,fl] Pn fb=true:=by decide +kernel
lemma yB:U gy fb 12 [fj,fh,fk,fl]:=b8 (b5 (O (F (G b4))) (E (G (E f2)))) (I (a7 (O (H (E (G c5)))) vX) (I (a7 (O (H (E (G c5)))) vY) (I (a7 (N (E (F (G c5)))) T2) (I (a7 (O (H (E (G c5)))) Ta) (I (a7 (O (H (E (G c5)))) Tb) (I (a7 (O (H (E (G c5)))) V9) (I (a8 3999 y7) (I (a8 3999 Te) a4)))))))) kP
lemma yC:U jk ep 9 []:=b8 (b5 (O (H (F b4))) (F (G (E f2)))) (I (a7 (N (H (E (G a9)))) T7) (I (a7 (N (H (E (G a9)))) N1) (I (a8 3823 x0) (I (a7 (O (E (F (G c5)))) V2) (I (a8 3823 o3) a4))))) (H (H q0))
lemma yD:U jk dp 9 [fh]:=b8 (b5 (O (H (F b4))) (G (G (E f2)))) (I T7 (I N1 (I (a8 4079 x0) (I (a8 4079 o3) a4)))) (E (E o9))
lemma yE:U jk dp 9 []:=c4 fh (O (G (H (G a9)))) yC (c0 (N (H (E (F a9)))) yD)
lemma Tf:V jk dp 9:=i6 yE
lemma yF:V lr dp 9:=Z (N (F (F (G c5)))) Bo
lemma yG:U gi dp 10 []:=b8 (b5 (O (G (G b4))) (H (G (E f2)))) (I Tf (I yF a4)) (F (E o9))
lemma M0:d0 ky 7:=d6 (Z (O (F (F (G c5)))) (c6 G8))
lemma yH:U nm dy 8 []:=b8 (O (G (H j5))) (I (a8 3831 M0) (I (a8 3831 u9) a4)) (G (E o9))
lemma yI:U nm dr 8 [fh]:=b8 (N (H (H j5))) (I (a8 4087 M0) (I (a8 4087 u9) a4)) (H (E o9))
lemma yJ:U nm dr 8 []:=c4 fh (O (F (E (G a6)))) yH (c0 (N (H (E (F a9)))) yI)
lemma Tg:V nm dr 8:=i6 yJ
lemma Th:V lr dr 9:=Z (N (G (F (G c5)))) Bv
lemma iS:U gi dy 10 [fm]:=b8 (b5 (O (G (G b4))) (E (H (E f2)))) (I (a7 (N (E (G (E a9)))) Tg) (I (a7 (N (E (G (E a9)))) C8) (I (a7 (N (E (G (E a9)))) C6) (I (a7 (N (E (G (E a9)))) Th) (I (a7 (O (G (F (G c5)))) V2) a4))))) (E (F o9))
lemma iT:U gi dr 10 [fm,fh]:=b8 (b5 (O (G (G b4))) (F (H (E f2)))) (I Tg (I C8 (I C6 (I Th a4)))) (F (F o9))
lemma yK:U gi dr 10 [fm]:=c4 fh (O (F (E (G a6)))) iS (c0 (N (H (F (G c5)))) iT)
lemma yL:U gi dn 10 [fu,fm]:=b8 (b5 (O (G (G b4))) (G (H (E f2)))) (I Sw (I Sy a4)) (G (F o9))
lemma yM:V lr eb 9:=Z (O (H (F (G c5)))) Rn
lemma yN:U gi eb 10 [4032,fu,fm]:=b8 (b5 (O (G (G b4))) (H (H (E f2)))) (I yM a4) (H (F o9))
lemma yO:V lr dv 9:=Z (N (E (G (G c5)))) Bo
lemma yP:U gi dv 10 [4032,fu,fm,fl]:=b8 (b5 (O (G (G b4))) (E (E (F f2)))) (I yO a4) (E (G o9))
set_option maxHeartbeats 0 in
lemma kQ:a5 jg wx wk fz gw 0x8e38e1 9 [] Pw el=true:=by decide +kernel
lemma yQ:V jg el 9:=e4 (O (H (H j5))) (I (a7 (O (E (G (G c5)))) Ci) (I (a8 3935 B2) (I (a8 3935 Cg) (I (a8 3935 L9) a4)))) kQ
lemma yR:V il ed 9:=Z (N (F (G (G c5)))) yQ
lemma yS:U gi ed 10 [4032,fu,fm,fk,fl]:=b8 (b5 (O (G (G b4))) (F (E (F f2)))) (I yR a4) (F (G o9))
set_option maxHeartbeats 0 in
lemma kR:a5 gi lw lz fo ic 0x248e4924861862 10 [4032,fw,fu,fm,fk,fl] Py dt=true:=by decide +kernel
lemma yT:U gi dt 10 [4032,fw,fu,fm,fk,fl]:=b8 (b5 (O (G (G b4))) (G (E (F f2)))) (I V2 (I (a8 3839 Cj) (I Sa (I (a8 3839 G1) (I (a8 3839 x0) (I (a8 3839 o3) (I (a8 3839 y5) (I (a8 3839 u9) (I (a8 3839 U9) a4))))))))) kR
lemma yU:U gi dt 10 [4032,fu,fm,fk,fl]:=c4 fw (O (G (F (F c5)))) yS (c0 (O (F (G (G c5)))) yT)
lemma yV:V lr dm 9:=Z (N (G (G (G c5)))) Rj
lemma yW:U gi dm 10 [4032,fu,fm,fh,fk,fl]:=b8 (b5 (O (G (G b4))) (H (E (F f2)))) (I yV a4) (G (G o9))
lemma yX:V ke ds 8:=Z (O (G (G (G c5)))) G6
lemma yY:U gi ds 10 [4032,fw,fu,fm,fh,fk,fl]:=b8 (b5 (O (G (G b4))) (E (F (F f2)))) (I yX a4) (H (G o9))
lemma yZ:U gi dq 10 [4032,fw,fu,fm,fp,fh,fk,fl]:=b8 (b5 (O (G (G b4))) (F (F (F f2)))) (I Cc a4) (E (H o9))
set_option maxHeartbeats 0 in
lemma kS:a5 gi lw lz fo iy 0x249249218a2 10 [4032,fw,fu,fm,fp,fj,fh,fk,fl] Qc a3=true:=by decide +kernel
lemma zA:U gi a3 10 [4032,fw,fu,fm,fp,fj,fh,fk,fl]:=b8 (b5 (O (G (G b4))) (G (F (F f2)))) (I (c6 M0) (I (c6 U5) (I (c6 G1) (I (c6 U9) (I (c6 x0) (I (c6 o3) (I (c6 S2) a4))))))) kS
lemma zB:U gi a3 10 [4032,fw,fu,fm,fp,fh,fk,fl]:=c4 fj (N (F (H (E b7)))) yZ (c0 (N (H (G (G c5)))) zA)
lemma zC:U gi a3 10 [4032,fw,fu,fm,fh,fk,fl]:=c4 fp (N (E (H (E b7)))) yY (c0 (O (H (G (G c5)))) zB)
lemma zD:U gi a3 10 [4032,fu,fm,fh,fk,fl]:=c4 fw (N (E (F (E a6)))) yW (c0 (N (E (H (G c5)))) zC)
lemma zE:U gi a3 10 [4032,fu,fm,fk,fl]:=c4 fh (O (G (G (G b7)))) yU (c0 (O (E (H (G c5)))) zD)
lemma zF:U gi a3 10 [4032,fu,fm,fl]:=c4 fk (N (H (G (E b7)))) yP (c0 (N (F (H (G c5)))) zE)
lemma zG:U gi a3 10 [4032,fu,fm]:=c4 fl (N (H (H (E b7)))) yN (c0 (O (F (H (G c5)))) zF)
lemma zH:U gi a3 10 [fu,fm]:=c4 4032 (N (G (E (E a6)))) yL (c0 (N (G (H (G c5)))) zG)
lemma zI:U gi a3 10 [fm]:=c4 fu (N (H (E (E a6)))) yK (c0 (O (G (H (G c5)))) zH)
lemma zJ:U gi a3 10 []:=c4 fm (N (F (E (E a6)))) yG (c0 (O (F (E (F b7)))) zI)
lemma zK:d0 gi 10:=d6 (i6 zJ)
lemma Cr:d0 sy 10:=d6 (Z (N (H (H (G c5)))) (c6 zK))
lemma zL:d0 46903769792 10:=d6 (Z (O (H (H (G c5)))) (c6 Cr))
lemma Ti:d0 nt 8:=d6 (Z (N (E (E (H c5)))) (c6 B3))
lemma zM:V 42540625920 du 8:=Z (O (E (E (H c5)))) vN
lemma zN:V kp du 4:=Z (N (F (E (H c5)))) Ur
set_option maxHeartbeats 0 in
lemma kT:a5 gy pn ow ie ug uf 12 [fp,fj,fh,fk,fl] Qd du=true:=by decide +kernel
lemma zO:U gy du 12 [fp,fj,fh,fk,fl]:=b8 (b5 (O (F (G b4))) (H (F (F f2)))) (I Ru (I Rt (I T2 (I (a8 4063 Cr) (I (a8 4063 Te) (I (a8 4063 zL) (I Ci (I (a8 4063 Ry) (I (a8 4063 Ti) (I zM (I Sr (I Ss (I zN (I (a8 4063 Cf) (I (a8 4063 Ch) (I (a8 4063 U8) (I (a8 4063 B2) (I (a8 4063 Cg) (I (a8 4063 y7) (I (a8 4063 L9) (I (a8 4063 V0) a4))))))))))))))))))))) kT
lemma zP:U gy du 12 [fj,fh,fk,fl]:=c4 fp (O (F (E (H c5)))) yB (c0 (N (G (E (H c5)))) zO)
lemma zQ:U gy du 12 [fh,fk,fl]:=c4 fj (O (G (E (H c5)))) vV (c0 (N (H (E (H c5)))) zP)
lemma zR:U gy du 12 [fk,fl]:=c4 fh (O (H (E (H c5)))) vS (c0 (N (E (F (H c5)))) zQ)
lemma zS:U gy du 12 [fl]:=c4 fk (O (E (F (H c5)))) vM (c0 (N (F (F (H c5)))) zR)
lemma zT:U gy du 12 []:=c4 fl (O (F (F (H c5)))) vL (c0 (O (G (E (H a6)))) zS)
lemma Cs:V gy du 12:=i6 zT
lemma zU:U c8 ec 14 ec:=g9 g7 h7 (N (G (F (H c5)))) (a7 (O (E (G (E c5)))) Cs)
lemma zV:U c8 ep 14 ep:=g9 g7 h7 (O (G (F (H c5)))) (a7 (N (H (E (G a9)))) R8)
lemma zW:U c8 dy 14 dy:=g9 g7 h7 (N (H (F (H c5)))) (a7 (N (E (G (E a9)))) K9)
lemma zX:U c8 ed 14 ed:=g9 g7 h7 (O (H (F (H c5)))) (a7 (N (F (G (H b7)))) Co)
set_option maxHeartbeats 0 in
lemma kU:a5 ke 673454144 25330176 gl gm 0x248a1 9 [] Qe dx=true:=by decide +kernel
lemma M1:V ke dx 9:=e4 (N (E x3)) (I L2 (I (a7 (O (H (H (F a6)))) U7) (I (a7 (O (F (G (E a6)))) Bt) a4))) kU
lemma zY:V jy eo 9:=Z (N (E (G (H c5)))) M1
lemma zZ:U c8 eo 14 eo:=g9 g7 h7 (O (E (G (H c5)))) zY
lemma qa:V jy eh 9:=Z (N (F (G (H c5)))) M1
lemma qb:U c8 eh 14 eh:=g9 g7 h7 (O (F (G (H c5)))) qa
lemma qc:V vj dl 10:=e4 (O (E x3)) (I U3 a4) (F (H o9))
lemma qd:V 51266715695 dt 10:=Z (N (G (G (H c5)))) qc
lemma y8:d0 je 5:=d6 (Z (O (G (G (H c5)))) (c6 w9))
lemma qe:U gu dt 11 []:=b8 (b5 (N (H (G b4))) (E (G (F f2)))) (I qd (I Sp (I Sq (I (a8 3839 y8) (I (a8 3839 w9) (I (a8 3839 M0) (I (a8 3839 L6) a4))))))) (G (H o9))
lemma Ct:V uv dq 8:=Z (N (H (G (H c5)))) D4
lemma B6:V ip dq 8:=Z (O (H (G (H c5)))) Ct
lemma qf:U gu dq 11 [fh]:=b8 (b5 (N (H (G b4))) (F (G (F f2)))) (I Cw (I B6 a4)) (H (H o9))
lemma aZ:U ia ef 9 []:=b8 (b5 (N (E (G b4))) (G (G (F f2)))) (I (a7 (O (F (E (E b7)))) q2) (I (a7 (N (G (E (E b7)))) Cw) (I (a7 (O (F (E (E b7)))) B0) (I (a7 (O (F (E (E b7)))) x4) a4)))) (N (E v8))
lemma bA:U ia em 9 [fj]:=b8 (b5 (N (E (G b4))) (H (G (F f2)))) (I (a7 (N (E (H (H c5)))) q2) (I (a7 (N (E (H (H c5)))) G4) (I (a7 (N (E (H (H c5)))) B0) (I (a7 (N (E (H (H c5)))) x4) (I (a7 (O (E (F (E c5)))) Sn) a4))))) (O (E v8))
lemma bB:U ia eh 9 [fj,fk]:=b8 (b5 (N (E (G b4))) (E (H (F f2)))) (I (a7 (O (E (H (H c5)))) q2) (I (a7 (O (E (H (H c5)))) G4) (I (a7 (O (E (H (H c5)))) B0) (I (a7 (O (E (H (H c5)))) x4) (I (a8 3838 B4) a4))))) (N (F v8))
set_option maxHeartbeats 0 in
lemma Zx:a5 ia sn rp nh gw 0x924862 9 [fj,fh,fk] Fk dl=true:=by decide +kernel
lemma bC:U ia dl 9 [fj,fh,fk]:=b8 (b5 (N (E (G b4))) (F (H (F f2)))) (I q2 (I G4 (I B0 (I x4 a4)))) Zx
lemma bD:U ia dl 9 [fj,fk]:=c4 fh (N (F (H (H c5)))) bB (c0 (O (F (H (H c5)))) bC)
lemma bE:U ia dl 9 [fj]:=c4 fk (N (E (E (E b7)))) bA (c0 (N (G (H (H c5)))) bD)
lemma bF:U ia dl 9 []:=c4 fj (N (F (H (H a6)))) aZ (c0 (O (E (G (F a9)))) bE)
lemma Ap:V ia dl 9:=i6 bF
lemma Id:V ia dn 9:=Z (O (G (H (H c5)))) Ap
lemma Ie:V rx ds 9:=Z (N (H (H (H c5)))) Id
lemma bG:V mf dn 8:=e4 (N (F x3)) (I (a8 4093 Ch) (I Bj a4)) (N (O (F v8)))
lemma bH:V sc ds 8:=Z (O (H (H (H c5)))) bG
lemma bI:V vw dn 8:=e4 (N (O (F x3))) (I U1 (I (a8 4093 F7) (I (a8 4093 Ce) a4))) (O (O (F v8)))
lemma bJ:V ly ds 8:=Z (E (E (E d4))) bI
lemma bK:V nd ds 10:=e4 (O (O (F x3))) (I Ie (I U7 (I bH (I bJ a4)))) (N (G v8))
lemma bM:U gu ds 11 [fj,fh]:=b8 (b5 (N (H (G b4))) (G (H (F f2)))) (I T3 (I bK a4)) (N (O (G v8)))
lemma bN:V 783999022 dq 9:=Z (N (F (E (E d4)))) Bn
lemma bO:V nd dq 10:=e4 (N (G x3)) (I bN a4) (O (O (G v8)))
lemma bP:V nd eb 10:=Z (O (F (E (E d4)))) bO
lemma bQ:U gu eb 11 [fp,fj,fh]:=b8 (b5 (N (H (G b4))) (H (H (F f2)))) (I Ui (I bP a4)) (N (H v8))
lemma bS:U gz dl 8 []:=b8 (b5 (O (H (G b4))) (E (E (G f2)))) (I Qy a4) (N (O (H v8)))
lemma bT:U gz dm 8 [63]:=b8 (b5 (O (H (G b4))) (F (E (G f2)))) (I M4 a4) (O (O (H v8)))
set_option maxHeartbeats 0 in
lemma Zy:a5 gz pu oz gg 0 0 8 [63,fw] Ft du=true:=by decide +kernel
lemma bU:U gz du 8 [63,fw]:=b8 (b5 (O (H (G b4))) (G (E (G f2)))) a4 Zy
lemma bV:U gz dt 8 [63,fw,fs]:=b8 (b5 (O (H (G b4))) (H (E (G f2)))) a4 (E (E p0))
lemma bW:U gz dp 8 [63,fw,fs,fh]:=b8 (b5 (O (H (G b4))) (E (F (G f2)))) (I Bp a4) (F (E p0))
lemma Zz:a5 gz pu oz gg gm ud 8 [63,fw,fm,fs,fh] Fw a3=true:=by decide +kernel
lemma bX:U gz a3 8 [63,fw,fm,fs,fh]:=b8 (b5 (O (H (G b4))) (F (F (G f2)))) (I (c6 Rv) (I (c6 y8) (I (c6 t0) a4))) Zz
lemma bY:U gz a3 8 [63,fw,fs,fh]:=c4 fm (N (F (E (E a6)))) bW (c0 (G (E (E d4))) bX)
lemma bZ:U gz a3 8 [63,fw,fs]:=c4 fh (O (G (G (G b7)))) bV (c0 (N (H (E (E d4)))) bY)
lemma cA:U gz a3 8 [63,fw]:=c4 fs (N (H (E (G b7)))) bU (c0 (O (H (E (E d4)))) bZ)
lemma cB:U gz a3 8 [63]:=c4 fw (N (E (F (E a6)))) bT (c0 (E (F (E d4))) cA)
lemma cC:U gz a3 8 []:=c4 63 (N (H (F (E b7)))) bS (c0 (N (F (F (E d4)))) cB)
lemma Aq:d0 gz 8:=d6 (i6 cC)
lemma Q9:d0 ld 8:=d6 (Z (O (F (F (E d4)))) (c6 Bw))
lemma If:V os dt 9:=Z (G (F (E d4))) Cd
lemma cD:V os dq 9:=Z (N (H (F (E d4)))) If
lemma cE:V io dq 10:=e4 (b5 (N (E (H b4))) (G (F (G f2)))) (I Ct (I cD a4)) (G (E p0))
lemma cF:U io ef 10 []:=u8 [] (a7 (N (G (E (E b7)))) cE)
lemma cG:V 56720621620 eh 8:=Z (O (H (F (E d4)))) Uc
lemma cH:U io eh 10 [fj]:=b8 (b5 (N (E (H b4))) (H (F (G f2)))) (I cG a4) (H (E p0))
lemma Ar:V s5 dl 7:=Z (E (G (E d4))) G4
lemma Ig:V we dl 7:=Z (N (F (G (E d4)))) Ar
lemma cI:V vl dz 9:=e4 (O (G x3)) (I Cm (I (a7 (N (G (F (E a9)))) Cn) (I (a7 (N (H (F (H b7)))) Ig) a4))) (E (F p0))
lemma cJ:U io dz 10 [fj,fh]:=b8 (b5 (N (E (H b4))) (E (G (G f2)))) (I cI a4) (F (F p0))
lemma Ih:V xv ei 7:=Z (O (F (G (E d4)))) B7
lemma cK:U io ei 10 [fj,fh,fq]:=b8 (b5 (N (E (H b4))) (F (G (G f2)))) (I Ih a4) (G (F p0))
set_option maxHeartbeats 0 in
lemma aA:a5 io sk ra kd gw 0x8a2965 10 [fj,fh,fq,fl] Gc dl=true:=by decide +kernel
lemma cL:U io dl 10 [fj,fh,fq,fl]:=b8 (b5 (N (E (H b4))) (G (G (G f2)))) (I (a8 4094 Bh) (I Sh (I Ig (I Ar a4)))) aA
lemma cM:U io dl 10 [fj,fh,fq]:=c4 fl (N (G (H (H a6)))) cK (c0 (G (G (E d4))) cL)
lemma cN:U io dl 10 [fj,fh]:=c4 fq (O (H (E (E b7)))) cJ (c0 (N (H (G (E d4)))) cM)
lemma cO:U io dl 10 [fj]:=c4 fh (N (F (H (H c5)))) cH (c0 (N (G (E (G c5)))) cN)
lemma cP:U io dl 10 []:=c4 fj (N (F (H (H a6)))) cF (c0 (O (E (G (F a9)))) cO)
lemma cQ:V io dl 10:=i6 cP
lemma Ii:V vn dl 10:=Z (O (H (G (E d4)))) cQ
lemma cR:U gu dl 11 [fp,fj,fh,fl]:=b8 (b5 (N (H (G b4))) (H (G (G f2)))) (I (a8 4094 L6) (I (a8 4094 G8) (I (a8 4094 Aq) (I (a8 4094 Q9) (I (a8 4094 w9) (I Ii a4)))))) (H (F p0))
lemma cS:U gu a3 11 [63,fp,fj,fh,fl]:=b8 (b5 (N (H (G b4))) (E (H (G f2)))) (I (c6 L6) (I (c6 G8) (I (c6 Aq) (I (c6 Q9) (I (c6 w9) a4))))) (E (G p0))
lemma cT:U gu a3 11 [fp,fj,fh,fl]:=c4 63 (N (H (F (E b7)))) cR (c0 (E (H (E d4))) cS)
lemma cU:U gu a3 11 [fp,fj,fh]:=c4 fl (N (H (H (E b7)))) bQ (c0 (N (F (H (E d4)))) cT)
lemma cV:U gu a3 11 [fj,fh]:=c4 fp (N (E (H (E b7)))) bM (c0 (O (F (E (G c5)))) cU)
lemma cW:U gu a3 11 [fh]:=c4 fj (N (F (H (E b7)))) qf (c0 (N (H (F (F a6)))) cV)
lemma cX:U gu a3 11 []:=c4 fh (O (G (G (G b7)))) qe (c0 (N (H (E (F a9)))) cW)
lemma R0:d0 gu 11:=d6 (i6 cX)
lemma cY:V gb dm 9:=e4 (b5 (O (E (H b4))) (F (H (G f2)))) (I Ug a4) (F (G p0))
lemma cZ:V gb dn 9:=e4 (b5 (O (E (H b4))) (G (H (G f2)))) (I U0 a4) (G (G p0))
lemma A9:V 2860 dl 4:=Z (O (F (H (E d4)))) t1
lemma Ij:V ry eh 7:=Z (G (H (E d4))) L2
lemma dB:U gb eh 9 []:=b8 (b5 (O (E (H b4))) (H (H (G f2)))) (I (a7 (O (E (H (H c5)))) q2) (I (a8 3838 t0) (I (a7 (O (E (H (H c5)))) x4) (I (a7 (O (E (H (H c5)))) q1) (I (a7 (O (E (H (H c5)))) A9) (I Ij a4)))))) (H (G p0))
lemma dC:U gb ei 9 [fh]:=b8 (b5 (O (E (H b4))) (E (E (H f2)))) (I (a7 (N (H (H (E d4)))) q2) (I (a8 2046 t0) (I (a7 (N (H (H (E d4)))) x4) (I (a7 (N (H (H (E d4)))) q1) (I (a7 (N (H (H (E d4)))) A9) (I Ih a4)))))) (E (H p0))
lemma dD:U gb ef 9 [fh,fl]:=b8 (b5 (O (E (H b4))) (F (E (H f2)))) (I (a7 (O (F (E (E b7)))) q2) (I (a8 3966 t0) (I (a7 (O (F (E (E b7)))) x4) (I (a7 (O (F (E (E b7)))) q1) (I (a7 (O (F (E (E b7)))) A9) (I (a7 (N (G (E (E b7)))) B6) a4)))))) (F (H p0))
lemma dE:U gb em 9 [fj,fh,fl]:=b8 (b5 (O (E (H b4))) (G (E (H f2)))) (I (a7 (N (E (H (H c5)))) q2) (I (a8 3582 t0) (I (a7 (N (E (H (H c5)))) x4) (I (a7 (N (E (H (H c5)))) q1) (I (a7 (N (E (H (H c5)))) A9) (I (a7 (O (E (F (E c5)))) T6) a4)))))) (G (H p0))
lemma dF:U gb dl 9 [fj,fh,fk,fl]:=b8 (b5 (O (E (H b4))) (H (E (H f2)))) (I q2 (I (a8 4094 t0) (I x4 (I q1 (I A9 a4))))) (H (H p0))
lemma dG:U gb dl 9 [fj,fh,fl]:=c4 fk (N (E (E (E b7)))) dE (c0 (O (H (H (E d4)))) dF)
lemma dH:U gb dl 9 [fh,fl]:=c4 fj (N (F (H (H a6)))) dD (c0 (N (F (E (F a9)))) dG)
lemma dI:U gb dl 9 [fh]:=c4 fl (N (G (H (H a6)))) dC (c0 (N (G (E (F a9)))) dH)
lemma Ik:U gb dl 9 []:=c4 fh (N (F (H (H c5)))) dB (c0 (N (H (E (F a9)))) dI)
lemma dJ:V gb dl 9:=i6 Ik
lemma As:d0 mo 7:=d6 (Z (E (E (F d4))) (c6 B4))
lemma dK:d0 ry 5:=d6 (Z (N (F (E (F d4)))) (c6 U4))
set_option maxHeartbeats 0 in
lemma aB:a5 gb mm mq fz 2080 2147 9 [63,4032,fw,fm] Gm dt=true:=by decide +kernel
lemma dL:U gb dt 9 [63,4032,fw,fm]:=b8 (b5 (O (E (H b4))) (E (F (H f2)))) (I (a8 3839 y8) (I (a8 3839 As) a4)) aB
lemma dM:V 30534534912 ev 6:=Z (O (F (E (F d4)))) Cm
lemma dN:U it ev 9 []:=b8 (b5 (N (F (H b4))) (F (F (H f2)))) (I (a7 (G (E (F d4))) U1) (I dM a4)) (E (E p3))
set_option maxHeartbeats 0 in
lemma aC:a5 it sl rh fr 2080 2274 9 [fq] Go eo=true:=by decide +kernel
lemma dP:U it eo 9 [fq]:=b8 (b5 (N (F (H b4))) (G (F (H f2)))) (I (a7 (N (H (E (F d4)))) Cp) (I (a8 3837 B2) a4)) aC
lemma dQ:V 755161920 ek 8:=Z (O (H (E (F d4)))) Bg
lemma dR:V 15267267470 eg 8:=Z (E (F (F d4))) dQ
lemma dS:U it eg 9 [fh,fq]:=b8 (b5 (N (F (H b4))) (H (F (H f2)))) (I dR a4) (F (E p3))
lemma dT:V pm ez 7:=Z (N (F (F (F d4)))) W1
lemma dU:U it ez 9 [fj,fh,fq]:=b8 (b5 (N (F (H b4))) (E (G (H f2)))) (I dT a4) (G (E p3))
set_option maxHeartbeats 0 in
lemma aD:a5 it sl rh fr gm 0x22923 9 [fj,fh,fk,fq] Gr dn=true:=by decide +kernel
lemma dV:U it dn 9 [fj,fh,fk,fq]:=b8 (b5 (N (F (H b4))) (F (G (H f2)))) (I (a8 4093 B2) (I K8 (I Cp a4))) aD
lemma dW:U it dn 9 [fj,fh,fq]:=c4 fk (N (G (H (F a6)))) dU (c0 (O (F (F (F d4)))) dV)
lemma dX:U it dn 9 [fh,fq]:=c4 fj (N (F (H (F a6)))) dS (c0 (G (F (F d4))) dW)
lemma dY:U it dn 9 [fq]:=c4 fh (O (F (H (F a6)))) dP (c0 (N (H (F (F d4)))) dX)
lemma dZ:U it dn 9 []:=c4 fq (O (G (H (F a6)))) dN (c0 (N (F (E (H a9)))) dY)
lemma eA:V it dn 9:=i6 dZ
lemma At:V su dt 9:=Z (O (H (F (F d4)))) eA
lemma eB:V 32220120990 dt 9:=Z (E (G (F d4))) At
lemma eC:V py dt 9:=Z (N (F (G (F d4)))) U3
lemma Im:V gb dp 9:=Z (O (F (G (F d4)))) dJ
lemma fL:U gb dp 9 [63]:=u8 [63] Im
lemma fM:U gb dm 9 [63,fm]:=u8 [63,fm] cY
lemma fN:U gb dn 9 [63,fw,fm]:=u8 [63,fw,fm] cZ
set_option maxHeartbeats 0 in
lemma aJ:a5 gb mm mq fz gm 0x238e0 9 [] Hc dv=true:=by decide +kernel
lemma fP:V gb dv 9:=e4 (b5 (O (E (H b4))) (G (G (H f2)))) (I T6 (I (a8 3583 F6) (I (a8 3583 y4) a4))) aJ
lemma fQ:U gb dv 9 [63,4032,fw,fm,fh]:=u8 [63,4032,fw,fm,fh] fP
lemma J9:V gb dq 9:=e4 (b5 (O (E (H b4))) (H (G (H f2)))) (I W3 (I Cz (I B6 a4))) (H (E p3))
lemma fR:U gb dq 9 [63,4032,fw,fm,fh,fk]:=u8 [63,4032,fw,fm,fh,fk] J9
set_option maxHeartbeats 0 in
lemma aK:a5 gb mm mq fz iy 0x248e38e3861 9 [63,4032,fw,fm,fj,fh,fk] Hd a3=true:=by decide +kernel
lemma fS:U gb a3 9 [63,4032,fw,fm,fj,fh,fk]:=b8 (b5 (O (E (H b4))) (E (H (H f2)))) (I (c6 Rq) (I (c6 As) (I (c6 t0) (I (c6 y4) (I (c6 F6) (I (c6 dK) (I (c6 R9) a4))))))) aK
lemma fT:U gb a3 9 [63,4032,fw,fm,fh,fk]:=c4 fj (N (F (H (E b7)))) fR (c0 (G (G (F d4))) fS)
lemma fU:U gb a3 9 [63,4032,fw,fm,fh]:=c4 fk (N (H (G (E b7)))) fQ (c0 (N (H (G (F d4)))) fT)
lemma fV:U gb a3 9 [63,4032,fw,fm]:=c4 fh (O (G (G (G b7)))) dL (c0 (O (H (G (F d4)))) fU)
lemma fW:U gb a3 9 [63,fw,fm]:=c4 4032 (N (G (E (E a6)))) fN (c0 (E (H (F d4))) fV)
lemma fX:U gb a3 9 [63,fm]:=c4 fw (N (E (F (E a6)))) fM (c0 (N (F (H (F d4)))) fW)
lemma fY:U gb a3 9 [63]:=c4 fm (N (F (E (E a6)))) fL (c0 (O (F (H (F d4)))) fX)
lemma fZ:U gb a3 9 []:=c4 63 (N (H (F (E b7)))) Ik (c0 (N (F (F (E d4)))) fY)
lemma Au:d0 gb 9:=d6 (i6 fZ)
abbrev Fb:=m1 c8 kf Gs dt
abbrev Zq:=A6 c8 kf md fv rr
abbrev aU:List i1:=[⟨0,Nat.sub 0x9249249258a58e3 (f8 Fb),Fb⟩]
lemma aE:aU.all (Zq 14)=true:=by decide +kernel
lemma eD:U c8 dt 14 dt:=D7 (b5 (O (F (H b4))) (F (H (H f2)))) (I (a8 3839 V1) (I (a8 3839 Cq) (I (a8 3839 L5) (I (a8 3839 R0) (I G6 (I eB (I eC (I At (I If (I (a8 3839 Au) a4)))))))))) aE
lemma eE:U c8 el 14 el:=g9 g7 h7 (G (H (F d4))) Sv
lemma R1:V tk dq 9:=Z (N (H (H (F d4)))) Bm
lemma K0:V sd dq 9:=Z (O (H (H (F d4)))) Rp
lemma K1:V xf dq 4:=Z (E (E (G d4))) Qu
lemma eF:U iq eu 11 []:=b8 (b5 (N (G (H b4))) (G (H (H f2)))) (I (a7 (N (F (E (G d4)))) B6) (I (a7 (N (F (E (G d4)))) H0) (I (a7 (N (F (E (G d4)))) R1) (I (a7 (N (F (E (G d4)))) J9) (I (a7 (N (F (E (G d4)))) K0) (I (a7 (N (F (E (G d4)))) D2) (I Qi (I (a7 (N (F (E (G d4)))) D1) (I (a7 (N (F (E (G d4)))) K1) (I (a8 3951 y8) (I (a7 (O (F (F (G a9)))) N2) a4))))))))))) (E (F p3))
lemma Il:V kq ef 7:=Z (O (F (E (G d4)))) M8
lemma eG:U iq ef 11 [fm]:=b8 (b5 (N (G (H b4))) (H (H (H f2)))) (I (a7 (N (G (E (E b7)))) B6) (I (a7 (N (G (E (E b7)))) H0) (I (a7 (N (G (E (E b7)))) R1) (I (a7 (N (G (E (E b7)))) J9) (I (a7 (N (G (E (E b7)))) K0) (I (a7 (N (G (E (E b7)))) D2) (I (a7 (N (G (E (E b7)))) M9) (I (a7 (N (G (E (E b7)))) D1) (I (a7 (N (G (E (E b7)))) K1) (I Il (I (a8 3966 y8) (I (a7 (O (F (E (E b7)))) G9) a4)))))))))))) (F (F p3))
lemma eH:U iq eg 11 [63,fm]:=b8 (b5 (N (G (H b4))) (E (E l6))) (I (a7 (O (G (G (F a6)))) B6) (I (a7 (O (G (G (F a6)))) H0) (I (a7 (O (G (G (F a6)))) R1) (I (a7 (O (G (G (F a6)))) J9) (I (a7 (O (G (G (F a6)))) K0) (I (a7 (O (G (G (F a6)))) D2) (I (a7 (O (G (G (F a6)))) M9) (I (a7 (O (G (G (F a6)))) D1) (I (a7 (O (G (G (F a6)))) K1) (I (a7 (G (E (G d4))) U0) (I (a8 3965 y8) (I (a7 (G (E (G d4))) U1) a4)))))))))))) (G (F p3))
lemma eI:U iq dw 11 [63,4032,fm]:=b8 (b5 (N (G (H b4))) (N (F (E l6)))) (I (a7 (O (F (H (E a9)))) B6) (I (a7 (O (F (H (E a9)))) H0) (I (a7 (O (F (H (E a9)))) R1) (I (a7 (O (F (H (E a9)))) J9) (I (a7 (O (F (H (E a9)))) K0) (I (a7 (O (F (H (E a9)))) D2) (I (a7 (O (F (H (E a9)))) M9) (I (a7 (O (F (H (E a9)))) D1) (I (a7 (O (F (H (E a9)))) K1) (I Bg (I V8 a4))))))))))) (H (F p3))
set_option maxHeartbeats 0 in
lemma aG:a5 iq ti ua ga ic 0x258618a4926922 11 [63,4032,fw,fm] Gy dq=true:=by decide +kernel
lemma eJ:U iq dq 11 [63,4032,fw,fm]:=b8 (b5 (N (G (H b4))) (O (F (E l6)))) (I B6 (I D2 (I K1 (I M9 (I D1 (I Ct (I K0 (I H0 (I (a8 3967 y8) a4))))))))) aG
lemma eK:U iq dq 11 [63,4032,fm]:=c4 fw (O (E (E (F c5)))) eI (c0 (N (H (E (G d4)))) eJ)
lemma eL:U iq dq 11 [63,fm]:=c4 4032 (O (E (F (F c5)))) eH (c0 (O (H (E (G d4)))) eK)
lemma eM:U iq dq 11 [fm]:=c4 63 (E (F (G d4))) eG (c0 (N (F (F (G d4)))) eL)
lemma eN:U iq dq 11 []:=c4 fm (O (H (E (F c5)))) eF (c0 (O (F (E (F b7)))) eM)
lemma R2:V iq dq 11:=i6 eN
lemma eO:U c8 eu 14 eu:=g9 g7 h7 (O (F (F (G d4)))) (a7 (N (F (E (G d4)))) R2)
lemma eP:U c8 ea 14 ea:=g9 g7 h7 (G (F (G d4))) (a7 (N (F (G (E a6)))) K9)
lemma eQ:U c8 dw 14 dw:=g9 g7 h7 (N (H (F (G d4)))) Sk
lemma eR:U c8 eg 14 eg:=g9 g7 h7 (O (H (F (G d4)))) (a7 (O (G (G (F a6)))) R2)
lemma eS:U c8 ef 14 ef:=g9 g7 h7 (E (G (G d4))) (a7 (N (G (E (E b7)))) R2)
lemma eT:U c8 dq 14 dq:=g9 g7 h7 (N (F (G (G d4)))) R2
lemma eU:U c8 fb 14 fb:=g9 g7 h7 (O (F (G (G d4)))) (a7 (N (E (F (G c5)))) Cs)
lemma eV:U c8 et 14 et:=g9 g7 h7 (G (G (G d4))) (a7 (N (E (G (G a9)))) R8)
lemma eW:U c8 dx 14 dx:=g9 g7 h7 (N (H (G (G d4)))) M1
lemma eX:U c8 ek 14 ek:=g9 g7 h7 (O (H (G (G d4)))) Sl
lemma eY:V jl ey 9:=Z (E (H (G d4))) M1
lemma eZ:U c8 ey 14 ey:=g9 g7 h7 (N (F (H (G d4)))) eY
lemma fB:V jl ej 9:=Z (O (F (H (G d4)))) M1
lemma fC:U c8 ej 14 ej:=g9 g7 h7 (G (H (G d4))) fB
lemma fD:V rj ds 9:=Z (N (H (H (G d4)))) Bk
abbrev Fc:=m1 c8 kf Gz ds
abbrev Zr:=A6 c8 kf md fv jq
abbrev aV:List i1:=[⟨0,Nat.sub 0x9269a78e38e4 (f8 Fc),Fc⟩]
set_option maxHeartbeats 0 in
lemma aH:aV.all (Zr 14)=true:=by decide +kernel
lemma fE:U c8 ds 14 ds:=D7 (b5 (O (F (H b4))) (G (E l6))) (I Ie (I (a8 4031 B5) (I Ta (I (a8 4031 U6) (I U7 (I (a8 4031 Bu) (I Tb (I fD a4)))))))) aH
lemma fF:U c8 du 14 du:=g9 g7 h7 (O (H (H (G d4)))) Cs
lemma fG:V rc dp 8:=Z (E (E (H d4))) T7
abbrev Fd:=m1 c8 kf Ha dp
abbrev Zs:=A6 c8 kf md fv gf
abbrev aW:List i1:=[⟨0,Nat.sub 0x258a5924 (f8 Fd),Fd⟩]
lemma aI:aW.all (Zs 14)=true:=by decide +kernel
lemma fH:U c8 dp 14 dp:=D7 (b5 (O (F (H b4))) (N (H (E l6)))) (I Im (I Tf (I M5 (I (a8 4079 R0) (I fG a4))))) aI
lemma fI:U c8 dr 14 dr:=g9 g7 h7 (N (F (E (H d4)))) K9
lemma fJ:V vz dm 12:=e4 (N (H x3)) (I Sm a4) (E (G p3))
lemma fK:U c8 dm 14 dm:=g9 g7 h7 (O (F (E (H d4)))) fJ
abbrev Fe:=m1 c8 kf He dn
abbrev Zt:=A6 c8 kf md fv ii
abbrev aX:List i1:=[⟨0,Nat.sub 0x8e49638e4 (f8 Fe),Fe⟩]
lemma aL:aX.all (Zt 14)=true:=by decide +kernel
lemma gA:U c8 dn 14 dn:=D7 (b5 (O (F (H b4))) (O (H (E l6)))) (I (a8 4093 Au) (I (a8 4093 U6) (I (a8 4093 V1) (I Rd (I Id (I Sz a4)))))) aL
lemma gB:V 15267324814 dl 9:=Z (G (E (H d4))) Ap
lemma gC:V 755159085 ei 8:=Z (N (H (E (H d4)))) Sd
lemma gD:U jh ei 9 []:=b8 (b5 (O (G (H b4))) (E (F l6))) (I gC a4) (F (G p3))
lemma gE:V lv em 7:=Z (O (H (E (H d4)))) L2
lemma gF:U jh em 9 [fl]:=b8 (b5 (O (G (H b4))) (N (F (F l6)))) (I gE a4) (G (G p3))
lemma gG:U jh eh 9 [fk,fl]:=b8 (b5 (O (G (H b4))) (O (F (F l6)))) (I Ij a4) (H (G p3))
lemma gH:V lv ej 7:=Z (E (F (H d4))) L2
lemma gI:U jh ej 9 [fh,fk,fl]:=b8 (b5 (O (G (H b4))) (N (G (F l6)))) (I gH a4) (E (H p3))
set_option maxHeartbeats 0 in
lemma aM:a5 jh tr uh fr gm 0x21924 9 [fp,fh,fk,fl] Hj dl=true:=by decide +kernel
lemma gJ:U jh dl 9 [fp,fh,fk,fl]:=b8 (b5 (O (G (H b4))) (O (G (F l6)))) (I Bl (I A9 (I D3 a4))) aM
lemma gK:U jh dl 9 [fh,fk,fl]:=c4 fp (N (H (H (H a6)))) gI (c0 (N (F (F (H d4)))) gJ)
lemma gL:U jh dl 9 [fk,fl]:=c4 fh (N (F (H (H c5)))) gG (c0 (N (E (F (H c5)))) gK)
lemma gM:U jh dl 9 [fl]:=c4 fk (N (E (E (E b7)))) gF (c0 (N (F (F (H c5)))) gL)
lemma gN:U jh dl 9 []:=c4 fl (N (G (H (H a6)))) gD (c0 (O (G (E (H a6)))) gM)
lemma gO:V jh dl 9:=i6 gN
lemma In:V ng ej 6:=Z (O (F (F (H d4)))) Se
lemma gP:U jx ej 8 []:=b8 (b5 (N (F (G b4))) (N (H (F l6)))) (I (a7 (G (F (H d4))) t1) (I In a4)) (F (H p3))
lemma gQ:U jx dl 8 [fp]:=b8 (b5 (N (F (G b4))) (O (H (F l6)))) (I t1 a4) (G (H p3))
lemma gR:U jx dl 8 []:=c4 fp (N (H (H (H a6)))) gP (c0 (N (H (F (H d4)))) gQ)
lemma Io:V jx dl 8:=i6 gR
lemma gS:V mo eh 8:=Z (O (H (F (H d4)))) Sg
lemma gT:U jr eh 9 []:=b8 (b5 (N (H (H b4))) (E (G l6))) (I gS a4) (H (H p3))
lemma gU:U jr ef 9 [fh]:=b8 (b5 (N (H (H b4))) (N (F (G l6)))) (I Il a4) (N (E y3))
lemma gV:U jr ej 9 [fj,fh]:=b8 (b5 (N (H (H b4))) (O (F (G l6)))) (I (a7 (G (F (H d4))) Br) (I (a7 (G (F (H d4))) D3) (I In a4))) (O (E y3))
set_option maxHeartbeats 0 in
lemma aO:a5 jr vd ve fr gf 0x218a4923 9 [fp,fj,fh] Hp dl=true:=by decide +kernel
lemma gW:U jr dl 9 [fp,fj,fh]:=b8 (b5 (N (H (H b4))) (G (G l6))) (I (a8 4094 y8) (I t1 (I B0 (I q2 (I D3 a4))))) aO
lemma gX:U jr dl 9 [fj,fh]:=c4 fp (N (H (H (H a6)))) gV (c0 (O (F (E (G c5)))) gW)
lemma gY:U jr dl 9 [fh]:=c4 fj (N (F (H (H a6)))) gU (c0 (N (H (F (F a6)))) gX)
lemma gZ:U jr dl 9 []:=c4 fh (N (F (H (H c5)))) gT (c0 (N (H (E (F a9)))) gY)
lemma Ip:V jr dl 9:=i6 gZ
lemma hE:V xx dl 10:=e4 (N (O (H x3))) (I q2 (I D3 (I Br (I Io (I B0 (I (a8 4094 y8) (I Ip a4))))))) (N (F y3))
lemma hH:d0 59993190455 11:=d6 (Z (E (G (H d4))) (c6 R0))
lemma hI:V 630456357 eb 6:=Z (N (F (G (H d4)))) q1
lemma F5:d0 nq 8:=d6 (Z (O (F (G (H d4)))) (c6 L4))
lemma Av:d0 sv 8:=d6 (Z (G (G (H d4))) (c6 F5))
lemma hJ:d0 65446874880 8:=d6 (Z (N (H (G (H d4)))) (c6 Bw))
lemma hQ:d0 vh 9:=w6 (O (O (H x3))) (I hJ (I F5 a4)) (O (F y3))
set_option maxHeartbeats 0 in
lemma aP:a5 gq ol nr gv ii 0x9a6862920 11 [] Hs eb=true:=by decide +kernel
lemma hU:U gq eb 11 []:=b8 (b5 (O (H (H b4))) (N (H (G l6)))) (I (a8 2047 B5) (I hI (I (a8 2047 Av) (I (a8 2047 hQ) (I Rf (I (a8 2047 Bh) a4)))))) aP
lemma hV:V py en 9:=Z (O (H (G (H d4)))) Ip
lemma hW:U gq en 11 [fl]:=b8 (b5 (O (H (H b4))) (O (H (G l6)))) (I hV (I (a8 3071 B5) a4)) (N (G y3))
lemma hX:V 31632656192 dv 9:=Z (E (H (H d4))) Rl
lemma hY:U gq dv 11 [fq,fl]:=b8 (b5 (O (H (H b4))) (E (H l6))) (I So (I hX a4)) (O (G y3))
lemma hZ:U gq dt 11 [fk,fq,fl]:=b8 (b5 (O (H (H b4))) (N (F (H l6)))) (I G6 (I At a4)) (N (H y3))
lemma iA:V rc ds 8:=Z (N (F (H (H d4)))) G6
lemma iB:U gq ds 11 [fh,fk,fq,fl]:=b8 (b5 (O (H (H b4))) (O (F (H l6)))) (I iA (I (a8 4031 B5) a4)) (N (O (H y3)))
set_option maxHeartbeats 0 in
lemma aQ:a5 gq ol nr gv jq 0x9a49658a28a0 11 [fp,fh,fk,fq,fl] Hx dl=true:=by decide +kernel
lemma iC:U gq dl 11 [fp,fh,fk,fq,fl]:=b8 (b5 (O (H (H b4))) (N (G (H l6)))) (I (a8 4094 B5) (I (a8 4094 F5) (I (a8 4094 Av) (I (a8 4094 Q9) (I (a8 4094 T8) (I (a8 4094 U4) (I (a8 4094 By) (I A9 a4)))))))) aQ
lemma iD:U gq a3 11 [63,fp,fh,fk,fq,fl]:=b8 (b5 (O (H (H b4))) (O (G (H l6)))) (I (c6 B5) (I (c6 F5) (I (c6 Av) (I (c6 Q9) (I (c6 T8) (I (c6 U4) (I (c6 By) a4))))))) (O (O (H y3)))
lemma iE:U gq a3 11 [fp,fh,fk,fq,fl]:=c4 63 (N (H (F (E b7)))) iC (c0 (O (F (H (H d4)))) iD)
lemma iH:U gq a3 11 [fh,fk,fq,fl]:=c4 fp (N (E (H (E b7)))) iB (c0 (N (G (H (H d4)))) iE)
lemma iI:U gq a3 11 [fk,fq,fl]:=c4 fh (O (G (G (G b7)))) hZ (c0 (O (G (H (H d4)))) iH)
lemma iJ:U gq a3 11 [fq,fl]:=c4 fk (N (H (G (E b7)))) hY (c0 (N (H (E (E b7)))) iI)
lemma iK:U gq a3 11 [fl]:=c4 fq (N (G (H (E b7)))) hW (c0 (N (E (F (E b7)))) iJ)
lemma iM:U gq a3 11 []:=c4 fl (N (H (H (E b7)))) hU (c0 (O (G (E (H a6)))) iK)
lemma iN:d0 gq 11:=d6 (i6 iM)
lemma iO:d0 59993190400 10:=d6 (Z (N (H (H (H d4)))) (c6 L6))
lemma iP:d0 27917395610 6:=d6 (Z (O (H (H (H d4)))) (c6 u9))
abbrev Ff:=m1 c8 kf Hz dl
abbrev Zu:=A6 c8 kf md fv mx
abbrev aY:List i1:=[⟨0,Nat.sub xg (f8 Ff),Ff⟩]
set_option maxHeartbeats 0 in
lemma aR:aY.all (Zu 14)=true:=by decide +kernel
lemma iQ:U c8 dl 14 dl:=D7 (b5 (O (F (H b4))) (N (H (H l6)))) (I gB (I Ap (I U3 (I hE (I Ii (I (a8 4094 hH) (I (a8 4094 iN) (I Ar (I (a8 4094 U2) (I (a8 4094 G8) (I Io (I (a8 4094 F5) (I G9 (I A9 (I Bl (I gO a4)))))))))))))))) aR
abbrev Fg:=m1 c8 kf Ia (B 4095)
abbrev Zv:=A6 c8 kf md fv iw
abbrev Ao:List i1:=[⟨0,Nat.sub ru (f8 Fg),Fg⟩]
abbrev J5:=Ao.flatMap (fun s=>u5 c8 fv iw 13 (true,s))
abbrev J4:=Ez c8 kf md fv iw 13
set_option maxHeartbeats 0 in
lemma Zc:(J5.take 8).all (J4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zd:((J5.drop 8).take 5).all (J4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ze:((J5.drop 13).take 12).all (J4)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zf:(J5.drop 25).all (J4)=true:=by decide +kernel
lemma Zn:J5.all (J4)=true:=Up Zc (Uq Zd (Uq Ze Zf))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aS:Ao.all (Zv 14)=true:=Dl c8 kf md fv iw 11 Ao (by decide +kernel) Zn
lemma iR:U c8 (B 4095) 14 (B 4095):=D7 (b5 (O (F (H b4))) (O (H (H l6)))) (I (a8 4095 Au) (I (a8 4095 B5) (I (a8 4095 U6) (I (a8 4095 Bu) (I (a8 4095 U2) (I (a8 4095 M0) (I (a8 4095 As) (I (a8 4095 B4) (I (a8 4095 Rz) (I (a8 4095 B3) (I (a8 4095 Sc) (I (a8 4095 T8) (I (a8 4095 Cr) (I (a8 4095 iP) (I (a8 4095 V1) (I (a8 4095 R0) (I (a8 4095 Ro) (I (a8 4095 Cq) (I (a8 4095 Rr) (I (a8 4095 iO) (I (a8 4095 Rx) (I (a8 4095 Bx) (I (a8 4095 Ti) (I (a8 4095 S0) (I (a8 4095 Bz) (I (a8 4095 Aq) (I (a8 4095 F5) (I (a8 4095 Sb) (I (a8 4095 L4) a4))))))))))))))))))))))))))))) aS
abbrev Ym:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yq:d8 c8 g4 md fv 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xn:(u0 fv 0 0 14 [] c8 (m1 c8 g4 [] a3)).all (fun s=>Ym.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:d0 c8 14:=Xp Yq g7 Xn (I nZ (I oA (I tV (I tW (I tX (I uA (I uB (I uC (I uD (I uJ (I uW (I uX (I uY (I uZ (I vA (I vF (I vG (I vH (I vI (I vJ (I vK (I zU (I zV (I zW (I zX (I zZ (I qb (I eD (I eE (I eO (I eP (I eQ (I eR (I eS (I eT (I eU (I eV (I eW (I eX (I eZ (I fC (I fE (I fF (I fH (I fI (I fK (I gA (I iQ (I iR a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ah g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6314802653:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j7 c8 (Cu c8) (g5 y0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ys i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 y0 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 y0 i=c8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Xv Ex (Nat.le_of_not_lt h))
 have hfin:g5 (J3 C.gates y0) C.output=g4:=by
  rw [← Yr,g5,Ya,List.map_map]
  congr 1;unfold y0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=P4 (nu2:=1) (Yb C.gates hF H7.1 H7.2.1 12 y0 (Cu c8) Ex Zj hinv C.output hfin) hs (by rw [Ux];exact hN)
 rw [← H7.2.2] at hb
 exact Xr hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Zw (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6314802653:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124802__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Aj:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[5,7]⟩,⟨.or,[2,8]⟩,⟨.or,[0,12]⟩,⟨.or,[1,6]⟩,⟨.or,[12,13]⟩,⟨.or,[4,9]⟩,⟨.and,[15,17]⟩,⟨.or,[16,18]⟩,⟨.or,[10,17]⟩,⟨.or,[15,20]⟩,⟨.and,[19,20]⟩,⟨.and,[13,14]⟩,⟨.or,[21,23]⟩,⟨.not,[22]⟩,⟨.and,[24,25]⟩],26⟩
theorem Zp:PEqualNP.MetaComplexity.FanInTwo Aj:=by
 intro g hg
 simp only [Aj,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124802__k15_aux
open PEqualNP.Outside.V_meta_124802__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124802__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6314802653 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6314802653 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Aj, Zp, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Zw C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
