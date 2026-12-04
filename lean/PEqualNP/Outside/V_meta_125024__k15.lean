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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.V_meta_125024__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, and_self → BP, or_eq_false_iff → BQ, toNat_true → BR, or_true → CD
open List renaming rec → AD, singleton_append → AF, toFinset_cons → AH, range → AI, eq_nil_of_length_eq_zero → AJ, reverse_append → AL, append_nil → AN, reverse_perm → AO, reverse_reverse → AQ, any_map → AR, Perm → AW, any_eq_false → AX, getD_cons_zero → BC, getD_cons_succ → BD, map_append → BF, append_of_mem → BG, getElem?_eq_none → BJ, mem_append_right → BK, mem_flatMap → BL, filter_cons → BM, reverse_nil → BN, perm_middle → BO, reverse → BU, mem_singleton → BW, getElem?_map → CA
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AP, testBit_mod_two_pow → AT, testBit_div_two_pow → AU, succ_lt_succ → BB, testBit_shiftRight → BH, le_succ_of_le → BX, pow_mul → BY, zero_or → BZ, xor_assoc → CB, mul → CC, pow → CE
open Finset renaming insert_eq_of_mem → AK, disjoint_empty_right → AM, union_subset_union_right → AS, mem_image_of_mem → AV, filter_insert → AY, singleton_injective → AZ, mem_union → BA, empty_subset → BE, insert_erase → BS, notMem_empty → BT, insert_comm → BV
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(AB=AC)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=AC)=(a=AC\/b=AC):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=AC)↔(a=AC/\b=AC):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=AC)=(a=AC/\b=AC):=Bool.and_eq_true a b
lemma ai:(!AC)=AB:=rfl
lemma aj:(!AB)=AC:=rfl
lemma ak(b:Bool):(AC&&b)=b:=Bool.true_and b
lemma al(b:Bool):(AB&&b)=AB:=Bool.false_and b
lemma an(b:Bool):(AC||b)=AC:=Bool.true_or b
lemma ao(b:Bool):(AB||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&AC)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=AB:=rfl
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
lemma br(b:Bool):(b&&AB)=AB:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AC)↔∀x∈l,p x=AC:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AC↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=AC↔∃x∈l,p x=AC:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AC:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=AC)=(b=AB):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=AB:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma ct(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cu{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cw{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cx{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cy{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cz{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma da{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma db{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma dc{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dd{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma de{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma df{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma dg{b:Bool}:b=AB↔b≠AC:=Bool.eq_false_iff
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
def n4:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def Jj (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t8 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Jj bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t8 bop uop AB s z s'/\i9 nu zs s') \/
   (0 < nu/\t8 bop uop AC s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma H7 {k d nu2:ℕ} {av:ad α} (h:k9 bop uop goal k d av) (f:d<=nu2) :
  k9 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma Q2 {k n d nu2:ℕ} {av:ad α} (h:k9 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k9 bop uop goal n nu2 av:=by
 have h1:k9 bop uop goal k nu2 av:=H7 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma L8 {k nu:ℕ} {av1 av2:ad α} (h:k9 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k9 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Bs {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Hy {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:k9 bop uop goal m mn av) :
  k9 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using H7 (L8 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Hk {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Hm {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n4 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Hn {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n4 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AG un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Hi {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:t8 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Bs (Hm hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Bs (Hn hr ha hz) (ce z e)
lemma Hj {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Hw {k nu:ℕ} {av:ad α} (h:k9 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,BX e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BX e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AK hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cv.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BS g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BX e,t,sub,Hj i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AK hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cv.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BS g] using i
lemma Hd {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k9 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact de goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,L8 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,L8 hb f⟩)
lemma p9 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma aM (D:α->Prop) (hd:D goal)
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
lemma aO (D:α->Prop) (hd:D goal)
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
lemma Ca (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p9 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p9 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def Q0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Jj bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def o2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (Q0 bop uop AB ls s z s'/\o2 nu z zs s') \/
   (0 < nu/\Q0 bop uop AC ls s z s'/\o2 (nu - 1) z zs s')
variable {bop uop goal}
lemma p4 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:o2 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma aV {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:o2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  o2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p9 (p4 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p9 (p4 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma cE {k j:ac} {s0 s1 i7:ad ℕ} {z1 z2:ℕ}
  (h1:t8 bop uop k s0 z1 s1) (h2:t8 bop uop j s1 z2 i7)
  (v:¬ Q0 bop uop j z1 s1 z2 i7) :
  (∃ s' ⊆ s0,t8 bop uop k s' z1 i7) \/
  (z2 < z1/\∃ sm,t8 bop uop j s0 z2 sm/\t8 bop uop k sm z1 i7):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cz (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BS q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cw hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact AS cr
   . intro hm;exact i (hs0 ▸ (AS (d ▸ cr)) hm)
   . ext x;simp only[BA,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,BV]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[BA];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (AS (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,BV]
def M9:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\M9 xs ys)
 | _,_=>False
lemma aU (d:W ℕ) {xs ys:W ℕ} (h:M9 xs ys) :
  M9 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma cS:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ M9 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AJ e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AJ h];exact id⟩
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
def v4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t8 bop uop AB s0 z sm/\v4 bop uop un zs sm s) \/
   (0 < un/\t8 bop uop AC s0 z sm/\v4 bop uop (un - 1) zs sm s)
lemma bK {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i7:ad ℕ}
  (h1:v4 bop uop u1 p s0 s1) (h2:v4 bop uop u2 q s1 i7) :
  v4 bop uop (u1+u2) (p++q) s0 i7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma cF {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i7:ad ℕ} {z:ℕ}
  (h1:v4 bop uop un p s0 s1) (h2:t8 bop uop isU s1 z i7) :
  v4 bop uop (un+isU.toNat) (p++[z]) s0 i7:=by
 apply bK h1
 cases isU with
 | false=>exact ⟨i7,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i7,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma aB {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:v4 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma aR {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:v4 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i7:ad ℕ),
   n4 bop uop u un0 e s1->v4 bop uop un1 p s1 i7 ->
   n4 bop uop (u+p.length) (un0+un1) e i7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Hi hr i;have d:=ih (u+1) un0 un1 sm i7 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Hi hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i7 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma aI:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  v4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\v4 bop uop d L f e/\t8 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AB,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AC,0,f,by simp only[BR];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AG _,l,by simpa using i⟩⟩,k⟩
lemma bI {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ M9 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   v4 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   o2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    t8 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    Q0 bop uop n (l.getLastD 0) s z2 d /\
    o2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:Q0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg BU zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      aI prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases cE zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Bs (aR hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BR];omega,o,by simpa using e⟩⟩
       have zr:k9 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Hd w
       have zi:k9 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        H7 (Hy zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Hw zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BR];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BR];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Hj (aB u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:M9 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact aU prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':v4 bop uop (h+n.toNat) (l++[z2]) s0 d:=cF x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma cH {k nu:ℕ} {g:ad ℕ} (h:k9 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,o2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Hw h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  cS t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=bI hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma eO {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma fC {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma V5 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC :=
 eO L f c h1 h2
lemma n1 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC :=
 fC L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma eQ {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma W5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Jc {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=BG hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=BG ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i3 (a b:ℕ):land a b=a&&&b:=rfl
lemma h8 (a b:ℕ):lor a b=a|||b:=rfl
lemma w7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i0 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by
 cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Y5 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma q6 (x:ℕ):c5 x 0=x % 64:=by rw[Y5];simp
lemma q5 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by
 rw[Y5,Y5,Nat.div_div_eq_div_mul,cn,co]
lemma x8 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma q7 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,au,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Bw:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l+c5 y l < 64) ->
  x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[q6] using d 0 (AG L)
  have e:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l hl=>by
   simpa[q5] using d (l+1) (BB hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[q6,q6,q6,g]
    | succ l=>rw[q5,q5,q5,h];exact f l (dd hl)
lemma m5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 y l<=c5 x l) ->
  x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[q6] using g 0 (AG L)
  have d:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l hl=>by
   simpa[q5] using g (l+1) (BB hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[q6] using h 0 (AG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[q5] using h (l+1) (BB hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[q6,q6,q6,f]
  | succ l=>rw[q5,q5,q5,i];exact e l (dd hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def l8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l8 K rest
lemma x6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f9]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AT,AT]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AU,AU,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,AT,AT] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,AU,AU] at h1;rw[hr',ar];exact h1
  rw[e];unfold f9;have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[q6];exact h0
    | succ l=>rw[q5];exact i l (dd hl)
  . intro h;exact ⟨by simpa[q6] using h 0 (AG L),
     fun l hl=>by simpa[q5] using h (l+1) (BB hl)⟩
lemma W7 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l8 K d < 64^d.length /\
  ∀ l < d.length,c5 (l8 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l8;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[q6];simp only[BC];omega
    | succ l =>
     rw[q5];have g:((32+K - p.2)+64*l8 K e)/64=l8 K e:=by omega
     rw[g];simpa[BD] using f l (dd hl)
lemma x5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma De {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Z1 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma cZ {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma bV {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma cG {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma dB {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dJ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o5 n
lemma Ch (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o5;rw[cn,co];omega
lemma P2 (L l:ℕ) (hl:l < L):c5 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o5
  cases l with
  | zero=>rw[q6];omega
  | succ l =>
   rw[q5];have d:(1+64*o5 L)/64=o5 L:=by omega
   rw[d];exact ih l (dd hl)
lemma aH (L:ℕ):f9 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 o5;rw[ih];omega
lemma bZ (L:ℕ):shiftRight (f9 L) 5=o5 L:=by
 change (f9 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,aH];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma Q4 (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,ay,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ii {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Hr:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[q6] using d 0 (AG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[q5] using d (l+1) (BB hl))
  omega
lemma dK {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma dU {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma L5 (a b:ℕ):a<=a|||b:=by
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
lemma P4 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact L5 (a&&&b) a
lemma Cb (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact P4 b a
lemma Cw {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have d:a|||b=b:=by
  apply aw;intro r;rw[au]
  cases ha:a.testBit r
  . simp
  . simp[h r ha]
 rw[<- d];exact L5 a b
end BitPacked
section MaskOps
def f2 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k6 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Iz (M a b:ℕ):f2 M a b=f2 M b a:=by
 simp[f2,bo,bl,Finset.pair_comm]
lemma v3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma w4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma Q1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma F7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ho {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k6 M' av (a&&&M')) (hb:k6 M' av (b&&&M'))
  (hz:z ∈ f2 M a b) :
  k6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f2 M' a' b'):=by
 simp only[f2,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[v3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,v3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[w4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BZ];exact hb
       . rw[ha1,bl,F7 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,ct];exact inr (inr e)
         . rw[hb1,F7 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Hp {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k6 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  k6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[Q1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨de _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma x7 (M' w:ℕ):g2 M' w=AC<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Hb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (f2 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,k6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AC)).card<=zs.length /\
    k9 (f2 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AB:=by
   cases h:g2 M' f
   . rfl
   . rcases (x7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g2 M' w=AC)=∅:=by
   ext x;simp only[bi,bj,BT,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (de _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,k6 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g2 M' w=AC)).card <=
      (d.filter (fun w=>g2 M' w=AC)).card +
      (if g2 M' a=AC then 1 else 0)+(if g2 M' b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g2 M' w=AC))
      (d.filter (fun w=>g2 M' w=AC))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g2 M' w=AC)).card <=
       (if g2 M' a=AC then 1 else 0)+(if g2 M' b=AC then 1 else 0):=by
      rw[AY,Finset.filter_singleton];split_ifs
      . exact le_trans (cu _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g2 M' w=AC)).card =
      (d.filter (fun w=>g2 M' w=AC)).card+(if g2 M' z=AC then 1 else 0):=by
     rw[AY];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g2 M' a=AC->g2 M' b=AC->g2 M' z=AC:=by
     intro j l;rw[x7] at j l ⊢;simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[v3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[w4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AC\/g2 M' b=AC\/g2 M' z=AC
    . have i:k6 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (x7 M' a).mp j with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[v3,h0];left;simp
           . rw[w4,h0,BZ];exact p
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[v3,h1,bo,bn,cm];exact p
           . rw[w4,h1,bl,F7 (by rw[bn,cm])];right;left;rfl
       . rcases (x7 M' b).mp l with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[v3,h0];left;simp
           . rw[w4,h0,ct];exact k
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[v3,h1,bn,cm];exact k
           . rw[w4,h1,F7 (by rw[bn,cm])];right;left;rfl
       . rcases (x7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AB:=dg.mpr j;have hfb':g2 M' b=AB:=dg.mpr l;have hfz':g2 M' z=AB:=dg.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ho av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cw hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,k6 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,x7,x7,Q1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- CB] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- CB] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g2 M' w=AC)).card <=
      (d.filter (fun w=>g2 M' w=AC)).card+(if g2 M' a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g2 M' a=AC then {a} else ∅)
      (d.filter (fun w=>g2 M' w=AC))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g2 M' w=AC)).card =
      (d.filter (fun w=>g2 M' w=AC)).card+(if g2 M' a=AC then 1 else 0):=by
     rw[AY,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g2 M' a=AC
    . have i:k6 M' av (z&&&M'):=by
       rcases (x7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,H7 hb' (by omega)⟩
    . rcases Hp z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,H7 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cw hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def B0:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*B0 l
lemma Cu (l:W ac) (i:ℕ):(B0 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[B0]
 | cons b l ih =>
  cases i with
  | zero=>simp only[B0,Nat.testBit_zero,BC];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BD,<- ih i];congr 1;simp only[B0];cases b
   . simp
   . simp;omega
lemma Z8 (w p:ℕ):beq (land w (CE 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def u7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.1)) 0)) d
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.2)) 0)) d
lemma hZ (d:W (ℕ×ℕ)) (w:ℕ):u7 d w=B0 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (u7 tl w))) (CC 2 (u7 tl w)) (beq (land w (CE 2 pq.1)) 0)=_;rw[Z8,ih,bL,B0];cases w.testBit pq.1<;>simp
lemma hY (d:W (ℕ×ℕ)) (w:ℕ):u6 d w=B0 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (u6 tl w))) (CC 2 (u6 tl w)) (beq (land w (CE 2 pq.2)) 0)=_;rw[Z8,ih,bL,B0];cases w.testBit pq.2<;>simp
lemma Ig {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by
 simp only[cx,CA];by_cases h:r < l.length<;>simp[h]
lemma w3 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (u7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AB:=by
 rw[hZ,Cu,Ig]
lemma v9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (u6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AB:=by
 rw[hY,Cu,Ig]
lemma fK (d:W (ℕ×ℕ)) (a b:ℕ):u7 d (a&&&b)=u7 d a&&&u7 d b:=by
 apply aw;intro r;rw[ar,w3,w3,w3];split_ifs<;>simp
lemma fW (d:W (ℕ×ℕ)) (a b:ℕ):u7 d (a|||b)=u7 d a|||u7 d b:=by
 apply aw;intro r;rw[au,w3,w3,w3];split_ifs<;>simp
lemma fI (d:W (ℕ×ℕ)) (a b:ℕ):u6 d (a&&&b)=u6 d a&&&u6 d b:=by
 apply aw;intro r;rw[ar,v9,v9,v9];split_ifs<;>simp
lemma fR (d:W (ℕ×ℕ)) (a b:ℕ):u6 d (a|||b)=u6 d a|||u6 d b:=by
 apply aw;intro r;rw[au,v9,v9,v9];split_ifs<;>simp
lemma fL {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AC) (a:ℕ) :
  u7 d (M^^^a)=(2^d.length - 1)^^^u7 d a:=by
 apply aw;intro r;rw[ay,ax,w3,w3]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma fJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AC) (a:ℕ) :
  u6 d (M^^^a)=(2^d.length - 1)^^^u6 d a:=by
 apply aw;intro r;rw[ay,ax,v9,v9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def Q8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Cx (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def w6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Cx (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Cx (p,q)).map fun q=>(p,q))
lemma Cg (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ w6 M d cells<->pq ∈ Q8 M d cells:=by
 simp only[w6,Q8,bp,BL,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Cx (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Cp (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ w6 M d cells,
   M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=by
 intro pq e;rw[Cg] at e;simp only[Q8,BL,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g8 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j5 where
 | nil:j5
 | cons:J->ℕ->ℕ->j5->j5
inductive f7 where
 | nil:f7
 | cons:J->ℕ->ℕ->ℕ->f7->f7
inductive e5 where
 | nil:e5
 | cons:J->ac->ℕ->ℕ->e5->e5
section FastEval
def B2 (n:ℕ) (f:ℕ->ac):ac:=f n
def V4 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j0 (n:ℕ) (f:ℕ->ac):B2 n f=f n:=rfl
lemma Du {α:Type} (n:ℕ) (f:ℕ->α):V4 n f=f n:=rfl
lemma e9 (x y:ac):AA y AC x=(x||y):=by cases x<;>rfl
lemma I6 (x y:ac):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:ac} (h:AA AB t c=AC) :
 c=AC/\t=AC:=by cases c<;>simp_all
lemma f8 {c t:ac} (hc:c=AC) (ht:t=AC) :
 AA AB t c=AC:=by rw[hc];exact ht
def i5 (ls a b s:ℕ):ac:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def G4 (ls a s:ℕ):ac:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma fM (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i5 ls a b s=AC:=by
 unfold i5;simp only[i0];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma eW (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):G4 ls a s=AC:=by
 unfold G4;simp only[i0];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma D7 (ls a b s:ℕ):i5 ls a b s=AC<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i5;simp only[i0]
 by_cases h0:beq ls 0=AC
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=AC
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=AC
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=AC:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e0 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def a9 (d:ac) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e0 d w) ih) ws
lemma z8 (d:ac):a9 d []=0:=rfl
lemma n0 (d:ac) (w:J) (ws:W J):a9 d (w::ws)=(e0 d w)|||a9 d ws:=rfl
lemma D1 (d:ac) (l1 l2:W J):a9 d (l1++l2)=a9 d l1|||a9 d l2:=by
 induction l1 with
 | nil=>simp[z8]
 | cons x xs ih=>simp[n0,ih,bk]
lemma B5 (d:ac) (l:W J):a9 d l.reverse=a9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,D1,ih,n0,n0,z8,ct,bl]
lemma m3 (d:ac) (ws:W J) (r:ℕ) :
  (a9 d ws).testBit r=ws.any (fun w=>(e0 d w).testBit r):=by
 induction ws with
 | nil=>simp[z8]
 | cons w ws ih=>simp[n0,ih]
def b5 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def d8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def N1 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=N1 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i7::_=>lor (e0 d w2) i7::e
  | _,[]=>[0]
lemma eA (d:ac):∀ ws:W J,
  N1 d ws=match ws with | []=>[] | _::tl=>a9 d tl::N1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold N1
   simp only[ih];rfl
lemma g1 (ws:W J):b5 ws=a9 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (a9 AB ws);rw[ih]
lemma j1 (ws:W J):d8 ws=a9 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (d8 ws)=lor w.s1 (a9 AC ws);rw[ih]
def i6:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i6 tl)
lemma W0 {w:J} {ws:W J} (hm:w ∈ ws) {r:ℕ} (ht:w.tt.testBit r=AC) :
  (i6 ws).testBit r=AC:=by
 induction ws with
 | nil=>cases hm
 | cons x tl ih =>
  simp only[i6,h8,au,af];rcases aN.mp hm with rfl | d
  . exact inl ht
  . exact inr (ih d)
lemma Ib {w:J} {ws:W J} (hm:w ∈ ws):w.tt<=i6 ws :=
 Cw (fun _ ht=>W0 hm ht)
lemma cJ {x:ℕ} {w:J} {ws:W J} (hm:w ∈ ws):lor x w.tt<=lor x (i6 ws) :=
 Cw fun r h=>by
  simp only[h8,au,af] at h ⊢
  rcases h with hx | hw
  . exact inl hx
  . exact inr (W0 hm hw)
lemma cK {a b:J} {ws:W J} (ha:a ∈ ws) (hb:b ∈ ws):lor a.tt b.tt<=i6 ws :=
 Cw fun r h=>by
  simp only[h8,au,af] at h
  rcases h with h1 | h2
  . exact W0 ha h1
  . exact W0 hb h2
def e8:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma M0 (ws:W J):AW (e8 ws) ws:=by
 cases ws with
 | nil=>exact List.Perm.refl _
 | cons a tl=>exact List.Perm.cons a (AO tl)
lemma dC (d:ac) (ws:W J):a9 d (e8 ws)=a9 d ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,n0,B5]
lemma H8 (ws:W J):b5 (e8 ws)=b5 ws:=by
 rw[g1,g1,dC]
def j3:W J->j5
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (lor w.tt (i6 tl)) (j3 tl)
def d7:W J->f7
 | []=>.nil
 | w::tl=>.cons w (d8 tl) (b5 tl) (lor w.tt (i6 tl)) (d7 tl)
def e7 (ck:J->ac):W J->e5
 | []=>.nil
 | w::tl=>.cons w (ck w) (d8 tl) (lor w.tt (i6 tl)) (e7 ck tl)
def R2 (l:j5):W J:=j5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def k8 (l:f7):W J:=f7.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m2 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma cI (ws:W J):R2 (j3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::R2 (j3 tl)=w::tl;rw[ih]
lemma i4 (ws:W J):k8 (d7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (d7 tl)=w::tl;rw[ih]
lemma m6 (ck:J->ac) (ws:W J):m2 (e7 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m2 (e7 ck tl)=w::tl;rw[ih]
def Y7 (ws:W J) (s0 tt:ℕ) (sl:j5) (k:ℕ->ℕ->j5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->j5->ac) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def Y8 (ws:W J) (s0 s1 tt:ℕ) (sl:f7) (k:ℕ->ℕ->ℕ->f7->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f7->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def X9 (ws:W J) (s0 s1 tt:ℕ) (sl:e5) (k:ℕ->ℕ->ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e5->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def W8 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e5) (k:ℕ->ℕ->ℕ->ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e5->ac) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def Q5 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e5) (k:ℕ->ℕ->ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e5->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def R9 (ws:W J) (k:ℕ->f7->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>Y8 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Dr (pz d:ℕ) (ws:W J) (k:ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>Q5 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Ix (ws:W J) (k:ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>X9 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Ij (ws:W J) (k:ℕ->ℕ->e5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 0 .nil)
  (fun a tl _=>W8 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Dt (ws:W J) (k:ℕ->j5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>Y7 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma dD (ws:W J):∀ d k,
  Y7 ws (b5 d) (i6 d) (j3 d) k =
   k (b5 (ws.reverse++d)) (i6 (ws.reverse++d)) (j3 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change Y7 tl (b5 (w::d)) (i6 (w::d)) (j3 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma dE (ws:W J):∀ d k,
  Y8 ws (b5 d) (d8 d) (i6 d) (d7 d) k =
   k (b5 (ws.reverse++d)) (d8 (ws.reverse++d)) (i6 (ws.reverse++d)) (d7 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change Y8 tl (b5 (w::d)) (d8 (w::d)) (i6 (w::d)) (d7 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma bS (ws:W J):∀ d k,
  X9 ws (b5 d) (d8 d) (i6 d) (e7 (fun _=>AB) d) k =
   k (b5 (ws.reverse++d)) (d8 (ws.reverse++d)) (i6 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change X9 tl (b5 (w::d)) (d8 (w::d)) (i6 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma cU (pz d:ℕ) (ws:W J):∀ e k,
  Q5 pz d ws (b5 e) (d8 e) (i6 e) (e7 (fun w=>beq (land (sub pz w.c) d) d) e) k =
   k (b5 (ws.reverse++e)) (d8 (ws.reverse++e)) (i6 (ws.reverse++e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) (ws.reverse++e)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro e k
  have h1:∀ (b:ac),beq (land (sub pz w.c) d) d=b ->
    e7 (fun w=>beq (land (sub pz w.c) d) d) (w::e) =
     .cons w b (d8 e) (lor w.tt (i6 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e):=fun b hb=>by
   simp only[e7,hb]
  change AA (motive:=fun _=>ac)
   (Q5 pz d tl (b5 (w::e)) (d8 (w::e)) (i6 (w::e)) (.cons w AB (d8 e) (lor w.tt (i6 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (Q5 pz d tl (b5 (w::e)) (d8 (w::e)) (i6 (w::e)) (.cons w AC (d8 e) (lor w.tt (i6 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (beq (land (sub pz w.c) d) d)=_
  cases hc:beq (land (sub pz w.c) d) d <;>
  . rw[<- h1 _ hc,ih];simp only[be,bd,AF]
lemma Z2 (ws:W J) (k:ℕ->j5->ac) :
  Dt ws k=k (b5 ws) (j3 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change Y7 tl (b5 []) (i6 []) (j3 []) _=_;rw[dD];simp only[AN,e8,j3];congr 1;change lor a.s0 (b5 tl.reverse)=lor a.s0 (b5 tl);rw[g1,g1,B5]
lemma I4 (ws:W J) (k:ℕ->f7->ac) :
  R9 ws k=k (b5 ws) (d7 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change Y8 tl (b5 []) (d8 []) (i6 []) (d7 []) _=_;rw[dE];simp only[AN,e8,d7];congr 1;change lor a.s0 (b5 tl.reverse)=lor a.s0 (b5 tl);rw[g1,g1,B5]
lemma Y6 (pz d:ℕ) (ws:W J) (k:ℕ->e5->ac) :
  Dr pz d ws k=k (b5 ws) (e7 (fun w=>beq (land (sub pz w.c) d) d) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change Q5 pz d tl (b5 []) (d8 []) (i6 []) (e7 (fun w=>beq (land (sub pz w.c) d) d) []) _=_;rw[cU];simp only[AN,e8,e7];congr 1;change lor a.s0 (b5 tl.reverse)=lor a.s0 (b5 tl);rw[g1,g1,B5]
lemma Ik (ws:W J) (k:ℕ->e5->ac) :
  Ix ws k=k (b5 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change X9 tl (b5 []) (d8 []) (i6 []) (e7 (fun _=>AB) []) _=_;rw[bS];simp only[AN,e8,e7];congr 1;change lor a.s0 (b5 tl.reverse)=lor a.s0 (b5 tl);rw[g1,g1,B5]
def f1:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def d4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||d4 tl
lemma Q3 (l1 l2:W J):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih,bk]
lemma Y3 (l1 l2:W J):d4 (l1++l2)=(f1 l1&&&f1 l2)|||d4 l1|||d4 l2:=by
 induction l1 with
 | nil=>simp[f1,d4]
 | cons w tl ih =>
  simp only[ci,d4,f1,Q3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f1 tl).testBit r<;>cases (f1 l2).testBit r<;>cases (d4 tl).testBit r<;>cases (d4 l2).testBit r<;>rfl
lemma L9 (l:W J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q3,ih];simp[f1,bl]
lemma Ia (ws:W J):f1 ws=d8 ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w.s1|||f1 tl=lor w.s1 (d8 tl);rw[ih];rfl
lemma P9 (l:W J):d4 l.reverse=d4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,Y3,L9,ih];simp only[f1,d4,ct,Nat.and_zero];rw[bo,bl]
lemma Cr (ws:W J):d4 (e8 ws)=d4 ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,d4,L9,P9]
lemma aP (ws:W J):∀ d k,
  W8 ws (b5 d) (d8 d) (d4 d) (i6 d) (e7 (fun _=>AB) d) k =
   k (b5 (ws.reverse++d)) (d8 (ws.reverse++d)) (d4 (ws.reverse++d)) (i6 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k
  have hd:lor (d4 d) (land w.s1 (d8 d))=d4 (w::d):=by
   rw[<- Ia];change d4 d|||(w.s1&&&f1 d)=(w.s1&&&f1 d)|||d4 d;exact bl _ _
  change W8 tl (b5 (w::d)) (d8 (w::d)) (lor (d4 d) (land w.s1 (d8 d))) (i6 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[hd,ih];simp only[be,bd,AF]
lemma Hs (ws:W J) (k:ℕ->ℕ->e5->ac) :
  Ij ws k=k (b5 ws) (d4 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change W8 tl (b5 []) (d8 []) (d4 []) (i6 []) (e7 (fun _=>AB) []) _=_;rw[aP];simp only[AN,e8,e7]
  have hs0:lor a.s0 (b5 tl.reverse)=b5 (a::tl):=by
   change lor a.s0 (b5 tl.reverse)=lor a.s0 (b5 tl);rw[g1,g1,B5]
  have d:lor (d4 tl.reverse) (land a.s1 (d8 tl.reverse))=d4 (a::tl):=by
   rw[<- Ia,L9,P9];change d4 tl|||(a.s1&&&f1 tl)=(a.s1&&&f1 tl)|||d4 tl;exact bl _ _
  rw[hs0,d]
lemma Cs (ws:W J) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih]
lemma K7 (ws:W J) (r:ℕ) :
  (d4 ws).testBit r=AB ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AC->w2.s1.testBit r=AC->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d4,au,ar,BQ,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Cs,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Cs,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def y0 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma B6 (ws:W J):∀ s d k,
  y0 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||d4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[y0,f1,d4]
 | cons w tl ih =>
  intro s d k;change y0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f1,h8,bk]
  . simp only[f1,d4,h8,i3];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 tl).testBit r<;>cases (d4 tl).testBit r<;>rfl
def Ja (ws:f7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=f7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma dN (ws:f7):∀ s d k,Ja ws s d k=y0 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def j6 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def C0 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m7 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>C0 d w|||m7 d tl
lemma X7 (d:ℕ) (l1 l2:W J) :
  m7 d (l1++l2)=m7 d l1|||m7 d l2:=by
 induction l1 with
 | nil=>simp[m7]
 | cons w tl ih=>simp[m7,ih,bk]
lemma Cf (d:ℕ) (l:W J):m7 d l.reverse=m7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,X7,ih];simp[m7,bl]
lemma cN (d:ℕ) (ws:W J) (r:ℕ) :
  (m7 d ws).testBit r=ws.any (fun w=>(C0 d w).testBit r):=by
 induction ws with
 | nil=>simp[m7]
 | cons w tl ih=>simp[m7,ih]
def p5 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Y2 (d:ℕ) (ws:W J):∀ e k,
  p5 d ws e k=(ws.all (j6 d)&&k (e|||m7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[p5,m7]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (p5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (p5 d tl (lor e w.a0) k) (p5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[i0,ih,all_cons,j6,C0,m7,h8,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def R1 (d:ℕ) (ws:f7) (e:ℕ) (k:ℕ->ac):ac:=f7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma dM (d:ℕ) (ws:f7):∀ e k,R1 d ws e k=p5 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (R1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (R1 d tl (lor e w.a0) k) (R1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def j7 (f:ℕ) (ws:W J):ac:=y0 ws 0 0 fun _ d=>let e:=xor f d;p5 e ws 0 fun g=>beq g f
lemma I1 (d:ℕ) (ws:W J) :
  j7 d ws=(ws.all (j6 (d^^^d4 ws))&&beq (m7 (d^^^d4 ws) ws) d):=by
 unfold j7;rw[B6,Y2];simp
def Cj (k h g f:ℕ) (i j:W J) (e:f7):ac :=
 y0 i g 0 fun s1 d1 =>
 y0 j s1 d1 fun i7 d2 =>
 Ja e i7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    p5 d i l fun c1 =>
    p5 d j c1 fun c2 =>
    R1 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def C3 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f0 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma W6 (g:ℕ) (nw:J) (e f:W J) (d:f7) :
  Cj g nw.s0 nw.s1 nw.a0 e f d =
   j7 g (nw::f0 e f (k8 d)):=by
 unfold Cj;rw[B6,B6,dN,B6,I1]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d4 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d4 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (k8 d))|||d4 (k8 d))) =
   d4 (nw::f0 e f (k8 d)):=by
  simp only[f0,d4,Y3,Q3,P9,L9];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d4 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d4 f).testBit r <;>
  cases (f1 (k8 d)).testBit r<;>cases (d4 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d4 (nw::f0 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d4 (nw::f0 e f (k8 d))
 simp only[i0,dM,Y2,f0,all_cons,all_append,all_reverse,
  j6,C0,m7,X7,Cf,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Cv (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ie (ws:e5):∀ s d k,Cv ws s d k=y0 (m2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def G0 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Id (d:ℕ) (ws:e5):∀ e k,G0 d ws e k=p5 d (m2 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (G0 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (G0 d tl (lor e w.a0) k) (G0 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def W2 (j m k l:ℕ) (e:J) (h i:W J) (f:e5):ac :=
 y0 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 y0 i s1 d1 fun i7 d2 =>
 Cv f i7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AB
     (p5 d h (lor g e.s0) fun c1 =>
      p5 d i c1 fun c2 =>
      G0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (p5 d h (lor g e.a0) fun c1 =>
      p5 d i c1 fun c2 =>
      G0 d f c2 fun c3=>beq c3 j)
     (p5 d h (lor g e.s1) fun c1 =>
      p5 d i c1 fun c2 =>
      G0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma F4 (i:ℕ) (nw d:J) (f g:W J) (e:e5) :
  W2 i nw.s0 nw.s1 nw.a0 d f g e =
   j7 i (nw::d::f0 f g (m2 e)):=by
 unfold W2;rw[B6,B6,Ie,B6,I1]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f1 f)|||d4 f) |||
    ((lor nw.s1 d.s1|||f1 f)&&&f1 g)|||d4 g) |||
    (((lor nw.s1 d.s1|||f1 f)|||f1 g)&&&f1 (m2 e))|||d4 (m2 e))) =
   d4 (nw::d::f0 f g (m2 e)):=by
  simp only[f0,d4,f1,Y3,Q3,P9,L9,i3,h8];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f1 f).testBit r <;>
  cases (d4 f).testBit r<;>cases (f1 g).testBit r<;>cases (d4 g).testBit r <;>
  cases (f1 (m2 e)).testBit r<;>cases (d4 (m2 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d4 (nw::d::f0 f g (m2 e)) from congrArg (i^^^·) j]
 set h:=i^^^d4 (nw::d::f0 f g (m2 e))
 simp only[i0,Id,Y2,f0,all_cons,all_append,all_reverse,
  j6,C0,m7,X7,Cf,h8,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def W1 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 y0 i g 0 fun s1 d1 =>
 y0 j s1 d1 fun i7 d2 =>
 Cv e i7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   p5 d i l fun c1 =>
   p5 d j c1 fun c2 =>
   G0 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma V6 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  W1 g nw.s0 nw.s1 nw.a0 e f d =
   j7 g (nw::f0 e f (m2 d)):=by
 unfold W1;rw[B6,B6,Ie,B6,I1]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d4 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d4 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (m2 d))|||d4 (m2 d))) =
   d4 (nw::f0 e f (m2 d)):=by
  simp only[f0,d4,Y3,Q3,P9,L9];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d4 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d4 f).testBit r <;>
  cases (f1 (m2 d)).testBit r<;>cases (d4 (m2 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d4 (nw::f0 e f (m2 d)) from congrArg (g^^^·) i]
 set h:=g^^^d4 (nw::f0 e f (m2 d))
 simp only[i0,Id,Y2,f0,all_cons,all_append,all_reverse,
  j6,C0,m7,X7,Cf,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Dl (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Il (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Dl d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!j6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!j6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BM];have g:(!j6 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,i0,↓reduceIte] using this
       . simp only[ci,Nat.beq,i0];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Dl;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Iu (d:ℕ) (ws:e5)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 e5.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ _ _ _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Ic (d:ℕ) (ws:e5) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Iu d ws k0 k1 k2 k3=Dl d (m2 ws) k0 k1 k2 k3:=by
 have go:∀ (l:e5) (v1 v2:ℕ),
   e5.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ _ _ _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    (m2 l) v1 v2:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl ih =>
   intro v1 v2;dsimp only[m2];rw[ih v1 (succ w.tt),ih (succ w.tt) 0,ih v1 v2];rfl
 exact go ws 0 0
def I7 (z:ℕ) (ws:W J):ac:=AD (motive:=fun _=>ac) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma fX (z:ℕ) (ws:W J):I7 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (I7 z xs) AC (beq z x.tt)=_;rw[i0,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def w5 (d z:ℕ) (ws:W J):ac:=AA (AA (AA AC AB (I7 z ws)) AB (beq z d)) AB (beq z 0)
def o8 (z:ℕ) (ws:W J):ac:=AA (AA AC AB (I7 z ws)) AB (beq z 0)
def o9 (d z:ℕ) (ws:W J):ac:=AA (AA AC AB (I7 z ws)) AB (beq z d)
lemma Ih {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  w5 d z ws=AC:=by
 unfold w5;simp only[i0,fX]
 have b0:beq z 0=AB:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AB:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=AB:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma aS {d z:ℕ} {ws:W J} (h:w5 d z ws=AC) :
  o8 z ws=AC:=by
 unfold w5 at h;unfold o8;simp only[i0] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:I7 z ws<;>simp_all
lemma bC {d z:ℕ} {ws:W J} (h:w5 d z ws=AC) :
  o9 d z ws=AC:=by
 unfold w5 at h;unfold o9;simp only[i0] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:I7 z ws<;>simp_all
def Ej (xs d:W J) (k:W J->ac):ac:=AD (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Ji (xs:W J):∀ d k,Ej xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change Ej xs (x::d) k=_;rw[ih];simp
def Dv (xs ys:W J) (k:W J->ac):ac :=
 AD (motive:=fun _=>(W J->ac)->ac) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Je (xs ys:W J):∀ k,Dv xs ys k=k (xs++ys):=by
 induction xs with
 | nil=>intro _;rfl
 | cons x tl ih=>intro k;change Dv tl ys (fun r=>k (x::r))=_;rw[ih];rfl
def Dg (l:j5) (d:W J) (k:W J->ac):ac :=
 j5.rec (motive:=fun _=>W J->ac) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Dh (l:f7) (d:W J) (k:W J->ac):ac :=
 f7.rec (motive:=fun _=>W J->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Cz (l:e5) (d:W J) (k:W J->ac):ac :=
 e5.rec (motive:=fun _=>W J->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Iq (l:j5):∀ d k,Dg l d k=k ((R2 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>intro d k;change Dg tl (w::d) k=_;rw[ih];simp[R2]
lemma Ir (l:f7):∀ d k,Dh l d k=k ((k8 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Dh tl (w::d) k=_;rw[ih];simp[k8]
lemma Ip (l:e5):∀ d k,Cz l d k=k ((m2 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Cz tl (w::d) k=_;rw[ih];simp[m2]
def t7:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t7 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Ci (xs:W J) (h:J):t7 (xs++[h])=some (h,xs):=by
 induction xs with
 | nil=>rfl
 | cons x tl ih =>
  cases tl with
  | nil=>rfl
  | cons y ys=>change (match t7 ((y::ys)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[ih]
def n6 (f e d:W J):W J :=
 match t7 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma dS (initP:W J) (h:J) (e d:W J) :
  n6 (initP++[h]) e d=h::(d.reverse++(e++initP)):=by
 simp[n6,Ci]
lemma D2 (f e d:W J):AW (n6 f e d) (f0 f e d):=by
 unfold n6 f0
 cases f with
 | nil =>
  simp only[t7,BN,cq];exact (List.perm_append_comm.trans ((AO e).symm.append (AO d)))
 | cons x xs =>
  have g:∃ initP h,x::xs=initP++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::xs) (by simp);exact ⟨(x::xs).dropLast,(x::xs).getLast (by simp),this.symm⟩
  rcases g with ⟨initP,h,i⟩;rw[i,Ci,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AO d).append ((AO e).symm.append (AO initP).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right d List.perm_append_comm).trans
     (by rw[bd];exact List.Perm.refl _)))
def P8 (d e:W J) (k:ac->J->W J->ac):ac :=
 AD (motive:=fun _=>(ac->J->W J->ac)->ac)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>ac)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Dv e initP fun m=>k hasH h m)
lemma Ce (e f:W J) (k:ac->J->W J->ac) :
  P8 e f k =
   match t7 e with
   | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ f
   | some (h,initP)=>k AC h (f++initP):=by
 have go:∀ (l:W J) (c:ac->J->W J->ac),
   AD (motive:=fun _=>(ac->J->W J->ac)->ac)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x tl ih c=>AD (motive:=fun _=>ac) (c AC x []) (fun _ _ _=>ih fun d h tail=>c d h (x::tail)) tl)
    l c =
   match t7 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x tl ih =>
   intro c
   cases tl with
   | nil=>rfl
   | cons y ys =>
    have i:∃ h' t',t7 (y::ys)=some (h',t'):=by
     have g:=(List.dropLast_append_getLast (l:=y::ys) (by simp)).symm;exact ⟨(y::ys).getLast (by simp),(y::ys).dropLast,(congrArg t7 g).trans (Ci _ _)⟩
    obtain ⟨h',t',j⟩:=i;exact (ih (fun d h tail=>c d h (x::tail))).trans (by simp[t7,j])
 unfold P8;rw[go]
 cases t7 e with
 | none=>simp[Je]
 | some p=>simp[Je]
def Z6 (e f:W J) (d:j5) (k:W J->ac):ac :=
 P8 e f fun hasH h m=>Dg d m fun r0=>AA (k r0) (k (h::r0)) hasH
def C1 (e f:W J) (d:f7) (k:W J->ac):ac :=
 P8 e f fun hasH h m=>Dh d m fun r0=>AA (k r0) (k (h::r0)) hasH
def B9 (e f:W J) (d:e5) (k:W J->ac):ac :=
 P8 e f fun hasH h m=>Cz d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma eK (e f:W J) (d:j5) (k:W J->ac) :
  Z6 e f d k=k (n6 e f (R2 d)):=by
 unfold Z6 n6;rw[Ce]
 cases t7 e with
 | none=>simp[Iq]
 | some p=>simp[Iq]
lemma t6 (e f:W J) (d:f7) (k:W J->ac) :
  C1 e f d k=k (n6 e f (k8 d)):=by
 unfold C1 n6;rw[Ce]
 cases t7 e with
 | none=>simp[Ir]
 | some p=>simp[Ir]
lemma B7 (e f:W J) (d:e5) (k:W J->ac) :
  B9 e f d k=k (n6 e f (m2 d)):=by
 unfold B9 n6;rw[Ce]
 cases t7 e with
 | none=>simp[Ip]
 | some p=>simp[Ip]
lemma eT {l1 l2:W J} (h:AW l1 l2):f1 l1=f1 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[f1,ih]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma eS {l1 l2:W J} (h:AW l1 l2):d4 l1=d4 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih =>
  have hs:=eT ‹_›;simp[d4,hs,ih]
 | swap x y l =>
  simp only[d4,f1];apply aw;intro r;simp only[au,ar]
  cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (d4 l).testBit r<;>rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma dL (d:ℕ) {l1 l2:W J} (h:AW l1 l2):m7 d l1=m7 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[m7,ih]
 | swap x y l=>simp[m7,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma If (d:ℕ) {l1 l2:W J} (h:AW l1 l2):j7 d l1=j7 d l2:=by
 rw[I1,I1,eS h,dL _ h]
 have e:l1.all (j6 (d^^^d4 l2))=l2.all (j6 (d^^^d4 l2)):=by
  cases ha:l1.all (j6 (d^^^d4 l2))<;>cases hb:l2.all (j6 (d^^^d4 l2))
  . rfl
  . exfalso;rw[bt] at hb;have:l1.all (j6 (d^^^d4 l2))=AC:=bt.mpr (fun x hx=>hb x (h.subset hx));rw[this] at ha;cases ha
  . exfalso;rw[bt] at ha;have:l2.all (j6 (d^^^d4 l2))=AC:=bt.mpr (fun x hx=>ha x (h.symm.subset hx));rw[this] at hb;cases hb
  . rfl
 rw[e]
lemma F6 (g:ℕ) (nw:J) (e f d:W J) :
  j7 g (nw::n6 e f d)=j7 g (nw::f0 e f d) :=
 If g (List.Perm.cons nw (D2 e f d))
lemma B3 (h:ℕ) (nw d:J) (f g e:W J) :
  j7 h (nw::d::n6 f g e)=j7 h (nw::d::f0 f g e) :=
 If h (List.Perm.cons nw (List.Perm.cons d (D2 f g e)))
lemma M3 (d:ac) {l1 l2:W J} (h:AW l1 l2):a9 d l1=a9 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n0,ih]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
def y4 (d:ℕ) (ws:W J):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Iv (d:ℕ) (ws:W J):y4 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[y4];rfl
  | cons _ _=>simp[y4]
def y6 (nb:ac) (d e:ℕ) (ws:W J):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def E0 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def i1 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma A4 (ws:W J):i1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change i1 _+1=_+1;rw[ih]
def j2 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j4 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Dm (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (b5 l) (b5 j)) a.a0;
      AE (motive:=fun _=>ac) AB (fun tt _ =>
      AE (motive:=fun _=>ac) AB (fun m _ =>
      AE (motive:=fun _=>ac) AB (fun n _ =>
       Ej l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA AB
          (let h:=sub f a.c;
           AA AB
            (AA AB
             (AE (motive:=fun _=>ac) AB (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) AC
         (AA AB
          (AE (motive:=fun _=>ac) AB (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (w5 k tt ws))
    (beq (land f d) d))
  (G4 ls a.tt tt)
def v5 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AD (motive:=fun _=>W J->ac) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Dm k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev q2:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->f7->ℕ->ac
abbrev z4:=J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac
abbrev O6:=J->J->W J->W J->j5->ℕ->ℕ->ℕ->ℕ->ℕ->ac
def B1 (j m:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def K4 (ls:ℕ) (m j:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def K3 (ls:ℕ) (g m:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def E5 (ls:ℕ) (j:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D9 (j:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def E4 (ls:ℕ) (m j:q2) (a:J) (k:W J) (l:f7) (m0:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D9 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def E6 (f i:q2) (l2:f7) (d:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (B1 f i a h g [] e d))
  l2 d p1 p0
def I8 (ls:ℕ) (e h:q2) (l2:f7) (d:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (K3 ls e h a i g [] f d) (K4 ls e h a i g [] f d) (ble a.tt ls))
     (B1 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def E7 (ls:ℕ) (i g:q2) (l2:f7) (d:W J) (p1 p0:ℕ):ac :=
 f7.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (E4 ls i g a2 h e [] f d) (E5 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def q0 (ls:ℕ) (d e:q2) (l2:f7):ac :=
 AA
  (f7.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ f _ =>
    AA (I8 ls d e l2 [] 0 0)
     (AA (E7 ls d e f [a] a.s1 a.s0) AC (B1 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (E6 d e l2 [] 0 0)
  (beq ls 0)
def W9 (e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (n o:W J) (i:j5) (tt k l h g:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j2 d tt k l h g m a b fun nw =>
     Z6 n o i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o8 tt ws))
  (beq (land f e) e)
def X5 (k e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (o p:W J) (i:j5) (tt l m h g:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j4 d tt l m h g n a b fun nw =>
     Z6 o p i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o9 k tt ws))
  (beq (land f e) e)
def H9 (p f d pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j5) (tt:ℕ):ac :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (W9 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def D3 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j5) (tt:ℕ):ac :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (X5 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Bf (m:ℕ) (dA dO:O6) (a:J) (zt zl zh:ℕ) (l:W J) (n:j5) (m0:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Dy (n ls:ℕ) (dO:O6) (a:J) (zt zl zh:ℕ) (m:W J) (l:j5) (m0:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b h q i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let tt:=lor zt b.tt
      AA
       (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
       AA AB (dO a b m k i tt d g f e) (beq (lor (lor j h) f) n))
       AB (ble tt ls)))
    AB (ble (lor zt q) ls))
  l m0 p0
def Do (n:ℕ) (dO:O6) (a:J) (zt zl zh:ℕ) (m:W J) (l:j5) (m0:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Dx (m ls:ℕ) (dA dO:O6) (a:J) (zt zl zh:ℕ) (l:W J) (n:j5) (m0:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b i q h ih k j =>
   AA
    (AA
     (AA (ih (b::k) (lor j b.s0)) AC
      (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
       AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
     AC
     (AA
      (let tt:=land zt b.tt
       AA
        (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
        AA AB (dA a b l k h tt d g f e) (beq (lor (lor j i) f) m))
        AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Do m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Ea (g ls:ℕ) (dA dO:O6) (l1:j5) (d:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Dx g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Dy g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Dz (g:ℕ) (dA dO:O6) (l1:j5) (d:W J) (p0:ℕ):ac :=
 j5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Bf g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def I0 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (o:j5):ac :=
 let dA:=W9 e d pz f ws
 let dO:=X5 k e d pz f ws
 AA
  (j5.rec (motive:=fun _=>ac) AB
   (fun a _ _ j _ =>
    AA
     (R9 ws fun _ l2 =>
      q0 ls
       (fun a b _ _ m g l n h tt=>H9 i e d pz f ws a b m g l n (j3 (k8 h)) tt)
       (fun a b _ _ m g l n h tt=>D3 k i e d pz f ws a b m g l n (j3 (k8 h)) tt)
       l2)
     (AA (Ea i ls dA dO j [a] a.s0) AC (Bf i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Dz i dA dO o [] 0)
  (beq ls 0)
def Z4 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (t:ac) (a b:J) (z1 y:ℕ) (v z:W J) (s:f7) (tt i n u:ℕ):ac :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->ac):ac :=
  AA AB
   (let x:=xor l m
    AA
     (j2 e tt n u m l x a b fun nw=>C1 v z s fun r=>k nw r)
     (j4 e tt n u m l x a b fun nw=>C1 v z s fun r=>k nw r)
     t)
   (AA (o8 tt ws) (o9 z0 tt ws) t)
 AA (AA (AA (AA AB
   (let g:=sub (sub i a.c) b.c
    AA AB (q fun nw r=>AE (motive:=fun _=>ac) AB (fun g _=>h nw.tt g (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty)) (add g 1)) (beq (land g d) d))
   (ble (succ sz) j)) AC (AA AB
   (let o:=sub i b.c
    AA AB (q fun nw r=>AE (motive:=fun _=>ac) AB (fun o _=>h nw.tt o (nw::b::r)) (add o 1)) (beq (land o d) d))
   (beq (lor f b.s0) w))) AC (AA AB
   (let p:=sub i a.c
    AA AB (q fun nw r=>AE (motive:=fun _=>ac) AB (fun p _=>h nw.tt p (nw::a::r)) (add p 1)) (beq (land p d) d))
   (beq (lor f a.s0) w))) AC (AA AB (q fun nw r=>AE (motive:=fun _=>ac) AB (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def Q6 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:f7):ac :=
 q0 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (Z4 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (Z4 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def U8 (h j:z4) (a:J) (ka:ac) (i:W J) (k:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Gm (ls:ℕ) (j h:z4) (a:J) (ka:ac) (i:W J) (k:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Gl (ls:ℕ) (f j:z4) (a:J) (ka:ac) (i:W J) (k:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Ec (ls:ℕ) (h:z4) (a:J) (ka:ac) (j:W J) (i:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Dq (h:z4) (a:J) (ka:ac) (j:W J) (i:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Eb (ls:ℕ) (j h:z4) (a:J) (ka:ac) (i:W J) (k:e5) (m0:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Dq h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Ed (e i:z4) (l1:e5) (g:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (U8 e i a ka h f [] d))
  l1 g p1
def Ee (ls:ℕ) (d g:z4) (l1:e5) (i:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Gl ls d g a ka h f [] e) (Gm ls d g a ka h f [] e) (ble a.tt ls))
     (U8 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Ef (ls:ℕ) (h f:z4) (l1:e5) (i:W J) (p1:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Eb ls h f a2 ka2 g d [] e) (Ec ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def B8 (ls:ℕ) (d e:z4) (l1:e5):ac :=
 AA
  (e5.rec (motive:=fun _=>ac) AB
   (fun a ka _ _ f _ =>
    AA (Ee ls d e l1 [] 0)
     (AA (Ef ls d e f [a] a.s1) AC (U8 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Ed d e l1 [] 0)
  (beq ls 0)
def Q7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (m n:W J) (j:e5) (tt g:ℕ):ac :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j2 d tt f i h e l a b fun nw=>B9 m n j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o8 tt ws)
def R0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:e5) (tt g:ℕ):ac :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j4 d tt f i h e m a b fun nw=>B9 n o j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o9 l tt ws)
def I2 (q f e:ℕ) (o:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e5) (tt t m s g:ℕ):ac :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j2 e tt m s h g l a b fun nw=>B9 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o8 tt ws)) (W2 q h g l d n p k)) (C3 q j h l d.s0 d.a0)) (beq (land i f) f)
def I3 (s q f e:ℕ) (o:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e5) (tt u m t g:ℕ):ac :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j4 e tt m t h g l a b fun nw=>B9 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o9 s tt ws)) (W2 q h g l d n p k)) (C3 q j h l d.s0 d.a0)) (beq (land i f) f)
def Cq (m f e:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (j q:W J) (k:e5) (tt p i n g:ℕ):ac :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j2 e tt i n h g o a b fun nw=>B9 j q k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o8 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Ct (n m f e:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (j s:W J) (k:e5) (tt q i o g:ℕ):ac :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j4 e tt i o h g p a b fun nw=>B9 j s k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o9 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def L1 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e5) (tt:ℕ):ac :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (Q7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def L6 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e5) (tt:ℕ):ac :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (R0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def X3 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (I2 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (Q7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def X6 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (I3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (R0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def q3 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:e5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Cq j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (I2 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (I2 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (Q7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def q4 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:e5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Ct j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (I3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (I3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (R0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def R4 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:e5) (tt:ℕ):ac :=
 AA
  (AA (L1 l e d pz h ws a b j f i k g tt)
       (X3 l e d pz h ws a b b j f i k g tt) kb)
  (AA (X3 l e d pz h ws a b a j f i k g tt)
       (q3 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def R7 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:e5) (tt:ℕ):ac :=
 AA
  (AA (L6 i m e d pz h ws a b k f j l g tt)
       (X6 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (X6 i m e d pz h ws a b a k f j l g tt)
       (q4 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Cl (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:e5):ac :=
 B8 ls (fun a _ b _=>L1 g e d pz f ws a b)
        (fun a _ b _=>L6 h g e d pz f ws a b) l1
def Di (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J):ac :=
 Dr pz e ws fun _ i =>
  B8 ls (R4 g e d pz f ws) (R7 h g e d pz f ws) i
def Dj (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (l1d:e5) (v1:ℕ):ac :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=L1 l e d pz k ws
 let drO:=L6 m l e d pz k ws
 let doA:=R4 l e d pz k ws
 let doO:=R7 m l e d pz k ws
 B8 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Dk (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (l1d:e5) (v1 v2:ℕ):ac :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=L1 l e d pz k ws
 let drO:=L6 m l e d pz k ws
 let doA:=R4 l e d pz k ws
 let doO:=R7 m l e d pz k ws
 B8 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def N4 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->ac) (ws:W J) (l1d:e5):ac :=
 AA
  (Iu (xor i dup) l1d
   (AA (v5 g i e h ls pz AC j ws ws []) AC (Di g i e d ls pz f ws))
   (fun v1=>AA (v5 g i e h ls pz AC j ws ws []) AC (Dj g i e d ls pz f ws l1d v1))
   (Dk g i e d ls pz f ws l1d)
   (Cl g i e d ls pz f ws l1d))
  (AA (v5 g i e h ls pz AC j ws ws []) AC
   (Dr pz e ws fun _ k =>
    B8 ls (q3 i e d pz AC f ws) (q4 g i e d pz AC f ws) k))
  (beq h i)
def P5 (j g e pz:ℕ) (q:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:e5) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let n:=land a.hi b.hi
 let f:=xor l n
 let d:=lor t o
 AA AB
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB
    (let h:=land l f
    let m:=xor f h
    AA AB
     (AA AB
      (AA AB
       (j2 e tt l n h f m a b fun nw =>
        B9 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o8 tt ws))
      (W1 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def P7 (t j g e pz:ℕ) (q:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:e5) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let n:=lor a.hi b.hi
 let f:=xor l n
 let d:=lor u o
 AA AB
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB
    (let h:=land l f
    let m:=xor f h
    AA AB
     (AA AB
      (AA AB
       (j4 e tt l n h f m a b fun nw =>
        B9 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o9 t tt ws))
      (W1 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Dd (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J) (l2:f7):ac :=
 let bOneG (z:ac) (a b:J) (s l t m:ℕ) (n o:W J) (f:f7) (tt e w z0:ℕ):ac :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->ac):ac :=
   AA AB
    (AA
     (j2 g tt w z0 j i p a b fun nw=>C1 n o f fun r=>k nw r)
     (j4 g tt w z0 j i p a b fun nw=>C1 n o f fun r=>k nw r)
     z)
    (AA (o8 tt ws) (o9 zb tt ws) z)
  AA
   (AA
    (AA AB
     (let x:=sub e b.c
      AA AB (z1 (xor i j) fun nw r=>AE (motive:=fun _=>ac) AB (fun x _=>u nw.tt x (nw::b::r)) (add x 1)) (beq (land x d) d))
     (beq (lor v b.s0) q))
    AC
    (AA AB
     (let y:=sub e a.c
      AA AB (z1 (xor i j) fun nw r=>AE (motive:=fun _=>ac) AB (fun y _=>u nw.tt y (nw::a::r)) (add y 1)) (beq (land y d) d))
     (beq (lor v a.s0) q)))
   AC
   (let h:=lor s l
    AA AB
     (let p:=xor i j
     AA AB
      (AA AB
       (z1 p fun nw r=>AE (motive:=fun _=>ac) AB (fun e _=>u nw.tt e (nw::r)) (add e 1))
       (Cj q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:f7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:f7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 q0 ls z2 za l2
def S4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:e5):ac :=
 AA
  (B8 ls (fun a _ b _=>P5 h e d pz f ws a b)
          (fun a _ b _=>P7 i h e d pz f ws a b) j)
  (R9 ws fun _ l2=>Dd i h e d ls pz f ws l2)
  (beq g h)
def S5 (za u d g ls pz:ℕ) (y:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:f7):ac :=
 let bOneG (v:ac) (a b:J) (s i:ℕ) (m o:W J) (f:f7) (tt e h l:ℕ):ac :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->ac):ac :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j2 g tt h l w p z a b fun nw=>C1 m o f fun r=>k nw r)
      (j4 g tt h l w p z a b fun nw=>C1 m o f fun r=>k nw r)
      v)
    (AA (o8 tt ws) (o9 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (j7 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:f7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:f7) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 q0 ls x z2 l2
def Y9 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac :=
 let sz:=i1 ws;let d:=succ nk
 AA (AA AB
  (AA
   (R9 ws fun f l2=>AA AB (Q6 k j h e d sz ls pz g ws l2) (beq f j))
   (Dt ws fun f l0=>AA AB (I0 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (y4 i ws)
def Z3 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac :=
 let sz:=i1 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (R9 ws fun d l2=>AA (v5 h k g d ls pz AC i ws ws []) AC (S5 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Ij ws fun d dup l1d=>N4 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Ix ws fun d m=>AA (v5 h k g d ls pz AB i ws ws []) AC (S4 h k g f d ls pz j ws m)) (beq sz e))
  (Dt ws fun d l0=>AA AB (I0 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (y4 l ws)
def z7 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y4 d ws,fun _ _ ws=>y4 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y6 AB d f ws,fun _ _ ws=>y6 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>E0 AB h d f ws,fun _ _ ws=>E0 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(Y9 h d i g e (succ (succ k2)) ih0,Z3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l4 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (z7 g d e h f k).2 ls pz ws else (z7 g d e h f k).1 ls pz ws
lemma X1 (f e g h d k:ℕ) :
  z7 f e g h d (k+3) =
   (Y9 f e h d (shiftRight d 5) (k+2)
    (z7 f e g h d (k+2)).1,
    Z3 f e h d (shiftRight d 5) (k+2)
    (z7 f e g h d (k+2)).1
    (z7 f e g h d (k+2)).2):=by
 rfl
def y5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g8:=if chkT then (if beq (a9 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j7 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def u0 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i5 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o9 v tt ws else o8 tt ws) then [] else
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
 let other:=lor pmCut (a9 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then y5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||C3 g other j n a.s0 a.a0)
  then y5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||C3 g other j n b.s0 b.a0)
  then y5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then y5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def G1 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g8
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e0 d b
  let r:=f0 j k g
  u0 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  u0 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  G1 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g8
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e0 d a
  G1 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def M5 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g8 :=
 let tt:=xor h a.tt
 if !G4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (a9 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def y7 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g8
 | [],_,_=>[]
 | a::post,h,d =>
  M5 g i f e sz ls pz ws a d (h.reverse++post) post ++
  y7 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u4 (f g e nk:ℕ) (p:ac×g8):W (ac×g8) :=
 let sz:=i1 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (a9 AB p.2.ws) g then
   (k5 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k5 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (y7 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma o6 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AC then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma o7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g8->ac) :
  (y5 d chkT chkS ls pz c).any f =
   if chkT then (beq (a9 AB c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (j7 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y5;cases chkT<;>cases chkS<;>cases beq (a9 AB c) d<;>cases j7 d c<;>simp
lemma bF (nw a b:J) (e f d:W J) :
  a9 AB (nw::a::b::f0 e f d) =
   lor (b5 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[f0,g1,n0,D1,B5,e0,h8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a9 AB e).testBit r<;>cases (a9 AB f).testBit r<;>cases (a9 AB d).testBit r<;>rfl
lemma bN (nw a:J) (e f d:W J) :
  a9 AB (nw::a::f0 e f d) =
   lor (lor (lor (lor (b5 e) (b5 f)) (b5 d)) nw.s0) a.s0:=by
 simp only[f0,g1,n0,D1,B5,e0,h8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a9 AB e).testBit r<;>cases (a9 AB f).testBit r<;>cases (a9 AB d).testBit r<;>rfl
def l5 (w g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:ac):W g8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i5 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o9 w tt ws else o8 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 5
 let znc:=xor k zc
 let q:=if h then lor a.lo b.lo else land a.lo b.lo
 let s:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor q s
 let j:=land q m
 let n:=xor m j
 let nw:J:=⟨tt,q,s,j,m,n,x,y,zc,znc⟩
 let r:=n6 v z p
 let other:=lor pmCut (a9 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then y5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||C3 g other j n a.s0 a.a0)
  then y5 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||C3 g other j n b.s0 b.a0)
  then y5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then y5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma aD (j k h:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W J)
  (a b:J) (f e:W J) (i:ac) (P:g8->ac) :
  (l5 j k h d g sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d []) (a9 d f)) [] f e i).any P =
  (u0 j k h d g sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d []) (a9 d e)) (f0 [] e f) f i).any P:=by
 have l:lor (lor (a9 d []) (a9 d f)) (a9 d e)=lor (lor (a9 d []) (a9 d e)) (a9 d f):=by
  simp only[z8,h8,BZ];exact bl _ _
 have hr:n6 [] f e=f0 [] e f:=by simp[n6,f0,t7]
 unfold l5 u0;simp only[l,hr,List.isEmpty_nil]
lemma R5 (c:ac) (x y:ℕ) :
  (if c then lor x y else land x y)=(if c then lor y x else land y x):=by
 cases c<;>simp[bo,bl]
lemma Zz (k n i:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W J)
  (h a b:J) (initP g f:W J) (e:ac) (P:g8->ac) :
  (l5 k n i d j sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d (initP++[h])) (a9 d g)) (initP++[h]) g f e).any P =
  (u0 k n i d j sz ls pz ws b a (e0 d b) (e0 d a) (lor (a9 d (f++[h])) (a9 d g.reverse)) (f0 (f++[h]) g.reverse initP) initP e).any P:=by
 have q:lor (lor (a9 d (initP++[h])) (a9 d g)) (a9 d f) =
   lor (lor (a9 d (f++[h])) (a9 d g.reverse)) (a9 d initP):=by
  simp only[D1,n0,z8,B5,h8,ct];apply aw;intro r;simp only[au]
  cases (a9 d initP).testBit r<;>cases (e0 d h).testBit r<;>cases (a9 d g).testBit r<;>cases (a9 d f).testBit r<;>rfl
 have hr:n6 (initP++[h]) g f=f0 (f++[h]) g.reverse initP:=by simp[dS,f0]
 have t:(initP++[h]).isEmpty=AB:=by cases initP<;>rfl
 have p:i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt) =
   i5 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt):=by
  rw[R5 e a.tt b.tt]
  cases h1:i5 ls a.tt b.tt _<;>cases h2:i5 ls b.tt a.tt _
  . rfl
  . exfalso;rw[D7] at h2;rw[(D7 ls a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[D7] at h1;rw[(D7 ls b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have o:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
   (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases e<;>simp[bl]
 have m:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have l:∀ x1 x2 x3 x4:ac,(((x1||x2)||x3)||x4)=(((x1||x3)||x2)||x4):=fun x1 x2 x3 x4=>by
  cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 have s:(if e then land a.a b.a else lor a.a b.a)=(if e then land b.a a.a else lor b.a a.a):=by cases e<;>simp[bo,bl]
 unfold l5 u0;dsimp only;rw[p]
 simp only[q,hr,t,R5 e a.tt b.tt,o,s,R5 e a.b b.b,
  R5 e a.lo b.lo,R5 e a.hi b.hi,m]
 cases i5 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ai,ae,↓reduceIte]
   cases beq (land (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ai,ae,↓reduceIte]
     cases (if e then o9 k (if e then lor b.tt a.tt else land b.tt a.tt) ws else o8 (if e then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ai,ae,↓reduceIte,aq];exact l _ _ _ _
lemma v0 {x:J} {tl m r:W J} (h:x::tl=m.reverse++r) :
  (m=[]/\x::tl=r)\/∃ m',m=m'++[x]/\tl=m'.reverse++r:=by
 cases hm:m.reverse with
 | nil=>left;have h0:m=[]:=(by simpa using congrArg BU hm);exact ⟨h0,by simpa[h0] using h⟩
 | cons y ys =>
  rw[hm] at h;simp only[ci,cs] at h;exact inr ⟨ys.reverse,by have:=congrArg BU hm;simpa[be,h.1] using this,by simpa using h.2⟩
lemma B4 {ls a b z:ℕ} (h:i5 ls a b z=AC) (h0:ls≠0) (ha:a≠ls) (hb:b≠ls):ls < z:=by
 rcases (D7 ..).mp h with rfl | rfl | rfl | hlt
 . exact absurd rfl h0
 . exact absurd rfl ha
 . exact absurd rfl hb
 . exact hlt
lemma G3 {ls a b z:ℕ} (h:ls < z):i5 ls a b z=AC:=(D7 ..).mpr (inr (inr (inr h)))
lemma Da {ls a b z:ℕ} (h:b=ls):i5 ls a b z=AC:=(D7 ..).mpr (inr (inr (inl h)))
lemma aC (l q i:ℕ) (d:ac) (f sz ls pz:ℕ) (ws:W J)
  (a:J) (k:W J) (P:g8->ac) :
  ∀ j g,
   (G1 l q i d f sz ls pz ws a (e0 d a) k j g (lor (a9 d k) (a9 d g))).any P=AC <->
   ∃ m1 b e,j=m1.reverse++b::e /\
    ∃ io:ac,(u0 l q i d f sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d k) (a9 d (m1++g))) (f0 k (m1++g) e) e io).any P=AC:=by
 have r:∀ (p m:W J) (b:J),lor (lor (a9 d p) (a9 d m)) (e0 d b)=lor (a9 d p) (a9 d (b::m)):=fun p m b=>by
  change (a9 d p|||a9 d m)|||e0 d b=a9 d p|||(e0 d b|||a9 d m);rw[bk,bl (a9 d m) (e0 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[G1,bc,ae,false_iff,not_exists,not_and];intro m1 _ _ h;cases m1.reverse<;>simp at h
 | cons b e ih =>
  intro g;simp only[G1,aq,af,r,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨m1,b',post',o,io,h3⟩)
    . exact ⟨[],b,e,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,e,rfl,AC,by simpa using h2⟩
    . exact ⟨m1++[b],b',post',by simpa[AL,bd] using o,io,by simpa[bd] using h3⟩
  . rintro ⟨m1,b',post',o,io,h3⟩;rcases v0 o with ⟨rfl,h0⟩ | ⟨m',rfl,n⟩
    . simp only[cs] at h0;rcases h0 with ⟨rfl,rfl⟩
      cases io
      . exact inl (inl (by simpa using h3))
      . exact inl (inr (by simpa using h3))
    . exact inr ⟨m',b',post',n,io,by simpa[bd] using h3⟩
lemma aE (m o k:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W J) (P:g8->ac) :
  ∀ l g,
   (k5 m o k d j sz ls pz ws l g (a9 d g)).any P=AC <->
   ∃ p1 a i b e,l=p1.reverse++a::(i.reverse++b::e) /\
    ∃ io:ac,(u0 m o k d j sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d (p1++g)) (a9 d i)) (f0 (p1++g) i e) e io).any P=AC:=by
 have n:∀ (x:J) (xs:W J),lor (a9 d xs) (e0 d x)=a9 d (x::xs):=fun x xs=>bl _ _;have h0:∀ g:W J,a9 d g=lor (a9 d g) (a9 d []):=fun g=>by change a9 d g=a9 d g|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k5,bc,ae,false_iff,not_exists,not_and];intro p1 _ _ _ _ h;cases p1.reverse<;>simp at h
 | cons a rest ih =>
  intro g;simp only[k5,aq,af,n,ih (a::g)];rw[h0 g,aC];constructor
  . rintro (⟨i,b,e,f,io,h1⟩ | ⟨p1,a',i,b,e,f,io,h2⟩)
    . exact ⟨[],a,i,b,e,by simpa using congrArg (a::·) f,io,by simpa using h1⟩
    . exact ⟨p1++[a],a',i,b,e,by simpa[AL,bd] using congrArg (a::·) f,io,by simpa[bd] using h2⟩
  . rintro ⟨p1,a',i,b,e,p,io,h1⟩;rcases v0 p with ⟨rfl,h0'⟩ | ⟨p',rfl,f⟩
    . simp only[cs] at h0';rcases h0' with ⟨rfl,f⟩;exact inl ⟨i,b,e,f,io,by simpa using h1⟩
    . exact inr ⟨p',a',i,b,e,f,io,by simpa[bd] using h1⟩
lemma Gx (k l j:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W J) (P:g8->ac) :
  (k5 k l j d g sz ls pz ws ws [] 0).any P=AC <->
  ∃ i a f b e,e8 ws=i.reverse++a::(f.reverse++b::e) /\
   ∃ io:ac,(l5 k l j d g sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d i) (a9 d f)) i f e io).any P=AC:=by
 have m:=aE k l j d g sz ls pz ws P ws [];simp only[z8,AN] at m;rw[m]
 let K (dir:ac) i a f b e:=∃ io:ac,
  (if dir then u0 k l j d g sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d i) (a9 d f)) (f0 i f e) e io
   else l5 k l j d g sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d i) (a9 d f)) i f e io).any P=AC
 have n:∀ (h:J) (tl:W J) (dir:ac),
   (∃ i a f b e,h::tl=i.reverse++a::(f.reverse++b::e)/\K dir i a f b e) ->
   (∃ i a f b e,h::tl.reverse=i.reverse++a::(f.reverse++b::e)/\K (!dir) i a f b e):=by
  rintro h tl dir ⟨i,a,f,b,e,q,io,o⟩;rcases v0 q with ⟨rfl,h0⟩ | ⟨p',rfl,p⟩
  . simp only[cs] at h0;rcases h0 with ⟨rfl,p⟩;refine ⟨[],h,e,b,f,?_,io,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simpa using this
    . cases dir<;>simpa only[↓reduceIte,ae,ai,aj,aD] using o
  . refine ⟨e++[h],b,f.reverse,a,p',?_,io,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simp only[AL,List.reverse_singleton,AF,AQ];exact congrArg (h::·) this
    . cases dir<;>simpa only[↓reduceIte,ae,ai,aj,Zz,AQ] using o
 cases ws with
 | nil=>simp only[e8];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h tl =>
  simp only[e8];constructor
  . exact fun hx=>by simpa only[K,ai,ae,↓reduceIte] using n h tl AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,aj,↓reduceIte,AQ] using n h tl.reverse AB (by simpa only[K,ae,↓reduceIte] using hx)
lemma N3 (x:J) (xs:W J):lor (d8 xs) x.s1=d8 (x::xs):=bl _ _
lemma E3 (x:J) (xs:W J):lor (b5 xs) x.s0=b5 (x::xs):=bl _ _
lemma v6 (p m:W J) (x:J):lor (lor (d8 p) (d8 m)) x.s1=lor (d8 p) (d8 (x::m)):=by
 change (d8 p|||d8 m)|||x.s1=d8 p|||(x.s1|||d8 m);rw[bk,bl (d8 m) x.s1]
lemma o3 (p m:W J) (x:J):lor (lor (b5 p) (b5 m)) x.s0=lor (b5 p) (b5 (x::m)):=by
 change (b5 p|||b5 m)|||x.s0=b5 p|||(x.s0|||b5 m);rw[bk,bl (b5 m) x.s0]
lemma N2 (p:W J):d8 p=lor (d8 p) (d8 []):=by change d8 p=d8 p|||0;simp
lemma E2 (p:W J):b5 p=lor (b5 p) (b5 []):=by change b5 p=b5 p|||0;simp
lemma Jk (a:J):a.s1=d8 [a]:=by change a.s1=a.s1|||0;simp
lemma Dw (a:J):a.s0=b5 [a]:=by change a.s0=a.s0|||0;simp
lemma M6 {x y:ℕ} (h:ble x y=AB):y < x:=by
 by_contra d;rw[ble_eq.mpr (cz d)] at h;cases h
lemma y3 {x y:ℕ} (h:y < x):ble x y=AB:=by
 cases hb:ble x y with | false=>rfl | true=>have:=ble_eq.mp hb;omega
lemma A0 {x y:ℕ} (h:x≠y):beq x y=AB:=by
 cases hb:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp hb) h
lemma I5 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma aX (ls:ℕ) (ws':W J) (k l:q2) :
  q0 ls k l (d7 ws')=AC ->
   ∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
    ((i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
     k a b (lor (d8 d) (d8 e)) (d8 f) (lor (b5 d) (b5 e)) (b5 f) d e (d7 f) (land a.tt b.tt)=AC) \/
     (i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
     l a b (lor (d8 d) (d8 e)) (d8 f) (lor (b5 d) (b5 e)) (b5 f) d e (d7 f) (lor a.tt b.tt)=AC)):=by
 let S1 p m:=lor (d8 p) (d8 m);let S0 p m:=lor (b5 p) (b5 m)
 let Goal:=∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
  ((i5 ls a.tt b.tt (land a.tt b.tt)=AC/\k a b (S1 d e) (d8 f) (S0 d e) (b5 f) d e (d7 f) (land a.tt b.tt)=AC) \/
   (i5 ls a.tt b.tt (lor a.tt b.tt)=AC/\l a b (S1 d e) (d8 f) (S0 d e) (b5 f) d e (d7 f) (lor a.tt b.tt)=AC))
 have v:∀ a d g e,ws'=d.reverse++a::(e.reverse++g)->(ls=0\/a.tt=ls) ->
   B1 k l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i z0 h;unfold B1 at h;simp only[d7] at h;rw[e9,e9,af,af] at h;rcases h with h1 | h2 | h3
   . exact ⟨d,a,e,b,f,i,inl ⟨(D7 ..).mpr (by tauto),h1⟩⟩
   . exact ⟨d,a,e,b,f,i,inr ⟨(D7 ..).mpr (by tauto),h2⟩⟩
   . dsimp only[S1,S0] at h3 ⊢;rw[v6,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) z0 h3
 have zc:∀ a d g e,ws'=d.reverse++a::(e.reverse++g) ->
   K4 ls k l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold K4 at h;simp only[d7] at h;rw[e9,af] at h;rcases h with h1 | h2
   . simp only[i0,I6] at h1
     by_cases s:beq b.tt ls=AC
     . simp only[s,↓reduceIte,af] at h1;have zb:=beq_eq.mp s;rcases h1 with zf | ze
       . exact ⟨d,a,e,b,f,i,inl ⟨Da zb,zf⟩⟩
       . exact ⟨d,a,e,b,f,i,inr ⟨Da zb,ze⟩⟩
     . simp only[s,ae,↓reduceIte] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨G3 (M6 j),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
   . dsimp only[S1,S0] at h2 ⊢;rw[v6,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
 have zd:∀ a d g e,ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   K3 ls k l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i o h;unfold K3 at h;simp only[d7] at h;rw[e9,e9,af,af] at h;rcases h with h1 | h2 | h3
   . simp only[i0] at h1
     by_cases s:beq b.tt ls=AC
     . simp only[s,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨Da (beq_eq.mp s),h1⟩⟩
     . simp only[s,ae,↓reduceIte] at h1
       cases y:ble b.tt ls
       . simp only[y,ae,↓reduceIte] at h1
         cases u:ble (land a.tt b.tt) ls
         . simp only[u,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨G3 (M6 u),h1⟩⟩
         . simp only[u,↓reduceIte,ae] at h1
       . simp only[y,↓reduceIte,ae] at h1
   . exact ⟨d,a,e,b,f,i,inr ⟨G3 (lt_of_lt_of_le o (L5 a.tt b.tt)),h2⟩⟩
   . dsimp only[S1,S0] at h3 ⊢;rw[v6,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) o h3
 have z2:∀ a d g e,ws'=d.reverse++a::(e.reverse++g) ->
   E5 ls l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold E5 at h;simp only[d7] at h
   cases q:ble (lor a.tt (lor b.tt (i6 f))) ls
   . simp only[q] at h;rw[e9,af] at h;rcases h with h1 | h2
     . simp only[i0] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨G3 (M6 j),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
     . dsimp only[S1,S0] at h2 ⊢;rw[v6,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
   . simp only[q,i0,ae] at h
 have x:∀ a d g e,ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   D9 l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i o h;unfold D9 at h;simp only[d7] at h;rw[e9,af] at h;rcases h with h1 | h2
   . exact ⟨d,a,e,b,f,i,inr ⟨G3 (lt_of_lt_of_le o (L5 a.tt b.tt)),h1⟩⟩
   . dsimp only[S1,S0] at h2 ⊢;rw[v6,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) o h2
 have za:∀ a d g e,ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   E4 ls k l a d (d7 g) e (S1 d e) (S0 d e)=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i o h;unfold E4 at h;simp only[d7] at h
   cases q:ble (lor b.tt (i6 f)) ls
   . simp only[q] at h;rw[e9,e9,af,af] at h;rcases h with h1 | h2 | h3
     . simp only[i0] at h1
       cases y:ble b.tt ls
       . simp only[y,ae,↓reduceIte] at h1
         cases u:ble (land a.tt b.tt) ls
         . simp only[u,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨G3 (M6 u),h1⟩⟩
         . simp only[u,↓reduceIte,ae] at h1
       . simp only[y,↓reduceIte,ae] at h1
     . exact ⟨d,a,e,b,f,i,inr ⟨G3 (lt_of_lt_of_le o (L5 a.tt b.tt)),h2⟩⟩
     . dsimp only[S1,S0] at h3 ⊢;rw[v6,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) o h3
   . simp only[q] at h;rw[e9,af] at h;rcases h with h1 | h2
     . exact ⟨d,a,e,b,f,i,inr ⟨G3 (lt_of_lt_of_le o (L5 a.tt b.tt)),h1⟩⟩
     . dsimp only[S1,S0] at h2 ⊢;rw[v6,o3] at h2;exact x a d f (b::e) (by simpa[be,bd] using i) o h2
 have w:∀ g d,ws'=d.reverse++g->ls=0 ->
   E6 k l (d7 g) d (d8 d) (b5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a n ih =>
   intro d i z0 h;unfold E6 at h;simp only[d7] at h;rw[e9,af] at h;rcases h with h1 | h2
   . exact v a d n [] (by simpa using i) (inl z0) (by simpa only[S1,S0,<- N2,<- E2] using h1)
   . rw[N3,E3] at h2;exact ih (a::d) (by simpa[be,bd] using i) z0 h2
 have z:∀ g d,ws'=d.reverse++g ->
   I8 ls k l (d7 g) d (d8 d) (b5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a n ih =>
   intro d i h;unfold I8 at h;simp only[d7] at h;rw[e9,af] at h;rcases h with h1 | h2
   . rw[N2 d,E2 d,i0] at h1
     by_cases t:beq a.tt ls=AC
     . simp only[t,↓reduceIte] at h1;exact v a d n [] (by simpa using i) (inr (beq_eq.mp t)) h1
     . simp only[t,ae,↓reduceIte] at h1
       cases j:ble a.tt ls
       . rw[j] at h1;exact zd a d n [] (by simpa using i) (M6 j) h1
       . rw[j] at h1;exact zc a d n [] (by simpa using i) h1
   . rw[N3,E3] at h2;exact ih (a::d) (by simpa[be,bd] using i) h2
 have z1:∀ g d,ws'=d.reverse++g ->
   E7 ls k l (d7 g) d (d8 d) (b5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 r ih =>
   intro d i h;unfold E7 at h;simp only[d7] at h
   cases q:ble (lor a2.tt (i6 r)) ls
   . simp only[q] at h;rw[e9,af] at h;rcases h with h1 | h2
     . rw[N2 d,E2 d] at h1
       cases j:ble a2.tt ls
       . rw[j] at h1;exact za a2 d r [] (by simpa using i) (M6 j) h1
       . rw[j] at h1;exact z2 a2 d r [] (by simpa using i) h1
     . rw[N3,E3] at h2;exact ih (a2::d) (by simpa[be,bd] using i) h2
   . simp only[q,i0,ae] at h
 intro h;unfold q0 at h;rw[i0] at h
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte] at h;exact w ws' [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws' with
   | nil=>cases h
   | cons a n =>
    simp only[d7] at h;rw[i0] at h
    by_cases t:beq a.tt ls=AC
    . simp only[t,↓reduceIte] at h;rw[e9,af] at h;rcases h with h1 | h2
      . exact v a [] n [] rfl (inr (beq_eq.mp t)) h1
      . rw[Jk,Dw] at h2;exact z1 n [a] rfl h2
    . simp only[t,ae,↓reduceIte] at h;exact z (a::n) [] rfl h
lemma bG (ls:ℕ) (ws':W J) (zp:(ws'.map J.tt).Nodup) (p n:q2)
  {j l k:W J} {a b:J} (zi:ws'=j.reverse++a::(l.reverse++b::k))
  (o:(i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
       p a b (lor (d8 j) (d8 l)) (d8 k) (lor (b5 j) (b5 l)) (b5 k) j l (d7 k) (land a.tt b.tt)=AC) \/
       (i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
       n a b (lor (d8 j) (d8 l)) (d8 k) (lor (b5 j) (b5 l)) (b5 k) j l (d7 k) (lor a.tt b.tt)=AC)) :
  q0 ls p n (d7 ws')=AC:=by
 let S1 m:=lor (d8 j) (d8 m);let S0 m:=lor (b5 j) (b5 m);let M d m0:=∃ m1,d=m1.reverse++b::k/\l=m1++m0;let P d p0:=∃ p1,d=p1.reverse++a::(l.reverse++b::k)/\j=p1++p0
 have z1:∀ d m0,M d m0->B1 p n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩;unfold B1;simp only[d7];rw[e9,e9,af,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;rcases o with ⟨_,h1⟩ | ⟨_,h2⟩
     . exact inl h1
     . exact inr (inl h2)
   . dsimp only[S1,S0];rw[v6,o3];exact inr (inr (ih (x::m0) ⟨m',f,by simpa[bd] using hm⟩))
 have zq:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->M d m0 ->
   K4 ls p n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 e g u ⟨m1,hr,hm⟩;unfold K4;simp only[d7];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;left;simp only[i0,I6]
     by_cases w:beq x.tt ls=AC
     . simp only[w,↓reduceIte,af];rcases o with ⟨_,h1⟩ | ⟨_,h2⟩
       . exact inl h1
       . exact inr h2
     . simp only[w,ae,↓reduceIte];have q:x.tt≠ls:=fun he=>w (beq_eq.mpr he);rcases o with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (B4 i e g q) (Nat.not_lt.mpr (le_trans (P4 a.tt x.tt) u))
       . simp only[y3 (B4 i e g q),ae,↓reduceIte];exact h2
   . dsimp only[S1,S0];rw[v6,o3];exact inr (ih (x::m0) e g u ⟨m',f,by simpa[bd] using hm⟩)
 have zr:∀ d m0,ls≠0->a.tt≠ls->M d m0 ->
   K3 ls p n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 e g ⟨m1,hr,hm⟩;unfold K3;simp only[d7];rw[e9,e9,af,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;rcases o with ⟨i,h1⟩ | ⟨_,h2⟩
     . left;simp only[i0]
       by_cases w:beq x.tt ls=AC
       . simp only[w,↓reduceIte];exact h1
       . simp only[w,ae,↓reduceIte];have ze:=B4 i e g (fun he=>w (beq_eq.mpr he));simp only[y3 (lt_of_lt_of_le ze (Cb a.tt x.tt)),y3 ze,ae,↓reduceIte];exact h1
     . exact inr (inl h2)
   . dsimp only[S1,S0];rw[v6,o3];exact inr (inr (ih (x::m0) e g ⟨m',f,by simpa[bd] using hm⟩))
 have zl:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->(∀ x ∈ d,x.tt≠ls)->M d m0 ->
   E5 ls n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 e g u hne ⟨m1,hr,hm⟩;have r:b ∈ x::tl:=by rw[hr];simp
   have q:b.tt≠ls:=hne b r
   have za:ls < lor a.tt b.tt:=by
    rcases o with ⟨i,_⟩ | ⟨i,_⟩
    . exact absurd (B4 i e g q) (Nat.not_lt.mpr (le_trans (P4 a.tt b.tt) u))
    . exact B4 i e g q
   have s:ble (lor a.tt (lor x.tt (i6 tl))) ls=AB :=
    y3 (lt_of_lt_of_le za (cJ (ws:=x::tl) r))
   unfold E5;simp only[d7,s];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;rcases o with ⟨i,_⟩ | ⟨_,h2⟩
     . exact absurd (B4 i e g q) (Nat.not_lt.mpr (le_trans (P4 a.tt x.tt) u))
     . left;simp only[y3 za];exact h2
   . dsimp only[S1,S0];rw[v6,o3];exact inr (ih (x::m0) e g u (fun z hz=>hne z (by simp[hz])) ⟨m',f,by simpa[bd] using hm⟩)
 have zc:∀ d m0,M d m0 ->
   (n a b (S1 l) (d8 k) (S0 l) (b5 k) j l (d7 k) (lor a.tt b.tt)=AC) ->
   D9 n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩ _;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩ zf;unfold D9;simp only[d7];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;exact inl zf
   . dsimp only[S1,S0];rw[v6,o3];exact inr (ih (x::m0) ⟨m',f,by simpa[bd] using hm⟩ zf)
 have zm:∀ d m0,ls≠0->a.tt≠ls->(∀ x ∈ d,x.tt≠ls)->M d m0 ->
   E4 ls p n a j (d7 d) m0 (S1 m0) (S0 m0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 e g hne ⟨m1,hr,hm⟩;have r:b ∈ x::tl:=by rw[hr];simp
   have q:b.tt≠ls:=hne b r;unfold E4;simp only[d7]
   cases zo:ble (lor x.tt (i6 tl)) ls
   . rw[e9,e9,af,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
     . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;rcases o with ⟨i,h1⟩ | ⟨_,h2⟩
       . left;simp only[i0];have ze:=B4 i e g q;simp only[y3 (lt_of_lt_of_le ze (Cb a.tt x.tt)),y3 ze,ae,↓reduceIte];exact h1
       . exact inr (inl h2)
     . dsimp only[S1,S0];rw[v6,o3];exact inr (inr (ih (x::m0) e g (fun z hz=>hne z (by simp[hz])) ⟨m',f,by simpa[bd] using hm⟩))
   . have zj:b.tt<=ls:=le_trans (Ib (ws:=x::tl) r) (ble_eq.mp zo)
     have zf:n a b (S1 l) (d8 k) (S0 l) (b5 k) j l (d7 k) (lor a.tt b.tt)=AC:=by
      rcases o with ⟨i,_⟩ | ⟨_,h2⟩
      . exact absurd (B4 i e g q) (Nat.not_lt.mpr (le_trans (Cb a.tt b.tt) zj))
      . exact h2
     rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨m',rfl,f⟩
     . simp only[cs] at h0;rcases h0 with ⟨t,f⟩;subst t;subst f;simp only[cq] at hm;subst hm;exact inl zf
     . dsimp only[S1,S0];rw[v6,o3];exact inr (zc tl (x::m0) ⟨m',f,by simpa[bd] using hm⟩ zf)
 have zb:∀ d p0,P d p0->E6 p n (d7 d) p0 (d8 p0) (b5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 ⟨p1,hr,hp⟩;unfold E6;simp only[d7];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨p',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨zd,f⟩;subst zd;simp only[cq] at hp;subst hp;left;rw[N2 j,E2 j];exact z1 tl [] ⟨l,f,by simp⟩
   . rw[N3,E3];exact inr (ih (x::p0) ⟨p',f,by simpa[bd] using hp⟩)
 have zh:∀ d p0,ls≠0->P d p0->I8 ls p n (d7 d) p0 (d8 p0) (b5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 e ⟨p1,hr,hp⟩;unfold I8;simp only[d7];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨p',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨zd,f⟩;subst zd;simp only[cq] at hp;subst hp;left;rw[N2 j,E2 j,i0]
     by_cases y:beq x.tt ls=AC
     . simp only[y,↓reduceIte];exact z1 tl [] ⟨l,f,by simp⟩
     . simp only[y,ae,↓reduceIte];have g:x.tt≠ls:=fun he=>y (beq_eq.mpr he)
       cases zg:ble x.tt ls
       . exact zr tl [] e g ⟨l,f,by simp⟩
       . exact zq tl [] e g (ble_eq.mp zg) ⟨l,f,by simp⟩
   . rw[N3,E3];exact inr (ih (x::p0) e ⟨p',f,by simpa[bd] using hp⟩)
 have zk:∀ d p0,ls≠0->(∀ z ∈ d,z.tt≠ls)->P d p0->E7 ls p n (d7 d) p0 (d8 p0) (b5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 e hne ⟨p1,hr,hp⟩;have z0:a ∈ x::tl:=by rw[hr];simp
   have r:b ∈ x::tl:=by rw[hr];simp
   have g:=hne a z0;have q:=hne b r
   have s:ble (lor x.tt (i6 tl)) ls=AB:=by
    apply y3;rcases o with ⟨i,_⟩ | ⟨i,_⟩
    . exact lt_of_lt_of_le (B4 i e g q) (le_trans (P4 a.tt b.tt) (Ib (ws:=x::tl) z0))
    . exact lt_of_lt_of_le (B4 i e g q) (cK (ws:=x::tl) z0 r)
   unfold E7;simp only[d7,s];rw[e9,af];rcases v0 hr with ⟨rfl,h0⟩ | ⟨p',rfl,f⟩
   . simp only[cs] at h0;rcases h0 with ⟨zd,f⟩;subst zd;simp only[cq] at hp;subst hp;left;rw[N2 j,E2 j]
     cases zg:ble x.tt ls
     . exact zm tl [] e g (fun z hz=>hne z (by simp[hz])) ⟨l,f,by simp⟩
     . exact zl tl [] e g (ble_eq.mp zg) (fun z hz=>hne z (by simp[hz])) ⟨l,f,by simp⟩
   . rw[N3,E3];exact inr (ih (x::p0) e (fun z hz=>hne z (by simp[hz])) ⟨p',f,by simpa[bd] using hp⟩)
 unfold q0;rw[i0]
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte];exact zb ws' [] ⟨j,zi,by simp⟩
 . simp only[h0,ae,↓reduceIte];have e:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws' with
   | nil=>cases j.reverse<;>simp at zi
   | cons hd z2 =>
    simp only[d7];rw[i0]
    by_cases y:beq hd.tt ls=AC
    . simp only[y,↓reduceIte];rw[e9,af];rcases v0 zi with ⟨rfl,h0'⟩ | ⟨p',rfl,v⟩
      . simp only[cs] at h0';rcases h0' with ⟨rfl,v⟩;left;exact z1 z2 [] ⟨l,v,by simp⟩
      . have zn:∀ z ∈ z2,z.tt≠ls:=fun z hz he =>
         (bf.mp zp).1 (az.mpr ⟨z,hz,he.trans (beq_eq.mp y).symm⟩)
        right;rw[Jk,Dw];exact zk z2 [hd] e zn ⟨p',v,rfl⟩
    . simp only[y,ae,↓reduceIte];exact zh (hd::z2) [] e ⟨j,zi,by simp⟩
lemma X2 (ck:J->ac) (ls:ℕ) (i k:z4) (fAnd fOr:q2)
  (hA:∀ a b g d f h tt,
   i a (ck a) b (ck b) g (d8 h) d f (e7 ck h) tt =
   fAnd a b g (d8 h) (lor (b5 d) (b5 f)) (b5 h) d f (d7 h) tt)
  (hO:∀ a b g d f h tt,
   k a (ck a) b (ck b) g (d8 h) d f (e7 ck h) tt =
   fOr a b g (d8 h) (lor (b5 d) (b5 f)) (b5 h) d f (d7 h) tt)
  (ws:W J) :
  B8 ls i k (e7 ck ws)=q0 ls fAnd fOr (d7 ws):=by
 have n:∀ a d e f g,U8 i k a (ck a) d (e7 ck e) f g=B1 fAnd fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[U8,B1,e7,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have t:∀ a d e f g,Gm ls i k a (ck a) d (e7 ck e) f g=K4 ls fAnd fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gm,K4,e7,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have u:∀ a d e f g,Gl ls i k a (ck a) d (e7 ck e) f g=K3 ls fAnd fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gl,K3,e7,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have r:∀ a d e f g,Ec ls k a (ck a) d (e7 ck e) f g=E5 ls fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Ec,E5,e7,d7] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have m:∀ a d e f g,Dq k a (ck a) d (e7 ck e) f g=D9 fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Dq,D9,e7,d7] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have s:∀ a d e f g,Eb ls i k a (ck a) d (e7 ck e) f g=E4 ls fAnd fOr a d (d7 e) f g (lor (b5 d) (b5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Eb,E4,e7,d7] at ih ⊢;rw[hA,hO,o3,m,ih (b::f) (lor g b.s1)]
 have q:∀ e d j,Ed i k (e7 ck e) d j=E6 fAnd fOr (d7 e) d j (b5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Ed,E6,e7,d7] at ih ⊢;rw[E3,ih,E2 d,n]
 have p:∀ e d j,Ee ls i k (e7 ck e) d j=I8 ls fAnd fOr (d7 e) d j (b5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Ee,I8,e7,d7] at ih ⊢;rw[E3,ih,E2 d,u,t,n]
 have o:∀ e d j,Ef ls i k (e7 ck e) d j=E7 ls fAnd fOr (d7 e) d j (b5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[Ef,E7,e7,d7] at ih ⊢;rw[E3,ih,E2 d,s,r]
 unfold B8 q0
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[e7,d7] at hg ⊢;rw[Dw a,hg,o l [a] a.s1,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma Gw (q n j e ls pz:ℕ) (m:ℕ->ℕ->W J->ac) (ws:W J) :
  I0 q n j e ls pz m ws (j3 (e8 ws)) =
   q0 ls
    (fun a b _ _ g o d h i tt=>H9 n j e pz m ws a b g o d h (j3 (k8 i)) tt)
    (fun a b _ _ g o d h i tt=>D3 q n j e pz m ws a b g o d h (j3 (k8 i)) tt)
    (d7 (e8 ws)):=by
 let dA:=W9 j e pz m ws;let dO:=X5 q j e pz m ws;let fA:q2:=fun a b _ _ g o d h i tt=>H9 n j e pz m ws a b g o d h (j3 (k8 i)) tt;let fO:q2:=fun a b _ _ g o d h i tt=>D3 q n j e pz m ws a b g o d h (j3 (k8 i)) tt
 have hF:∀ a d f h k g,Bf n dA dO a a.tt a.lo a.hi d (j3 f) h g=B1 fA fO a d (d7 f) h k g:=by
  intro a d f;induction f with | nil=>intro _ _ _;rfl | cons b i ih=>intro h k g;dsimp only[Bf,B1,j3,d7] at ih ⊢;rw[ih (b::h) (lor k b.s1) (lor g b.s0)];dsimp only[fA,fO,dA,dO,H9,D3];rw[i4]
 have x:∀ a d f h k g,Dy n ls dO a a.tt a.lo a.hi d (j3 f) h g=E5 ls fO a d (d7 f) h k g:=by
  intro a d f;induction f with | nil=>intro _ _ _;rfl | cons b i ih=>intro h k g;dsimp only[Dy,E5,j3,d7] at ih ⊢;rw[ih (b::h) (lor k b.s1) (lor g b.s0)];dsimp only[fO,dO,D3];rw[i4]
 have s:∀ a d f h k g,Do n dO a a.tt a.lo a.hi d (j3 f) h g=D9 fO a d (d7 f) h k g:=by
  intro a d f;induction f with | nil=>intro _ _ _;rfl | cons b i ih=>intro h k g;dsimp only[Do,D9,j3,d7] at ih ⊢;rw[ih (b::h) (lor k b.s1) (lor g b.s0)];dsimp only[fO,dO,D3];rw[i4]
 have y:∀ a d f h k g,Dx n ls dA dO a a.tt a.lo a.hi d (j3 f) h g=E4 ls fA fO a d (d7 f) h k g:=by
  intro a d f;induction f with | nil=>intro _ _ _;rfl | cons b i ih=>intro h k g;dsimp only[Dx,E4,j3,d7] at ih ⊢;rw[ih (b::h) (lor k b.s1) (lor g b.s0),s];dsimp only[fA,fO,dA,dO,H9,D3];rw[i4]
 have w:∀ f d p l,Dz n dA dO (j3 f) d l=E6 fA fO (d7 f) d p l:=by
  intro f;induction f with | nil=>intro _ _ _;rfl | cons a r ih=>intro d p l;dsimp only[Dz,E6,j3,d7] at ih ⊢;rw[ih (a::d) (lor p a.s1) (lor l a.s0),hF]
 have t:∀ f d p l,Ea n ls dA dO (j3 f) d l=E7 ls fA fO (d7 f) d p l:=by
  intro f;induction f with | nil=>intro _ _ _;rfl | cons a2 rest2 ih=>intro d p l;dsimp only[Ea,E7,j3,d7] at ih ⊢;rw[ih (a2::d) (lor p a2.s1) (lor l a2.s0),y,x]
 change I0 q n j e ls pz m ws (j3 (e8 ws))=q0 ls fA fO (d7 (e8 ws));unfold I0
 cases h0:beq ls 0
 . cases u:e8 ws with
   | nil=>unfold q0;simp only[h0,j3,d7]
   | cons a r =>
    dsimp only[j3]
    cases v:beq a.tt ls
    . rw[I4,u]
    . unfold q0;simp only[h0,d7,v];dsimp only[dA,dO,fA,fO] at t hF ⊢;rw[t r [a] a.s1 a.s0,hF a [] r [] 0 0]
 . unfold q0;simp only[h0];exact w (e8 ws) [] 0 0
lemma K8 (n o j:ℕ) (d:ac) (i sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (k m:q2)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i5 ls a.tt b.tt (land a.tt b.tt)=AC ->
   k a b (lor (d8 f) (d8 g)) (d8 e) (lor (b5 f) (b5 g)) (b5 e) f g (d7 e) (land a.tt b.tt)=AC ->
   (l5 n o j d i sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d f) (a9 d g)) f g e AB).any (fun s=>l s.ls s.pz s.ws)=AC)
  (t:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=AC ->
   m a b (lor (d8 f) (d8 g)) (d8 e) (lor (b5 f) (b5 g)) (b5 e) f g (d7 e) (lor a.tt b.tt)=AC ->
   (l5 n o j d i sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d f) (a9 d g)) f g e AC).any (fun s=>l s.ls s.pz s.ws)=AC) :
  q0 ls k m (d7 (e8 ws))=AC ->
   (k5 n o j d i sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC:=by
 intro h;obtain ⟨f,a,g,b,e,p,q⟩:=aX ls (e8 ws) k m h;rw[Gx];refine ⟨f,a,g,b,e,p,?_⟩;rcases q with ⟨hp,hd⟩ | ⟨hp,hd⟩
 . exact ⟨AB,r a b f g e p hp hd⟩
 . exact ⟨AC,t a b f g e p hp hd⟩
lemma K6 (o p i:ℕ) (d:ac) (h sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:(ws.map J.tt).Nodup) (j n:q2)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (l5 o p i d h sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d f) (a9 d g)) f g e AB).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
   j a b (lor (d8 f) (d8 g)) (d8 e) (lor (b5 f) (b5 g)) (b5 e) f g (d7 e) (land a.tt b.tt)=AC)
  (u:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (l5 o p i d h sz ls pz ws a b (e0 d a) (e0 d b) (lor (a9 d f) (a9 d g)) f g e AC).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   n a b (lor (d8 f) (d8 g)) (d8 e) (lor (b5 f) (b5 g)) (b5 e) f g (d7 e) (lor a.tt b.tt)=AC) :
  (k5 o p i d h sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC ->
   q0 ls j n (d7 (e8 ws))=AC:=by
 intro m;rw[Gx] at m;obtain ⟨f,a,g,b,e,q,io,l⟩:=m;apply bG ls (e8 ws) (((M0 ws).map J.tt).nodup_iff.mpr t) j n q
 cases io
 . exact inl (r a b f g e q l)
 . exact inr (u a b f g e q l)
lemma X0 (m j e d ls pz:ℕ) (i:ℕ->ℕ->W J->ac)
  (ws:W J) (g:ac) (a b:J) (h:ℕ) (n o f:W J) :
  (AA AB
   (if g then D3 m j e (shiftRight e 5) pz i ws a b h (b5 f) n o (j3 f) (lor a.tt b.tt)
    else H9 j e (shiftRight e 5) pz i ws a b h (b5 f) n o (j3 f) (land a.tt b.tt))
   (i5 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
  (l5 m j e AB d (succ d) ls pz ws a b a.s0 b.s0 h n o f g).any
   (fun s=>i s.ls s.pz s.ws):=by
 have l:ble (succ d) d=AB:=y3 (by omega);have k:ble (succ (succ d)) d=AB:=y3 (by omega)
 cases g<;>(
  unfold H9 W9 D3 X5 j2 j4 l5;simp only[i0,eK,cI,g1,al,ae,↓reduceIte]
  first
  | (cases i5 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor h (a9 AB f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) j<;>cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e<;>cases o8 (land a.tt b.tt) ws<;>simp[l,k,o7])
  | (cases i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor h (a9 AB f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) j<;>cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e<;>cases o9 m (lor a.tt b.tt) ws<;>simp[l,k,o7]))
lemma Hv (g l e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  I0 g l e (shiftRight e 5) ls pz f ws (j3 (e8 ws))=AC ->
   (k5 g l e AB d (succ d) ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 intro h;rw[Gw] at h;refine K8 g l e AB d (succ d) ls pz f ws _ _ ?_ ?_ h
 . intro a b i k j _ m o;simp only[i4] at o;have n:=X0 g l e d ls pz f ws AB a b (lor (b5 i) (b5 k)) i k j;simp only[ae,↓reduceIte,e0,g1] at n ⊢;rw[<- n];exact f8 m o
 . intro a b i k j _ m o;simp only[i4] at o;have n:=X0 g l e d ls pz f ws AC a b (lor (b5 i) (b5 k)) i k j;simp only[↓reduceIte,e0,g1] at n ⊢;rw[<- n];exact f8 m o
lemma He (g k e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J)
  (m:(ws.map J.tt).Nodup) :
  (k5 g k e AB d (succ d) ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=AC ->
   I0 g k e (shiftRight e 5) ls pz f ws (j3 (e8 ws))=AC:=by
 intro hkids;rw[Gw];refine K6 g k e AB d (succ d) ls pz f ws m _ _ ?_ ?_ hkids
 . intro a b h j i _ hk;have l:=X0 g k e d ls pz f ws AB a b (lor (b5 h) (b5 j)) h j i;simp only[ae,↓reduceIte,e0,g1] at l hk;rw[<- l] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[i4,g1] using hd⟩
 . intro a b h j i _ hk;have l:=X0 g k e d ls pz f ws AC a b (lor (b5 h) (b5 j)) h j i;simp only[↓reduceIte,e0,g1] at l hk;rw[<- l] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[i4,g1] using hd⟩
lemma X4 (i q d e sz ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (u:sz<=e) (f:ac) (a b:J) (o:ℕ) (n p g:W J) :
  (AA AB
   (let m:=sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (Z4 i q d (shiftRight d 5) e sz pz j ws f a b o (b5 g) n p (d7 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) m
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land m d) d))
   (i5 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l5 i q d AB e sz ls pz ws a b a.s0 b.s0 o n p g f).any (fun s=>j s.ls s.pz s.ws):=by
 have l:ble (sub sz 1) e=AC:=I5 (by omega);have k:ble sz e=AC:=ble_eq.mpr u;have h:∀ c:ac,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:ac,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c1&&c2)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have t:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c2&&c1)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have r:∀ x1 x2 x3 x4:ac,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold Z4 j2 j4 l5
 simp only[i0,I6,t6,i4,g1,l,k,
  al,ak,aj,an,ao,ap]
 cases f<;>(
  simp only[ae,↓reduceIte]
  first
  | (cases i5 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ai,ae];cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ai,ae];cases o8 (land a.tt b.tt) ws;(case false=>simp only[aj,ae,↓reduceIte,h,bq,bc]))
  | (cases i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ai,ae];cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ai,ae];cases o9 i (lor a.tt b.tt) ws;(case false=>simp only[aj,ae,↓reduceIte,h,bq,bc]))
  simp only[↓reduceIte,ai,ae,aq,o6,o7];rw[r];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (t _ _ _)) (t _ _ _)) (h2 _ _ _))
lemma cP (g l e d sz ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J)
  (p:sz<=d) :
  Q6 g l e (shiftRight e 5) d sz ls pz f ws (d7 (e8 ws))=AC ->
   (k5 g l e AB d sz ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 intro h;unfold Q6 at h;refine K8 g l e AB d sz ls pz f ws _ _ ?_ ?_ h
 . intro a b i k j _ m o;have n:=X4 g l e d sz ls pz f ws p AB a b (lor (b5 i) (b5 k)) i k j;simp only[ae,↓reduceIte,e0,g1] at n ⊢;rw[<- n];exact f8 m o
 . intro a b i k j _ m o;have n:=X4 g l e d sz ls pz f ws p AC a b (lor (b5 i) (b5 k)) i k j;simp only[↓reduceIte,e0,g1] at n ⊢;rw[<- n];exact f8 m o
lemma aZ (g k e d sz ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J)
  (n:(ws.map J.tt).Nodup) (m:sz<=d) :
  (k5 g k e AB d sz ls pz ws ws [] 0).any (fun s=>f s.ls s.pz s.ws)=AC ->
   Q6 g k e (shiftRight e 5) d sz ls pz f ws (d7 (e8 ws))=AC:=by
 intro hkids;unfold Q6;refine K6 g k e AB d sz ls pz f ws n _ _ ?_ ?_ hkids
 . intro a b h j i _ hk;have l:=X4 g k e d sz ls pz f ws m AB a b (lor (b5 h) (b5 j)) h j i;simp only[ae,↓reduceIte,e0,g1] at l hk;rw[<- l] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g1] using hd⟩
 . intro a b h j i _ hk;have l:=X4 g k e d sz ls pz f ws m AC a b (lor (b5 h) (b5 j)) h j i;simp only[↓reduceIte,e0,g1] at l hk;rw[<- l] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g1] using hd⟩
lemma Co (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   v5 i l e j ls pz d k ws o g=AC ->
    (y7 i l e f sz ls pz ws o g (b5 g)).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have p:ble sz f=AC:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (v5 i l e j ls pz d k ws m (a::g)) AC _=AC at h;rw[e9,af] at h;simp only[y7,aq,af];rcases h with h1 | h2
  . left;unfold M5;simp only[Dm,i0,Ji,g1] at h1
    by_cases hw:beq (lor j a.s1) l=AC
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:G4 ls a.tt (xor i a.tt)=AC
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AC
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:w5 i (xor i a.tt) ws=AC
          . simp only[hf,↓reduceIte,I6,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             o6,List.any_cons,bc,bq,p,ak,
             <- u,g1,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a9 AB g) (a9 AB m)) a.a0) l=AC
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AC
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AC
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (a9 AB g) (a9 AB m)) a.a0) a.s0) l=AC
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b5 (a::g)=lor (b5 g) a.s0:=by
     change a.s0|||b5 g=b5 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
lemma H4 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:e5) (tt:ℕ) :
  L1 j e d pz h ws a b i f k l g tt =
  q3 j e d pz AB h ws a AB b AB i f k l g tt:=by
 unfold L1 q3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[i0]
lemma H5 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:e5) (tt:ℕ) :
  L6 i k e d pz h ws a b j f l m g tt =
  q4 i k e d pz AB h ws a AB b AB j f l m g tt:=by
 unfold L6 q4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[i0]
lemma M1 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:e5) (tt:ℕ) :
  R4 l e d pz h ws a ka b kb j f i k g tt =
  q3 l e d pz AB h ws a ka b kb j f i k g tt:=by
 unfold R4
 cases ka<;>cases kb
 . exact H4 ..
 . simp[X3,q3,i0]
 . simp[X3,q3,i0]
 . rfl
lemma M4 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:e5) (tt:ℕ) :
  R7 i m e d pz h ws a ka b kb k f j l g tt =
  q4 i m e d pz AB h ws a ka b kb k f j l g tt:=by
 unfold R7
 cases ka<;>cases kb
 . exact H5 ..
 . simp[X6,q4,i0]
 . simp[X6,q4,i0]
 . rfl
lemma Bt {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:e5} {tt:ℕ} :
  q3 m e d pz w0 i ws a AB b AB k f j l g tt=AC ->
  q3 m e d pz w0 i ws a ka b kb k f j l g tt=AC:=by
 unfold q3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i0]<;>tauto
lemma Bu {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:e5} {tt:ℕ} :
  q4 j n e d pz w0 i ws a AB b AB l f k m g tt=AC ->
  q4 j n e d pz w0 i ws a ka b kb l f k m g tt=AC:=by
 unfold q4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i0]<;>tauto
abbrev e6 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev F9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 B2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (B2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    B2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    B2 (xor zlo zhi) fun zs1 =>
    B2 (lor (lor (lor (d8 pre) (d8 mid)) (d8 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA AB (B2 (land zlo zs1) fun zs0=>B2 (xor zs1 zs0) fun za0=>AA (j2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>C1 pre mid (d7 post) fun r=>k nw r) (j4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>C1 pre mid (d7 post) fun r=>k nw r) isOr) (AA (o8 tt ws) (o9 cell tt ws) isOr)
     AA (AA (AA (B2 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (j7 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (B2 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (B2 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma V7 (nw a b:J) (e f d:W J) :
  a9 AB (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty) =
   lor (b5 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 have hp:AW (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty)
   (nw::a::b::f0 e f d):=by
  cases e.isEmpty
  . exact (List.Perm.cons nw (List.Perm.swap a b _)).trans (List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (D2 e f d))))
  . exact List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (D2 e f d)))
 rw[M3 AB hp];exact bF nw a b e f d
lemma F5 (nw a:J) (e f d:W J) :
  a9 AB (nw::a::n6 e f d) =
   lor (lor (lor (lor (b5 e) (b5 f)) (b5 d)) nw.s0) a.s0:=by
 rw[M3 AB (List.Perm.cons nw (List.Perm.cons a (D2 e f d)))];exact bN nw a e f d
lemma eY (m j d f sz ls pz:ℕ) (u k:ℕ->ℕ->W J->ac) (ws:W J)
  (zl:succ sz=f) :
  N4 m j d (shiftRight d 5) (b5 ws) (d4 ws) ls pz u k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k5 m j d AC f sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC \/
   v5 m j d (b5 ws) ls pz AC u ws ws []=AC:=by
 have zc:ble (sub sz 1) f=AC:=I5 (by omega);have zb:ble sz f=AC:=ble_eq.mpr (by omega);have za:ble (succ sz) f=AC:=ble_eq.mpr (by omega);have zf:beq sz f=AB:=A0 (by omega);have ze:beq (succ sz) f=AC:=beq_eq.mpr zl;have zd:beq (succ (succ sz)) f=AB:=A0 (by omega)
 have x:∀ (ck':J->ac) (q:ac) a b g i e,
   e8 ws=g.reverse++a::(i.reverse++b::e) ->
   i5 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if q then q4 m j d (shiftRight d 5) pz (beq (b5 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (d8 g) (d8 i)) (d8 e) g i (e7 ck' e) (lor a.tt b.tt)
    else q3 j d (shiftRight d 5) pz (beq (b5 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (d8 g) (d8 i)) (d8 e) g i (e7 ck' e) (land a.tt b.tt))=AC ->
   (l5 m j d AC f sz ls pz ws a b a.s1 b.s1 (lor (d8 g) (d8 i)) g i e q).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' q a b g i e t o h
  cases q<;>(
   simp only[q3,q4,ae,↓reduceIte] at o h;obtain ⟨zm,h⟩:=f6 h;rw[e9,e9,e9,af,af,af] at h;unfold l5
   simp only[ae,↓reduceIte,o,zm,ai,zc,zb,za,zf,ze,zd,
    aj,ak,an,ao,ap,j1]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1
     first | unfold Q7 at h1 | unfold R0 at h1
     obtain ⟨hf,h1⟩:=f6 h1;simp only[j1] at hb
     (first | unfold j2 at h1 | unfold j4 at h1);simp only[B7,m6] at h1
     simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f6 h2;obtain ⟨hb,h2⟩:=f6 h2;simp only[j1] at hb
     first | unfold I2 at h2 | unfold I3 at h2
     obtain ⟨zi,h2⟩:=f6 h2;obtain ⟨v,h2⟩:=f6 h2;simp only[j1] at v;obtain ⟨r,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold j2 at h2 | unfold j4 at h2);simp only[B7,m6] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af]
     first
     | (have hd:=F4 j (e6 d AB a b) a g i (e7 ck' e);simp only[m6,<- B3,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=F4 j (e6 d AC a b) a g i (e7 ck' e);simp only[m6,<- B3,e6,↓reduceIte] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zi,hb⟩,v⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f6 h3;obtain ⟨hb,h3⟩:=f6 h3;simp only[j1] at hb
     first | unfold I2 at h3 | unfold I3 at h3
     obtain ⟨zh,h3⟩:=f6 h3;obtain ⟨v,h3⟩:=f6 h3;simp only[j1] at v;obtain ⟨r,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold j2 at h3 | unfold j4 at h3);simp only[B7,m6] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af]
     first
     | (have hd:=F4 j (e6 d AB a b) b g i (e7 ck' e);simp only[m6,<- B3,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=F4 j (e6 d AC a b) b g i (e7 ck' e);simp only[m6,<- B3,e6,↓reduceIte] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,v⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zg,h4⟩:=f6 h4;have z2:b5 (e8 ws)=j:=by rw[H8];exact beq_eq.mp zg
     first | unfold Cq at h4 | unfold Ct at h4
     obtain ⟨z1,h4⟩:=f6 h4;obtain ⟨z,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at z=>arg 1;arg 1;rw[<- z2]
     (first | unfold j2 at h4 | unfold j4 at h4);simp only[B7,m6] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af]
     first
     | (have hc:=(V7 (e6 d AB a b) a b g i e).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     | (have hc:=(V7 (e6 d AC a b) a b g i e).symm;simp only[e6,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     right;exact ag.mpr ⟨z1,ag.mpr ⟨z,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have y:∀ (ck':J->ac) (fA fO:z4),
   (∀ a b p l g i e tt,fA a (ck' a) b (ck' b) p l g i e tt=AC->q3 j d (shiftRight d 5) pz (beq (b5 ws) j) k ws a (ck a) b (ck b) p l g i e tt=AC) ->
   (∀ a b p l g i e tt,fO a (ck' a) b (ck' b) p l g i e tt=AC->q4 m j d (shiftRight d 5) pz (beq (b5 ws) j) k ws a (ck a) b (ck b) p l g i e tt=AC) ->
   B8 ls fA fO (e7 ck' (e8 ws))=AC ->
    (k5 m j d AC f sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' fA fO zo zn z0
  rw[X2 ck' ls fA fO
   (fun a b p l _ _ g i e tt=>fA a (ck' a) b (ck' b) p l g i (e7 ck' (k8 e)) tt)
   (fun a b p l _ _ g i e tt=>fO a (ck' a) b (ck' b) p l g i (e7 ck' (k8 e)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[i4])
   (fun _ _ _ _ _ _ _=>by simp only[i4]) (e8 ws)] at z0
  exact K8 m j d AC f sz ls pz k ws _ _
   (fun a b g i e t o h=>by simpa only[e0,j1] using x ck' AB a b g i e t o (by simpa only[i4,ae,↓reduceIte] using zo a b _ _ g i _ _ h))
   (fun a b g i e t o h=>by simpa only[e0,j1] using x ck' AC a b g i e t o (by simpa only[i4,↓reduceIte] using zn a b _ _ g i _ _ h)) z0
 unfold N4
 cases n:beq (b5 ws) j
 . rw[Ic,m6,Il]
   cases (e8 ws).filter (fun w=>!j6 (xor j (d4 ws)) w) with
   | nil =>
    rw[e9,af];rintro (hb | hu)
    . left;unfold Di at hb;rw[Y6] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,M1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,M4];exact id) hb
    . exact inr hu
   | cons u1 zk =>
    cases zk with
    | nil =>
     rw[e9,af];rintro (hb | hu)
     . left;unfold Dj at hb
       exact y (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[M1] at h;exact h) | (rw[H4] at h;exact Bt h))
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[M4] at h;exact h) | (rw[H5] at h;exact Bu h)) hb
     . exact inr hu
    | cons u2 zj =>
     cases zj with
     | nil =>
      intro hb;left;unfold Dk at hb
      exact y (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[M1] at h;exact h) | (rw[H4] at h;exact Bt h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[M4] at h;exact h) | (rw[H5] at h;exact Bu h)) hb
     | cons u3 tl3 =>
      intro hb;left;unfold Cl at hb;exact y (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[H4] at h;exact Bt h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[H5] at h;exact Bu h) hb
 . rw[e9,af];rintro (hb | hu)
   . left;rw[Y6] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) hb
   . exact inr hu
lemma eX (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  S4 l j e (shiftRight e 5) (b5 ws) ls pz k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k5 l j e AC d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub d 1) d=AC:=I5 (le_refl _);have t:ble d d=AC:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AB:=y3 (by omega);have w:beq d d=AC:=beq_eq.mpr rfl;have v:beq (succ d) d=AB:=A0 (by omega);unfold S4
 cases beq (b5 ws) j
 . intro x
   rw[X2 (fun _=>AB) ls _ _
    (fun a b y p _ _ g i f tt=>P5 j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k8 f)) tt)
    (fun a b y p _ _ g i f tt=>P7 l j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[i4])
    (fun _ _ _ _ _ _ _=>by simp only[i4]) (e8 ws)] at x
   refine K8 l j e AC d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[P5,P7] at h;simp only[i4] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨z,h⟩:=f6 h;obtain ⟨m,h⟩:=f6 h;obtain ⟨n,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[j1] at hb m;rw[e9] at m
    (first | unfold j2 at h | unfold j4 at h);simp only[B7,m6] at h
    unfold l5
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     aq,bc,o6,o7,af,bq,e0]
    first
    | (have hd:=V6 j (e6 e AB a b) g i (e7 (fun _=>AB) f);simp only[m6,<- F6,e6,ae,↓reduceIte] at hd;rw[hd] at n)
    | (have hd:=V6 j (e6 e AC a b) g i (e7 (fun _=>AB) f);simp only[m6,<- F6,e6,↓reduceIte] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[I4];unfold Dd;refine K8 l j e AC d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f6 h;rw[e9,af] at h;unfold l5
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,e0]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f6 h1;simp only[j1] at hb;obtain ⟨m,h1⟩:=f6 h1;simp only[j1] at m;obtain ⟨n,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
      (first | unfold j2 at h1 | unfold j4 at h1);simp only[t6,i4] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,o6,o7,af,bq]
      first
      | (have hd:=W6 j (e6 e AB a b) g i (d7 f);simp only[i4,<- F6,e6,ae,↓reduceIte] at hd;rw[hd] at n)
      | (have hd:=W6 j (e6 e AC a b) g i (d7 f);simp only[i4,<- F6,e6,↓reduceIte] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f6 h2;obtain ⟨z1,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j2 at h2 | unfold j4 at h2);simp only[t6,i4] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,o6,o7,af,bq]
        first
        | (have hc:=(F5 (e6 e AB a b) a g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(F5 (e6 e AC a b) a g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f6 h3;obtain ⟨z0,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j2 at h3 | unfold j4 at h3);simp only[t6,i4] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,o6,o7,af,bq]
        first
        | (have hc:=(F5 (e6 e AB a b) b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(F5 (e6 e AC a b) b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma eZ (m n e d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  S5 m n e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) k ws (d7 (e8 ws))=AC ->
   (k5 m n e AC d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub sz 1) d=AC:=I5 (by omega);have t:ble sz d=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have w:beq sz d=AB:=A0 (by omega);have v:beq (succ sz) d=AB:=A0 (by omega)
 have o:∀ (l:ac) a b i j f,
   e8 ws=i.reverse++a::(j.reverse++b::f) ->
   i5 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   F9 m n e d sz pz k ws l a b i j f=AC ->
   (l5 m n e AC d sz ls pz ws a b a.s1 b.s1 (lor (d8 i) (d8 j)) i j f l).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro l a b i j f _ g h
  cases l<;>(
   simp only[F9,ae,↓reduceIte] at g h;rw[j0] at h;obtain ⟨z,h⟩:=f6 h;rw[j0,j0,j0,j0,e9,e9,e9,af,af,af] at h;unfold l5
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,j1]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only[j1] at hb;rw[j0,j0] at h1;(first | unfold j2 at h1 | unfold j4 at h1);simp only[t6,i4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only[j1] at hb;rw[j0] at h2;obtain ⟨y,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw[j0,j0] at h2;(first | unfold j2 at h2 | unfold j4 at h2);simp only[t6,i4] at h2;simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only[j1] at hb;rw[j0] at h3;obtain ⟨x,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw[j0,j0] at h3;(first | unfold j2 at h3 | unfold j4 at h3);simp only[t6,i4] at h3;simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[j0] at h4;obtain ⟨q,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw[j0,j0] at h4;(first | unfold j2 at h4 | unfold j4 at h4);simp only[t6,i4] at h4;simp only[hf,ai,ae,↓reduceIte,aq,o6,o7,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f6 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold S5
 exact K8 m n e AC d sz ls pz k ws _ _
  (fun a b i j f p g h=>by simpa only[e0,j1] using o AB a b i j f p g (by simpa only[F9,j0,ae,↓reduceIte] using h))
  (fun a b i j f p g h=>by simpa only[e0,j1] using o AC a b i j f p g (by simpa only[F9,j0,↓reduceIte] using h))
lemma eL (f i n g e k2:ℕ) (p:ac×g8) :
  l4 f i n g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AC ->
   (y4 i p.2.ws||(u4 f g e (succ (succ k2)) p).any
    (fun q=>l4 f i n g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases s:p.1
 . unfold l4 u4;simp only[s,ae,↓reduceIte,aj,an,X1];unfold Y9;simp only[e9,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d
     cases o:beq (i1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[o] at d;simp only[I4,g1] at d;obtain ⟨m,d⟩:=f6 d;simp only[m,↓reduceIte,AR,bs]
       have w:i1 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r;have hne:i1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at o;cases o
        omega
       exact cP f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ p.2.ws w d
     . rw[o] at d;simp only[Z2,g1] at d;obtain ⟨m,d⟩:=f6 d;simp only[m,↓reduceIte,AR,bs];rw[beq_eq.mp o];exact Hv f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
 . unfold l4 u4;simp only[s,↓reduceIte,ai,ao,X1];unfold Z3;simp only[e9,Z2,I4,Ik,Hs,g1,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;have hle_all:i1 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (i1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AR,bs,af];have hneT:i1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at j;cases j
       cases l:beq (i1 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d;have hne0:i1 p.2.ws≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (i1 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d;have hne1:succ (i1 p.2.ws)≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at k;cases k
           have v:succ (i1 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact eZ f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Co f g e (a9 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;have t:succ (i1 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases eY f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws t (by simpa[g1] using d) with hb | hu
           . exact inl hb
           . exact inr (Co f g e (a9 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g1] using hu))
       . rw[l] at d;rw[af] at d;have u:i1 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact eX f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[g1] using hb)
         . right
           have y:AB=ble (succ (i1 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (i1 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Co f g e (a9 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨m,d⟩:=f6 d;simp only[m,↓reduceIte,AR,bs];rw[beq_eq.mp j];exact Hv f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
lemma Bv (f d g i e k2:ℕ) (ps:W (ac×g8))
  (k:ps.all (fun p=>!y4 d p.2.ws)=AC)
  (j:(ps.flatMap (u4 f i e (succ (succ k2)))).all
   (fun q=>!l4 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  ps.all (fun p=>!l4 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bt] at k j ⊢;intro p hp;have hg:y4 d p.2.ws=AB:=by simpa using k p hp
 rw[cj]
 cases h:l4 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=eL f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u4 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Bx (g d f h e k2:ℕ) (rs:W g8)
  (j:rs.all (fun s=>!y4 d s.ws)=AC)
  (i:(rs.flatMap (fun s=>u4 g h e (succ (succ k2)) (AC,s))).all
   (fun q=>!l4 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  rs.all (fun s=>!l4 g d f h e (succ (succ (succ k2))) AC s.ls s.pz s.ws)=AC:=by
 have h1:=Bv g d f h e k2 (rs.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g0 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def C2 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g0 l)) d) d&&beq (a9 (!beq l.length (k+1)) l) f&&(if beq l.length k then j7 f l else AC)
end FastEval
section Soundness
def R3 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure e4 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u7 pairs w.tt
 hhi:w.hi=u6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:R3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:R3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma n9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:e4 M e d w) :
  R3 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨hw.hc ▸ v8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,q7];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=De i g;refine ⟨h1,fun he=>(x7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e4 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,w3,v9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e4 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,w3,v9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma z5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e4 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AB:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,w3,v9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma dI {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e4 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma fP {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e4 M e d a) (hb:e4 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[v3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,fK]
 . rw[ha.hhi,hb.hhi,fI]
 . refine ⟨v8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[q7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=De u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨x5 ha.hb.1,fun l hl=>?_⟩;rw[x8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v3,uP (h2 he).1,vP (h2 he).2,cm]
lemma fY {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e4 M e d a) (hb:e4 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[w4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,fW]
 . rw[ha.hhi,hb.hhi,fR]
 . refine ⟨x5 ha.ha.1,fun l hl=>?_⟩;rw[x8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[w4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨v8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[q7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=De u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[w4];rcases h2 he with h | h
   . rw[uP h,bl,F7 (by rw[bn,cm])]
   . rw[vP h,F7 (by rw[bn,cm])]
lemma fQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=AC/\M.testBit pq.2=AC)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e4 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e4 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,fL (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,fJ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,w3,v9]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[Q1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[Q1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma dY {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e4 M o e a) (hb:e4 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c5 pz l)
  (v:∀ l < e.length,c5 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),e4 M o e w->∀ l < e.length,¬(c5 w.a l=1/\c5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cx,cy hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Ii (Ch _) (n9 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Ii (Ch _) (n9 hb).1;have x:a.c < 64^e.length:=(n9 ha).1;have hbc_lt:b.c < 64^e.length:=(n9 hb).1
 have j:=Bw e.length pz (a.c&&&b.c) m (x5 x) (fun l hl=>by
  rw[x8];have:=v l hl;have:=((n9 ha).2 l hl).1;have:=((n9 hb).2 l hl).1;have:=(Z1 (by omega:c5 a.c l<=1) (by omega:c5 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i3,h8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=v8 (x5 ha.ha.1) (x5 hb.ha.1);have k:zc < 64^e.length:=v8 (v8 ha.ha.1 hb.ha.1) (x5 ha.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=dK h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,Q4,P2 _ _ hl,q7]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,Q4,P2 _ _ hl,q7]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,q7]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,q7]
    simpa[d,zc,q7,x8,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Hr e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=v8 (x5 ha.hb.1) (x5 hb.hb.1);have k:zc < 64^e.length:=v8 (x5 ha.ha.1) (v8 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=dU h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,Q4,P2 _ _ hl,q7]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,Q4,P2 _ _ hl,q7]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,q7]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,q7]
    simpa[d,zc,q7,x8,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Hr e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma bA {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e4 M e d a) (hb:e4 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c5 (a.c&&&b.c) l<=c5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,x8,q7]
 . exact bV h1 h2 h3 h4
 . exact cG h1 h2 h3 h4
lemma fE (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fN (M p q:ℕ) (hp:M.testBit p=AC) (hq:M.testBit q=AC)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma M7 (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma eR (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma K9 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AC/\f.testBit pq.1=AC /\
            M.testBit pq.2=AC/\f.testBit pq.2=AB)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,e4 M e i w)
  (h:i9 (f2 M) (g3 M) f nu zs (ws.map J.tt).toFinset) :
  a9 AC ws=2^e.length - 1:=by
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=aM (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (fE M e[r].1 e[r].2) (fN M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AC;rw[n2 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e0 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AC at j;rw[n2 (k w hw)] at j;simp[hr] at j
lemma Cc {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,e4 M d f w)
  (h:i9 (f2 M) (g3 M) e 0 zs (ws.map J.tt).toFinset) :
  a9 AB ws=2^d.length - 1:=by
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=aO (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    k (M7 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e0 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AC at g;rw[n7 (i w hw)] at g;simp[hr] at g
lemma H6 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,e4 M d g w)
  (h:i9 (f2 M) (g3 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a9 AB ws=2^d.length - 1:=by
 have f:=p9 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ca (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    o (M7 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e0 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AC at i;rw[n7 (l w hw)] at i;simp[hr] at i
lemma Bq {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (f2 M) (g3 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=AC/\w.testBit d[r].2=AB) \/
    (∃ w ∈ S,w.testBit d[r].1=AB/\w.testBit d[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p9 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BV,AK ha'] at hc;have:=cu b e;omega
       . rw[AK hb'] at hc;have:=cu a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,df _,BE _,AM _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Ca (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
       ⟨o.2.1,o.2.2.2⟩ (M7 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases M7 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
       (bh.mp (hR' (cv.mp hu).2)).resolve_left (cv.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cv.mp hu).2)).resolve_left (cv.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=da.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[da];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact da.mp n (cv.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases M7 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . exact Finset.disjoint_right.mp n (cv.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases eR M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p9 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AK hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Ca (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
     ⟨o.2.1,o.2.2.2⟩ (M7 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,de _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Hl {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,e4 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AC/\u.testBit e[r].2=AB) \/
   (∃ u ∈ S,u.testBit e[r].1=AB/\u.testBit e[r].2=AC)) :
  j7 (2^e.length - 1) ws=AC:=by
 rw[I1,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AB:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n7 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,l.1,l.2]
  have k:(d4 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K7 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AB:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[z5 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,m.1,m.2]
  have k:(d4 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K7 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold j6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact da.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[cN,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact da.mp q hu (x w hw o))
       unfold C0;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AC
       . simp only[t,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n7 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold C0;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AC
       . simp only[s,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[z5 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(C0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold C0 at n;split_ifs at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
       . rw[z5 (h w hw)] at n;simp[hr] at n
       . rw[n7 (h w hw)] at n;simp[hr] at n
lemma By {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
            M.testBit pq.2=AC/\d.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,e4 M f l w)
  (h:i9 (f2 M) (g3 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  j7 (2^f.length - 1) ws=AC:=by
 have g:=p9 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=H6 hp m j h (Nat.le_refl _) (by omega);refine Hl ws j (ws.map J.tt).toFinset ∅ (df _) (BE _) (AM _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m3,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AC at e;rw[n7 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Bq hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Hl ws j R S hR hS n q
lemma cO {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,e4 M d p w)
  (h:i9 (f2 M) (g3 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a9 AC r) nw.s0) (2^d.length - 1) ||
   beq (lor (a9 AC r) nw.a0) (2^d.length - 1))=AC:=by
 have o:=p9 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have z2:=H6 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m3,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AC at n;rw[n7 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Bq hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e4 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(a9 AC r).testBit i=AB:=fun i hi=>by
  rw[m3];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[h8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n7 e];simp[hi,m,l]
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (da.mp z1 v)
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[n7 e];simp[hi]
 . right;apply aw;intro i;rw[h8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[z5 e];simp[hi,m,l]
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[z5 e];simp[hi]
lemma Hz {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e4 M d s w)
  (h:i9 (f2 M) (g3 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  C3 (2^d.length - 1) (a9 AC r) nw.s0 nw.a0 kw.s0 kw.a0=AC:=by
 have q:=p9 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have za:=H6 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m3,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AC at m;rw[n7 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Bq hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e4 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(a9 AC r).testBit i=AB:=fun i hi=>by
  rw[m3];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AC->nw.tt ∉ S)->(b1=AB->nw.tt ∉ R) ->
   (b2=AC->kw.tt ∉ S)->(b2=AB->kw.tt ∉ R) ->
   lor (lor (a9 AC r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[h8,h8,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n7 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n7 f];simp[hi,p,o]
        . left;left;rw[m3,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[z5 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[z5 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m3,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cz hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[z5 e,z5 f];simp[hi]
    . rw[z5 e,n7 f];simp[hi]
    . rw[n7 e,z5 f];simp[hi]
    . rw[n7 e,n7 f];simp[hi]
 unfold C3;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AC AC (fun _=>da.mp l z0) (by simp) (fun _=>da.mp l z1) (by simp)
 . right;left;exact g AC AB (fun _=>da.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AB AC (by simp) (fun _=>z0) (fun _=>da.mp l z1) (by simp)
 . right;right;right;exact g AB AB (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Cd {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (f2 M) (g3 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  y6 nb d (M^^^d) ws=AC:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=W5 j h;simp[y6,ha]
 | cons z zs =>
  have p:zs=[]:=AJ (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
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
     simp only[f2,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[y6,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[y6,e9,af,beq_eq,i3];left;rw[h1,h2,bo,<- he]
       . simp only[y6,e9,af,beq_eq,h8];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=W5 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- CB] using this.symm
     simp[y6,e9,hx,t]
lemma Ht {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xb:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (x4:e≠0) (x3:e≠M)
  (h:i9 (f2 M) (g3 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  E0 nb M e (M^^^e) ws=AC:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Cd xb h h1
   cases ws with
   | nil=>simp[y6] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[E0,y6] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[y6,e9,af,beq_eq] at zw;simp only[E0,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[y6] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p9 h;rw[bR xb,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xt:∃ za o s1 i7,
      za.toNat+o.toNat<=nb.toNat /\
      t8 (f2 M) (g3 M) za (ws.map J.tt).toFinset z1 s1 /\
      t8 (f2 M) (g3 M) o s1 z2 i7/\i7={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i7,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩ | ⟨xu,hs1,⟨i7,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,i7,by simp,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,i7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,i7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AC,s1,i7,by cases nb<;>simp at xu xs,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i7,zh,⟨A1,d,z,xi,hs0,rfl⟩,⟨A2,zr,s,xh,hs1,rfl⟩,zd⟩:=xt;have xp:z2 ∉ zr:=fun hm=>xh (hs1 ▸ bw _ hm)
    have xr:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xp,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xr;have hz2g:z2=e:=AZ (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xi (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BT a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BT a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xq:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xq] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xq ▸ zu x (by simp));simp only[f2,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact x4 (h.trans (f ▸ zb.1))
         . exact x3 (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact x4 (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact x3 (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xb).1
     have xf:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xf] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xd:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[f2,bi,bh,bj] at zc;rcases xd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[f2,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[E0,e9,af,beq_eq,i3,h8];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        rcases s with ⟨u,rfl,l⟩;have xg:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xg] at h1;have:=congrArg (M^^^·) h1;simpa[<- CB] using this.symm
        simp only[E0,e9,af,beq_eq,i3,h8,w7];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xn:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[f2,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[E0,e9,af,beq_eq,i3,h8,w7];rcases xn with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact x4 (h.trans (f ▸ zb.1))
          . exact x3 (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact x4 (h.trans (f ▸ zb.1))
          . exact x3 (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xb;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xe:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xe,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xk:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xk;omega
       . rcases s with ⟨u,rfl,_⟩;have xl:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xl;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xl:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xl;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=cu a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xk:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xk;omega
       obtain ⟨c,xj⟩:=Finset.card_eq_one.mp zp;subst xj
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xe];ext q;simp only[BA,bh,bj];tauto
       have xo:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=cu a {b};simp at this;omega
       have xm:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=cu a {b};simp at this;omega
       have xa:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xo
         | exact absurd rfl xm
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[f2,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[E0,e9,af,beq_eq,i3,h8]
       have xc:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xa with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xc x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xc x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xc x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xc x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def i2 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma bJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,e4 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i2 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC)).card:=by
 induction ws with
 | nil=>simp[i2]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e4 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n9 g).2 l hl;simp only[i2,bL,db,AH,AY]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AC
  . simp only[hf,↓reduceIte,bv j];unfold i2 at iht;omega
  . have n:c5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t9 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (f2 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,k6 e av (w.tt&&&e)) /\
   c5 pz l+lb_l+i2 ws l=32+u+k
lemma bY {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:t9 d e k nu2 pz ws) (hle:f<=nu2) :
  t9 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma L2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,e4 M n d w)
  (j:t9 avM_fn d k nu pz ws)
  (z0:i9 (f2 M) (g3 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 d.length=f9 d.length:=by
 rw[x6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cx,cy hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,k6 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Hb f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Hy r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (Q2 g (by omega) z)
 have hfc:=bJ z2 y hl;omega
lemma bD {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:g8),
   (c ∈ u0 k m i d g sz ls pz ws a b (e0 d a) (e0 d b)
      (lor e (a9 d l1)) (f0 l (l1.reverse++j) f) f AB \/
    c ∈ u0 k m i d g sz ls pz ws a b (e0 d a) (e0 d b)
      (lor e (a9 d l1)) (f0 l (l1.reverse++j) f) f AC) ->
   c ∈ G1 k m i d g sz ls pz ws a (e0 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,G1,bp,BN,z8,h8,ct] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,G1,bp];right;apply ih (y::j) (lor e (e0 d y)) f c;simpa[be,bd,n0,h8,bk] using hc
lemma bE {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:g8),
   (c ∈ u0 j k h d g sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor e (a9 d l0)) (a9 d l1)) (f0 (l0.reverse++i) l1.reverse f) f AB \/
    c ∈ u0 j k h d g sz ls pz ws a b (e0 d a) (e0 d b)
      (lor (lor e (a9 d l0)) (a9 d l1)) (f0 (l0.reverse++i) l1.reverse f) f AC) ->
   c ∈ k5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,k5,bp,BN,z8,h8,ct] at hc ⊢;left;exact bD l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,k5,bp];right;apply ih (y::i) (lor e (e0 d y)) l1 f c;simpa[be,bd,n0,h8,bk] using hc
lemma cT {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:g8),
   c ∈ M5 i j g f sz ls pz ws a (lor d (a9 AB l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ y7 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,y7,bp,BN,z8,h8,ct] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,y7,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n0,e0,h8,bk] using hc
lemma Im {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):i2 l1 l=i2 l2 l :=
 (hp.map _).sum_eq
lemma aL {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:e4 M zh e a) (n:e4 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t9 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c5 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,AB=>z0
   | true,AB=>z0 - a.c
   | false,AC=>z0 - b.c
   | true,AC=>(z0 - a.c) - b.c
  let x4:=match z2,z1 with
   | false,AB=>nw::r
   | true,AB=>nw::a::r
   | false,AC=>nw::b::r
   | true,AC=>nw::a::b::r
  t9 y e k nu pz' x4 /\
  (z0 < 64^e.length/\∀ l < e.length,c5 z0 l<=62 /\
   c5 z0 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by
 have g:=n9 j;have h:=n9 n;have zn:a.c&&&b.c < 64^e.length:=x5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact v8 (v8 j.ha.1 n.ha.1) (x5 j.hb.1)
  . exact v8 (x5 j.ha.1) (v8 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c5 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,x8,q7]
  . exact dB h1 h2 h3 h4
  . exact dJ h1 h2 h3 h4
 have zg:∀ l < e.length,c5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[x8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (Z1 h1 h2).1
 have zm:=Bw e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m5 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x3:=bA j n m
 have d:∀ l < e.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c5 (a.c&&&b.c) l<=c5 nw.c l:=by rw[zd];exact x3 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (f2 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k6 zo av' (w.tt&&&zo)) /\
    c5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c5 a.c l+c5 b.c l+i2 r l:=by
   rw[Im v l];simp only[i2,bL,db];omega
  have hsum_nwr:i2 (nw::r) l=c5 nw.c l+i2 r l:=by
   simp only[i2,bL,db]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c5 a.c l=0/\c5 b.c l=0
  . rcases Ho av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Hk zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[x8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Hm zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cw hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cw hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cw hm))
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[x8,t.1,t.2];rfl
        omega
  . have zs:c5 a.c l=1\/c5 b.c l=1:=by omega
    have za:k6 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (x7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[v3,h0];left;simp
         . rw[w4,h0,BZ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[v3,h1,bo,bn,cm];exact f b p
         . rw[w4,h1,bl,F7 (by rw[bn,cm])];right;left;rfl
     . rcases (x7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[v3,h0];left;simp
         . rw[w4,h0,ct];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[v3,h1,bn,cm];exact f a q
         . rw[w4,h1,F7 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(cZ zz zy).2 zs;rw[x8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::b::r) l=c5 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::a::r) l=c5 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m5 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i2 (nw::a::b::r) l=c5 a.c l+c5 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma aT {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:e4 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:t9 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c5 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t9 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c5 z l<=62/\c5 z l=c5 pz l - c5 a.c l):=by
 have g:=n9 zd
 have e:=m5 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (f2 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k6 z1 av' (w.tt&&&z1)) /\
    c5 (pz - a.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cx,cy hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c5 a.c l+i2 r l:=by
   rw[Im v l];simp only[i2,bL,db]
  have hsum_nwr:i2 (nw::r) l=c5 a.c l+i2 r l:=by
   simp only[i2,bL,db,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c5 a.c l=0
  . rcases Hp (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Hk t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Hn t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
  . have hca1':c5 a.c l=1:=by omega
    have q:k6 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,Q1 (y _ zb)];rcases (x7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m5 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i2 (nw::a::r) l=c5 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   rw[e.2 l hl] at heq';omega
lemma Bz {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,e4 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (y7 M (2^d.length - 1) i g sz ls pz ws n f (b5 f)).any (fun s=>l s.ls s.pz s.ws)=AC ->
    v5 M (2^d.length - 1) i (b5 ws) ls pz e l ws n f=AC:=by
 have z:ble sz g=AC:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[y7,aq,af] at h;change AA (motive:=fun _=>ac) (v5 M (2^d.length - 1) i (b5 ws) ls pz e l ws m (a::f)) AC _=AC;rw[e9,af];rcases h with h1 | h2
  . left;unfold M5 at h1
    cases hp':G4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':w5 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,o6,List.any_cons,bc,bq,z,ak,<- ze,g1,af] at h1;simp only[Dm,i0,I6,Ji,g1]
    have p:beq (lor (a9 AB ws) a.s1) (2^d.length - 1)=AC:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(a9 AB ws|||a.s1).testBit r=AB:=fun r hr=>by
      rw[au,m3,n2 o]
      have h1:ws.any (fun w=>(e0 AB w).testBit r)=AB:=by
       simp only[AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (a9 AB f) (a9 AB m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (a9 AB ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[h8,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AC:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- h8,v,ax];simp[hr]
        rw[<- hx] at t
        have q:a9 AB ws|||a.s1=((a9 AB f|||a9 AB m)|||a.a0)|||a.s0:=by
         rw[y,D1,B5,n0,<- dI o];apply aw;intro j;simp only[au,e0]
         cases (a9 AB f).testBit j<;>cases (a9 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cz hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b5 (a::f)=lor (b5 f) a.s0:=by
     change a.s0|||b5 f=b5 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma V8 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c5 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c5 c l<=1)
  (h1:beq (land (sub pz δ) (f9 L)) (f9 L)=AC)
  (h2:beq (land (sub (sub pz δ) c) (f9 L)) (f9 L)=AC) :
  beq (land (sub pz c) (f9 L)) (f9 L)=AC:=by
 have d:=m5 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c5 (pz - δ) l :=
  (x6 L (pz - δ) d.1).mp (by simpa[i3,beq_eq] using h1)
 have f:=m5 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c5 (pz - δ - c) l :=
  (x6 L (pz - δ - c) f.1).mp (by simpa[i3,beq_eq] using h2)
 have e:=m5 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((x6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Hq {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c5 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c5 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c5 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c5 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BY]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[h8,i3,q7,x8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma Z0 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:e4 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c5 w.nc l<=1:=by
 have hc:=n9 hw;have h1:o5 d.length < 64^d.length:=Ch d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BY]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[Q4,P2 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c5 w.c l<;>decide
lemma Hh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,e4 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b5 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b5 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[h8,i3,w7,au,ar,ay] at g;rw[<- g]
 cases d:(b5 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AB:=by
    by_contra h1;have ht:a.s0.testBit r=AC:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b5 ws).testBit r=AC:=by
     rw[g1,m3,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AB:=by
    by_contra h1;have ht:b.s0.testBit r=AC:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b5 ws).testBit r=AC:=by
     rw[g1,m3,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i3,h8,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma cX {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i3,h8,w7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma cY {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i3,h8,w7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma X8 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ f0 e f d):w ∈ ws:=by
 rw[g];unfold f0 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma W4 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,e4 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:a9 AB (e6 guard isOr a b::k::f0 i j h)=2^d.length - 1) :
  b5 ws=2^d.length - 1:=by
 rw[g1];have ha:e4 M d f a:=l a (g ▸ by simp)
 have hb:e4 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m3]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(a9 AB (e6 guard isOr a b::k::f0 i j h)).testBit r=AC:=by
    rw[o,ax];simp[hr]
   rw[m3,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases cX ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,X8 g p,e⟩
 . simp only[hr,decide_false,AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr]
lemma aG (ws:W J) (r:ℕ) :
  (d4 ws).testBit r=AC <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction ws with
 | nil =>
  simp only[d4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d4,au,ar,af,ah,Cs,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BG f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,cs] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma K5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,e4 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ f0 k l d)
  (v:j6 ((2^e.length - 1)^^^d4 ws) w=AB) :
  j7 (2^e.length - 1) (e6 n p a b::i::f0 k l d)=AB:=by
 set o:=2^e.length - 1
 have ha:e4 M e q a:=zh a (z ▸ by simp)
 have hb:e4 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=X8 z t;have s:e4 M e q w:=zh w zc
 have j:(a::b::f0 k l d).map J.tt |>.Nodup:=by
  have hp:AW (a::b::f0 k l d) ws:=by
   rw[z];unfold f0;have h1:AW (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BO
   have h2:AW (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(f0 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e6 n p a b::i::f0 k l d
 have za:∀ r,w.s1.testBit r=AC->(d4 ws).testBit r=AB->(d4 g).testBit r=AB:=by
  intro r z2 zi;by_contra htrue;have ht:(d4 g).testBit r=AC:=by cases h:(d4 g).testBit r<;>simp_all
  rw[aG] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu zq=>K7 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e6 n p a b).s1.testBit r=AB:=by
   cases h:(e6 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases cY ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AB:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e6 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,cs] at y;have z0:f0 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (X8 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (X8 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,BF,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j6 (o^^^d4 g) w=AB:=by
  unfold j6 at v ⊢;simp only[BQ] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (o^^^d4 ws) f) 0=AB->beq (land (o^^^d4 g) f) 0=AB:=by
   intro f zu zm;have zs:land (o^^^d4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i3,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n2 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AC:=by simp[o,zv]
     have h0':((o^^^d4 g)&&&f).testBit r=AB:=by rw[<- i3,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[I1]
 have zf:g.all (j6 (o^^^d4 g))=AB:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma L3 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ f0 e f d:=by
 rw[g] at hw;unfold f0;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Hc {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma bX {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ f0 l n j,P w=AC:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,L3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,L3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BW] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[BF,bL,BF,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AC:=by rw[<- Hc g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AC:=by rw[<- Hc g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BM,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma bW {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ f0 k l i,P w=AC:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,L3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,L3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,L3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Iy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e4 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,w3,v9];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Zy {M:ℕ} {d v:W (ℕ×ℕ)} {zf z1 ls pz:ℕ} {f:ac}
  {t:ℕ->ℕ->W J->ac} {ws:W J} {u1 u2:J}
  (zb:∀ w ∈ ws,e4 M d v w)
  (h1:u1 ∈ ws) (h2:u2 ∈ ws) (zk:u1≠u2)
  (zh:j6 ((2^d.length - 1)^^^d4 ws) u1=AB)
  (zg:j6 ((2^d.length - 1)^^^d4 ws) u2=AB) :
  ∀ n o,(∀ a ∈ n,a ∈ ws)->v5 zf (2^d.length - 1) z1 (b5 ws) ls pz f t ws n o=AB:=by
 set e:=2^d.length - 1
 have m:∀ u ∈ ws,j6 (e^^^d4 ws) u=AB ->
   ∃ r,e.testBit r=AC/\(b5 ws).testBit r=AB/\∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold j6 at hv;simp only[BQ] at hv
  have zo:∃ r,(land (e^^^d4 ws) u.a0).testBit r=AC:=by
   by_contra s;push Not at s
   have hz:land (e^^^d4 ws) u.a0=0:=aw fun r=>by
    rw[cp];cases h:(land (e^^^d4 ws) u.a0).testBit r with | false=>rfl | true=>exact absurd h (s r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases zo with ⟨r,hr⟩;rw[i3,ar,ah,ay] at hr;have j:=zb u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ay] at h2';have k:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ah .. |>.mp (by rwa [j.hs0,ar] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have p:e.testBit r=AC:=by
   have zm:r < d.length:=by by_contra zn;rw[Iy j r (cz zn)] at g;cases g.1
   change (2^d.length - 1).testBit r=AC;rw[ax];exact decide_eq_true zm
  have y:(d4 ws).testBit r=AB:=by
   have h1':=hr.1;rw[p] at h1';cases hd:(d4 ws).testBit r<;>simp_all
  have i:∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=fun a ha ze=>by
   cases zd:a.s1.testBit r with | false=>rfl | true=>exact absurd (K7 ws r y a ha u hu zd g.1) ze
  refine ⟨r,p,?_,i⟩;rw[g1,m3];cases h:ws.any (fun w=>(e0 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,z0⟩:=bz.mp h
    by_cases zc:a=u
    . subst zc;exact absurd z0 (by simp[e0,g.2])
    . have za:=zb a ha;rw[e0,za.hs0,ar,ah] at z0;exact absurd z0.2 (by simp[i a ha zc])
 obtain ⟨r1,p,zq,zj⟩:=m u1 h1 zh;obtain ⟨r2,zl,zp,zi⟩:=m u2 h2 zg
 have l:∀ a ∈ ws,beq (lor (b5 ws) a.s1) e=AB:=fun a ha=>A0 fun z=>by
  by_cases q:a=u1
  . rw[q] at z;have h':=congrArg (·.testBit r2) z;rw[h8,au,zp,zi u1 h1 zk,zl] at h';cases h'
  . have h':=congrArg (·.testBit r1) z;rw[h8,au,zq,zj a ha q,p] at h';cases h'
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a z2 ih =>
  intro o k
  change AA (motive:=fun _=>ac) (v5 _ _ _ _ _ _ _ _ _ z2 (a::o)) AC
   (AA AB _ (beq (lor (b5 ws) a.s1) e))=AB
  rw[l a (k a (by simp))];exact ih (a::o) (fun x hx=>k x (by simp[hx]))
lemma W3 {i m e:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J}
  {a b:J} {sa sb pmCut:ℕ} {k l j:W J} {f:ac} {P:g8->ac}
  (h:(l5 i m e d g sz ls pz ws a b sa sb pmCut k l j f).any P=AC) :
  i5 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=AC /\
  beq (land (if f then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e=AC /\
  (if f then o9 i (lor a.tt b.tt) ws else o8 (land a.tt b.tt) ws)=AC:=by
 unfold l5 at h;dsimp only at h
 cases f
 . simp only[ae,↓reduceIte] at h ⊢
   cases hp:i5 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[hp] at h;simp at h)
   cases hg:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>rw[hp,hg] at h;simp at h)
   cases hf:o8 (land a.tt b.tt) ws;(case false=>rw[hp,hg,hf] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢
   cases hp:i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[hp] at h;simp at h)
   cases hg:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>rw[hp,hg] at h;simp at h)
   cases hf:o9 i (lor a.tt b.tt) ws;(case false=>rw[hp,hg,hf] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma dG {M:ℕ} {y n:W (ℕ×ℕ)} (k sz ls pz:ℕ)
  (zb o:ℕ->ℕ->W J->ac) (ws:W J)
  (xm:(ws.map J.tt).Nodup) (xk:∀ w ∈ ws,e4 M y n w)
  (z:pz < 64^n.length) (zc:∀ l < n.length,32<=c5 pz l)
  (xs:succ sz=k) :
  ((k5 M (2^y.length - 1) (f9 n.length) AC k sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC \/
   v5 M (2^y.length - 1) (f9 n.length) (b5 ws) ls pz AC zb ws ws []=AC) ->
   N4 M (2^y.length - 1) (f9 n.length) (shiftRight (f9 n.length) 5) (b5 ws) (d4 ws) ls pz zb o ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 let f:=f9 n.length;let j:=2^y.length - 1;let ck (w:J):=beq (land (sub pz w.c) f) f;have hnd':((e8 ws).map J.tt).Nodup:=((M0 ws).map J.tt).nodup_iff.mpr xm;have hwf':∀ w ∈ e8 ws,e4 M y n w:=fun w hw=>xk w ((M0 ws).subset hw);have xc:ble (sub sz 1) k=AC:=I5 (by omega);have xb:ble sz k=AC:=ble_eq.mpr (by omega);have xa:ble (succ sz) k=AC:=ble_eq.mpr (by omega);have xf:beq sz k=AB:=A0 (by omega);have xe:beq (succ sz) k=AC:=beq_eq.mpr xs;have xd:beq (succ (succ sz)) k=AB:=A0 (by omega)
 have zt:∀ (ck':J->ac) (m:ac) (e:J->J->ac) a b g i d,
   e8 ws=g.reverse++a::(i.reverse++b::d) ->
   ((j7 j (e6 f m a b::a::f0 g i d)=AC \/
    j7 j (e6 f m a b::b::f0 g i d)=AC)->e a b=AC) ->
   (l5 M j f AC k sz ls pz ws a b a.s1 b.s1 (lor (d8 g) (d8 i)) g i d m).any (fun s=>o s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if m then q4 M j f (shiftRight f 5) pz (beq (b5 ws) j) o ws
    a (e a b&&ck a) b (e a b&&ck b)
    (lor (d8 g) (d8 i)) (d8 d) g i (e7 ck' d) (lor a.tt b.tt)
    else q3 j f (shiftRight f 5) pz (beq (b5 ws) j) o ws
    a (e a b&&ck a) b (e a b&&ck b)
    (lor (d8 g) (d8 i)) (d8 d) g i (e7 ck' d) (land a.tt b.tt))=AC:=by
  intro ck' m e a b g i d p zi h;have zm:a ∈ e8 ws:=p ▸ by simp
  have zl:b ∈ e8 ws:=p ▸ by simp
  have u:=hwf' a zm;have t:=hwf' b zl;have z1:a.c < 64^n.length/\∀ l < n.length,c5 a.c l<=1:=⟨(n9 u).1,fun l hl=>((n9 u).2 l hl).1⟩;have z0:b.c < 64^n.length/\∀ l < n.length,c5 b.c l<=1:=⟨(n9 t).1,fun l hl=>((n9 t).2 l hl).1⟩;have hδ_and:=Hq ⟨u.ha.1,fun l hl=>(u.ha.2 l hl).1⟩ (Z0 t) ⟨t.ha.1,fun l hl=>(t.ha.2 l hl).1⟩ (Z0 u);have hδ_or:=Hq ⟨u.hb.1,fun l hl=>(u.hb.2 l hl).1⟩ (Z0 t) ⟨t.hb.1,fun l hl=>(t.hb.2 l hl).1⟩ (Z0 u);obtain ⟨zx,zk,hf⟩:=W3 h
  cases m<;>(
   simp only[ae,↓reduceIte] at zx zk hf;unfold l5 at h
   simp only[ae,↓reduceIte,zx,zk,hf,xc,xb,xa,xf,xe,xd,
    ai,aj,ak,an,ao,ap,
    j1,aq,o6,o7,af] at h
   refine ⟨zx,?_⟩;simp only[q3,q4,ae,↓reduceIte];apply f8 zk;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j1] at hb;apply f8 hb
     first | unfold Q7 | unfold R0
     apply f8 hf;(first | unfold j2 | unfold j4);simp only[B7,m6];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zp⟩:=ag.mp h1';obtain ⟨zw,hb⟩:=ag.mp h1'';obtain ⟨zd,hn⟩:=ag.mp h2';have xj:e a b=AC:=zi (inl (by rw[<- B3];simpa[e6] using zd))
     have xu:ck a=AC:=by
      first
      | exact V8 z zc hδ_and.1 hδ_and.2 z1.1 z1.2 zk zw
      | exact V8 z zc hδ_or.1 hδ_or.2 z1.1 z1.2 zk zw
     apply f8 (by simp[xj,xu]);simp only[<- j1] at hb;apply f8 hb
     first | unfold I2 | unfold I3
     apply f8 zw;simp only[<- j1] at zp;apply f8 zp
     first
     | (have hd:=F4 j (e6 f AB a b) a g i (e7 ck' d);simp only[m6,<- B3,e6,ae,↓reduceIte] at hd;rw[<- hd] at zd)
     | (have hd:=F4 j (e6 f AC a b) a g i (e7 ck' d);simp only[m6,<- B3,e6,↓reduceIte] at hd;rw[<- hd] at zd)
     apply f8 zd;apply f8 hf;(first | unfold j2 | unfold j4);simp only[B7,m6];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zp⟩:=ag.mp h1';obtain ⟨zu,hb⟩:=ag.mp h1'';obtain ⟨zd,hn⟩:=ag.mp h2';have xj:e a b=AC:=zi (inr (by rw[<- B3];simpa[e6] using zd))
     have xt:ck b=AC:=by
      first
      | exact V8 z zc hδ_and.1 hδ_and.2 z0.1 z0.2 zk zu
      | exact V8 z zc hδ_or.1 hδ_or.2 z0.1 z0.2 zk zu
     apply f8 (by simp[xj,xt]);simp only[<- j1] at hb;apply f8 hb
     first | unfold I2 | unfold I3
     apply f8 zu;simp only[<- j1] at zp;apply f8 zp
     first
     | (have hd:=F4 j (e6 f AB a b) b g i (e7 ck' d);simp only[m6,<- B3,e6,ae,↓reduceIte] at hd;rw[<- hd] at zd)
     | (have hd:=F4 j (e6 f AC a b) b g i (e7 ck' d);simp only[m6,<- B3,e6,↓reduceIte] at hd;rw[<- hd] at zd)
     apply f8 zd;apply f8 hf;(first | unfold j2 | unfold j4);simp only[B7,m6];exact hn
   . right;right;right;obtain ⟨zv,h2'⟩:=ag.mp h4;obtain ⟨zj,hn⟩:=ag.mp h2'
     first
     | (have hc:=(V7 (e6 f AB a b) a b g i d).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zj;have r:=Hh AB hwf' zm zl (beq_eq.mp zj);rw[H8] at r;have zn:beq (b5 ws) j=AC:=beq_eq.mpr r;apply f8 zn;unfold Cq;apply f8 zv;rw[H8,r] at zj;apply f8 zj)
     | (have hc:=(V7 (e6 f AC a b) a b g i d).symm;simp only[e6,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zj;have r:=Hh AC hwf' zm zl (beq_eq.mp zj);rw[H8] at r;have zn:beq (b5 ws) j=AC:=beq_eq.mpr r;apply f8 zn;unfold Ct;apply f8 zv;rw[H8,r] at zj;apply f8 zj)
     apply f8 hf;(first | unfold j2 | unfold j4);simp only[B7,m6];exact hn)
 have v:∀ (ck':J->ac) (e:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->e5->ℕ->ac),
   (∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
    (j7 j (e6 f m a b::a::f0 g i d)=AC \/
     j7 j (e6 f m a b::b::f0 g i d)=AC)->e a b=AC) ->
   (∀ a b za x g i d tt,q3 j f (shiftRight f 5) pz (beq (b5 ws) j) o ws a (e a b&&ck a) b (e a b&&ck b) za x g i d tt=AC->fA a (ck' a) b (ck' b) za x g i d tt=AC) ->
   (∀ a b za x g i d tt,q4 M j f (shiftRight f 5) pz (beq (b5 ws) j) o ws a (e a b&&ck a) b (e a b&&ck b) za x g i d tt=AC->fO a (ck' a) b (ck' b) za x g i d tt=AC) ->
   (k5 M j f AC k sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC ->
   B8 ls fA fO (e7 ck' (e8 ws))=AC:=by
  intro ck' e fA fO zi xw xv q
  rw[X2 ck' ls fA fO
   (fun a b za x _ _ g i d tt=>fA a (ck' a) b (ck' b) za x g i (e7 ck' (k8 d)) tt)
   (fun a b za x _ _ g i d tt=>fO a (ck' a) b (ck' b) za x g i (e7 ck' (k8 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[i4])
   (fun _ _ _ _ _ _ _=>by simp only[i4]) (e8 ws)]
  exact K6 M j f AC k sz ls pz o ws xm _ _
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zt ck' AB e a b g i d p (zi AB a b g i d p) (by simpa only[e0,j1] using h);exact ⟨hp,by simpa only[i4,ae,↓reduceIte] using xw a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zt ck' AC e a b g i d p (zi AC a b g i d p) (by simpa only[e0,j1] using h);exact ⟨hp,by simpa only[i4,↓reduceIte] using xv a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) q
 intro ze;change N4 M j f (shiftRight f 5) (b5 ws) (d4 ws) ls pz zb o ws (e7 (fun _=>AB) (e8 ws))=AC;unfold N4
 cases z2:beq (b5 ws) j
 . rw[Ic,m6,Il];have zz:xor j (d4 ws)=j^^^d4 (e8 ws):=by rw[Cr];rfl
   rw[zz]
   cases hf:(e8 ws).filter (fun w=>!j6 (j^^^d4 (e8 ws)) w) with
   | nil =>
    rw[e9,af];rcases ze with q | hu
    . left;unfold Di;rw[Y6];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[ak,M1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[ak,M4];exact id) q
    . exact inr hu
   | cons u1 xp =>
    cases xp with
    | nil =>
     rw[e9,af];rcases ze with q | hu
     . left;unfold Dj
       have xi:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
         (j7 j (e6 f m a b::a::f0 g i d)=AC \/
          j7 j (e6 f m a b::b::f0 g i d)=AC)->(beq a.tt u1.tt||beq b.tt u1.tt)=AC:=by
        intro m a b g i d p hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zs:u1 ∈ (e8 ws).filter (fun w=>!j6 (j^^^d4 (e8 ws)) w):=by rw[hf];simp
        have zr:=L3 p (ca.mp zs).1 zy.1.symm zy.2.symm;have zq:j6 (j^^^d4 (e8 ws)) u1=AB:=by simpa using (ca.mp zs).2
        rcases hd with hda | zh
        . rw[K5 hnd' hwf' p (inl rfl) zr zq] at hda;cases hda
        . rw[K5 hnd' hwf' p (inr rfl) zr zq] at zh;cases zh
       exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xi
        (fun a b _ _ _ _ _ _=>by rw[z2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,M1,H4];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[z2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,M4,H5];all_goals exact id) q
     . exact inr hu
    | cons u2 x1 =>
     have x3:v5 M j f (b5 ws) ls pz AC zb ws ws []=AB:=by
      have x4:((u1::u2::x1).map J.tt).Nodup:=by
       rw[<- hf];exact hnd'.sublist (List.filter_sublist.map J.tt)
      have x2:u1.tt≠u2.tt:=fun he=>(bf.mp x4).1 (by simp[he]);have zy:u1≠u2:=fun he=>x2 (congrArg J.tt he);have xo:=ca.mp (hf ▸ (by simp:u1 ∈ u1::u2::x1));have xn:=ca.mp (hf ▸ (by simp:u2 ∈ u1::u2::x1));have xy:u1 ∈ ws:=(M0 ws).subset xo.1;have xx:u2 ∈ ws:=(M0 ws).subset xn.1;have xr:j6 (j^^^d4 ws) u1=AB:=by rw[<- Cr];simpa using xo.2
      have xq:j6 (j^^^d4 ws) u2=AB:=by rw[<- Cr];simpa using xn.2
      exact Zy xk xy xx zy xr xq ws [] (fun _ hx=>hx)
     have q:(k5 M j f AC k sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC:=by
      rcases ze with hk | hu
      . exact hk
      . rw[x3] at hu;cases hu
     cases x1 with
     | nil =>
      unfold Dk
      have xh:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j7 j (e6 f m a b::a::f0 g i d)=AC \/
         j7 j (e6 f m a b::b::f0 g i d)=AC)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AC:=by
       intro m a b g i d p hd;rw[ah,beq_eq,beq_eq];by_contra xl;obtain ⟨w,zg,zo⟩:=bX hnd' p (fun w=>!j6 (j^^^d4 (e8 ws)) w) hf xl;have zf:j6 (j^^^d4 (e8 ws)) w=AB:=by simpa using zo
       rcases hd with hda | zh
       . rw[K5 hnd' hwf' p (inl rfl) zg zf] at hda;cases hda
       . rw[K5 hnd' hwf' p (inr rfl) zg zf] at zh;cases zh
      exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xh
       (fun a b _ _ _ _ _ _=>by rw[z2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,M1,H4];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[z2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,M4,H5];all_goals exact id) q
     | cons u3 tl3 =>
      have xg:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j7 j (e6 f m a b::a::f0 g i d)=AC \/
         j7 j (e6 f m a b::b::f0 g i d)=AC)->AB=AC:=by
       intro m a b g i d p hd;obtain ⟨w,zg,zo⟩:=bW hnd' p (fun w=>!j6 (j^^^d4 (e8 ws)) w) hf;have zf:j6 (j^^^d4 (e8 ws)) w=AB:=by simpa using zo
       rcases hd with hda | zh
       . rw[K5 hnd' hwf' p (inl rfl) zg zf] at hda;cases hda
       . rw[K5 hnd' hwf' p (inr rfl) zg zf] at zh;cases zh
      unfold Cl;exact v (fun _=>AB) (fun _ _=>AB) _ _ xg (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[al,H4];exact id) (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[al,H5];exact id) q
 . rw[e9,af];rcases ze with q | hu
   . left;rw[Y6];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[z2];simp only[ak];exact id) q
   . exact inr hu
lemma dF {M:ℕ} {j r:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (zd:(ws.map J.tt).Nodup) (ze:∀ w ∈ ws,e4 M j r w) :
  (k5 M (2^j.length - 1) guard AC d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AC ->
   S4 M (2^j.length - 1) guard (shiftRight guard 5) (b5 ws) ls pz m ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 set k:=2^j.length - 1
 have hwf':∀ w ∈ e8 ws,e4 M j r w:=fun w hw=>ze w ((M0 ws).subset hw);have y:ble (sub d 1) d=AC:=I5 (le_refl _);have x:ble d d=AC:=ble_eq.mpr (le_refl _);have v:ble (succ d) d=AB:=y3 (by omega);have z0:beq d d=AC:=beq_eq.mpr rfl;have z:beq (succ d) d=AB:=A0 (by omega);intro t;unfold S4
 cases z2:beq (b5 ws) k
 . rw[X2 (fun _=>AB) ls _ _
    (fun a b za q _ _ f g e tt=>P5 k guard (shiftRight guard 5) pz m ws a b za q f g (e7 (fun _=>AB) (k8 e)) tt)
    (fun a b za q _ _ f g e tt=>P7 M k guard (shiftRight guard 5) pz m ws a b za q f g (e7 (fun _=>AB) (k8 e)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[i4])
    (fun _ _ _ _ _ _ _=>by simp only[i4]) (e8 ws)]
   refine K6 M k guard AC d d ls pz m ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b f g e z1 h;obtain ⟨l,o,hf⟩:=W3 h;simp only[ae,↓reduceIte] at l o hf;unfold l5 at h
    simp only[ae,↓reduceIte,l,o,hf,y,x,v,z0,z,
     ai,aj,ak,al,an,ap,e0,
     aq,bc,o6,o7,af,bq] at h
    refine ⟨l,?_⟩
    first | unfold P5 | unfold P7
    simp only[i4];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,n⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j1] at hb;apply f8 hb;apply f8 o;simp only[<- j1] at n;rw[<- e9] at n;apply f8 n
      first
      | (have hd:=V6 k (e6 guard AB a b) f g (e7 (fun _=>AB) e);simp only[m6,<- F6,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=V6 k (e6 guard AC a b) f g (e7 (fun _=>AB) e);simp only[m6,<- F6,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold j2 | unfold j4);simp only[B7,m6];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨i,_⟩:=ag.mp h2'
      have u:b5 (e8 ws)=k:=by
       first
       | exact W4 hwf' z1 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- M3 AB (List.Perm.cons _ (List.Perm.cons a (D2 f g e)))];exact beq_eq.mp (by simpa[e6] using i))
       | exact W4 hwf' z1 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- M3 AB (List.Perm.cons _ (List.Perm.cons a (D2 f g e)))];exact beq_eq.mp (by simpa[e6] using i))
      rw[H8] at u;rw[beq_eq.mpr u] at z2;cases z2
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨i,_⟩:=ag.mp h3'
      have u:b5 (e8 ws)=k:=by
       first
       | exact W4 hwf' z1 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- M3 AB (List.Perm.cons _ (List.Perm.cons b (D2 f g e)))];exact beq_eq.mp (by simpa[e6] using i))
       | exact W4 hwf' z1 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- M3 AB (List.Perm.cons _ (List.Perm.cons b (D2 f g e)))];exact beq_eq.mp (by simpa[e6] using i))
      rw[H8] at u;rw[beq_eq.mpr u] at z2;cases z2)
 . rw[I4];unfold Dd;refine K6 M k guard AC d d ls pz m ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b f g e _ h;obtain ⟨l,o,hf⟩:=W3 h;simp only[ae,↓reduceIte] at l o hf;unfold l5 at h
    simp only[ae,↓reduceIte,l,o,hf,y,x,v,z0,z,
     ai,aj,ak,al,an,ap,e0,
     aq,bc,o6,o7,af,bq] at h
    refine ⟨l,?_⟩;dsimp only;apply f8 o;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,n⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j1] at hb;apply f8 hb;simp only[<- j1] at n;rw[<- e9] at n;apply f8 n
      first
      | (have hd:=W6 k (e6 guard AB a b) f g (d7 e);simp only[i4,<- F6,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=W6 k (e6 guard AC a b) f g (d7 e);simp only[i4,<- F6,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold j2 | unfold j4);simp only[t6,i4];exact hn
    . right;rw[e9,af];left;obtain ⟨zc,h2'⟩:=ag.mp h2;obtain ⟨i,hn⟩:=ag.mp h2'
      first
      | (have hc:=(F5 (e6 guard AB a b) a f g e).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at i)
      | (have hc:=(F5 (e6 guard AC a b) a f g e).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at i)
      apply f8 i;apply f8 zc;apply f8 hf;(first | unfold j2 | unfold j4);simp only[t6,i4];exact hn
    . right;rw[e9,af];right;obtain ⟨zb,h2'⟩:=ag.mp h3;obtain ⟨i,hn⟩:=ag.mp h2'
      first
      | (have hc:=(F5 (e6 guard AB a b) b f g e).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at i)
      | (have hc:=(F5 (e6 guard AC a b) b f g e).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at i)
      apply f8 i;apply f8 zb;apply f8 hf;(first | unfold j2 | unfold j4);simp only[t6,i4];exact hn)
lemma dH (l m e d sz ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (k5 l m e AC d sz ls pz ws ws [] 0).any (fun s=>j s.ls s.pz s.ws)=AC ->
   S5 l m e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) j ws (d7 (e8 ws))=AC:=by
 have v:ble (sub sz 1) d=AC:=I5 (by omega);have u:ble sz d=AC:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have x:beq sz d=AB:=A0 (by omega);have w:beq (succ sz) d=AB:=A0 (by omega)
 have n:∀ (k:ac) a b g i f,
   e8 ws=g.reverse++a::(i.reverse++b::f) ->
   (l5 l m e AC d sz ls pz ws a b a.s1 b.s1 (lor (d8 g) (d8 i)) g i f k).any (fun s=>j s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (if k then lor a.tt b.tt else land a.tt b.tt)=AC /\
   F9 l m e d sz pz j ws k a b g i f=AC:=by
  intro k a b g i f _ h;obtain ⟨o,r,hf⟩:=W3 h
  cases k<;>(
   simp only[ae,↓reduceIte] at o r hf;unfold l5 at h
   simp only[ae,↓reduceIte,o,r,hf,v,u,t,x,w,
    ai,aj,ak,an,ao,ap,
    j1,aq,o6,o7,af] at h
   refine ⟨o,?_⟩;simp only[F9,ae,↓reduceIte];rw[j0];apply f8 r;rw[j0,j0,j0,j0,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j1] at hb;apply f8 hb;apply f8 hf;rw[j0,j0]
     (first | unfold j2 | unfold j4);simp only[t6,i4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j1] at hb;apply f8 hb;rw[j0];apply f8 z;apply f8 hf;rw[j0,j0]
     (first | unfold j2 | unfold j4);simp only[t6,i4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j1] at hb;apply f8 hb;rw[j0];apply f8 y;apply f8 hf;rw[j0,j0]
     (first | unfold j2 | unfold j4);simp only[t6,i4];exact hn
   . right;right;right;obtain ⟨q,h2'⟩:=ag.mp h4;rw[j0];apply f8 q;apply f8 hf;rw[j0,j0]
     (first | unfold j2 | unfold j4);simp only[t6,i4]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f8 z1 hn)
 unfold S5
 exact K6 l m e AC d sz ls pz j ws z0 _ _
  (fun a b g i f p h=>by
   have ⟨hp,hd⟩:=n AB a b g i f p (by simpa only[e0,j1] using h);exact ⟨hp,by simpa only[F9,j0,ae,↓reduceIte] using hd⟩)
  (fun a b g i f p h=>by
   have ⟨hp,hd⟩:=n AC a b g i f p (by simpa only[e0,j1] using h);exact ⟨hp,by simpa only[F9,j0,↓reduceIte] using hd⟩)
lemma cW {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:ac) (st0:g8)
  (f:(st0.ws.map J.tt).Nodup) (i:∀ w ∈ st0.ws,e4 M pairs lanes w)
  (o:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c5 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (y4 target st0.ws||(u4 M (2^pairs.length - 1) (f9 lanes.length) (k+2) (nb,st0)).any
   (fun q=>l4 M target g (2^pairs.length - 1) (f9 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC ->
   l4 M target g (2^pairs.length - 1) (f9 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AC:=by
 have p:ble (i1 st0.ws) (succ (succ (k+2)))=AC:=by rw[A4];exact ble_eq.mpr t
 cases nb
 . unfold l4 u4;simp only[ae,↓reduceIte,aj,an,X1];unfold Y9;simp only[i0,I6,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (a9 AB st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AR,bs,ae] at d ⊢
       cases n:beq (i1 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae,I4,g1,hc]
         have y:i1 st0.ws<=succ (k+2):=by
          rw[A4] at n ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at n;cases n
          omega
         exact aZ M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ st0.ws f y d
       . simp only[↓reduceIte,Z2,g1,hc];rw[beq_eq.mp n] at d;exact He M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
 . unfold l4 u4;simp only[↓reduceIte,ai,ao,X1];unfold Z3;simp only[i0,I6,Z2,I4,Ik,Hs,g1,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (i1 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AR,bs,af] at d ⊢;have s:i1 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[A4] at s
       cases m:beq (i1 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[A4,beq_eq.mpr he] at m;cases m
         cases j:beq (succ (i1 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[A4,beq_eq.mpr he] at j;cases j
           have x:succ (i1 st0.ws) < succ (k+2):=by rw[A4];omega
           rcases d with hb | hu
           . left;exact dH M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ st0.ws f x hb
           . right;rw[<- g1];exact Bz (f9 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[A4];omega) (ble_eq.mpr (by rw[A4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte];have u:succ (i1 st0.ws)=succ (k+2):=beq_eq.mp j;rw[<- g1];apply dG (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ _ st0.ws f i o r u;rcases d with hb | hu
           . exact inl hb
           . exact inr (Bz (f9 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[A4];omega) (ble_eq.mpr (by rw[A4];omega)).symm st0.ws [] rfl hu)
       . simp only[↓reduceIte,af];have v:i1 st0.ws=succ (k+2):=beq_eq.mp m;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- g1];exact dF (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f i hb
         . right
           have z0:AB=ble (succ (i1 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (i1 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- g1];exact Bz (f9 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AB _ st0.ws i (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (a9 AB st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AR,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;exact He M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
lemma eB {M y:ℕ} {xf:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AC/\y.testBit pq.1=AC /\
            M.testBit pq.2=AC/\y.testBit pq.2=AB)
  (xl:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (xf p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yd:(ws.map J.tt).Nodup) (y2:∀ w ∈ ws,e4 M n f w)
  (xv:t9 xf f (k+3) nb.toNat pz ws)
  (uc:o2 (f2 M) (g3 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (v1:zs.length<=k+3) (vj:ws.map J.tt≠[y]) :
  ∃ (c:g8) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     a9 AB ws=2^n.length - 1/\nb'=AB /\
     c ∈ k5 M (2^n.length - 1) (f9 f.length) AB (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AC/\c ∈ k5 M (2^n.length - 1) (f9 f.length) AC (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AB/\c ∈ y7 M (2^n.length - 1) (f9 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
    t9 xf f (k+2) nb'.toNat c.pz c.ws /\
    o2 (f2 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ux:=p4 uc
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=W5 yd uc;exact absurd (by simp[hx]) vj
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f9 f.length
  have xt:∀ l < f.length,32<=c5 pz l :=
   (x6 f.length pz xv.1).mp (L2 xl yd y2 xv ux v1)
  have hle':zs'.length<=k+2:=by simp only[bg] at v1;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (f2 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=AC->m.length=k+3)->(chkS=AC->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ y5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold y5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=By hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=H6 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases uc with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ur,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩ |
            ⟨vg,⟨A,g,⟨a_tt,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩⟩
  . have zx:=p4 zl;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p9 zx;rw[bv xp] at xh;have y1:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have uq:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,ym,rfl⟩:=az.mp y1;obtain ⟨wb,yl,rfl⟩:=az.mp uq;have ut:wa≠wb:=fun he=>ur (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      o2 (f2 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
       (m.map J.tt).toFinset=insert z g->a9 d m=z0) ->
      ∃ c ∈ k5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
        t9 xf f (k+2) nu_out c.pz c.ws /\
        o2 (f2 M) (g3 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t um xg u2 hz' ub xd up;have q:=p4 xd;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xg];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BO
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BO (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xe:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xe).1 (ch _ hm);have yj:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xe).2).1;have xb:(r.map J.tt).Nodup:=(bf.mp (bf.mp xe).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xe).1 (by simp[he]);have uj:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e4 M n f a:=y2 a (ze.mem_iff.mpr (by simp));have xa:e4 M n f b:=y2 b (ze.mem_iff.mpr (by simp));have x4:∀ w ∈ r,e4 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uo:w5 M z ws=AC :=
      Ih z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have ul:i5 ls a.tt b.tt z=AC:=fM ls a.tt b.tt z ub
     have uv:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AB,h⟩
      . exact ⟨AC,h⟩
     obtain ⟨e,zw⟩:=uv;let yq:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yv:=if e then a.hi|||b.hi else a.hi&&&b.hi;let yc:=yq^^^yv;let yp:=yq&&&yc;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vb:=yc^^^yp;let znc:=o5 f.length^^^zc;let nw:J:=⟨z,yq,yv,yp,yc,vb,za,zb,zc,znc⟩
     have zr:e4 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw yq yv yc yp za zb zc nw ⊢
      . subst zw;exact fP zg xa
      . subst zw;exact fY zg xa
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yi:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yi,<- u2]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xk (h ▸ hv);have h2:v≠b.tt:=fun h=>yj (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have ye:=aL (nw:=nw) e zg xa zw rfl hz' ze (bY xv um) xt o zu;have zm:=ye.1;have zn:=ye.2.1
     have yk:∃ m zi,
       m=(match o,zu with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r) /\
       zi=(match o,zu with | false,AB=>zd | true,AB=>zd - a.c | false,AC=>zd - b.c | true,AC=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,e4 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have x3:z ∉ r.map J.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (u2 ▸ by simp[he])
      have yy:z≠b.tt:=fun he=>xm (u2 ▸ by simp[he])
      cases x1:o<;>cases ys:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨x3,xb⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yy,x3],bf.mpr ⟨yj,xb⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,yy,x3],bf.mpr ⟨by simp[hab',xk],bf.mpr ⟨yj,xb⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=yk;have hstep_inv':t9 xf f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=L2 xl hnc u hstep_inv' (zh ▸ q) hle'
     have xr:zd&&&gd=gd:=by
      rw[x6 f.length zd zn];intro l hl;have yo:=(x6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c5 zi l<=c5 zd l:=by
       rw[zq];have zt:=n9 zg;have xo:=n9 xa
       have us:∀ j < f.length,31<=c5 zd j:=by
        intro j hj;have hq:c5 zd j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(ye.2.2 j hj).2;have:=xt j hj;have:=(n9 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m5 f.length zd b.c zn xo.1 (fun j hj=>by
          have:=us j hj;have:=(xo.2 j hj).1;omega)).2 l hl];omega
       . rw[(m5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have u3:=m5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)
         have ve:=m5 f.length (zd - a.c) b.c u3.1 xo.1 (fun j hj=>by
          rw[u3.2 j hj];have:=us j hj;have:=(zt.2 j hj).1;have:=(xo.2 j hj).1;omega)
         rw[ve.2 l hl,u3.2 l hl];omega
      omega
     have uf:a9 d m=z0:=up m hnc u zh
     have zz:lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d t)=a9 d r:=by
      simp[r,D1,bk]
     have uu:⟨z,zi,m⟩ ∈ u0 M z0 gd d (k+3) ws.length ls pz ws a b (e0 d a) (e0 d b)
       (lor (lor 0 (a9 d l0)) (a9 d l1)) r t e:=by
      unfold u0
      have hpor':i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i3,h8,<- zw] using ul
      have hfr':(if e then o9 M z ws else o8 z ws)=AC:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact aS uo
       . exact bC uo
      have va:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xl p hp).2.1 (by rw[h0,Nat.and_zero])
      have ua:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=dY va zg xa xv.1 xt (fun l hl=>(xv.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yh:beq (land zd gd) gd=AC:=beq_eq.mpr xr;simp only[hpor',ua,yh,ai,ae,↓reduceIte]
      have xj:lor (lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d t)) (if d then yc else yp) =
        e0 d nw|||a9 d r:=by
       rw[zz,h8,bl];cases d<;>rfl
      have xz:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vd:gd>>>5=o5 f.length:=bZ f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,yq,yv,yc,yp,vb,za,zb,zc,znc,vd]
      have uw:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yw:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yx:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yu:lor (lor (lor (lor 0 (a9 d l0)) (a9 d l1)) (a9 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e0 d nw|||a9 d r:=by
       cases e<;>simpa[yq,yv,yc,yp,i3,h8,w7] using xj
      rw[xz,uw,yu,zz,yx,yw];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases ys:zu<;>simp only[x1,ys] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AC:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e0 d nw|||a9 d r) z0=AC:=by simpa[beq_eq,n0] using uf
        have vc:(!(d&&beq ws.length (k+3))||(beq (lor (a9 d r) nw.s0) z0||beq (lor (a9 d r) nw.a0) z0))=AC:=by
         cases ug:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uz⟩:=ag.mp ug;have hlen0':=beq_eq.mp uz;exact cO hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,vc,BP,↓reduceIte]
        exact x2 nu_out g q AB (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd b.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (e0 d nw|||a9 d r) (e0 d b)) z0=AC:=by
         rw[beq_eq,h8,<- uf,n0,n0];apply aw;intro i;simp only[au]
         cases (e0 d nw).testBit i<;>cases (a9 d r).testBit i<;>cases (e0 d b).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||C3 z0 (a9 d r) nw.s0 nw.a0 b.s0 b.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Hz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (e0 d nw|||a9 d r) (e0 d a)) z0=AC:=by
         rw[beq_eq,h8,<- uf,n0,n0];apply aw;intro i;simp only[au]
         cases (e0 d nw).testBit i<;>cases (a9 d r).testBit i<;>cases (e0 d a).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||C3 z0 (a9 d r) nw.s0 nw.a0 a.s0 a.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Hz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub zd a.c) b.c) gd) gd=AC:=beq_eq.mpr zf;simp only[zo,xc,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yr:⟨z,zi,m⟩ ∈ k5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ k5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply bE l0 [] 0 l1 t ⟨z,zi,m⟩;have vf:f0 (l0.reverse++[]) l1.reverse t=r:=by simp[f0,r]
       rw[vf]
       cases e
       . exact inl uu
       . exact inr uu
      rwa [<- xg] at u1
     exact ⟨⟨z,zi,m⟩,yr,zs',hle',hnc,u,hstep_inv',zh ▸ xd⟩
    have xs:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xy with h0 | hm | uy
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr uy))
    by_cases xi:(!nb||beq ws.length (k+4))=AC
    . have yb:a9 AB ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>exact Cc hp y2 ux
         | true=>simp at hnb0
       . exact H6 hp yd y2 ux v1 (beq_eq.mp xx)
      have zk:o2 (f2 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xx
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yd,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=cu wa.tt {wb.tt};simp at h2;omega
         have v2:(insert z g).card=zs'.length+1:=by
          rw[bv xp];omega
         exact aV zl v2
      have xn:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
        (m.map J.tt).toFinset=insert z g->a9 AB m=z0:=fun m _ u zh =>
       Cc hp u (zh ▸ p4 zk)
      obtain ⟨l0,l1,t,xg | xg⟩:=Jc ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg hs hz xs zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg (by rw[hs,Finset.pair_comm]) (Iz M wa.tt wb.tt ▸ hz) (by tauto) zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
    . have vh:nb=AC:=by
       cases nb with
       | false=>simp at xi
       | true=>rfl
      subst vh
      have ya:beq ws.length (k+4)=AB:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xi (by simp[hb])
      obtain ⟨l0,l1,t,xg | xg⟩:=Jc ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg hs hz xs zl (fun _ _ u zh=>K9 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg (by rw[hs,Finset.pair_comm]) (Iz M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>K9 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vg
    | true =>
     have zk:o2 (f2 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have xq:=p4 zk;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p9 xq;rw[bv xp] at xh;have y1:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uh,rfl⟩:=az.mp y1;have z2:=bi.mp hz;have xu:z=M^^^a.tt:=bj.mp z2.1
     have ui:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yd,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uo:w5 M z ws=AC :=
      Ih z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have uk:G4 ls a.tt z=AC:=eW ls a.tt z (by
      rcases xy with h0 | hm | uy
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr uy))
     obtain ⟨l0,t,xg⟩:=BG uh;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xg];exact BO
     have yn:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map J.tt:=(bf.mp yn).1;have xb:(r.map J.tt).Nodup:=(bf.mp yn).2;have uj:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e4 M n f a:=y2 a uh;have x4:∀ w ∈ r,e4 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e4 M n f nw:=by
      subst xu;exact fQ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xl p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yi:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yi,<- hs]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have un:v≠a.tt:=fun h=>xk (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact ⟨hr,un⟩
      . rintro ⟨hv,un⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have ye:=aT (nw:=nw) (fun p h=>(xl p h).1) zg xu rfl hz ze xv xt o;have zm:=ye.1;have zn:=ye.2.1;have x3:z ∉ r.map J.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨x3,xb⟩
      . exact bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
     have u:∀ w ∈ m,e4 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xp];omega
     have zf:zi&&&gd=gd:=L2 xl z1 u zm (zh ▸ xq) hle'
     have xr:(pz - a.c)&&&gd=gd:=by
      rw[x6 f.length (pz - a.c) zn];intro l hl;have yo:=(x6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yo
      . exact yo
      . have zt:=n9 zg
        have u3:=m5 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(ye.2.2 j hj).2];have:=xt j hj;have:=(zt.2 j hj).1;omega)
        rw[u3.2 l hl] at yo;omega
     have yg:a9 AB m=z0:=Cc hp u (zh ▸ xq)
     have zz:lor (lor 0 (a9 AB l0)) (a9 AB t)=a9 AB r:=by
      simp[r,D1]
     have vi:⟨z,zi,m⟩ ∈ M5 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (a9 AB l0)) r t:=by
      unfold M5;have hpor':G4 ls a.tt (xor M a.tt)=AC:=by simpa[w7,<- xu] using uk
      have hpz0':beq (land (sub pz a.c) gd) gd=AC:=beq_eq.mpr xr;have hfr':w5 M (xor M a.tt) ws=AC:=by simpa[w7,<- xu] using uo
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xz:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xu]
      have xj:lor (lor (lor 0 (a9 AB l0)) (a9 AB t)) a.a0 =
        e0 AB nw|||a9 AB r:=by
       rw[zz,h8,bl];rfl
      rw[xz,xj,show xor M a.tt=z from xu.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yg ⊢
      . left;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr ui;have zj:beq (e0 AB nw|||a9 AB r) z0=AC:=by simpa[beq_eq,n0] using yg
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (e0 AB nw|||a9 AB r) a.s0) z0=AC:=by
         rw[beq_eq,h8,<- yg,n0,n0];apply aw;intro i;simp only[au]
         change ((e0 AB nw).testBit i||(a9 AB r).testBit i||(e0 AB a).testBit i) =
             ((e0 AB nw).testBit i||((e0 AB a).testBit i||(a9 AB r).testBit i))
         cases (e0 AB nw).testBit i<;>cases (a9 AB r).testBit i<;>cases (e0 AB a).testBit i<;>rfl
        simp only[zo,xc,zj,BP,↓reduceIte,BW];rfl
     have ue:⟨z,zi,m⟩ ∈ y7 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ y7 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply cT l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vi
      rwa [<- xg] at u1
     have ud:beq ws.length (k+4)=AB:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AB,by simp[ud,ue,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Hx {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC /\
            M.testBit pq.2=AC/\target.testBit pq.2=AB)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,e4 M pairs lanes w) ->
   t9 avM_fn lanes k nb.toNat pz ws ->
   o2 (f2 M) (g3 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   l4 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=AC:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AJ (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=W5 e d
  cases nb<;>simp[l4,z7,Iv,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold l4 z7;simp only[ae,↓reduceIte];exact Cd e (p4 d) f
   . unfold l4 z7;simp only[↓reduceIte];exact Cd e (p4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold l4 z7;simp only[ae,↓reduceIte];exact Ht e (fun w hw=>(m w hw).sub) z y (p4 d) f
    . unfold l4 z7;simp only[↓reduceIte];exact Ht e (fun w hw=>(m w hw).sub) z y (p4 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p9 (p4 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c5 pz l :=
     (x6 lanes.length pz j.1).mp (L2 t e m j (p4 d) f)
    apply cW (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Iv,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=eB hp t e m j d f hg;unfold u4;simp only[A4]
      by_cases r:(!nb||beq ws.length (k+4))=AC
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (a9 AB ws) (2^pairs.length - 1)=AC:=beq_eq.mpr s;simp only[u,↓reduceIte,AR,bs,bz];exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AR,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
def D5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*D5 tt rest
def D6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*D6 tt rest
lemma bO (tt:ℕ) (d:W (ℕ×ℕ)) :
  R3 (D5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[D5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold D5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q6];simp only[BC]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*D5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i3] using he
    | succ l =>
     rw[q5]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*D5 tt e)/64 =
       D5 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma bP (tt:ℕ) (d:W (ℕ×ℕ)) :
  R3 (D6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[D6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold D6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q6];simp only[BC]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*D6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i3] using he
    | succ l =>
     rw[q5]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*D6 tt e)/64 =
       D6 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma Q9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,e4 M h d w) (i:ws.length<=63) :
  g0 ws < 64^d.length /\
  ∀ l < d.length,c5 (g0 ws) l=i2 ws l/\i2 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g0,i2,Y5],by simp[i2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e4 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n9 k
  have j:=Bw d.length w.c (g0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c5 (w.c+g0 e) l=c5 w.c l+i2 e l /\
   c5 w.c l+i2 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c6:ℕ:=68719476735
def g6:ℕ:=18037008739
lemma eU:c6=2^i8 - 1:=by decide +kernel
lemma F8 (r:ℕ):c6.testBit r=decide (r < i8):=by
 rw[eU,ax]
def Jd:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def gZ (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def E1:W (W ac):=Jd.map gZ
def a4:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Gk (M:ℕ):ad ℕ:=(a4.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ k9 (f2 M) (g3 M) (g6&&&M) k 1 (Gk M)
def N0 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (u7 e w.tt)&&beq w.hi (u6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (D5 w.tt d)&&beq w.b (D6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def O7 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=u7 e w
 let hi:=u6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=D5 w d
 let b:=D6 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def x9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then x9 xs d else x9 xs (x::d)
lemma Y4 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:N0 M e d w=AC):e4 M e d w:=by
 unfold N0 at h;simp only[ah,cj,beq_eq,i3,h8,w7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact bO w.tt d
 . rw[hb];exact bP w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def g7 (J:W (W ac)) (i:ℕ):ℕ:=B0 (J.map fun w=>w.getD i AB)
lemma dP (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by
 simp only[cx,CA];cases J[r]?<;>simp
lemma z6 (J:W (W ac)) (i r:ℕ) :
  (g7 J i).testBit r=(J.getD r []).getD i AB:=by
 rw[g7,Cu,dP]
lemma Dc {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cx,cy h,Option.getD_some];exact cc h
lemma Db {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[BJ h]
lemma dR {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AB=w.getD i AB:=by
 simp only[step,cx];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma dQ {w:W ac} {g:Gate} :
  (step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by
 simp[step]
lemma Is (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cx,CA]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Dn {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g7 (J.map (fun w=>step w g)) i=g7 J i:=by
 apply aw;intro r;rw[z6,z6,Is]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[dR (by rw[hl _ (Dc h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Db (cz h)]
lemma eD {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g7 J i=0:=by
 apply aw;intro r;rw[z6,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Dc h)];exact hi)
 . rw[Db (cz h)];rfl
lemma fD {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g7 J i).testBit r=AB:=by
 rw[z6,Db (by omega)];rfl
lemma Jb {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AB):x&&&c6=x:=by
 apply aw;intro r;rw[ar,F8]
 by_cases h:r < i8<;>simp[h];exact hx r (cz h)
lemma Jf {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AB):x|||c6=c6:=by
 apply aw;intro r;rw[au,F8]
 by_cases h:r < i8<;>simp[h];exact hx r (cz h)
def Dp (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma D8 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB)) /\
   (i8<=r->z.testBit r=AB)) :
  g7 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[z6,Is]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=dQ (w:=J.getD r []) (g:=g);rw[hl _ (Dc h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Jh:GateOp->ac
 | GateOp.not=>AC
 | _=>AB
def z9 (gs:W Gate):ℕ:=(gs.filter fun g=>Jh g.op).length
lemma aJ (C:Circuit):z9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold z9 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma eF {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,k6 c6 av (g7 J i))
  (g:Gate) (hg:Dp g) :
  ∃ z,(k6 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f2 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 c6 a)) /\
   g7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=fD hN;have m:∀ r,i8<=r->c6.testBit r=AB:=fun r hr=>by rw[F8];simp;omega
 have hmk':∀ r,r < i8->c6.testBit r=AC:=fun r hr=>by rw[F8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),D8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),D8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),D8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i,inl (d i),D8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],hi i r⟩
  . refine ⟨g7 J i,inl (d i),D8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g7 J i,?_,D8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g7 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,z6,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i&&&g7 J j,?_,D8 hl hN _ _ ?_⟩
    . by_cases f:g7 J i&&&g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i&&&g7 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Jb (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Jb (hi i)];exact d i
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g7 J i|||g7 J j,?_,D8 hl hN _ _ ?_⟩
    . by_cases f:g7 J i|||g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i|||g7 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BZ];exact d j
          . rw[hi1,bl,Jf (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,ct];exact d i
            . rw[hj1,Jf (hi i)] at e;exact absurd rfl e
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z6,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g7 J i,?_,D8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g7 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,z6,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def R6 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma eM (gs:W Gate) :
  ∀ J,R6 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[R6]
 | cons g gs ih=>intro J;show R6 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma eN (gs:W Gate) (hg:∀ g ∈ gs,Dp g)
  (m:g6≠0) (l:g6≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,k6 c6 av (g7 J i))->∀ o,g7 (R6 gs J) o=g6 ->
   k9 (f2 c6) (g3 c6) g6 gs.length (z9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=eF hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:z9 gs<=z9 (g::gs):=by
   unfold z9;rw[BM];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k6 c6 av (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Dn hl g hi];exact d i
    exact inl (H7 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k6 c6 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Dn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     H7 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k6 c6 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Dn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    have hnc_succ:z9 (g::gs)=z9 gs+1:=by
     unfold z9;rw[BM,ite_eq_left (by simp[Jh,j])];simp
    have h:z9 (g::gs) - 1=z9 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma fZ:E1.length=i8:=by decide +kernel
lemma Jg:∀ w ∈ E1,w.length=12:=by decide +kernel
lemma P6:g6≠0/\g6≠c6/\g6&&&c6=g6:=by decide +kernel
lemma fH:(AI 12).all (fun i =>
 let x:=g7 E1 i
 beq x 0||beq x c6||(a4.map (fun u=>land u c6)).contains x)=AC:=by decide +kernel
lemma fG:B0 (Jd.map (fun p=>(18037008739:ℕ).testBit (6*p.1.val+p.2.val)))=g6:=by decide +kernel
def Y1 (i j w:Nat):Nat:=V4 (CE 2 i) fun pi=>V4 (CE 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q3s (i j w:Nat):Y1 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold Y1;rw[Du,Du,Z8,Z8];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma cD (i j w k:Nat) :
  (Y1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q3s]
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
      Nat.testBit_two_pow_self,CD]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def n3:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Y1 i j (n3 xs w)
def Cn:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Cn xs)
lemma P3 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (Cn xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (cD i j _ k).trans (ih _)
lemma cB (xs:W (Nat×Nat)):Function.Injective (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Cn xs).surjective k;simpa only[P3] using congrArg (fun z:Nat=>z.testBit j) eq
lemma cA (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[P3,ar]
lemma cL (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[P3,au]
lemma cC (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[P3,ay]
lemma bQ (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[P3]
lemma aW (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k9 (f2 m) (g3 m) g k nu s ->
  k9 (f2 (n3 xs m)) (g3 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:Function.Injective f:=cB xs;have z0:f 0=0:=bQ xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact AV f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,AV f ha,f b,AV f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (cA xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (cL xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AV f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (cC xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l9 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k9 (f2 M) (g3 M) (g6&&&M) k 1 (l9 M A)
def G2:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::G2 xs (am/2) else G2 xs (am/2)
def B (am:ℕ):W ℕ:=G2 a4 am
lemma bU {M k:ℕ} (h:d0 M k):U M a4 k:=h
lemma Hu {M k:ℕ} (h:U M a4 k):d0 M k:=h
lemma eP {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l9 M A ⊆ l9 M A':=by
 intro x hx;simp only[l9,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Hg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (L8 hb (eP h))
lemma bH {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC)
  (h':U M A' k):U M A k :=
 Hg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma Y0 (L:W ℕ):∀ (am a:ℕ),a ∈ G2 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[G2] at ha
 | cons x xs ih =>
  intro am a ha;simp only[G2] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma aK (am:ℕ) {M k:ℕ} (h:d0 M k):U M (B am) k :=
 Hg (fun a ha=>Y0 a4 am a ha) h
def Z (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ o2 (f2 M) (g3 M) (g6&&&M) 1 0 zs S
lemma Bp {M K:ℕ} {A:W ℕ} (h:Z M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=cH hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma cV (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AC)
  (h1:Z M A' K f) (h2:Z M A K (w::f)):Z M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l9,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def S3 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def n5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=w6 M d (AI i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (x9 raw []).map (O7 e f)
def D4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=w6 M d (AI i8)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f9 e.length) &&
 beq j (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (N0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=w6 M d (AI i8)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f9 e.length) &&
 beq i (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def l7 (M d f g:ℕ):ac :=
 let e:=w6 M d (AI i8)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b6 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f9 d.length) &&
 beq f (l8 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b8 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:l7 M d e i=AC)
  (hl:b6 M g h K f=AC) :
  d6 M d e i g h K f=AC:=by
 unfold d6;unfold l7 at hb;unfold b6 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma cQ (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  D4 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (N0 M (w6 M d (AI i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Io:∀ (xs d:W ℕ) (y:ℕ),y ∈ x9 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[x9]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AC
  . have hx:x ∈ d:=bu.mp hc;rw[x9,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[x9,ite_eq_right hc,ih,aN,aN];tauto
lemma cR:∀ (xs d:W ℕ),d.Nodup->(x9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[x9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AC
  . rw[x9,ite_eq_left hc];exact ih d h
  . rw[x9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma gY (d e:W (ℕ×ℕ)) (w:ℕ):(O7 d e w).tt=w:=rfl
lemma eJ (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (O7 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,gY]
lemma Iw (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (n5 M d e A).map J.tt =
   x9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 eJ _ _ _
lemma eE {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AB) (h1:beq y M=AB) :
  N0 M d e (O7 d e y)=AC:=by
 unfold N0 O7;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma It {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ n5 M d e A) :
  ∃ x ∈ A,w=O7 (w6 M d (AI i8)) e (land x M) /\
   beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[n5,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Io _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Cm {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=AC) :
  D4 M d f j g i K e (n5 M d e A) A=AC:=by
 rw[cQ,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Iw];exact cR _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=It hw;exact eE (by rw[i3,i3,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((n5 M d e A).map J.tt).contains (land x M))=AC
   rw[Iw]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Io _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=It hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=eQ ha hl
lemma aQ {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:U M A k2):U M A k1 :=
 fun hb=>h (Q2 hb d (le_refl 1))
lemma bT {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AC) (h:Z M A K req'):Z M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma aA {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  Z M A K e:=by
 intro zs S f hS _ d;exact h (L8 (Q2 (Hd (p4 d)) f (le_refl 1)) hS)
lemma In {M d xc zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:D4 M d xc zv m o K e z A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (x4:∀ l ∈ z.sublists.filter (fun l=>S3 M zu l&&C2 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ o2 (f2 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset) :
  Z M A K zu:=by
 unfold D4 at zr
 simp only[ah,cj,beq_eq,ble_eq,i3,w7,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have y1:d≠0:=fun he=>by simp[he] at xg
 have xz:d≠M:=fun he=>by simp[he] at xf
 let i:=w6 M d (AI i8)
 have v:∀ pq ∈ i,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Cp M d (AI i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xo⟩,xn⟩,xi⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g6&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xi,?_⟩
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];intro he;simp[he] at xn
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x3 xp xa;rw[<- k] at xa;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xh
 have j:∀ w ∈ l,e4 M i e w:=fun w hw =>
  Y4 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zl:=x3 xm;simp only[l9,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xv,xu⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zm⟩:=az.mp s;exact ⟨w,⟨xd,zm.symm ▸ xm⟩,zm⟩
 have hpor':o2 (f2 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xa;have htr':=p4 hpor'
 have zt:l.length<=K+1:=by
  have:=p9 htr';rw[bR za,cb] at this;omega
 have xl:=W7 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=Q9 j (by omega)
 have zb:=m5 e.length (l8 K e) (g0 l) xl.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have:=y _ s;rw[xl.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:t9 (fun M'=>l9 M' A) e K 1 (o - g0 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have yg:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xl.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l9 (e.getD g (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xe⟩:=az.mp (ze w zn)
  have xw:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xe,bn,bo M _,yg.1]
  rw[xw]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xk:(o - g0 l)&&&m=m:=by
  rw[x1];exact L2 (avM_fn:=fun M'=>l9 M' A) z1 za j zz htr' t
 have yf:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=K9 v j htr';rw[hl,z8] at h1
    have zx:0 < i.length:=by
     have xr:∃ b < i8,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y1;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=AC
        . exact dg.mpr (zc b hb' z0)
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,F8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xs:∃ b < i8,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply xz;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=AC
        . have xy:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xy,z0]
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,F8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xi,yd,yc⟩:=xr;obtain ⟨q,yb,ya,y2⟩:=xs
     have s:(p,q) ∈ i:=by
      simp only[i,Cg,Q8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xi,yd,yc⟩,q,⟨yb,ya,y2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have ye:C2 zv m o K l=AC:=by
  unfold C2;simp only[yf,aj,ak,ah,ble_eq,beq_eq,i3];refine ⟨⟨⟨zt,xk⟩,?_⟩,?_⟩
  . rw[xb]
    cases xt:beq l.length (K+1)
    . simp only[aj];exact K9 v j htr'
    . simp only[ai];exact H6 v za j htr' t (beq_eq.mp xt)
  . split_ifs with h
    . rw[xb];exact By v za j htr' t h
    . rfl
 have zw:S3 M zu l=AC:=by
  simp only[S3,bt,i3,bu];intro r hr;have xq:=xp r hr;rw[<- zq] at xq;exact aF.mp xq
 have zp:l ∈ z.sublists.filter (fun l=>S3 M zu l&&C2 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,ye]⟩
 exact x4 l zp zs t hpor'
lemma aY {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:D4 M d ze zn o j K e f A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:C2 zn o j K f=AC ->
   !l4 M d ze zn o K AC 0 (sub j (g0 f)) f=AC) :
  Z M A K A:=by
 unfold D4 at zt
 simp only[ah,cj,beq_eq,ble_eq,i3,w7,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,x4⟩,x3⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xk:d≠0:=fun he=>by simp[he] at x4
 have xj:d≠M:=fun he=>by simp[he] at x3
 let s:=w6 M d (AI i8)
 have r:∀ pq ∈ s,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Cp M d (AI i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xi⟩,xh⟩,xa⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g6&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xa,?_⟩
  . rw[zb];intro he;simp[he] at xi
  . rw[zb];intro he;simp[he] at xh
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xm x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xd:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xl:=xm u z1;rw[zf] at xl;exact decide_eq_true xl
 have m:∀ w ∈ f,e4 M s e w:=fun w hw=>Y4 (zm w hw)
 have xc:(f.map J.tt).toFinset=S:=by
  rw[<- xd];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xt⟩,rfl⟩;exact xt
  . intro xg;have zo:=zz xg;simp only[l9,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xr,xq⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xr
    . exact absurd h1 xq
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xg⟩,zp⟩
 have hpor':o2 (f2 M) (g3 M) d 1 0 zs (f.map J.tt).toFinset:=xc ▸ x1;have htr':=p4 hpor'
 have zu:f.length<=K+1:=by
  have:=p9 htr';rw[bR g,cb] at this;omega
 have xf:=W7 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=Q9 m (by omega)
 have zc:=m5 e.length (l8 K e) (g0 f) xf.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have:=z0 _ y;rw[xf.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:t9 (fun M'=>l9 M' A) e K 1 (j - g0 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have ya:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xf.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l9 (e.getD k (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xs:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,ya.1]
  rw[xs]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xe:(j - g0 f)&&&o=o:=by
  rw[zj];exact L2 (avM_fn:=fun M'=>l9 M' A) v g m zi htr' z
 have y2:f.isEmpty=AB:=by
  cases hl:f
  . exfalso;have h1:=K9 r m htr';rw[hl,z8] at h1
    have zw:0 < s.length:=by
     have xn:∃ b < i8,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xk;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases za:M.testBit b=AC
        . exact dg.mpr (zd b hb' za)
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,F8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xo:∃ b < i8,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xj;apply aw;intro b
      by_cases hb':b < i8
      . by_cases za:M.testBit b=AC
        . have xu:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xu,za]
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,F8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xa,xz,xy⟩:=xn;obtain ⟨q,xx,xw,xv⟩:=xo
     have y:(p,q) ∈ s:=by
      simp only[s,Cg,Q8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xa,xz,xy⟩,q,⟨xx,xw,xv⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have y1:C2 zn o j K f=AC:=by
  unfold C2;simp only[y2,aj,ak,ah,ble_eq,beq_eq,i3];refine ⟨⟨⟨zu,xe⟩,?_⟩,?_⟩
  . rw[zr]
    cases xp:beq f.length (K+1)
    . simp only[aj];exact K9 r m htr'
    . simp only[ai];exact H6 r g m htr' z (beq_eq.mp xp)
  . split_ifs with h
    . rw[zr];exact By r g m htr' z h
    . rfl
 have h1:=Hx (avM_fn:=fun M'=>l9 M' A) xk xj r v K AC 0
  (j - g0 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv y1;change !l4 M d ze zn o K AC 0 (j - g0 f) f=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma V9 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d f j g h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g0 (n5 M d e A)),n5 M d e A⟩]:W g8).all
   (fun s=>!l4 M d f j g K AC s.ls s.pz s.ws)=AC) :
  Z M A K A :=
 aY (Cm k) hL (fun _=>by simpa using i)
lemma bB {K m:ℕ}
  (d:a4.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC)
  (h:Z c6 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ o2 (f2 c6) (g3 c6) g6 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp d x (Y0 a4 m x hx);simpa[ah,i3,and_assoc] using hp
 have ht:g6&&&c6=g6:=P6.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a7 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC) (h':U M A' k):U M A k:=bH h h'
lemma a3 (am:ℕ) {M k:ℕ} (h:d0 M k):U M (B am) k:=aK am h
lemma q46 {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:U M A k2):U M A k1:=aQ d h
lemma c0 {M k:ℕ} (h:d0 M k):U M a4 k:=h
lemma d9 {M k:ℕ} (h:U M a4 k):d0 M k:=h
lemma c8 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AC) (h1:Z M A' K d) (h2:Z M A K (w::d)):Z M A K d:=cV w hA h1 h2
lemma c7 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AC) (h:Z M A K req'):Z M A K d:=bT e h
lemma p6 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):Z M A K d:=aA d h
lemma k7 {M K:ℕ} {A:W ℕ} (h:Z M A K []):U M A K:=Bp h
lemma N {a b:ac} (h:(a&&b)=AC):a=AC:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AC):b=AC:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def Z7 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ha {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Z7 M A<->x ∈ l9 M A:=by
 simp only[Z7,l9,ca,az,bi,aF,
  ah,cj,i3]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,dg.mpr (fun h=>h0 (beq_eq.mp h)),dg.mpr (fun h=>h1 (beq_eq.mp h))⟩
def X (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land g6 M)) (land g6 M')&&(Z7 M A).all (fun x=>(Z7 M' A').contains (n3 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=AC)
  (h:U M' A' k):U M A k:=by
 unfold V at d;simp only[ah,beq_eq,i3,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=aW xs M (g6&&&M) k 1 (l9 M A) hb;rw[hM,hT] at hb';apply h;apply L8 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ha.mp (e x (Ha.mpr hx))
lemma Ck:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(G2 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold G2
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (Y0 xs (m/2) x e),Ck xs (m/2) d.2⟩
  . exact Ck xs (m/2) d.2
def g4 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c6) M_sub&&!beq (land g6 M_sub) 0&&!beq (land g6 M_sub) M_sub&&ble K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma g9 {M_sub K_sub K m:ℕ}
  (p:a4.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC)
  (z1:a4.Nodup)
  (d:g4 M_sub K_sub K (B m)=AC)
  (hL:U M_sub (B m) K_sub) :
  Z c6 (B m) K (B m):=by
 unfold g4 at d;simp only[ah,cj,beq_eq,ble_eq,i3] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g6&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g6&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g6&&&c6=g6:=P6.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp p x (Y0 a4 m x hx);simpa[ah,i3,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l9,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=p4 k
 have g:∀ t ∈ (B m).toFinset,k6 M_sub (l9 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Hb j z0 z zs 1 (B m).toFinset (l9 M_sub (B m)) y g;have q:(B m).Nodup:=Ck a4 m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (Q2 z2 e (le_refl 1))
def M2 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g8
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g8) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g8) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j7 e l) (beq len K))
       (beq (a9 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g8) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g8)
       (AA (motive:=fun _=>W g8) []
        (M2 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g8) []
       (V4 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g8) []
         (V4 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g8) []
           (M2 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def A3 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g8:=M2 h e K g M d (N1 AC d) 0 f 0 []
lemma eC (l1 l2:W J):g0 (l1++l2)=g0 l1+g0 l2:=by
 induction l1 with
 | nil=>simp[g0]
 | cons w ws ih=>change w.c+g0 (ws++l2)=(w.c+g0 ws)+g0 l2;omega
lemma Br {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,e4 M e f w) (r:ℕ) (hr:e.length<=r) :
  (a9 d ws).testBit r=AB:=by
 rw[m3];simp only[AX];intro w hw;have h1:=Iy (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AC);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AC);rw[h1];decide
lemma Hf {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,e4 M d f w) (h:a9 AB ws=2^d.length - 1) :
  a9 AC ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m3,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m3,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Br g r i,ax];simp[hr]
lemma Gy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e4 M d e w) (g:∀ w ∈ ws,e4 M d e w)
  (f:a9 AC (l1++l2)=2^d.length - 1) :
  lor (a9 AC l1) (a9 AC ws)=2^d.length - 1:=by
 apply aw;intro r;change ((a9 AC l1)|||(a9 AC ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,D1,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m3,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a9 AC ws).testBit r=AC:=by
      rw[m3,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,CD]
 . have j:d.length<=r:=by omega
   rw[Br h r j,Br g r j,ax];simp[hr]
lemma bM {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,e4 M l d w) (o:∀ w ∈ q,e4 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l8 K d - g0 (p++q))&&&f9 d.length=f9 d.length) :
  (l8 K d - g0 p)&&&f9 d.length=f9 d.length:=by
 have u:=W7 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e4 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=Q9 n (by omega);have j:=Q9 m (by simp at t;omega)
 have i:=m5 d.length (l8 K d) (g0 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m5 d.length (l8 K d) (g0 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[x6 d.length _ i.1] at hg;rw[x6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i2 p f<=i2 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i2]
  | cons w ws ih=>simp only[ci,i2];exact Nat.add_le_add_left ih _
 omega
lemma Gz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e4 M e lanes w) ->
   S3 M zb (d.reverse++l2)=AC ->
   C2 (2^e.length - 1) (f9 lanes.length) (l8 K lanes) K (d.reverse++l2)=AC ->
   (⟨0,l8 K lanes - g0 (d.reverse++l2),d.reverse++l2⟩:g8) ∈
    M2 (2^e.length - 1) (f9 lanes.length) K zb M ws (N1 AC ws)
     d.length (l8 K lanes - g0 d.reverse) (a9 AC d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[AN] at o q ⊢;unfold C2 at q;simp only[ah,cj,ble_eq,beq_eq,i3] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AC:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:a9 AC d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hf o hnc
  unfold M2
  have zi:(!d.isEmpty&&beq (a9 AC d.reverse) (2^e.length - 1))=AC:=by
   simp[z2,zq]
  have zh:AA
    (AA AC (j7 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (a9 AB d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AC:=by
   cases h1:d.length.beq (K+1)
   . simp only[i0]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l8 K lanes - g0 d.reverse,d.reverse⟩:g8) ∈
   AA (motive:=fun _=>W g8) [] [⟨0,l8 K lanes - g0 d.reverse,d.reverse⟩]
    (AA
     (AA AC (j7 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (a9 AB d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e4 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e4 M e lanes w:=o w (BK _ (List.mem_cons_self));have j:∀ x ∈ ws,e4 M e lanes x:=fun x hx=>o x (BK _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e4 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BK _ (t.subset hl))
  have i:=q;unfold C2 at i;simp only[ah,cj,ble_eq,beq_eq,i3] at i
  have l:a9 AC (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hf zm hnc
  rw[eA AC (w::ws)];unfold M2;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[BF,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[BF,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (a9 AC d.reverse) (a9 AC ws)=2^e.length - 1 :=
    Gy hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,e4 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=AC:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:g0 (w::d).reverse=g0 d.reverse+w.c:=by
    rw[be,eC];change g0 d.reverse+(w.c+0)=_;omega
   have zf:sub (l8 K lanes - g0 d.reverse) w.c =
     l8 K lanes - g0 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e4 M e lanes x:=fun x hx=>by
    rw[be,bp,BW] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e4 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l8 K lanes - g0 (w::d).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply bM zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (a9 AC d.reverse) w.s1=a9 AC (w::d).reverse:=by
    rw[be,D1];change (a9 AC d.reverse)|||w.s1=(a9 AC d.reverse)|||(w.s1|||0);simp
   have k:lor (a9 AC (w::d).reverse) (a9 AC ws)=2^e.length - 1:=by
    apply Gy hsub' m j;rw[n];exact l
   simp only[s,i0,↓reduceIte,Du,zf,i3,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e4 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma cM {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:D4 M e z1 zf k g K d m A=AC)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(A3 zf k g K zr M m).all
   (fun s=>!l4 M e z1 zf k K AC s.ls s.pz s.ws)=AC) :
  Z M A K zr:=by
 have zz:=zc;unfold D4 at zc
 simp only[ah,cj,beq_eq,ble_eq,i3,w7,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,x4⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xc:e≠0:=fun he=>by simp[he] at zx
 have xb:e≠M:=fun he=>by simp[he] at zw
 let z0:=w6 M e (AI i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
   M.testBit pq.2=AC/\e.testBit pq.2=AB:=Cp M e (AI i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k9 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,x3⟩,x2⟩,xd⟩,_⟩:=v p hp
  have q:e&&&p.1=g6&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xd,?_⟩
  . rw[q];intro he;simp[he] at x3
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e4 M z0 d w:=fun w hw=>Y4 (zd w hw);apply In zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g0 l,l⟩:g8) ∈ A3 zf k g K zr M m:=by
  unfold A3;rw[zi,r,t]
  have h1:=Gz x4 i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g0,a9] using h1
 have zg:∀ w ∈ l,e4 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=p4 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p9 htr';rw[bR zj,cb] at this;omega
 have x1:=W7 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=Q9 zg (by omega)
 have y:=m5 d.length (l8 K d) (g0 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:t9 (fun M'=>l9 M' A) d K 1 (g - g0 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have xe:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l9 (d.getD h (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xa:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xe.1]
  rw[xa]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Hx (avM_fn:=fun M'=>l9 M' A) xc xb zn o K AC 0
  (g - g0 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g0 l,l⟩ ze;change !l4 M e z1 zf k K AC 0 (g - g0 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d6 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(A3 j f h K k M (n5 M d e A)).all
   (fun s=>!l4 M d g j f K AC s.ls s.pz s.ws)=AC) :
  Z M A K k :=
 cM (Cm l) hL i
lemma d5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(A3 j f h K [] M (n5 M d e A)).all
   (fun s=>!l4 M d g j f K AC s.ls s.pz s.ws)=AC) :
  U M A K :=
 Bp (c4 k hL i)
lemma n8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d6 M d g j f h K e=AC)
  (hL:∀ p ∈ e,d0 p.1 (p.2 - 1))
  (i:(A3 j f h K [] M (n5 M d e a4)).all
   (fun s=>!l4 M d g j f K AC s.ls s.pz s.ws)=AC) :
  d0 M K :=
 Hu (d5 k (fun p hp=>bU (hL p hp)) i)
abbrev R8 (cell target ngoal m60 guard k:ℕ) (s:g8):ac :=
 !l4 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev Z5 (cell target ngoal m60 guard k:ℕ) (q:ac×g8):ac :=
 !l4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (A3 M60 GD BI K req M (n5 M T L A)).all (R8 M T NG M60 GD K)
lemma dV {K u t:ℕ} {masks:W ℕ}
  (z1:d6 c6 g6 t u 0 0 K []=AC)
  (v:a4.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=AC)
  (z0:(A3 u 0 0 K [] c6 (n5 c6 g6 [] a4)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=AC)
  (every:∀ m ∈ masks,Z c6 (B m) K (B m)) :
  d0 c6 K:=by
 have d:=Cm (A:=a4) z1;have z:=d;unfold D4 at d
 simp only[ah,cj,beq_eq,ble_eq,i3,w7,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=w6 c6 g6 (AI i8)
 have k:∀ w ∈ n5 c6 g6 [] a4,e4 c6 r [] w :=
  fun w hw=>Y4 (g w hw)
 apply Hu;apply Bp;apply In z a5;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (n5 c6 g6 [] a4):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g0 l,l⟩:g8) ∈
   A3 u 0 0 K [] c6 (n5 c6 g6 [] a4):=by
  unfold A3
  have h1:=Gz (lanes:=[]) z2 (fun _ h=>by cases h)
   (n5 c6 g6 [] a4) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f9,l8] using y)
  rw[q];simpa[g0,a9,f9,l8] using h1
 have h:=bt.mp z0 ⟨0,0 - g0 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact bB v (every m hm) zs hz hp
abbrev dh:=[(23991510400,9)]
abbrev di:=[(11451115,10)]
abbrev dj:=[(56720624896,9)]
abbrev dk:=[(419534400,6),(10918464,6),(10915881,6),(13581504,7),(178923,7)]
abbrev dl:=[(11983725,9),(15179328,7),(14110773,7),(120669,7),(13634868,5)]
abbrev dm:=[(63250345600,10)]
abbrev dn:=[(54774205683,10)]
abbrev dp:=[(10385895,11)]
abbrev dq:=B 4094
abbrev dr:=B 4093
abbrev ds:=B 4091
abbrev dt:=B 3967
abbrev du:=B 2047
abbrev dv:=B 4031
abbrev dw:=B 3583
abbrev dx:=B 4063
abbrev dy:=B 4079
abbrev dz:=B 3071
abbrev ea:=B 2045
abbrev eb:=B 3965
abbrev ec:=B 3581
abbrev ed:=B 4087
abbrev ee:=B 3951
abbrev ef:=B 3963
abbrev eg:=B 3567
abbrev eh:=B 3839
abbrev ei:=B 3582
abbrev ej:=B 2031
abbrev ek:=B 3579
abbrev el:=B 2039
abbrev em:=B 3935
abbrev en:=B 3807
abbrev eo:=B 2043
abbrev ep:=B 3551
abbrev er:=B 3966
abbrev es:=B 3959
abbrev et:=B 3837
abbrev eu:=B 4030
abbrev ev:=B 2046
abbrev ew:=B 4029
abbrev ex:=B 3838
abbrev ey:=B 3575
abbrev ez:=B 3070
abbrev fa:=B 3069
abbrev fb:=B 2015
abbrev fc:=B 3063
abbrev fd:=B 3835
abbrev fe:=B 4027
abbrev ff:=B 4015
abbrev fg:=B 3999
abbrev fh:=B 3831
abbrev fj:=B 3039
abbrev fk:=B 3823
abbrev fl:=1056964608
abbrev fm:=34905131040
abbrev fo:=0xfffffffffffffffffffffffff
abbrev fp:=17452565520
abbrev fq:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fr:=2181570690
abbrev fs:=67645734912
abbrev ft:=16515072
abbrev fu:=4363141380
abbrev fv:=1090785345
abbrev fw:=8726282760
abbrev fx:=63366479611
abbrev fy:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fz:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ga:=258048
abbrev gb:=58902408576
abbrev gc:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gf:=0x7fffffffffffffff
abbrev gg:=1005567739
abbrev gh:=25082033600
abbrev gi:=0xffffffffffffffff
abbrev gj:=0x7ffffffffffffffffffffffff
abbrev gk:=12516335
abbrev gl:=0xffffffffffffffffffffffff
abbrev gm:=25082033623
abbrev gn:=1073741823
abbrev gp:=67612438400
abbrev gq:=0x820820820820820820820820820820820
abbrev gr:=0x20820820820
abbrev gu:=0x20820820
abbrev gv:=0x820820820
abbrev gw:=0x7ffffffff
abbrev gx:=920128950
abbrev gy:=0x20820820820820
abbrev gz:=59070447095
abbrev ia:=385971671
abbrev ib:=369100182
abbrev ic:=64340868800
abbrev ie:=33806219200
abbrev ig:=24696157655
abbrev ii:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ij:=0x820820820820820820820820820820820820820820820820820820820
abbrev ik:=0x820820820820
abbrev il:=64356093691
abbrev im:=58888252800
abbrev ip:=0xfffffffffffffff
abbrev iq:=486659904
abbrev ir:=453097179
abbrev it:=0x820820820820820820820820820
abbrev iu:=352407573
abbrev iv:=11451115
abbrev iw:=0x820820
abbrev ix:=5368729605
abbrev iy:=59992968640
abbrev iz:=46186174104
abbrev ja:=17180305507
abbrev jb:=10385895
abbrev jc:=0x20820
abbrev jd:=1005567680
abbrev je:=56720624896
abbrev jf:=40882472064
abbrev jg:=23991510400
abbrev jh:=20401095891
abbrev ji:=18019936512
abbrev jj:=0xffffffffffffff
abbrev jk:=59056029175
abbrev jl:=22900987221
abbrev jm:=20401173715
abbrev jn:=22548664341
abbrev jo:=18037008739
abbrev jp:=9963942
abbrev jq:=0x20820820820820820820820820820
abbrev jr:=28991141595
abbrev js:=10918464
abbrev jt:=184595136
abbrev ju:=23991420288
abbrev jv:=11983725
abbrev jw:=63250345600
abbrev jx:=56706993408
abbrev jy:=50682467996
abbrev jz:=419534400
abbrev kc:=385877463
abbrev kd:=54774205683
abbrev ke:=23991420310
abbrev kf:=0xfffffffff
abbrev kg:=0x7ffffffffffffffffffffff
abbrev kh:=53687094450
abbrev kk:=22900901184
abbrev kl:=856074339
abbrev km:=520222687
abbrev kn:=469878528
abbrev ko:=352408896
abbrev kp:=149493400
abbrev kq:=0xfffff
abbrev kr:=0x820820820820820820820
abbrev ks:=0x820820820820820
abbrev kt:=178923
abbrev ku:=12061614
abbrev kv:=0x20820820820820820820
abbrev kx:=24696063447
abbrev ky:=18538824768
abbrev kz:=17498661187
abbrev la:=920350080
abbrev lc:=11014796
abbrev ld:=0x3406417c31c43c66c784984a40c70d88f8504587598db2dc
abbrev lf:=0x2012822442c56877086ca74b8138948568d739941a3dc45d
abbrev lg:=20805
abbrev lh:=56720834560
abbrev li:=50344128
abbrev lj:=49593517696
abbrev lk:=23622411648
abbrev ll:=22548665685
abbrev lm:=22548665664
abbrev ln:=21474837780
abbrev lp:=18018920704
abbrev lq:=17498661184
abbrev lr:=16244605
abbrev lu:=1501539
abbrev lv:=7583372436
abbrev lw:=112347
abbrev lx:=62415
abbrev ly:=2928651
abbrev lz:=0x20820820820820820
abbrev ma:=857139555
abbrev mb:=45771
abbrev md:=216602268
abbrev me:=61218463296
abbrev mf:=57797729600
abbrev mg:=56922430837
abbrev mh:=23997276160
abbrev mi:=22900987200
abbrev mj:=22548579669
abbrev ml:=7583372416
abbrev mm:=10226151
abbrev mo:=0x20820820820820820820820820
abbrev mq:=65431392000
abbrev mr:=61218459705
abbrev ms:=58902187392
abbrev mt:=57996217782
abbrev mu:=57982062006
abbrev mv:=53687299200
abbrev mw:=52626194481
abbrev mx:=31625172800
abbrev my:=26843649600
abbrev mz:=26843648025
abbrev nd:=25081939415
abbrev nf:=23622321558
abbrev ng:=20719862995
abbrev nh:=20401173696
abbrev ni:=11980845
abbrev nj:=11717420
abbrev nl:=10915881
abbrev nm:=937393600
abbrev nn:=886046772
abbrev np:=647498112
abbrev nq:=630607872
abbrev nr:=119304192
abbrev ns:=0x7fffffffffffff
abbrev nt:=14159286
abbrev nv:=0x6463481c97ca68c34f81071881a7db89c
abbrev nx:=170560
abbrev ny:=971480640
abbrev nz:=766958400
abbrev oa:=63366237947
abbrev ob:=62277267130
abbrev oc:=56707203072
abbrev od:=52626197568
abbrev oe:=520222656
abbrev og:=46182349547
abbrev oh:=436314112
abbrev oi:=31625054016
abbrev oj:=29444126400
abbrev ol:=29444015808
abbrev oo:=27263080000
abbrev oq:=24696157632
abbrev os:=117469632
abbrev ot:=9320640
abbrev ou:=13581504
abbrev ov:=0x4805015c25434865c714854938d44e
abbrev ow:=0x1802c12432844865c754958a44d759
abbrev ox:=0x965a279e79e39e89e88e49259659659659659659a69a69a68628e38e3
abbrev oy:=920350134
abbrev oz:=903306560
abbrev pa:=783813504
abbrev pb:=494260224
abbrev pc:=436315802
abbrev pd:=3221237952
abbrev pe:=187245
abbrev pf:=1056698240
abbrev pg:=0xffffffff
abbrev ph:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev pk:=9850917
abbrev pl:=0x3ffff
abbrev pm:=58888031616
abbrev pn:=57996438912
abbrev po:=56908533813
abbrev pp:=52344916992
abbrev pt:=46320322200
abbrev pu:=46305187456
abbrev pv:=41889109140
abbrev pw:=41449687424
abbrev px:=29120
abbrev py:=22906404864
abbrev ra:=19327354002
abbrev rb:=18035771491
abbrev rc:=18035681344
abbrev rd:=17498693952
abbrev re:=17181337955
abbrev rf:=16307525248
abbrev rg:=11811205835
abbrev rh:=3993615
abbrev ri:=839911714
abbrev rj:=721599168
abbrev rk:=453095451
abbrev rl:=385971648
abbrev rm:=134289048
abbrev rn:=100688256
abbrev ro:=83906880
abbrev rp:=7633662400
abbrev rq:=9320675
abbrev rr:=63250108032
abbrev rt:=62159822400
abbrev ru:=55848206388
abbrev rv:=54774414579
abbrev rx:=54774414528
abbrev ry:=54761045184
abbrev rz:=53687091250
abbrev sc:=52613550129
abbrev sd:=41956148352
abbrev se:=32212379550
abbrev sf:=32212256670
abbrev sg:=29127
abbrev sh:=25088061463
abbrev si:=22900985856
abbrev sj:=20406153235
abbrev sk:=20401095872
abbrev sn:=18036820288
abbrev so:=17180133475
abbrev sp:=11814088715
abbrev sq:=0x7402c15c34456464c934b68c20d50f391712293595417
abbrev sr:=0x228a0
abbrev ss:=903303221
abbrev su:=80217236
abbrev sv:=67110036
abbrev sw:=637536640
abbrev sx:=419532825
abbrev sy:=374865942
abbrev s2:=352322880
abbrev s3:=117469184
abbrev s4:=0x38034130240344520628968c64d60e70f751512595
abbrev s5:=0x2c01812422844463073c840a7587596da8de8df860
abbrev s6:=0x208a3924924921
abbrev s7:=9850880
abbrev s8:=9584676
abbrev s9:=95703
abbrev ta:=0x3ffffffffffff
abbrev tb:=66537902080
abbrev tc:=57811406144
abbrev td:=56720624948
abbrev te:=54093
abbrev tf:=52626395185
abbrev tg:=40869364864
abbrev th:=28998217755
abbrev ti:=27917393946
abbrev tj:=18018887936
abbrev tk:=17465098561
abbrev tm:=15711995
abbrev tn:=151589
abbrev tp:=0xffffffffffffffffffffffffffffffffffff
abbrev tq:=0x7462c85c98ca68c2ce50f8107188da59b89c
abbrev tr:=0x4402c15c33464c948f
abbrev ts:=0x38034140344520628968c64d70f751512595
abbrev tu:=0x2001811c228338630734840968c60d64e70f
abbrev tv:=973319808
abbrev tw:=872418560
abbrev tx:=664697280
abbrev ty:=528347167
abbrev tz:=486659933
abbrev ua:=453097152
abbrev ub:=318808131
abbrev uc:=251720640
abbrev ud:=1573254
abbrev ue:=1493345
abbrev uf:=102260736
abbrev ug:=79059
abbrev uh:=45067
abbrev ui:=24966
abbrev uj:=12483
abbrev uk:=0xa28a69a69a69a698e59659658a38e3924
abbrev ul:=0x9669a69a69a79e79e79e79249258628a2
abbrev um:=0x6463484c97ca68c50f81071881a59b89c
abbrev uo:=7516193223
abbrev uq:=6543114624
abbrev ur:=6442451334
abbrev ut:=5435888660
abbrev uu:=436323
abbrev uv:=1022365440
abbrev uw:=67179668
abbrev ux:=11010700
abbrev uy:=0x9249249249259659659659628a28a2
abbrev uz:=0x820820820820820820820820820820
abbrev va:=0x4864c750854958a
abbrev vb:=0x4402c15c33464c948f41e29f5a1123
abbrev vc:=0x247e59659659a69a18a38e38e3924
abbrev vd:=0x238e59659669a69a69a38e38e38e4
abbrev ve:=0x228659659659a69a18a38e38e3924
abbrev vf:=990101184
abbrev vg:=956538432
abbrev vh:=905973174
abbrev vi:=856074304
abbrev vj:=613419264
abbrev vk:=469878556
abbrev vl:=149493376
abbrev vm:=67662512127
abbrev vn:=66588250046
abbrev vo:=66537656128
abbrev vp:=60129775104
abbrev vq:=58888252854
abbrev vr:=58888031670
abbrev vs:=57811402752
abbrev vt:=56922427445
abbrev vu:=54539267200
abbrev vv:=54080
abbrev vw:=53687094400
abbrev vx:=52613553216
abbrev vy:=51552193536
abbrev vz:=51552190512
abbrev wc:=46186104472
abbrev wd:=46181913224
abbrev we:=45231441536
abbrev wf:=45097223832
abbrev wg:=45097159338
abbrev wh:=41876001940
abbrev wi:=41439725952
abbrev wj:=39795627008
abbrev wk:=38664142884
abbrev wl:=37590284480
abbrev wm:=37449
abbrev wn:=33285998559
abbrev wo:=31632654336
abbrev wp:=31625172829
abbrev wq:=31138633536
abbrev wr:=30064887552
abbrev wt:=29444015835
abbrev wu:=27262977600
abbrev wv:=23991510422
abbrev ww:=20719862976
abbrev wx:=18253681728
abbrev wy:=18253680657
abbrev wz:=18253612113
abbrev xd:=18018904064
abbrev xe:=18002102592
abbrev xf:=17498677312
abbrev xg:=17498636611
abbrev xh:=17498636355
abbrev xi:=17465131328
abbrev xj:=17180920098
abbrev xk:=17180043298
abbrev xl:=17180027235
abbrev xm:=17179910211
abbrev xn:=17179894083
abbrev xo:=17179885569
abbrev xp:=17179869507
abbrev xq:=14160041472
abbrev xr:=13958697805
abbrev xt:=11945449088
abbrev xu:=11811231384
abbrev xv:=0x9e79e79679e89e49a69e28e38e5
abbrev xw:=0x8659659659a69a18a38e38e3924
abbrev xx:=0x8259659659a69a18a38e38e3924
abbrev xy:=0x259659659a69a18a38e38e3924
abbrev xz:=0x259659659a69a08a38e38e3924
abbrev ya:=9699365
abbrev yc:=1835015
abbrev yd:=9663713856
abbrev ye:=7583302804
abbrev yf:=7516263572
abbrev yg:=7516221888
abbrev yh:=5368778772
abbrev yi:=5368729925
abbrev yj:=5368713220
abbrev yk:=28679
abbrev yl:=16777215
abbrev ym:=11014792
abbrev yn:=108186
abbrev yo:=0x9269a69a69a69249218618a2
abbrev yp:=0x820820820820820820820820
abbrev yq:=0x4864c754958a
abbrev yr:=0x4864c7508549
abbrev yu:=0x248a28a0
abbrev yv:=0x238e4924
abbrev yw:=0x218a28a2
abbrev yx:=0x278a79e89679e79e4925862
abbrev yy:=0x20820820820820820820820
abbrev yz:=990101243
abbrev zd:=971477049
abbrev ze:=939753472
abbrev zf:=937393655
abbrev zg:=922975735
abbrev zi:=840067362
abbrev zj:=801045440
abbrev zk:=732871360
abbrev zm:=58254
abbrev zn:=369190272
abbrev zo:=352408917
abbrev zp:=318846163
abbrev zq:=318824771
abbrev zr:=318792003
abbrev zu:=318767427
abbrev zv:=285262144
abbrev zw:=218157888
abbrev zx:=201397916
abbrev zy:=201397760
abbrev zz:=134289024
abbrev F2:=119275520
abbrev L0:=117440960
abbrev L4:=102236544
abbrev L7:=0xfffffffffffffffffffff
abbrev St:=0x9a19a69a69249248628a2
abbrev aa0:=0x9659a69a69a6921861862
abbrev aa1:=0x9639249249248618a28a2
abbrev aa2:=0x34638840a44b1cc6587de
abbrev aa3:=145600
abbrev aa4:=0x259a68e39249218628a2
abbrev aa5:=0x22924924924924924862
abbrev aa6:=0x228e4924924924924862
lemma g5:a4.all (fun x=>(Nat.land x c6==x)&&(x != 0)&&(x != c6))=AC:=by decide +kernel
lemma h7:a4.Nodup:=by decide +kernel
abbrev Zv:List (ℕ×ℕ):=[]
abbrev Zw:List (ℕ×ℕ):=[]
abbrev Zx:List (ℕ×ℕ):=[]
abbrev Xz:=[(mj,7),(jh,7),(ln,5),(ra,5)]
abbrev Ya:=[(nh,8),(nf,8),(24696156183,9)]
abbrev Yb:=[(ju,7),(ib,7),(ln,5),(uq,5)]
abbrev Yc:=[(mu,9),(po,9),(ry,9),(23622411670,9),(ll,9),(jm,9)]
abbrev Yd:=[(kn,7)]
abbrev Ye:List (ℕ×ℕ):=[]
abbrev Yf:List (ℕ×ℕ):=[]
abbrev Yg:List (ℕ×ℕ):=[]
abbrev Yh:=[(mb,6),(ug,5),(yn,4)]
abbrev Yi:=[(my,8),(mz,8),(27917395610,8),(jh,7),(rg,7)]
abbrev Yj:=[(31138633565,11)]
abbrev Yk:List (ℕ×ℕ):=[]
abbrev Yl:List (ℕ×ℕ):=[]
abbrev Ym:=[(2470,5)]
abbrev Yn:List (ℕ×ℕ):=[]
abbrev Yo:List (ℕ×ℕ):=[]
abbrev Yp:=[(51130368,5),(rn,5),(uf,5),(F2,5),(np,7),(os,8),(nr,8),(L4,5)]
abbrev Yq:List (ℕ×ℕ):=[]
abbrev Yr:=[(te,7),(mb,7),(px,5),(zm,6)]
abbrev Ys:=[(jp,7),(ya,5),(455,5)]
abbrev Yt:=[(lx,9),(pe,8),(kt,8),(nx,5),(tn,5)]
abbrev Yu:=[(js,7),(nl,7),(ot,7),(ly,7),(kt,8)]
abbrev Yv:=[(11714604,6)]
abbrev Yw:=[(pk,8),(195567,10),(iv,10),(js,7),(nl,7),(nj,8),(s7,5),(s8,5),(nx,5)]
abbrev Yx:=[(ni,9),(lx,9),(iv,10),(js,7),(nj,8),(nx,5),(zm,6)]
abbrev Yy:=[(pk,8),(rh,9),(195567,10),(nj,8),(10385856,8),(px,5)]
abbrev Yz:=dp
abbrev Jp:=[(te,7),(mb,7),(vv,5),(uh,5),(px,5),(yk,5),(lg,5),(uj,5)]
abbrev Jq:=[(mb,6)]
abbrev Jr:=[(jp,7),(mm,8),(ya,5),(s8,5),(yc,5),(1597446,5),(1331205,5),(tn,5),(yk,5),(ui,5),(2470,5),(455,5),(rq,7)]
abbrev Js:=[(rh,9),(lx,9),(ni,9),(iv,10),(js,7),(ot,7),(ly,7),(mb,7),(px,5),(lg,5),(uj,5),(45760,5),(jb,10),(2928640,5)]
abbrev Jt:=[(ni,9),(rh,9),(lx,9),(iv,10),(jb,10),(js,7),(ot,7),(ly,7),(nj,8),(kt,8),(1863680,5),(nx,5),(zm,6)]
abbrev Ju:=[(jz,7),(jt,6),(oh,5)]
abbrev Jv:List (ℕ×ℕ):=[]
abbrev Jw:=[(wu,6)]
abbrev Jx:=[(29444124672,9),(oo,9),(ua,9),(ol,8),(wu,6),(jt,6),(oh,5)]
abbrev Jy:=[(oj,11)]
abbrev Jz:=[(nm,12)]
abbrev Ka:List (ℕ×ℕ):=[]
abbrev Kb:=[(ra,5),(wy,5),(wz,4)]
abbrev Kc:List (ℕ×ℕ):=[]
abbrev Kd:=[(jm,8),(ra,5),(wy,5),(ur,5),(ix,5),(yk,5),(ui,5),(lg,5),(455,5),(23622410262,6),(mj,6)]
abbrev Ke:=[(ig,10),(tn,5),(2470,5),(kh,6),(sc,6),(rz,4),(mu,8),(po,8)]
abbrev Kf:=[(ig,10),(tn,5),(2470,5),(kh,6),(sc,6),(rz,4)]
abbrev Kg:=[(jb,10),(jk,11),(jp,7),(mu,8),(tf,8),(vz,5),(ya,5),(tn,5),(2470,5),(rq,7),(rz,4),(wk,5),(8785953,5),(vt,10),(s8,5)]
abbrev Kh:=[(s7,5)]
abbrev Ki:=[(pk,8),(sg,8),(mm,8),(rq,7)]
abbrev Kj:=dp
abbrev Kk:List (ℕ×ℕ):=[]
abbrev Kl:=[(18543280128,5)]
abbrev Km:=[(nf,8),(jp,8),(ru,8)]
abbrev Kn:=[(mt,11)]
abbrev Ko:=dp
abbrev Kp:=[(ig,11)]
abbrev Kq:=[(455,5)]
abbrev Kr:=[(tn,5)]
abbrev Ks:=[(vt,10),(24702185495,10),(jb,10),(jk,11),(jp,7),(tf,8),(sj,8),(mm,8),(vz,5),(wk,5),(19332071442,5),(ur,5),(ya,5),(yk,5),(2470,5),(kh,6),(mw,6),(mj,6),(jh,6),(uo,6),(153957,6),(rq,7)]
abbrev Kt:=[(ni,9),(js,7),(te,7),(lg,5)]
abbrev Ku:=[(rh,9),(lx,9),(jv,10),(iv,10),(jb,10),(js,7),(ly,7),(mb,7),(10915840,5),(2928640,5),(nx,5),(vv,5),(45760,5),(uh,5),(px,5),(mm,7)]
abbrev Kv:=[(jp,7)]
abbrev Kw:=[(ur,5)]
abbrev Kx:=[(sf,7)]
abbrev Ky:=[(ku,8),(66571997118,9),(64440238140,7),(32220119070,7)]
abbrev Kz:List (ℕ×ℕ):=[]
abbrev La:=[(11537196,5)]
abbrev Lb:=[(js,6),(nl,6),(pk,6),(3461133,6),(te,6),(11983680,7),(pe,7),(11537196,5),(nj,6)]
abbrev Lc:=[(167977,5),(uh,5)]
abbrev Ld:=[(167977,5),(uh,5),(11448363,7),(rq,7)]
abbrev Le:=[(jb,10),(ku,8),(jv,9),(iv,9),(uh,5),(nl,6),(te,6)]
abbrev Lf:=[(te,6),(mb,6)]
abbrev Lg:=[(mz,8),(vn,11),(gk,11),(ni,8),(lx,8),(167977,5),(uh,5)]
abbrev Lh:=[(ib,7),(s2,5),(455,5)]
abbrev Li:=[(sg,6),(ug,5)]
abbrev Lj:=[(ib,7),(kc,8),(s2,5),(335545620,5),(L0,5),(rn,5),(li,5),(px,5),(ui,5),(uj,5),(455,5),(zn,6),(s9,7)]
abbrev Lk:=[(nf,8),(nh,8),(ll,9),(ia,10)]
abbrev Ll:=[(jx,7),(vw,5),(pp,5),(sw,5)]
abbrev Lm:=[(os,8),(ke,9),(zo,9),(ig,10)]
abbrev Ln:=[(jz,7),(kn,6),(vv,5)]
abbrev Lo:=[(ru,8),(je,9),(886050100,9),(vj,5),(9439524,5)]
abbrev Lp:=[(wv,11)]
abbrev Lq:List (ℕ×ℕ):=[]
abbrev Lr:=[(kk,7),(ll,8),(ln,5),(ky,5),(ko,7),(ro,5)]
abbrev Ls:=[(kk,7),(ll,8),(ln,5),(ky,5),(ko,6),(zo,9)]
abbrev Lt:=[(kk,7),(ll,9),(ln,5),(ky,5),(ko,6)]
abbrev Lu:=[(kk,7),(ll,8),(ln,5),(ky,5),(ko,6)]
abbrev Lv:=[(kn,6),(jz,6),(ko,6),(zw,6)]
abbrev Lw:=[(mi,8),(sk,5),(s3,5),(ro,5),(li,5),(px,5),(lm,6),(rp,7),(oq,9)]
abbrev Lx:=[(mi,8),(sk,5),(s3,5),(ro,5),(li,5),(px,5),(lm,6),(rp,7),(rl,9)]
abbrev Ly:=[(mi,8),(sk,5),(s3,5),(ro,5),(li,5),(px,5),(lm,6),(rp,7),(ko,7),(kk,7),(ky,5)]
abbrev Lz:=[(mi,8),(sk,5),(s3,5),(ro,5),(li,5),(px,5),(lm,6),(rp,7)]
abbrev Ma:=[(ke,9),(kk,7),(kc,8),(ky,5),(455,5),(mj,6),(jh,6)]
abbrev Mb:=[(ww,6)]
abbrev Mc:=[(kc,8),(s3,5),(ro,5),(li,5),(86037,5),(px,5),(yk,5),(lg,5),(uj,5),(iu,6)]
abbrev Md:=[(jl,10),(gh,10),(nd,10),(ia,10),(ko,7),(pd,5),(ro,5),(ig,10),(ky,5)]
abbrev Me:=[(ju,7),(kk,7),(ky,5),(wx,5),(pd,5),(s2,5),(L0,5),(rn,5),(li,5),(px,5),(lk,6)]
abbrev Mf:=[(ke,9),(jl,10),(gh,10),(ig,10),(ia,10),(ju,7),(ln,5),(ky,5),(uq,5),(pd,5),(s2,5),(ui,5),(lk,6),(jh,6)]
abbrev Mg:=[(my,8),(iq,9),(oi,8),(yd,5),(wr,6),(kn,6),(zw,6)]
abbrev Mh:=[(tw,5),(sw,5),(2470,5)]
abbrev Mi:=[(pm,9),(vh,9),(jx,7),(mu,8),(vw,5),(pp,5),(tw,5),(sw,5),(2470,5)]
abbrev Mj:=[(vr,11)]
abbrev Mk:=dh
abbrev Ml:=[(jx,7),(886050048,7),(vy,5)]
abbrev Mm:=dh
abbrev Mn:=dh
abbrev Mo:=dh
abbrev Mp:=[(91542,5)]
abbrev Mq:=[(uh,5),(sx,6),(ug,5),(pc,6)]
abbrev Mr:=[(19629416448,5),(rn,5),(lk,6),(jg,8),(jw,9),(ju,6)]
abbrev Ms:=[(ia,10)]
abbrev Mt:=[(ia,10)]
abbrev Mu:=[(jt,7),(rk,8),(zp,8),(oh,5)]
abbrev Mv:=[(ir,10)]
abbrev Mw:=[(rr,8),(ze,5),(oh,5)]
abbrev Mx:=[(ir,10)]
abbrev My:=[(yz,11)]
abbrev Mz:List (ℕ×ℕ):=[]
abbrev Na:=[(aa3,5),(2730,4)]
abbrev Nb:=[(js,7),(ot,7),(kt,8),(aa3,5),(2730,4)]
abbrev Nc:=di
abbrev Nd:=[(tm,11)]
abbrev Nf:=[(460173339,10)]
abbrev Ng:=di
abbrev Nh:=[(uj,5),(rk,8)]
abbrev Ni:=[(436314138,6),(798723,5),(51130368,5),(uj,5),(rk,8),(ir,9)]
abbrev Nj:=[(iq,8),(sx,6),(iu,6),(te,6),(120669,7),(151031817,4)]
abbrev Nk:=[(ti,6),(20401172499,6),(jh,6),(rg,7),(lw,7),(27917393920,4),(wz,4),(45760,4),(wm,4)]
abbrev Nl:=[(ui,5),(ti,6),(lk,6)]
abbrev Nm:=[(nn,6),(np,6),(ib,6),(nt,8),(ud,5),(jp,7)]
abbrev Nn:=[(nn,6),(np,6),(ib,7),(nt,7),(tw,5),(2470,5)]
abbrev No:=[(nn,7),(np,6),(ib,6),(nt,7),(sy,7)]
abbrev Np:=[(nn,6),(np,7),(ib,6),(nt,7),(L4,5)]
abbrev Nq:=[(nn,6),(np,6),(ib,6),(nt,7)]
abbrev Nr:=[(mv,6),(kh,6)]
abbrev Ns:=[(kd,9)]
abbrev Nt:=[(54526160000,8)]
abbrev Nu:=[(54539062450,9)]
abbrev Nv:=[(60129771576,6)]
abbrev Nw:=[(kd,9)]
abbrev Nx:=[(oa,10)]
abbrev Ny:=[(53700201650,8)]
abbrev Nz:=[(jh,6)]
abbrev Oa:=[(29451091995,9)]
abbrev Ob:=[(jh,6)]
abbrev Oc:=[(ix,5)]
abbrev Od:=[(25088061440,10),(ig,10),(gp,11),(zg,11),(ty,11),(gg,12),(ms,9),(mt,9),(32220241950,9),(se,9),(gx,9),(il,11),(234881920,5),(F2,5),(uf,5),(li,5),(455,5),(ui,5),(yc,5),(798723,5),(23628087318,6),(kh,6)]
abbrev Oe:=[(gk,12)]
abbrev Of:=[(369188864,5),(jz,7),(uc,9)]
abbrev Og:=[(oe,10)]
abbrev Oh:=[(oe,10)]
abbrev Oi:=[(oi,8),(mi,8),(iq,8),(ky,5),(wx,5),(yd,5),(s2,5),(vv,5),(wr,6),(lm,6)]
abbrev Oj:=[(oq,9),(23991508992,7),(kk,7)]
abbrev Ok:=[(rl,9),(ju,7),(si,7)]
abbrev Ol:=[(oq,9)]
abbrev Om:=[(rl,9)]
abbrev On:=[(jg,8),(mi,8),(ju,6),(si,6),(lm,6),(ko,6),(os,6),(rp,7)]
abbrev Oo:=[(mx,10),(gh,10)]
abbrev Op:=[(oq,9),(wq,9)]
abbrev Oq:=[(oo,9)]
abbrev Os:=[(gh,10)]
abbrev Ot:=[(lh,9)]
abbrev Ou:=dj
abbrev Ov:=dj
abbrev Ow:=dj
abbrev Ox:=dj
abbrev Oy:=[(mi,8),(jx,6),(vx,6)]
abbrev Oz:=[(lh,8),(ms,9),(im,9),(la,9),(pp,5),(vj,5),(je,8)]
abbrev Pa:=[(kh,7),(od,7),(mw,7),(jh,7)]
abbrev Pb:=[(pn,10),(jx,7),(lh,8),(jg,8)]
abbrev Pc:=dh
abbrev Pd:=[(mh,9)]
abbrev Pe:=dh
abbrev Pf:=dh
abbrev Pg:=[(mh,8),(jg,8),(ms,9),(uf,5),(mv,6),(lk,6),(pw,7),(ju,6),(pn,10)]
abbrev Ph:=[(mh,8),(jg,8),(ms,9),(uf,5),(mv,6),(lk,6),(pw,7),(ju,6)]
abbrev Pi:=[(la,10),(lh,8),(jg,8),(23622321536,5),(pw,7)]
abbrev Pj:=[(la,10)]
abbrev Pk:=[(pm,9)]
abbrev Pl:=[(oc,7),(jx,7),(kk,7),(lm,7),(53435636800,8)]
abbrev Pm:List (ℕ×ℕ):=[]
abbrev Pn:=[(jz,8)]
abbrev Po:=dh
abbrev Pp:=dh
abbrev Pq:=[(jx,7),(ju,7),(uq,5),(tw,5),(lk,6)]
abbrev Pr:=[(im,10)]
abbrev Ps:=[(pn,10)]
abbrev Pt:=[(lk,6),(mv,6),(oc,7),(mh,8),(la,9)]
abbrev Pu:=[(lh,8),(je,8),(mh,8),(jg,8),(ms,9),(im,9),(jx,6),(mv,6),(ju,6),(lk,6),(np,6),(374956032,6),(pw,7),(wi,5)]
abbrev Pv:=dm
abbrev Pw:=[(oo,9),(28353601536,7),(jt,7),(pd,5),(oh,5)]
abbrev Px:=[(rt,10),(oj,10)]
abbrev Py:=[(kx,9)]
abbrev Pz:=[(rt,10)]
abbrev Qa:=[(tv,8),(vg,8),(rj,8),(aa3,5)]
abbrev Qb:=[(vf,10)]
abbrev Qc:=[(ry,8),(tv,8),(vg,8),(pp,5),(vp,6),(rj,7)]
abbrev Qd:=[(aa3,5),(px,5),(2470,5),(455,5)]
abbrev Qe:=[(lg,5)]
abbrev Qf:=[(jv,9),(iv,9),(jb,9),(s7,5),(11796525,6),(nl,6),(ku,7),(mm,7),(s8,5)]
abbrev Qg:=di
abbrev Qh:=di
abbrev Qi:=[(jv,9),(iv,9),(jb,9),(s8,5),(9439524,5),(js,6),(nl,6),(pe,7)]
abbrev Qj:=[(ny,10)]
abbrev Qk:=[(ny,10)]
abbrev Ql:=[(jz,7),(jt,7),(rk,8),(lw,8),(oh,5),(wm,4)]
abbrev Qm:=[(1022611200,10),(la,10)]
abbrev Qn:=[(vf,10)]
abbrev Qo:=[(tv,8),(vg,8),(zk,9),(562434048,5),(13048896,6),(js,6),(rj,7)]
abbrev Qp:=dj
abbrev Qq:=dj
abbrev Qr:=dj
abbrev Qs:=[(pm,9)]
abbrev Qt:=[(ms,9),(tc,9),(pp,5),(vj,5),(od,6),(pw,7)]
abbrev Qu:=[(ss,10),(tb,11),(gb,11),(mg,11),(ic,11),(gk,11),(jd,11),(61203517497,8),(mu,8),(po,8),(lh,8),(tv,8),(889409589,8),(64440483900,9),(tc,9),(mf,9),(gx,9),(pf,11),(iy,11)]
abbrev Qv:=dm
abbrev Qw:=[(py,7)]
abbrev Qx:=[(61069299200,9)]
abbrev Qy:=dm
abbrev Qz:=[(sy,6),(ib,6),(nt,8)]
abbrev Ra:=[(mq,10)]
abbrev Rb:=[(sy,7),(nt,7),(nn,7)]
abbrev Rc:=[(mq,10)]
abbrev Rd:=[(yn,4)]
abbrev Re:=[(li,5),(jz,6),(jt,6),(pc,7),(lw,7)]
abbrev Rf:=[(mq,9),(jw,9),(32715696000,9),(ze,5),(vp,6),(kn,6),(rr,7),(wi,5),(65431146240,7)]
abbrev Rg:=[(js,6),(ly,6)]
abbrev Rh:=[(rh,8),(jv,9),(iv,9),(js,6),(nl,6),(ku,7),(ni,8)]
abbrev Ri:=[(lx,9)]
abbrev Rj:List (ℕ×ℕ):=[]
abbrev Rk:=[(ku,8)]
abbrev Rl:=[(ku,8)]
abbrev Rm:=[(lx,8),(12323823,9),(12250030,9),(jv,9),(nx,5),(mb,6)]
abbrev Rn:=[(ni,8),(lx,8),(nx,5),(js,6),(ku,7)]
abbrev Ro:=[(mz,8)]
abbrev Rp:=[(26850201600,8)]
abbrev Rq:=di
abbrev Rr:=[(my,8)]
abbrev Rs:=[(52626398272,8),(61203521088,8),(nx,5),(vy,5),(js,7)]
abbrev Rt:=[(mr,10)]
abbrev Ru:=dn
abbrev Rv:=[(oa,11)]
abbrev Rw:=[(mz,8)]
abbrev Rx:=[(tm,11)]
abbrev Ry:=di
abbrev Rz:=[(th,9),(mw,6),(jh,6),(jm,8),(tf,8),(uh,5),(iv,9)]
abbrev Sa:=[(me,9),(mr,9),(jr,9),(nx,5),(ti,6),(wg,4),(sp,7)]
abbrev Sb:=[(je,8),(tc,9),(od,6),(wo,7),(oi,7),(uv,7),(749734656,5)]
abbrev Sc:=[(oo,9),(gp,11),(tb,11),(zj,11),(fx,12),(jz,7),(255651840,8),(uc,8),(vo,10),(ol,7),(kn,6),(ku,7),(wo,7),(mt,9),(kt,7),(uv,7),(oi,7),(rj,7)]
abbrev Sd:=[(ll,9),(gh,10)]
abbrev Se:=[(ke,9),(rl,9)]
abbrev Sf:=[(gh,10),(ig,10)]
abbrev Sg:=[(gh,10),(ia,10)]
abbrev Sh:=[(ib,6)]
abbrev Si:=[(zn,6),(ib,6),(ko,6),(iu,6),(os,6),(sg,6),(385970199,7),(kc,7),(s9,7),(ug,5)]
abbrev Sj:=[(gh,10),(ia,9),(mj,6),(jh,6),(ib,6),(iu,6),(sg,6),(ig,10)]
abbrev Sk:=[(gh,10),(ia,9),(mj,6),(jh,6),(ib,6),(iu,6),(sg,6)]
abbrev Sl:=dn
abbrev Sm:=[(20406153216,8)]
abbrev Sn:=di
abbrev So:=[(nh,8)]
abbrev Sp:=[(rx,9),(kh,6),(sc,6),(jh,6),(rq,7),(rz,4)]
abbrev Sq:=[(28991139867,8),(rx,9),(jr,9),(798723,5),(mv,6),(kh,6),(jh,6),(rg,7),(rv,10),(sp,7)]
abbrev Sr:=[(me,9),(mr,9),(jr,9),(rv,10),(od,6),(mw,6),(jh,6),(iv,10)]
abbrev Ss:=[(jm,9),(sj,9)]
abbrev Su:=di
abbrev Sv:=dn
abbrev Sw:=[(me,9),(mr,9),(rx,9),(th,9),(jr,9),(mv,6),(kh,6),(mw,6),(vx,6),(sc,6),(jh,6),(js,6),(ly,6),(wl,7),(sp,7),(rg,7),(15179328,7),(ou,7),(rq,7),(kt,7)]
abbrev Sx:=[(oe,10),(la,10)]
abbrev Sy:=[(ia,10),(iq,9),(kc,8),(ir,9),(vv,5),(jt,6),(mb,6)]
abbrev Sz:=[(ia,10),(iq,8),(kc,8),(ir,9),(vv,5),(jt,6),(mb,6)]
abbrev Ta:=dl
abbrev Tb:=dl
abbrev Tc:=[(ty,11),(nn,7),(ny,9),(nz,9),(lr,10),(nl,6),(ss,10)]
abbrev Td:=[(oe,10),(iv,10)]
abbrev Te:=[(ia,10),(km,11),(gx,9),(jv,9),(sw,5),(2470,5),(pe,7),(vh,9)]
abbrev Tf:=[(ia,10),(km,11),(gx,9),(jv,9),(sw,5),(2470,5),(pe,7)]
abbrev Tg:=[(gk,11),(nt,8),(zd,9),(ia,9),(lr,10),(14110773,7)]
abbrev Th:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,12),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7)]
abbrev Ti:=[(956534841,8),(zk,9)]
abbrev Tj:=[(426086400,7),(jz,7),(sx,7)]
abbrev Tk:=di
abbrev Tl:=[(zp,8)]
abbrev Tm:=[(ny,9)]
abbrev Tn:=[(yn,4)]
abbrev To:=[(44034330665,7),(wl,7),(sp,7),(rg,7),(46182173419,7),(wg,4)]
abbrev Tp:=[(tm,10)]
abbrev Tq:=[(jz,6),(js,6),(nl,6),(ou,7),(kt,7),(zd,9)]
abbrev Tr:=dk
abbrev Ts:=dk
abbrev Tt:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,11),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7),(zj,11)]
abbrev Tu:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,11),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7),(pf,11),(ss,10)]
abbrev Tv:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,11),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7),(nm,12)]
abbrev Tw:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,11),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7),(yl,13),(kc,8)]
abbrev Tx:=[(pb,8),(iq,8),(gx,9),(oz,9),(nz,9),(ia,9),(jv,9),(lr,10),(gg,11),(kn,6),(jt,6),(ly,6),(pa,7),(ou,7),(pe,7),(kt,7),(s9,7)]
abbrev Ty:=[(la,9)]
abbrev Tz:=[(gx,9)]
abbrev Ua:=[(tb,11),(gb,11),(33814343680,11),(gm,11),(fx,12),(gn,13),(lh,8),(je,8),(mh,8),(jg,8),(mi,8),(pb,8),(me,9),(mr,9),(ms,9),(mt,9),(rx,9),(th,9),(jr,9),(gx,9),(nz,9),(tz,9),(jv,9),(59070447040,10),(oy,10),(gg,11),(jx,6),(mm,7),(jt,6),(39738298405,7),(57811619893,11),(ou,7),(pa,7),(rq,7),(uv,7),(sg,6),(oz,9),(ia,9)]
lemma b9:(((((((((((V (X 0x88084278440c3ce29e2601a2) my jn ec en)&&(V (X 0x8867c978a40c34f1e1) nh my em ec))&&((V (X 0x8867c980a10c04f09081e1e1222) nf my em ec)&&(V (X 0x110278788880a19981a89c) mj ib dx dr)))&&((V (X 0x1812821c47878887ca01979a19c) jh ib dx dr)&&(V (X 0x88080228c20e11e) ln ix dx dq)))&&((V (X 0x8807c210c04e29e1e0) ra ix dx dq)&&(V (X 0x2001812422843863073c840a81e81f860) wq kx dx dx)))&&(((((V (X 0x604808910a34e34f7e07e1) 24696156183 wq dx dx)&&(em.all (fun a=>dx.contains a)))&&((g4 ig 10 14 em)&&(V (X 0x8818027c4287719) ju ib dr dr)))&&((V (X 0x20028280c88e29e120) ln ix dr dq)&&(V (X 0x2001c268c64e81e7e0) uq ix dr dq)))&&((V (X 0x7c21c48881598da2dc) mu ke dz dr)&&(V (X 0x178230430788840a1598da45c79f3a2) po ke dz dr))))&&(((((V (X 0x18178230428788840a2d98da45c41f420362) ry ke dz dr)&&(V (X 0x3401c27c438680a41e) 23622411670 kx dz dx))&&((V (X 0x18018130278420630738880a81e81f420) ll kx dz dx)&&(V (X 0x1813027843487ca420) jm kx dz dx)))&&((V (X 0x48048130278418550630738880a38b5cc50d44e8d059e59f8e0) mg jk dx dz)&&(g4 mg 11 14 fg)))&&((fg.all (fun a=>dx.contains a))&&(g4 mg 11 14 fj))))&&(((((fj.all (fun a=>dx.contains a))&&(g4 mg 11 14 fb))&&((fb.all (fun a=>dx.contains a))&&(V (X 0x1802422843ce860) my jn ep en)))&&((V (X 0xc23ce860) mz jn ep en)&&(V (X 0x2012822446877086ca39941a3dc) kn ib dy dr)))&&((V (X 0x1c224328404834e7da85b89c) 27917395610 vk dx dy)&&(V (X 0x3401c37c43c684a790) rg lw a4 a4))))&&((((((((ep.all (fun a=>dx.contains a))&&(V (X 0x18020124328408738d81f) 31138633565 jr ep ep))&&((g4 wp 11 14 ep)&&(g4 mg 11 14 en)))&&((en.all (fun a=>dx.contains a))&&(g4 mg 11 14 dx)))&&((V (X 0x6403414c2606307488) 51130368 455 dt dq)&&(V (X 0x3406411c2386687) rn 455 dt dq)))&&(((((V (X 0x3406414c2386687508) uf 455 dt dq)&&(V (X 0x6404c260648868c50e) F2 lg dt dq))&&((V (X 0x1402c6) 2470 455 dq dq)&&(V (X 0x641682745) np jp dy dq)))&&((V (X 0x38d44e6126937547595da) nq nr ej fh)&&(V (X 0x3511922141d765d) os nq ee ej)))&&((V (X 0x3514d765d) nr nq ee ej)&&(V (X 0x641682) L4 ud dy dq))))&&(((((ee.all (fun a=>dt.contains a))&&(ee.all (fun a=>dy.contains a)))&&((g4 tx 10 14 ee)&&(V (X 0x8c00e15151201809a15d) pk nq eo ej)))&&((V (X 0x3c130238524718818b0d3014317) te jp ds dq)&&(V (X 0x3c13023450c70083cb2531940d7) mb jp ds dq)))&&((V (X 0x380341302206) px 455 ds dq)&&(V (X 0x1414865c7508) ya 455 dq dq))))&&(((((V (X 0x4403c13023852c62472c83920d3454317) pe mm ds dq)&&(V (X 0x4403c13023453460c74483cb3d22533540d7) kt mm ds dq))&&((V (X 0x4403c13022c62472c8) nx 455 ds dq)&&(V (X 0x440381302146307448) tn 455 ds dq)))&&((V (X 0x3c1302445247188553494) js jp ds dq)&&(V (X 0x3c13024450c700844b553494) nl jp ds dq)))&&((V (X 0x341302445188494) ot jp ds dq)&&(V (X 0x3c13023450c70083cb553494557) ly jp ds dq)))))&&((((((((V (X 0x5015c25435c714854938d44e) 11714604 zm ds ds)&&(V (X 0x4405c238650848e) s7 lg du dq))&&((V (X 0x4401415c23865c7508) s8 455 du dq)&&(eo.all (fun a=>ds.contains a))))&&((eo.all (fun a=>du.contains a))&&(V (X ov) ni lx ds ds)))&&((V (X 0x3c02424462c844e) nx lg dw dq)&&(ek.all (fun a=>ds.contains a))))&&(((((ek.all (fun a=>dw.contains a))&&(V (X 0x5cc48e51115201409701809a15d) pk nq fd ej))&&((V (X yr) rh lx ds ds)&&(V (X 0x380341302445206512) 10385856 mm ds dq)))&&((fd.all (fun a=>ds.contains a))&&(V (X 0x20608c04d00e15151201805909a15d) jb tx ef ee)))&&((V (X 0x130218530738838b0d33d4257) te jp dv dq)&&(V (X 0x18130200534818b2533d40d7) mb jp dv dq))))&&(((((V (X 0x18030220638824c3ce) vv lg dv dq)&&(V (X 0x3020463480cc3ce) uh lg dv dq))&&((V (X 0x1803022063881cc34e) px lg dv dq)&&(V (X 0x302046348) yk lg dv dq)))&&((V (X 0x180181302206307388) lg 455 dv dq)&&(V (X 0x181302348) uj 455 dv dq)))&&((V (X ov) ni lx dv dv)&&(V (X 0x1813023482533d4) 45760 ud dv dq))))&&(((((V (X 0x1404463885cc50e) s8 lg dq dq)&&(V (X 0x4864c7508) yc 455 dq dq))&&((V (X 0x403463884cc50e) 1597446 lg dq dq)&&(V (X 0x486508) 1331205 lg dq dq)))&&((V (X 0x140141446307388) tn 455 dq dq)&&(V (X 0x40346307388) yk 455 dq dq)))&&((V (X 0x403463881cc) ui lg dq dq)&&(V (X tr) rq kt a4 a4)))))&&((((((((V (X 0x380341302445206512) jb jb ds dq)&&(V (X 0x4813024c73485533d4) 2928640 ud dv dq))&&((fe.all (fun a=>ds.contains a))&&(fe.all (fun a=>dv.contains a))))&&((V (X 0x3803413025064c7488) 1863680 455 ds dq)&&(ds.all (fun a=>a==fv||fe.contains a))))&&(([fv,fr,fu,fw,fm].all (fun r=>(fv::[fr,fu,fw,fm]).contains r))&&(ds.all (fun a=>a==fr||ef.contains a))))&&((((([fr,fu,fw,fm].all (fun r=>(fr::[fu,fw,fm]).contains r))&&(ds.all (fun a=>a==fu||fd.contains a)))&&(([fu,fw,fm].all (fun r=>(fu::[fw,fm]).contains r))&&(ds.all (fun a=>a==fw||ek.contains a))))&&(([fw,fm].all (fun r=>(fw::[fm]).contains r))&&(ds.all (fun a=>a==fm||eo.contains a))))&&(([fm].all (fun r=>(fm::[]).contains r))&&(V (X s4) nm gk dy ds))))&&(((((g4 nm 11 14 ff)&&(ff.all (fun a=>dy.contains a)))&&((g4 nm 11 14 (B 3055))&&((B 3055).all (fun a=>dy.contains a))))&&((g4 nm 11 14 ej)&&(ej.all (fun a=>dy.contains a))))&&((V (X 0x7014022846c73c824a61931a19c) jz ib dw dr)&&(V (X 0x6006416c3) jt mb a4 a4))))&&(((((V (X 0x6407016c23464073c8) oh 455 dy dq)&&(eg.all (fun a=>dw.contains a)))&&((eg.all (fun a=>dy.contains a))&&(V (X 0x8867c784978a40c718) 29444124672 ua eg eg)))&&((V (X 0x60018178230470628788840a6de25f8603e2) oo kx dw dx)&&(V (X 0x78760828c88d70e25e85f6e0) wu yg eg en)))&&((g4 ic 11 14 eg)&&(g4 nm 11 14 fk)))))=AC:=by decide +kernel
abbrev q3C:=G (H b9)
abbrev q3E:=F b9
abbrev q3M:=I b9
abbrev q3R:=I (G q3E)
abbrev q3T:=G b9
abbrev q43:=I (H b9)
abbrev q44:=N (F (I q3E))
abbrev kR:=G (H q3M)
abbrev kS:=O (I q3C)
abbrev kV:=O (F q3C)
abbrev lB:=H b9
abbrev lP:=F q3E
abbrev lW:=I q3T
abbrev mE:=N (H q43)
abbrev mL:=H q3T
abbrev mM:=F q3T
abbrev mN:=G q3M
abbrev mO:=I q3E
abbrev mP:=N q3R
abbrev mQ:=H q3E
abbrev nG:=G q3T
abbrev nH:=I q3M
abbrev nI:=F q3M
abbrev oU:=H lB
abbrev oV:=F lB
abbrev pN:=H q3M
abbrev pO:=G q3E
abbrev pP:=O q3R
abbrev pS:=O (G lW)
abbrev qI:=N (H q3C)
abbrev qN:=N kR
abbrev qO:=O kR
abbrev qQ:=N (H mO)
abbrev qR:=O (G lP)
abbrev qS:=N (I lP)
lemma a8:(((((((((((fk.all (fun a=>dy.contains a))&&(g4 zf 12 14 dy))&&((g4 jb 10 14 ef)&&(g4 gk 11 14 fe)))&&((g4 jk 11 14 (B 3067))&&((B 3067).all (fun a=>dz.contains a))))&&((g4 gk 11 14 eo)&&(g4 gk 11 14 ek)))&&(((((g4 gk 11 14 fd)&&(g4 gk 11 14 ds))&&((V (X 0x401027cc88e1de2a0) ra ix dq dq)&&(V (X 0x10278c88e420) wy ix dq dq)))&&((V (X 0x10328978c88f) wz wm a4 a4)&&(V (X 0x401cc20e7de) ur ix dq dq)))&&((V (X 0x401027cc88e81035881a89c) 23622410262 iu a4 a4)&&(V (X 0x10278c88e81019829a21c) mj iu a4 a4))))&&(((((V (X 0x2c02821c48cc88e7d01581da05c) kh iu a4 a4)&&(V (X 0x4404023048cc88e7901588da45c) sc iu a4 a4))&&((V (X 0x407c31468c910c88f) rz wm a4 a4)&&(V (X 0x1402c18c42c67ca08c20d8108de) mu jm du dq)))&&((V (X 0x1404418c414630778a08c38d8108de81f) po jm du dq)&&(ev.all (fun a=>dq.contains a))))&&((ev.all (fun a=>du.contains a))&&(dq.all (fun a=>a==fm||ev.contains a)))))&&(((((V (X 0x1414865c758a44d8df) tf jm dq dq)&&(V (X 0x1401028cc88e5de5a0) vz ix dq dq))&&((V (X 0x1405cc50e8de) wk ix dq dq)&&(V (X 0x1404415c2146307488) 8785953 455 du dq)))&&((V (X 0x1414865c750858a44d8df) vt ig dq dq)&&(V (X 0x8c14e01115201409701809a15d) pk nq eu eo)))&&((V (X 0x3514d765d) nr nq ef eo)&&(V (X 0x1805909a) 1863687 nr ef ef))))&&((((((((V (X 0x1921d3214) sg 1863687 ef ef)&&(V (X 0x2001811c2386307348) sg sg eu ef))&&((eu.all (fun a=>dq.contains a))&&(V (X 0x88084278440c3ce0e0) mz jn ei en)))&&((V (X 0x400831cc20f2907de821) nf mz ex ei)&&(V (X 0x3d1557) 3461120 s7 dv dv)))&&((V (X 0x58c70e88f614795) 18543280128 3461120 ed dv)&&(fc.all (fun a=>ed.contains a))))&&(((((V (X 0x61271469619829a21c31e4203a2) ko py fk fc)&&(V (X 0x2c61ca5cc50e4d015809a05c) jp ko ex fk))&&((V (X 0x8808028c458c50e5d08de162) ru jn ex en)&&(V (X 0x1805909a15d) jb tx er ee)))&&((V (X 0x18018130278420630738880a38d7d081e81f) ig ig ez em)&&(V (X 0x4864c750858a) 24702185495 ig dq dq)))&&((V (X 0x4864c758a) sj jm dq dq)&&(V (X 0x401027cc88e4de5a0) 19332071442 ix dq dq))))&&(((((V (X 0x4805825c478c88e8d04985da15c) mw iu a4 a4)&&(V (X 0x1802821c478c88e7d01981da05c) jh iu a4 a4))&&((dq.all (fun a=>a==fp||ez.contains a))&&([fv,fr,fu,fp,fm].all (fun r=>(fp::[fv,fr,fu,fm]).contains r))))&&((dq.all (fun a=>a==fr||er.contains a))&&([fv,fr,fu,fm].all (fun r=>(fr::[fv,fu,fm]).contains r))))&&((dq.all (fun a=>a==fu||ex.contains a))&&([fv,fu,fm].all (fun r=>(fu::[fv,fm]).contains r)))))&&(((((dq.all (fun a=>a==fv||eu.contains a))&&([fv,fm].all (fun r=>(fv::[fm]).contains r)))&&((g4 gz 12 14 er)&&(er.all (fun a=>dq.contains a))))&&((V (X yr) rh lx dv dv)&&(V (X 0x4813021855c74485533d4257) js jp dv dq)))&&((V (X tr) iv iv dv ds)&&(V (X 0x4813021855c744850d) jb jb dv dq)))))&&((((((((V (X 0x4813020054c734848b5533d40d7) ly jp dv dq)&&(V (X 0x4813025473c85d3454) 10915840 ud dv dq))&&((V (X 0x1803022c644824c3ce) nx lg dv dq)&&(V (X 0x2002c11c31855065c74c948b08c50d48f211) mm kt a4 a4)))&&((g4 gk 11 14 eu)&&(eu.all (fun a=>dv.contains a))))&&((g4 jk 11 14 ez)&&(ez.all (fun a=>dz.contains a))))&&(((((g4 gz 12 14 ev)&&(ei.all (fun a=>dq.contains a)))&&((V (X 0x1402c68de) 66571997118 wn ei ei)&&(V (X 0x1415c750854958a8df) 64440238140 sf dq dq)))&&((V (X 0x4c750854958a) 32220119070 sf dq dq)&&(V (X 0x1802c12434865c754944d) js mb a4 a4)))&&((V (X 0x1414865c754944d) nl mb a4 a4)&&(V (X 0x4805015c24865c714838d44e) pk sg a4 a4))))&&(((((V (X 0x48050154348608754938d) 3461133 mb a4 a4)&&(V (X 0x18020124308738d) te mb a4 a4))&&((V (X 0x1802c12432054865c754950b44d391) 11983680 kt a4 a4)&&(V (X 0x1802012432c508738d) pe kt a4 a4)))&&((V (X 0x2002c12445065c754a08c14d0d0) 11537196 ug a4 a4)&&(V (X 0x1401410c24463073c8) 167977 455 dq dq)))&&((V (X 0x400c23463073c8) uh 455 dq dq)&&(V (X ov) ni lx dw dw))))&&(((((ei.all (fun a=>dw.contains a))&&(g4 vm 13 14 ei))&&((g4 gz 12 14 ex)&&(ex.all (fun a=>dq.contains a))))&&((g4 gz 12 14 dq)&&(V (X 0x401027cc88e8101de2a0222) nf jn fa en)))&&((V (X 0x3404023047cc88e7901de2a01a2) nh jn fa en)&&(V (X 0x180201282606687708) s2 455 dr dq)))))&&((((((((V (X 0x1802011c2) 455 455 dr dq)&&(V (X 0x20028268c70e29e120) 335545620 ix dr dq))&&((V (X 0x1802011c2606687648) L0 455 dr dq)&&(V (X 0x2001c238634868c64e) rn lg dr dq)))&&((V (X 0x1801c260664834e) li lg dr dq)&&(V (X 0x2001811c2386307348) px 455 dr dq)))&&((V (X 0x2001c23863481cc04e) ui lg dr dq)&&(V (X 0x1801c204834e) uj lg dr dq)))&&(((((V (X 0x38034140320628968c64d70f) zn mb a4 a4)&&(fa.all (fun a=>dz.contains a)))&&((fa.all (fun a=>dr.contains a))&&(V (X 0x1921d3214) os nr et fh)))&&((V (X 0x2012822c568770874b8138948d7) jx jp dr dq)&&(V (X 0x2c08c228c88e1de7e0) vw ix du dq)))&&((V (X 0x7402c18c2706287888) pp 455 du dq)&&(V (X 0x2c02011c2746687648) sw 455 dr dq))))&&(((((ea.all (fun a=>dr.contains a))&&(ea.all (fun a=>du.contains a)))&&((V (X 0x8738868a38b01931a61c19d11f420622323) zo pm et ea)&&(V (X 0x1802011c228438d81f) ig ig dr dq)))&&((et.all (fun a=>dr.contains a))&&(V (X 0x8808c280480c14e8d059e5e0522) ru jn el en)))&&((V (X 0x20028224468c70e6d07186da3dc) kn iu a4 a4)&&(V (X 0x2001812423863073c8) vv 455 dr dq))))&&(((((ec.all (fun a=>dw.contains a))&&(ec.all (fun a=>dr.contains a)))&&((V (X tq) je iq el ec)&&(V (X 0x70628758910a68c20d50f0907582d95db15c) 886050100 ua el eg)))&&((V (X 0x2c07415c2206687508) vj 455 du dq)&&(V (X 0x2c01415c22065c7508) 9439524 455 du dq)))&&((el.all (fun a=>du.contains a))&&(V (X 0x4538840a34b3944161d765d7e3) wv td eb el)))))=AC:=by decide +kernel
abbrev q47:=G (H (F a8))
abbrev q49:=O (H (H (G a8)))
abbrev q3F:=F a8
abbrev q3K:=H a8
abbrev q3Q:=I a8
abbrev q3U:=G a8
abbrev q40:=O (G (I q3K))
abbrev q45:=F q3F
abbrev kH:=N q47
abbrev kT:=N (H (H q3F))
abbrev kX:=I q3F
abbrev kZ:=F (H q3U)
abbrev lT:=O (G q45)
abbrev lU:=N (F q45)
abbrev lX:=G q3Q
abbrev mF:=H q3Q
abbrev mG:=F q3Q
abbrev mH:=G q3K
abbrev mR:=F q3K
abbrev nJ:=I q3U
abbrev nK:=F q3U
abbrev nL:=I q3Q
abbrev nM:=H q3K
abbrev nN:=G q3F
abbrev nO:=O q47
abbrev oH:=G q3U
abbrev oJ:=N (I kX)
abbrev oP:=I q3K
abbrev pU:=O (F lX)
abbrev qD:=H q3U
abbrev qE:=H q3F
abbrev qK:=N (G q45)
abbrev qT:=N kZ
abbrev qW:=O (G kX)
lemma b3:(((((((((((V (X 0x20128218568770860b813894797) kk jp dr dq)&&(V (X 0x18020128408738d81f) ll jm dr dq))&&((V (X 0x18028260670878c88e) ky lg dr dq)&&(V (X 0x20628720b68c70d611392413697) ko ot ew ea)))&&((V (X 0x180601302206687388) ro 455 dv dq)&&(ew.all (fun a=>dr.contains a))))&&((ew.all (fun a=>dv.contains a))&&(V (X 0x20018128338630740968c60d70f) ko mb a4 a4)))&&(((((dr.all (fun a=>a==fp||fa.contains a))&&([fv,fu,fp].all (fun r=>(fp::[fv,fu]).contains r)))&&((dr.all (fun a=>a==fu||et.contains a))&&([fv,fu].all (fun r=>(fu::[fv]).contains r))))&&((dr.all (fun a=>a==fv||ew.contains a))&&([fv].all (fun r=>(fv::[]).contains r))))&&((V (X 0x1802422843ce6da) jz iu a4 a4)&&(V (X 0x1802012436066876c938d) zw mb a4 a4))))&&(((((V (X 0x60660830978a68c60e60f81071879a81b89c) mi iq a4 a4)&&(V (X 0x18078228c88e1de7e0) sk ix dv dq))&&((V (X 0x60030264634868c) s3 lg dv dq)&&(V (X 0x600181302646348) li 455 dv dq)))&&((V (X 0x38040230480c88e79021829a19c) lm iu a4 a4)&&(V (X 0x6001813027846463487ca68c810) rp s9 a4 a4)))&&((V (X 0x2001811c228438630734840a81e81f) oq kx dx dx)&&(fg.all (fun a=>dv.contains a)))))&&(((((V (X tu) rl lx dy ds)&&(ff.all (fun a=>dv.contains a)))&&((dv.all (fun a=>a==4032||ew.contains a))&&([4032,fl,fs].all (fun r=>(4032::[fl,fs]).contains r))))&&((dv.all (fun a=>a==fl||ff.contains a))&&([fl,fs].all (fun r=>(fl::[fs]).contains r))))&&((dv.all (fun a=>a==fs||fg.contains a))&&([fs].all (fun r=>(fs::[]).contains r)))))&&((((((((V (X 0x1812821c37878887c960d70e64f) ww zm dy ds)&&(V (X 0x6401c470669e09f222) kc ng dv dy))&&((V (X 0x30211e420) 86037 ix dv dq)&&(V (X 0x1801c234e7e0) pd ix dr dq)))&&((V (X 0x18028278c88e420) wx ix dr dq)&&(V (X 0x2002821c480c88e7d08987da35c) lk iu a4 a4)))&&(([fv,fr,fu,fp].all (fun r=>(fv::[fr,fu,fp]).contains r))&&(dr.all (fun a=>a==fr||eb.contains a))))&&((((([fr,fu,fp].all (fun r=>(fr::[fu,fp]).contains r))&&([fu,fp].all (fun r=>(fu::[fp]).contains r)))&&(([fp].all (fun r=>(fp::[]).contains r))&&(V (X 0x4864c750858a) sh gm ed dr)))&&((g4 sh 11 14 es)&&(es.all (fun a=>ed.contains a))))&&((g4 gk 11 14 (B 4023))&&((B 4023).all (fun a=>dv.contains a)))))&&(((((g4 sh 11 14 fc)&&(g4 td 10 14 el))&&((V (X 0x2012822431856877086c960b813894855797) oi ku dr dq)&&(V (X 0x1802423ce860) yd ix dr dq)))&&((V (X 0x20028224480c88e85089885a3dc) wr iu a4 a4)&&(V (X 0x48650854958a) 31632773120 mx ey ec)))&&((g4 31632773120 10 14 ey)&&(g4 sh 11 14 fh))))&&(((((fh.all (fun a=>ed.contains a))&&(g4 sh 11 14 ed))&&((g4 wv 10 14 eb)&&(g4 gk 11 14 ew)))&&((g4 gm 11 14 fa)&&(V (X 0x2c0201282746687708) tw 455 dr dq)))&&((V (X 0x2c02011c2146) 2470 455 dr dq)&&(g4 vq 11 14 ea)))))&&((((((((g4 mx 10 14 ec)&&(g4 gm 11 14 et))&&((g4 gm 11 14 dr)&&(V (X 0x34630738840a4cc48d50e5906587de) 25088061440 gh dt dv)))&&((V (X 0x403411c27c434630734878a38d8107de81f) ig ig dt dq)&&(V (X 0x3466487c91ca40c70e88f1d071881b65c) jg iq em ec)))&&((V (X 0x20628768c70d751512593) 886050048 ot ea ea)&&(V (X 0x2c02828cc88e5de5a0) vy ix dr dq)))&&(((((V (X 0x70868a64b8948167d741a39c35d4203a21e3) jg je ee ea)&&(V (X 0x38840a34b3944161d765d7e3) jg je ef ea))&&((V (X nv) jg iq eb ec)&&(V (X 0x6403417c2706407888) 19629416448 455 dt dq)))&&((V (X nv) jg iq a4 a4)&&(V (X 0xc23ce6da) sx iu a4 a4)))&&((V (X 0x34038140438608740a08c20d) 91542 ug a4 a4)&&(V (X 0x3c16c224440770864e) pc 124830 a4 a4))))&&(((((V (X ld) jw ir dt dq)&&(V (X 0x8808027c428c20e1d071865c) ju iu a4 a4))&&((dt.all (fun a=>a==4032||eb.contains a))&&([4032,ga,fl,fs].all (fun r=>(4032::[ga,fl,fs]).contains r))))&&((dt.all (fun a=>a==ga||ef.contains a))&&([ga,fl,fs].all (fun r=>(ga::[fl,fs]).contains r))))&&((dt.all (fun a=>a==fl||ee.contains a))&&(dt.all (fun a=>a==fs||em.contains a)))))&&(((((V (X 0x4034630738840a658) ia ia dt dv)&&(V (X va) ty km dt dt))&&((V (X 0x6066c764b3cd3d16122536d7) jt ot ee ea)&&(V (X 0x60060130470630740a65835c6de0df3e2) rk ng dt dy)))&&((V (X 0x30240334500810904b60e70f6511942951d7) zp nj dy ds)&&(V (X 0x8867c78498ca71875c8de2e2) rr ol eg eg)))&&((V (X 0x3c06c244674840c70e) ze lg dw dq)&&(V (X 0x10728940a70b00d18f31061105911b01c05d0df3211a2123) ir jw eb eg)))))&&((((((((V (X 0x2473cd553) js ot ea ea)&&(V (X 0x2c01811c2446307348) aa3 455 dr dq))&&((V (X vb) tm og er ea)&&(V (X yq) 460173339 ir es eb)))&&((ef.all (fun a=>ds.contains a))&&(V (X 0x70610740a65805935c6de0df3e2) 436314138 ww dt dy)))&&((V (X 0x403414c2346307488) 798723 455 dt dq)&&(V (X 0x346307058019) uj li dt dv)))&&((((([63,4032,ga,ft,fl].all (fun r=>(ga::[63,4032,ft,fl]).contains r))&&(dt.all (fun a=>a==ft||es.contains a)))&&(([63,4032,ft,fl].all (fun r=>(ft::[63,4032,fl]).contains r))&&(dt.all (fun a=>a==63||er.contains a))))&&(([63,4032,fl].all (fun r=>(63::[4032,fl]).contains r))&&([4032,fl].all (fun r=>(4032::[fl]).contains r))))&&(([fl].all (fun r=>(fl::[]).contains r))&&(V (X 0x18020124328408738d) 120669 lw a4 a4))))&&(((((V (X 0x6066c9) 151031817 wm a4 a4)&&(V (X 0x6401c24c37c47462c85c98ca68c2ce50f8107188da59b89c) ms tz a4 a4))&&((V (X 0x401020c47cc88e85035885a3dc) ti iu a4 a4)&&(V (X 0x3404023047cc88e7900587da35c) 20401172499 iu a4 a4)))&&((V (X 0x3407c33c684940c88f) 27917393920 wm a4 a4)&&(V (X 0x3401c33c6) 45760 wm a4 a4)))&&((V (X 0x2002c11c32845065c74c958a08c14d2cf59081e8df8e1) mt jr a4 a4)&&(V (X 0x3401c2386) ui 455 dt dq))))&&(((((V (X 0x4c750854958a) 32220241950 se dt dt)&&(V (X 0x1405cc50e590758) nn iu a4 a4))&&((V (X 0x2002c11c35065c74c968c74d64f) np mb a4 a4)&&(V (X 0x401cc20e290658) ib iu a4 a4)))&&((V (X 0x103289595) nt ku dq dq)&&(V (X 0x2002c11c32845065c74c958a08c14d2cf590) nt lw a4 a4)))&&((V (X 0x1415c750858a759) nn ib ed dr)&&(V (X 0x4c750858a) sy ib ed dr)))))=AC:=by decide +kernel
abbrev q4a:=G b3
abbrev q3H:=H (H b3)
abbrev q3L:=F b3
abbrev q3N:=O (H (G q4a))
abbrev q3O:=I b3
abbrev q3V:=N (F (G q4a))
abbrev kM:=H b3
abbrev kP:=F q4a
abbrev kQ:=I q3L
abbrev kY:=I q3O
abbrev lD:=I q4a
abbrev lQ:=H q4a
abbrev lY:=G q3O
abbrev mS:=G q3L
abbrev mT:=N (F kQ)
abbrev nB:=N (I q3H)
abbrev nP:=H q3O
abbrev nQ:=F q3O
abbrev nR:=F q3H
abbrev nS:=H q3L
abbrev nT:=F q3L
abbrev oK:=O (F lQ)
abbrev oL:=O (F kP)
abbrev oM:=O (G kP)
abbrev pB:=G kM
abbrev pC:=I kM
abbrev pD:=F kM
abbrev pL:=N (H q3H)
abbrev pR:=G q4a
abbrev pV:=O (G kQ)
abbrev qF:=G kY
abbrev qU:=N (I lD)
abbrev qV:=N (G lD)
abbrev qX:=O (H kP)
abbrev qY:=N (I kY)
abbrev qZ:=F lY
abbrev rB:=O (I kQ)
lemma b4:(((((((((((a4.all (fun a=>a==fl||dy.contains a))&&([63,4032,ft,fl].all (fun r=>(fl::[63,4032,ft]).contains r)))&&((a4.all (fun a=>a==ft||ed.contains a))&&([63,4032,ft].all (fun r=>(ft::[63,4032]).contains r))))&&((a4.all (fun a=>a==4032||dr.contains a))&&([63,4032].all (fun r=>(4032::[63]).contains r))))&&((a4.all (fun a=>a==63||dq.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&(((((V (X 0x2c02821c48cc88e7d04587da35c) mv iu a4 a4)&&(V (X 0x2c15c38c44c97ca18d48f7900115a1) kd ob er ea))&&((V (X 0x4403414042c67588de) 54526160000 ng dy dy)&&(V (X 0x4d110151) 54539062450 vu dy dy)))&&((V (X 0x1401020c48cc88e85045885a3dc) 60129771576 iu a4 a4)&&(V (X 0x2c11c32841855c74c958a48b18d48f5900118df8e17a3) kd ob eb ei)))&&((V (X 0x5c24c35842c81c914e04f5908da7db89c) 53700201650 vk dx dy)&&(V (X yq) 29451091995 wt es eb))))&&((((([63,4032,ft,fl,fs].all (fun r=>(ft::[63,4032,fl,fs]).contains r))&&([63,4032,fl,fs].all (fun r=>(fs::[63,4032,fl]).contains r)))&&(([63,4032,fl].all (fun r=>(4032::[63,fl]).contains r))&&([63,fl].all (fun r=>(fl::[63]).contains r))))&&((V (X 0x6401c268c20e6de260) 234881920 ix dt dq)&&(V (X 0x6403411c2606307608) li 455 dt dq)))&&((V (X 0x401c20460481cc04e) 455 lg dt dq)&&(V (X 0x404c20464884cc50e) yc lg dt dq))))&&(((((V (X 0x404c27c44cc50e8107de5a0) 23628087318 jn dt dq)&&(g4 yl 12 14 dv))&&((g4 jk 11 14 dz)&&(V (X 0x14014144630738840a5cc48d50e590758759) ss ia du dv)))&&((V (X 0x340381402646687708) 369188864 455 ds dq)&&(V (X 0x1812422843073c840a6196da) jz ib ds dr)))&&((V (X 0x6006416826c3) uc lx ds ds)&&(V (X 0x20628968c64d60e70f6d0) oe oe dy ds))))&&((((((((V (X 0x18178230428788840a89981a39c41f420362) oq ke dz dr)&&(V (X 0x8814027057c734864b813394697) 23991508992 jp dz dq))&&((V (X 0x88128270578718860b813194697) kk jp dz dq)&&(V (X tu) rl lx eh dv)))&&((V (X 0x6411c27c468780a71981a89c) ju ib eh dr)&&(V (X 0x60130278468738880a71941a89c) si ib eh dr)))&&((V (X 0x34630738840a6587de) gh gh dt dv)&&(V (X 0x88080278440c718) si iu a4 a4)))&&(((((V (X 0x600641682) os sg a4 a4)&&([4032,fl,fs,fv,fr,fu,fp].all (fun r=>(4032::[fl,fs,fv,fr,fu,fp]).contains r)))&&(([fl,fs,fv,fr,fu,fp].all (fun r=>(fl::[fs,fv,fr,fu,fp]).contains r))&&(a4.all (fun a=>a==fs||dx.contains a))))&&(([fs,fv,fr,fu,fp].all (fun r=>(fs::[fv,fr,fu,fp]).contains r))&&(a4.all (fun a=>a==fv||dv.contains a))))&&((a4.all (fun a=>a==fr||dt.contains a))&&(a4.all (fun a=>a==fu||eh.contains a)))))&&(((((a4.all (fun a=>a==fp||dz.contains a))&&(a4.all (fun a=>a==fw||dw.contains a)))&&(([4032,ga,fl,fs,fw].all (fun r=>(fw::[4032,ga,fl,fs]).contains r))&&([4032,ga,fl,fs].all (fun r=>(fs::[4032,ga,fl]).contains r))))&&(([4032,ga,fl].all (fun r=>(4032::[ga,fl]).contains r))&&(a4.all (fun a=>a==ga||ds.contains a))))&&(([ga,fl].all (fun r=>(ga::[fl]).contains r))&&(V (X 0x4865c750854958a44d7598df) tb ie a4 a4))))&&(((((V (X 0x38840a44b) lh je eo ea)&&(V (X 0x70868a74b8948168d7) je je ej ea))&&((V (X 0x2c67488c95ca5cc70e88f59075881b51c) je iq fb ec)&&(V (X 0x7464485c98ca68c50f81071881a59b89c) lh iq a4 a4)))&&((V (X 0x7007416838868c780928c2cd20f) jx mb a4 a4)&&(V (X 0x4404023048cc88e7902d829a19c) vx iu a4 a4)))&&((V (X aa2) im mf a4 a4)&&(V (X sq) la iv du dq)))))&&((((((((V (X tq) je iq a4 a4)&&(du.all (fun a=>a==fs||fb.contains a)))&&(([4032,ga,ft,fl,fs].all (fun r=>(fs::[4032,ga,ft,fl]).contains r))&&(du.all (fun a=>a==fl||ej.contains a))))&&(([4032,ga,ft,fl].all (fun r=>(fl::[4032,ga,ft]).contains r))&&(du.all (fun a=>a==4032||ea.contains a))))&&(([4032,ga,ft].all (fun r=>(4032::[ga,ft]).contains r))&&(du.all (fun a=>a==ft||el.contains a))))&&((((([ga,ft].all (fun r=>(ft::[ga]).contains r))&&(du.all (fun a=>a==ga||eo.contains a)))&&(([ga].all (fun r=>(ga::[]).contains r))&&(V (X 0x2c12821c48c78887ca1598da2dc) kh ib dx dr)))&&((V (X 0x4815825c47878888ca1998da2dc) od ib dx dr)&&(V (X 0x4815825c47878888ca0195da15c) mw ib dx dr)))&&((V (X 0x3805018042054465c78ca3527d641e) pn kd dz dx)&&(V (X 0x8812827058c72c874b813754697) jx jp dz dq))))&&(((((V (X um) mh iq es ec)&&(V (X um) mh iq a4 a4))&&((V (X 0x7402c15c38c46464c97ca68c20d50f810) pw lw a4 a4)&&(V (X 0x38034140444520651281e) pn kd dx dx)))&&((em.all (fun a=>dt.contains a))&&([4032,ga,ft,fl,fs,fp,fm].all (fun r=>(fs::[4032,ga,ft,fl,fp,fm]).contains r))))&&(([4032,ga,ft,fl,fp,fm].all (fun r=>(4032::[ga,ft,fl,fp,fm]).contains r))&&([ga,ft,fl,fp,fm].all (fun r=>(ga::[ft,fl,fp,fm]).contains r)))))&&((((([ft,fl,fp,fm].all (fun r=>(ft::[fl,fp,fm]).contains r))&&([fl,fp,fm].all (fun r=>(fl::[fp,fm]).contains r)))&&((V (X sq) la iv eh ds)&&(V (X 0x20080228c88e1de7e0) 23622321536 ix eh dq)))&&((V (X ts) la iv dy ds)&&(V (X 0x8814027058c744874b813394697) oc jp dz dq)))&&((V (X 0x18178230428788840a89981a39c) lm ib dz dr)&&(V (X 0x60018178230470628788840a7582d98da45c) 53435636800 kc dz dr)))))&&((((((((V (X aa2) im mf dz dz)&&(V (X nv) jg iq et ek))&&(([fr,fu,fp,fm].all (fun r=>(fr::[fu,fp,fm]).contains r))&&([fu,fp,fm].all (fun r=>(fu::[fp,fm]).contains r))))&&(([fp,fm].all (fun r=>(fp::[fm]).contains r))&&(dr.all (fun a=>a==fm||ea.contains a))))&&((V (X 0x88e7118da) oc oc ds dz)&&(V (X ts) la iv ds dq)))&&(((((V (X 0x3803414035064c758968c64d70f) 374956032 mb a4 a4)&&(V (X 0x7402c18c46467ca68c20d810) wi ug a4 a4))&&(([4032,ga,fl,fs,fr,fu,fp,fm].all (fun r=>(ga::[4032,fl,fs,fr,fu,fp,fm]).contains r))&&([4032,fl,fs,fr,fu,fp,fm].all (fun r=>(fs::[4032,fl,fr,fu,fp,fm]).contains r))))&&(([4032,fl,fr,fu,fp,fm].all (fun r=>(4032::[fl,fr,fu,fp,fm]).contains r))&&([fl,fr,fu,fp,fm].all (fun r=>(fl::[fr,fu,fp,fm]).contains r))))&&(([fr,fu,fp,fm].all (fun r=>(fu::[fr,fp,fm]).contains r))&&([fr,fp,fm].all (fun r=>(fr::[fp,fm]).contains r)))))&&(((((a4.all (fun a=>a==fm||du.contains a))&&(V (X 0x1404415c28c42c52c630748878a5cc38d50e8104918de81f5a0) mg jk du dq))&&((V (X ld) jw ir ej ee)&&(V (X s5) rt nd ds dr)))&&((V (X 0x1812422843073c840a6196da79f860) oo ke ds dr)&&(V (X 0x3c14023456c770864b8538947d7) 28353601536 jp ds dq)))&&((V (X 0x3c13023456c760864b2531946d7) jt jp ds dq)&&(V (X 0x3403021cc18e7de7e0) pd ix ds dq))))&&(((((V (X 0x3403c14026466c7708) oh 455 ds dq)&&(V (X s5) rt nd dx dx))&&((V (X 0x6c22433c56481c934b74e34f714295417) tv nj du ds)&&(V (X 0x60018130470628740a7582d945c6de25f3e2) vg ng du dy)))&&((V (X 0x6006416c3745) rj kt ea ea)&&(V (X 0x2c04418c430778a7d0) ry jm du dq)))&&((V (X 0x2c02822448cc88e85045885a3dc) vp iu a4 a4)&&(V (X 0x6006416c3745) rj kt a4 a4)))))=AC:=by decide +kernel
abbrev q3B:=I b4
abbrev q3D:=G (G b4)
abbrev q3I:=H b4
abbrev q3S:=F b4
abbrev q41:=I q3B
abbrev q42:=H q3B
abbrev kI:=G q3I
abbrev kN:=G b4
abbrev lR:=I q3I
abbrev lV:=N (H q3D)
abbrev lZ:=G q3S
abbrev mA:=H q3S
abbrev mI:=N (G q3D)
abbrev mJ:=F q41
abbrev mU:=G q42
abbrev nC:=N (F q3D)
abbrev nD:=O (H q41)
abbrev nE:=O (H q42)
abbrev nU:=G q3B
abbrev nV:=F q3B
abbrev nW:=H q3I
abbrev nX:=F q3I
abbrev nY:=I q3S
abbrev nZ:=F q3S
abbrev oN:=O (H kI)
abbrev pF:=I kN
abbrev pH:=F kN
abbrev pK:=H kN
abbrev pM:=O (I q41)
abbrev pY:=N (G mA)
abbrev pZ:=O (G lR)
abbrev qA:=O (F kI)
abbrev qB:=O (I kI)
abbrev qG:=N mJ
abbrev qL:=N (I q3D)
abbrev qM:=N (F q42)
abbrev rC:=N mU
abbrev rD:=H lZ
abbrev rE:=O (G kI)
lemma c9:((((((((((([ga,fl,fs].all (fun r=>(fs::[ga,fl]).contains r))&&(V (X tr) iv iv du dq))&&((V (X 0x4813021855c744850d) jb jb du dr)&&(V (X 0x1405c21464885cc50e0de560) 11796525 yi du dq)))&&((V (X 0x2002c11c32445065c74c954a08c14d2cf5d0) ku lw a4 a4)&&(du.all (fun a=>a==63||ev.contains a))))&&(([63,4032,ga,ft].all (fun r=>(63::[4032,ga,ft]).contains r))&&([4032,ga,ft].all (fun r=>(ga::[4032,ft]).contains r))))&&((((([4032,ft].all (fun r=>(4032::[ft]).contains r))&&([ft].all (fun r=>(ft::[]).contains r)))&&((V (X ow) ny ir ej ee)&&(V (X ow) ny ir el eb)))&&((V (X 0x400c23463073c840a6586da) rk kc ds dr)&&(V (X 0x3c13024033454070081093cb113194295417) lw ku ds dq)))&&((V (X 0x2002c12832445065c758954a68c74d70f6d0398459) 1022611200 ir dy ds)&&(V (X 0x18828964d60e70f6d075149459531a) jd pf ds dy))))&&(((((V (X 0x4402c15c37453464c964b48f6116d7) zk iv du dq)&&(V (X 0x7404415c2606307488) 562434048 455 du dq))&&((V (X 0x2c04415c230748829e41f5a0) 13048896 uo du dq)&&([4032,ga,ft,fl].all (fun r=>(4032::[ga,ft,fl]).contains r))))&&(([ga,ft,fl].all (fun r=>(ga::[ft,fl]).contains r))&&([ft,fl].all (fun r=>(ft::[fl]).contains r))))&&((V (X 0x1404418c414630778a0cc3cd8508de85f) 61203517497 jm du dq)&&(V (X 0x60060130470630740a75815945c69e09f3a2) 889409589 ng du dy))))&&(((((V (X 0x1415c750854958a44d8df) 64440483900 se du dt)&&(V (X 0x2c65cc50e5904917588de) tc mf a4 a4))&&((V (X 0x20628968c64d70f6d0751512595398) pf jd du du)&&(V (X 0x4805825c478c88e8d019829a2dc) od iu a4 a4)))&&(([4032,ft,fl,fs].all (fun r=>(4032::[ft,fl,fs]).contains r))&&([ft,fl,fs].all (fun r=>(ft::[fl,fs]).contains r))))&&((V (X 0x50e59049161d7a3) py oc dz dz)&&(fj.all (fun a=>dz.contains a)))))&&((((((((V (X 0x7128944162977588da45c2dd6de8603e2263) 61069299200 vs ek fj)&&(V (X 0x4c750858a) sy ib a4 a4))&&((ez.all (fun a=>dq.contains a))&&(V (X lf) mq gx ec ez)))&&((V (X lf) mq gx ep fc)&&(V (X lf) mq gx a4 a4)))&&((V (X ld) jw ir dw dr)&&(V (X 0x3c06c28432443466487c91ca40c70e88f1d071881b65c) 32715696000 tz a4 a4)))&&(((((V (X 0x6417c31c46c784984a70d88f8507598db2dc) rr pc dw dr)&&(V (X 0x7007416836c48868c780984a84c2cd20f810) 65431146240 lw a4 a4))&&((dw.all (fun a=>a==fs||ep.contains a))&&(dw.all (fun a=>a==4032||ec.contains a))))&&((dw.all (fun a=>a==ga||ek.contains a))&&(dw.all (fun a=>a==fl||eg.contains a))))&&((V (X yr) rh lx dw dw)&&(V (X 0x4864c7549) ly mb a4 a4))))&&(((((ey.all (fun a=>dw.contains a))&&(V (X 0x401c24c31462c85c91cc2ce50f4de5e0561) ku xr ec en))&&((dw.all (fun a=>a==63||ei.contains a))&&([ga,ft].all (fun r=>(ga::[ft]).contains r))))&&((dw.all (fun a=>a==ft||ey.contains a))&&(V (X 0x6006416826c3745) zj gk dw dw)))&&((V (X 0x88084278440c3ce59e5604a2) 26850201600 jn ey en)&&(V (X 0x1802c12844865c758a44d8df) 52626398272 jm dr dq))))&&(((((V (X 0x2c04418c430778a24c3cd85085f) 61203521088 jm du dq)&&(V (X 0x2c01812424463073c8) nx 455 dr dq))&&((V (X 0x60c910a14b) mr me ev ea)&&(V (X 0x4817841855c78ca7d6) kd kd dz dx)))&&((V (X yq) th jr a4 a4)&&([fv,fr,fw,fp,fm].all (fun r=>(fv::[fr,fw,fp,fm]).contains r))))&&(([fr,fw,fp,fm].all (fun r=>(fr::[fw,fp,fm]).contains r))&&(dq.all (fun a=>a==fw||ei.contains a))))))&&(((((((([fw,fp,fm].all (fun r=>(fw::[fp,fm]).contains r))&&(V (X 0x1802c12432844865c754958a44d8df) me jr a4 a4))&&((V (X 0x1414865c754958a44d8df) mr jr a4 a4)&&(V (X 0x2c11c32448c77c984a14d2cf8d0) wg yn a4 a4)))&&((V (X 0x3404c37c43c64c754984a48f790) sp lw a4 a4)&&([63,4032,ga,ft,fs].all (fun r=>(63::[4032,ga,ft,fs]).contains r))))&&(([4032,ga,ft,fs].all (fun r=>(4032::[ga,ft,fs]).contains r))&&([ga,ft,fs].all (fun r=>(ga::[ft,fs]).contains r))))&&((((([ft,fs].all (fun r=>(ft::[fs]).contains r))&&(V (X 0x6006416826c34864c7508549) 255651840 lx dw dw))&&((V (X 0x6006416826c3) uc lx dw dw)&&(V (X 0x7006016836c488678780984a58c48d50f550) wo lw a4 a4)))&&((V (X 0x7006016836c488678780984a84c88d20f810) oi lw a4 a4)&&(V (X 0x2002c12832445065c758954a68c74d70f6d0) uv lw a4 a4)))&&((V (X 0x2002c12445065c754a68c74d6d0) 749734656 ug a4 a4)&&(V (X 0x6411c37c46c784a60d18f79071985b89c) ol pc dw dr))))&&(((((V (X s4) nm gk eh dv)&&(g4 nm 11 14 eh))&&((V (X va) 33814343680 ie a4 a4)&&(V (X 0x6407c21c470688869e) ke kx eh dx)))&&((V (X 0x4034630738840a658) 385970199 kc a4 a4)&&([63,fv,fr,fu,fp].all (fun r=>(63::[fv,fr,fu,fp]).contains r))))&&((V (X 0x4402c15c38c43464c97ca48f790856) fx fx du dq)&&(V (X 0x8807c278440c34e59e4e04a2) 20406153216 jn es en))))&&(((((V (X 0x8807c278440c34e29e1e01a2) nh jn eb en)&&(V (X 0x403417c434630778a0cc3cd8507de85f) 28991139867 jm dt dq))&&((V (X 0x1802c11c32844865c74c958a44d44f8df8e1) rx jr a4 a4)&&(V (X 0x4813027844864c73487ca59f420) sj kx dz dx)))&&((V (X 0x4402c15c38c43464c97ca48f790) wl lw a4 a4)&&(V (X 0x1802c12432844865c754958a44d) 15179328 lw a4 a4)))&&((V (X 0x1802c11c32844865c74c958a44d44f) ou lw a4 a4)&&([63,ga,fs,fv,fr,fw,fp,fm].all (fun r=>(fs::[63,ga,fv,fr,fw,fp,fm]).contains r))))))&&(((((((([63,ga,fv,fr,fw,fp,fm].all (fun r=>(ga::[63,fv,fr,fw,fp,fm]).contains r))&&([63,fv,fr,fw,fp,fm].all (fun r=>(63::[fv,fr,fw,fp,fm]).contains r)))&&(([fv,fr,fw,fp,fm].all (fun r=>(fp::[fv,fr,fw,fm]).contains r))&&([fv,fr,fw,fm].all (fun r=>(fv::[fr,fw,fm]).contains r))))&&(([fr,fw,fm].all (fun r=>(fr::[fw,fm]).contains r))&&(dr.all (fun a=>a==fw||ec.contains a))))&&(([fw].all (fun r=>(fw::[]).contains r))&&(V (X va) ty km ed dr)))&&(((((V (X ow) ny ir ed dr)&&(V (X 0x6006826c3745) nz jv a4 a4))&&((V (X 0x4805015c25844865c714858a38d44e) 14110773 s9 a4 a4)&&(V (X 0x2002c12845065c758a08c14d590) 13634868 ug a4 a4)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(V (X 0x1414865c750858a44d759) ss ia ed dr)))&&(([ga,ft,fl,fm].all (fun r=>(fm::[ga,ft,fl]).contains r))&&(V (X 0x1414865c754958a44d759) zd ir dq dq))))&&(((((V (X 0x48650854958a) pb iq a4 a4)&&(V (X 0x38030240344520628968c60e70f751512595) oz jv a4 a4))&&((V (X 0x2002c11c32445065c74c954a68c74d64f6d0) pa lw a4 a4)&&(V (X 0x60060130470630740a75815945c6de0df3e2) 956534841 ng du dy)))&&((V (X 0x7014025846c73c854a61931a49c) 426086400 ib dw dr)&&(V (X 0x7014026c73c80ca61931a01c) sx ib dw dr)))&&((V (X 0x4401415c38c43c65c754984a44d48f790) 44034330665 lw a4 a4)&&(V (X 0x2c11c32441855c74c954a48b18d48f5d00118d37d5856797) 46182173419 15445690 dx ed))))&&(((((V (X vb) tm og dz dx)&&([63,4032,ft,fl,fv,fr,fw,fp,fm].all (fun r=>(4032::[63,ft,fl,fv,fr,fw,fp,fm]).contains r)))&&(([63,ft,fl,fv,fr,fw,fp,fm].all (fun r=>(63::[ft,fl,fv,fr,fw,fp,fm]).contains r))&&([ft,fl,fv,fr,fw,fp,fm].all (fun r=>(fp::[ft,fl,fv,fr,fw,fm]).contains r))))&&(([ft,fl,fv,fr,fw,fm].all (fun r=>(ft::[fl,fv,fr,fw,fm]).contains r))&&([fl,fv,fr,fw,fm].all (fun r=>(fl::[fv,fr,fw,fm]).contains r))))&&(([63,4032,ga,ft,fl,fv,fr,fu,fw,fm].all (fun r=>(fv::[63,4032,ga,ft,fl,fr,fu,fw,fm]).contains r))&&([63,4032,ga,ft,fl,fr,fu,fw,fm].all (fun r=>(fu::[63,4032,ga,ft,fl,fr,fw,fm]).contains r))))))=AC:=by decide +kernel
abbrev q3P:=I c9
abbrev q3W:=G c9
abbrev q3Y:=H c9
abbrev q3Z:=F c9
abbrev lL:=I q3P
abbrev mB:=H q3W
abbrev mC:=H q3P
abbrev mD:=G q3Y
abbrev mK:=G q3Z
abbrev mV:=G q3W
abbrev mW:=I q3W
abbrev mX:=I q3Y
abbrev oA:=F q3W
abbrev oB:=F q3P
abbrev oC:=H q3Y
abbrev oD:=F q3Y
abbrev oE:=I q3Z
abbrev oF:=H q3Z
abbrev oG:=F q3Z
abbrev oI:=G q3P
abbrev rF:=N (H lL)
abbrev rG:=O (I lL)
lemma K2:(((([63,4032,ga,ft,fl,fr,fw,fm].all (fun r=>(fm::[63,4032,ga,ft,fl,fr,fw]).contains r))&&(([63,4032,ga,ft,fl,fr,fw].all (fun r=>(fw::[63,4032,ga,ft,fl,fr]).contains r))&&([63,4032,ga,ft,fl,fr].all (fun r=>(fr::[63,4032,ga,ft,fl]).contains r))))&&(([63,4032,ga,ft,fl].all (fun r=>(63::[4032,ga,ft,fl]).contains r))&&(V (X 0x3805018042054465c78ca48d7907d6) 59070447040 rv a4 a4)))&&((V (X 0x48048130278450630738880a5cc14d44e8d0) 39738298405 s9 a4 a4)&&(V (X 0x1414865c750858a44d7598df) 57811619893 gm a4 a4)))=AC:=by decide +kernel
lemma j8:((((((((d6 jn xo yh pl 0 0 7 Zv)&&(d6 ib 301990146 sv kq 0 0 6 Zw))&&((d6 ix 16385 yj 255 0 0 4 Zx)&&(d6 kx xp 7516193940 gw iw 0x8e3861 8 Xz)))&&((d6 ig xn yf gf jc 0x218a2 10 Ya)&&(d6 ke 17481859330 6509560980 gw iw 0x8e3861 8 Yb)))&&((d6 vk 268484864 201393692 pg 32 32 7 Yd)&&(d6 mb 41027 4744 kq 0 0 5 Ye)))&&(((((d6 ug 8259 70800 kq 0 0 4 Yf)&&(d6 yn 40962 67224 pl 0 0 3 Yg))&&((d6 lw 41027 71320 gw jc 0x22860 6 Yh)&&(d6 jr xm xu ip gu 0x238e28a2 10 Yi)))&&((d6 wp 17465131329 14160041500 gl 32 32 11 Yj)&&(d6 455 323 132 255 0 0 4 Yk)))&&((d6 lg 16705 4100 255 0 0 4 Yl)&&(d6 jp 1050914 8913028 kq 32 33 6 Ym))))&&(((((d6 nr 51666944 67637248 pl 0 0 7 Yn)&&(d6 ud 1048834 524420 511 0 0 4 Yo))&&((d6 tx 588671296 76025984 ns ik 0x9628a3965965 10 Yp)&&(d6 zm 57602 652 kq 0 0 5 Yq)))&&((d6 mm 1313123 8913028 pg jc sr 7 Ys)&&(d6 195567 190819 4748 ta gu 0x24921860 9 Yt)))&&((d6 nj 1231136 10486284 gw 32 33 7 Yv)&&(d6 kt 174179 4744 pg 32 32 6 Jq))))&&(((((d6 ua 318808128 zz kf jc 0x238a1 8 Ju)&&(d6 yg 24896 7516196992 kq 0 0 5 Jv))&&((d6 ol 17498636352 11945379456 gw 32 33 7 Jw)&&(d6 oj xf xt gf gr 0x259248a1861 10 Jx)))&&((d6 zf 857106787 80286868 fy 32 32 12 Jz)&&(d6 wm 32833 4616 511 0 0 3 Ka)))&&((d6 jm 17179877443 3221296272 gw jc 0x238a2 7 Kb)&&(d6 iu 285229057 67178516 kq 0 0 5 Kc))))=AC:=by decide +kernel
abbrev oR:=G j8
abbrev oS:=I j8
abbrev oT:=H j8
abbrev oW:=F j8
lemma j9:((((((((d6 ig xn yf gf lz 0x238e4924924924921 9 Kd)&&(d6 nq 555106304 75501568 pl 32 34 7 Kh))&&((d6 s7 1458176 8392704 255 0 0 4 Kk)&&(d6 py 17466392576 5440012288 kq 32 34 7 Kl)))&&((d6 mt xj 40815297684 ip jc 0x228a2 10 Km)&&(d6 uo 323 7516192900 kq 32 32 5 Kq)))&&((d6 153957 149857 4100 16383 32 32 5 Kr)&&(d6 jv ue 10490380 ip iw 0x9228a0 9 Kt)))&&(((((d6 ku 1050914 ux gw 32 32 7 Kv)&&(d6 sf 17179869442 15032387228 0x7ffffff 32 33 6 Kw))&&((d6 wn xp 16106129052 ta 32 33 8 Kx)&&(d6 vn xj 49407329948 L7 iw 0x8e3862 10 Ky)))&&((d6 sg 24899 4228 pl 0 0 5 Kz)&&(d6 nj 1231136 10486284 gw 32 32 5 La)))&&((d6 jv ue 10490380 ip gy 0x228e18628a28a2 8 Lb)&&(d6 11448363 434211 11014152 gw 2080 2145 6 Lc))))&&(((((d6 vm 17181370723 50481141404 ph gr 0x28a259628a5 13 Lg)&&(d6 kc zu sv gw jc sr 7 Lh))&&((d6 s9 24899 70804 kf 2080 2144 6 Li)&&(d6 pm 18018732288 40869299328 kf iw 0x8e38e1 8 Ll)))&&((d6 td 17986226464 38734398484 jj gu 0x25961862 10 Lo)&&(d6 ot 403520 8917120 kq 0 0 6 Lq)))&&((d6 nd xg ye gi gr 0x238e49218a0 9 Ma)&&(d6 ng xh 3221226640 gw 32 33 7 Mb))))&&(((((d6 mx xi xq gf gr 0x24924962862 10 Mg)&&(d6 vh 838863138 sv gw jc 0x238e3 8 Mh))&&((d6 vr 18018732322 40869299348 gi gy 0x259659658a3861 10 Mi)&&(d6 vq 18018887970 40869364884 gj 32 32 11 Mj)))&&((d6 je 17986226432 38734398464 kf jc 0x23861 8 Ml)&&(d6 124830 57602 67228 gw 32 32 5 Mp)))&&((d6 zg 855796067 uw kg 32 32 10 Ms)&&(d6 jw xd we gi jc 0x24921 9 Mw))))=AC:=by decide +kernel
abbrev oX:=G j9
abbrev oY:=I j9
abbrev oZ:=H j9
abbrev pA:=F j9
lemma k4:((((((((d6 yz 855812195 rm gl 32 32 10 Mx)&&(d6 2730 2082 648 511 0 0 3 Mz))&&((d6 kt 174179 4744 pg 2080 2274 7 Na)&&(d6 og uu wd gj 32 32 10 Nc)))&&((d6 tz 285262145 201397788 gf gv 0x9218a28a0 8 Nj)&&(d6 jr xm xu ip gy 0x249249218628a2 8 Nk)))&&((d6 se 17179926786 15032452764 ip jc 0x228a3 8 Nl)&&(d6 ob xk wf gf 2080 2210 8 Nr)))&&(((((d6 vu 18018871296 36520395904 jj 32 32 8 Nt)&&(d6 ob xk wf gf 32 34 8 Nv))&&((d6 oa so wc kg 32 32 9 Nw)&&(d6 wt xh 11945379480 gf 32 34 8 Nz)))&&((d6 jn xo yh pl 32 32 5 Oc)&&(d6 yl lu 15275676 tp 32 32 12 Oe)))&&((d6 oe 318824768 201397888 jj jc 0x208a4 9 Of)&&(d6 mx xi xq gf ks 0x8e3924924921861 9 Oi))))&&(((((d6 mf xe wj gf jc sr 8 Oy)&&(d6 kd so 37594072208 gf iw 0x8a28a2 9 Pa))&&((d6 mf xe wj gf gu yw 9 Pl)&&(d6 jz 285245504 134288896 kq 0 0 7 Pm)))&&((d6 oj xf xt gf gu 0x249228a0 9 Pw)&&(d6 nd xg ye gi 32 32 9 Py)))&&((d6 vf 855812160 zz 0x3fffffffffffff iw 0x921861 9 Qa)&&(d6 yi 16705 yj 65535 32 32 5 Qe))))&&(((((d6 pf 840100096 216598144 fo 2080 2080 10 Qm)&&(d6 vs 18003263488 39808139264 kf 32 33 8 Qw))&&((d6 jw xd we gi 32 32 9 Qx)&&(d6 pc 302030850 134284952 gw 32 34 6 Rd)))&&((d6 xr 49473 13958648332 gw 0 0 7 Rj)&&(d6 12323823 1313123 ux jj 32 32 8 Rk)))&&((d6 12250030 1239330 ux gf 32 32 8 Rl)&&(d6 me 17180297280 44038166016 ip gu 0x22924861 9 Rs))))=AC:=by decide +kernel
abbrev pE:=G k4
abbrev pG:=I k4
abbrev pI:=H k4
abbrev pJ:=F k4
lemma D0:(((((d6 oa so wc kg 32 32 10 Ru)&&(d6 vo 18003265856 48534390272 gj gr 0x248a28a3821 9 Sb))&&((d6 kc zu sv gw 32 32 6 Sh)&&((d6 rv 17180272739 37594141840 gj gv 0x9628e38e0 9 Sp)&&(d6 lr ue 14751260 fo gu yu 9 Ta))))&&((d6 lr ue 14751260 fo gu yu 9 Tb)&&(d6 15445690 174114 15271576 ip 32 34 6 Tn)))&&((d6 og uu wd gj gv 0x9628a28a2 9 To)&&((d6 oy zi 80282772 gj 32 32 9 Ty)&&(d6 oy zi 80282772 gj 32 32 9 Tz))))=AC:=by decide +kernel
lemma b7:(((((((l7 jk xl wh fo)&&((l7 lx 57667 4748 gw)&&(l7 iv uu ym gf)))&&(l7 gk lu lc gl))&&((l7 jb 1468771 8917124 ns)&&(l7 ic rc pu fo)))&&((((l7 gz re pv fz)&&((l7 ia zr uw gf)&&(l7 gm kz lv fo)))&&((l7 iq zv zy kf)&&(l7 jl tk ut jj)))&&((l7 gh lq ml gi)&&(l7 gp lp lj fo))))&&((((l7 ir ub rm gi)&&((l7 km zq zx fo)&&(l7 gg kl kp fz)))&&(l7 gx ri su gi))&&((l7 il rb pt ii)&&(l7 c6 jo jy fq))))&&((((l7 ie rd rf gj)&&((l7 gb ji jf fo)&&(l7 im tj tg gf)))&&((l7 jd vi vl fo)&&(l7 iy sn sd fo)))&&((l7 fx ja iz fy)&&(l7 gn ma md gc))))=AC:=by decide +kernel
abbrev q48:=F (F b7)
abbrev q3A:=N (I (F b7))
abbrev q3G:=O (I (H b7))
abbrev q3J:=I b7
abbrev q3X:=H (G b7)
abbrev kJ:=N q48
abbrev kK:=H b7
abbrev kL:=F q3J
abbrev kO:=O (I q3J)
abbrev kU:=G b7
abbrev kW:=F b7
abbrev lS:=O q48
abbrev mY:=O (F kU)
abbrev mZ:=N (F kK)
abbrev nA:=N kL
abbrev nF:=O kL
abbrev oO:=H kW
abbrev oQ:=H q3J
abbrev pQ:=G q3J
abbrev pT:=I kU
abbrev pW:=H kK
abbrev pX:=O (I kW)
abbrev qC:=O (F kK)
abbrev qH:=G kW
abbrev qJ:=N (I q3J)
abbrev qP:=N (F kU)
abbrev rA:=G kK
abbrev rH:=N (I kK)
abbrev rI:=O oO
lemma f3:((((((((((b6 jk gv 0x8a28a28a2 11 Yc)&&(b6 lx iw 0x8a3861 8 Yr))&&(b6 iv gu yw 9 Yu))&&(b6 gk gy 0x269a68e4921863 11 Yw))&&((((b6 gk gr 0x259a39218a2 11 Yx)&&(b6 gk gv 0x9a38e18a3 11 Yy))&&(b6 gk 32 32 11 Yz))&&(b6 lx ik 0x8e38e38e3861 8 Jp)))&&((((b6 jb kv aa5 9 Jr)&&(b6 gk kr St 11 Js))&&(b6 gk kv aa4 11 Jt))&&(b6 ic 32 32 11 Jy)))&&((((b6 jk ik 0x8a29a4925960 10 Ke)&&(b6 jk gv 0x9a4925960 10 Kf))&&(b6 gz yy yx 12 Kg))&&(b6 jb iw 0x8e28a2 10 Ki)))&&(((((((b6 gz 32 33 12 Kj)&&(b6 gz 32 33 12 Kn))&&(b6 gz 32 33 12 Ko))&&(b6 gz 32 33 12 Kp))&&((((b6 gz gq ul 12 Ks)&&(b6 gk yp yo 11 Ku))&&(b6 iv iw 0x8618e3 8 Ld))&&(b6 gk gr 0x249258618a0 10 Le)))&&((((b6 lx 2080 2145 7 Lf)&&(b6 ia kv aa6 9 Lj))&&(b6 gm iw 0x8628e3 11 Lk))&&(b6 gm iw 0x8628a3 11 Lm)))&&((((b6 iq jc 0x238a1 8 Ln)&&(b6 gm 32 32 11 Lp))&&(b6 jl gv 0x922924862 9 Lr))&&(b6 jl gv 0x823924862 9 Ls))))&&(((((((b6 jl gu 0x23924822 9 Lt)&&(b6 jl gu 0x23924862 9 Lu))&&(b6 iq iw 0x861861 7 Lv))&&(b6 gh gy s6 9 Lw))&&((((b6 gh gy s6 9 Lx)&&(b6 gh lz 0x248a28a3924924921 9 Ly))&&(b6 gh ik 0x8a3924924921 9 Lz))&&(b6 ia ks 0x8e4924924924921 9 Mc)))&&((((b6 gm gy 0x268669a4861861 11 Md)&&(b6 gh lz 0x239249249249248a2 9 Me))&&(b6 gm kr aa0 11 Mf))&&(b6 gp 32 33 10 Mk)))&&((((b6 gp 32 33 10 Mm)&&(b6 gp 32 33 10 Mn))&&(b6 gp 32 33 10 Mo))&&(b6 ir iw 0x8a38a3 8 Mq))))&&(((((((b6 gp gv 0x9218a4965 10 Mr)&&(b6 km 32 32 10 Mt))&&(b6 ir iw 0x921862 9 Mu))&&(b6 gg 32 33 11 Mv))&&((((b6 gg 32 32 11 My)&&(b6 iv gu 0x259218a2 9 Nb))&&(b6 gg 32 32 11 Nd))&&(b6 gg 32 33 11 Nf)))&&((((b6 gg 32 33 11 Ng)&&(b6 ir 2080 2083 8 Nh))&&(b6 gg gv 0x8a39a69a5 11 Ni))&&(b6 gx gv 0x8638228a2 8 Nm)))&&((((b6 gx gv 0x8e38618a2 8 Nn)&&(b6 gx gu 0x218628a1 8 No))&&(b6 gx gu 0x23862862 8 Np))&&(b6 gx iw 0x8628a2 8 Nq))))=AC:=by decide +kernel
abbrev lA:=G f3
abbrev lC:=I f3
abbrev lE:=H f3
abbrev lF:=F f3
lemma f4:((((((((((b6 il 32 33 10 Ns)&&(b6 il 32 33 10 Nu))&&(b6 il 32 32 10 Nx))&&(b6 il 32 34 10 Ny))&&((((b6 il 32 33 10 Oa)&&(b6 il 32 36 10 Ob))&&(b6 c6 gq uk 14 Od))&&(b6 ie 32 32 10 Og)))&&((((b6 ie 32 32 10 Oh)&&(b6 gh jc sr 9 Oj))&&(b6 gh jc sr 9 Ok))&&(b6 gh 32 32 9 Ol)))&&((((b6 gh 32 32 9 Om)&&(b6 gh ik 0x8a38e38e3861 9 On))&&(b6 ie 2080 2080 10 Oo))&&(b6 ie 2080 2145 10 Op)))&&(((((((b6 ie 32 33 10 Oq)&&(b6 ie 32 32 10 Os))&&(b6 gb 32 33 10 Ot))&&(b6 gb 32 33 10 Ou))&&((((b6 gb 32 33 10 Ov)&&(b6 gb 32 33 10 Ow))&&(b6 gb 32 33 10 Ox))&&(b6 gb gr 0x22965861862 10 Oz)))&&((((b6 gb iw 0x8a28e0 10 Pb)&&(b6 gb 32 33 10 Pc))&&(b6 gb 32 33 10 Pd))&&(b6 gb 32 33 10 Pe)))&&((((b6 gb 32 33 10 Pf)&&(b6 gb gy 0x209239249618a2 10 Pg))&&(b6 gb ik 0x9239249618a2 10 Ph))&&(b6 gb gu 0x239628a0 10 Pi))))&&(((((((b6 gb 32 32 10 Pj)&&(b6 im 32 32 9 Pk))&&(b6 iq 32 32 8 Pn))&&(b6 im 32 32 9 Po))&&((((b6 im 32 32 9 Pp)&&(b6 im gu 0x239248a2 9 Pq))&&(b6 gb 32 32 10 Pr))&&(b6 gb 32 32 10 Ps)))&&((((b6 gb gu 0x218a3924 10 Pt)&&(b6 gb kr aa1 10 Pu))&&(b6 ic 32 32 10 Pv))&&(b6 ic 2080 2080 10 Px)))&&((((b6 ic 32 32 10 Pz)&&(b6 ic 32 32 10 Qb))&&(b6 ic gv 0x8e49628a2 10 Qc))&&(b6 jb iw 0x8e38e3 8 Qd))))&&(((((((b6 gk gy 0x258e3924961861 10 Qf)&&(b6 gk 32 32 10 Qg))&&(b6 gk 32 32 10 Qh))&&(b6 gk ik 0x8e4925961861 10 Qi))&&((((b6 jd 32 32 10 Qj)&&(b6 jd 32 32 10 Qk))&&(b6 ir gv 0x9648618a2 9 Ql))&&(b6 jd 32 32 10 Qn)))&&((((b6 jd gr 0x239249618a2 10 Qo)&&(b6 iy 32 33 10 Qp))&&(b6 iy 32 33 10 Qq))&&(b6 iy 32 33 10 Qr)))&&((((b6 iy 32 33 10 Qs)&&(b6 iy gv 0x8e4965861 10 Qt))&&(b6 c6 jq vd 14 Qu))&&(b6 gp 32 32 10 Qv))))=AC:=by decide +kernel
abbrev lG:=G f4
abbrev lH:=I f4
abbrev lI:=H f4
abbrev lJ:=F f4
lemma f5:((((((((((b6 gp 32 32 10 Qy)&&(b6 gx jc 0x218e3 9 Qz))&&(b6 gp 32 32 10 Ra))&&(b6 gx jc 0x228a2 9 Rb))&&((((b6 gp 32 32 10 Rc)&&(b6 ir gu 0x218628a3 8 Re))&&(b6 gp gy 0x23963924961861 10 Rf))&&(b6 iv 2080 2210 8 Rg)))&&((((b6 gk gr 0x228e4921862 10 Rh)&&(b6 gk 32 33 10 Ri))&&(b6 gk gv 0x925861862 10 Rm))&&(b6 gk gu 0x239258a2 10 Rn)))&&((((b6 fx 32 35 11 Ro)&&(b6 fx 32 35 11 Rp))&&(b6 fx 32 33 11 Rq))&&(b6 fx 32 35 11 Rr)))&&(((((((b6 fx 32 33 11 Rt)&&(b6 fx 32 32 11 Rv))&&(b6 fx 32 35 11 Rw))&&(b6 fx 32 32 11 Rx))&&((((b6 fx 32 33 11 Ry)&&(b6 fx gr 0x229a38e5962 11 Rz))&&(b6 fx gr 0x249e59a28a2 11 Sa))&&(b6 c6 it xv 14 Sc)))&&((((b6 gm 2080 2081 10 Sd)&&(b6 gm 2080 2145 10 Se))&&(b6 gm 2080 2080 10 Sf))&&(b6 gm 2080 2080 10 Sg)))&&((((b6 ia ks 0x8e18618a28a28a2 8 Si)&&(b6 gm ik 0x824924924860 10 Sj))&&(b6 gm gr 0x24924924860 10 Sk))&&(b6 fx 32 33 11 Sl))))&&(((((((b6 fx 32 35 11 Sm)&&(b6 fx 32 33 11 Sn))&&(b6 fx 32 35 11 So))&&(b6 fx ks 0x9219259659a28a3 11 Sq))&&((((b6 fx ik 0x8659658628a2 11 Sr)&&(b6 fx 2080 2210 11 Ss))&&(b6 fx 32 33 11 Su))&&(b6 fx 32 33 11 Sv)))&&((((b6 fx uz uy 11 Sw)&&(b6 gn 2080 2210 12 Sx))&&(b6 km gr 0x24925862860 10 Sy))&&(b6 km gr 0x249258628a0 10 Sz)))&&((((b6 gn gr 0x229a28e3961 12 Tc)&&(b6 gn 2080 2210 12 Td))&&(b6 gn ik 0x8e59e78e3862 12 Te))&&(b6 gn gr 0x259e78e3862 12 Tf))))&&(((((((b6 gn gv 0x9628e3921 12 Tg)&&(b6 gn mo xz 12 Th))&&(b6 gg 2080 2146 10 Ti))&&(b6 gg jc 0x238e3 10 Tj))&&((((b6 gg 32 32 10 Tk)&&(b6 gg 32 34 10 Tl))&&(b6 gg 32 33 10 Tm))&&(b6 gg 32 32 10 Tp)))&&((((b6 gg gv 0x8638e4924 10 Tq)&&(b6 gg gu yv 10 Tr))&&(b6 gg gu yv 10 Ts))&&(b6 gn it xw 12 Tt)))&&((((b6 gn jq ve 12 Tu)&&(b6 gn it xx 12 Tv))&&(b6 gn jq vc 12 Tw))&&(b6 gn mo xy 12 Tx))))=AC:=by decide +kernel
abbrev lK:=G f5
abbrev lM:=I f5
abbrev lN:=H f5
abbrev lO:=F f5
lemma iA:(b6 c6 ij ox 14 Ua)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a6 jn xo yh pl 0 0 7 [] Zv en)&&(a6 ib 301990146 sv kq 0 0 6 [] Zw dr))&&(a6 ix 16385 yj 255 0 0 4 [] Zx dq))&&(a6 ig xn yf gf jc 0x218a2 10 [] Ya em))&&((((a6 ke 17481859330 6509560980 gw iw 0x8e3861 8 [] Yb dr)&&(a6 jk xl wh fo gv 0x8a28a28a2 11 [] Yc dz))&&(a6 vk 268484864 201393692 pg 32 32 7 [] Yd dy))&&(a6 mb 41027 4744 kq 0 0 5 [] Ye a4)))&&((((a6 ug 8259 70800 kq 0 0 4 [] Yf a4)&&(a6 yn 40962 67224 pl 0 0 3 [] Yg a4))&&(a6 lw 41027 71320 gw jc 0x22860 6 [] Yh a4))&&(a6 wp 17465131329 14160041500 gl 32 32 11 [] Yj ep)))&&((((a6 455 323 132 255 0 0 4 [] Yk dq)&&(a6 lg 16705 4100 255 0 0 4 [] Yl dq))&&(a6 jp 1050914 8913028 kq 32 33 6 [] Ym dq))&&(a6 nr 51666944 67637248 pl 0 0 7 [] Yn fh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma z3:(((((a6 ud 1048834 524420 511 0 0 4 [] Yo dq)&&((a6 zm 57602 652 kq 0 0 5 [] Yq ds)&&(a6 mm 1313123 8913028 pg jc sr 7 [] Ys dq)))&&((a6 iv uu ym gf gu yw 9 [] Yu ds)&&((a6 gk lu lc gl gr 0x259a39218a2 11 [fm] Yx ek)&&(a6 gk lu lc gl gv 0x9a38e18a3 11 [fw,fm] Yy fd))))&&((a6 gk lu lc gl 32 32 11 [fu,fw,fm] Yz ef)&&((a6 lx 57667 4748 gw ik 0x8e38e38e3861 8 [] Jp dv)&&(a6 kt 174179 4744 pg 32 32 6 [] Jq a4))))&&((a6 gk lu lc gl kr St 11 [fr,fu,fw,fm] Js fe)&&((a6 ua 318808128 zz kf jc 0x238a1 8 [] Ju eg)&&(a6 yg 24896 7516196992 kq 0 0 5 [] Jv en))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a6 ol 17498636352 11945379456 gw 32 33 7 [] Jw eg)&&(a6 ic rc pu fo 32 32 11 [] Jy eg))&&(a6 zf 857106787 80286868 fy 32 32 12 [] Jz dy))&&(a6 wm 32833 4616 511 0 0 3 [] Ka a4))&&((((a6 jm 17179877443 3221296272 gw jc 0x238a2 7 [] Kb dq)&&(a6 iu 285229057 67178516 kq 0 0 5 [] Kc a4))&&(a6 jk xl wh fo gv 0x9a4925960 10 [fm] Kf dq))&&(a6 nq 555106304 75501568 pl 32 34 7 [] Kh eo)))&&((((a6 jb 1468771 8917124 ns iw 0x8e28a2 10 [] Ki eu)&&(a6 gz re pv fz 32 33 12 [fm] Kj eu))&&(a6 s7 1458176 8392704 255 0 0 4 [] Kk dv))&&(a6 py 17466392576 5440012288 kq 32 34 7 [] Kl fc)))&&((((a6 mt xj 40815297684 ip jc 0x228a2 10 [] Km ex)&&(a6 gz re pv fz 32 33 12 [fv,fm] Kn ex))&&(a6 gz re pv fz 32 33 12 [fv,fu,fm] Ko er))&&(a6 gz re pv fz 32 33 12 [fv,fr,fu,fm] Kp ez)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u9:(((((a6 uo 323 7516192900 kq 32 32 5 [] Kq dq)&&((a6 153957 149857 4100 16383 32 32 5 [] Kr dq)&&(a6 jv ue 10490380 ip iw 0x9228a0 9 [] Kt dv)))&&((((a6 ku 1050914 ux gw 32 32 7 [] Kv dq)&&(a6 sf 17179869442 15032387228 0x7ffffff 32 33 6 [] Kw dq))&&(a6 wn xp 16106129052 ta 32 33 8 [] Kx ei))&&(a6 sg 24899 4228 pl 0 0 5 [] Kz a4)))&&((((a6 nj 1231136 10486284 gw 32 32 5 [] La a4)&&(a6 11448363 434211 11014152 gw 2080 2145 6 [] Lc dq))&&(a6 iv uu ym gf iw 0x8618e3 8 [] Ld dq))&&(a6 gk lu lc gl gr 0x249258618a0 10 [] Le dq)))&&((((a6 lx 57667 4748 gw 2080 2145 7 [] Lf dw)&&(a6 kc zu sv gw jc sr 7 [] Lh dr))&&(a6 s9 24899 70804 kf 2080 2144 6 [] Li a4))&&(a6 gm kz lv fo iw 0x8628e3 11 [] Lk fa)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v7:(((((a6 pm 18018732288 40869299328 kf iw 0x8e38e1 8 [] Ll ea)&&((a6 gm kz lv fo iw 0x8628a3 11 [fp] Lm et)&&(a6 iq zv zy kf jc 0x238a1 8 [] Ln ec)))&&((((a6 td 17986226464 38734398484 jj gu 0x25961862 10 [] Lo el)&&(a6 gm kz lv fo 32 32 11 [fu,fp] Lp eb))&&(a6 ot 403520 8917120 kq 0 0 6 [] Lq ea))&&(a6 jl tk ut jj gv 0x922924862 9 [] Lr ew)))&&((a6 jl tk ut jj gv 0x823924862 9 [fv] Ls et)&&((a6 jl tk ut jj gu 0x23924822 9 [fv,fu] Lt fa)&&(a6 iq zv zy kf iw 0x861861 7 [] Lv a4))))&&((((a6 gh lq ml gi gy s6 9 [] Lw fg)&&(a6 gh lq ml gi gy s6 9 [fs] Lx ff))&&(a6 gh lq ml gi lz 0x248a28a3924924921 9 [fl,fs] Ly ew))&&(a6 nd xg ye gi gr 0x238e49218a0 9 [] Ma dr)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((a6 ng xh 3221226640 gw 32 33 7 [] Mb dy)&&(a6 vh 838863138 sv gw jc 0x238e3 8 [] Mh ea))&&(a6 vq 18018887970 40869364884 gj 32 32 11 [] Mj ea))&&(a6 gp lp lj fo 32 33 10 [] Mk em))&&((((a6 je 17986226432 38734398464 kf jc 0x23861 8 [] Ml ea)&&(a6 gp lp lj fo 32 33 10 [fs] Mm ee))&&(a6 gp lp lj fo 32 33 10 [fl,fs] Mn ef))&&(a6 gp lp lj fo 32 33 10 [ga,fl,fs] Mo eb)))&&((((a6 124830 57602 67228 gw 32 32 5 [] Mp a4)&&(a6 zg 855796067 uw kg 32 32 10 [] Ms dt))&&(a6 km zq zx fo 32 32 10 [] Mt dt))&&(a6 gg kl kp fz 32 33 11 [] Mv ee)))&&((((a6 yz 855812195 rm gl 32 32 10 [] Mx eb)&&(a6 gg kl kp fz 32 32 11 [fl] My eb))&&(a6 2730 2082 648 511 0 0 3 [] Mz ea))&&(a6 kt 174179 4744 pg 2080 2274 7 [] Na ea)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((((a6 og uu wd gj 32 32 10 [] Nc ea)&&(a6 gg kl kp fz 32 32 11 [4032,fl] Nd er))&&(a6 gg kl kp fz 32 33 11 [63,4032,fl] Nf es))&&(a6 gg kl kp fz 32 33 11 [63,4032,ft,fl] Ng ef))&&((((a6 ir ub rm gi 2080 2083 8 [] Nh dt)&&(a6 tz 285262145 201397788 gf gv 0x9218a28a0 8 [] Nj a4))&&(a6 se 17179926786 15032452764 ip jc 0x228a3 8 [] Nl dt))&&(a6 gx ri su gi gv 0x8638228a2 8 [] Nm dq)))&&((((a6 gx ri su gi gv 0x8e38618a2 8 [63] Nn dr)&&(a6 gx ri su gi gu 0x218628a1 8 [63,4032] No ed))&&(a6 gx ri su gi gu 0x23862862 8 [63,4032,ft] Np dy))&&(a6 gx ri su gi iw 0x8628a2 8 [63,4032,ft,fl] Nq a4)))&&((((a6 ob xk wf gf 2080 2210 8 [] Nr ea)&&(a6 il rb pt ii 32 33 10 [] Ns er))&&(a6 vu 18018871296 36520395904 jj 32 32 8 [] Nt dy))&&(a6 il rb pt ii 32 33 10 [63] Nu ee)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((a6 ob xk wf gf 32 34 8 [] Nv ei)&&(a6 oa so wc kg 32 32 9 [] Nw eb))&&(a6 il rb pt ii 32 32 10 [63,fl] Nx eb))&&(a6 il rb pt ii 32 34 10 [63,4032,fl] Ny em))&&((((a6 wt xh 11945379480 gf 32 34 8 [] Nz eb)&&(a6 il rb pt ii 32 33 10 [63,4032,fl,fs] Oa es))&&(a6 il rb pt ii 32 36 10 [63,4032,ft,fl,fs] Ob dt))&&(a6 jn xo yh pl 32 32 5 [] Oc dq)))&&((((a6 yl lu 15275676 tp 32 32 12 [] Oe dv)&&(a6 oe 318824768 201397888 jj jc 0x208a4 9 [] Of ds))&&(a6 ie rd rf gj 32 32 10 [] Og dy))&&(a6 ie rd rf gj 32 32 10 [fl] Oh ds)))&&((((a6 gh lq ml gi jc sr 9 [] Oj dz)&&(a6 gh lq ml gi jc sr 9 [] Ok eh))&&(a6 gh lq ml gi 32 32 9 [] Ol dx))&&(a6 gh lq ml gi 32 32 9 [] Om dy)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((a6 ie rd rf gj 2080 2080 10 [ga,fl] Oo dr)&&(a6 ie rd rf gj 2080 2145 10 [4032,ga,fl] Op dx))&&(a6 ie rd rf gj 32 33 10 [4032,ga,fl,fs] Oq dw))&&(a6 ie rd rf gj 32 32 10 [4032,ga,fl,fs,fw] Os a4))&&((((a6 gb ji jf fo 32 33 10 [] Ot eo)&&(a6 gb ji jf fo 32 33 10 [ga] Ou el))&&(a6 gb ji jf fo 32 33 10 [ga,ft] Ov ea))&&(a6 gb ji jf fo 32 33 10 [4032,ga,ft] Ow ej)))&&((((a6 gb ji jf fo 32 33 10 [4032,ga,ft,fl] Ox fb)&&(a6 mf xe wj gf jc sr 8 [] Oy a4))&&(a6 kd so 37594072208 gf iw 0x8a28a2 9 [] Pa dx))&&(a6 gb ji jf fo iw 0x8a28e0 10 [fm] Pb dz)))&&((((a6 gb ji jf fo 32 33 10 [fp,fm] Pc ee)&&(a6 gb ji jf fo 32 33 10 [fl,fp,fm] Pd es))&&(a6 gb ji jf fo 32 33 10 [ft,fl,fp,fm] Pe ef))&&(a6 gb ji jf fo 32 33 10 [ga,ft,fl,fp,fm] Pf eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((a6 gb ji jf fo gy 0x209239249618a2 10 [4032,ga,ft,fl,fp,fm] Pg em)&&(a6 gb ji jf fo gu 0x239628a0 10 [fr,fp,fm] Pi eh))&&(a6 gb ji jf fo 32 32 10 [fr,fu,fp,fm] Pj dy))&&(a6 im tj tg gf 32 32 9 [] Pk ea))&&((((a6 mf xe wj gf gu yw 9 [] Pl dz)&&(a6 jz 285245504 134288896 kq 0 0 7 [] Pm ek))&&(a6 iq zv zy kf 32 32 8 [] Pn ek))&&(a6 im tj tg gf 32 32 9 [fp,fm] Po et)))&&((((a6 im tj tg gf 32 32 9 [fu,fp,fm] Pp eb)&&(a6 gb ji jf fo 32 32 10 [fl,fr,fu,fp,fm] Pr dr))&&(a6 gb ji jf fo 32 32 10 [4032,fl,fr,fu,fp,fm] Ps dx))&&(a6 ic rc pu fo 32 32 10 [] Pv ej)))&&((((a6 oj xf xt gf gu 0x249228a0 9 [] Pw ds)&&(a6 ic rc pu fo 2080 2080 10 [] Px ds))&&(a6 nd xg ye gi 32 32 9 [] Py dx))&&(a6 ic rc pu fo 32 32 10 [ga,fl] Pz fb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a6 ic rc pu fo 32 32 10 [ga,fl,fs] Qb ea)&&(a6 jb 1468771 8917124 ns iw 0x8e38e3 8 [] Qd dr))&&(a6 yi 16705 yj 65535 32 32 5 [] Qe dq))&&(a6 gk lu lc gl 32 32 10 [ft] Qg ea))&&((((a6 gk lu lc gl 32 32 10 [4032,ft] Qh eo)&&(a6 jd vi vl fo 32 32 10 [] Qj ej))&&(a6 jd vi vl fo 32 32 10 [fl] Qk el))&&(a6 ir ub rm gi gv 0x9648618a2 9 [] Ql ds)))&&((((a6 pf 840100096 216598144 fo 2080 2080 10 [] Qm dy)&&(a6 jd vi vl fo 32 32 10 [ga,ft,fl] Qn ea))&&(a6 iy sn sd fo 32 33 10 [] Qp fb))&&(a6 iy sn sd fo 32 33 10 [fs] Qq ej)))&&((((a6 iy sn sd fo 32 33 10 [fl,fs] Qr el)&&(a6 iy sn sd fo 32 33 10 [ft,fl,fs] Qs ea))&&(a6 gp lp lj fo 32 32 10 [] Qv eg))&&(a6 vs 18003263488 39808139264 kf 32 33 8 [] Qw fj)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a6 jw xd we gi 32 32 9 [] Qx ek)&&(a6 gp lp lj fo 32 32 10 [fl] Qy ek))&&(a6 gp lp lj fo 32 32 10 [ga,fl] Ra ec))&&(a6 gp lp lj fo 32 32 10 [4032,ga,fl] Rc ep))&&((((a6 pc 302030850 134284952 gw 32 34 6 [] Rd dr)&&(a6 ir ub rm gi gu 0x218628a3 8 [] Re dr))&&(a6 iv uu ym gf 2080 2210 8 [] Rg ey))&&(a6 gk lu lc gl 32 33 10 [ft] Ri ek)))&&((((a6 xr 49473 13958648332 gw 0 0 7 [] Rj en)&&(a6 12323823 1313123 ux jj 32 32 8 [] Rk ec))&&(a6 12250030 1239330 ux gf 32 32 8 [] Rl ec))&&(a6 gk lu lc gl gv 0x925861862 10 [ga,ft] Rm ec)))&&((((a6 fx ja iz fy 32 35 11 [] Ro ep)&&(a6 fx ja iz fy 32 35 11 [fs] Rp ey))&&(a6 fx ja iz fy 32 33 11 [ft,fs] Rq ek))&&(a6 fx ja iz fy 32 35 11 [ga,ft,fs] Rr ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a6 me 17180297280 44038166016 ip gu 0x22924861 9 [] Rs ea)&&(a6 fx ja iz fy 32 33 11 [] Rt ev))&&(a6 oa so wc kg 32 32 10 [] Ru dz))&&(a6 fx ja iz fy 32 32 11 [fm] Rv ez))&&((((a6 fx ja iz fy 32 35 11 [fp,fm] Rw ei)&&(a6 fx ja iz fy 32 32 11 [fw,fp,fm] Rx er))&&(a6 fx ja iz fy 32 33 11 [fr,fw,fp,fm] Ry eu))&&(a6 gm kz lv fo 2080 2081 10 [] Sd dz)))&&((((a6 gm kz lv fo 2080 2145 10 [fp] Se eh)&&(a6 gm kz lv fo 2080 2080 10 [fu,fp] Sf dt))&&(a6 gm kz lv fo 2080 2080 10 [fr,fu,fp] Sg dv))&&(a6 kc zu sv gw 32 32 6 [] Sh a4)))&&((((a6 gm kz lv fo ik 0x824924924860 10 [fv,fr,fu,fp] Sj dq)&&(a6 gm kz lv fo gr 0x24924924860 10 [63,fv,fr,fu,fp] Sk a4))&&(a6 fx ja iz fy 32 33 11 [] Sl em))&&(a6 fx ja iz fy 32 35 11 [fs] Sm es)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a6 fx ja iz fy 32 33 11 [ft,fs] Sn ef)&&(a6 fx ja iz fy 32 35 11 [ga,ft,fs] So eb))&&(a6 rv 17180272739 37594141840 gj gv 0x9628e38e0 9 [] Sp a4))&&(a6 fx ja iz fy ik 0x8659658628a2 11 [fr,fw,fm] Sr dv))&&((((a6 fx ja iz fy 2080 2210 11 [fv,fr,fw,fm] Ss dz)&&(a6 fx ja iz fy 32 33 11 [63,fv,fr,fw,fp,fm] Su ds))&&(a6 fx ja iz fy 32 33 11 [63,ga,fv,fr,fw,fp,fm] Sv dx))&&(a6 gn ma md gc 2080 2210 12 [] Sx dy)))&&((((a6 km zq zx fo gr 0x24925862860 10 [] Sy ec)&&(a6 km zq zx fo gr 0x249258628a0 10 [fw] Sz dr))&&(a6 lr ue 14751260 fo gu yu 9 [] Ta dr))&&(a6 lr ue 14751260 fo gu yu 9 [4032] Tb a4)))&&((((a6 gn ma md gc gr 0x229a28e3961 12 [fl] Tc ed)&&(a6 gn ma md gc 2080 2210 12 [ft,fl] Td ds))&&(a6 gn ma md gc ik 0x8e59e78e3862 12 [ga,ft,fl] Te ea))&&(a6 gn ma md gc gr 0x259e78e3862 12 [ga,ft,fl,fm] Tf dr)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a6 gn ma md gc gv 0x9628e3921 12 [4032,ga,ft,fl] Tg dq)&&(a6 gn ma md gc mo xz 12 [63,4032,ga,ft,fl] Th dt))&&(a6 gg kl kp fz 2080 2146 10 [] Ti du))&&(a6 gg kl kp fz jc 0x238e3 10 [fm] Tj dw))&&((((a6 gg kl kp fz 32 32 10 [fr,fw,fm] Tk dv)&&(a6 gg kl kp fz 32 34 10 [fv,fr,fw,fm] Tl dy))&&(a6 gg kl kp fz 32 33 10 [fl,fv,fr,fw,fm] Tm ed))&&(a6 15445690 174114 15271576 ip 32 34 6 [] Tn ed)))&&((((a6 gg kl kp fz 32 32 10 [ft,fl,fv,fr,fw,fm] Tp dz)&&(a6 gg kl kp fz gv 0x8638e4924 10 [ft,fl,fv,fr,fw,fp,fm] Tq dq))&&(a6 gg kl kp fz gu yv 10 [63,ft,fl,fv,fr,fw,fp,fm] Tr dr))&&(a6 gg kl kp fz gu yv 10 [63,4032,ft,fl,fv,fr,fw,fp,fm] Ts a4)))&&((((a6 gn ma md gc it xw 12 [63,4032,ga,ft,fl,fr] Tt dw)&&(a6 gn ma md gc jq ve 12 [63,4032,ga,ft,fl,fr,fw] Tu du))&&(a6 gn ma md gc it xx 12 [63,4032,ga,ft,fl,fr,fw,fm] Tv eh))&&(a6 gn ma md gc jq vc 12 [63,4032,ga,ft,fl,fr,fu,fw,fm] Tw dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ub:((a6 oy zi 80282772 gj 32 32 9 [] Ty ds)&&(a6 oy zi 80282772 gj 32 32 9 [ga] Tz a4))=AC:=by decide +kernel
lemma s0:U jn en 7:=d5 (N (G oR)) a5 (G (G r7))
lemma s1:U my ec 7:=Y (N (G nG)) s0
lemma i7:U nh em 7:=Y (O (G nG)) s1
lemma o4:U ib dr 6:=d5 (O (G oR)) a5 (I (G r7))
lemma Gv:U jh dx 6:=Y (N (H nG)) o4
lemma m9:U ix dq 4:=d5 (N (I oR)) a5 (H (G r7))
set_option maxHeartbeats 0 in
lemma q3t:a6 kx xp 7516193940 gw iw 0x8e3861 8 [] Xz dx=AC:=by decide +kernel
lemma F0:U kx dx 8:=d5 (O (I oR)) (E (Y (O (I nG)) o4) (E Gv (E (Y (O (H nG)) m9) (E (Y (N (F nG)) m9) a5)))) q3t
lemma Za:U wq dx 8:=Y (O (F nG)) F0
lemma Zb:U ig em 10:=d5 (N (H oR)) (E i7 (E (Y (N (I nG)) s1) (E (a7 pS (Y (N (G lW)) Za)) a5))) (F (G r7))
lemma Bg:U ju dr 6:=Y (O (I lW)) o4
lemma O8:U ln dr 4:=Y (N (H lW)) m9
lemma Gn:U uq dr 4:=Y (O (H lW)) m9
lemma H2:U ke dr 8:=d5 (O (H oR)) (E Bg (E o4 (E O8 (E Gn a5)))) (G (I r7))
lemma Bh:U ll dz 8:=Y (N (I mL)) F0
lemma Zc:U jm dz 8:=Y (O (I mL)) F0
lemma Bi:U jk dz 11:=d5 (b8 (G kU) (G (G lA))) (E (Y (N (F lW)) H2) (E (Y (O (F lW)) H2) (E (Y (N (G mL)) H2) (E (Y (O (G mL)) F0) (E Bh (E Zc a5)))))) (I (I r7))
lemma U9:U mg dx 11:=Y (N (H mL)) Bi
lemma Zd:U mz ep 7:=Y (N (H mM)) s0
lemma Ze:U vk dy 7:=d5 (N (F oR)) (E (Y (O (H mM)) o4) a5) (H (I r7))
lemma p8:d0 mb 5:=n8 (O (F oR)) a5 (F (I r7))
lemma F1:d0 ug 4:=n8 (N (G oS)) a5 (G (H r7))
lemma Bj:d0 yn 3:=n8 (O (G oS)) a5 (I (H r7))
lemma q1:d0 lw 6:=n8 (N (I oS)) (E p8 (E F1 (E Bj a5))) (H (H r7))
lemma V0:d0 rg 6:=d9 (Y (O (F mM)) (c0 q1))
set_option maxHeartbeats 0 in
lemma q3u:a6 jr xm xu ip gu 0x238e28a2 10 [] Yi ep=AC:=by decide +kernel
lemma h9:U 455 dq 4:=d5 (O (H oS)) a5 (G (F r7))
lemma Zf:U 51130368 dt 4:=Y (N (F mN)) h9
lemma Zg:U rn dt 4:=Y (O (F mN)) h9
lemma Bk:U uf dt 4:=Y (N (G nH)) h9
lemma m8:U lg dq 4:=d5 (N (F oS)) a5 (I (F r7))
lemma Zh:U F2 dt 4:=Y (O (G nH)) m8
lemma O9:U 2470 dq 4:=Y (N (I nH)) h9
lemma m4:U jp dq 6:=d5 (O (F oS)) (E O9 a5) (H (F r7))
lemma Zi:U np dy 6:=Y (O (I nH)) m4
lemma Zj:U nr fh 7:=d5 (N (G oT)) a5 (F (F r7))
lemma Bl:U nq ej 7:=Y (N (H nH)) Zj
lemma V1:U ud dq 4:=d5 (O (G oT)) a5 (N (G z3))
lemma Zk:U L4 dy 4:=Y (O (F nH)) V1
set_option maxHeartbeats 0 in
lemma q3v:a6 tx 588671296 76025984 ns ik 0x9628a3965965 10 [] Yp ee=AC:=by decide +kernel
lemma Go:U tx ee 10:=d5 (N (I oT)) (E (a7 qN Zf) (E (a7 qN Zg) (E (a7 qN Bk) (E (a7 qN Zh) (E (a7 qO Zi) (E (Y (O (H nH)) Bl) (E (Y (N (F nH)) Bl) (E (a7 qO Zk) a5)))))))) q3v
lemma Zl:U mb ds 6:=Y (O (H pN)) m4
lemma Zm:U px ds 4:=Y (N (F pN)) h9
lemma V2:U zm ds 5:=d5 (O (I oT)) a5 (N (O (G z3)))
set_option maxHeartbeats 0 in
lemma q3w:a6 lx 57667 4748 gw iw 0x8a3861 8 [] Yr ds=AC:=by decide +kernel
lemma F3:U lx ds 8:=d5 (b8 (N pT) (I (G lA))) (E (Y (N (H pN)) m4) (E Zl (E Zm (E V2 a5)))) q3w
lemma Bm:U ya dq 4:=Y (O (F pN)) h9
lemma P0:U mm dq 7:=d5 (N (H oT)) (E m4 (E Bm (E h9 a5))) (O (O (G z3)))
lemma Gp:U kt ds 7:=Y (O (G nI)) P0
lemma Gq:U nx ds 4:=Y (N (I nI)) h9
set_option maxHeartbeats 0 in
lemma q3x:a6 195567 190819 4748 ta gu 0x24921860 9 [] Yt ds=AC:=by decide +kernel
lemma Zn:U 195567 ds 9:=d5 (O (H oT)) (E F3 (E (Y (N (G nI)) P0) (E Gp (E Gq (E (Y (O (I nI)) h9) a5))))) q3x
lemma V3:U js ds 6:=Y (N (H nI)) m4
lemma Zo:U nl ds 6:=Y (O (H nI)) m4
lemma Gr:U ot ds 6:=Y (N (F nI)) m4
lemma Gs:U ly ds 6:=Y (O (F nI)) m4
lemma x0:U iv ds 9:=d5 (b8 (O pT) (H (G lA))) (E V3 (E Zo (E Gr (E Gs (E Gp a5))))) (N (I z3))
set_option maxHeartbeats 0 in
lemma q3y:a6 nj 1231136 10486284 gw 32 33 7 [] Yv ds=AC:=by decide +kernel
lemma P1:U nj ds 7:=d5 (N (F oT)) (E (Y (N (G q3C)) V2) a5) q3y
lemma Gt:U s7 du 4:=Y (O (G q3C)) m8
lemma Bn:U s8 du 4:=Y (N (I q3C)) h9
set_option maxHeartbeats 0 in
lemma q3z:a6 gk lu lc gl gy 0x269a68e4921863 11 [] Yw eo=AC:=by decide +kernel
lemma Zp:U ni ds 8:=Y (O (H q3C)) F3
lemma Bo:U nx dw 4:=Y (N (F q3C)) m8
lemma Gu:U rh ds 8:=Y (N (I q43)) F3
lemma Zq:U jb ef 10:=Y (O (H q43)) Go
lemma Zr:U te dv 6:=Y (N (F q43)) m4
lemma Zs:U mb dv 6:=Y (O (F q43)) m4
lemma Zt:U vv dv 4:=Y (N (G oU)) m8
lemma Zu:U uh dv 4:=Y (O (G oU)) m8
lemma H3:U px dv 4:=Y (N (I oU)) m8
lemma Uc:U yk dv 4:=Y (O (I oU)) m8
lemma Z9:U lg dv 4:=Y (N (H oU)) h9
lemma Ek:U uj dv 4:=Y (O (H oU)) h9
lemma Aa:U lx dv 8:=d5 (b8 (N pT) (F (I lA))) (E Zr (E Zs (E Zt (E Zu (E H3 (E Uc (E Z9 (E Ek a5)))))))) (N (O (H z3)))
lemma Ud:U ni dv 8:=Y (N (F oU)) Aa
lemma Ue:U 45760 dv 4:=Y (O (F oU)) V1
lemma S7:U tn dq 4:=Y (N (H oV)) h9
lemma El:U yk dq 4:=Y (O (H oV)) h9
lemma Uf:U ui dq 4:=Y (N (F oV)) m8
lemma r6:d0 kt 6:=n8 (O (F oT)) (E p8 a5) (O (O (H z3)))
lemma G5:d0 rq 6:=d9 (Y (O (F oV)) (c0 r6))
set_option maxHeartbeats 0 in
lemma iB:a6 jb 1468771 8917124 ns kv aa5 9 [] Jr dq=AC:=by decide +kernel
lemma S8:U jb dq 9:=d5 (b8 qP (G (H lA))) (E m4 (E P0 (E Bm (E (Y (N (G oV)) m8) (E (Y (O (G oV)) h9) (E (Y (N (I oV)) m8) (E (Y (O (I oV)) m8) (E S7 (E El (E Uf (E O9 (E h9 (E (a3 4094 G5) a5))))))))))))) iB
lemma Ug:U jb ds 9:=Y (N (G pO)) S8
lemma Uh:U 2928640 dv 4:=Y (O (G pO)) V1
set_option maxHeartbeats 0 in
lemma iC:a6 gk lu lc gl kv aa4 11 [fv,fr,fu,fw,fm] Jt ds=AC:=by decide +kernel
lemma N5:U gk ds 11:=k7 (c8 fm (O (H mO)) (c4 (b8 q3X (F (G lA))) (E (Y (O (I pN)) Bl) (E (a7 kS Zn) (E (a7 kS x0) (E (a7 kS V3) (E (a7 kS Zo) (E (a7 kS P1) (E (a7 qI Gt) (E (a7 qI Bn) (E (a7 kS Gq) a5))))))))) q3z) (c7 q44 (c8 fw (O (I mO)) (c4 (b8 q3X (G (I lA))) (E (a7 kV Zp) (E (a7 kV F3) (E (a7 kV x0) (E (a7 kV V3) (E (a7 kV P1) (E (a7 (N (G q43)) Bo) (E (a7 kV V2) a5))))))) (N (O (I z3)))) (c7 qQ (c8 fu (O (G mO)) (c4 (b8 q3X (I (I lA))) (E (Y (O (G q43)) Bl) (E (a7 mE Gu) (E (a7 mE Zn) (E (a7 mE P1) (E (a7 mE (Y (O (I q43)) P0)) (E (a7 mE Zm) a5)))))) (O (O (I z3)))) (c7 (N (I mO)) (c8 fr (O (F pO)) (c4 (b8 q3X (H (I lA))) (E Zq a5) (N (H z3))) (c7 (N (G mO)) (c8 fv (O (H pO)) (c4 (b8 q3X (I (H lA))) (E (a7 mP Gu) (E (a7 mP F3) (E (a7 pP Ud) (E (a7 mP x0) (E (a7 mP V3) (E (a7 mP Gr) (E (a7 mP Gs) (E (a7 mP Zl) (E (a7 pP H3) (E (a7 pP Z9) (E (a7 pP Ek) (E (a7 pP Ue) (E (a7 mP Ug) (E (a7 pP Uh) a5)))))))))))))) (N (F z3))) (c7 (N (F pO)) (c4 (b8 q3X (H (H lA))) (E Zp (E Gu (E F3 (E x0 (E Ug (E V3 (E Gr (E Gs (E P1 (E Gp (E (Y (N (H pO)) h9) (E Gq (E V2 a5))))))))))))) iC)))))))))))
lemma S9:U nm dy 11:=Y (O (F mO)) N5
lemma Ab:U jz dw 6:=Y (N (F mQ)) o4
lemma y8:d0 jt 5:=d9 (Y (O (F mQ)) (c0 p8))
lemma Ac:U oh dy 4:=Y (N (G lP)) h9
lemma Em:U ua eg 8:=d5 (N (G oW)) (E (a7 qR Ab) (E (a3 3567 y8) (E (a7 qS Ac) a5))) (N (O (F z3)))
lemma En:U oo dw 8:=Y (N (H lP)) F0
lemma Ui:U wu eg 5:=Y (O (H lP)) (d5 (O (G oW)) a5 (O (O (F z3))))
lemma Uj:U ol eg 7:=d5 (N (I oW)) (E Ui a5) (G (G r8))
set_option maxHeartbeats 0 in
lemma iD:a6 oj xf xt gf gr 0x259248a1861 10 [] Jx eg=AC:=by decide +kernel
lemma Uk:U ra dq 4:=Y (N (I nJ)) m9
lemma Ul:U wy dq 4:=Y (O (I nJ)) m9
lemma I9:d0 wm 3:=n8 (O (H oW)) a5 (F (G r8))
lemma Um:d0 wz 3:=d9 (Y (N (H nJ)) (c0 I9))
lemma y9:U jm dq 7:=d5 (N (F oW)) (E Uk (E Ul (E (a3 4094 Um) a5))) (G (I r8))
lemma Eo:U ur dq 4:=Y (O (H nJ)) m9
lemma l6:d0 iu 5:=n8 (O (F oW)) a5 (I (I r8))
lemma T0:d0 mj 5:=d9 (Y (O (F nJ)) (c0 l6))
set_option maxHeartbeats 0 in
lemma iE:a6 ig xn yf gf lz 0x238e4924924924921 9 [] Kd dq=AC:=by decide +kernel
lemma J0:U ig dq 9:=d5 (N (G oX)) (E y9 (E Uk (E Ul (E Eo (E m9 (E El (E Uf (E m8 (E h9 (E (a3 4094 (d9 (Y (N (F nJ)) (c0 l6)))) (E (a3 4094 T0) a5))))))))))) iE
lemma G6:d0 kh 5:=d9 (Y (N (G qD)) (c0 l6))
lemma Ad:d0 sc 5:=d9 (Y (O (G qD)) (c0 l6))
lemma Ae:d0 rz 3:=d9 (Y (N (I qD)) (c0 I9))
lemma Af:U mu du 7:=Y (O (I qD)) y9
lemma Un:U po du 7:=Y (N (H qD)) y9
set_option maxHeartbeats 0 in
lemma iF:a6 jk xl wh fo ik 0x8a29a4925960 10 [] Ke ev=AC:=by decide +kernel
lemma Ep:U jk dq 10:=k7 (c8 fm (O kZ) (c4 (b8 (G kU) (G (F lA))) (E (a7 q49 J0) (E (a7 q49 S7) (E (a7 q49 O9) (E (a3 2046 G6) (E (a3 2046 Ad) (E (a3 2046 Ae) (E (a7 qT Af) (E (a7 qT Un) a5)))))))) iF) (c7 q44 (c4 (b8 (G kU) (I (F lA))) (E J0 (E S7 (E O9 (E (a3 4094 G6) (E (a3 4094 Ad) (E (a3 4094 Ae) a5)))))) (H (I r8)))))
lemma Eq:U tf dq 7:=Y (N (G nK)) y9
lemma Uo:U vz dq 4:=Y (O (G nK)) m9
lemma Up:U wk dq 4:=Y (N (I nK)) m9
lemma Uq:U vt dq 9:=Y (N (H nK)) J0
set_option maxHeartbeats 0 in
lemma iG:a6 gz re pv fz yy yx 12 [] Kg ev=AC:=by decide +kernel
lemma Ur:U nq eo 7:=d5 (O (G oX)) (E (a7 qI Gt) a5) (F (I r8))
lemma Er:U mz ei 7:=Y (O (I lX)) s0
lemma Ag:d0 mw 5:=d9 (Y (N (G mF)) (c0 l6))
lemma w8:d0 jh 5:=d9 (Y (O (G mF)) (c0 l6))
lemma Us:U uo dq 5:=d5 (O (H oX)) (E h9 a5) (N (G u9))
set_option maxHeartbeats 0 in
lemma iH:a6 gz re pv fz gq ul 12 [fv,fr,fu,fp,fm] Ks dq=AC:=by decide +kernel
lemma Ah:U gz dq 12:=k7 (c8 fm (O kZ) (c4 (b8 pQ (H (F lA))) (E (a7 q49 S8) (E (a7 q49 Ep) (E (a7 q49 m4) (E (a7 qT Af) (E (a7 q49 Eq) (E (a7 q49 Uo) (E (a7 q49 Bm) (E (a7 q49 S7) (E (a7 q49 O9) (E (a3 2046 G5) (E (a3 2046 Ae) (E (a7 q49 Up) (E (a7 qT (Y (O (I nK)) h9)) (E (a7 q49 Uq) (E (a7 qT Bn) a5))))))))))))))) iG) (c7 q44 (c8 fv (N (G mG)) (c4 (b8 pQ (G (G lC))) (E (d5 (b8 qP (F (F lA))) (E (Y (O (H nK)) Ur) (E (Y (O (G lX)) (Y (N (G lX)) (Y (O (F nK)) (Y (N (F nK)) Ur)))) (E (a7 (N (I lX)) P0) (E (a3 4030 G5) a5)))) (G (H r8))) a5) (I (H r8))) (c7 (O (G mG)) (c8 fu (N (F mF)) (c4 (b8 pQ (I (G lC))) (E (d5 (N (H oX)) (E (Y (N (H lX)) Er) (E (Y (O (G nL)) (Y (N (G nL)) (d5 (O (I oX)) (E (a7 pU (Y (N (F lX)) (Y (O (H lX)) (d5 (N (I oX)) a5 (H (H r8)))))) a5) (F (H r8))))) (E (Y (N (I nL)) s0) a5))) (G (F r8))) a5) (I (F r8))) (c7 (O (F mF)) (c8 fr (N (H mF)) (c4 (b8 pQ (H (G lC))) (E (Y (O (I nL)) Go) a5) (H (F r8))) (c7 (O (H mF)) (c8 fp (N (I mF)) (c4 (b8 pQ (F (G lC))) (E (Y (N (H nL)) Zb) a5) (F (F r8))) (c7 (O (I mF)) (c4 (b8 pQ (G (I lC))) (E Uq (E (Y (O (H nL)) J0) (E S8 (E Ep (E m4 (E Eq (E (Y (N (F nL)) y9) (E P0 (E Uo (E Up (E (Y (O (F nL)) m9) (E Eo (E Bm (E El (E O9 (E (a3 4094 G6) (E (a3 4094 Ag) (E (a3 4094 T0) (E (a3 4094 w8) (E Us (E (d5 (N (F oX)) (E S7 a5) (N (O (G u9)))) (E (a3 4094 G5) a5)))))))))))))))))))))) iH)))))))))))
lemma Ut:U js dv 6:=Y (O (H mG)) m4
lemma Ai:U iv dv 9:=Y (N (F mG)) x0
lemma Es:d0 mm 6:=d9 (Y (O (I mH)) (c0 r6))
set_option maxHeartbeats 0 in
lemma iI:a6 gk lu lc gl yp yo 11 [] Ku dv=AC:=by decide +kernel
lemma T1:U gk dv 11:=d5 (b8 q3X (I (I lC))) (E (Y (N (H mG)) Aa) (E Aa (E (d5 (O (F oX)) (E Ud (E Ut (E Zr (E Z9 a5)))) (O (O (G u9)))) (E Ai (E (Y (O (F mG)) S8) (E Ut (E (Y (N (G mH)) m4) (E Zs (E (Y (O (G mH)) V1) (E Uh (E (Y (N (I mH)) m8) (E Zt (E Ue (E Zu (E H3 (E (a3 4031 Es) a5)))))))))))))))) iI
lemma T2:U ku dq 7:=d5 (N (G oY)) (E m4 a5) (G (I u9))
lemma Et:U sf dq 6:=d5 (O (G oY)) (E Eo a5) (I (I u9))
set_option maxHeartbeats 0 in
lemma iJ:a6 vn xj 49407329948 L7 iw 0x8e3862 10 [] Ky ei=AC:=by decide +kernel
lemma C4:d0 js 5:=d9 (Y (O (H oP)) (c0 p8))
lemma E8:d0 nl 5:=d9 (Y (N (F oP)) (c0 p8))
lemma J1:d0 sg 5:=n8 (N (H oY)) a5 (F (I u9))
lemma Aj:d0 te 5:=d9 (Y (O (G nM)) (c0 p8))
lemma C5:d0 pe 6:=d9 (Y (O (I nM)) (c0 r6))
lemma Uu:d0 11537196 4:=d9 (Y (N (H nM)) (c0 F1))
set_option maxHeartbeats 0 in
lemma iK:a6 jv ue 10490380 ip gy 0x228e18628a28a2 8 [] Lb a4=AC:=by decide +kernel
lemma p7:d0 jv 8:=n8 (N (F oY)) (E C4 (E E8 (E (d9 (Y (O (F oP)) (c0 J1))) (E (d9 (Y (N (G nM)) (c0 p8))) (E Aj (E (d9 (Y (N (I nM)) (c0 r6))) (E C5 (E Uu (E (n8 (O (H oY)) (E Uu a5) (G (H u9))) a5))))))))) iK
lemma Eu:U 167977 dq 4:=Y (O (H nM)) h9
lemma N6:U uh dq 4:=Y (N (F nM)) h9
lemma N7:U iv dq 8:=d5 (b8 (O pT) (H (I lC))) (E Eu (E N6 (E (d5 (O (F oY)) (E Eu (E N6 a5)) (I (H u9))) (E (a3 4094 G5) a5)))) (H (H u9))
lemma Ak:U gk dq 10:=d5 (b8 q3X (F (I lC))) (E S8 (E T2 (E (a3 4094 p7) (E N7 (E N6 (E (a3 4094 E8) (E (a3 4094 Aj) a5))))))) (F (H u9))
lemma J2:U lx dw 7:=d5 (b8 (N pT) (G (H lC))) (E (a3 3583 Aj) (E (a3 3583 p8) a5)) (G (F u9))
lemma Ev:U ni dw 7:=Y (O (F nM)) J2
set_option maxHeartbeats 0 in
lemma iL:a6 vm 17181370723 50481141404 ph gr 0x28a259628a5 13 [] Lg ei=AC:=by decide +kernel
lemma T3:U s2 dr 4:=Y (O (F mR)) h9
lemma Al:U 455 dr 4:=Y (N (G nN)) h9
lemma N8:U kc dr 7:=d5 (O (G oZ)) (E o4 (E T3 (E Al a5))) (I (F u9))
lemma Uv:U L0 dr 4:=Y (N (I nN)) h9
lemma Uw:U rn dr 4:=Y (O (I nN)) m8
lemma Ew:U li dr 4:=Y (N (H nN)) m8
lemma Ex:U px dr 4:=Y (O (H nN)) h9
lemma Ux:U ui dr 4:=Y (N (F nN)) m8
lemma Uy:d0 zn 5:=d9 (Y (N (G kX)) (c0 p8))
lemma A7:d0 s9 6:=n8 (N (I oZ)) (E J1 (E F1 a5)) (H (F u9))
set_option maxHeartbeats 0 in
lemma iM:a6 ia zr uw gf kv aa6 9 [] Lj dr=AC:=by decide +kernel
lemma J3:U ia dr 9:=d5 (b8 qJ (I (H lC))) (E o4 (E N8 (E T3 (E (Y (O (G nN)) m9) (E Uv (E Uw (E Ew (E Ex (E Ux (E (Y (O (F nN)) m8) (E Al (E (a3 4093 Uy) (E (a3 4093 A7) a5))))))))))))) iM
lemma Am:U jx dr 6:=Y (N (H kX)) m4
lemma Uz:U vw du 4:=Y (O (H kX)) m9
lemma T4:U pp du 4:=Y (N (F kX)) h9
lemma T5:U sw dr 4:=Y (O (F kX)) h9
lemma An:U pm ea 8:=d5 (O (I oZ)) (E (a7 kH Am) (E (a7 nO Uz) (E (a7 nO T4) (E (a7 kH T5) a5)))) (N (G v7))
lemma Va:U zo et 8:=Y (N (I qE)) An
lemma Ey:U ig dr 9:=Y (O (I qE)) J0
lemma A8:d0 kn 5:=d9 (Y (N (F qE)) (c0 l6))
lemma Ao:U vv dr 4:=Y (O (F qE)) h9
lemma J4:U iq ec 8:=d5 (b8 (N oQ) (G (F lC))) (E (a7 qK Ab) (E (a3 3581 A8) (E (a7 lT Ao) a5))) (O (O (G v7)))
lemma Ez:U je el 8:=Y (N (I q45)) J4
lemma Fa:U vj du 4:=Y (N (H q45)) h9
lemma Vb:U 9439524 du 4:=Y (O (H q45)) h9
lemma Vc:U td el 10:=d5 (N (H oZ)) (E (Y (O (H qE)) s0) (E Ez (E (Y (O (I q45)) Em) (E (a7 lU Fa) (E (a7 lU Vb) a5))))) (G (I v7))
lemma Vd:U wv eb 10:=Y (O (F q45)) Vc
lemma J5:U kk dr 6:=Y (N (G pR)) m4
lemma Fb:U ll dr 7:=Y (O (G pR)) y9
lemma C6:U ky dr 4:=Y (N (I pR)) m8
lemma T6:U ot ea 6:=d5 (O (H oZ)) a5 (H (I v7))
lemma Fc:U ko ew 6:=Y (O (I pR)) T6
lemma J6:U ro dv 4:=Y (N (H pR)) h9
lemma N9:d0 ko 5:=d9 (Y (O (F pR)) (c0 p8))
set_option maxHeartbeats 0 in
lemma iN:a6 jl tk ut jj gu 0x23924862 9 [fv,fu,fp] Lu dr=AC:=by decide +kernel
lemma Ve:U jl dr 9:=k7 (c8 fv (N (H lD)) (c4 (b8 (O oQ) (H (F lC))) (E (a7 q3N J5) (E (a7 q3N Fb) (E (a7 q3N O8) (E (a7 q3N C6) (E Fc (E (a7 q3V J6) a5)))))) (F (I v7))) (c7 (O (H lD)) (c8 fu qU (c4 (b8 (O oQ) (F (F lC))) (E (a7 kT J5) (E (a7 kT Fb) (E (a7 kT O8) (E (a7 kT C6) (E (a3 3837 N9) (E Va a5)))))) (N (H v7))) (c7 (O (I lD)) (c8 fp qV (c4 (b8 (O oQ) (G (G lE))) (E (a7 oJ J5) (E (a7 qW Bh) (E (a7 oJ O8) (E (a7 oJ C6) (E (a3 3069 N9) a5))))) (N (O (H v7)))) (c7 (O (G lD)) (c4 (b8 (O oQ) (I (G lE))) (E J5 (E Fb (E O8 (E C6 (E (a3 4093 N9) a5))))) iN)))))))
lemma T7:d0 jz 5:=d9 (Y (N (F lD)) (c0 l6))
lemma Vf:d0 zw 5:=d9 (Y (O (F lD)) (c0 p8))
lemma u8:d0 iq 7:=n8 (b8 (N oQ) (H (G lE))) (E A8 (E T7 (E N9 (E Vf a5)))) (O (O (H v7)))
lemma G7:d0 mi 7:=d9 (Y (N (G lQ)) (c0 u8))
lemma Ap:U sk dv 4:=Y (O (G lQ)) m9
lemma T8:U s3 dv 4:=Y (N (I lQ)) m8
lemma O0:U li dv 4:=Y (O (I lQ)) h9
lemma O1:d0 lm 5:=d9 (Y (N (H lQ)) (c0 l6))
lemma T9:d0 rp 6:=d9 (Y (O (H lQ)) (c0 A7))
lemma Fd:U oq dx 8:=Y (N (F lQ)) F0
lemma Vg:U rl dy 8:=Y (N (G kP)) F3
set_option maxHeartbeats 0 in
lemma iO:a6 gh lq ml gi ik 0x8a3924924921 9 [4032,fl,fs] Lz dv=AC:=by decide +kernel
lemma U0:U gh dv 9:=k7 (c8 fs (N (F kP)) (c4 (b8 nA (F (G lE))) (E (a3 3999 G7) (E (a7 oK Ap) (E (a7 oK T8) (E (a7 oK J6) (E (a7 oK O0) (E (a7 oK H3) (E (a3 3999 O1) (E (a3 3999 T9) (E (a7 (N (F mL)) Fd) a5))))))))) (G (F v7))) (c7 oL (c8 fl (N (H kP)) (c4 (b8 nA (G (I lE))) (E (a3 4015 G7) (E (a7 oM Ap) (E (a7 oM T8) (E (a7 oM J6) (E (a7 oM O0) (E (a7 oM H3) (E (a3 4015 O1) (E (a3 4015 T9) (E (a7 (O (G mQ)) Vg) a5))))))))) (I (F v7))) (c7 qX (c8 4032 (N (I kP)) (c4 (b8 nA (I (I lE))) (E (a3 4029 G7) (E (a7 q3V Ap) (E (a7 q3V T8) (E (a7 q3V J6) (E (a7 q3V O0) (E (a7 q3V H3) (E (a3 4029 O1) (E (a3 4029 T9) (E Fc (E (a7 q3N J5) (E (a7 q3N C6) a5))))))))))) (H (F v7))) (c7 (O (I kP)) (c4 (b8 nA (H (I lE))) (E (a3 4031 G7) (E Ap (E T8 (E J6 (E O0 (E H3 (E (a3 4031 O1) (E (a3 4031 T9) a5)))))))) iO)))))))
lemma Vh:U nd dr 9:=d5 (N (F oZ)) (E H2 (E J5 (E N8 (E C6 (E Al (E (a3 4093 T0) (E (a3 4093 w8) a5))))))) (F (F v7))
lemma Vi:U ww dy 5:=Y (N (G lY)) V2
lemma O2:U ng dy 7:=d5 (O (F oZ)) (E Vi a5) (G (G r9))
lemma Vj:U kc dv 7:=Y (O (G lY)) O2
set_option maxHeartbeats 0 in
lemma iP:a6 ia zr uw gf ks 0x8e4924924924921 9 [] Mc dv=AC:=by decide +kernel
lemma Aq:U ia dv 9:=d5 (b8 qJ (F (I lE))) (E Vj (E T8 (E J6 (E O0 (E (Y (N (I lY)) m9) (E H3 (E Uc (E Z9 (E Ek (E (a3 4031 l6) a5)))))))))) iP
lemma Fe:U pd dr 4:=Y (O (I lY)) m9
lemma iQ:a6 gm kz lv fo gy 0x268669a4861861 11 [fr,fu,fp] Md ew=AC:=by decide +kernel
lemma Vk:U wx dr 4:=Y (N (H lY)) m9
lemma E9:d0 lk 5:=d9 (Y (O (H lY)) (c0 l6))
set_option maxHeartbeats 0 in
lemma iR:a6 gh lq ml gi lz 0x239249249249248a2 9 [] Me dr=AC:=by decide +kernel
lemma Vl:U gh dr 9:=d5 (b8 nA (I (H lE))) (E Bg (E J5 (E C6 (E Vk (E Fe (E T3 (E Uv (E Uw (E Ew (E Ex (E (a3 4093 E9) a5))))))))))) iR
set_option maxHeartbeats 0 in
lemma iS:a6 gm kz lv fo kr aa0 11 [fv,fr,fu,fp] Mf dr=AC:=by decide +kernel
lemma Ar:U gm dr 11:=k7 (c8 fp qV (c4 (b8 kO (H (H lC))) (E (Y (O (H mR)) s0) (E (Y (N (F mR)) s0) (E (a7 qW Bh) (E (a7 oJ J3) a5)))) (F (F u9))) (c7 qY (c8 fu qU (c4 (b8 kO (F (H lC))) (E (Y (O (I kX)) Zj) (E (a7 kT H2) (E Va (E (a7 kT Ey) a5)))) (N (O (G v7)))) (c7 (O qF) (c8 fr (O qZ) (c4 (b8 kO (I (F lC))) (E Vd a5) (I (I v7))) (c7 (N qF) (c8 fv (N (H lD)) (c4 (b8 kO (G (H lE))) (E (a7 q3N Ve) (E (a7 q3V U0) (E (a7 q3N Vh) (E (a7 q3V Aq) (E Fc (E (a7 q3N Fe) (E (a7 q3V J6) (E (a7 q3N Ey) (E (a7 q3N C6) a5))))))))) iQ) (c7 (N qZ) (c4 (b8 kO (H (H lE))) (E H2 (E Ve (E Vl (E Ey (E J3 (E Bg (E O8 (E C6 (E Gn (E Fe (E T3 (E Ux (E (a3 4093 E9) (E (a3 4093 w8) a5)))))))))))))) iS)))))))))
lemma As:U sh ed 11:=Y (O (I kY)) Ar
lemma Vm:U oi dr 7:=Y (N (I nP)) T2
lemma Vn:U yd dr 4:=Y (O (I nP)) m9
lemma Vo:d0 wr 5:=d9 (Y (N (H nP)) (c0 l6))
set_option maxHeartbeats 0 in
lemma iT:a6 mx xi xq gf gr 0x24924962862 10 [] Mg ec=AC:=by decide +kernel
lemma Vp:U mx ec 10:=d5 (N (G pA)) (E s1 (E J4 (E (a7 lT Vm) (E (a7 lT Vn) (E (a3 3581 Vo) (E (a3 3581 A8) (E (a3 3581 Vf) a5))))))) iT
lemma At:U tw dr 4:=Y (O (H nQ)) h9
lemma O3:U 2470 dr 4:=Y (N (F nQ)) h9
lemma Vq:U vh ea 8:=d5 (O (G pA)) (E (a7 kH At) (E (a7 kH T5) (E (a7 kH O3) a5))) (I (G r9))
set_option maxHeartbeats 0 in
lemma iU:a6 vr 18018732322 40869299348 gi gy 0x259659658a3861 10 [] Mi ea=AC:=by decide +kernel
lemma Vr:U ig dt 9:=Y (N (H pB)) J0
lemma Vs:U vy dr 4:=Y (O (F pB)) m9
lemma U1:U je ea 8:=d5 (N (H pA)) (E (a7 kH Am) (E (Y (N (F pB)) T6) (E (a7 kH Vs) a5))) (G (I r9))
lemma Vt:U jg ee 8:=Y (N (G pC)) U1
lemma Vu:U jg ef 8:=Y (O (G pC)) U1
lemma Ff:U jg eb 8:=Y (N (I pC)) J4
lemma G8:d0 jg 7:=d9 (Y (N (H pC)) (c0 u8))
lemma Vv:d0 sx 5:=d9 (Y (O (H pC)) (c0 l6))
set_option maxHeartbeats 0 in
lemma iV:a6 ir ub rm gi iw 0x8a38a3 8 [] Mq dq=AC:=by decide +kernel
lemma Vw:U ir dq 8:=d5 (b8 rA (F (F lE))) (E N6 (E (a3 4094 Vv) (E (a3 4094 F1) (E (a3 4094 (d9 (Y (O (F pC)) (c0 (n8 (O (H pA)) (E (d9 (Y (N (F pC)) (c0 F1))) a5) (G (H r9))))))) a5)))) iV
lemma U2:d0 ju 5:=d9 (Y (O (G q3H)) (c0 l6))
set_option maxHeartbeats 0 in
lemma iW:a6 gp lp lj fo gv 0x9218a4965 10 [4032,ga,fl,fs] Mr dt=AC:=by decide +kernel
lemma Vx:U ia dt 9:=Y (N (G pD)) Aq
lemma Fg:U rk dt 7:=Y (O (I pD)) O2
lemma Vy:U zp dy 7:=Y (N (H pD)) P1
lemma iX:a6 ir ub rm gi iw 0x921862 9 [] Mu ee=AC:=by decide +kernel
lemma Fh:U ir ee 9:=d5 (b8 rA (H (G lF))) (E (Y (N (I pD)) T6) (E (a7 qN Fg) (E (a7 qO Vy) (E (a7 qO Ac) a5)))) iX
lemma Vz:U ze dw 4:=Y (N (F pD)) m8
set_option maxHeartbeats 0 in
lemma iY:a6 jw xd we gi jc 0x24921 9 [] Mw eg=AC:=by decide +kernel
lemma Wa:U jw eg 9:=d5 (O (F pA)) (E (Y (O (H pD)) Uj) (E (a7 qR Vz) (E (a7 qS Ac) a5))) iY
lemma Fi:U ir eb 9:=Y (O (F pD)) Wa
lemma Wb:U js ea 6:=Y (N (G mS)) T6
lemma Au:U aa3 dr 4:=Y (O (G mS)) h9
lemma Wc:U 2730 ea 3:=d5 (O (G pE)) a5 (H (F r9))
lemma Wd:U kt ea 7:=d5 (N (I pE)) (E (a7 kH Au) (E Wc a5)) (F (F r9))
set_option maxHeartbeats 0 in
lemma iZ:a6 iv uu ym gf gu 0x259218a2 9 [] Nb ea=AC:=by decide +kernel
lemma We:U iv ea 9:=d5 (b8 (O pT) (I (I lF))) (E Wb (E T6 (E Wd (E (a7 kH Au) (E Wc a5))))) iZ
lemma Wf:U tm er 10:=Y (N (I mS)) (d5 (O (I pE)) (E We a5) (G (G t0)))
lemma Fj:U 798723 dt 4:=Y (N (F mS)) h9
lemma Wg:U uj dt 4:=Y (O (F mS)) O0
set_option maxHeartbeats 0 in
lemma jA:a6 gg kl kp fz gv 0x8a39a69a5 11 [63,4032,ga,ft,fl] Ni dt=AC:=by decide +kernel
lemma Fk:U gg dt 11:=k7 (c8 fl (N nR) (c4 (b8 q3G (F (G lF))) (E Fh a5) (F (H r9))) (c7 mT (c8 4032 nB (c4 (b8 q3G (G (I lF))) (E (d5 (N (G pE)) (E Fi a5) (G (F r9))) a5) (I (F r9))) (c7 (O (H kQ)) (c8 63 rB (c4 (b8 q3G (H (I lF))) (E Wf a5) (I (G t0))) (c7 (N (H kQ)) (c8 ft pV (c4 (b8 q3G (F (I lF))) (E (Y (O (I mS)) Fi) a5) (H (G t0))) (c7 (N (I kQ)) (c8 ga pL (c4 (b8 q3G (G (H lF))) (E (a7 (N (H mS)) x0) a5) (F (G t0))) (c7 (N (G kQ)) (c4 (b8 q3G (H (H lF))) (E (Y (O (H mS)) Vi) (E Fj (E Zf (E Wg (E Fg (E (d5 (b8 rA (I (H lF))) (E Wg (E Fg a5)) (G (I t0))) a5)))))) jA)))))))))))
lemma Fl:d0 120669 6:=d9 (Y (O (F kQ)) (c0 q1))
lemma Fm:d0 tz 8:=n8 (N (H pE)) (E u8 (E Vv (E l6 (E Aj (E Fl (E (d9 (Y (N (G nS)) (c0 I9))) a5)))))) (I (I t0))
lemma J7:d0 ms 8:=d9 (Y (O (G nS)) (c0 Fm))
lemma Fn:d0 ti 5:=d9 (Y (N (I nS)) (c0 l6))
set_option maxHeartbeats 0 in
lemma jB:a6 jr xm xu ip gy 0x249249218628a2 8 [] Nk a4=AC:=by decide +kernel
lemma C7:d0 jr 8:=n8 (O (H pE)) (E Fn (E (d9 (Y (O (I nS)) (c0 l6))) (E w8 (E V0 (E q1 (E (d9 (Y (N (H nS)) (c0 I9))) (E Um (E (d9 (Y (O (H nS)) (c0 I9))) (E I9 a5))))))))) jB
lemma Fo:d0 mt 8:=d9 (Y (N (F nS)) (c0 C7))
lemma Wh:U ui dt 4:=Y (O (F nS)) h9
lemma Fp:U se dt 8:=d5 (N (F pE)) (E Wh (E (a3 3967 Fn) (E (a3 3967 E9) a5))) (H (I t0))
lemma Av:d0 nn 5:=d9 (Y (O (G nT)) (c0 l6))
lemma U3:d0 np 5:=d9 (Y (N (I nT)) (c0 p8))
lemma C8:d0 ib 5:=d9 (Y (O (I nT)) (c0 l6))
lemma Fq:U nt dq 7:=Y (N (H nT)) T2
lemma U4:d0 nt 6:=d9 (Y (O (H nT)) (c0 q1))
lemma Fr:U nn ed 6:=Y (N (F nT)) o4
lemma Wi:U sy ed 6:=Y (O (F nT)) o4
lemma w9:d0 gx 8:=d9 (k7 (c8 63 nC (c4 (b8 pW (F (H lF))) (E (a3 4094 Av) (E (a3 4094 U3) (E (a3 4094 C8) (E Fq (E V1 (E m4 a5)))))) (F (I t0))) (c7 (O (F q3D)) (c8 4032 lV (c4 (b8 pW (G (F lF))) (E (a3 4093 Av) (E (a3 4093 U3) (E o4 (E (a3 4093 U4) (E At (E O3 a5)))))) (G (H t0))) (c7 (O (H q3D)) (c8 ft qL (c4 (b8 pW (I (F lF))) (E Fr (E (a3 4087 U3) (E (a3 4087 C8) (E (a3 4087 U4) (E Wi a5))))) (I (H t0))) (c7 (O (I q3D)) (c8 fl mI (c4 (b8 pW (H (F lF))) (E (a3 4079 Av) (E Zi (E (a3 4079 C8) (E (a3 4079 U4) (E Zk a5))))) (H (H t0))) (c7 (O (G q3D)) (c4 (b8 pW (F (F lF))) (E (c0 Av) (E (c0 U3) (E (c0 C8) (E (c0 U4) a5)))) (F (H t0))))))))))))
lemma J8:d0 mv 5:=d9 (Y (N (G pF)) (c0 l6))
abbrev Jl:=n5 c6 jo Od dt
abbrev hU:=R8 c6 jo jy fq gq
abbrev Eg:List g8:=[⟨0,Nat.sub uk (g0 Jl),Jl⟩]
abbrev p3:=Eg.flatMap (fun s=>u4 c6 fq gq 13 (AC,s))
abbrev u5:=Z5 c6 jo jy fq gq 13
abbrev M8:=Z5 c6 jo jy fq gq 12
set_option maxHeartbeats 0 in
lemma gA:(p3.take 1).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gB:((p3.drop 1).take 1).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gC:((p3.drop 2).take 2).all (u5)=AC:=by decide +kernel
abbrev Df:=((p3.drop 4).take 1).flatMap (u4 c6 fq gq 12)
set_option maxHeartbeats 0 in
lemma eH:(Df.take 12).all (M8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eI:(Df.drop 12).all (M8)=AC:=by decide +kernel
lemma eV:Df.all (M8)=AC:=V5 eH eI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:((p3.drop 4).take 1).all (u5)=AC:=Bv c6 jo jy fq gq 10 ((p3.drop 4).take 1) (by decide +kernel) eV
set_option maxHeartbeats 0 in
lemma gE:((p3.drop 5).take 3).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gF:((p3.drop 8).take 1).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gG:((p3.drop 9).take 2).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gH:((p3.drop 11).take 1).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gI:((p3.drop 12).take 4).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gJ:((p3.drop 16).take 5).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fS:((p3.drop 21).take 3).all (u5)=AC:=by decide +kernel
abbrev Cy:=((p3.drop 24).take 1).flatMap (u4 c6 fq gq 12)
set_option maxHeartbeats 0 in
lemma dW:(Cy.take 9).all (M8)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dX:(Cy.drop 9).all (M8)=AC:=by decide +kernel
lemma eG:Cy.all (M8)=AC:=V5 dW dX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:((p3.drop 24).take 1).all (u5)=AC:=Bv c6 jo jy fq gq 10 ((p3.drop 24).take 1) (by decide +kernel) eG
set_option maxHeartbeats 0 in
lemma fU:((p3.drop 25).take 10).all (u5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fV:(p3.drop 35).all (u5)=AC:=by decide +kernel
lemma hI:p3.all (u5)=AC:=V5 gA (n1 gB (n1 gC (n1 gD (n1 gE (n1 gF (n1 gG (n1 gH (n1 gI (n1 gJ (n1 fS (n1 fT (n1 fU fV))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:Eg.all (hU 14)=AC:=Bx c6 jo jy fq gq 11 Eg (by decide +kernel) hI
lemma Wj:U yl dv 12:=d5 (O (H pG)) (E T1 a5) (G (H t1))
lemma Wk:U ss du 9:=Y (O (I pH)) Aq
lemma Wl:U jz ds 6:=Y (O (H pH)) o4
lemma Fs:U oe ds 9:=d5 (N (F pG)) (E (Y (N (H pH)) h9) (E Wl (E (Y (N (F pH)) F3) a5))) (I (H t1))
lemma Wm:U oe dy 9:=Y (O (F pH)) Fs
set_option maxHeartbeats 0 in
lemma jD:a6 mx xi xq gf ks 0x8e3924924921861 9 [] Oi dr=AC:=by decide +kernel
lemma Wn:U kk dz 6:=Y (N (I nU)) m4
lemma Wo:U gh dz 9:=d5 (b8 nA (I (H lG))) (E (Y (N (G nU)) H2) (E (Y (O (G nU)) m4) (E Wn a5))) (G (F t1))
lemma Wp:U rl eh 8:=Y (O (I nU)) Aa
lemma Wq:U gh dt 9:=Y (N (F nU)) U0
lemma Wr:d0 os 5:=d9 (Y (N (G q41)) (c0 J1))
set_option maxHeartbeats 0 in
lemma jE:a6 gh lq ml gi ik 0x8a38e38e3861 9 [4032,fl,fs,fv,fr,fu,fp] On a4=AC:=by decide +kernel
lemma Aw:d0 gh 9:=d9 (k7 (c8 fp rC (p6 [] Wo) (c7 qY (c8 fu (O mJ) (p6 [fp] (d5 (b8 nA (H (H lG))) (E Wp (E (Y (N (H nU)) o4) (E (Y (O (H nU)) o4) a5))) (I (F t1)))) (c7 (O qF) (c8 fr qG (p6 [fu,fp] Wq) (c7 (N qF) (c8 fv nD (p6 [fr,fu,fp] U0) (c7 (N qZ) (c8 fs pM (p6 [fv,fr,fu,fp] (d5 (b8 nA (F (H lG))) (E Fd a5) (H (F t1)))) (c7 (N (H q41)) (c8 fl mI (p6 [fs,fv,fr,fu,fp] (d5 (b8 nA (G (F lG))) (E Vg a5) (F (F t1)))) (c7 (N (I q41)) (c8 4032 lV (p6 [fl,fs,fv,fr,fu,fp] Vl) (c7 (O (G q41)) (c4 (b8 nA (I (F lG))) (E (c0 G8) (E (c0 G7) (E (c0 U2) (E (c0 (d9 (Y (O (F nU)) (c0 l6)))) (E (c0 O1) (E (c0 N9) (E (c0 Wr) (E (c0 T9) a5)))))))) jE))))))))))))))))
lemma Ws:d0 ie 10:=d9 (k7 (c8 fl mI (c4 (b8 qH (F (I lG))) (E Wm a5) (H (H t1))) (c7 mT (c8 ga nE (c4 (b8 qH (G (H lG))) (E Fs a5) (F (H t1))) (c7 qM (c8 4032 lV (c4 (b8 qH (H (F lG))) (E (d5 (O (F pG)) (E Vm (E (a3 4093 G7) (E (a3 4093 u8) (E C6 (E Vk (E Vn (E T3 (E Ao (E (a3 4093 Vo) (E (a3 4093 O1) a5)))))))))) jD) (E (a3 4093 Aw) a5)) (G (G t4))) (c7 (N (H q42)) (c8 fs pM (c4 (b8 qH (F (F lG))) (E Fd (E Za a5)) (I (G t4))) (c7 (O (I q42)) (c8 fw (O mU) (c4 (b8 qH (G (G lH))) (E En a5) (H (G t4))) (c7 (N (I q42)) (c4 (b8 qH (I (G lH))) (E (c0 Aw) a5) (F (G t4))))))))))))))
lemma Ft:d0 tb 10:=d9 (Y (O (F q42)) (c0 Ws))
lemma Wt:U je ej 8:=Y (O (G nV)) U1
lemma Wu:U je fb 8:=Y (N (I nV)) J4
lemma O4:d0 lh 7:=d9 (Y (O (I nV)) (c0 u8))
lemma Fu:d0 jx 5:=d9 (Y (N (H nV)) (c0 p8))
lemma Wv:d0 vx 5:=d9 (Y (O (H nV)) (c0 l6))
lemma Fv:d0 mf 8:=n8 (N (G pI)) (E G7 (E Fu (E Wv a5))) (I (H t4))
lemma Ww:d0 im 8:=d9 (Y (N (F nV)) (c0 Fv))
lemma Ax:d0 je 7:=d9 (Y (N (G kI)) (c0 u8))
set_option maxHeartbeats 0 in
lemma jF:a6 gb ji jf fo gr 0x22965861862 10 [4032,ga,ft,fl,fs] Oz du=AC:=by decide +kernel
lemma U5:U kd dx 9:=d5 (O (G pI)) (E (Y (O (I lR)) o4) (E (Y (N (H lR)) o4) (E (Y (O (H lR)) o4) (E Gv a5)))) (H (H t4))
lemma Wx:U jx dz 6:=Y (O (F lR)) m4
lemma U6:d0 mh 7:=d9 (Y (O (G nW)) (c0 u8))
lemma U7:d0 pw 6:=d9 (Y (N (I nW)) (c0 q1))
lemma Wy:U pn dx 9:=Y (O (I nW)) U5
set_option maxHeartbeats 0 in
lemma jG:a6 gb ji jf fo ik 0x9239249618a2 10 [4032,ga,ft,fl,fs,fp,fm] Ph dt=AC:=by decide +kernel
lemma Fw:U la dy 9:=Y (N (H nX)) x0
lemma Fx:U oc dz 6:=Y (O (H nX)) m4
set_option maxHeartbeats 0 in
lemma jH:a6 im tj tg gf gu 0x239248a2 9 [fr,fu,fp,fm] Pq dr=AC:=by decide +kernel
lemma Wz:U la ds 8:=Y (O (F lZ)) N7
lemma jI:a6 gb ji jf fo gu 0x218a3924 10 [4032,fl,fs,fr,fu,fp,fm] Pt ds=AC:=by decide +kernel
lemma Xa:d0 wi 4:=d9 (Y (O (G nY)) (c0 F1))
set_option maxHeartbeats 0 in
lemma jJ:a6 gb ji jf fo kr aa1 10 [4032,ga,fl,fs,fr,fu,fp,fm] Pu a4=AC:=by decide +kernel
lemma wV:Z gb a4 10 [fp,fm]:=c8 fr qG (c8 fl (N nR) (c4 (b8 q3A (I (H lH))) (E Vt a5) (G (F t4))) (c7 (O (G nX)) (c8 ft pV (c4 (b8 q3A (H (H lH))) (E (Y (N (G nW)) J4) a5) (I (F t4))) (c7 (N (G nX)) (c8 ga pL (c4 (b8 q3A (F (H lH))) (E Vu a5) (H (F t4))) (c7 (O (F nW)) (c8 4032 nB (c4 (b8 q3A (G (F lH))) (E Ff a5) (F (F t4))) (c7 (N (F nW)) (c8 fs (O nR) (c4 (b8 q3A (I (F lH))) (E (a3 3935 U6) (E (a3 3935 G8) (E (a3 3935 J7) (E (a7 (N (H nW)) Bk) (E (a3 3935 J8) (E (a3 3935 E9) (E (a3 3935 U7) (E (a3 3935 U2) (E (a7 pS Wy) a5))))))))) (G (G t5))) (c7 (O (H nW)) (c4 (b8 q3A (H (F lH))) (E (a3 3967 U6) (E (a3 3967 G8) (E (a3 3967 J7) (E Bk (E (a3 3967 J8) (E (a3 3967 E9) (E (a3 3967 U7) (E (a3 3967 U2) a5)))))))) jG))))))))))) (c7 (O (F nY)) (c8 fu (O mJ) (c4 (b8 q3A (F (F lH))) (E (Y (N (I nX)) x0) (E (a3 3839 O4) (E (a3 3839 G8) (E (Y (O (I nX)) m9) (E (a3 3839 U7) a5))))) (I (G t5))) (c7 (N (F nY)) (c8 fl mI (c4 (b8 q3A (G (G lI))) (E Fw a5) (H (G t5))) (c7 (O (H nY)) (c8 4032 lV (c4 (b8 q3A (H (I lI))) (E (k7 (c8 fm (O rD) (c4 (b8 pX (I (G lI))) (E An a5) (F (G t5))) (c7 q44 (c8 fp qV (p6 [fm] (a7 qW (Y (N (G lZ)) (d5 (N (I pI)) (E Fx (E Wx (E Wn (E (Y (N (F nX)) o4) (E (Y (O (F nX)) N8) a5))))) (G (I t5)))))) (c7 (N rD) (c8 fu qU (c4 (b8 pX (F (G lI))) (E (Y (O (G lZ)) (d5 (b8 (N oQ) (H (G lI))) (E (d5 (O (I pI)) a5 (I (I t5))) a5) (H (I t5)))) a5) (F (I t5))) (c7 (O (I lZ)) (c8 fr (O qZ) (c4 (b8 pX (G (I lI))) (E Ff a5) (G (H t5))) (c7 (N (I lZ)) (c4 (b8 pX (I (I lI))) (E Am (E Bg (E Gn (E At (E (a3 4093 E9) a5))))) jH)))))))))) a5) (I (H t5))) (c7 (N (H nY)) (c8 fs pM (c4 (b8 q3A (F (I lI))) (E Wy a5) (H (H t5))) (c7 (O (I nY)) (c8 ga nE (c4 (b8 q3A (G (H lI))) (E (a3 4091 E9) (E (a3 4091 J8) (E (Y (N (F lZ)) Fx) (E (a3 4091 U6) (E Wz a5))))) jI) (c7 (N (I nY)) (c4 (b8 q3A (I (H lI))) (E (c0 O4) (E (c0 Ax) (E (c0 U6) (E (c0 G8) (E (c0 J7) (E (c0 Ww) (E (c0 Fu) (E (c0 J8) (E (c0 U2) (E (c0 E9) (E (c0 U3) (E (c0 (d9 (Y (N (G nY)) (c0 p8)))) (E (c0 U7) (E (c0 Xa) a5)))))))))))))) jJ))))))))))))
lemma Xb:d0 gb 10:=d9 (k7 (c8 fm pY (c8 ga pZ (c4 (b8 q3A (H (G lH))) (E (Y (N (G nV)) U1) a5) (G (I t4))) (c7 (N (I lR)) (c8 ft qA (c4 (b8 q3A (F (G lH))) (E Ez a5) (I (I t4))) (c7 (N (G lR)) (c8 4032 oN (c4 (b8 q3A (G (I lH))) (E U1 a5) (H (I t4))) (c7 (N (F kI)) (c8 fl qB (c4 (b8 q3A (I (I lH))) (E Wt a5) (F (I t4))) (c7 (N (H kI)) (c8 fs rE (c4 (b8 q3A (H (I lH))) (E Wu a5) (G (H t4))) (c7 (N (I kI)) (c4 (b8 q3A (F (I lH))) (E (a3 2047 O4) (E (a3 2047 J7) (E (a3 2047 Ww) (E (Y (O (F nV)) N7) (E T4 (E Fa (E (a3 2047 Ax) a5))))))) jF))))))))))) (c7 q44 (c8 fp rC (c4 (b8 q3A (G (H lH))) (E (Y (N (F lR)) U5) (E Wx (E (a3 3071 O4) (E (a3 3071 G8) a5)))) (F (H t4))) (c7 (N rD) wV)))))
lemma Xc:U jt ds 6:=Y (N (F mA)) m4
lemma Xd:U oh ds 4:=Y (N (G nZ)) h9
lemma Ay:U tv du 7:=Y (N (I nZ)) P1
lemma Fy:U vg du 7:=Y (O (I nZ)) O2
set_option maxHeartbeats 0 in
lemma jK:a6 vf 855812160 zz 0x3fffffffffffff iw 0x921861 9 [] Qa ea=AC:=by decide +kernel
lemma Xe:U vf ea 9:=d5 (N (F pI)) (E (a7 nO Ay) (E (a7 nO Fy) (E (Y (N (H nZ)) Wd) (E (a7 kH Au) a5)))) jK
lemma Xf:d0 vp 5:=d9 (Y (N (F nZ)) (c0 l6))
lemma Fz:d0 rj 6:=d9 (Y (O (F nZ)) (c0 r6))
set_option maxHeartbeats 0 in
lemma jL:a6 ic rc pu fo gv 0x8e49628a2 10 [4032,ga,fl,fs] Qc du=AC:=by decide +kernel
lemma Xg:U iv du 8:=Y (O (G mV)) N7
lemma Xh:U jb du 8:=Y (N (I mV)) (d5 (b8 qP (F (F lI))) (E Au (E Ex (E O3 (E Al a5)))) (I (G q8)))
lemma Az:d0 ku 6:=d9 (Y (N (H mV)) (c0 q1))
set_option maxHeartbeats 0 in
lemma jM:a6 gk lu lc gl gy 0x258e3924961861 10 [] Qf el=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jN:a6 gk lu lc gl ik 0x8e4925961861 10 [63,4032,ga,ft] Qi du=AC:=by decide +kernel
lemma Xi:U zk du 8:=Y (N (G mB)) N7
set_option maxHeartbeats 0 in
lemma jO:a6 jd vi vl fo gr 0x239249618a2 10 [4032,ga,ft,fl] Qo du=AC:=by decide +kernel
lemma Xj:U jd du 10:=k7 (c8 fl qB (c4 (b8 (N oO) (G (I lJ))) (E (Y (N (I mW)) Fh) a5) (I (I q8))) (c7 mT (c8 ft qA (c4 (b8 (N oO) (I (I lJ))) (E (Y (O (I mW)) Fi) a5) (H (I q8))) (c7 (O (H mB)) (c8 ga pZ (p6 [ft,fl] (a7 kS (Y (O (F mW)) (d5 (N (G pJ)) (E (Y (N (F mW)) (d5 (b8 rA (H (I lJ))) (E Wl (E Xc (E (Y (N (H mW)) N8) (E (Y (O (H mW)) T2) (E Xd (E (a3 4091 I9) a5)))))) (F (I q8)))) (E Fw a5)) (G (H q8)))))) (c7 (N (H mB)) (c8 4032 oN (c4 (b8 (N oO) (F (I lJ))) (E Xe a5) (I (H q8))) (c7 (O (I mB)) (c4 (b8 (N oO) (G (H lJ))) (E Ay (E Fy (E Xi (E (Y (O (G mB)) h9) (E (Y (N (I mB)) Us) (E (a3 2047 C4) (E (a3 2047 Fz) a5))))))) jO)))))))))
lemma Ga:d0 tc 8:=d9 (Y (O (G oA)) (c0 Fv))
lemma Xk:U pf du 10:=Y (N (I oA)) Xj
lemma Gb:d0 od 5:=d9 (Y (O (I oA)) (c0 l6))
set_option maxHeartbeats 0 in
lemma jP:a6 iy sn sd fo gv 0x8e4965861 10 [4032,ft,fl,fs] Qt du=AC:=by decide +kernel
abbrev Jm:=n5 c6 jo Qu du
abbrev hV:=R8 c6 jo jy fq jq
abbrev kG:List g8:=[⟨0,Nat.sub vd (g0 Jm),Jm⟩]
set_option maxHeartbeats 0 in
lemma jQ:kG.all (hV 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jR:a6 gx ri su gi jc 0x218e3 9 [] Qz ez=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jS:a6 gx ri su gi jc 0x228a2 9 [] Rb fc=AC:=by decide +kernel
lemma Gc:U pc dr 6:=d5 (O (I pJ)) (E (a3 4093 Bj) a5) (G (I q9))
lemma Ba:U ir dr 8:=d5 (b8 rA (I (I lK))) (E Ew (E (a3 4093 T7) (E (a3 4093 y8) (E Gc (E (a3 4093 q1) a5))))) (I (I q9))
set_option maxHeartbeats 0 in
lemma jT:a6 gp lp lj fo gy 0x23963924961861 10 [4032,ga,fl,fs] Rf dw=AC:=by decide +kernel
lemma G9:d0 ly 5:=d9 (Y (O (F lL)) (c0 p8))
set_option maxHeartbeats 0 in
lemma jU:a6 gk lu lc gl gr 0x228e4921862 10 [] Rh ey=AC:=by decide +kernel
lemma Xl:U ku ec 7:=Y (O (G mC)) (d5 (N (H pJ)) a5 (G (H q9)))
set_option maxHeartbeats 0 in
lemma jV:a6 gk lu lc gl gu 0x239258a2 10 [63,4032,ga,ft] Rn dw=AC:=by decide +kernel
lemma Xm:U zj dw 10:=Y (O (H mC)) (k7 (c8 ft (N (H mC)) (c4 (b8 q3X (G (H lK))) (E (a7 (N (G mC)) (Y (N (F lL)) J2)) (E (a3 3575 p7) (E (d5 (b8 (O pT) (F (I lK))) (E (a3 3575 C4) (E (a3 3575 G9) a5)) (H (I q9))) (E (a3 3575 C4) (E (a3 3575 E8) (E (a3 3575 Az) (E (a7 (N (G mC)) Ev) a5))))))) jU) (c7 (O (G mW)) (c8 ga rF (c4 (b8 q3X (I (H lK))) (E (a7 kV F3) a5) (F (I q9))) (c7 (O (I mC)) (c8 4032 rG (c4 (b8 q3X (H (H lK))) (E (a7 qK J2) (E (d5 (O (H pJ)) (E Xl a5) (I (H q9))) (E (d5 (N (F pJ)) (E Xl a5) (H (H q9))) (E (a3 3581 p7) (E (a7 qK Bo) (E (a3 3581 p8) a5)))))) (F (H q9))) (c7 (N (F kI)) (c8 63 (N (I mC)) (p6 [4032,ga,ft] (a7 q40 Ak)) (c7 (N (F mV)) (c4 (b8 q3X (F (H lK))) (E Ev (E J2 (E Bo (E (a3 3583 C4) (E (a3 3583 Az) a5))))) jV))))))))))
lemma Gd:d0 th 8:=d9 (Y (N (H oB)) (c0 C7))
set_option maxHeartbeats 0 in
lemma jW:a6 fx ja iz fy gr 0x229a38e5962 11 [fv,fr,fw,fp,fm] Rz dq=AC:=by decide +kernel
lemma Xn:Z fx dq 11 [fv,fr,fw,fp,fm]:=c4 (b8 kJ (I (I lM))) (E (a3 4094 Gd) (E (a3 4094 Ag) (E (a3 4094 w8) (E y9 (E Eq (E N6 (E N7 a5))))))) jW
lemma Ge:U fx dq 11:=k7 (c8 fm (O kZ) (c4 (b8 kJ (G (G lM))) (E (Y (N (I oB)) (d5 (O (F pJ)) (E (a7 kH (Y (O (F mC)) y9)) (E (a7 nO (Y (N (G oB)) y9)) (E (a7 kH (Y (O (G oB)) h9)) (E (a7 kH Vs) (E Wb a5))))) (G (G r3)))) a5) (I (G r3))) (c7 q44 (c8 fp (N (I mF)) (c4 (b8 kJ (I (G lM))) (E (a7 (O (F mH)) (d5 (N (G D0)) (E (Y (O (I oB)) U5) a5) (H (G r3)))) a5) (F (G r3))) (c7 (N rD) (c8 fw (O (F oB)) (c4 (b8 kJ (H (G lM))) (E Er a5) (G (I r3))) (c7 (N (G mD)) (c8 fr (N (H mF)) (c4 (b8 kJ (F (G lM))) (E Wf a5) (I (I r3))) (c7 (N (F oB)) (c8 fv (N (G mG)) (c4 (b8 kJ (G (I lM))) (E (a7 (O (H mH)) Ai) a5) (H (I r3))) (c7 (O (H oB)) Xn))))))))))
lemma Bb:d0 me 8:=d9 (Y (O (G mD)) (c0 C7))
lemma Bc:d0 mr 8:=d9 (Y (N (I mD)) (c0 C7))
lemma Xo:d0 wg 3:=d9 (Y (O (I mD)) (c0 Bj))
lemma Bd:d0 sp 6:=d9 (Y (N (H mD)) (c0 q1))
set_option maxHeartbeats 0 in
lemma jX:a6 fx ja iz fy gr 0x249e59a28a2 11 [63,4032,ga,ft,fs] Sa dw=AC:=by decide +kernel
lemma Xp:U fx dw 11:=k7 (c8 fs (N (I lL)) (c4 (b8 kJ (G (F lK))) (E Zd a5) (G (F q9))) (c7 oL (c8 ft (N (H mC)) (c4 (b8 kJ (I (F lK))) (E (Y (N (F mC)) s0) a5) (I (F q9))) (c7 (N (G mX)) (c8 ga rF (c4 (b8 kJ (H (F lK))) (E (a7 kV x0) a5) (H (F q9))) (c7 (O (F mD)) (c8 4032 rG (c4 (b8 kJ (F (F lK))) (E s1 a5) (F (F q9))) (c7 (N (F mD)) (c8 63 (N (I mC)) (p6 [4032,ga,ft,fs] (a7 q40 Ge)) (c7 (O (H mD)) (c4 (b8 kJ (H (I lM))) (E (a3 3583 Bb) (E (a3 3583 Bc) (E (a3 3583 C7) (E Bo (E (a3 3583 Fn) (E (a3 3583 Xo) (E (a3 3583 Bd) a5))))))) jX)))))))))))
lemma Xq:d0 wo 6:=d9 (Y (O (I mX)) (c0 q1))
lemma Xr:d0 oi 6:=d9 (Y (N (H mX)) (c0 q1))
lemma Gf:d0 uv 6:=d9 (Y (O (H mX)) (c0 q1))
set_option maxHeartbeats 0 in
lemma jY:a6 vo 18003265856 48534390272 gj gr 0x248a28a3821 9 [] Sb a4=AC:=by decide +kernel
abbrev Jn:=n5 c6 jo Sc dw
abbrev hW:=R8 c6 jo jy fq it
abbrev Eh:List g8:=[⟨0,Nat.sub xv (g0 Jn),Jn⟩]
abbrev S6:=Eh.flatMap (fun s=>u4 c6 fq it 13 (AC,s))
abbrev S2:=Z5 c6 jo jy fq it 13
set_option maxHeartbeats 0 in
lemma gK:(S6.take 4).all (S2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gL:((S6.drop 4).take 3).all (S2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gM:((S6.drop 7).take 6).all (S2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gN:(S6.drop 13).all (S2)=AC:=by decide +kernel
lemma hJ:S6.all (S2)=AC:=V5 gK (n1 gL (n1 gM gN))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jZ:Eh.all (hW 14)=AC:=Bx c6 jo jy fq it 11 Eh (by decide +kernel) hJ
lemma Xs:U nm eh 11:=Y (N (G oC)) T1
lemma Xt:d0 kc 6:=n8 (N (I D0)) (E C8 a5) (F (H r3))
lemma kA:a6 ia zr uw gf ks 0x8e18618a28a28a2 8 [] Si a4=AC:=by decide +kernel
lemma C9:d0 ia 8:=n8 (b8 qJ (G (F lM))) (E Uy (E C8 (E N9 (E l6 (E Wr (E J1 (E (d9 (Y (N (H oC)) (c0 Xt))) (E Xt (E A7 (E F1 a5)))))))))) kA
lemma Xu:d0 gm 10:=d9 (k7 (c8 fp rC (c4 (b8 kO (G (H lM))) (E Bh (E Wo a5)) (F (I r3))) (c7 qY (c8 fu (O mJ) (c4 (b8 kO (I (H lM))) (E (Y (O (I oC)) F0) (E Wp a5)) (G (H r3))) (c7 (O qF) (c8 fr qG (c4 (b8 kO (H (H lM))) (E Wq (E Vr a5)) (I (H r3))) (c7 (N qF) (c8 fv nD (c4 (b8 kO (F (H lM))) (E U0 (E Aq a5)) (H (H r3))) (c7 (N qZ) (c8 63 nC (c4 (b8 kO (I (F lM))) (E (a3 4094 Aw) (E (a3 4094 C9) (E (a3 4094 T0) (E (a3 4094 w8) (E (a3 4094 C8) (E (a3 4094 l6) (E (a3 4094 J1) (E J0 a5)))))))) (G (F r3))) (c7 (O (H oC)) (c4 (b8 kO (H (F lM))) (E (c0 Aw) (E (c0 C9) (E (c0 T0) (E (c0 w8) (E (c0 C8) (E (c0 l6) (E (c0 J1) a5))))))) (I (F r3))))))))))))))
lemma Be:d0 rx 8:=d9 (Y (N (I oD)) (c0 C7))
lemma Gg:d0 rv 9:=n8 (N (O (I D0))) (E Be (E G6 (E Ad (E w8 (E G5 (E Ae a5)))))) (H (G r4))
set_option maxHeartbeats 0 in
lemma kB:a6 fx ja iz fy ks 0x9219259659a28a3 11 [63,4032,ga,ft,fs] Sq dt=AC:=by decide +kernel
lemma Xv:d0 wl 6:=d9 (Y (N (H oD)) (c0 q1))
lemma Gh:d0 15179328 6:=d9 (Y (O (H oD)) (c0 q1))
lemma A9:d0 ou 6:=d9 (Y (N (F oD)) (c0 q1))
set_option maxHeartbeats 0 in
lemma kC:a6 fx ja iz fy uz uy 11 [63,ga,fs,fv,fr,fw,fp,fm] Sw a4=AC:=by decide +kernel
lemma q2m:d0 fx 11:=d9 (k7 (c8 fm pY (p6 [] (Y (N (F oC)) Ge)) (c7 q44 (c8 fw (O mU) (p6 [fm] Xp) (c7 qQ (c8 fr qG (p6 [fw,fm] (k7 (c8 fs (O nR) (c4 (b8 kJ (F (F lM))) (E (a7 pS U5) a5) (H (F r3))) (c7 oL (c8 ft pV (c4 (b8 kJ (G (G lN))) (E (Y (O (F oC)) s0) a5) (F (F r3))) (c7 (N (G mX)) (c8 ga pL (c4 (b8 kJ (I (G lN))) (E (a7 (N (H mS)) x0) a5) (G (G r4))) (c7 (O (F mD)) (c8 4032 nB (c4 (b8 kJ (H (G lN))) (E (Y (N (G oD)) s0) a5) (I (G r4))) (c7 (N (F mD)) (c8 63 rB (p6 [4032,ga,ft,fs] (a7 (O (I mG)) Ge)) (c7 (O (H mD)) (c4 (b8 kJ (F (G lN))) (E (Y (O (G oD)) y9) (E (a3 3967 Be) (E (a3 3967 C7) (E Fj (E (a3 3967 J8) (E (a3 3967 G6) (E (a3 3967 w8) (E (a3 3967 V0) (E (a3 3967 Gg) (E (a3 3967 Bd) a5)))))))))) kB))))))))))))) (c7 (N (H mK)) (c8 fv nD (c4 (b8 kJ (G (I lN))) (E (a3 4031 Bb) (E (a3 4031 Bc) (E (a3 4031 C7) (E (a3 4031 Gg) (E (a3 4031 Gb) (E (a3 4031 Ag) (E (a3 4031 w8) (E Ai a5)))))))) (F (G r4))) (c7 (O (I mK)) (c8 fp rC (c4 (b8 kJ (I (I lN))) (E Zc (E (Y (O (I oD)) F0) a5)) (G (I r4))) (c7 (N (I mK)) (c8 63 nC Xn (c7 (O (G mK)) (c8 ga nE (c4 (b8 kJ (H (I lN))) (E x0 a5) (I (I r4))) (c7 (N (G mK)) (c8 fs pM (c4 (b8 kJ (F (I lN))) (E U5 a5) (H (I r4))) (c7 (O (F oD)) (c4 (b8 kJ (G (H lN))) (E (c0 Bb) (E (c0 Bc) (E (c0 Be) (E (c0 Gd) (E (c0 C7) (E (c0 J8) (E (c0 G6) (E (c0 Ag) (E (c0 Wv) (E (c0 Ad) (E (c0 w8) (E (c0 C4) (E (c0 G9) (E (c0 Xv) (E (c0 Bd) (E (c0 V0) (E (c0 Gh) (E (c0 A9) (E (c0 G5) (E (c0 r6) a5)))))))))))))))))))) kC))))))))))))))))))
lemma Gi:U km dr 10:=k7 (c8 fw (O (H mK)) (c4 (b8 rH (H (H lN))) (E (a7 lT J3) (E J4 (E (a7 lT N8) (E (a7 lT Ba) (E (a7 lT Ao) (E (a3 3581 y8) (E (a3 3581 p8) a5))))))) (G (H r4))) (c7 (N (F mK)) (c4 (b8 rH (F (H lN))) (E J3 (E (a3 4093 u8) (E N8 (E Ba (E Ao (E (a3 4093 y8) (E (a3 4093 p8) a5))))))) (I (H r4)))))
lemma Xw:U ny ed 8:=Y (N (G oE)) Ba
lemma H0:d0 nz 8:=d9 (Y (O (G oE)) (c0 p7))
lemma Gj:d0 14110773 6:=d9 (Y (N (I oE)) (c0 A7))
lemma Xx:d0 13634868 4:=d9 (Y (O (I oE)) (c0 F1))
lemma H1:d0 lr 9:=d9 (k7 (c8 4032 lV (c4 (O (O (I D0))) (E (a3 4093 p7) (E (a3 4093 Gh) (E (a3 4093 Gj) (E (a3 4093 Fl) (E (a3 4093 Xx) a5))))) (H (H r4))) (c7 (N (H oE)) (c4 (N (H D0)) (E (c0 p7) (E (c0 Gh) (E (c0 Gj) (E (c0 Fl) (E (c0 Xx) a5))))) (F (H r4))))))
lemma Xy:U zd dq 8:=Y (O (F oE)) Vw
lemma J9:d0 pb 7:=d9 (Y (N (G oF)) (c0 u8))
lemma K0:d0 oz 8:=d9 (Y (O (G oF)) (c0 p7))
lemma K1:d0 pa 6:=d9 (Y (N (I oF)) (c0 q1))
set_option maxHeartbeats 0 in
lemma kD:a6 og uu wd gj gv 0x9628a28a2 9 [] To dx=AC:=by decide +kernel
lemma O5:d0 gg 10:=d9 (k7 (c8 fm pY (c4 (b8 q3G (H (G lO))) (E (Y (O (I oF)) O2) (E Xi a5)) (H (G r5))) (c7 q44 (c8 fw (O mU) (c4 (b8 q3G (F (G lO))) (E (Y (N (H oF)) o4) (E Ab (E (Y (O (H oF)) o4) a5))) (F (G r5))) (c7 qQ (c8 fr qG (p6 [fw,fm] (q46 (by decide) (Fk))) (c7 (N (H mK)) (c8 fv nD (c4 (b8 q3G (G (I lO))) (E Ai a5) (G (I r5))) (c7 (O (I mK)) (c8 fl mI (c4 (b8 q3G (I (I lO))) (E Vy a5) (I (I r5))) (c7 (O (H oG)) (c8 ft qL (c4 (b8 q3G (H (I lO))) (E Xw a5) (H (I r5))) (c7 (N (H oG)) (c8 fp rC (c4 (b8 q3G (F (I lO))) (E (Y (N (G oG)) (d5 (N (F D0)) (E (a3 4063 (d9 (Y (N (F oF)) (c0 q1)))) (E (a3 4063 Xv) (E (a3 4063 Bd) (E (a3 4063 V0) (E (Y (O (F oF)) (d5 (O (H D0)) (E (a3 4087 Bj) a5) (F (I r5)))) (E (a3 4063 Xo) a5)))))) kD)) a5) (G (H r5))) (c7 (O (I oG)) (c8 63 nC (c4 (b8 q3G (G (H lO))) (E (a3 4094 T7) (E (a3 4094 C4) (E (a3 4094 E8) (E (a3 4094 A9) (E (a3 4094 r6) (E Xy a5)))))) (I (H r5))) (c7 (N (I oG)) (c8 4032 lV (c4 (b8 q3G (I (H lO))) (E (a3 4093 T7) (E (a3 4093 C4) (E (a3 4093 E8) (E (a3 4093 A9) (E (a3 4093 r6) a5))))) (H (H r5))) (c7 (O (G oG)) (c4 (b8 q3G (H (H lO))) (E (c0 T7) (E (c0 C4) (E (c0 E8) (E (c0 A9) (E (c0 r6) a5))))) (F (H r5))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma kE:a6 gn ma md gc mo xy 12 [63,4032,ga,ft,fl,fv,fr,fu,fw,fm] Tx a4=AC:=by decide +kernel
abbrev Jo:=n5 c6 jo Ua (B 4095)
abbrev hX:=R8 c6 jo jy fq ij
abbrev Ei:List g8:=[⟨0,Nat.sub ox (g0 Jo),Jo⟩]
abbrev A6:=Ei.flatMap (fun s=>u4 c6 fq ij 13 (AC,s))
abbrev A5:=Z5 c6 jo jy fq ij 13
set_option maxHeartbeats 0 in
lemma gO:(A6.take 2).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gP:((A6.drop 2).take 6).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gQ:((A6.drop 8).take 2).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gR:((A6.drop 10).take 6).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:((A6.drop 16).take 4).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gT:((A6.drop 20).take 9).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gU:((A6.drop 29).take 7).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gV:((A6.drop 36).take 5).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gW:((A6.drop 41).take 2).all (A5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gX:(A6.drop 43).all (A5)=AC:=by decide +kernel
lemma hQ:A6.all (A5)=AC:=V5 gO (n1 gP (n1 gQ (n1 gR (n1 gS (n1 gT (n1 gU (n1 gV (n1 gW gX))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kF:Ei.all (hX 14)=AC:=Bx c6 jo jy fq ij 11 Ei (by decide +kernel) hQ
lemma q3r:Z c6 (B 4095) 14 (B 4095):=V9 (b8 qC iA) (E (a3 4095 Ft) (E (a3 4095 Xb) (E (a3 4095 (d9 (Y (N (I oC)) (c0 Ws)))) (E (a3 4095 Xu) (E (a3 4095 q2m) (E (a3 4095 (d9 (k7 (c8 fl mI (c4 (b8 lS (I (H lN))) (E Wm (E Fw a5)) (F (I r4))) (c7 mT (c8 ft qL (c4 (b8 lS (G (F lN))) (E (Y (O (F mK)) Gi) (E Fr (E Xw (E (a3 4087 H0) (E (a3 4087 H1) (E (a3 4087 E8) (E (Y (O (H oE)) J3) a5))))))) (G (F r4))) (c7 (O (H mB)) (c8 ga nE (c4 (b8 lS (I (F lN))) (E Fs (E x0 a5)) (I (F r4))) (c7 (N (H mB)) (c8 4032 lV (c8 fm (O rD) (c4 (b8 lS (H (F lN))) (E (a7 kH J3) (E (a7 kH Gi) (E (a3 2045 w9) (E (a3 2045 p7) (E (a7 kH T5) (E (a7 kH O3) (E (a3 2045 C5) (E Vq a5)))))))) (H (F r4))) (c7 (N (F oE)) (c4 (b8 lS (F (F lN))) (E J3 (E Gi (E (a3 4093 w9) (E (a3 4093 p7) (E T5 (E O3 (E (a3 4093 C5) a5))))))) (F (F r4))))) (c7 (O (I mB)) (c8 63 nC (c4 (b8 lS (G (G lO))) (E Ak (E Fq (E Xy (E (a3 4094 C9) (E (a3 4094 H1) (E (a3 4094 Gj) a5)))))) (G (G r5))) (c7 (N (H K2)) (c8 fr qG (c4 (b8 lS (I (G lO))) (E (a3 3967 J9) (E (a3 3967 u8) (E (a3 3967 w9) (E (a3 3967 K0) (E (a3 3967 H0) (E (a3 3967 C9) (E (a3 3967 p7) (E (a3 3967 H1) (E Fk (E (a3 3967 A8) (E (a3 3967 y8) (E (a3 3967 G9) (E (a3 3967 K1) (E (a3 3967 A9) (E (a3 3967 C5) (E (a3 3967 r6) (E (a3 3967 A7) a5))))))))))))))))) (I (G r5))) (c7 (O (I K2)) (c8 fw (O mU) (c4 (b8 lS (F (H lO))) (E (a3 3583 J9) (E (a3 3583 u8) (E (a3 3583 w9) (E (a3 3583 K0) (E (a3 3583 H0) (E (a3 3583 C9) (E (a3 3583 p7) (E (a3 3583 H1) (E (a3 3583 O5) (E (a3 3583 A8) (E (a3 3583 y8) (E (a3 3583 G9) (E (a3 3583 K1) (E (a3 3583 A9) (E (a3 3583 C5) (E (a3 3583 r6) (E (a3 3583 A7) (E Xm a5)))))))))))))))))) (G (F r5))) (c7 (N (I K2)) (c8 fm pY (c4 (b8 lS (G (F lO))) (E (a3 2047 J9) (E (a3 2047 u8) (E (a3 2047 w9) (E (a3 2047 K0) (E (a3 2047 H0) (E (a3 2047 C9) (E (a3 2047 p7) (E (a3 2047 H1) (E (a3 2047 O5) (E (a3 2047 A8) (E (a3 2047 y8) (E (a3 2047 G9) (E (a3 2047 K1) (E (a3 2047 A9) (E (a3 2047 C5) (E (a3 2047 r6) (E (a3 2047 A7) (E Xk (E Wk a5))))))))))))))))))) (I (F r5))) (c7 (G K2) (c8 fu (O mJ) (c4 (b8 lS (I (F lO))) (E (a3 3839 J9) (E (a3 3839 u8) (E (a3 3839 w9) (E (a3 3839 K0) (E (a3 3839 H0) (E (a3 3839 C9) (E (a3 3839 p7) (E (a3 3839 H1) (E (a3 3839 O5) (E (a3 3839 A8) (E (a3 3839 y8) (E (a3 3839 G9) (E (a3 3839 K1) (E (a3 3839 A9) (E (a3 3839 C5) (E (a3 3839 r6) (E (a3 3839 A7) (E Xs a5)))))))))))))))))) (H (F r5))) (c7 (O (F oG)) (c8 fv nD (c4 (b8 lS (H (F lO))) (E (a3 4031 J9) (E (a3 4031 u8) (E (a3 4031 w9) (E (a3 4031 K0) (E (a3 4031 H0) (E (a3 4031 C9) (E (a3 4031 p7) (E (a3 4031 H1) (E (a3 4031 O5) (E (a3 4031 A8) (E (a3 4031 y8) (E (a3 4031 G9) (E (a3 4031 K1) (E (a3 4031 A9) (E (a3 4031 C5) (E (a3 4031 r6) (E (a3 4031 A7) (E Wj (E Vj a5))))))))))))))))))) (F (F r5))) (c7 (N (F oG)) (c4 (b8 lS (F (F lO))) (E (c0 J9) (E (c0 u8) (E (c0 w9) (E (c0 K0) (E (c0 H0) (E (c0 C9) (E (c0 p7) (E (c0 H1) (E (c0 O5) (E (c0 A8) (E (c0 y8) (E (c0 G9) (E (c0 K1) (E (c0 A9) (E (c0 C5) (E (c0 r6) (E (c0 A7) a5))))))))))))))))) kE)))))))))))))))))))))))) (E (a3 4095 O4) (E (a3 4095 Ax) (E (a3 4095 U6) (E (a3 4095 G8) (E (a3 4095 G7) (E (a3 4095 J9) (E (a3 4095 Bb) (E (a3 4095 Bc) (E (a3 4095 J7) (E (a3 4095 Fo) (E (a3 4095 Be) (E (a3 4095 Gd) (E (a3 4095 C7) (E (a3 4095 w9) (E (a3 4095 H0) (E (a3 4095 Fm) (E (a3 4095 p7) (E (a3 4095 (d9 (Y (O (H K2)) (c0 Gg)))) (E (a3 4095 (d9 (k7 (c8 ga nE (c4 (N (O (F D0))) (E Wz a5) (N Ub)) (c7 (N (I lR)) (c4 (O (O (F D0))) (E (c0 w9) a5) (O Ub))))))) (E (a3 4095 O5) (E (a3 4095 Fu) (E (a3 4095 Es) (E (a3 4095 y8) (E (a3 4095 (d9 (Y (N (F K2)) (c0 A7)))) (E (a3 4095 (d9 (Y (O (F K2)) (c0 Xu)))) (E (a3 4095 A9) (E (a3 4095 K1) (E (a3 4095 G5) (E (a3 4095 Gf) (E (a3 4095 J1) (E (a3 4095 K0) (E (a3 4095 C9) a5)))))))))))))))))))))))))))))))))))))) kF
abbrev fB:List ℕ:=[3935,3999,3039,2015,3551,3807,4063,3951,4015,3055,2031,3567,3823,4079,3963,4027,3067,2043,3579,3835,4091,3966,4030,3070,2046,3582,3838,4094,3959,4023,3063,2039,3575,3831,4087,3965,4029,3069,2045,3581,3837,4093,3967,4031,3071,2047,3583,3839,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:d6 c6 g6 jy fq 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:(A3 fq 0 0 14 [] c6 (n5 c6 g6 [] a4)).all (fun s=>fB.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dZ:d0 c6 14:=dV fF g5 dT (E (g9 g5 h7 (N (I lW)) Zb) (E (g9 g5 h7 (O (H mL)) (a7 (N (F mL)) U9)) (E (g9 g5 h7 (O (F mL)) (a7 (N (G mM)) U9)) (E (g9 g5 h7 (O (G mM)) (a7 (N (I mM)) U9)) (E (g9 g5 h7 (N (I mN)) (d5 (N (H oS)) (E (Y (O (G mN)) (d5 (O (I oS)) (E (Y (O (I mM)) s0) (E Zd (E (a7 (N (G mN)) (Y (N (F mM)) Ze)) (E (a7 (N (G mN)) Gv) (E (a3 3551 V0) a5))))) q3u)) a5) (F (H r7)))) (E (g9 g5 h7 (O (I mN)) (a7 (N (H mN)) U9)) (E (g9 g5 h7 (O (H mN)) U9) (E (g9 g5 h7 (N (I pN)) Go) (E (g9 g5 h7 (N (G mQ)) (a7 (O (G mQ)) S9)) (E (g9 g5 h7 (N (I mQ)) (a7 (O (I mQ)) S9)) (E (g9 g5 h7 (N (H mQ)) (a7 (O (H mQ)) S9)) (E (g9 g5 h7 (N (F lP)) (d5 (b8 mY (F (H lA))) (E (d5 (O (I oW)) (E (Y (O (I lP)) Em) (E (a7 qR En) (E Em (E Uj (E Ui (E (a3 3567 y8) (E (a7 qS Ac) a5))))))) iD) a5) (I (G r8)))) (E (g9 g5 h7 (O (F lP)) (a7 (N (G oH)) S9)) (E (g9 g5 h7 (O (G oH)) (d5 (N (H oW)) (E S9 a5) (H (G r8)))) (E (g9 g5 h7 (N (I oH)) Zq) (E (g9 g5 h7 (O (I oH)) (a7 mP N5)) (E (g9 g5 h7 (N (H oH)) (a7 (O (H oH)) Bi)) (E (g9 g5 h7 (N (F oH)) (a7 kS N5)) (E (g9 g5 h7 (O (F oH)) (a7 kV N5)) (E (g9 g5 h7 (N (G nJ)) (a7 mE N5)) (E (g9 g5 h7 (O (G nJ)) N5) (E (g9 g5 h7 (N (I mG)) (a7 (O (I mG)) Ah)) (E (g9 g5 h7 (N (H mH)) (a7 (O (H mH)) T1)) (E (g9 g5 h7 (N (F mH)) (a7 (O (F mH)) Bi)) (E (g9 g5 h7 (N (G oP)) (a7 q49 Ah)) (E (g9 g5 h7 (O (G mR)) (d5 (N (G oZ)) (E Er (E (d5 (O (I oY)) (E (a7 q40 T2) (E (Y (N (I oP)) (d5 (N (I oY)) (E (a7 q40 Et) a5) (H (I u9)))) (E (a7 q40 (Y (O (I oP)) Et)) (E (a7 q40 (Y (N (H oP)) Et)) a5)))) iJ) (E (a7 q40 Ak) (E (a7 (N (G mR)) Ev) (E (a7 (N (G mR)) J2) (E (a7 q40 Eu) (E (a7 q40 N6) a5))))))) iL)) (E (g9 g5 h7 (N (I mR)) (a7 (O (I mR)) Ah)) (E (g9 g5 h7 (N (H mR)) Ah) (E (g9 g5 h7 (N (H kY)) (a7 (O (H kY)) As)) (E (g9 g5 h7 (N (F kY)) (a7 (O (F kY)) T1)) (E (g9 g5 h7 (N (G nP)) (a7 pU As)) (E (g9 g5 h7 (O (G nP)) Vc) (E (g9 g5 h7 (N (F nP)) (Y (O (H nP)) Vp)) (E (g9 g5 h7 (O (F nP)) (a7 (N (G nQ)) As)) (E (g9 g5 h7 (O (G nQ)) As) (E (g9 g5 h7 (N (I nQ)) Vd) (E (g9 g5 h7 (O (I nQ)) (a7 q3V T1)) (E (g9 g5 h7 (N (H nQ)) (a7 oJ Ar)) (E (g9 g5 h7 (O (F nQ)) (d5 (O (I pA)) (E (d5 (N (I pA)) (E An (E Vq (E (a7 kH Am) (E (a7 nO Af) (E (a7 nO Uz) (E (a7 nO T4) (E (a7 kH At) (E (a7 kH T5) (E (a7 kH O3) a5))))))))) iU) a5) (H (G r9)))) (E (g9 g5 h7 (N (G pB)) Vp) (E (g9 g5 h7 (O (G pB)) (a7 kT Ar)) (E (g9 g5 h7 (N (I pB)) Ar) (E (V9 (b8 qC (H (I lG))) (E (Y (O (I pB)) U0) (E Vr (E (k7 (c8 fs (O nR) (c4 (b8 nF (F (H lE))) (E (Y (O (H pB)) J4) a5) (F (G r9))) (c7 oL (c8 fl (N nR) (c4 (b8 nF (G (F lE))) (E Vt a5) (I (I r9))) (c7 qX (c8 ga pL (c4 (b8 nF (I (F lE))) (E Vu a5) (H (I r9))) (c7 (O (H q3H)) (c8 4032 nB (c4 (b8 nF (H (F lE))) (E Ff a5) (F (I r9))) (c7 (O (I q3H)) (c4 (b8 nF (G (G lF))) (E (Y (O (I pC)) h9) (E Zg (E (a3 3967 E9) (E (a3 3967 G8) (E (Y (N (G q3H)) Vw) (E (a3 3967 U2) a5)))))) iW)))))))))) (E (d5 (N (F pA)) (E Vx a5) (I (H r9))) (E (Y (O (G pD)) (d5 (b8 rH (I (G lF))) (E Vx a5) (H (H r9)))) (E Fk (E (a3 3967 J7) (E (a3 3967 Fo) (E (Y (N (G nT)) Fp) (E Fp (E (a3 3967 w9) (E (k7 (c8 63 rB (c4 (b8 mZ (G (G lG))) (E (Y (O (G pF)) (d5 (O (F pE)) (E (a3 2045 J8) (E (a3 2045 G6) a5)) (G (F t0)))) a5) (I (F t0))) (c7 (O (F q3D)) (c8 fl (N nR) (c4 (b8 mZ (I (G lG))) (E (a7 qO (Y (O (I pF)) (d5 (N (G pG)) (E (Y (N (I pF)) O2) a5) (H (F t0))))) a5) (F (F t0))) (c7 (O (I pK)) (c8 4032 nB (c4 (b8 mZ (H (G lG))) (E (d5 (N (I pG)) (E (Y (O (H pF)) (d5 (O (G pG)) (E (a3 3582 (d9 (Y (N (H pF)) (c0 l6)))) a5) (G (G t1)))) a5) (I (G t1))) a5) (H (G t1))) (c7 (N (I pK)) (c8 fs (O nR) (c4 (b8 mZ (F (G lG))) (E (a7 pS (Y (N (F pF)) Ze)) a5) (F (G t1))) (c7 (O (G pK)) (c8 ft pV (c4 (b8 mZ (G (I lG))) (E (Y (O (F pF)) (d5 (O (I pG)) (E (a3 3965 w8) a5) (G (I t1)))) a5) (I (I t1))) (c7 (N (G pK)) (c4 (b8 mZ (I (I lG))) (E (a3 3967 w8) a5) (H (I t1)))))))))))))) (E (Y (N (H pK)) m9) (E Zh (E Bk (E (Y (O (H pK)) h9) (E (Y (N (F pK)) m8) (E Wh (E (Y (O (F pK)) m8) (E Fj (E (Y (N (G pH)) (d5 (N (H pG)) (E m9 a5) (F (I t1)))) (E (a3 3967 G6) a5)))))))))))))))))))))) jC) (E (g9 g5 h7 (O (G pH)) Wj) (E (g9 g5 h7 (N (I pH)) Bi) (E (V9 (b8 qC (H (F lJ))) (E Wk (E (a3 2047 Ft) (E (a3 2047 Xb) (E (Y (O (G mA)) Ep) (E (k7 (c8 fl qB (c4 (b8 mY (H (H lI))) (E (Y (N (I mA)) Fh) a5) (F (H t5))) (c7 mT (c8 ga pZ (p6 [fl] (a7 kS (d5 (b8 mY (F (H lI))) (E (Y (O (I mA)) Vh) (E (d5 (N (H pI)) (E (Y (N (H mA)) H2) (E (Y (O (H mA)) m4) (E Xc (E (Y (O (F mA)) m9) (E Xd a5))))) (G (F t5))) a5)) (I (F t5))))) (c7 qM (c8 fs rE (c4 (b8 mY (G (F lI))) (E (a7 (N (I mM)) (Y (O (G nZ)) (d5 (O (H pI)) (E F0 a5) (H (F t5))))) a5) (F (F t5))) (c7 (N (G mV)) (c8 4032 oN (c4 (b8 mY (I (F lI))) (E Xe a5) (G (G q8))) (c7 (O (I q3H)) (c4 (b8 mY (H (F lI))) (E (Y (O (H nZ)) y9) (E Ay (E Fy (E T4 (E (a3 2047 Xf) (E (a3 2047 Fz) a5)))))) jL)))))))))) (E (k7 (c8 ft qA (c4 (b8 q3X (G (G lJ))) (E (a3 2039 p7) (E (a7 lU Xg) (E (a7 lU Xh) (E (a7 lU Gt) (E (a7 lU (Y (O (I mV)) (d5 (O (F pI)) (E m8 a5) (H (G q8))))) (E (a3 2039 E8) (E (a3 2039 Az) (E (a3 2039 Es) (E (a7 lU Bn) a5))))))))) jM) (c7 (O (G mW)) (c8 4032 oN (c4 (b8 q3X (I (G lJ))) (E We a5) (F (G q8))) (c7 (N (G mW)) (c8 ga pZ (c4 (b8 q3X (H (G lJ))) (E (a7 kS x0) a5) (G (I q8))) (c7 (O (F mV)) (c8 63 (O (H mV)) (p6 [4032,ga,ft] (a7 q49 Ak)) (c7 (N (F mV)) (c4 (b8 q3X (F (G lJ))) (E (a3 2047 p7) (E Xg (E Xh (E Bn (E Vb (E (a3 2047 C4) (E (a3 2047 E8) (E (a3 2047 C5) a5)))))))) jN)))))))))) (E Xj (E (Y (N (F mB)) y9) (E Af (E Un (E (a3 2047 O4) (E Ay (E (Y (O (F mB)) O2) (E (Y (N (G oA)) Fp) (E (a3 2047 Ga) (E (a3 2047 Fv) (E (a3 2047 w9) (E Xk (E (k7 (c8 fs rE (c4 (b8 rI (I (H lJ))) (E Wu a5) (H (H q8))) (c7 oL (c8 fl qB (c4 (b8 rI (H (H lJ))) (E Wt a5) (F (H q8))) (c7 qX (c8 ft qA (c4 (b8 rI (F (H lJ))) (E Ez a5) (G (F q8))) (c7 (O (H oA)) (c8 4032 oN (c4 (b8 rI (G (F lJ))) (E An a5) (I (F q8))) (c7 (N (H oA)) (c4 (b8 rI (I (F lJ))) (E (a3 2047 J7) (E (a3 2047 Ga) (E T4 (E Fa (E (a3 2047 Gb) (E (a3 2047 U7) a5)))))) jP)))))))))) a5))))))))))))))))))) jQ) (E (V9 (b8 qC (F (I lM))) (E En (E (k7 (c8 fl (O (H lL)) (c4 (b8 nF (F (F lJ))) (E Wa a5) (H (F q8))) (c7 mT (c8 ga rF (c4 (b8 nF (G (G lK))) (E (d5 (N (I pJ)) (E (Y (N (G oI)) (d5 (O (G pJ)) (E (a7 (O (F oA)) (Y (N (F oA)) Fx)) a5) (F (F q8)))) a5) (G (G q9))) a5) (I (G q9))) (c7 qM (c8 4032 rG (c4 (b8 nF (H (G lK))) (E (Y (O (I oI)) (d5 (b8 pW (I (G lK))) (E (a3 3070 (d9 (Y (O (G oI)) (c0 C8)))) (E (a3 3070 C8) (E (a7 (N (I oI)) Fq) a5))) jR)) a5) (H (G q9))) (c7 (N (H q42)) (c8 fs (N (I lL)) (c4 (b8 nF (G (I lK))) (E (Y (N (H oI)) (d5 (b8 pW (F (G lK))) (E (a7 pU Wi) (E (a3 3063 U4) (E (a7 pU Fr) a5))) jS)) a5) (F (G q9))) (c7 (O (I q42)) (c4 (b8 nF (H (I lK))) (E (a3 3583 (d9 (Y (O (H oI)) (c0 w9)))) (E (Y (N (F oI)) Ba) (E (a3 3583 (d9 (Y (O (F oI)) (c0 Fm)))) (E Vz (E (a3 3583 Xf) (E (a3 3583 A8) (E (Y (N (G lL)) Gc) (E (a3 3583 Xa) (E (a3 3583 (d9 (Y (O (G lL)) (c0 q1)))) a5))))))))) jT)))))))))) (E (a3 3583 Ft) (E Xm (E Xp (E Ab (E (Y (O (G mX)) J2) (E (Y (N (I mX)) J2) (E (a3 3583 (n8 (O (G D0)) (E Ax (E Ga (E Gb (E Xq (E Xr (E Gf (E (d9 (Y (N (F mX)) (c0 F1))) a5))))))) jY)) (E (Y (O (F mX)) Gc) (E (a3 3583 A8) (E (a3 3583 Az) (E (a3 3583 Xq) (E (a3 3583 Fo) (E (a3 3583 r6) (E (a3 3583 Gf) (E (a3 3583 Xr) (E (a3 3583 Fz) a5)))))))))))))))))) jZ) (E (g9 g5 h7 (O (G oC)) Xs) (E q3r a5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Dp g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(18037008739:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k6 c6 (Gk c6) (g7 E1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp fH i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g7 E1 i=0
      . exact Or.inl hx0
      . by_cases hx1:g7 E1 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (eD Jg (Nat.le_of_not_lt h))
 have hfin:g7 (R6 C.gates E1) C.output=g6:=by
  rw [← fG,g7,eM,List.map_map]
  congr 1;unfold E1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=Q2 (nu2:=1) (eN C.gates hF P6.1 P6.2.1 12 E1 (Gk c6) Jg fZ hinv C.output hfin) hs (by rw [aJ];exact hN)
 rw [← P6.2.2] at hb
 exact dZ hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem hH (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (18037008739:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125024__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ds:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,8]⟩,⟨.or,[4,5]⟩,⟨.and,[1,11]⟩,⟨.or,[12,14]⟩,⟨.or,[6,13]⟩,⟨.or,[5,10]⟩,⟨.or,[0,16]⟩,⟨.or,[9,12]⟩,⟨.and,[18,19]⟩,⟨.or,[15,18]⟩,⟨.or,[17,20]⟩,⟨.not,[22]⟩,⟨.and,[10,13]⟩,⟨.or,[23,24]⟩,⟨.and,[21,25]⟩],26⟩
theorem hE:PEqualNP.MetaComplexity.FanInTwo Ds:=by
 intro g hg
 simp only [Ds,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125024__k15_aux
open PEqualNP.Outside.V_meta_125024__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125024__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18037008739 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18037008739 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ds, hE, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => hH C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
