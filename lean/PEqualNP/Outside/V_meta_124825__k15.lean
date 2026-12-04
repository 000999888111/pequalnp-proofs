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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-RevTail).
-/
namespace PEqualNP.Outside.V_meta_124825__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, and_self → BP, or_eq_false_iff → BQ, toNat_true → BR, or_true → CD
open List renaming rec → AD, singleton_append → AF, toFinset_cons → AH, range → AI, eq_nil_of_length_eq_zero → AJ, reverse_append → AL, append_nil → AN, reverse_perm → AO, reverse_reverse → AQ, any_map → AV, Perm → AW, any_eq_false → AX, getD_cons_zero → BC, getD_cons_succ → BD, map_append → BF, append_of_mem → BG, getElem?_eq_none → BJ, mem_append_right → BK, mem_flatMap → BL, filter_cons → BM, reverse_nil → BN, perm_middle → BO, reverse → BU, mem_singleton → BW, getElem?_map → CA
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AP, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BB, testBit_shiftRight → BH, le_succ_of_le → BX, pow_mul → BY, zero_or → BZ, xor_assoc → CB, mul → CC, pow → CE
open Finset renaming insert_eq_of_mem → AK, disjoint_empty_right → AM, union_subset_union_right → AR, mem_image_of_mem → AU, filter_insert → AY, singleton_injective → AZ, mem_union → BA, empty_subset → BE, insert_erase → BS, notMem_empty → BT, insert_comm → BV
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
def l4:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l4 k (nu - 1) (insert z av))
def n5:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n5 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n5 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n5 u (un - 1) (insert z d) av)
def Ky (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Ky bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j1:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r4 bop uop AB s z s'/\j1 nu zs s') \/
   (0 < nu/\r4 bop uop AC s z s'/\j1 (nu - 1) zs s')
variable {bop uop goal}
lemma F5 {k d nu2:ℕ} {av:ad α} (h:l4 bop uop goal k d av) (f:d<=nu2) :
  l4 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma V8 {k n d nu2:ℕ} {av:ad α} (h:l4 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l4 bop uop goal n nu2 av:=by
 have h1:l4 bop uop goal k nu2 av:=F5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma I3 {k nu:ℕ} {av1 av2:ad α} (h:l4 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Bf {u un:ℕ} {d av1 av2:ad α}
  (h:n5 bop uop u un d av1) (f:av2 ⊆ av1):n5 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Jl {u un m mn:ℕ} {d av:ad α}
  (hr:n5 bop uop u un d av) (hb:l4 bop uop goal m mn av) :
  l4 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using F5 (I3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Iw {u un:ℕ} {d av:ad α} (h:n5 bop uop u un d av) :
 n5 bop uop (u+1) un d av:=inl h
lemma Iy {u un:ℕ} {d av:ad α} (h:n5 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n5 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Iz {u un:ℕ} {d av:ad α} (h:n5 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n5 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AG un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Iu {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n5 bop uop u un h s) (hs:r4 bop uop isU s z s') :
  n5 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Bf (Iy hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Bf (Iz hr ha hz) (ce z e)
lemma Iv {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j1 bop uop goal d zs s) (g:d<=nu2) :
  j1 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Jj {k nu:ℕ} {av:ad α} (h:l4 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j1 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BX e,t,sub,Iv i (by omega)⟩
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
lemma Im {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) :
  l4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact de goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,I3 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,I3 hb f⟩)
lemma o9 {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma cI (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma cJ (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Bl (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o9 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o9 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def N1 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Ky bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def o2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (N1 bop uop AB ls s z s'/\o2 nu z zs s') \/
   (0 < nu/\N1 bop uop AC ls s z s'/\o2 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:o2 bop uop goal nu ls zs s) :
  j1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma cP {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:o2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  o2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o9 (o6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o9 (o6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma dY {k j:ac} {s0 s1 i9:ad ℕ} {z1 z2:ℕ}
  (h1:r4 bop uop k s0 z1 s1) (h2:r4 bop uop j s1 z2 i9)
  (v:¬ N1 bop uop j z1 s1 z2 i9) :
  (∃ s' ⊆ s0,r4 bop uop k s' z1 i9) \/
  (z2 < z1/\∃ sm,r4 bop uop j s0 z2 sm/\r4 bop uop k sm z1 i9):=by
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
   . rw[hs0,d];exact AR cr
   . intro hm;exact i (hs0 ▸ (AR (d ▸ cr)) hm)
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
     . exact i (hs0 ▸ (AR (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,BV]
def J3:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J3 xs ys)
 | _,_=>False
lemma cO (d:W ℕ) {xs ys:W ℕ} (h:J3 xs ys) :
  J3 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma eL:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ J3 ys xs:=by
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
def t5 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r4 bop uop AB s0 z sm/\t5 bop uop un zs sm s) \/
   (0 < un/\r4 bop uop AC s0 z sm/\t5 bop uop (un - 1) zs sm s)
lemma dF {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i9:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:t5 bop uop u2 q s1 i9) :
  t5 bop uop (u1+u2) (p++q) s0 i9:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma dZ {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i9:ad ℕ} {z:ℕ}
  (h1:t5 bop uop un p s0 s1) (h2:r4 bop uop isU s1 z i9) :
  t5 bop uop (un+isU.toNat) (p++[z]) s0 i9:=by
 apply dF h1
 cases isU with
 | false=>exact ⟨i9,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i9,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma bY {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:j1 bop uop goal u2 q s1) :
  j1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma cL {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:t5 bop uop un p s0 s) :
  n5 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i9:ad ℕ),
   n5 bop uop u un0 e s1->t5 bop uop un1 p s1 i9 ->
   n5 bop uop (u+p.length) (un0+un1) e i9:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i9 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i9 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Iu hr i;have d:=ih (u+1) un0 un1 sm i9 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Iu hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i9 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma cE:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  t5 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\t5 bop uop d L f e/\r4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AB,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AC,0,f,by simp only[BR];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AG _,l,by simpa using i⟩⟩,k⟩
lemma dD {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j1 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j1 bop uop goal m ys s')->¬ J3 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   t5 bop uop h l s0 s ->
   j1 bop uop goal f k s ->
   o2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r4 bop uop n s z2 d ->
    j1 bop uop goal i k d ->
    N1 bop uop n (l.getLastD 0) s z2 d /\
    o2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:N1 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg BU zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      cE prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases dY zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n5 bop uop prev_rev.reverse.length zf ze s' :=
        Bf (cL hs0 u) hs'sub
       have w:j1 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BR];omega,o,by simpa using e⟩⟩
       have zr:l4 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Im w
       have zi:l4 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        F5 (Jl zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Jj zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j1 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j1 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BR];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BR];omega,zc,by simpa using h1⟩⟩
       have zh:j1 bop uop goal m ys s0 :=
        Iv (bY u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:J3 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact cO prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':t5 bop uop (h+n.toNat) (l++[z2]) s0 d:=dZ x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma eB {k nu:ℕ} {g:ad ℕ} (h:l4 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,o2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Jj h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j1 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j1 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  eL t (fun xs=>∃ s ⊆ g,j1 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=dD hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma gF {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma gR {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Bb {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC :=
 gF L f c h1 h2
lemma x5 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC :=
 gR L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma gH {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma T8 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Kr {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i4 (a b:ℕ):land a b=a&&&b:=rfl
lemma h8 (a b:ℕ):lor a b=a|||b:=rfl
lemma v4 (a b:ℕ):xor a b=a^^^b:=rfl
lemma h9 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by
 cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma W2 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p6 (x:ℕ):c5 x 0=x % 64:=by rw[W2];simp
lemma p5 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by
 rw[W2,W2,Nat.div_div_eq_div_mul,cn,co]
lemma v8 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p7 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,au,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Bi:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l+c5 y l < 64) ->
  x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p6] using d 0 (AG L)
  have e:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l hl=>by
   simpa[p5] using d (l+1) (BB hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p6,p6,p6,g]
    | succ l=>rw[p5,p5,p5,h];exact f l (dd hl)
lemma m2:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 y l<=c5 x l) ->
  x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p6] using g 0 (AG L)
  have d:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l hl=>by
   simpa[p5] using g (l+1) (BB hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p6] using h 0 (AG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p5] using h (l+1) (BB hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p6,p6,p6,f]
  | succ l=>rw[p5,p5,p5,i];exact e l (dd hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l6 K rest
lemma v6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c5 x l):=by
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
       rw[ar,d,AS,AS]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AT,AT,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,AS,AS] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,AT,AT] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p6];exact h0
    | succ l=>rw[p5];exact i l (dd hl)
  . intro h;exact ⟨by simpa[p6] using h 0 (AG L),
     fun l hl=>by simpa[p5] using h (l+1) (BB hl)⟩
lemma U0 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l6 K d < 64^d.length /\
  ∀ l < d.length,c5 (l6 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l6;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p6];simp only[BC];omega
    | succ l =>
     rw[p5];have g:((32+K - p.2)+64*l6 K e)/64=l6 K e:=by omega
     rw[g];simpa[BD] using f l (dd hl)
lemma v5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Co {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma W8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma eT {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dP {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma eA {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma eU {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma fD {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o5 n
lemma Bt (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o5;rw[cn,co];omega
lemma M4 (L l:ℕ) (hl:l < L):c5 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o5
  cases l with
  | zero=>rw[p6];omega
  | succ l =>
   rw[p5];have d:(1+64*o5 L)/64=o5 L:=by omega
   rw[d];exact ih l (dd hl)
lemma cD (L:ℕ):f8 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 o5;rw[ih];omega
lemma dT (L:ℕ):shiftRight (f8 L) 5=o5 L:=by
 change (f8 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,cD];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma N4 (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,ay,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Jx {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Je:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p6] using d 0 (AG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p5] using d (l+1) (BB hl))
  omega
lemma fE {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma fQ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma I2 (a b:ℕ):a<=a|||b:=by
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
lemma M6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact I2 (a&&&b) a
lemma Bm (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact M6 b a
lemma Ci {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have d:a|||b=b:=by
  apply aw;intro r;rw[au]
  cases ha:a.testBit r
  . simp
  . simp[h r ha]
 rw[<- d];exact I2 a b
end BitPacked
section MaskOps
def f2 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ko (M a b:ℕ):f2 M a b=f2 M b a:=by
 simp[f2,bo,bl,Finset.pair_comm]
lemma t4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma u8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N2 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma D5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ja {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k9 M' av (a&&&M')) (hb:k9 M' av (b&&&M'))
  (hz:z ∈ f2 M a b) :
  k9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f2 M' a' b'):=by
 simp only[f2,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t4];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[u8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BZ];exact hb
       . rw[ha1,bl,D5 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,ct];exact inr (inr e)
         . rw[hb1,D5 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Jb {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  k9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[N2 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨de _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v7 (M' w:ℕ):g1 M' w=AC<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Ik {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j1 (f2 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,k9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=AC)).card<=zs.length /\
    l4 (f2 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=AB:=by
   cases h:g1 M' f
   . rfl
   . rcases (v7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=AC)=∅:=by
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
    have e:∀ w ∈ d,k9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=AC)).card <=
      (d.filter (fun w=>g1 M' w=AC)).card +
      (if g1 M' a=AC then 1 else 0)+(if g1 M' b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=AC))
      (d.filter (fun w=>g1 M' w=AC))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=AC)).card <=
       (if g1 M' a=AC then 1 else 0)+(if g1 M' b=AC then 1 else 0):=by
      rw[AY,Finset.filter_singleton];split_ifs
      . exact le_trans (cu _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=AC)).card =
      (d.filter (fun w=>g1 M' w=AC)).card+(if g1 M' z=AC then 1 else 0):=by
     rw[AY];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=AC->g1 M' b=AC->g1 M' z=AC:=by
     intro j l;rw[v7] at j l ⊢;simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[u8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=AC\/g1 M' b=AC\/g1 M' z=AC
    . have i:k9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v7 M' a).mp j with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u8,h0,BZ];exact p
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bo,bn,cm];exact p
           . rw[u8,h1,bl,D5 (by rw[bn,cm])];right;left;rfl
       . rcases (v7 M' b).mp l with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u8,h0,ct];exact k
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bn,cm];exact k
           . rw[u8,h1,D5 (by rw[bn,cm])];right;left;rfl
       . rcases (v7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=AB:=dg.mpr j;have hfb':g1 M' b=AB:=dg.mpr l;have hfz':g1 M' z=AB:=dg.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ja av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,v7,v7,N2 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- CB] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- CB] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=AC)).card <=
      (d.filter (fun w=>g1 M' w=AC)).card+(if g1 M' a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=AC then {a} else ∅)
      (d.filter (fun w=>g1 M' w=AC))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=AC)).card =
      (d.filter (fun w=>g1 M' w=AC)).card+(if g1 M' a=AC then 1 else 0):=by
     rw[AY,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=AC
    . have i:k9 M' av (z&&&M'):=by
       rcases (v7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,F5 hb' (by omega)⟩
    . rcases Jb z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,F5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k9 M' (insert (z&&&M') av) (w&&&M'):=by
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
def y6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*y6 l
lemma Cf (l:W ac) (i:ℕ):(y6 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[y6,Nat.testBit_zero,BC];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BD,<- ih i];congr 1;simp only[y6];cases b
   . simp
   . simp;omega
lemma X5 (w p:ℕ):beq (land w (CE 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.1)) 0)) d
def r7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.2)) 0)) d
lemma jL (d:W (ℕ×ℕ)) (w:ℕ):r9 d w=y6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (r9 tl w))) (CC 2 (r9 tl w)) (beq (land w (CE 2 pq.1)) 0)=_;rw[X5,ih,bL,y6];cases w.testBit pq.1<;>simp
lemma jK (d:W (ℕ×ℕ)) (w:ℕ):r7 d w=y6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (r7 tl w))) (CC 2 (r7 tl w)) (beq (land w (CE 2 pq.2)) 0)=_;rw[X5,ih,bL,y6];cases w.testBit pq.2<;>simp
lemma Jv {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by
 simp only[cx,CA];by_cases h:r < l.length<;>simp[h]
lemma u7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r9 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AB:=by
 rw[jL,Cf,Jv]
lemma u6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r7 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AB:=by
 rw[jK,Cf,Jv]
lemma gY (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a&&&b)=r9 d a&&&r9 d b:=by
 apply aw;intro r;rw[ar,u7,u7,u7];split_ifs<;>simp
lemma hY (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a|||b)=r9 d a|||r9 d b:=by
 apply aw;intro r;rw[au,u7,u7,u7];split_ifs<;>simp
lemma gW (d:W (ℕ×ℕ)) (a b:ℕ):r7 d (a&&&b)=r7 d a&&&r7 d b:=by
 apply aw;intro r;rw[ar,u6,u6,u6];split_ifs<;>simp
lemma hQ (d:W (ℕ×ℕ)) (a b:ℕ):r7 d (a|||b)=r7 d a|||r7 d b:=by
 apply aw;intro r;rw[au,u6,u6,u6];split_ifs<;>simp
lemma gZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AC) (a:ℕ) :
  r9 d (M^^^a)=(2^d.length - 1)^^^r9 d a:=by
 apply aw;intro r;rw[ay,ax,u7,u7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma gX {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AC) (a:ℕ) :
  r7 d (M^^^a)=(2^d.length - 1)^^^r7 d a:=by
 apply aw;intro r;rw[ay,ax,u6,u6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def N8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Cj (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Cj (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Cj (p,q)).map fun q=>(p,q))
lemma Bs (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ v3 M d cells<->pq ∈ N8 M d cells:=by
 simp only[v3,N8,bp,BL,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Cj (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ca (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ v3 M d cells,
   M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=by
 intro pq e;rw[Bs] at e;simp only[N8,BL,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i0 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive f5 where
 | nil:f5
 | cons:H->ℕ->ℕ->f5->f5
inductive f9 where
 | nil:f9
 | cons:H->ℕ->ℕ->ℕ->f9->f9
inductive d9 where
 | nil:d9
 | cons:H->ac->ℕ->ℕ->d9->d9
section FastEval
def z3 (n:ℕ) (f:ℕ->ac):ac:=f n
def S8 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j2 (n:ℕ) (f:ℕ->ac):z3 n f=f n:=rfl
lemma De {α:Type} (n:ℕ) (f:ℕ->α):S8 n f=f n:=rfl
lemma f0 (x y:ac):AA y AC x=(x||y):=by cases x<;>rfl
lemma G4 (x y:ac):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:ac} (h:AA AB t c=AC) :
 c=AC/\t=AC:=by cases c<;>simp_all
lemma f7 {c t:ac} (hc:c=AC) (ht:t=AC) :
 AA AB t c=AC:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def E4 (ls a s:ℕ):ac:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma hE (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=AC:=by
 unfold i3;simp only[h9];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma gM (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):E4 ls a s=AC:=by
 unfold E4;simp only[h9];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o7 (ls a b s:ℕ):i3 ls a b s=AC<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[h9]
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
def d6 (d:ac) (w:H):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def a8 (d:ac) (ws:W H):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (d6 d w) ih) ws
lemma y0 (d:ac):a8 d []=0:=rfl
lemma n2 (d:ac) (w:H) (ws:W H):a8 d (w::ws)=(d6 d w)|||a8 d ws:=rfl
lemma A7 (d:ac) (l1 l2:W H):a8 d (l1++l2)=a8 d l1|||a8 d l2:=by
 induction l1 with
 | nil=>simp[y0]
 | cons x xs ih=>simp[n2,ih,bk]
lemma z6 (d:ac) (l:W H):a8 d l.reverse=a8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,A7,ih,n2,n2,y0,ct,bl]
lemma l9 (d:ac) (ws:W H) (r:ℕ) :
  (a8 d ws).testBit r=ws.any (fun w=>(d6 d w).testBit r):=by
 induction ws with
 | nil=>simp[y0]
 | cons w ws ih=>simp[n2,ih]
def a7 (ws:W H):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c4 (ws:W H):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def J6 (d:ac):W H->W ℕ
 | []=>[]
 | _::tl =>
  let e:=J6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i9::_=>lor (d6 d w2) i9::e
  | _,[]=>[0]
lemma fU (d:ac):∀ ws:W H,
  J6 d ws=match ws with | []=>[] | _::tl=>a8 d tl::J6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J6
   simp only[ih];rfl
lemma g4 (ws:W H):a7 ws=a8 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a7 ws)=lor w.s0 (a8 AB ws);rw[ih]
lemma j3 (ws:W H):c4 ws=a8 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c4 ws)=lor w.s1 (a8 AC ws);rw[ih]
def i7:W H->ℕ
 | []=>0
 | w::tl=>lor w.tt (i7 tl)
lemma T3 {w:H} {ws:W H} (hm:w ∈ ws) {r:ℕ} (ht:w.tt.testBit r=AC) :
  (i7 ws).testBit r=AC:=by
 induction ws with
 | nil=>cases hm
 | cons x tl ih =>
  simp only[i7,h8,au,af];rcases aN.mp hm with rfl | d
  . exact inl ht
  . exact inr (ih d)
lemma Jp {w:H} {ws:W H} (hm:w ∈ ws):w.tt<=i7 ws :=
 Ci (fun _ ht=>T3 hm ht)
lemma eC {x:ℕ} {w:H} {ws:W H} (hm:w ∈ ws):lor x w.tt<=lor x (i7 ws) :=
 Ci fun r h=>by
  simp only[h8,au,af] at h ⊢
  rcases h with hx | hw
  . exact inl hx
  . exact inr (T3 hm hw)
lemma eD {a b:H} {ws:W H} (ha:a ∈ ws) (hb:b ∈ ws):lor a.tt b.tt<=i7 ws :=
 Ci fun r h=>by
  simp only[h8,au,af] at h
  rcases h with h1 | h2
  . exact T3 ha h1
  . exact T3 hb h2
def e8:W H->W H
 | []=>[]
 | a::tl=>a::tl.reverse
lemma I5 (ws:W H):AW (e8 ws) ws:=by
 cases ws with
 | nil=>exact List.Perm.refl _
 | cons a tl=>exact List.Perm.cons a (AO tl)
lemma eV (d:ac) (ws:W H):a8 d (e8 ws)=a8 d ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,n2,z6]
lemma F6 (ws:W H):a7 (e8 ws)=a7 ws:=by
 rw[g4,g4,eV]
def g7:W H->f5
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (lor w.tt (i7 tl)) (g7 tl)
def d8:W H->f9
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (a7 tl) (lor w.tt (i7 tl)) (d8 tl)
def e7 (ck:H->ac):W H->d9
 | []=>.nil
 | w::tl=>.cons w (ck w) (c4 tl) (lor w.tt (i7 tl)) (e7 ck tl)
def O2 (l:f5):W H:=f5.rec (motive:=fun _=>W H) [] (fun w _ _ _ ih=>w::ih) l
def k5 (l:f9):W H:=f9.rec (motive:=fun _=>W H) [] (fun w _ _ _ _ ih=>w::ih) l
def l8 (l:d9):W H:=d9.rec (motive:=fun _=>W H) [] (fun w _ _ _ _ ih=>w::ih) l
lemma Br (ws:W H):O2 (g7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::O2 (g7 tl)=w::tl;rw[ih]
lemma g3 (ws:W H):k5 (d8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k5 (d8 tl)=w::tl;rw[ih]
lemma m3 (ck:H->ac) (ws:W H):l8 (e7 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l8 (e7 ck tl)=w::tl;rw[ih]
def W4 (ws:W H) (s0 tt:ℕ) (sl:f5) (k:ℕ->ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->f5->ac) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def W5 (ws:W H) (s0 s1 tt:ℕ) (sl:f9) (k:ℕ->ℕ->ℕ->f9->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f9->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def V2 (ws:W H) (s0 s1 tt:ℕ) (sl:d9) (k:ℕ->ℕ->ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d9->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def U1 (ws:W H) (s0 s1 dup tt:ℕ) (sl:d9) (k:ℕ->ℕ->ℕ->ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->d9->ac) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def N5 (pz d:ℕ) (ws:W H) (s0 s1 tt:ℕ) (sl:d9) (k:ℕ->ℕ->ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d9->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Dd (ws:W H) (k:ℕ->f9->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>W5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Da (pz d:ℕ) (ws:W H) (k:ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>N5 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Km (ws:W H) (k:ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>V2 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Jy (ws:W H) (k:ℕ->ℕ->d9->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 0 .nil)
  (fun a tl _=>U1 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Dc (ws:W H) (k:ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>W4 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma eW (ws:W H):∀ d k,
  W4 ws (a7 d) (i7 d) (g7 d) k =
   k (a7 (ws.reverse++d)) (i7 (ws.reverse++d)) (g7 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change W4 tl (a7 (w::d)) (i7 (w::d)) (g7 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma eX (ws:W H):∀ d k,
  W5 ws (a7 d) (c4 d) (i7 d) (d8 d) k =
   k (a7 (ws.reverse++d)) (c4 (ws.reverse++d)) (i7 (ws.reverse++d)) (d8 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change W5 tl (a7 (w::d)) (c4 (w::d)) (i7 (w::d)) (d8 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma dL (ws:W H):∀ d k,
  V2 ws (a7 d) (c4 d) (i7 d) (e7 (fun _=>AB) d) k =
   k (a7 (ws.reverse++d)) (c4 (ws.reverse++d)) (i7 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change V2 tl (a7 (w::d)) (c4 (w::d)) (i7 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma eO (pz d:ℕ) (ws:W H):∀ e k,
  N5 pz d ws (a7 e) (c4 e) (i7 e) (e7 (fun w=>beq (land (sub pz w.c) d) d) e) k =
   k (a7 (ws.reverse++e)) (c4 (ws.reverse++e)) (i7 (ws.reverse++e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) (ws.reverse++e)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro e k
  have h1:∀ (b:ac),beq (land (sub pz w.c) d) d=b ->
    e7 (fun w=>beq (land (sub pz w.c) d) d) (w::e) =
     .cons w b (c4 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e):=fun b hb=>by
   simp only[e7,hb]
  change AA (motive:=fun _=>ac)
   (N5 pz d tl (a7 (w::e)) (c4 (w::e)) (i7 (w::e)) (.cons w AB (c4 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (N5 pz d tl (a7 (w::e)) (c4 (w::e)) (i7 (w::e)) (.cons w AC (c4 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (beq (land (sub pz w.c) d) d)=_
  cases hc:beq (land (sub pz w.c) d) d <;>
  . rw[<- h1 _ hc,ih];simp only[be,bd,AF]
lemma W9 (ws:W H) (k:ℕ->f5->ac) :
  Dc ws k=k (a7 ws) (g7 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change W4 tl (a7 []) (i7 []) (g7 []) _=_;rw[eW];simp only[AN,e8,g7];congr 1;change lor a.s0 (a7 tl.reverse)=lor a.s0 (a7 tl);rw[g4,g4,z6]
lemma X0 (ws:W H) (k:ℕ->f9->ac) :
  Dd ws k=k (a7 ws) (d8 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change W5 tl (a7 []) (c4 []) (i7 []) (d8 []) _=_;rw[eX];simp only[AN,e8,d8];congr 1;change lor a.s0 (a7 tl.reverse)=lor a.s0 (a7 tl);rw[g4,g4,z6]
lemma W3 (pz d:ℕ) (ws:W H) (k:ℕ->d9->ac) :
  Da pz d ws k=k (a7 ws) (e7 (fun w=>beq (land (sub pz w.c) d) d) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change N5 pz d tl (a7 []) (c4 []) (i7 []) (e7 (fun w=>beq (land (sub pz w.c) d) d) []) _=_;rw[eO];simp only[AN,e8,e7];congr 1;change lor a.s0 (a7 tl.reverse)=lor a.s0 (a7 tl);rw[g4,g4,z6]
lemma Jz (ws:W H) (k:ℕ->d9->ac) :
  Km ws k=k (a7 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change V2 tl (a7 []) (c4 []) (i7 []) (e7 (fun _=>AB) []) _=_;rw[dL];simp only[AN,e8,e7];congr 1;change lor a.s0 (a7 tl.reverse)=lor a.s0 (a7 tl);rw[g4,g4,z6]
def f1:W H->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def d7:W H->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||d7 tl
lemma N3 (l1 l2:W H):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih,bk]
lemma W0 (l1 l2:W H):d7 (l1++l2)=(f1 l1&&&f1 l2)|||d7 l1|||d7 l2:=by
 induction l1 with
 | nil=>simp[f1,d7]
 | cons w tl ih =>
  simp only[ci,d7,f1,N3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f1 tl).testBit r<;>cases (f1 l2).testBit r<;>cases (d7 tl).testBit r<;>cases (d7 l2).testBit r<;>rfl
lemma I4 (l:W H):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,N3,ih];simp[f1,bl]
lemma Jn (ws:W H):f1 ws=c4 ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w.s1|||f1 tl=lor w.s1 (c4 tl);rw[ih];rfl
lemma N0 (l:W H):d7 l.reverse=d7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,W0,I4,ih];simp only[f1,d7,ct,Nat.and_zero];rw[bo,bl]
lemma Cc (ws:W H):d7 (e8 ws)=d7 ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,d7,I4,N0]
lemma cK (ws:W H):∀ d k,
  U1 ws (a7 d) (c4 d) (d7 d) (i7 d) (e7 (fun _=>AB) d) k =
   k (a7 (ws.reverse++d)) (c4 (ws.reverse++d)) (d7 (ws.reverse++d)) (i7 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k
  have hd:lor (d7 d) (land w.s1 (c4 d))=d7 (w::d):=by
   rw[<- Jn];change d7 d|||(w.s1&&&f1 d)=(w.s1&&&f1 d)|||d7 d;exact bl _ _
  change U1 tl (a7 (w::d)) (c4 (w::d)) (lor (d7 d) (land w.s1 (c4 d))) (i7 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[hd,ih];simp only[be,bd,AF]
lemma Jf (ws:W H) (k:ℕ->ℕ->d9->ac) :
  Jy ws k=k (a7 ws) (d7 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change U1 tl (a7 []) (c4 []) (d7 []) (i7 []) (e7 (fun _=>AB) []) _=_;rw[cK];simp only[AN,e8,e7]
  have hs0:lor a.s0 (a7 tl.reverse)=a7 (a::tl):=by
   change lor a.s0 (a7 tl.reverse)=lor a.s0 (a7 tl);rw[g4,g4,z6]
  have d:lor (d7 tl.reverse) (land a.s1 (c4 tl.reverse))=d7 (a::tl):=by
   rw[<- Jn,I4,N0];change d7 tl|||(a.s1&&&f1 tl)=(a.s1&&&f1 tl)|||d7 tl;exact bl _ _
  rw[hs0,d]
lemma Cd (ws:W H) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih]
lemma H7 (ws:W H) (r:ℕ) :
  (d7 ws).testBit r=AB ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AC->w2.s1.testBit r=AC->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d7,au,ar,BQ,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Cd,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Cd,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def w4 (ws:W H) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z7 (ws:W H):∀ s d k,
  w4 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||d7 ws):=by
 induction ws with
 | nil=>intro s d k;simp[w4,f1,d7]
 | cons w tl ih =>
  intro s d k;change w4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f1,h8,bk]
  . simp only[f1,d7,h8,i4];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 tl).testBit r<;>cases (d7 tl).testBit r<;>rfl
def Kp (ws:f9) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=f9.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma fH (ws:f9):∀ s d k,Kp ws s d k=w4 (k5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def j6 (d:ℕ) (w:H):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def A0 (d:ℕ) (w:H):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m9 (d:ℕ):W H->ℕ
 | []=>0
 | w::tl=>A0 d w|||m9 d tl
lemma V0 (d:ℕ) (l1 l2:W H) :
  m9 d (l1++l2)=m9 d l1|||m9 d l2:=by
 induction l1 with
 | nil=>simp[m9]
 | cons w tl ih=>simp[m9,ih,bk]
lemma Bq (d:ℕ) (l:W H):m9 d l.reverse=m9 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,V0,ih];simp[m9,bl]
lemma eG (d:ℕ) (ws:W H) (r:ℕ) :
  (m9 d ws).testBit r=ws.any (fun w=>(A0 d w).testBit r):=by
 induction ws with
 | nil=>simp[m9]
 | cons w tl ih=>simp[m9,ih]
def o8 (d:ℕ) (ws:W H) (e:ℕ) (k:ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma V9 (d:ℕ) (ws:W H):∀ e k,
  o8 d ws e k=(ws.all (j6 d)&&k (e|||m9 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,m9]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[h9,ih,all_cons,j6,A0,m9,h8,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def O1 (d:ℕ) (ws:f9) (e:ℕ) (k:ℕ->ac):ac:=f9.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma fG (d:ℕ) (ws:f9):∀ e k,O1 d ws e k=o8 d (k5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (O1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (O1 d tl (lor e w.a0) k) (O1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def j7 (f:ℕ) (ws:W H):ac:=w4 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma G0 (d:ℕ) (ws:W H) :
  j7 d ws=(ws.all (j6 (d^^^d7 ws))&&beq (m9 (d^^^d7 ws) ws) d):=by
 unfold j7;rw[z7,V9];simp
def Bv (k h g f:ℕ) (i j:W H) (e:f9):ac :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun i9 d2 =>
 Kp e i9 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    O1 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A4 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def e9 (e f d:W H):W H:=e.reverse++(f.reverse++d)
lemma T9 (g:ℕ) (nw:H) (e f:W H) (d:f9) :
  Bv g nw.s0 nw.s1 nw.a0 e f d =
   j7 g (nw::e9 e f (k5 d)):=by
 unfold Bv;rw[z7,z7,fH,z7,G0]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d7 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d7 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (k5 d))|||d7 (k5 d))) =
   d7 (nw::e9 e f (k5 d)):=by
  simp only[e9,d7,W0,N3,N0,I4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d7 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d7 f).testBit r <;>
  cases (f1 (k5 d)).testBit r<;>cases (d7 (k5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d7 (nw::e9 e f (k5 d)) from congrArg (g^^^·) i]
 set h:=g^^^d7 (nw::e9 e f (k5 d))
 simp only[h9,fG,V9,e9,all_cons,all_append,all_reverse,
  j6,A0,m9,V0,Bq,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Cg (ws:d9) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d9.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Jt (ws:d9):∀ s d k,Cg ws s d k=w4 (l8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def D8 (d:ℕ) (ws:d9) (e:ℕ) (k:ℕ->ac):ac:=d9.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Js (d:ℕ) (ws:d9):∀ e k,D8 d ws e k=o8 d (l8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (D8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (D8 d tl (lor e w.a0) k) (D8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def T5 (j m k l:ℕ) (e:H) (h i:W H) (f:d9):ac :=
 w4 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w4 i s1 d1 fun i9 d2 =>
 Cg f i9 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AB
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      D8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      D8 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      D8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma C9 (i:ℕ) (nw d:H) (f g:W H) (e:d9) :
  T5 i nw.s0 nw.s1 nw.a0 d f g e =
   j7 i (nw::d::e9 f g (l8 e)):=by
 unfold T5;rw[z7,z7,Jt,z7,G0]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f1 f)|||d7 f) |||
    ((lor nw.s1 d.s1|||f1 f)&&&f1 g)|||d7 g) |||
    (((lor nw.s1 d.s1|||f1 f)|||f1 g)&&&f1 (l8 e))|||d7 (l8 e))) =
   d7 (nw::d::e9 f g (l8 e)):=by
  simp only[e9,d7,f1,W0,N3,N0,I4,i4,h8];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f1 f).testBit r <;>
  cases (d7 f).testBit r<;>cases (f1 g).testBit r<;>cases (d7 g).testBit r <;>
  cases (f1 (l8 e)).testBit r<;>cases (d7 (l8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d7 (nw::d::e9 f g (l8 e)) from congrArg (i^^^·) j]
 set h:=i^^^d7 (nw::d::e9 f g (l8 e))
 simp only[h9,Js,V9,e9,all_cons,all_append,all_reverse,
  j6,A0,m9,V0,Bq,h8,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def T4 (k h g f:ℕ) (i j:W H) (e:d9):ac :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun i9 d2 =>
 Cg e i9 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   D8 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma S9 (g:ℕ) (nw:H) (e f:W H) (d:d9) :
  T4 g nw.s0 nw.s1 nw.a0 e f d =
   j7 g (nw::e9 e f (l8 d)):=by
 unfold T4;rw[z7,z7,Jt,z7,G0]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d7 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d7 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (l8 d))|||d7 (l8 d))) =
   d7 (nw::e9 e f (l8 d)):=by
  simp only[e9,d7,W0,N3,N0,I4];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d7 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d7 f).testBit r <;>
  cases (f1 (l8 d)).testBit r<;>cases (d7 (l8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d7 (nw::e9 e f (l8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d7 (nw::e9 e f (l8 d))
 simp only[h9,Js,V9,e9,all_cons,all_append,all_reverse,
  j6,A0,m9,V0,Bq,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Cu (d:ℕ) (ws:W H)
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
lemma Ka (d:ℕ) (ws:W H) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Cu d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!j6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W H) (f:W H) (v1 v2:ℕ),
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
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,h9,↓reduceIte] using this
       . simp only[ci,Nat.beq,h9];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Cu;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Kj (d:ℕ) (ws:d9)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 d9.rec (motive:=fun _=>ℕ->ℕ->ac)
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
lemma Jr (d:ℕ) (ws:d9) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Kj d ws k0 k1 k2 k3=Cu d (l8 ws) k0 k1 k2 k3:=by
 have go:∀ (l:d9) (v1 v2:ℕ),
   d9.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ _ _ _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    (l8 l) v1 v2:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl ih =>
   intro v1 v2;dsimp only[l8];rw[ih v1 (succ w.tt),ih (succ w.tt) 0,ih v1 v2];rfl
 exact go ws 0 0
def G5 (z:ℕ) (ws:W H):ac:=AD (motive:=fun _=>ac) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma hZ (z:ℕ) (ws:W H):G5 z ws=(ws.map H.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (G5 z xs) AC (beq z x.tt)=_;rw[h9,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def v0 (d z:ℕ) (ws:W H):ac:=AA (AA (AA AC AB (G5 z ws)) AB (beq z d)) AB (beq z 0)
def n1 (z:ℕ) (ws:W H):ac:=AA (AA AC AB (G5 z ws)) AB (beq z 0)
def n3 (d z:ℕ) (ws:W H):ac:=AA (AA AC AB (G5 z ws)) AB (beq z d)
lemma Jw {d z:ℕ} {ws:W H} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map H.tt) :
  v0 d z ws=AC:=by
 unfold v0;simp only[h9,hZ]
 have b0:beq z 0=AB:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AB:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map H.tt).contains z=AB:=by
  cases h:(ws.map H.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma cM {d z:ℕ} {ws:W H} (h:v0 d z ws=AC) :
  n1 z ws=AC:=by
 unfold v0 at h;unfold n1;simp only[h9] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G5 z ws<;>simp_all
lemma cW {d z:ℕ} {ws:W H} (h:v0 d z ws=AC) :
  n3 d z ws=AC:=by
 unfold v0 at h;unfold n3;simp only[h9] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G5 z ws<;>simp_all
def Ec (xs d:W H) (k:W H->ac):ac:=AD (motive:=fun _=>W H->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Kx (xs:W H):∀ d k,Ec xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change Ec xs (x::d) k=_;rw[ih];simp
def Df (xs ys:W H) (k:W H->ac):ac :=
 AD (motive:=fun _=>(W H->ac)->ac) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Kt (xs ys:W H):∀ k,Df xs ys k=k (xs++ys):=by
 induction xs with
 | nil=>intro _;rfl
 | cons x tl ih=>intro k;change Df tl ys (fun r=>k (x::r))=_;rw[ih];rfl
def Cp (l:f5) (d:W H) (k:W H->ac):ac :=
 f5.rec (motive:=fun _=>W H->ac) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Cq (l:f9) (d:W H) (k:W H->ac):ac :=
 f9.rec (motive:=fun _=>W H->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Ck (l:d9) (d:W H) (k:W H->ac):ac :=
 d9.rec (motive:=fun _=>W H->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Kf (l:f5):∀ d k,Cp l d k=k ((O2 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>intro d k;change Cp tl (w::d) k=_;rw[ih];simp[O2]
lemma Kg (l:f9):∀ d k,Cq l d k=k ((k5 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Cq tl (w::d) k=_;rw[ih];simp[k5]
lemma Ke (l:d9):∀ d k,Ck l d k=k ((l8 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Ck tl (w::d) k=_;rw[ih];simp[l8]
def r3:W H->Option (H×W H)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match r3 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Bu (xs:W H) (h:H):r3 (xs++[h])=some (h,xs):=by
 induction xs with
 | nil=>rfl
 | cons x tl ih =>
  cases tl with
  | nil=>rfl
  | cons y ys=>change (match r3 ((y::ys)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[ih]
def n6 (f e d:W H):W H :=
 match r3 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma fN (initP:W H) (h:H) (e d:W H) :
  n6 (initP++[h]) e d=h::(d.reverse++(e++initP)):=by
 simp[n6,Bu]
lemma A8 (f e d:W H):AW (n6 f e d) (e9 f e d):=by
 unfold n6 e9
 cases f with
 | nil =>
  simp only[r3,BN,cq];exact (List.perm_append_comm.trans ((AO e).symm.append (AO d)))
 | cons x xs =>
  have g:∃ initP h,x::xs=initP++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::xs) (by simp);exact ⟨(x::xs).dropLast,(x::xs).getLast (by simp),this.symm⟩
  rcases g with ⟨initP,h,i⟩;rw[i,Bu,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AO d).append ((AO e).symm.append (AO initP).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right d List.perm_append_comm).trans
     (by rw[bd];exact List.Perm.refl _)))
def M9 (d e:W H) (k:ac->H->W H->ac):ac :=
 AD (motive:=fun _=>(ac->H->W H->ac)->ac)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>ac)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Df e initP fun m=>k hasH h m)
lemma Bp (e f:W H) (k:ac->H->W H->ac) :
  M9 e f k =
   match r3 e with
   | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ f
   | some (h,initP)=>k AC h (f++initP):=by
 have go:∀ (l:W H) (c:ac->H->W H->ac),
   AD (motive:=fun _=>(ac->H->W H->ac)->ac)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x tl ih c=>AD (motive:=fun _=>ac) (c AC x []) (fun _ _ _=>ih fun d h tail=>c d h (x::tail)) tl)
    l c =
   match r3 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x tl ih =>
   intro c
   cases tl with
   | nil=>rfl
   | cons y ys =>
    have i:∃ h' t',r3 (y::ys)=some (h',t'):=by
     have g:=(List.dropLast_append_getLast (l:=y::ys) (by simp)).symm;exact ⟨(y::ys).getLast (by simp),(y::ys).dropLast,(congrArg r3 g).trans (Bu _ _)⟩
    obtain ⟨h',t',j⟩:=i;exact (ih (fun d h tail=>c d h (x::tail))).trans (by simp[r3,j])
 unfold M9;rw[go]
 cases r3 e with
 | none=>simp[Kt]
 | some p=>simp[Kt]
def J4 (e f:W H) (d:f5) (k:W H->ac):ac :=
 M9 e f fun hasH h m=>Cp d m fun r0=>AA (k r0) (k (h::r0)) hasH
def E2 (e f:W H) (d:f9) (k:W H->ac):ac :=
 M9 e f fun hasH h m=>Cq d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z9 (e f:W H) (d:d9) (k:W H->ac):ac :=
 M9 e f fun hasH h m=>Ck d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma Ch (e f:W H) (d:f5) (k:W H->ac) :
  J4 e f d k=k (n6 e f (O2 d)):=by
 unfold J4 n6;rw[Bp]
 cases r3 e with
 | none=>simp[Kf]
 | some p=>simp[Kf]
lemma t6 (e f:W H) (d:f9) (k:W H->ac) :
  E2 e f d k=k (n6 e f (k5 d)):=by
 unfold E2 n6;rw[Bp]
 cases r3 e with
 | none=>simp[Kg]
 | some p=>simp[Kg]
lemma z8 (e f:W H) (d:d9) (k:W H->ac) :
  z9 e f d k=k (n6 e f (l8 d)):=by
 unfold z9 n6;rw[Bp]
 cases r3 e with
 | none=>simp[Ke]
 | some p=>simp[Ke]
lemma gK {l1 l2:W H} (h:AW l1 l2):f1 l1=f1 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[f1,ih]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma gJ {l1 l2:W H} (h:AW l1 l2):d7 l1=d7 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih =>
  have hs:=gK ‹_›;simp[d7,hs,ih]
 | swap x y l =>
  simp only[d7,f1];apply aw;intro r;simp only[au,ar]
  cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (d7 l).testBit r<;>rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma fF (d:ℕ) {l1 l2:W H} (h:AW l1 l2):m9 d l1=m9 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[m9,ih]
 | swap x y l=>simp[m9,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Ju (d:ℕ) {l1 l2:W H} (h:AW l1 l2):j7 d l1=j7 d l2:=by
 rw[G0,G0,gJ h,fF _ h]
 have e:l1.all (j6 (d^^^d7 l2))=l2.all (j6 (d^^^d7 l2)):=by
  cases ha:l1.all (j6 (d^^^d7 l2))<;>cases hb:l2.all (j6 (d^^^d7 l2))
  . rfl
  . exfalso;rw[bt] at hb;have:l1.all (j6 (d^^^d7 l2))=AC:=bt.mpr (fun x hx=>hb x (h.subset hx));rw[this] at ha;cases ha
  . exfalso;rw[bt] at ha;have:l2.all (j6 (d^^^d7 l2))=AC:=bt.mpr (fun x hx=>ha x (h.symm.subset hx));rw[this] at hb;cases hb
  . rfl
 rw[e]
lemma D1 (g:ℕ) (nw:H) (e f d:W H) :
  j7 g (nw::n6 e f d)=j7 g (nw::e9 e f d) :=
 Ju g (List.Perm.cons nw (A8 e f d))
lemma z4 (h:ℕ) (nw d:H) (f g e:W H) :
  j7 h (nw::d::n6 f g e)=j7 h (nw::d::e9 f g e) :=
 Ju h (List.Perm.cons nw (List.Perm.cons d (A8 f g e)))
lemma I8 (d:ac) {l1 l2:W H} (h:AW l1 l2):a8 d l1=a8 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n2,ih]
 | swap x y l=>simp[n2,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
def w6 (d:ℕ) (ws:W H):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Kk (d:ℕ) (ws:W H):w6 d ws=(ws.map H.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w6];rfl
  | cons _ _=>simp[w6]
def w8 (nb:ac) (d e:ℕ) (ws:W H):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B4 (nb:ac) (f d e:ℕ) (ws:W H):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def i1 (ws:W H):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y4 (ws:W H):i1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change i1 _+1=_+1;rw[ih]
def j4 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j5 (d tt g h f e i:ℕ) (a b:H) (k:H->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Cv (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (l j:W H):ac :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (a7 l) (a7 j)) a.a0;
      AE (motive:=fun _=>ac) AB (fun tt _ =>
      AE (motive:=fun _=>ac) AB (fun m _ =>
      AE (motive:=fun _=>ac) AB (fun n _ =>
       Ec l j fun r =>
        let nw:H:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (v0 k tt ws))
    (beq (land f d) d))
  (E4 ls a.tt tt)
def t7 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W H->ac) (ws:W H):W H->W H->ac:=fun l f=>AD (motive:=fun _=>W H->ac) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Cv k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev y9:=H->H->ℕ->ℕ->W H->W H->f5->ℕ->ac
abbrev q9:=H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->f9->ℕ->ac
abbrev u4:=H->ac->H->ac->ℕ->ℕ->W H->W H->d9->ℕ->ac
abbrev L3:=H->H->W H->W H->f5->ℕ->ℕ->ℕ->ℕ->ℕ->ac
abbrev L4:=H->H->W H->W H->d9->ℕ->ac
def U2 (e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (n o:W H) (i:f5) (tt k l h g:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j4 d tt k l h g m a b fun nw =>
     J4 n o i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n1 tt ws))
  (beq (land f e) e)
def U7 (k e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (o p:W H) (i:f5) (tt l m h g:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j5 d tt l m h g n a b fun nw =>
     J4 o p i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n3 k tt ws))
  (beq (land f e) e)
def F7 (p f d pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (n j:ℕ) (m o:W H) (k:f5) (tt:ℕ):ac :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (U2 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def F8 (m q f d pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (o j:ℕ) (n p:W H) (k:f5) (tt:ℕ):ac :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (U7 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def H2 (h j:y9) (a:H) (i:W H) (k:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s0)) AC (j a b f d i g e (lor a.tt b.tt))) AC (h a b f d i g e (land a.tt b.tt)))
  k m0 p0
def Hf (ls:ℕ) (j h:y9) (a:H) (i:W H) (k:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a b f d i g e tt) AB (ble tt ls))
     (AA (h a b f d i g e (lor a.tt b.tt)) AC (j a b f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p0
def He (ls:ℕ) (f j:y9) (a:H) (i:W H) (k:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s0)) AC (j a b g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a b g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a b g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p0
def P3 (ls:ℕ) (h:y9) (a:H) (j:W H) (i:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (h a b f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p0
def O5 (h:y9) (a:H) (j:W H) (i:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (h a b f d j g e (lor a.tt b.tt)))
  i m0 p0
def P2 (ls:ℕ) (j h:y9) (a:H) (i:W H) (k:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a b f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (O5 h a i d (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p0
def P4 (e h:y9) (l1:f5) (d:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih g d=>AA (ih (a::g) (lor d a.s0)) AC (H2 e h a g f [] d))
  l1 d p0
def Dw (ls:ℕ) (e g:y9) (l1:f5) (d:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih h d =>
   AA (ih (a::h) (lor d a.s0)) AC (AA
     (AA (He ls e g a h f [] d) (Hf ls e g a h f [] d) (ble a.tt ls))
     (H2 e g a h f [] d) (beq a.tt ls)))
  l1 d p0
def P5 (ls:ℕ) (h f:y9) (l1:f5) (d:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih g d =>
   AA
    (AA (ih (a2::g) (lor d a2.s0)) AC
     (AA (P2 ls h f a2 g e [] d) (P3 ls f a2 g e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def G3 (ls:ℕ) (d e:y9) (l1:f5):ac :=
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ f _ =>
    AA (Dw ls d e l1 [] 0)
     (AA (P5 ls d e f [a] a.s0) AC (H2 d e a [] f [] 0))
     (beq a.tt ls))
   l1)
  (P4 d e l1 [] 0)
  (beq ls 0)
def Am (m:ℕ) (dA dO:L3) (a:H) (zt zl zh:ℕ) (l:W H) (n:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Dm (n ls:ℕ) (dO:L3) (a:H) (zt zl zh:ℕ) (m:W H) (l:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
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
def Cx (n:ℕ) (dO:L3) (a:H) (zt zl zh:ℕ) (m:W H) (l:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Dl (m ls:ℕ) (dA dO:L3) (a:H) (zt zl zh:ℕ) (l:W H) (n:f5) (m0:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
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
    (AA (Cx m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Do (g ls:ℕ) (dA dO:L3) (l1:f5) (d:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Dl g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Dm g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Dn (g:ℕ) (dA dO:L3) (l1:f5) (d:W H) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Am g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F9 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H)
  (j:f5) (_pre:W H) (_pre0:ℕ):ac :=
 let dA:=U2 e d pz f ws
 let dO:=U7 i e d pz f ws
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ h _ =>
    AA
     (G3 ls (F7 g e d pz f ws) (F8 i g e d pz f ws) j)
     (AA (Do g ls dA dO h [a] a.s0) AC (Am g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   j)
  (Dn g dA dO j [] 0)
  (beq ls 0)
def E0 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (t:ac) (a b:H) (z1 y:ℕ) (v z:W H) (s:f5) (tt i n u:ℕ):ac :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:H->W H->ac):ac :=
  AA AB
   (let x:=xor l m
    AA
     (j4 e tt n u m l x a b fun nw=>J4 v z s fun r=>k nw r)
     (j5 e tt n u m l x a b fun nw=>J4 v z s fun r=>k nw r)
     t)
   (AA (n1 tt ws) (n3 z0 tt ws) t)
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
def N6 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (p:f5) (_pre:W H) (_pre0:ℕ):ac :=
 G3 ls
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (E0 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (E0 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  p
def y7 (j m:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def C6 (ls:ℕ) (m j:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def C5 (ls:ℕ) (g m:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def C1 (ls:ℕ) (j:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def B3 (j:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def C0 (ls:ℕ) (m j:q9) (a:H) (k:W H) (l:f9) (m0:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (B3 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def C2 (f i:q9) (l2:f9) (d:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (y7 f i a h g [] e d))
  l2 d p1 p0
def C3 (ls:ℕ) (e h:q9) (l2:f9) (d:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (C5 ls e h a i g [] f d) (C6 ls e h a i g [] f d) (ble a.tt ls))
     (y7 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def C4 (ls:ℕ) (i g:q9) (l2:f9) (d:W H) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W H->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (C0 ls i g a2 h e [] f d) (C1 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def v9 (ls:ℕ) (d e:q9) (l2:f9):ac :=
 AA
  (f9.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ f _ =>
    AA (C3 ls d e l2 [] 0 0)
     (AA (C4 ls d e f [a] a.s1 a.s0) AC (y7 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (C2 d e l2 [] 0 0)
  (beq ls 0)
def H3 (h j:u4) (a:H) (ka:ac) (i:W H) (k:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Hh (ls:ℕ) (j h:u4) (a:H) (ka:ac) (i:W H) (k:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Hg (ls:ℕ) (f j:u4) (a:H) (ka:ac) (i:W H) (k:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def P7 (ls:ℕ) (h:u4) (a:H) (ka:ac) (j:W H) (i:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def O6 (h:u4) (a:H) (ka:ac) (j:W H) (i:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def P6 (ls:ℕ) (j h:u4) (a:H) (ka:ac) (i:W H) (k:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (O6 h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def P8 (e i:u4) (l1:d9) (g:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (H3 e i a ka h f [] d))
  l1 g p1
def Dx (ls:ℕ) (d g:u4) (l1:d9) (i:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Hg ls d g a ka h f [] e) (Hh ls d g a ka h f [] e) (ble a.tt ls))
     (H3 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def P9 (ls:ℕ) (h f:u4) (l1:d9) (i:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (P6 ls h f a2 ka2 g d [] e) (P7 ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def u9 (ls:ℕ) (d e:u4) (l1:d9):ac :=
 AA
  (d9.rec (motive:=fun _=>ac) AB
   (fun a ka _ _ f _ =>
    AA (Dx ls d e l1 [] 0)
     (AA (P9 ls d e f [a] a.s1) AC (H3 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (P8 d e l1 [] 0)
  (beq ls 0)
def N7 (d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (m n:W H) (j:d9) (tt g:ℕ):ac :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j4 d tt f i h e l a b fun nw=>z9 m n j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def O0 (l d:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (n o:W H) (j:d9) (tt g:ℕ):ac :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j5 d tt f i h e m a b fun nw=>z9 n o j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 l tt ws)
def G1 (q f e:ℕ) (o:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (n p:W H) (k:d9) (tt t m s g:ℕ):ac :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j4 e tt m s h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (T5 q h g l d n p k)) (A4 q j h l d.s0 d.a0)) (beq (land i f) f)
def G2 (s q f e:ℕ) (o:ℕ->ℕ->W H->ac) (ws:W H) (a b d:H) (j:ℕ) (n p:W H) (k:d9) (tt u m t g:ℕ):ac :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j5 e tt m t h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n3 s tt ws)) (T5 q h g l d n p k)) (A4 q j h l d.s0 d.a0)) (beq (land i f) f)
def Cb (m f e:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (j q:W H) (k:d9) (tt p i n g:ℕ):ac :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j4 e tt i n h g o a b fun nw=>z9 j q k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n1 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Ce (n m f e:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (j s:W H) (k:d9) (tt q i o g:ℕ):ac :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j5 e tt i o h g p a b fun nw=>z9 j s k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n3 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def V4 (e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (i j:W H) (g:d9) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB (N7 d h ws a b i j g tt f) (beq (land f e) e)
def V5 (i e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (j k:W H) (g:d9) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB (O0 i d h ws a b j k g tt f) (beq (land f e) e)
def D2 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (j f:ℕ) (i k:W H) (g:d9) (tt:ℕ):ac:=AA AB (V4 e d pz h ws a b i k g tt) (beq (lor (lor j f) (xor (land a.lo b.lo) (land a.hi b.hi))) l)
def D3 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H) (a b:H) (k f:ℕ) (j l:W H) (g:d9) (tt:ℕ):ac:=AA AB (V5 i e d pz h ws a b j l g tt) (beq (lor (lor k f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m)
def U5 (l e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (s p:ℕ) (q r:W H) (i:d9) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (G1 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (N7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def U9 (k m e d pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (a b g:H) (t q:ℕ) (r s:W H) (i:d9) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (G2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (O0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p3 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (s r:ℕ) (p q:W H) (h:d9) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Cb j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (G1 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (G1 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (N7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p4 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W H->ac) (ws:W H) (a:H) (ka:ac) (b:H) (kb:ac) (t s:ℕ) (q r:W H) (h:d9) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Ce j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (G2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (G2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (O0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def O4 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d9) (tt:ℕ):ac :=
 AA
  (AA (D2 l e d pz h ws a b j f i k g tt)
       (U5 l e d pz h ws a b b j f i k g tt) kb)
  (AA (U5 l e d pz h ws a b a j f i k g tt)
       (p3 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def O8 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d9) (tt:ℕ):ac :=
 AA
  (AA (D3 i m e d pz h ws a b k f j l g tt)
       (U9 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (U9 i m e d pz h ws a b a k f j l g tt)
       (p4 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def An (i:ℕ) (dA dO:L4) (a:H) (zt zl zh:ℕ) (h:W H) (j:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g e (lor zt b.tt))
      (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    AC
    (AA AB (dA a b h g e (land zt b.tt))
     (beq (lor (lor f d) (xor (land zl b.lo) (land zh b.hi))) i)))
  j m0 p1
def Dq (j ls:ℕ) (dO:L4) (a:H) (zt zl zh:ℕ) (i:W H) (h:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b _ d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor zt b.tt
      AA
       (AA AB (dO a b i g e tt)
        (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) j))
       AB (ble tt ls)))
    AB (ble (lor zt q) ls))
  h m0 p1
def Cy (j:ℕ) (dO:L4) (a:H) (zt zl zh:ℕ) (i:W H) (h:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC
    (AA AB (dO a b i g e (lor zt b.tt))
     (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) j)))
  h m0 p1
def Dp (i ls:ℕ) (dA dO:L4) (a:H) (zt zl zh:ℕ) (h:W H) (j:d9) (m0:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun b _ e q d ih g f =>
   AA
    (AA
     (AA (ih (b::g) (lor f b.s1)) AC
      (AA AB (dO a b h g d (lor zt b.tt))
       (beq (lor (lor f e) (xor (lor zl b.lo) (lor zh b.hi))) i)))
     AC
     (AA
      (let tt:=land zt b.tt
       AA
        (AA AB (dA a b h g d tt)
         (beq (lor (lor f e) (xor (land zl b.lo) (land zh b.hi))) i))
        AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Cy i dO a zt zl zh h d (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g d (lor zt b.tt))
      (beq (lor (lor f e) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    (ble q ls))
  j m0 p1
def Ds (h ls:ℕ) (dA dO:L4) (l1:d9) (g:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (lor e a2.s1)) AC
     (AA (Dp h ls dA dO a2 a2.tt a2.lo a2.hi f d [] e)
      (Dq h ls dO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 g p1
def Dr (h:ℕ) (dA dO:L4) (l1:d9) (f:W H) (p1:ℕ):ac :=
 d9.rec (motive:=fun _=>W H->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ _ e ih g d =>
   AA (ih (a::g) (lor d a.s1)) AC (An h dA dO a a.tt a.lo a.hi g e [] d))
  l1 f p1
def V3 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (l1:d9):ac :=
 let dA:=V4 e d pz f ws
 let dO:=V5 i e d pz f ws
 AA
  (d9.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ h _ =>
    AA
     (u9 ls (fun a _ b _=>D2 g e d pz f ws a b)
             (fun a _ b _=>D3 i g e d pz f ws a b) l1)
     (AA (Ds g ls dA dO h [a] a.s1) AC (An g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   l1)
  (Dr g dA dO l1 [] 0)
  (beq ls 0)
def Cr (h g e d ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H):ac :=
 Da pz e ws fun _ i =>
  u9 ls (O4 g e d pz f ws) (O8 h g e d pz f ws) i
def Cs (m l e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (l1d:d9) (v1:ℕ):ac :=
 let ck (w:H):=beq (land (sub pz w.c) e) e
 let drA:=D2 l e d pz k ws
 let drO:=D3 m l e d pz k ws
 let doA:=O4 l e d pz k ws
 let doO:=O8 m l e d pz k ws
 u9 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Ct (m l e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) (l1d:d9) (v1 v2:ℕ):ac :=
 let ck (w:H):=beq (land (sub pz w.c) e) e
 let drA:=D2 l e d pz k ws
 let drO:=D3 m l e d pz k ws
 let doA:=O4 l e d pz k ws
 let doO:=O8 m l e d pz k ws
 u9 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def J7 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W H->ac) (ws:W H) (l1d:d9):ac :=
 AA
  (Kj (xor i dup) l1d
   (AA (t7 g i e h ls pz AC j ws ws []) AC (Cr g i e d ls pz f ws))
   (fun v1=>AA (t7 g i e h ls pz AC j ws ws []) AC (Cs g i e d ls pz f ws l1d v1))
   (Ct g i e d ls pz f ws l1d)
   (V3 g i e d ls pz f ws l1d))
  (AA (t7 g i e h ls pz AC j ws ws []) AC
   (Da pz e ws fun _ k =>
    u9 ls (p3 i e d pz AC f ws) (p4 g i e d pz AC f ws) k))
  (beq h i)
def M7 (j g e pz:ℕ) (q:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (t o:ℕ) (p s:W H) (k:d9) (tt:ℕ):ac :=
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
       (j4 e tt l n h f m a b fun nw =>
        z9 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (T4 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def M8 (t j g e pz:ℕ) (q:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (u o:ℕ) (p s:W H) (k:d9) (tt:ℕ):ac :=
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
       (j5 e tt l n h f m a b fun nw =>
        z9 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n3 t tt ws))
      (T4 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Cn (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W H->ac) (ws:W H) (l2:f9):ac :=
 let bOneG (z:ac) (a b:H) (s l t m:ℕ) (n o:W H) (f:f9) (tt e w z0:ℕ):ac :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:H->W H->ac):ac :=
   AA AB
    (AA
     (j4 g tt w z0 j i p a b fun nw=>E2 n o f fun r=>k nw r)
     (j5 g tt w z0 j i p a b fun nw=>E2 n o f fun r=>k nw r)
     z)
    (AA (n1 tt ws) (n3 zb tt ws) z)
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
       (Bv q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:H) (s l t m:ℕ) (n o:W H) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:H) (s l t m:ℕ) (n o:W H) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 v9 ls z2 za l2
def P0 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W H->ac) (ws:W H) (j:d9):ac :=
 AA
  (u9 ls (fun a _ b _=>M7 h e d pz f ws a b)
          (fun a _ b _=>M8 i h e d pz f ws a b) j)
  (Dd ws fun _ l2=>Cn i h e d ls pz f ws l2)
  (beq g h)
def P1 (za u d g ls pz:ℕ) (y:ac) (j:ℕ->ℕ->W H->ac) (ws:W H) (l2:f9):ac :=
 let bOneG (v:ac) (a b:H) (s i:ℕ) (m o:W H) (f:f9) (tt e h l:ℕ):ac :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:H->W H->ac):ac :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j4 g tt h l w p z a b fun nw=>E2 m o f fun r=>k nw r)
      (j5 g tt h l w p z a b fun nw=>E2 m o f fun r=>k nw r)
      v)
    (AA (n1 tt ws) (n3 za tt ws) v)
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
 let x (a b:H) (s i _ _:ℕ) (m o:W H) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:H) (s i _ _:ℕ) (m o:W H) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 v9 ls x z2 l2
def W6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=i1 ws;let d:=succ nk;AA (AA AB (Dc ws fun h l0=>AA AB (AA (N6 j k g e d sz ls pz f ws l0 [] 0) (F9 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AC (w6 i ws)
def X1 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W H->ac) (ls pz:ℕ) (ws:W H):ac:=let sz:=i1 ws;let e:=succ nk;AA (AA AB (AA (AA (AA (Dd ws fun d l2=>AA (t7 h k g d ls pz AC i ws ws []) AC (P1 h k g f ls pz (beq (succ (succ sz)) e) j ws l2)) (Jy ws fun d dup l1d=>J7 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e)) (Km ws fun d m=>AA (t7 h k g d ls pz AB i ws ws []) AC (P0 h k g f d ls pz j ws m)) (beq sz e)) (Dc ws fun d l0=>AA AB (F9 h k g f ls pz i ws l0 [] 0) (beq d k)) (beq sz (succ e))) (ble sz (succ e))) AC (w6 l ws)
def x9 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>w6 d ws,fun _ _ ws=>w6 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>w8 AB d f ws,fun _ _ ws=>w8 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun _ _ ws=>B4 AB h d f ws,fun _ _ ws=>B4 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W H->ac)×(ℕ->ℕ->W H->ac)) (fun ih0 ih1=>(W6 h d i g e (succ (succ k2)) ih0,X1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l5 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W H):ac:=if nb then (x9 g d e h f k).2 ls pz ws else (x9 g d e h f k).1 ls pz ws
lemma U3 (f e g h d k:ℕ) :
  x9 f e g h d (k+3) =
   (W6 f e h d (shiftRight d 5) (k+2)
    (x9 f e g h d (k+2)).1,
    X1 f e h d (shiftRight d 5) (k+2)
    (x9 f e g h d (k+2)).1
    (x9 f e g h d (k+2)).2):=by
 rfl
def w7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H):W i0:=if chkT then (if beq (a8 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j7 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def n9 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H)
  (a b:H) (sa sb pmCut:ℕ) (r u:W H) (h:ac):W i0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 v tt ws else n1 tt ws) then [] else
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
 let nw:H:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (a8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w7 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A4 g other j n a.s0 a.a0)
  then w7 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A4 g other j n b.s0 b.a0)
  then w7 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w7 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def D9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H) (a:H) (sa:ℕ) (j:W H) :
  W H->W H->ℕ->W i0
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=d6 d b
  let r:=e9 j k g
  n9 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  n9 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  D9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k8 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W i0
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=d6 d a
  D9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k8 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J0 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W H) (a:H) (f:ℕ) (r k:W H):W i0 :=
 let tt:=xor h a.tt
 if !E4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !v0 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:H:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (a8 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w9 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W H):W H->W H->ℕ->W i0
 | [],_,_=>[]
 | a::post,h,d =>
  J0 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w9 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t9 (f g e nk:ℕ) (p:ac×i0):W (ac×i0) :=
 let sz:=i1 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (a8 AB p.2.ws) g then
   (k8 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k8 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w9 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma m5 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AC then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W H) (f:i0->ac) :
  (w7 d chkT chkS ls pz c).any f =
   if chkT then (beq (a8 AB c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (j7 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold w7;cases chkT<;>cases chkS<;>cases beq (a8 AB c) d<;>cases j7 d c<;>simp
lemma cZ (nw a b:H) (e f d:W H) :
  a8 AB (nw::a::b::e9 e f d) =
   lor (a7 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e9,g4,n2,A7,z6,d6,h8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a8 AB e).testBit r<;>cases (a8 AB f).testBit r<;>cases (a8 AB d).testBit r<;>rfl
lemma dH (nw a:H) (e f d:W H) :
  a8 AB (nw::a::e9 e f d) =
   lor (lor (lor (lor (a7 e) (a7 f)) (a7 d)) nw.s0) a.s0:=by
 simp only[e9,g4,n2,A7,z6,d6,h8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a8 AB e).testBit r<;>cases (a8 AB f).testBit r<;>cases (a8 AB d).testBit r<;>rfl
def j8 (w g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H)
  (a b:H) (sa sb pmCut:ℕ) (v z p:W H) (h:ac):W i0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 w tt ws else n1 tt ws) then [] else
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
 let nw:H:=⟨tt,q,s,j,m,n,x,y,zc,znc⟩
 let r:=n6 v z p
 let other:=lor pmCut (a8 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w7 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A4 g other j n a.s0 a.a0)
  then w7 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A4 g other j n b.s0 b.a0)
  then w7 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w7 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma cA (j k h:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W H)
  (a b:H) (f e:W H) (i:ac) (P:i0->ac) :
  (j8 j k h d g sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d []) (a8 d f)) [] f e i).any P =
  (n9 j k h d g sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d []) (a8 d e)) (e9 [] e f) f i).any P:=by
 have l:lor (lor (a8 d []) (a8 d f)) (a8 d e)=lor (lor (a8 d []) (a8 d e)) (a8 d f):=by
  simp only[y0,h8,BZ];exact bl _ _
 have hr:n6 [] f e=e9 [] e f:=by simp[n6,e9,r3]
 unfold j8 n9;simp only[l,hr,List.isEmpty_nil]
lemma bW (k n i:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W H)
  (h a b:H) (initP g f:W H) (e:ac) (P:i0->ac) :
  (j8 k n i d j sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d (initP++[h])) (a8 d g)) (initP++[h]) g f e).any P =
  (n9 k n i d j sz ls pz ws b a (d6 d b) (d6 d a) (lor (a8 d (f++[h])) (a8 d g.reverse)) (e9 (f++[h]) g.reverse initP) initP e).any P:=by
 have s:lor (lor (a8 d (initP++[h])) (a8 d g)) (a8 d f) =
   lor (lor (a8 d (f++[h])) (a8 d g.reverse)) (a8 d initP):=by
  simp only[A7,n2,y0,z6,h8,ct];apply aw;intro r;simp only[au]
  cases (a8 d initP).testBit r<;>cases (d6 d h).testBit r<;>cases (a8 d g).testBit r<;>cases (a8 d f).testBit r<;>rfl
 have hr:n6 (initP++[h]) g f=e9 (f++[h]) g.reverse initP:=by
  simp[fN,e9]
 have v:(initP++[h]).isEmpty=AB:=by cases initP<;>rfl
 have o:(if e then lor a.tt b.tt else land a.tt b.tt)=(if e then lor b.tt a.tt else land b.tt a.tt):=by
  cases e<;>simp[bo,bl]
 have q:i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt) =
   i3 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt):=by
  rw[o];cases h1:i3 ls a.tt b.tt _<;>cases h2:i3 ls b.tt a.tt _
  . rfl
  . exfalso;rw[o7] at h2;have:=(o7 ls a.tt b.tt _).mpr (by tauto);rw[this] at h1;cases h1
  . exfalso;rw[o7] at h1;have:=(o7 ls b.tt a.tt _).mpr (by tauto);rw[this] at h2;cases h2
  . rfl
 have p:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
   (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases e<;>simp[bl]
 have u:(if e then land a.a b.a else lor a.a b.a)=(if e then land b.a a.a else lor b.a a.a):=by
  cases e<;>simp[bo,bl]
 have t:(if e then lor a.b b.b else land a.b b.b)=(if e then lor b.b a.b else land b.b a.b):=by
  cases e<;>simp[bo,bl]
 have hlo:(if e then lor a.lo b.lo else land a.lo b.lo)=(if e then lor b.lo a.lo else land b.lo a.lo):=by
  cases e<;>simp[bo,bl]
 have hhi:(if e then lor a.hi b.hi else land a.hi b.hi)=(if e then lor b.hi a.hi else land b.hi a.hi):=by
  cases e<;>simp[bo,bl]
 have m:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by
  change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have l:∀ x1 x2 x3 x4:ac,(((x1||x2)||x3)||x4)=(((x1||x3)||x2)||x4):=by
  intro x1 x2 x3 x4;cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold j8 n9;dsimp only;rw[q];simp only[s,hr,v,o,p,u,t,hlo,hhi,m]
 cases i3 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ai,ae,↓reduceIte]
   cases beq (land (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ai,ae,↓reduceIte]
     cases (if e then n3 k (if e then lor b.tt a.tt else land b.tt a.tt) ws else n1 (if e then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ai,ae,↓reduceIte,aq];exact l _ _ _ _
lemma t1 {x:H} {tl m r:W H} (h:x::tl=m.reverse++r) :
  (m=[]/\x::tl=r)\/∃ m',m=m'++[x]/\tl=m'.reverse++r:=by
 cases hm:m.reverse with
 | nil =>
  left;have h0:m=[]:=by simpa using congrArg BU hm
  exact ⟨h0,by simpa[h0] using h⟩
 | cons y ys =>
  rw[hm] at h;simp only[ci,cs] at h;exact inr ⟨ys.reverse,by have:=congrArg BU hm;simpa[be,h.1] using this,by simpa using h.2⟩
lemma z5 {ls a b z:ℕ} (h:i3 ls a b z=AC) (h0:ls≠0) (ha:a≠ls) (hb:b≠ls):ls < z:=by
 rcases (o7 ..).mp h with rfl | rfl | rfl | hlt
 . exact absurd rfl h0
 . exact absurd rfl ha
 . exact absurd rfl hb
 . exact hlt
lemma bZ (k m j:ℕ) (d:ac) (i sz ls pz:ℕ) (ws:W H)
  (a:H) (g:W H) (P:i0->ac) :
  ∀ l e,
   (D9 k m j d i sz ls pz ws a (d6 d a) g l e (lor (a8 d g) (a8 d e))).any P=AC <->
   ∃ m1 b f,l=m1.reverse++b::f /\
    ((n9 k m j d i sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d g) (a8 d (m1++e))) (e9 g (m1++e) f) f AB).any P=AC \/
     (n9 k m j d i sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d g) (a8 d (m1++e))) (e9 g (m1++e) f) f AC).any P=AC):=by
 have p:∀ (g e:W H) (b:H),lor (lor (a8 d g) (a8 d e)) (d6 d b)=lor (a8 d g) (a8 d (b::e)):=fun g e b=>by
  change (a8 d g|||a8 d e)|||d6 d b=a8 d g|||(d6 d b|||a8 d e);rw[bk,bl (a8 d e) (d6 d b)]
 intro l;induction l with
 | nil =>
  intro e;simp only[D9,bc,ae,false_iff,not_exists,not_and];intro m1 b f h;cases m1.reverse<;>simp at h
 | cons b f ih =>
  intro e;simp only[D9,aq,af,p,ih (b::e)];constructor
  . rintro ((h1 | h2) | ⟨m1,b',post',o,h3⟩)
    . exact ⟨[],b,f,rfl,inl (by simpa using h1)⟩
    . exact ⟨[],b,f,rfl,inr (by simpa using h2)⟩
    . exact ⟨m1++[b],b',post',by simpa[AL,bd] using o,by simpa[bd] using h3⟩
  . rintro ⟨m1,b',post',o,h3⟩;rcases t1 o with ⟨rfl,h0⟩ | ⟨m',rfl,n⟩
    . simp only[cs] at h0;rcases h0 with ⟨rfl,rfl⟩;rcases h3 with h1 | h2
      . exact inl (inl (by simpa using h1))
      . exact inl (inr (by simpa using h2))
    . exact inr ⟨m',b',post',n,by simpa[bd] using h3⟩
lemma cB (l n k:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W H) (P:i0->ac) :
  ∀ m f,
   (k8 l n k d j sz ls pz ws m f (a8 d f)).any P=AC <->
   ∃ p1 a i b e,m=p1.reverse++a::(i.reverse++b::e) /\
    ((n9 l n k d j sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d (p1++f)) (a8 d i)) (e9 (p1++f) i e) e AB).any P=AC \/
     (n9 l n k d j sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d (p1++f)) (a8 d i)) (e9 (p1++f) i e) e AC).any P=AC):=by
 have o:∀ (x:H) (xs:W H),lor (a8 d xs) (d6 d x)=a8 d (x::xs):=fun x xs=>by
  change a8 d xs|||d6 d x=d6 d x|||a8 d xs;exact bl _ _
 have h0:∀ f:W H,a8 d f=lor (a8 d f) (a8 d []):=fun f=>by
  change a8 d f=a8 d f|||0;simp
 intro m;induction m with
 | nil =>
  intro f;simp only[k8,bc,ae,false_iff,not_exists,not_and];intro p1 a i b e h;cases p1.reverse<;>simp at h
 | cons a rest ih =>
  intro f;simp only[k8,aq,af,o,ih (a::f)];rw[h0 f,bZ];constructor
  . rintro (⟨i,b,e,g,h1⟩ | ⟨p1,a',i,b,e,g,h2⟩)
    . exact ⟨[],a,i,b,e,by simpa using congrArg (a::·) g,by simpa using h1⟩
    . exact ⟨p1++[a],a',i,b,e,by simpa[AL,bd] using congrArg (a::·) g,by simpa[bd] using h2⟩
  . rintro ⟨p1,a',i,b,e,p,h1⟩;rcases t1 p with ⟨rfl,h0'⟩ | ⟨p',rfl,g⟩
    . simp only[cs] at h0';rcases h0' with ⟨rfl,g⟩;exact inl ⟨i,b,e,g,by simpa using h1⟩
    . exact inr ⟨p',a',i,b,e,g,by simpa[bd] using h1⟩
lemma Ig (k l j:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W H) (P:i0->ac) :
  (k8 k l j d e sz ls pz ws ws [] 0).any P=AC <->
  ∃ i a g b f,e8 ws=i.reverse++a::(g.reverse++b::f) /\
   ((j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AB).any P=AC \/
    (j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AC).any P=AC):=by
 have m:=cB k l j d e sz ls pz ws P ws [];simp only[y0,AN] at m;rw[m]
 have n:∀ (h:H) (tl:W H) (dir:ac),
   (∃ i a g b f,h::tl=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (n9 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) (e9 i g f) f AB).any P=AC \/
     (n9 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) (e9 i g f) f AC).any P=AC
     else
     (j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AB).any P=AC \/
     (j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AC).any P=AC)) ->
   (∃ i a g b f,h::tl.reverse=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AB).any P=AC \/
     (j8 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) i g f AC).any P=AC
     else
     (n9 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) (e9 i g f) f AB).any P=AC \/
     (n9 k l j d e sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d i) (a8 d g)) (e9 i g f) f AC).any P=AC)):=by
  rintro h tl dir ⟨i,a,g,b,f,q,o⟩;rcases t1 q with ⟨rfl,h0⟩ | ⟨p',rfl,p⟩
  . simp only[cs] at h0;rcases h0 with ⟨rfl,p⟩;refine ⟨[],h,f,b,g,?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simpa using this
    . cases dir<;>simpa only[↓reduceIte,ae,cA] using o
  . refine ⟨f++[h],b,g.reverse,a,p',?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simp only[AL,List.reverse_singleton,AF,AQ];exact congrArg (h::·) this
    . cases dir<;>simpa only[↓reduceIte,ae,bW,AQ] using o
 cases ws with
 | nil =>
  simp only[e8];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h tl =>
  simp only[e8];constructor
  . exact fun hx=>by simpa only[↓reduceIte] using n h tl AC (by simpa only[↓reduceIte] using hx)
  . exact fun hx=>by simpa only[ae,↓reduceIte,AQ] using n h tl.reverse AB (by simpa only[ae,↓reduceIte] using hx)
lemma B9 (x:H) (xs:W H):lor (c4 xs) x.s1=c4 (x::xs):=bl _ _
lemma B7 (x:H) (xs:W H):lor (a7 xs) x.s0=a7 (x::xs):=bl _ _
lemma o4 (p m:W H) (x:H):lor (lor (c4 p) (c4 m)) x.s1=lor (c4 p) (c4 (x::m)):=by
 change (c4 p|||c4 m)|||x.s1=c4 p|||(x.s1|||c4 m);rw[bk,bl (c4 m) x.s1]
lemma o3 (p m:W H) (x:H):lor (lor (a7 p) (a7 m)) x.s0=lor (a7 p) (a7 (x::m)):=by
 change (a7 p|||a7 m)|||x.s0=a7 p|||(x.s0|||a7 m);rw[bk,bl (a7 m) x.s0]
lemma B8 (p:W H):c4 p=lor (c4 p) (c4 []):=by change c4 p=c4 p|||0;simp
lemma B6 (p:W H):a7 p=lor (a7 p) (a7 []):=by change a7 p=a7 p|||0;simp
lemma Dk (a:H):a.s1=c4 [a]:=by change a.s1=a.s1|||0;simp
lemma Dj (a:H):a.s0=a7 [a]:=by change a.s0=a.s0|||0;simp
lemma J1 {x y:ℕ} (h:ble x y=AB):y < x:=by
 by_contra d;have:=ble_eq.mpr (cz d);rw[this] at h;cases h
lemma w5 {x y:ℕ} (h:y < x):ble x y=AB:=by
 cases hb:ble x y with | false=>rfl | true=>have:=ble_eq.mp hb;omega
lemma cR (ls:ℕ) (ws':W H) (k l:q9) :
  v9 ls k l (d8 ws')=AC ->
   ∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
    ((i3 ls a.tt b.tt (land a.tt b.tt)=AC /\
     k a b (lor (c4 d) (c4 e)) (c4 f) (lor (a7 d) (a7 e)) (a7 f) d e (d8 f) (land a.tt b.tt)=AC) \/
     (i3 ls a.tt b.tt (lor a.tt b.tt)=AC /\
     l a b (lor (c4 d) (c4 e)) (c4 f) (lor (a7 d) (a7 e)) (a7 f) d e (d8 f) (lor a.tt b.tt)=AC)):=by
 let Goal:=∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
  ((i3 ls a.tt b.tt (land a.tt b.tt)=AC /\
   k a b (lor (c4 d) (c4 e)) (c4 f) (lor (a7 d) (a7 e)) (a7 f) d e (d8 f) (land a.tt b.tt)=AC) \/
   (i3 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   l a b (lor (c4 d) (c4 e)) (c4 f) (lor (a7 d) (a7 e)) (a7 f) d e (d8 f) (lor a.tt b.tt)=AC))
 have u:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->(ls=0\/a.tt=ls) ->
   y7 k l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i z h;unfold y7 at h;simp only[d8] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (by tauto),h1⟩⟩
   . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (by tauto),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) z h3
 have zb:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C6 ls k l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C6 at h;simp only[d8] at h;rw[f0,af] at h;rcases h with h1 | h2
   . simp only[h9,G4] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte,af] at h1;have za:b.tt=ls:=beq_eq.mp r;rcases h1 with ze | zd
       . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl za))),ze⟩⟩
       . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inl za))),zd⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases j:ble (lor a.tt b.tt) ls
       . rw[j] at h1;simp only[ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (J1 j)))),h1⟩⟩
       . rw[j] at h1;simp at h1
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
 have zc:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C5 ls k l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C5 at h;simp only[d8] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . simp only[h9] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl (beq_eq.mp r)))),h1⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (J1 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I2 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
 have z1:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C1 ls l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C1 at h;simp only[d8] at h
   cases o:ble (lor a.tt (lor b.tt (i7 f))) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . simp only[h9] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (J1 j)))),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
     . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
   . simp only[o,h9,ae] at h
 have w:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   B3 l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold B3 at h;simp only[d8] at h;rw[f0,af] at h;rcases h with h1 | h2
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I2 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) n h2
 have z2:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C0 ls k l a d (d8 g) e (lor (c4 d) (c4 e)) (lor (a7 d) (a7 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C0 at h;simp only[d8] at h
   cases o:ble (lor b.tt (i7 f)) ls
   . simp only[o] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
     . simp only[h9] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (J1 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I2 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
     . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I2 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
     . rw[o4,o3] at h2;exact w a d f (b::e) (by simpa[be,bd] using i) n h2
 have v:∀ g d,ws'=d.reverse++g->ls=0 ->
   C2 k l (d8 g) d (c4 d) (a7 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a m ih =>
   intro d i z h;unfold C2 at h;simp only[d8] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[B8 d,B6 d] at h1;exact u a d m [] (by simpa using i) (inl z) h1
   . rw[B9,B7] at h2;exact ih (a::d) (by simpa[be,bd] using i) z h2
 have y:∀ g d,ws'=d.reverse++g ->
   C3 ls k l (d8 g) d (c4 d) (a7 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a m ih =>
   intro d i h;unfold C3 at h;simp only[d8] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[B8 d,B6 d,h9] at h1
     by_cases s:beq a.tt ls=AC
     . simp only[s,↓reduceIte] at h1;exact u a d m [] (by simpa using i) (inr (beq_eq.mp s)) h1
     . simp only[s,ae,↓reduceIte] at h1
       cases j:ble a.tt ls
       . rw[j] at h1;exact zc a d m [] (by simpa using i) (J1 j) h1
       . rw[j] at h1;exact zb a d m [] (by simpa using i) h1
   . rw[B9,B7] at h2;exact ih (a::d) (by simpa[be,bd] using i) h2
 have z0:∀ g d,ws'=d.reverse++g ->
   C4 ls k l (d8 g) d (c4 d) (a7 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 p ih =>
   intro d i h;unfold C4 at h;simp only[d8] at h
   cases o:ble (lor a2.tt (i7 p)) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . rw[B8 d,B6 d] at h1
       cases j:ble a2.tt ls
       . rw[j] at h1;exact z2 a2 d p [] (by simpa using i) (J1 j) h1
       . rw[j] at h1;exact z1 a2 d p [] (by simpa using i) h1
     . rw[B9,B7] at h2;exact ih (a2::d) (by simpa[be,bd] using i) h2
   . simp only[o,h9,ae] at h
 intro h;unfold v9 at h;rw[h9] at h
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte] at h;exact v ws' [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws' with
   | nil=>cases h
   | cons a m =>
    simp only[d8] at h;rw[h9] at h
    by_cases s:beq a.tt ls=AC
    . simp only[s,↓reduceIte] at h;rw[f0,af] at h;rcases h with h1 | h2
      . exact u a [] m [] rfl (inr (beq_eq.mp s)) h1
      . rw[Dk,Dj] at h2;exact z0 m [a] rfl h2
    . simp only[s,ae,↓reduceIte] at h;exact y (a::m) [] rfl h
lemma dB (ls:ℕ) (ws':W H) (zo:(ws'.map H.tt).Nodup) (o m:q9)
  {e k j:W H} {a b:H} (zh:ws'=e.reverse++a::(k.reverse++b::j))
  (n:(i3 ls a.tt b.tt (land a.tt b.tt)=AC /\
       o a b (lor (c4 e) (c4 k)) (c4 j) (lor (a7 e) (a7 k)) (a7 j) e k (d8 j) (land a.tt b.tt)=AC) \/
       (i3 ls a.tt b.tt (lor a.tt b.tt)=AC /\
       m a b (lor (c4 e) (c4 k)) (c4 j) (lor (a7 e) (a7 k)) (a7 j) e k (d8 j) (lor a.tt b.tt)=AC)) :
  v9 ls o m (d8 ws')=AC:=by
 have z0:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   y7 o m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩;unfold y7;simp only[d8];rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
     . exact inl h1
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩))
 have zp:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C6 ls o m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t ⟨m1,hr,hm⟩;unfold C6;simp only[d8];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;left;simp only[h9,G4]
     by_cases v:beq x.tt ls=AC
     . simp only[v,↓reduceIte,af];rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
       . exact inl h1
       . exact inr h2
     . simp only[v,ae,↓reduceIte];have p:x.tt≠ls:=fun he=>v (beq_eq.mpr he);rcases n with ⟨l,_⟩ | ⟨l,h2⟩
       . exact absurd (z5 l f i p) (Nat.not_lt.mpr (le_trans (M6 a.tt x.tt) t))
       . simp only[w5 (z5 l f i p),ae,↓reduceIte,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t ⟨m',g,by simpa[bd] using hm⟩)
 have zq:∀ d m0,ls≠0->a.tt≠ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C5 ls o m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i ⟨m1,hr,hm⟩;unfold C5;simp only[d8];rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
     . left;simp only[h9]
       by_cases v:beq x.tt ls=AC
       . simp only[v,↓reduceIte,h1]
       . simp only[v,ae,↓reduceIte];have zd:=z5 l f i (fun he=>v (beq_eq.mpr he));simp only[w5 (lt_of_lt_of_le zd (Bm a.tt x.tt)),w5 zd,ae,↓reduceIte,h1]
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) f i ⟨m',g,by simpa[bd] using hm⟩))
 have zk:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C1 ls m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q
   have z2:ls < lor a.tt b.tt:=by
    rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact absurd (z5 l f i p) (Nat.not_lt.mpr (le_trans (M6 a.tt b.tt) t))
    . exact z5 l f i p
   have r:ble (lor a.tt (lor x.tt (i7 tl))) ls=AB :=
    w5 (lt_of_lt_of_le z2 (eC (ws:=x::tl) q))
   unfold C1;simp only[d8,r];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,_⟩ | ⟨_,h2⟩
     . exact absurd (z5 l f i p) (Nat.not_lt.mpr (le_trans (M6 a.tt x.tt) t))
     . left;simp only[w5 z2,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩)
 have zb:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   (m a b (lor (c4 e) (c4 k)) (c4 j) (lor (a7 e) (a7 k)) (a7 j) e k (d8 j) (lor a.tt b.tt)=AC) ->
   B3 m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩ _;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩ ze;unfold B3;simp only[d8];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
   . rw[o4,o3];exact inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have zl:∀ d m0,ls≠0->a.tt≠ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C0 ls o m a e (d8 d) m0 (lor (c4 e) (c4 m0)) (lor (a7 e) (a7 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q;unfold C0;simp only[d8]
   cases zn:ble (lor x.tt (i7 tl)) ls
   . rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
       . left;simp only[h9];have zd:=z5 l f i p;simp only[w5 (lt_of_lt_of_le zd (Bm a.tt x.tt)),w5 zd,ae,↓reduceIte,h1]
       . exact inr (inl h2)
     . rw[o4,o3];exact inr (inr (ih (x::m0) f i (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩))
   . have zi:b.tt<=ls:=le_trans (Jp (ws:=x::tl) q) (ble_eq.mp zn)
     have ze:m a b (lor (c4 e) (c4 k)) (c4 j) (lor (a7 e) (a7 k)) (a7 j) e k (d8 j) (lor a.tt b.tt)=AC:=by
      rcases n with ⟨l,_⟩ | ⟨_,h2⟩
      . exact absurd (z5 l f i p) (Nat.not_lt.mpr (le_trans (Bm a.tt b.tt) zi))
      . exact h2
     rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
     . rw[o4,o3];exact inr (zb tl (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have za:∀ d p0,
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C2 o m (d8 d) p0 (c4 p0) (a7 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 ⟨p1,hr,hp⟩;unfold C2;simp only[d8];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B8 e,B6 e];exact z0 tl [] ⟨k,g,by simp⟩
   . rw[B9,B7];exact inr (ih (x::p0) ⟨p',g,by simpa[bd] using hp⟩)
 have zg:∀ d p0,ls≠0 ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C3 ls o m (d8 d) p0 (c4 p0) (a7 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f ⟨p1,hr,hp⟩;unfold C3;simp only[d8];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B8 e,B6 e,h9]
     by_cases w:beq x.tt ls=AC
     . simp only[w,↓reduceIte];exact z0 tl [] ⟨k,g,by simp⟩
     . simp only[w,ae,↓reduceIte];have i:x.tt≠ls:=fun he=>w (beq_eq.mpr he)
       cases zf:ble x.tt ls
       . exact zq tl [] f i ⟨k,g,by simp⟩
       . exact zp tl [] f i (ble_eq.mp zf) ⟨k,g,by simp⟩
   . rw[B9,B7];exact inr (ih (x::p0) f ⟨p',g,by simpa[bd] using hp⟩)
 have zj:∀ d p0,ls≠0->(∀ z ∈ d,z.tt≠ls) ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C4 ls o m (d8 d) p0 (c4 p0) (a7 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f hne ⟨p1,hr,hp⟩;have y:a ∈ x::tl:=by rw[hr];simp
   have q:b ∈ x::tl:=by rw[hr];simp
   have i:a.tt≠ls:=hne a y;have p:b.tt≠ls:=hne b q
   have r:ble (lor x.tt (i7 tl)) ls=AB:=by
    apply w5;rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact lt_of_lt_of_le (z5 l f i p) (le_trans (M6 a.tt b.tt) (Jp (ws:=x::tl) y))
    . exact lt_of_lt_of_le (z5 l f i p) (eD (ws:=x::tl) y q)
   unfold C4;simp only[d8,r];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B8 e,B6 e]
     cases zf:ble x.tt ls
     . exact zl tl [] f i (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
     . exact zk tl [] f i (ble_eq.mp zf) (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
   . rw[B9,B7];exact inr (ih (x::p0) f (fun z hz=>hne z (by simp[hz])) ⟨p',g,by simpa[bd] using hp⟩)
 unfold v9;rw[h9]
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte];exact za ws' [] ⟨e,zh,by simp⟩
 . simp only[h0,ae,↓reduceIte];have f:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws' with
   | nil=>cases e.reverse<;>simp at zh
   | cons hd z1 =>
    simp only[d8];rw[h9]
    by_cases w:beq hd.tt ls=AC
    . simp only[w,↓reduceIte];rw[f0,af];rcases t1 zh with ⟨rfl,h0'⟩ | ⟨p',rfl,u⟩
      . simp only[cs] at h0';rcases h0' with ⟨rfl,u⟩;left;exact z0 z1 [] ⟨k,u,by simp⟩
      . have zm:∀ z ∈ z1,z.tt≠ls:=fun z hz he =>
         (bf.mp zo).1 (az.mpr ⟨z,hz,he.trans (beq_eq.mp w).symm⟩)
        right;rw[Dk,Dj];exact zj z1 [hd] f zm ⟨p',u,rfl⟩
    . simp only[w,ae,↓reduceIte];exact zg (hd::z1) [] f ⟨e,zh,by simp⟩
lemma U8 (ls:ℕ) (i k:y9) (fAnd fOr:q9)
  (hA:∀ a b g d f h tt,
   i a b g (a7 h) d f (g7 h) tt =
   fAnd a b (lor (c4 d) (c4 f)) (c4 h) g (a7 h) d f (d8 h) tt)
  (hO:∀ a b g d f h tt,
   k a b g (a7 h) d f (g7 h) tt =
   fOr a b (lor (c4 d) (c4 f)) (c4 h) g (a7 h) d f (d8 h) tt)
  (ws:W H) :
  G3 ls i k (g7 ws)=v9 ls fAnd fOr (d8 ws):=by
 have n:∀ a d e f g,H2 i k a d (g7 e) f g=y7 fAnd fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H2,y7,g7,d8] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have t:∀ a d e f g,Hf ls i k a d (g7 e) f g=C6 ls fAnd fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Hf,C6,g7,d8] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have u:∀ a d e f g,He ls i k a d (g7 e) f g=C5 ls fAnd fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[He,C5,g7,d8] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have r:∀ a d e f g,P3 ls k a d (g7 e) f g=C1 ls fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P3,C1,g7,d8] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have m:∀ a d e f g,O5 k a d (g7 e) f g=B3 fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O5,B3,g7,d8] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have s:∀ a d e f g,P2 ls i k a d (g7 e) f g=C0 ls fAnd fOr a d (d8 e) f (lor (c4 d) (c4 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P2,C0,g7,d8] at ih ⊢;rw[hA,hO,o4,m,ih (b::f) (lor g b.s0)]
 have q:∀ e d j,P4 i k (g7 e) d j=C2 fAnd fOr (d8 e) d (c4 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[P4,C2,g7,d8] at ih ⊢;rw[B9,ih,B8 d,n]
 have p:∀ e d j,Dw ls i k (g7 e) d j=C3 ls fAnd fOr (d8 e) d (c4 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Dw,C3,g7,d8] at ih ⊢;rw[B9,ih,B8 d,u,t,n]
 have o:∀ e d j,P5 ls i k (g7 e) d j=C4 ls fAnd fOr (d8 e) d (c4 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[P5,C4,g7,d8] at ih ⊢;rw[B9,ih,B8 d,s,r]
 unfold G3 v9
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[g7,d8] at hg ⊢;rw[Dk a,hg,o l [a] a.s0,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma U4 (ck:H->ac) (ls:ℕ) (i k:u4) (fAnd fOr:q9)
  (hA:∀ a b g d f h tt,
   i a (ck a) b (ck b) g (c4 h) d f (e7 ck h) tt =
   fAnd a b g (c4 h) (lor (a7 d) (a7 f)) (a7 h) d f (d8 h) tt)
  (hO:∀ a b g d f h tt,
   k a (ck a) b (ck b) g (c4 h) d f (e7 ck h) tt =
   fOr a b g (c4 h) (lor (a7 d) (a7 f)) (a7 h) d f (d8 h) tt)
  (ws:W H) :
  u9 ls i k (e7 ck ws)=v9 ls fAnd fOr (d8 ws):=by
 have n:∀ a d e f g,H3 i k a (ck a) d (e7 ck e) f g=y7 fAnd fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H3,y7,e7,d8] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have t:∀ a d e f g,Hh ls i k a (ck a) d (e7 ck e) f g=C6 ls fAnd fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Hh,C6,e7,d8] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have u:∀ a d e f g,Hg ls i k a (ck a) d (e7 ck e) f g=C5 ls fAnd fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Hg,C5,e7,d8] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have r:∀ a d e f g,P7 ls k a (ck a) d (e7 ck e) f g=C1 ls fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P7,C1,e7,d8] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have m:∀ a d e f g,O6 k a (ck a) d (e7 ck e) f g=B3 fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O6,B3,e7,d8] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have s:∀ a d e f g,P6 ls i k a (ck a) d (e7 ck e) f g=C0 ls fAnd fOr a d (d8 e) f g (lor (a7 d) (a7 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P6,C0,e7,d8] at ih ⊢;rw[hA,hO,o3,m,ih (b::f) (lor g b.s1)]
 have q:∀ e d j,P8 i k (e7 ck e) d j=C2 fAnd fOr (d8 e) d j (a7 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[P8,C2,e7,d8] at ih ⊢;rw[B7,ih,B6 d,n]
 have p:∀ e d j,Dx ls i k (e7 ck e) d j=C3 ls fAnd fOr (d8 e) d j (a7 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Dx,C3,e7,d8] at ih ⊢;rw[B7,ih,B6 d,u,t,n]
 have o:∀ e d j,P9 ls i k (e7 ck e) d j=C4 ls fAnd fOr (d8 e) d j (a7 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[P9,C4,e7,d8] at ih ⊢;rw[B7,ih,B6 d,s,r]
 unfold u9 v9
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[e7,d8] at hg ⊢;rw[Dj a,hg,o l [a] a.s1,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma If (n k g d ls pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (l1:f5) :
  F9 n k g d ls pz j ws l1 [] 0 =
   G3 ls (F7 k g d pz j ws) (F8 n k g d pz j ws) l1:=by
 let dA:=U2 g d pz j ws;let dO:=U7 n g d pz j ws;let fA:=F7 k g d pz j ws;let fO:=F8 n k g d pz j ws
 have hF:∀ a f e i h,Am k dA dO a a.tt a.lo a.hi f e i h=H2 fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Am,H2] at ih ⊢;rw[ih];rfl
 have t:∀ a f e i h,Dm k ls dO a a.tt a.lo a.hi f e i h=P3 ls fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Dm,P3] at ih ⊢;rw[ih];rfl
 have p:∀ a f e i h,Cx k dO a a.tt a.lo a.hi f e i h=O5 fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Cx,O5] at ih ⊢;rw[ih];rfl
 have u:∀ a f e i h,Dl k ls dA dO a a.tt a.lo a.hi f e i h=P2 ls fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Dl,P2] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Dn k dA dO e f l=P4 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a m allTT q ih=>intro f l;dsimp only[Dn,P4] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Do k ls dA dO e f l=P5 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 m allTT rest2 ih=>intro f l;dsimp only[Do,P5] at ih ⊢;rw[ih,u,t]
 change F9 n k g d ls pz j ws l1 [] 0=G3 ls fA fO l1;unfold F9 G3
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma Jc (n k g d ls pz:ℕ) (j:ℕ->ℕ->W H->ac) (ws:W H) (l1:d9) :
  V3 n k g d ls pz j ws l1 =
  u9 ls (fun a _ b _=>D2 k g d pz j ws a b)
         (fun a _ b _=>D3 n k g d pz j ws a b) l1:=by
 let dA:=V4 g d pz j ws;let dO:=V5 n g d pz j ws;let fA:u4:=fun a _ b _=>D2 k g d pz j ws a b;let fO:u4:=fun a _ b _=>D3 n k g d pz j ws a b
 have hF:∀ a ka f e i h,An k dA dO a a.tt a.lo a.hi f e i h=H3 fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[An,H3] at ih ⊢;rw[ih];rfl
 have t:∀ a ka f e i h,Dq k ls dO a a.tt a.lo a.hi f e i h=P7 ls fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Dq,P7] at ih ⊢;rw[ih];rfl
 have p:∀ a ka f e i h,Cy k dO a a.tt a.lo a.hi f e i h=O6 fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Cy,O6] at ih ⊢;rw[ih];rfl
 have u:∀ a ka f e i h,Dp k ls dA dO a a.tt a.lo a.hi f e i h=P6 ls fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Dp,P6] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Dr k dA dO e f l=P8 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a ka m allTT q ih=>intro f l;dsimp only[Dr,P8] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Ds k ls dA dO e f l=P9 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 ka2 m allTT rest2 ih=>intro f l;dsimp only[Ds,P9] at ih ⊢;rw[ih,u,t]
 change V3 n k g d ls pz j ws l1=u9 ls fA fO l1;unfold V3 u9
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a ka m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma H8 (n o j:ℕ) (d:ac) (i sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (k m:q9)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AC ->
   k a b (lor (c4 f) (c4 g)) (c4 e) (lor (a7 f) (a7 g)) (a7 e) f g (d8 e) (land a.tt b.tt)=AC ->
   (j8 n o j d i sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d f) (a8 d g)) f g e AB).any (fun s=>l s.ls s.pz s.ws)=AC)
  (t:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AC ->
   m a b (lor (c4 f) (c4 g)) (c4 e) (lor (a7 f) (a7 g)) (a7 e) f g (d8 e) (lor a.tt b.tt)=AC ->
   (j8 n o j d i sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d f) (a8 d g)) f g e AC).any (fun s=>l s.ls s.pz s.ws)=AC) :
  v9 ls k m (d8 (e8 ws))=AC ->
   (k8 n o j d i sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC:=by
 intro h;obtain ⟨f,a,g,b,e,p,q⟩:=cR ls (e8 ws) k m h;rw[Ig];refine ⟨f,a,g,b,e,p,?_⟩;rcases q with ⟨hp,hd⟩ | ⟨hp,hd⟩
 . exact inl (r a b f g e p hp hd)
 . exact inr (t a b f g e p hp hd)
lemma H6 (n o i:ℕ) (d:ac) (h sz ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H)
  (t:(ws.map H.tt).Nodup) (j m:q9)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (j8 n o i d h sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d f) (a8 d g)) f g e AB).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AC /\
   j a b (lor (c4 f) (c4 g)) (c4 e) (lor (a7 f) (a7 g)) (a7 e) f g (d8 e) (land a.tt b.tt)=AC)
  (u:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (j8 n o i d h sz ls pz ws a b (d6 d a) (d6 d b) (lor (a8 d f) (a8 d g)) f g e AC).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   m a b (lor (c4 f) (c4 g)) (c4 e) (lor (a7 f) (a7 g)) (a7 e) f g (d8 e) (lor a.tt b.tt)=AC) :
  (k8 n o i d h sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC ->
   v9 ls j m (d8 (e8 ws))=AC:=by
 intro l;rw[Ig] at l;obtain ⟨f,a,g,b,e,p,q⟩:=l;have hnd':((e8 ws).map H.tt).Nodup:=((I5 ws).map H.tt).nodup_iff.mpr t;apply dB ls (e8 ws) hnd' j m p;rcases q with h1 | h2
 . exact inl (r a b f g e p h1)
 . exact inr (u a b f g e p h2)
lemma In (n k e d ls pz:ℕ) (i:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (j:ℕ) (l m f:W H) :
  (AA AB
   (F7 k e (shiftRight e 5) pz i ws a b j (a7 f) l m (g7 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (j8 n k e AB d (succ d) ls pz ws a b a.s0 b.s0 j l m f AB).any
   (fun s=>i s.ls s.pz s.ws):=by
 unfold F7 U2 j4 j8;simp only[h9,Ch,Br,g4,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have h:ble (succ d) d=AB:=w5 (by omega);have g:ble (succ (succ d)) d=AB:=w5 (by omega)
 cases i3 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor j (a8 AB f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) k
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e<;>cases n1 (land a.tt b.tt) ws<;>simp[h,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[h,g,m6]
lemma It (g l e d ls pz:ℕ) (j:ℕ->ℕ->W H->ac)
  (ws:W H) (a b:H) (k:ℕ) (m n f:W H) :
  (AA AB
   (F8 g l e (shiftRight e 5) pz j ws a b k (a7 f) m n (g7 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (j8 g l e AB d (succ d) ls pz ws a b a.s0 b.s0 k m n f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold F8 U7 j5 j8;simp only[h9,Ch,Br,g4,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have i:ble (succ d) d=AB:=w5 (by omega);have h:ble (succ (succ d)) d=AB:=w5 (by omega)
 cases i3 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (a8 AB f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e<;>cases n3 g (lor a.tt b.tt) ws<;>simp[i,h]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 g (lor a.tt b.tt) ws<;>simp[i,h,m6]
lemma Ji (i l d e ls pz:ℕ) (g:ℕ->ℕ->W H->ac) (ws:W H) :
  F9 i l d (shiftRight d 5) ls pz g ws (g7 (e8 ws)) [] 0=AC ->
   (k8 i l d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;rw[If] at h
 rw[U8 ls _ _
  (fun a b _ _ q m j k f tt=>F7 l d (shiftRight d 5) pz g ws a b q m j k (g7 (k5 f)) tt)
  (fun a b _ _ q m j k f tt=>F8 i l d (shiftRight d 5) pz g ws a b q m j k (g7 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g3])
  (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)] at h
 refine H8 i l d AB e (succ e) ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ n p;simp only[g3] at p;have o:=In i l d e ls pz g ws a b (lor (a7 j) (a7 k)) j k f;simp only[d6,g4] at o ⊢;rw[<- o];exact f7 n p
 . intro a b j k f _ n p;simp only[g3] at p;have o:=It i l d e ls pz g ws a b (lor (a7 j) (a7 k)) j k f;simp only[d6,g4] at o ⊢;rw[<- o];exact f7 n p
lemma Io (h k d e ls pz:ℕ) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (p:(ws.map H.tt).Nodup) :
  (k8 h k d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   F9 h k d (shiftRight d 5) ls pz g ws (g7 (e8 ws)) [] 0=AC:=by
 intro o;rw[If]
 rw[U8 ls _ _
  (fun a b _ _ n l i j f tt=>F7 k d (shiftRight d 5) pz g ws a b n l i j (g7 (k5 f)) tt)
  (fun a b _ _ n l i j f tt=>F8 h k d (shiftRight d 5) pz g ws a b n l i j (g7 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g3])
  (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)]
 refine H6 h k d AB e (succ e) ls pz g ws p _ _ ?_ ?_ o
 . intro a b i j f _ hk;have m:=In h k d e ls pz g ws a b (lor (a7 i) (a7 j)) i j f;simp only[d6,g4] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g3,g4] using hd⟩
 . intro a b i j f _ hk;have m:=It h k d e ls pz g ws a b (lor (a7 i) (a7 j)) i j f;simp only[d6,g4] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g3,g4] using hd⟩
lemma U6 (i t e d sz ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H)
  (u:sz<=d) (f:ac) (a b:H) (q:ℕ) (p r g:W H) :
  (AA AB
   (let o:=sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (E0 i t e (shiftRight e 5) d sz pz k ws f a b q (a7 g) p r (g7 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) o
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land o e) e))
   (i3 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (j8 i t e AB d sz ls pz ws a b a.s0 b.s0 q p r g f).any (fun s=>k s.ls s.pz s.ws):=by
 have n:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have m:ble sz d=AC:=ble_eq.mpr u;have h:∀ c:ac,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:ac,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c1&&c2)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have j:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c2&&c1)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have l:∀ x1 x2 x3 x4:ac,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold E0 j4 j5 j8
 simp only[h9,G4,Ch,Br,g4,n,m,
  al,ak,aj,an,ao,ap]
 cases f
 . simp only[ae,↓reduceIte]
   cases i3 ls a.tt b.tt (land a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m5,m6];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
 . simp only[↓reduceIte]
   cases i3 ls a.tt b.tt (lor a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 i (lor a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m5,m6];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
lemma eI (i l d e sz ls pz:ℕ) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (t:sz<=e) :
  N6 i l d (shiftRight d 5) e sz ls pz g ws (g7 (e8 ws)) [] 0=AC ->
   (k8 i l d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;unfold N6 at h
 rw[U8 ls _ _
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E0 i l d (shiftRight d 5) e sz pz g ws AB a b r m j k (g7 (k5 f)) tt n (land a.lo b.lo) (land a.hi b.hi)) (beq (land n d) d))
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E0 i l d (shiftRight d 5) e sz pz g ws AC a b r m j k (g7 (k5 f)) tt n (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land n d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g3])
  (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)] at h
 refine H8 i l d AB e sz ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ o q;simp only[g3] at q;have p:=U6 i l d e sz ls pz g ws t AB a b (lor (a7 j) (a7 k)) j k f;simp only[ae,↓reduceIte,d6,g4] at p ⊢;rw[<- p];exact f7 o q
 . intro a b j k f _ o q;simp only[g3] at q;have p:=U6 i l d e sz ls pz g ws t AC a b (lor (a7 j) (a7 k)) j k f;simp only[↓reduceIte,d6,g4] at p ⊢;rw[<- p];exact f7 o q
lemma cT (h k d e sz ls pz:ℕ) (g:ℕ->ℕ->W H->ac) (ws:W H)
  (q:(ws.map H.tt).Nodup) (p:sz<=e) :
  (k8 h k d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   N6 h k d (shiftRight d 5) e sz ls pz g ws (g7 (e8 ws)) [] 0=AC:=by
 intro hkids;unfold N6
 rw[U8 ls _ _
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E0 h k d (shiftRight d 5) e sz pz g ws AB a b o l i j (g7 (k5 f)) tt m (land a.lo b.lo) (land a.hi b.hi)) (beq (land m d) d))
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E0 h k d (shiftRight d 5) e sz pz g ws AC a b o l i j (g7 (k5 f)) tt m (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land m d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g3])
  (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)]
 refine H6 h k d AB e sz ls pz g ws q _ _ ?_ ?_ hkids
 . intro a b i j f _ hk;have n:=U6 h k d e sz ls pz g ws p AB a b (lor (a7 i) (a7 j)) i j f;simp only[ae,↓reduceIte,d6,g4] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g3,g4] using hd⟩
 . intro a b i j f _ hk;have n:=U6 h k d e sz ls pz g ws p AC a b (lor (a7 i) (a7 j)) i j f;simp only[↓reduceIte,d6,g4] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g3,g4] using hd⟩
lemma Bz (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W H->ac) (ws:W H)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   t7 i l e j ls pz d k ws o g=AC ->
    (w9 i l e f sz ls pz ws o g (a7 g)).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have p:ble sz f=AC:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (t7 i l e j ls pz d k ws m (a::g)) AC _=AC at h;rw[f0,af] at h;simp only[w9,aq,af];rcases h with h1 | h2
  . left;unfold J0;simp only[Cv,h9,Kx,g4] at h1
    by_cases hw:beq (lor j a.s1) l=AC
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:E4 ls a.tt (xor i a.tt)=AC
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AC
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:v0 i (xor i a.tt) ws=AC
          . simp only[hf,↓reduceIte,G4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m5,List.any_cons,bc,bq,p,ak,
             <- u,g4,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a8 AB g) (a8 AB m)) a.a0) l=AC
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AC
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AC
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (a8 AB g) (a8 AB m)) a.a0) a.s0) l=AC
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
lemma F0 (j e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (i f:ℕ) (k l:W H) (g:d9) (tt:ℕ) :
  D2 j e d pz h ws a b i f k l g tt =
  p3 j e d pz AB h ws a AB b AB i f k l g tt:=by
 unfold D2 V4 p3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[h9]
lemma F3 (i k e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a b:H) (j f:ℕ) (l m:W H) (g:d9) (tt:ℕ) :
  D3 i k e d pz h ws a b j f l m g tt =
  p4 i k e d pz AB h ws a AB b AB j f l m g tt:=by
 unfold D3 V5 p4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[h9]
lemma I6 (l e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (j f:ℕ) (i k:W H) (g:d9) (tt:ℕ) :
  O4 l e d pz h ws a ka b kb j f i k g tt =
  p3 l e d pz AB h ws a ka b kb j f i k g tt:=by
 unfold O4
 cases ka<;>cases kb
 . exact F0 ..
 . simp[U5,p3,h9]
 . simp[U5,p3,h9]
 . rfl
lemma I9 (i m e d pz:ℕ) (h:ℕ->ℕ->W H->ac) (ws:W H)
  (a:H) (ka:ac) (b:H) (kb:ac) (k f:ℕ) (j l:W H) (g:d9) (tt:ℕ) :
  O8 i m e d pz h ws a ka b kb k f j l g tt =
  p4 i m e d pz AB h ws a ka b kb k f j l g tt:=by
 unfold O8
 cases ka<;>cases kb
 . exact F3 ..
 . simp[U9,p4,h9]
 . simp[U9,p4,h9]
 . rfl
lemma Bg {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {k f:ℕ} {j l:W H} {g:d9} {tt:ℕ} :
  p3 m e d pz w0 i ws a AB b AB k f j l g tt=AC ->
  p3 m e d pz w0 i ws a ka b kb k f j l g tt=AC:=by
 unfold p3;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h9]<;>tauto
lemma Bh {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W H->ac} {ws:W H}
  {a:H} {ka:ac} {b:H} {kb:ac} {l f:ℕ} {k m:W H} {g:d9} {tt:ℕ} :
  p4 j n e d pz w0 i ws a AB b AB l f k m g tt=AC ->
  p4 j n e d pz w0 i ws a ka b kb l f k m g tt=AC:=by
 unfold p4;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h9]<;>tauto
abbrev e6 (guard:ℕ) (isOr:ac) (a b:H):H :=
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
abbrev D7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W H->ac) (ws:W H) (isOr:ac) (a b:H) (pre mid post:W H):ac :=
 z3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (z3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    z3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    z3 (xor zlo zhi) fun zs1 =>
    z3 (lor (lor (lor (c4 pre) (c4 mid)) (c4 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:H->W H->ac):ac :=
      AA AB (z3 (land zlo zs1) fun zs0=>z3 (xor zs1 zs0) fun za0=>AA (j4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>E2 pre mid (d8 post) fun r=>k nw r) (j5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>E2 pre mid (d8 post) fun r=>k nw r) isOr) (AA (n1 tt ws) (n3 cell tt ws) isOr)
     AA (AA (AA (z3 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (j7 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (z3 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (z3 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma T0 (nw a b:H) (e f d:W H) :
  a8 AB (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty) =
   lor (a7 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 have hp:AW (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty)
   (nw::a::b::e9 e f d):=by
  cases e.isEmpty
  . exact (List.Perm.cons nw (List.Perm.swap a b _)).trans (List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (A8 e f d))))
  . exact List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (A8 e f d)))
 rw[I8 AB hp];exact cZ nw a b e f d
lemma D0 (nw a:H) (e f d:W H) :
  a8 AB (nw::a::n6 e f d) =
   lor (lor (lor (lor (a7 e) (a7 f)) (a7 d)) nw.s0) a.s0:=by
 rw[I8 AB (List.Perm.cons nw (List.Perm.cons a (A8 e f d)))];exact dH nw a e f d
lemma gO (m j d e sz ls pz:ℕ) (u k:ℕ->ℕ->W H->ac) (ws:W H)
  (zl:succ sz=e) :
  J7 m j d (shiftRight d 5) (a7 ws) (d7 ws) ls pz u k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k8 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC \/
   t7 m j d (a7 ws) ls pz AC u ws ws []=AC:=by
 have zc:ble (sub sz 1) e=AC:=ble_eq.mpr (by change sz - 1<=e;omega);have zb:ble sz e=AC:=ble_eq.mpr (by omega);have za:ble (succ sz) e=AC:=ble_eq.mpr (by omega);have zf:beq sz e=AB:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have ze:beq (succ sz) e=AC:=beq_eq.mpr zl;have zd:beq (succ (succ sz)) e=AB:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:∀ (ck':H->ac) (q:ac) a b g i f,
   e8 ws=g.reverse++a::(i.reverse++b::f) ->
   i3 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if q then p4 m j d (shiftRight d 5) pz (beq (a7 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (e7 ck' f) (lor a.tt b.tt)
    else p3 j d (shiftRight d 5) pz (beq (a7 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c4 g) (c4 i)) (c4 f) g i (e7 ck' f) (land a.tt b.tt))=AC ->
   (j8 m j d AC e sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) g i f q).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p3,p4,ae,↓reduceIte] at o h;obtain ⟨zm,h⟩:=f6 h;rw[f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,o,zm,ai,zc,zb,za,zf,ze,zd,
    aj,ak,an,ao,ap,j3]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1
     first | unfold N7 at h1 | unfold O0 at h1
     obtain ⟨hf,h1⟩:=f6 h1;simp only[j3] at hb
     (first | unfold j4 at h1 | unfold j5 at h1);simp only[z8,m3] at h1
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f6 h2;obtain ⟨hb,h2⟩:=f6 h2;simp only[j3] at hb
     first | unfold G1 at h2 | unfold G2 at h2
     obtain ⟨zi,h2⟩:=f6 h2;obtain ⟨v,h2⟩:=f6 h2;simp only[j3] at v;obtain ⟨r,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold j4 at h2 | unfold j5 at h2);simp only[z8,m3] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=C9 j (e6 d AB a b) a g i (e7 ck' f);simp only[m3,<- z4,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=C9 j (e6 d AC a b) a g i (e7 ck' f);simp only[m3,<- z4,e6,↓reduceIte] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zi,hb⟩,v⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f6 h3;obtain ⟨hb,h3⟩:=f6 h3;simp only[j3] at hb
     first | unfold G1 at h3 | unfold G2 at h3
     obtain ⟨zh,h3⟩:=f6 h3;obtain ⟨v,h3⟩:=f6 h3;simp only[j3] at v;obtain ⟨r,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold j4 at h3 | unfold j5 at h3);simp only[z8,m3] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=C9 j (e6 d AB a b) b g i (e7 ck' f);simp only[m3,<- z4,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=C9 j (e6 d AC a b) b g i (e7 ck' f);simp only[m3,<- z4,e6,↓reduceIte] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,v⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zg,h4⟩:=f6 h4;have z2:a7 (e8 ws)=j:=by rw[F6];exact beq_eq.mp zg
     first | unfold Cb at h4 | unfold Ce at h4
     obtain ⟨z1,h4⟩:=f6 h4;obtain ⟨z,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at z=>arg 1;arg 1;rw[<- z2]
     (first | unfold j4 at h4 | unfold j5 at h4);simp only[z8,m3] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hc:=(T0 (e6 d AB a b) a b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     | (have hc:=(T0 (e6 d AC a b) a b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     right;exact ag.mpr ⟨z1,ag.mpr ⟨z,h4⟩⟩)
 let ck (w:H):=beq (land (sub pz w.c) d) d
 have y:∀ (ck':H->ac) (fA fO:u4),
   (∀ a b p l g i f tt,fA a (ck' a) b (ck' b) p l g i f tt=AC->p3 j d (shiftRight d 5) pz (beq (a7 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   (∀ a b p l g i f tt,fO a (ck' a) b (ck' b) p l g i f tt=AC->p4 m j d (shiftRight d 5) pz (beq (a7 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   u9 ls fA fO (e7 ck' (e8 ws))=AC ->
    (k8 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' fA fO zo zn z0
  rw[U4 ck' ls fA fO
   (fun a b p l _ _ g i f tt=>fA a (ck' a) b (ck' b) p l g i (e7 ck' (k5 f)) tt)
   (fun a b p l _ _ g i f tt=>fO a (ck' a) b (ck' b) p l g i (e7 ck' (k5 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g3])
   (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)] at z0
  exact H8 m j d AC e sz ls pz k ws _ _
   (fun a b g i f t o h=>by simpa only[d6,j3] using x ck' AB a b g i f t o (by simpa only[g3,ae,↓reduceIte] using zo a b _ _ g i _ _ h))
   (fun a b g i f t o h=>by simpa only[d6,j3] using x ck' AC a b g i f t o (by simpa only[g3,↓reduceIte] using zn a b _ _ g i _ _ h)) z0
 unfold J7
 cases n:beq (a7 ws) j
 . rw[Jr,m3,Ka]
   cases (e8 ws).filter (fun w=>!j6 (xor j (d7 ws)) w) with
   | nil =>
    rw[f0,af];rintro (hb | hu)
    . left;unfold Cr at hb;rw[W3] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,I6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,I9];exact id) hb
    . exact inr hu
   | cons u1 zk =>
    cases zk with
    | nil =>
     rw[f0,af];rintro (hb | hu)
     . left;unfold Cs at hb
       exact y (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I6] at h;exact h) | (rw[F0] at h;exact Bg h))
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I9] at h;exact h) | (rw[F3] at h;exact Bh h)) hb
     . exact inr hu
    | cons u2 zj =>
     cases zj with
     | nil =>
      intro hb;left;unfold Ct at hb
      exact y (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I6] at h;exact h) | (rw[F0] at h;exact Bg h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I9] at h;exact h) | (rw[F3] at h;exact Bh h)) hb
     | cons u3 tl3 =>
      intro hb;left;rw[Jc] at hb;exact y (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F0] at h;exact Bg h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F3] at h;exact Bh h) hb
 . rw[f0,af];rintro (hb | hu)
   . left;rw[W3] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) hb
   . exact inr hu
lemma gN (l j e d ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H) :
  P0 l j e (shiftRight e 5) (a7 ws) ls pz k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k8 l j e AC d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AC:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AC:=beq_eq.mpr rfl;have v:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold P0
 cases beq (a7 ws) j
 . intro x
   rw[U4 (fun _=>AB) ls _ _
    (fun a b y p _ _ g i f tt=>M7 j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun a b y p _ _ g i f tt=>M8 l j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g3])
    (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)] at x
   refine H8 l j e AC d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[M7,M8] at h;simp only[g3] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨z,h⟩:=f6 h;obtain ⟨m,h⟩:=f6 h;obtain ⟨n,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[j3] at hb m;rw[f0] at m
    (first | unfold j4 at h | unfold j5 at h);simp only[z8,m3] at h
    unfold j8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     aq,bc,m5,m6,af,bq,d6]
    first
    | (have hd:=S9 j (e6 e AB a b) g i (e7 (fun _=>AB) f);simp only[m3,<- D1,e6,ae,↓reduceIte] at hd;rw[hd] at n)
    | (have hd:=S9 j (e6 e AC a b) g i (e7 (fun _=>AB) f);simp only[m3,<- D1,e6,↓reduceIte] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[X0];unfold Cn;refine H8 l j e AC d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f6 h;rw[f0,af] at h;unfold j8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,d6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f6 h1;simp only[j3] at hb;obtain ⟨m,h1⟩:=f6 h1;simp only[j3] at m;obtain ⟨n,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
      (first | unfold j4 at h1 | unfold j5 at h1);simp only[t6,g3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
      first
      | (have hd:=T9 j (e6 e AB a b) g i (d8 f);simp only[g3,<- D1,e6,ae,↓reduceIte] at hd;rw[hd] at n)
      | (have hd:=T9 j (e6 e AC a b) g i (d8 f);simp only[g3,<- D1,e6,↓reduceIte] at hd;rw[hd] at n)
      rw[f0] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f0,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f6 h2;obtain ⟨z1,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j4 at h2 | unfold j5 at h2);simp only[t6,g3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(D0 (e6 e AB a b) a g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D0 (e6 e AC a b) a g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f6 h3;obtain ⟨z0,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j4 at h3 | unfold j5 at h3);simp only[t6,g3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(D0 (e6 e AB a b) b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D0 (e6 e AC a b) b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma gP (m n e d sz ls pz:ℕ) (k:ℕ->ℕ->W H->ac) (ws:W H)
  (hsz:succ sz < d) :
  P1 m n e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) k ws (d8 (e8 ws))=AC ->
   (k8 m n e AC d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have w:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j f,
   e8 ws=i.reverse++a::(j.reverse++b::f) ->
   i3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   D7 m n e d sz pz k ws l a b i j f=AC ->
   (j8 m n e AC d sz ls pz ws a b a.s1 b.s1 (lor (c4 i) (c4 j)) i j f l).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro l a b i j f _ g h
  cases l<;>(
   simp only[D7,ae,↓reduceIte] at g h;rw[j2] at h;obtain ⟨z,h⟩:=f6 h;rw[j2,j2,j2,j2,f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,j3]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only[j3] at hb;rw[j2,j2] at h1;(first | unfold j4 at h1 | unfold j5 at h1);simp only[t6,g3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only[j3] at hb;rw[j2] at h2;obtain ⟨y,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw[j2,j2] at h2;(first | unfold j4 at h2 | unfold j5 at h2);simp only[t6,g3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only[j3] at hb;rw[j2] at h3;obtain ⟨x,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw[j2,j2] at h3;(first | unfold j4 at h3 | unfold j5 at h3);simp only[t6,g3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[j2] at h4;obtain ⟨q,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw[j2,j2] at h4;(first | unfold j4 at h4 | unfold j5 at h4);simp only[t6,g3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f6 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold P1
 exact H8 m n e AC d sz ls pz k ws _ _
  (fun a b i j f p g h=>by simpa only[d6,j3] using o AB a b i j f p g (by simpa only[D7,j2,ae,↓reduceIte] using h))
  (fun a b i j f p g h=>by simpa only[d6,j3] using o AC a b i j f p g (by simpa only[D7,j2,↓reduceIte] using h))
lemma gC (f i m g e k2:ℕ) (p:ac×i0) :
  l5 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AC ->
   (w6 i p.2.ws||(t9 f g e (succ (succ k2)) p).any
    (fun q=>l5 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases s:p.1
 . unfold l5 t9;simp only[s,ae,↓reduceIte,aj,an,U3];unfold W6;simp only[f0,W9,g4,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs]
     cases n:beq (i1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:i1 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r;have hne:i1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at n;cases n
        omega
       exact eI f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ p.2.ws w d
     . rw[n] at d;rw[beq_eq.mp n];exact Ji f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
 . unfold l5 t9;simp only[s,↓reduceIte,ai,ao,U3];unfold X1;simp only[f0,W9,X0,Jz,Jf,g4,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;have hle_all:i1 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (i1 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AV,bs,af];have hneT:i1 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at j;cases j
       cases l:beq (i1 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d;have hne0:i1 p.2.ws≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (i1 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d;have hne1:succ (i1 p.2.ws)≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at k;cases k
           have v:succ (i1 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact gP f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Bz f g e (a8 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;have t:succ (i1 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases gO f g e (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws t (by simpa[g4] using d) with hb | hu
           . exact inl hb
           . exact inr (Bz f g e (a8 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g4] using hu))
       . rw[l] at d;rw[af] at d;have u:i1 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact gN f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[g4] using hb)
         . right
           have y:AB=ble (succ (i1 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (i1 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Bz f g e (a8 AB p.2.ws) (succ (succ (succ k2))) (i1 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs];rw[beq_eq.mp j];exact Ji f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
lemma cQ (f d g i e k2:ℕ) (ps:W (ac×i0))
  (k:ps.all (fun p=>!w6 d p.2.ws)=AC)
  (j:(ps.flatMap (t9 f i e (succ (succ k2)))).all
   (fun q=>!l5 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  ps.all (fun p=>!l5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w6 d p.2.ws=AB:=by simpa using k p hp
 rw[cj]
 cases h:l5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=gC f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (t9 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma T7 (g d f h e k2:ℕ) (rs:W i0)
  (j:rs.all (fun s=>!w6 d s.ws)=AC)
  (i:(rs.flatMap (fun s=>t9 g h e (succ (succ k2)) (AC,s))).all
   (fun q=>!l5 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  rs.all (fun s=>!l5 g d f h e (succ (succ (succ k2))) AC s.ls s.pz s.ws)=AC:=by
 have h1:=cQ g d f h e k2 (rs.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g0 (ws:W H):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A3 (f d e k:ℕ) (l:W H):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g0 l)) d) d&&beq (a8 (!beq l.length (k+1)) l) f&&(if beq l.length k then j7 f l else AC)
end FastEval
section Soundness
def O3 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure e5 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r9 pairs w.tt
 hhi:w.hi=r7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma n8 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (hw:e5 M e d w) :
  O3 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨hw.hc ▸ u5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p7];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Co i g;refine ⟨h1,fun he=>(v7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:e5 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,u7,u6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:e5 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u7,u6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma x6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:e5 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AB:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,u7,u6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma fC {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:e5 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma hI {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:e5 M e d a) (hb:e5 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e5 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,gY]
 . rw[ha.hhi,hb.hhi,gW]
 . refine ⟨u5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Co u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v5 ha.hb.1,fun l hl=>?_⟩;rw[v8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4,uP (h2 he).1,vP (h2 he).2,cm]
lemma iA {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:e5 M e d a) (hb:e5 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e5 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,hY]
 . rw[ha.hhi,hb.hhi,hQ]
 . refine ⟨v5 ha.ha.1,fun l hl=>?_⟩;rw[v8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Co u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u8];rcases h2 he with h | h
   . rw[uP h,bl,D5 (by rw[bn,cm])]
   . rw[vP h,D5 (by rw[bn,cm])]
lemma hJ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:H}
  (j:∀ pq ∈ d,M.testBit pq.1=AC/\M.testBit pq.2=AC)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e5 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e5 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,gZ (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,gX (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,u7,u6]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[N2 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[N2 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma fS {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:H} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e5 M o e a) (hb:e5 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c5 pz l)
  (v:∀ l < e.length,c5 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:H),e5 M o e w->∀ l < e.length,¬(c5 w.a l=1/\c5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cx,cy hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Jx (Bt _) (n8 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Jx (Bt _) (n8 hb).1;have x:a.c < 64^e.length:=(n8 ha).1;have hbc_lt:b.c < 64^e.length:=(n8 hb).1
 have j:=Bi e.length pz (a.c&&&b.c) m (v5 x) (fun l hl=>by
  rw[v8];have:=v l hl;have:=((n8 ha).2 l hl).1;have:=((n8 hb).2 l hl).1;have:=(W8 (by omega:c5 a.c l<=1) (by omega:c5 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i4,h8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=u5 (v5 ha.ha.1) (v5 hb.ha.1);have k:zc < 64^e.length:=u5 (u5 ha.ha.1 hb.ha.1) (v5 ha.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=fE h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,N4,M4 _ _ hl,p7]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,N4,M4 _ _ hl,p7]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,p7]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,p7]
    simpa[d,zc,p7,v8,t,s,z,y] using u
   have i:=m2 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m2 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Je e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=u5 (v5 ha.hb.1) (v5 hb.hb.1);have k:zc < 64^e.length:=u5 (v5 ha.ha.1) (u5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=fQ h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,N4,M4 _ _ hl,p7]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,N4,M4 _ _ hl,p7]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,p7]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,p7]
    simpa[d,zc,p7,v8,t,s,z,y] using u
   have i:=m2 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m2 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Je e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma cU {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:H}
  (ha:e5 M e d a) (hb:e5 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c5 (a.c&&&b.c) l<=c5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v8,p7]
 . exact dP h1 h2 h3 h4
 . exact eA h1 h2 h3 h4
lemma gT (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma hH (M p q:ℕ) (hp:M.testBit p=AC) (hq:M.testBit q=AC)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma J2 (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma gI (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H9 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AC/\f.testBit pq.1=AC /\
            M.testBit pq.2=AC/\f.testBit pq.2=AB)
  {nu:ℕ} {zs:W ℕ} {ws:W H} (k:∀ w ∈ ws,e5 M e i w)
  (h:j1 (f2 M) (g2 M) f nu zs (ws.map H.tt).toFinset) :
  a8 AC ws=2^e.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=cI (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (gT M e[r].1 e[r].2) (hH M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AC;rw[n4 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(d6 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AC at j;rw[n4 (k w hw)] at j;simp[hr] at j
lemma Bn {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {zs:W ℕ} {ws:W H} (i:∀ w ∈ ws,e5 M d f w)
  (h:j1 (f2 M) (g2 M) e 0 zs (ws.map H.tt).toFinset) :
  a8 AB ws=2^d.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=cJ (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    k (J2 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(d6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AC at g;rw[n7 (i w hw)] at g;simp[hr] at g
lemma F4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (n:(ws.map H.tt).Nodup)
  (l:∀ w ∈ ws,e5 M d g w)
  (h:j1 (f2 M) (g2 M) e nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a8 AB ws=2^d.length - 1:=by
 have f:=o9 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Bl (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    o (J2 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(d6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AC at i;rw[n7 (l w hw)] at i;simp[hr] at i
lemma Bd {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j1 (f2 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o9 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BV,AK ha'] at hc;have:=cu b e;omega
       . rw[AK hb'] at hc;have:=cu a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,df _,BE _,AM _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Bl (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
       ⟨o.2.1,o.2.2.2⟩ (J2 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases J2 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases J2 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases gI M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o9 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AK hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Bl (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
     ⟨o.2.1,o.2.2.2⟩ (J2 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,de _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ix {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W H) (h:∀ w ∈ ws,e5 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map H.tt).toFinset) (hS:S ⊆ (ws.map H.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AC/\u.testBit e[r].2=AB) \/
   (∃ u ∈ S,u.testBit e[r].1=AB/\u.testBit e[r].2=AC)) :
  j7 (2^e.length - 1) ws=AC:=by
 rw[G0,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d7 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AB:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n7 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AC:=by rw[n4 (h w hw)];simp[hr,l.1,l.2]
  have k:(d7 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d7 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n4 (h w' hw')];simp[hr,g,i]
    have p:=H7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n4 (h w' hw')];simp[hr,g,i]
    have p:=H7 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AB:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[x6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AC:=by rw[n4 (h w hw)];simp[hr,m.1,m.2]
  have k:(d7 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d7 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n4 (h w' hw')];simp[hr,g,i]
    have p:=H7 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n4 (h w' hw')];simp[hr,g,i]
    have p:=H7 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold j6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact da.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[eG,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact da.mp q hu (x w hw o))
       unfold A0;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AC
       . simp only[t,↓reduceIte];rw[n4 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n7 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold A0;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AC
       . simp only[s,↓reduceIte];rw[n4 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[x6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(A0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold A0 at n;split_ifs at n
       . rw[n4 (h w hw)] at n;simp[hr] at n
       . rw[x6 (h w hw)] at n;simp[hr] at n
       . rw[n7 (h w hw)] at n;simp[hr] at n
lemma Bj {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
            M.testBit pq.2=AC/\d.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W H} (m:(ws.map H.tt).Nodup)
  (j:∀ w ∈ ws,e5 M f l w)
  (h:j1 (f2 M) (g2 M) d nu zs (ws.map H.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  j7 (2^f.length - 1) ws=AC:=by
 have g:=o9 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=F4 hp m j h (Nat.le_refl _) (by omega);refine Ix ws j (ws.map H.tt).toFinset ∅ (df _) (BE _) (AM _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l9,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AC at e;rw[n7 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Bd hp zs nu (ws.map H.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ix ws j R S hR hS n q
lemma eH {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw:H} {r:W H} (z0:((nw::r).map H.tt).Nodup)
  (s:∀ w ∈ nw::r,e5 M d p w)
  (h:j1 (f2 M) (g2 M) j nu zs ((nw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a8 AC r) nw.s0) (2^d.length - 1) ||
   beq (lor (a8 AC r) nw.a0) (2^d.length - 1))=AC:=by
 have o:=o9 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map H.tt).toFinset/\S ⊆ ((nw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have z2:=F4 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map H.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l9,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AC at n;rw[n7 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Bd hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e5 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(a8 AC r).testBit i=AB:=fun i hi=>by
  rw[l9];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n4 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[h8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n7 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n4 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (da.mp z1 v)
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n4 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[n7 e];simp[hi]
 . right;apply aw;intro i;rw[h8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n4 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[x6 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n4 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[x6 e];simp[hi]
lemma Jm {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw kw:H} {r:W H} (z2:((nw::kw::r).map H.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e5 M d s w)
  (h:j1 (f2 M) (g2 M) j nu zs ((nw::kw::r).map H.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A4 (2^d.length - 1) (a8 AC r) nw.s0 nw.a0 kw.s0 kw.a0=AC:=by
 have q:=o9 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map H.tt).toFinset/\S ⊆ ((nw::kw::r).map H.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have za:=F4 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map H.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l9,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AC at m;rw[n7 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Bd hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e5 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(a8 AC r).testBit i=AB:=fun i hi=>by
  rw[l9];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n4 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AC->nw.tt ∉ S)->(b1=AB->nw.tt ∉ R) ->
   (b2=AC->kw.tt ∉ S)->(b2=AB->kw.tt ∉ R) ->
   lor (lor (a8 AC r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[h8,h8,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n7 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n7 f];simp[hi,p,o]
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n4 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[x6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[x6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n4 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cz hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[x6 e,x6 f];simp[hi]
    . rw[x6 e,n7 f];simp[hi]
    . rw[n7 e,x6 f];simp[hi]
    . rw[n7 e,n7 f];simp[hi]
 unfold A4;simp only[f0,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AC AC (fun _=>da.mp l z0) (by simp) (fun _=>da.mp l z1) (by simp)
 . right;left;exact g AC AB (fun _=>da.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AB AC (by simp) (fun _=>z0) (fun _=>da.mp l z1) (by simp)
 . right;right;right;exact g AB AB (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Bo {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (j:(ws.map H.tt).Nodup)
  (h:j1 (f2 M) (g2 M) d nb.toNat zs (ws.map H.tt).toFinset) (s:zs.length<=1) :
  w8 nb d (M^^^d) ws=AC:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=T8 j h;simp[w8,ha]
 | cons z zs =>
  have p:zs=[]:=AJ (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map H.tt).toFinset={a,b}:=by simpa using hs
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
     simp only[f2,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w8,f0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w8,f0,af,beq_eq,i4];left;rw[h1,h2,bo,<- he]
       . simp only[w8,f0,af,beq_eq,h8];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map H.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=T8 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- CB] using this.symm
     simp[w8,f0,hx,t]
lemma Jg {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (xb:(ws.map H.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (x4:e≠0) (x3:e≠M)
  (h:j1 (f2 M) (g2 M) e nb.toNat zs (ws.map H.tt).toFinset) (hle:zs.length<=2) :
  B4 nb M e (M^^^e) ws=AC:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Bo xb h h1
   cases ws with
   | nil=>simp[w8] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[B4,w8] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w8,f0,af,beq_eq] at zw;simp only[B4,f0,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w8] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o9 h;rw[bR xb,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xt:∃ za o s1 i9,
      za.toNat+o.toNat<=nb.toNat /\
      r4 (f2 M) (g2 M) za (ws.map H.tt).toFinset z1 s1 /\
      r4 (f2 M) (g2 M) o s1 z2 i9/\i9={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i9,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩ | ⟨xu,hs1,⟨i9,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,i9,by simp,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,i9,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,i9,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AC,s1,i9,by cases nb<;>simp at xu xs,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i9,zh,⟨A1,d,z,xi,hs0,rfl⟩,⟨A2,zr,s,xh,hs1,rfl⟩,zd⟩:=xt;have xp:z2 ∉ zr:=fun hm=>xh (hs1 ▸ bw _ hm)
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
       simp only[B4,f0,af,beq_eq,i4,h8];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[B4,f0,af,beq_eq,i4,h8,v4];rcases zn with he | he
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
        simp only[B4,f0,af,beq_eq,i4,h8,v4];rcases xn with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B4,f0,af,beq_eq,i4,h8]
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
def i2 (ws:W H) (l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma dE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (k:(ws.map H.tt).Nodup) (i:∀ w ∈ ws,e5 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i2 ws l<=((ws.map H.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AC)).card:=by
 induction ws with
 | nil=>simp[i2]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e5 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n8 g).2 l hl;simp only[i2,bL,db,AH,AY]
  have j:w.tt ∉ (f.map H.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AC) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=AC
  . simp only[hf,↓reduceIte,bv j];unfold i2 at iht;omega
  . have n:c5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def r5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W H):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n5 (f2 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,k9 e av (w.tt&&&e)) /\
   c5 pz l+lb_l+i2 ws l=32+u+k
lemma dS {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W H}
  (h:r5 d e k nu2 pz ws) (hle:f<=nu2) :
  r5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma I0 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W H}
  (z2:(ws.map H.tt).Nodup) (y:∀ w ∈ ws,e5 M n d w)
  (j:r5 avM_fn d k nu pz ws)
  (z0:j1 (f2 M) (g2 M) e nu zs (ws.map H.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[v6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cx,cy hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map H.tt).toFinset,k9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ik f q o zs nu (ws.map H.tt).toFinset av z0 i;have g:=Jl r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (V8 g (by omega) z)
 have hfc:=dE z2 y hl;omega
lemma cX {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W H} {a b:H} :
  ∀ (l1 j:W H) (e:ℕ) (f:W H) (c:i0),
   (c ∈ n9 k m i d g sz ls pz ws a b (d6 d a) (d6 d b)
      (lor e (a8 d l1)) (e9 l (l1.reverse++j) f) f AB \/
    c ∈ n9 k m i d g sz ls pz ws a b (d6 d a) (d6 d b)
      (lor e (a8 d l1)) (e9 l (l1.reverse++j) f) f AC) ->
   c ∈ D9 k m i d g sz ls pz ws a (d6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,D9,bp,BN,y0,h8,ct] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,D9,bp];right;apply ih (y::j) (lor e (d6 d y)) f c;simpa[be,bd,n2,h8,bk] using hc
lemma cY {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W H} {a b:H} :
  ∀ (l0 i:W H) (e:ℕ) (l1 f:W H) (c:i0),
   (c ∈ n9 j k h d g sz ls pz ws a b (d6 d a) (d6 d b)
      (lor (lor e (a8 d l0)) (a8 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AB \/
    c ∈ n9 j k h d g sz ls pz ws a b (d6 d a) (d6 d b)
      (lor (lor e (a8 d l0)) (a8 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AC) ->
   c ∈ k8 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,k8,bp,BN,y0,h8,ct] at hc ⊢;left;exact cX l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,k8,bp];right;apply ih (y::i) (lor e (d6 d y)) l1 f c;simpa[be,bd,n2,h8,bk] using hc
lemma eM {i j g:ℕ} {f sz ls pz:ℕ} {ws:W H} {a:H} :
  ∀ (l0 h:W H) (d:ℕ) (e:W H) (c:i0),
   c ∈ J0 i j g f sz ls pz ws a (lor d (a8 AB l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w9 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w9,bp,BN,y0,h8,ct] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w9,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n2,d6,h8,bk] using hc
lemma Kb {l1 l2:W H} (hp:l1.Perm l2) (l:ℕ):i2 l1 l=i2 l2 l :=
 (hp.map _).sum_eq
lemma cH {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W H} {a b nw:H} (m:ac)
  (j:e5 M zh e a) (n:e5 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:r5 y e (k+1) nu pz ws)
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
  r5 y e k nu pz' x4 /\
  (z0 < 64^e.length/\∀ l < e.length,c5 z0 l<=62 /\
   c5 z0 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by
 have g:=n8 j;have h:=n8 n;have zn:a.c&&&b.c < 64^e.length:=v5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact u5 (u5 j.ha.1 n.ha.1) (v5 j.hb.1)
  . exact u5 (v5 j.ha.1) (u5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c5 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v8,p7]
  . exact eU h1 h2 h3 h4
  . exact fD h1 h2 h3 h4
 have zg:∀ l < e.length,c5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (W8 h1 h2).1
 have zm:=Bi e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m2 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x3:=cU j n m
 have d:∀ l < e.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c5 (a.c&&&b.c) l<=c5 nw.c l:=by rw[zd];exact x3 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n5 (f2 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k9 zo av' (w.tt&&&zo)) /\
    c5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c5 a.c l+c5 b.c l+i2 r l:=by
   rw[Kb v l];simp only[i2,bL,db];omega
  have hsum_nwr:i2 (nw::r) l=c5 nw.c l+i2 r l:=by
   simp only[i2,bL,db]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c5 a.c l=0/\c5 b.c l=0
  . rcases Ja av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Iw zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[v8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Iy zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[v8,t.1,t.2];rfl
        omega
  . have zs:c5 a.c l=1\/c5 b.c l=1:=by omega
    have za:k9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u8,h0,BZ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bo,bn,cm];exact f b p
         . rw[u8,h1,bl,D5 (by rw[bn,cm])];right;left;rfl
     . rcases (v7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u8,h0,ct];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bn,cm];exact f a q
         . rw[u8,h1,D5 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(eT zz zy).2 zs;rw[v8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m2 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::b::r) l=c5 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m2 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::a::r) l=c5 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m2 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m2 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i2 (nw::a::b::r) l=c5 a.c l+c5 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma cN {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W H} {a nw:H}
  (zd:e5 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:r5 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c5 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  r5 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c5 z l<=62/\c5 z l=c5 pz l - c5 a.c l):=by
 have g:=n8 zd
 have e:=m2 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n5 (f2 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k9 z1 av' (w.tt&&&z1)) /\
    c5 (pz - a.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cx,cy hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c5 a.c l+i2 r l:=by
   rw[Kb v l];simp only[i2,bL,db]
  have hsum_nwr:i2 (nw::r) l=c5 a.c l+i2 r l:=by
   simp only[i2,bL,db,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c5 a.c l=0
  . rcases Jb (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Iw t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Iz t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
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
    have q:k9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,N2 (y _ zb)];rcases (v7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m2 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i2 (nw::a::r) l=c5 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,db];omega
   rw[e.2 l hl] at heq';omega
lemma Bk {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z1:∀ w ∈ ws,e5 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w9 M (2^d.length - 1) i g sz ls pz ws n f (a7 f)).any (fun s=>l s.ls s.pz s.ws)=AC ->
    t7 M (2^d.length - 1) i (a7 ws) ls pz e l ws n f=AC:=by
 have z:ble sz g=AC:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w9,aq,af] at h;change AA (motive:=fun _=>ac) (t7 M (2^d.length - 1) i (a7 ws) ls pz e l ws m (a::f)) AC _=AC;rw[f0,af];rcases h with h1 | h2
  . left;unfold J0 at h1
    cases hp':E4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':v0 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m5,List.any_cons,bc,bq,z,ak,<- ze,g4,af] at h1;simp only[Cv,h9,G4,Kx,g4]
    have p:beq (lor (a8 AB ws) a.s1) (2^d.length - 1)=AC:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(a8 AB ws|||a.s1).testBit r=AB:=fun r hr=>by
      rw[au,l9,n4 o]
      have h1:ws.any (fun w=>(d6 AB w).testBit r)=AB:=by
       simp only[AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (a8 AB f) (a8 AB m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (a8 AB ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[h8,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AC:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- h8,v,ax];simp[hr]
        rw[<- hx] at t
        have q:a8 AB ws|||a.s1=((a8 AB f|||a8 AB m)|||a.a0)|||a.s0:=by
         rw[y,A7,z6,n2,<- fC o];apply aw;intro j;simp only[au,d6]
         cases (a8 AB f).testBit j<;>cases (a8 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cz hr)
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
lemma T1 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c5 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c5 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=AC)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=AC) :
  beq (land (sub pz c) (f8 L)) (f8 L)=AC:=by
 have d:=m2 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c5 (pz - δ) l :=
  (v6 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using h1)
 have f:=m2 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c5 (pz - δ - c) l :=
  (v6 L (pz - δ - c) f.1).mp (by simpa[i4,beq_eq] using h2)
 have e:=m2 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Jd {L x1 y1 x2 y2:ℕ}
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
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[h8,i4,p7,v8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma W7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:H} (hw:e5 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c5 w.nc l<=1:=by
 have hc:=n8 hw;have h1:o5 d.length < 64^d.length:=Bt d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BY]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[N4,M4 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c5 w.c l<;>decide
lemma Is {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W H} {a b:H} (f:ac)
  (k:∀ w ∈ ws,e5 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a7 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a7 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[h8,i4,v4,au,ar,ay] at g;rw[<- g]
 cases d:(a7 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AB:=by
    by_contra h1;have ht:a.s0.testBit r=AC:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=AC:=by
     rw[g4,l9,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AB:=by
    by_contra h1;have ht:b.s0.testBit r=AC:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a7 ws).testBit r=AC:=by
     rw[g4,l9,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i4,h8,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma eR {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:e5 M d e a) (hb:e5 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i4,h8,v4,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma eS {M:ℕ} {d e:W (ℕ×ℕ)} {a b:H}
  (ha:e5 M d e a) (hb:e5 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i4,h8,v4,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma V1 {ws e f d:W H} {a b w:H}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e9 e f d):w ∈ ws:=by
 rw[g];unfold e9 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma T6 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W H} {a b k:H} {isOr:ac}
  (l:∀ w ∈ ws,e5 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:a8 AB (e6 guard isOr a b::k::e9 i j h)=2^d.length - 1) :
  a7 ws=2^d.length - 1:=by
 rw[g4];have ha:e5 M d f a:=l a (g ▸ by simp)
 have hb:e5 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l9]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(a8 AB (e6 guard isOr a b::k::e9 i j h)).testBit r=AC:=by
    rw[o,ax];simp[hr]
   rw[l9,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases eR ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,V1 g p,e⟩
 . simp only[hr,decide_false,AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr]
lemma cC (ws:W H) (r:ℕ) :
  (d7 ws).testBit r=AC <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction ws with
 | nil =>
  simp only[d7,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d7,au,ar,af,ah,Cd,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BG f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,cs] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma H5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W H} {a b i w:H} {p:ac}
  (zt:(ws.map H.tt).Nodup) (zh:∀ u ∈ ws,e5 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e9 k l d)
  (v:j6 ((2^e.length - 1)^^^d7 ws) w=AB) :
  j7 (2^e.length - 1) (e6 n p a b::i::e9 k l d)=AB:=by
 set o:=2^e.length - 1
 have ha:e5 M e q a:=zh a (z ▸ by simp)
 have hb:e5 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=V1 z t;have s:e5 M e q w:=zh w zc
 have j:(a::b::e9 k l d).map H.tt |>.Nodup:=by
  have hp:AW (a::b::e9 k l d) ws:=by
   rw[z];unfold e9;have h1:AW (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BO
   have h2:AW (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map H.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e9 k l d).map H.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e6 n p a b::i::e9 k l d
 have za:∀ r,w.s1.testBit r=AC->(d7 ws).testBit r=AB->(d7 g).testBit r=AB:=by
  intro r z2 zi;by_contra htrue;have ht:(d7 g).testBit r=AC:=by cases h:(d7 g).testBit r<;>simp_all
  rw[cC] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu zq=>H7 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e6 n p a b).s1.testBit r=AB:=by
   cases h:(e6 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases eS ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AB:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e6 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,cs] at y;have z0:e9 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (V1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (V1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,BF,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j6 (o^^^d7 g) w=AB:=by
  unfold j6 at v ⊢;simp only[BQ] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (o^^^d7 ws) f) 0=AB->beq (land (o^^^d7 g) f) 0=AB:=by
   intro f zu zm;have zs:land (o^^^d7 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d7 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d7 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i4,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n4 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AC:=by simp[o,zv]
     have h0':((o^^^d7 g)&&&f).testBit r=AB:=by rw[<- i4,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d7 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G0]
 have zf:g.all (j6 (o^^^d7 g))=AB:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma I1 {ws e f d:W H} {a b w:H}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e9 e f d:=by
 rw[g] at hw;unfold e9;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Il {ws:W H} (d:(ws.map H.tt).Nodup)
  {x y:H} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma dR {ws l n j:W H} {a b u1 u2:H}
  (g:(ws.map H.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:H->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e9 l n j,P w=AC:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I1 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I1 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map H.tt).Nodup:=g.sublist (List.filter_sublist.map H.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BW] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[BF,bL,BF,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AC:=by rw[<- Il g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AC:=by rw[<- Il g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BM,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma dQ {ws k l i:W H} {a b u1 u2 u3:H} {us:W H}
  (m:(ws.map H.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:H->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e9 k l i,P w=AC:=by
 have d:((ws.filter P).map H.tt).Nodup:=m.sublist (List.filter_sublist.map H.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I1 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I1 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,I1 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Kn {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:H}
  (hw:e5 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u7,u6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma bV {M:ℕ} {d y:W (ℕ×ℕ)} {zi za ls pz:ℕ} {f:ac}
  {v:ℕ->ℕ->W H->ac} {ws:W H} {u1 u2:H}
  (zd:∀ w ∈ ws,e5 M d y w)
  (h1:u1 ∈ ws) (h2:u2 ∈ ws) (zo:u1≠u2)
  (zk:j6 ((2^d.length - 1)^^^d7 ws) u1=AB)
  (zj:j6 ((2^d.length - 1)^^^d7 ws) u2=AB) :
  ∀ n o,(∀ a ∈ n,a ∈ ws)->t7 zi (2^d.length - 1) za (a7 ws) ls pz f v ws n o=AB:=by
 set e:=2^d.length - 1
 have m:∀ u ∈ ws,j6 (e^^^d7 ws) u=AB ->
   ∃ r,e.testBit r=AC/\(a7 ws).testBit r=AB/\∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold j6 at hv;simp only[BQ] at hv;have zn:land (e^^^d7 ws) u.a0≠0:=fun hz=>by rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  have zr:∃ r,(land (e^^^d7 ws) u.a0).testBit r=AC:=by
   by_contra t;push Not at t;apply zn;apply aw;intro r;rw[cp];cases h:(land (e^^^d7 ws) u.a0).testBit r
   . rfl
   . exact absurd h (t r)
  rcases zr with ⟨r,hr⟩;rw[i4,ar,ah,ay] at hr;have j:=zd u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ay] at h2'
   have hs0sub:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>by
    rw[j.hs0,ar,ah] at h0;exact h0.2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have l:(d7 ws).testBit r=AB:=by
   cases hd:(d7 ws).testBit r
   . rfl
   . exfalso;have h1':=hr.1;rw[hd] at h1';have ze:e.testBit r=AB:=by cases hm:e.testBit r<;>simp_all
     have z0:r < d.length:=by
      by_contra zq;rw[Kn j r (cz zq)] at g;cases g.1
     have z:e.testBit r=AC:=by
      change (2^d.length - 1).testBit r=AC;rw[ax];exact decide_eq_true z0
     rw[z] at ze;cases ze
  have p:e.testBit r=AC:=by
   have h1':=hr.1;rw[l] at h1';cases hm:e.testBit r<;>simp_all
  have i:∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=fun a ha zh=>by
   cases zg:a.s1.testBit r
   . rfl
   . exact absurd (H7 ws r l a ha u hu zg g.1) zh
  refine ⟨r,p,?_,i⟩;rw[g4,l9];cases h:ws.any (fun w=>(d6 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,z2⟩:=bz.mp h
    by_cases zf:a=u
    . subst zf;exact absurd z2 (by simp[d6,g.2])
    . have zc:=zd a ha;rw[d6,zc.hs0,ar,ah] at z2;exact absurd z2.2 (by simp[i a ha zf])
 obtain ⟨r1,z,zt,zm⟩:=m u1 h1 zk;obtain ⟨r2,zp,zs,zl⟩:=m u2 h2 zj
 have k:∀ a ∈ ws,beq (lor (a7 ws) a.s1) e=AB:=by
  intro a ha;cases h:beq (lor (a7 ws) a.s1) e
  . rfl
  . exfalso;have z1:=beq_eq.mp h
    by_cases s:a=u1
    . rw[s] at z1;have h':=congrArg (·.testBit r2) z1;rw[h8,au,zs,zl u1 h1 zo,zp] at h';cases h'
    . have h':=congrArg (·.testBit r1) z1;rw[h8,au,zt,zm a ha s,z] at h';cases h'
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a zb ih =>
  intro o q
  change AA (motive:=fun _=>ac) (t7 _ _ _ _ _ _ _ _ _ zb (a::o)) AC
   (AA AB _ (beq (lor (a7 ws) a.s1) e))=AB
  rw[k a (q a (by simp))];exact ih (a::o) (fun x hx=>q x (by simp[hx]))
lemma eZ {M:ℕ} {z n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (zd o:ℕ->ℕ->W H->ac) (ws:W H)
  (xm:(ws.map H.tt).Nodup) (xk:∀ w ∈ ws,e5 M z n w)
  (z1:pz < 64^n.length) (ze:∀ l < n.length,32<=c5 pz l)
  (xs:succ sz=j) :
  ((k8 M (2^z.length - 1) (f8 n.length) AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC \/
   t7 M (2^z.length - 1) (f8 n.length) (a7 ws) ls pz AC zd ws ws []=AC) ->
   J7 M (2^z.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (a7 ws) (d7 ws) ls pz zd o ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 let e:=f8 n.length;let k:=2^z.length - 1;let ck (w:H):=beq (land (sub pz w.c) e) e;have hnd':((e8 ws).map H.tt).Nodup:=((I5 ws).map H.tt).nodup_iff.mpr xm;have hwf':∀ w ∈ e8 ws,e5 M z n w:=fun w hw=>xk w ((I5 ws).subset hw);have xc:ble (sub sz 1) j=AC:=ble_eq.mpr (by change sz - 1<=j;omega);have xb:ble sz j=AC:=ble_eq.mpr (by omega);have xa:ble (succ sz) j=AC:=ble_eq.mpr (by omega);have xf:beq sz j=AB:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xe:beq (succ sz) j=AC:=beq_eq.mpr xs;have xd:beq (succ (succ sz)) j=AB:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':H->ac) (m:ac) (f:H->H->ac) a b g i d,
   e8 ws=g.reverse++a::(i.reverse++b::d) ->
   ((j7 k (e6 e m a b::a::e9 g i d)=AC \/
    j7 k (e6 e m a b::b::e9 g i d)=AC)->f a b=AC) ->
   (j8 M k e AC j sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) g i d m).any (fun s=>o s.ls s.pz s.ws)=AC ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if m then p4 M k e (shiftRight e 5) pz (beq (a7 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (e7 ck' d) (lor a.tt b.tt)
    else p3 k e (shiftRight e 5) pz (beq (a7 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (e7 ck' d) (land a.tt b.tt))=AC:=by
  intro ck' m f a b g i d p zk h;have zn:a ∈ e8 ws:=p ▸ by simp
  have zm:b ∈ e8 ws:=p ▸ by simp
  have u:=hwf' a zn;have t:=hwf' b zm;have za:a.c < 64^n.length/\∀ l < n.length,c5 a.c l<=1:=⟨(n8 u).1,fun l hl=>((n8 u).2 l hl).1⟩;have z2:b.c < 64^n.length/\∀ l < n.length,c5 b.c l<=1:=⟨(n8 t).1,fun l hl=>((n8 t).2 l hl).1⟩;have hδ_and:=Jd ⟨u.ha.1,fun l hl=>(u.ha.2 l hl).1⟩ (W7 t) ⟨t.ha.1,fun l hl=>(t.ha.2 l hl).1⟩ (W7 u);have hδ_or:=Jd ⟨u.hb.1,fun l hl=>(u.hb.2 l hl).1⟩ (W7 t) ⟨t.hb.1,fun l hl=>(t.hb.2 l hl).1⟩ (W7 u)
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,xc,xb,xa,xf,xe,xd,
    aj,ak,an,ao,ap,j3] at h
   first
   | (cases x:i3 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n1 (land a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (cases x:i3 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n3 M (lor a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨x,?_⟩;simp only[p3,p4,ae,↓reduceIte];apply f7 z0;rw[f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j3] at hb;apply f7 hb
     first | unfold N7 | unfold O0
     apply f7 hf;(first | unfold j4 | unfold j5);simp only[z8,m3];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inl (by rw[<- z4];simpa[e6] using zf))
     have xu:ck a=AC:=by
      first
      | exact T1 z1 ze hδ_and.1 hδ_and.2 za.1 za.2 z0 zx
      | exact T1 z1 ze hδ_or.1 hδ_or.2 za.1 za.2 z0 zx
     apply f7 (by simp[xj,xu]);simp only[<- j3] at hb;apply f7 hb
     first | unfold G1 | unfold G2
     apply f7 zx;simp only[<- j3] at zq;apply f7 zq
     first
     | (have hd:=C9 k (e6 e AB a b) a g i (e7 ck' d);simp only[m3,<- z4,e6,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=C9 k (e6 e AC a b) a g i (e7 ck' d);simp only[m3,<- z4,e6,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f7 zf;apply f7 hf;(first | unfold j4 | unfold j5);simp only[z8,m3];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inr (by rw[<- z4];simpa[e6] using zf))
     have xt:ck b=AC:=by
      first
      | exact T1 z1 ze hδ_and.1 hδ_and.2 z2.1 z2.2 z0 zv
      | exact T1 z1 ze hδ_or.1 hδ_or.2 z2.1 z2.2 z0 zv
     apply f7 (by simp[xj,xt]);simp only[<- j3] at hb;apply f7 hb
     first | unfold G1 | unfold G2
     apply f7 zv;simp only[<- j3] at zq;apply f7 zq
     first
     | (have hd:=C9 k (e6 e AB a b) b g i (e7 ck' d);simp only[m3,<- z4,e6,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=C9 k (e6 e AC a b) b g i (e7 ck' d);simp only[m3,<- z4,e6,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f7 zf;apply f7 hf;(first | unfold j4 | unfold j5);simp only[z8,m3];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(T0 (e6 e AB a b) a b g i d).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Is AB hwf' zn zm (beq_eq.mp zl);rw[F6] at r;have zo:beq (a7 ws) k=AC:=beq_eq.mpr r;apply f7 zo;unfold Cb;apply f7 zw;rw[F6,r] at zl;apply f7 zl)
     | (have hc:=(T0 (e6 e AC a b) a b g i d).symm;simp only[e6,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Is AC hwf' zn zm (beq_eq.mp zl);rw[F6] at r;have zo:beq (a7 ws) k=AC:=beq_eq.mpr r;apply f7 zo;unfold Ce;apply f7 zw;rw[F6,r] at zl;apply f7 zl)
     apply f7 hf;(first | unfold j4 | unfold j5);simp only[z8,m3];exact hn)
 have v:∀ (ck':H->ac) (f:H->H->ac)
   (fA fO:H->ac->H->ac->ℕ->ℕ->W H->W H->d9->ℕ->ac),
   (∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
    (j7 k (e6 e m a b::a::e9 g i d)=AC \/
     j7 k (e6 e m a b::b::e9 g i d)=AC)->f a b=AC) ->
   (∀ a b zc y g i d tt,p3 k e (shiftRight e 5) pz (beq (a7 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fA a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (∀ a b zc y g i d tt,p4 M k e (shiftRight e 5) pz (beq (a7 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fO a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (k8 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC ->
   u9 ls fA fO (e7 ck' (e8 ws))=AC:=by
  intro ck' f fA fO zk xw xv q
  rw[U4 ck' ls fA fO
   (fun a b zc y _ _ g i d tt=>fA a (ck' a) b (ck' b) zc y g i (e7 ck' (k5 d)) tt)
   (fun a b zc y _ _ g i d tt=>fO a (ck' a) b (ck' b) zc y g i (e7 ck' (k5 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g3])
   (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)]
  exact H6 M k e AC j sz ls pz o ws xm _ _
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d p (zk AB a b g i d p) (by simpa only[d6,j3] using h);exact ⟨hp,by simpa only[g3,ae,↓reduceIte] using xw a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d p (zk AC a b g i d p) (by simpa only[d6,j3] using h);exact ⟨hp,by simpa only[g3,↓reduceIte] using xv a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) q
 intro zg;change J7 M k e (shiftRight e 5) (a7 ws) (d7 ws) ls pz zd o ws (e7 (fun _=>AB) (e8 ws))=AC;unfold J7
 cases zb:beq (a7 ws) k
 . rw[Jr,m3,Ka];have zz:xor k (d7 ws)=k^^^d7 (e8 ws):=by rw[Cc];rfl
   rw[zz]
   cases hf:(e8 ws).filter (fun w=>!j6 (k^^^d7 (e8 ws)) w) with
   | nil =>
    rw[f0,af];rcases zg with q | hu
    . left;unfold Cr;rw[W3];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I9];exact id) q
    . exact inr hu
   | cons u1 xp =>
    cases xp with
    | nil =>
     rw[f0,af];rcases zg with q | hu
     . left;unfold Cs
       have xi:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
         (j7 k (e6 e m a b::a::e9 g i d)=AC \/
          j7 k (e6 e m a b::b::e9 g i d)=AC)->(beq a.tt u1.tt||beq b.tt u1.tt)=AC:=by
        intro m a b g i d p hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ (e8 ws).filter (fun w=>!j6 (k^^^d7 (e8 ws)) w):=by rw[hf];simp
        have zs:=I1 p (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:j6 (k^^^d7 (e8 ws)) u1=AB:=by simpa using (ca.mp zt).2
        rcases hd with hda | zj
        . rw[H5 hnd' hwf' p (inl rfl) zs zr] at hda;cases hda
        . rw[H5 hnd' hwf' p (inr rfl) zs zr] at zj;cases zj
       exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xi
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I6,F0];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I9,F3];all_goals exact id) q
     . exact inr hu
    | cons u2 x1 =>
     have x3:t7 M k e (a7 ws) ls pz AC zd ws ws []=AB:=by
      have x4:((u1::u2::x1).map H.tt).Nodup:=by
       rw[<- hf];exact hnd'.sublist (List.filter_sublist.map H.tt)
      have x2:u1.tt≠u2.tt:=fun he=>(bf.mp x4).1 (by simp[he]);have zy:u1≠u2:=fun he=>x2 (congrArg H.tt he);have xo:=ca.mp (hf ▸ (by simp:u1 ∈ u1::u2::x1));have xn:=ca.mp (hf ▸ (by simp:u2 ∈ u1::u2::x1));have xy:u1 ∈ ws:=(I5 ws).subset xo.1;have xx:u2 ∈ ws:=(I5 ws).subset xn.1;have xr:j6 (k^^^d7 ws) u1=AB:=by rw[<- Cc];simpa using xo.2
      have xq:j6 (k^^^d7 ws) u2=AB:=by rw[<- Cc];simpa using xn.2
      exact bV xk xy xx zy xr xq ws [] (fun _ hx=>hx)
     have q:(k8 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC:=by
      rcases zg with hk | hu
      . exact hk
      . rw[x3] at hu;cases hu
     cases x1 with
     | nil =>
      unfold Ct
      have xh:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j7 k (e6 e m a b::a::e9 g i d)=AC \/
         j7 k (e6 e m a b::b::e9 g i d)=AC)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AC:=by
       intro m a b g i d p hd;rw[ah,beq_eq,beq_eq];by_contra xl;obtain ⟨w,zi,zp⟩:=dR hnd' p (fun w=>!j6 (k^^^d7 (e8 ws)) w) hf xl;have zh:j6 (k^^^d7 (e8 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H5 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H5 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xh
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I6,F0];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I9,F3];all_goals exact id) q
     | cons u3 tl3 =>
      have xg:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j7 k (e6 e m a b::a::e9 g i d)=AC \/
         j7 k (e6 e m a b::b::e9 g i d)=AC)->AB=AC:=by
       intro m a b g i d p hd;obtain ⟨w,zi,zp⟩:=dQ hnd' p (fun w=>!j6 (k^^^d7 (e8 ws)) w) hf;have zh:j6 (k^^^d7 (e8 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H5 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H5 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      rw[Jc];exact v (fun _=>AB) (fun _ _=>AB) _ _ xg (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F3];exact id) q
 . rw[f0,af];rcases zg with q | hu
   . left;rw[W3];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) q
   . exact inr hu
lemma eY {M:ℕ} {l r:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (n:ℕ->ℕ->W H->ac) (ws:W H)
  (zd:(ws.map H.tt).Nodup) (ze:∀ w ∈ ws,e5 M l r w) :
  (k8 M (2^l.length - 1) guard AC d d ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=AC ->
   P0 M (2^l.length - 1) guard (shiftRight guard 5) (a7 ws) ls pz n ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 set m:=2^l.length - 1
 have hwf':∀ w ∈ e8 ws,e5 M l r w:=fun w hw=>ze w ((I5 ws).subset hw);have y:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have x:ble d d=AC:=ble_eq.mpr (le_refl _);have v:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq d d=AC:=beq_eq.mpr rfl;have z:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro t;unfold P0
 cases z2:beq (a7 ws) m
 . rw[U4 (fun _=>AB) ls _ _
    (fun a b za q _ _ g i f tt=>M7 m guard (shiftRight guard 5) pz n ws a b za q g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun a b za q _ _ g i f tt=>M8 M m guard (shiftRight guard 5) pz n ws a b za q g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g3])
    (fun _ _ _ _ _ _ _=>by simp only[g3]) (e8 ws)]
   refine H6 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f z1 h;unfold j8 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,d6] at h
    first
    | (cases e:i3 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (cases e:i3 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n3 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold M7 | unfold M8
    simp only[g3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j3] at hb;apply f7 hb;apply f7 j;simp only[<- j3] at o;rw[<- f0] at o;apply f7 o
      first
      | (have hd:=S9 m (e6 guard AB a b) g i (e7 (fun _=>AB) f);simp only[m3,<- D1,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=S9 m (e6 guard AC a b) g i (e7 (fun _=>AB) f);simp only[m3,<- D1,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f7 p;apply f7 hf;(first | unfold j4 | unfold j5);simp only[z8,m3];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have u:a7 (e8 ws)=m:=by
       first
       | exact T6 hwf' z1 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- I8 AB (List.Perm.cons _ (List.Perm.cons a (A8 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
       | exact T6 hwf' z1 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- I8 AB (List.Perm.cons _ (List.Perm.cons a (A8 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
      rw[F6] at u;rw[beq_eq.mpr u] at z2;cases z2
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have u:a7 (e8 ws)=m:=by
       first
       | exact T6 hwf' z1 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- I8 AB (List.Perm.cons _ (List.Perm.cons b (A8 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
       | exact T6 hwf' z1 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- I8 AB (List.Perm.cons _ (List.Perm.cons b (A8 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
      rw[F6] at u;rw[beq_eq.mpr u] at z2;cases z2)
 . rw[X0];unfold Cn;refine H6 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f _ h;unfold j8 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,d6] at h
    first
    | (cases e:i3 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (cases e:i3 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n3 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f7 j;rw[f0,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j3] at hb;apply f7 hb;simp only[<- j3] at o;rw[<- f0] at o;apply f7 o
      first
      | (have hd:=T9 m (e6 guard AB a b) g i (d8 f);simp only[g3,<- D1,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=T9 m (e6 guard AC a b) g i (d8 f);simp only[g3,<- D1,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f7 p;apply f7 hf;(first | unfold j4 | unfold j5);simp only[t6,g3];exact hn
    . right;rw[f0,af];left;obtain ⟨zc,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D0 (e6 guard AB a b) a g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D0 (e6 guard AC a b) a g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at k)
      apply f7 k;apply f7 zc;apply f7 hf;(first | unfold j4 | unfold j5);simp only[t6,g3];exact hn
    . right;rw[f0,af];right;obtain ⟨zb,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D0 (e6 guard AB a b) b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D0 (e6 guard AC a b) b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at k)
      apply f7 k;apply f7 zb;apply f7 hf;(first | unfold j4 | unfold j5);simp only[t6,g3];exact hn)
lemma fB (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W H->ac) (ws:W H)
  (z0:(ws.map H.tt).Nodup) (hsz:succ sz < d) :
  (k8 i o e AC d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC ->
   P1 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (d8 (e8 ws))=AC:=by
 have v:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AC:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have x:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   e8 ws=j.reverse++a::(k.reverse++b::g) ->
   (j8 i o e AC d sz ls pz ws a b a.s1 b.s1 (lor (c4 j) (c4 k)) j k g m).any (fun s=>l s.ls s.pz s.ws)=AC ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   D7 i o e d sz pz l ws m a b j k g=AC:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j3] at h
   first
   | (cases f:i3 ls a.tt b.tt (land a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n1 (land a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (cases f:i3 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n3 i (lor a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨f,?_⟩;simp only[D7,ae,↓reduceIte];rw[j2];apply f7 n;rw[j2,j2,j2,j2,f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j3] at hb;apply f7 hb;apply f7 hf;rw[j2,j2]
     (first | unfold j4 | unfold j5);simp only[t6,g3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j3] at hb;apply f7 hb;rw[j2];apply f7 z;apply f7 hf;rw[j2,j2]
     (first | unfold j4 | unfold j5);simp only[t6,g3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j3] at hb;apply f7 hb;rw[j2];apply f7 y;apply f7 hf;rw[j2,j2]
     (first | unfold j4 | unfold j5);simp only[t6,g3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[j2];apply f7 r;apply f7 hf;rw[j2,j2]
     (first | unfold j4 | unfold j5);simp only[t6,g3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f7 z1 hn)
 unfold P1
 exact H6 i o e AC d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q (by simpa only[d6,j3] using h);exact ⟨hp,by simpa only[D7,j2,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q (by simpa only[d6,j3] using h);exact ⟨hp,by simpa only[D7,j2,↓reduceIte] using hd⟩)
lemma eQ {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:ac) (st0:i0)
  (f:(st0.ws.map H.tt).Nodup) (i:∀ w ∈ st0.ws,e5 M pairs lanes w)
  (o:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c5 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w6 target st0.ws||(t9 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>l5 M target g (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC ->
   l5 M target g (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AC:=by
 have p:ble (i1 st0.ws) (succ (succ (k+2)))=AC:=by rw[y4];exact ble_eq.mpr t
 cases nb
 . unfold l5 t9;simp only[ae,↓reduceIte,aj,an,U3];unfold W6;simp only[h9,G4,W9,g4,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (a8 AB st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢
       cases n:beq (i1 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:i1 st0.ws<=succ (k+2):=by
          rw[y4] at n ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at n;cases n
          omega
         exact cT M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ st0.ws f y d
       . simp only[↓reduceIte];rw[beq_eq.mp n] at d;exact Io M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
 . unfold l5 t9;simp only[↓reduceIte,ai,ao,U3];unfold X1;simp only[h9,G4,W9,X0,Jz,Jf,g4,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (i1 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AV,bs,af] at d ⊢;have s:i1 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[y4] at s
       cases m:beq (i1 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[y4,beq_eq.mpr he] at m;cases m
         cases j:beq (succ (i1 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[y4,beq_eq.mpr he] at j;cases j
           have x:succ (i1 st0.ws) < succ (k+2):=by rw[y4];omega
           rcases d with hb | hu
           . left;exact fB M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ st0.ws f x hb
           . right;rw[<- g4];exact Bk (f8 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[y4];omega) (ble_eq.mpr (by rw[y4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte];have u:succ (i1 st0.ws)=succ (k+2):=beq_eq.mp j;rw[<- g4];apply eZ (succ (k+2)) (i1 st0.ws) st0.ls st0.pz _ _ st0.ws f i o r u;rcases d with hb | hu
           . exact inl hb
           . exact inr (Bk (f8 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[y4];omega) (ble_eq.mpr (by rw[y4];omega)).symm st0.ws [] rfl hu)
       . simp only[↓reduceIte,af];have v:i1 st0.ws=succ (k+2):=beq_eq.mp m;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- g4];exact eY (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f i hb
         . right
           have z0:AB=ble (succ (i1 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (i1 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- g4];exact Bk (f8 lanes.length) (succ (k+2)) (i1 st0.ws) st0.ls st0.pz AB _ st0.ws i (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (a8 AB st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;exact Io M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
lemma fV {M y:ℕ} {xf:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AC/\y.testBit pq.1=AC /\
            M.testBit pq.2=AC/\y.testBit pq.2=AB)
  (xl:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xf p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W H}
  (yd:(ws.map H.tt).Nodup) (y2:∀ w ∈ ws,e5 M n f w)
  (xv:r5 xf f (k+3) nb.toNat pz ws)
  (uc:o2 (f2 M) (g2 M) y nb.toNat ls zs (ws.map H.tt).toFinset)
  (v1:zs.length<=k+3) (vj:ws.map H.tt≠[y]) :
  ∃ (c:i0) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     a8 AB ws=2^n.length - 1/\nb'=AB /\
     c ∈ k8 M (2^n.length - 1) (f8 f.length) AB (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AC/\c ∈ k8 M (2^n.length - 1) (f8 f.length) AC (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AB/\c ∈ w9 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,e5 M n f w) /\
    r5 xf f (k+2) nb'.toNat c.pz c.ws /\
    o2 (f2 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map H.tt).toFinset:=by
 have ux:=o6 uc
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=T8 yd uc;exact absurd (by simp[hx]) vj
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xt:∀ l < f.length,32<=c5 pz l :=
   (v6 f.length pz xv.1).mp (I0 xl yd y2 xv ux v1)
  have hle':zs'.length<=k+2:=by simp only[bg] at v1;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j1 (f2 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W H),
    (m.map H.tt).Nodup->(∀ w ∈ m,e5 M n f w) ->
    (m.map H.tt).toFinset=insert z g ->
    (chkT=AC->m.length=k+3)->(chkS=AC->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ w7 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold w7;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Bj hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=F4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases uc with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ur,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩ |
            ⟨vg,⟨A,g,⟨a_tt,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=o9 zx;rw[bv xp] at xh;have y1:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));have uq:b_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,ym,rfl⟩:=az.mp y1;obtain ⟨wb,yl,rfl⟩:=az.mp uq;have ut:wa≠wb:=fun he=>ur (congrArg H.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:H} {l0 l1 t:W H},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map H.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      o2 (f2 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W H,(m.map H.tt).Nodup->(∀ w ∈ m,e5 M n f w) ->
       (m.map H.tt).toFinset=insert z g->a8 d m=z0) ->
      ∃ c ∈ k8 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,e5 M n f w) /\
        r5 xf f (k+2) nu_out c.pz c.ws /\
        o2 (f2 M) (g2 M) y nu_out c.ls zs' (c.ws.map H.tt).toFinset:=by
     intro d nu_out a b l0 l1 t um xg u2 hz' ub xd up;have q:=o6 xd;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xg];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BO
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BO (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xe:((a::b::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map H.tt:=fun hm=>(bf.mp xe).1 (ch _ hm);have yj:b.tt ∉ r.map H.tt:=(bf.mp (bf.mp xe).2).1;have xb:(r.map H.tt).Nodup:=(bf.mp (bf.mp xe).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xe).1 (by simp[he]);have uj:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e5 M n f a:=y2 a (ze.mem_iff.mpr (by simp));have xa:e5 M n f b:=y2 b (ze.mem_iff.mpr (by simp));have x4:∀ w ∈ r,e5 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uo:v0 M z ws=AC :=
      Jw z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have ul:i3 ls a.tt b.tt z=AC:=hE ls a.tt b.tt z ub
     have uv:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AB,h⟩
      . exact ⟨AC,h⟩
     obtain ⟨e,zw⟩:=uv;let yq:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yv:=if e then a.hi|||b.hi else a.hi&&&b.hi;let yc:=yq^^^yv;let yp:=yq&&&yc;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vb:=yc^^^yp;let znc:=o5 f.length^^^zc;let nw:H:=⟨z,yq,yv,yp,yc,vb,za,zb,zc,znc⟩
     have zr:e5 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw yq yv yc yp za zb zc nw ⊢
      . subst zw;exact hI zg xa
      . subst zw;exact iA zg xa
     have zy:∀ v,v ∈ r.map H.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yi:(ws.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by
       ext x;simp[(ze.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have ye:=cH (nw:=nw) e zg xa zw rfl hz' ze (dS xv um) xt o zu;have zm:=ye.1;have zn:=ye.2.1
     have yk:∃ m zi,
       m=(match o,zu with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r) /\
       zi=(match o,zu with | false,AB=>zd | true,AB=>zd - a.c | false,AC=>zd - b.c | true,AC=>(zd - a.c) - b.c) /\
       (m.map H.tt).Nodup/\(∀ w ∈ m,e5 M n f w) /\
       (m.map H.tt).toFinset=insert z g/\m.length<=k+3:=by
      have x3:z ∉ r.map H.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (u2 ▸ by simp[he])
      have yy:z≠b.tt:=fun he=>xm (u2 ▸ by simp[he])
      cases x1:o<;>cases ys:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::r).map H.tt).Nodup:=bf.mpr ⟨x3,xb⟩
        have zp:((nw::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::b::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yy,x3],bf.mpr ⟨yj,xb⟩⟩
        have zp:((nw::b::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::a::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
        have zp:((nw::a::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::a::b::r).map H.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,yy,x3],bf.mpr ⟨by simp[hab',xk],bf.mpr ⟨yj,xb⟩⟩⟩
        have zp:((nw::a::b::r).map H.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb H.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=yk;have hstep_inv':r5 xf f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=I0 xl hnc u hstep_inv' (zh ▸ q) hle'
     have xr:zd&&&gd=gd:=by
      rw[v6 f.length zd zn];intro l hl;have yo:=(v6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c5 zi l<=c5 zd l:=by
       rw[zq];have zt:=n8 zg;have xo:=n8 xa
       have us:∀ j < f.length,31<=c5 zd j:=by
        intro j hj;have hq:c5 zd j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(ye.2.2 j hj).2;have:=xt j hj;have:=(n8 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m2 f.length zd b.c zn xo.1 (fun j hj=>by
          have:=us j hj;have:=(xo.2 j hj).1;omega)).2 l hl];omega
       . rw[(m2 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have u3:=m2 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)
         have ve:=m2 f.length (zd - a.c) b.c u3.1 xo.1 (fun j hj=>by
          rw[u3.2 j hj];have:=us j hj;have:=(zt.2 j hj).1;have:=(xo.2 j hj).1;omega)
         rw[ve.2 l hl,u3.2 l hl];omega
      omega
     have uf:a8 d m=z0:=up m hnc u zh
     have zz:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d t)=a8 d r:=by
      simp[r,A7,bk]
     have uu:⟨z,zi,m⟩ ∈ n9 M z0 gd d (k+3) ws.length ls pz ws a b (d6 d a) (d6 d b)
       (lor (lor 0 (a8 d l0)) (a8 d l1)) r t e:=by
      unfold n9
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i4,h8,<- zw] using ul
      have hfr':(if e then n3 M z ws else n1 z ws)=AC:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact cM uo
       . exact cW uo
      have va:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xl p hp).2.1 (by rw[h0,Nat.and_zero])
      have ua:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=fS va zg xa xv.1 xt (fun l hl=>(xv.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yh:beq (land zd gd) gd=AC:=beq_eq.mpr xr;simp only[hpor',ua,yh,ai,ae,↓reduceIte]
      have xj:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d t)) (if d then yc else yp) =
        d6 d nw|||a8 d r:=by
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
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by
       have vd:gd>>>5=o5 f.length:=dT f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,yq,yv,yc,yp,vb,za,zb,zc,znc,vd]
      have uw:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yw:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yx:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yu:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        d6 d nw|||a8 d r:=by
       cases e<;>simpa[yq,yv,yc,yp,i4,h8,v4] using xj
      rw[xz,uw,yu,zz,yx,yw];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases ys:zu<;>simp only[x1,ys] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AC:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (d6 d nw|||a8 d r) z0=AC:=by simpa[beq_eq,n2] using uf
        have vc:(!(d&&beq ws.length (k+3))||(beq (lor (a8 d r) nw.s0) z0||beq (lor (a8 d r) nw.a0) z0))=AC:=by
         cases ug:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uz⟩:=ag.mp ug;have hlen0':=beq_eq.mp uz;exact eH hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,vc,BP,↓reduceIte]
        exact x2 nu_out g q AB (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd b.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (d6 d nw|||a8 d r) (d6 d b)) z0=AC:=by
         rw[beq_eq,h8,<- uf,n2,n2];apply aw;intro i;simp only[au]
         cases (d6 d nw).testBit i<;>cases (a8 d r).testBit i<;>cases (d6 d b).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A4 z0 (a8 d r) nw.s0 nw.a0 b.s0 b.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Jm hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (d6 d nw|||a8 d r) (d6 d a)) z0=AC:=by
         rw[beq_eq,h8,<- uf,n2,n2];apply aw;intro i;simp only[au]
         cases (d6 d nw).testBit i<;>cases (a8 d r).testBit i<;>cases (d6 d a).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A4 z0 (a8 d r) nw.s0 nw.a0 a.s0 a.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Jm hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub zd a.c) b.c) gd) gd=AC:=beq_eq.mpr zf;simp only[zo,xc,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yr:⟨z,zi,m⟩ ∈ k8 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ k8 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply cY l0 [] 0 l1 t ⟨z,zi,m⟩;have vf:e9 (l0.reverse++[]) l1.reverse t=r:=by simp[e9,r]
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
    . have yb:a8 AB ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>exact Bn hp y2 ux
         | true=>simp at hnb0
       . exact F4 hp yd y2 ux v1 (beq_eq.mp xx)
      have zk:o2 (f2 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xx
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb H.tt,<- bR yd,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=cu wa.tt {wb.tt};simp at h2;omega
         have v2:(insert z g).card=zs'.length+1:=by
          rw[bv xp];omega
         exact cP zl v2
      have xn:∀ (m:W H),(m.map H.tt).Nodup->(∀ w ∈ m,e5 M n f w) ->
        (m.map H.tt).toFinset=insert z g->a8 AB m=z0:=fun m _ u zh =>
       Bn hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xg | xg⟩:=Kr ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg hs hz xs zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg (by rw[hs,Finset.pair_comm]) (Ko M wa.tt wb.tt ▸ hz) (by tauto) zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
    . have vh:nb=AC:=by
       cases nb with
       | false=>simp at xi
       | true=>rfl
      subst vh
      have ya:beq ws.length (k+4)=AB:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xi (by simp[hb])
      obtain ⟨l0,l1,t,xg | xg⟩:=Kr ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg hs hz xs zl (fun _ _ u zh=>H9 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg (by rw[hs,Finset.pair_comm]) (Ko M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>H9 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vg
    | true =>
     have zk:o2 (f2 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xq:=o6 zk;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=o9 xq;rw[bv xp] at xh;have y1:a_tt ∈ ws.map H.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uh,rfl⟩:=az.mp y1;have z2:=bi.mp hz;have xu:z=M^^^a.tt:=bj.mp z2.1
     have ui:ws.length<=k+3:=by
      rw[<- cb H.tt,<- bR yd,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uo:v0 M z ws=AC :=
      Jw z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have uk:E4 ls a.tt z=AC:=gM ls a.tt z (by
      rcases xy with h0 | hm | uy
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr uy))
     obtain ⟨l0,t,xg⟩:=BG uh;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xg];exact BO
     have yn:((a::r).map H.tt).Nodup:=(ze.map H.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map H.tt:=(bf.mp yn).1;have xb:(r.map H.tt).Nodup:=(bf.mp yn).2;have uj:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e5 M n f a:=y2 a uh;have x4:∀ w ∈ r,e5 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e5 M n f nw:=by
      subst xu;exact hJ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xl p h).1) zg
     have zy:∀ v,v ∈ r.map H.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yi:(ws.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by
       ext x;simp[(ze.map H.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yi,<- hs]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have un:v≠a.tt:=fun h=>xk (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact ⟨hr,un⟩
      . rintro ⟨hv,un⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have ye:=cN (nw:=nw) (fun p h=>(xl p h).1) zg xu rfl hz ze xv xt o;have zm:=ye.1;have zn:=ye.2.1;have x3:z ∉ r.map H.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map H.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨x3,xb⟩
      . exact bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
     have u:∀ w ∈ m,e5 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw
     have zh:(m.map H.tt).toFinset=insert z g:=by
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
      rw[<- cb H.tt,<- bR z1,zh,bv xp];omega
     have zf:zi&&&gd=gd:=I0 xl z1 u zm (zh ▸ xq) hle'
     have xr:(pz - a.c)&&&gd=gd:=by
      rw[v6 f.length (pz - a.c) zn];intro l hl;have yo:=(v6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yo
      . exact yo
      . have zt:=n8 zg
        have u3:=m2 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(ye.2.2 j hj).2];have:=xt j hj;have:=(zt.2 j hj).1;omega)
        rw[u3.2 l hl] at yo;omega
     have yg:a8 AB m=z0:=Bn hp u (zh ▸ xq)
     have zz:lor (lor 0 (a8 AB l0)) (a8 AB t)=a8 AB r:=by
      simp[r,A7]
     have vi:⟨z,zi,m⟩ ∈ J0 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (a8 AB l0)) r t:=by
      unfold J0;have hpor':E4 ls a.tt (xor M a.tt)=AC:=by simpa[v4,<- xu] using uk
      have hpz0':beq (land (sub pz a.c) gd) gd=AC:=beq_eq.mpr xr;have hfr':v0 M (xor M a.tt) ws=AC:=by simpa[v4,<- xu] using uo
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xz:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw:=by
       simp[nw,xu]
      have xj:lor (lor (lor 0 (a8 AB l0)) (a8 AB t)) a.a0 =
        d6 AB nw|||a8 AB r:=by
       rw[zz,h8,bl];rfl
      rw[xz,xj,show xor M a.tt=z from xu.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yg ⊢
      . left;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr ui;have zj:beq (d6 AB nw|||a8 AB r) z0=AC:=by simpa[beq_eq,n2] using yg
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (d6 AB nw|||a8 AB r) a.s0) z0=AC:=by
         rw[beq_eq,h8,<- yg,n2,n2];apply aw;intro i;simp only[au]
         change ((d6 AB nw).testBit i||(a8 AB r).testBit i||(d6 AB a).testBit i) =
             ((d6 AB nw).testBit i||((d6 AB a).testBit i||(a8 AB r).testBit i))
         cases (d6 AB nw).testBit i<;>cases (a8 AB r).testBit i<;>cases (d6 AB a).testBit i<;>rfl
        simp only[zo,xc,zj,BP,↓reduceIte,BW];rfl
     have ue:⟨z,zi,m⟩ ∈ w9 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ w9 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply eM l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vi
      rwa [<- xg] at u1
     have ud:beq ws.length (k+4)=AB:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AB,by simp[ud,ue,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Jk {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC /\
            M.testBit pq.2=AC/\target.testBit pq.2=AB)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W H),
   (ws.map H.tt).Nodup->(∀ w ∈ ws,e5 M pairs lanes w) ->
   r5 avM_fn lanes k nb.toNat pz ws ->
   o2 (f2 M) (g2 M) target nb.toNat ls zs (ws.map H.tt).toFinset ->
   zs.length<=k ->
   l5 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=AC:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AJ (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=T8 e d
  cases nb<;>simp[l5,x9,Kk,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold l5 x9;simp only[ae,↓reduceIte];exact Bo e (o6 d) f
   . unfold l5 x9;simp only[↓reduceIte];exact Bo e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold l5 x9;simp only[ae,↓reduceIte];exact Jg e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold l5 x9;simp only[↓reduceIte];exact Jg e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o9 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c5 pz l :=
     (v6 lanes.length pz j.1).mp (I0 t e m j (o6 d) f)
    apply eQ (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map H.tt=[target]
    . left;simp[Kk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=fV hp t e m j d f hg;unfold t9;simp only[y4]
      by_cases r:(!nb||beq ws.length (k+4))=AC
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (a8 AB ws) (2^pairs.length - 1)=AC:=beq_eq.mpr s;simp only[u,↓reduceIte,AV,bs,bz];exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AV,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
def B0 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B0 tt rest
def B1 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B1 tt rest
lemma dI (tt:ℕ) (d:W (ℕ×ℕ)) :
  O3 (B0 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[B0],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B0;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p6];simp only[BC]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*B0 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p5]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*B0 tt e)/64 =
       B0 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma dJ (tt:ℕ) (d:W (ℕ×ℕ)) :
  O3 (B1 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[B1],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B1;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p6];simp only[BC]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*B1 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p5]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*B1 tt e)/64 =
       B1 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma N9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W H} (o:∀ w ∈ ws,e5 M h d w) (i:ws.length<=63) :
  g0 ws < 64^d.length /\
  ∀ l < d.length,c5 (g0 ws) l=i2 ws l/\i2 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g0,i2,W2],by simp[i2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e5 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n8 k
  have j:=Bi d.length w.c (g0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c5 (w.c+g0 e) l=c5 w.c l+i2 e l /\
   c5 w.c l+i2 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j0:ℕ:=36
def c8:ℕ:=68719476735
def i6:ℕ:=55041907782
lemma gL:c8=2^j0 - 1:=by decide +kernel
lemma D6 (r:ℕ):c8.testBit r=decide (r < j0):=by
 rw[gL,ax]
def Ks:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def iT (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def B5:W (W ac):=Ks.map iT
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def L5 (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c7 (M k:ℕ):Prop:=¬ l4 (f2 M) (g2 M) (i6&&&M) k 1 (L5 M)
def J5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r9 e w.tt)&&beq w.hi (r7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B0 w.tt d)&&beq w.b (B1 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def L6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=r9 e w
 let hi:=r7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B0 w d
 let b:=B1 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w3 xs d else w3 xs (x::d)
lemma W1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:H}
  (h:J5 M e d w=AC):e5 M e d w:=by
 unfold J5 at h;simp only[ah,cj,beq_eq,i4,h8,v4] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact dI w.tt d
 . rw[hb];exact dJ w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def g8 (H:W (W ac)) (i:ℕ):ℕ:=y6 (H.map fun w=>w.getD i AB)
lemma fI (H:W (W ac)) (i r:ℕ) :
  (H.map fun w=>w.getD i AB).getD r AB=(H.getD r []).getD i AB:=by
 simp only[cx,CA];cases H[r]?<;>simp
lemma x8 (H:W (W ac)) (i r:ℕ) :
  (g8 H i).testBit r=(H.getD r []).getD i AB:=by
 rw[g8,Cf,fI]
lemma Cm {H:W (W ac)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by
 simp only[cx,cy h,Option.getD_some];exact cc h
lemma Cl {H:W (W ac)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by
 simp[BJ h]
lemma fK {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AB=w.getD i AB:=by
 simp only[step,cx];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma fJ {w:W ac} {g:Gate} :
  (step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by
 simp[step]
lemma Kh (H:W (W ac)) (g:Gate) (r:ℕ) :
  (H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cx,CA]
 by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma Cw {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g8 (H.map (fun w=>step w g)) i=g8 H i:=by
 apply aw;intro r;rw[x8,x8,Kh]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[fK (by rw[hl _ (Cm h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Cl (cz h)]
lemma fX {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L) {i:ℕ}
  (hi:L<=i):g8 H i=0:=by
 apply aw;intro r;rw[x8,cp]
 by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Cm h)];exact hi)
 . rw[Cl (cz h)];rfl
lemma gS {H:W (W ac)} (hN:H.length=j0) (i r:ℕ) (hr:j0<=r) :
  (g8 H i).testBit r=AB:=by
 rw[x8,Cl (by omega)];rfl
lemma Kq {x:ℕ} (hx:∀ r,j0<=r->x.testBit r=AB):x&&&c8=x:=by
 apply aw;intro r;rw[ar,D6]
 by_cases h:r < j0<;>simp[h];exact hx r (cz h)
lemma Ku {x:ℕ} (hx:∀ r,j0<=r->x.testBit r=AB):x|||c8=c8:=by
 apply aw;intro r;rw[au,D6]
 by_cases h:r < j0<;>simp[h];exact hx r (cz h)
def Cz (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B2 {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=j0) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j0->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i AB)) /\
   (j0<=r->z.testBit r=AB)) :
  g8 (H.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[x8,Kh]
 by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=fJ (w:=H.getD r []) (g:=g);rw[hl _ (Cm h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Kw:GateOp->ac
 | GateOp.not=>AC
 | _=>AB
def y3 (gs:W Gate):ℕ:=(gs.filter fun g=>Kw g.op).length
lemma cF (C:Circuit):y3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold y3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma fZ {H:W (W ac)} {L:ℕ} (hl:∀ w ∈ H,w.length=L)
  (hN:H.length=j0) (av:ad ℕ) (d:∀ i,k9 c8 av (g8 H i))
  (g:Gate) (hg:Cz g) :
  ∃ z,(k9 c8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f2 c8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c8 a)) /\
   g8 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=gS hN;have m:∀ r,j0<=r->c8.testBit r=AB:=fun r hr=>by rw[D6];simp;omega
 have hmk':∀ r,r < j0->c8.testBit r=AC:=fun r hr=>by rw[D6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c8,inl (inr (inl rfl)),B2 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),B2 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c8,inl (inr (inl rfl)),B2 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g8 H i,inl (d i),B2 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],hi i r⟩
  . refine ⟨g8 H i,inl (d i),B2 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],hi i r⟩
  . refine ⟨c8^^^g8 H i,?_,B2 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g8 H i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g8 H i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g8 H i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g8 H i&&&g8 H j,?_,B2 hl hN _ _ ?_⟩
    . by_cases f:g8 H i&&&g8 H j=0
      . exact inl (inl f)
      . by_cases e:g8 H i&&&g8 H j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Kq (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Kq (hi i)];exact d i
            . by_cases he:g8 H i=g8 H j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g8 H i|||g8 H j,?_,B2 hl hN _ _ ?_⟩
    . by_cases f:g8 H i|||g8 H j=0
      . exact inl (inl f)
      . by_cases e:g8 H i|||g8 H j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BZ];exact d j
          . rw[hi1,bl,Ku (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,ct];exact d i
            . rw[hj1,Ku (hi i)] at e;exact absurd rfl e
            . by_cases he:g8 H i=g8 H j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c8^^^g8 H i,?_,B2 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g8 H i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g8 H i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g8 H i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def O7 (gs:W Gate) (H:W (W ac)):W (W ac):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma gD (gs:W Gate) :
  ∀ H,O7 gs H=H.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro H;simp[O7]
 | cons g gs ih=>intro H;show O7 gs (H.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma gE (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Cz g)
  (m:tgt≠0) (l:tgt≠c8) :
  ∀ (L:ℕ) (H:W (W ac)) (av:ad ℕ),(∀ w ∈ H,w.length=L)->H.length=j0 ->
   (∀ i,k9 c8 av (g8 H i))->∀ o,g8 (O7 gs H) o=tgt ->
   l4 (f2 c8) (g2 c8) tgt gs.length (y3 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=fZ hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=j0:=by simp[hN]
  have e:y3 gs<=y3 (g::gs):=by
   unfold y3;rw[BM];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k9 c8 av (g8 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Cw hl g hi];exact d i
    exact inl (F5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k9 c8 (insert z av) (g8 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cw hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     F5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k9 c8 (insert z av) (g8 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cw hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    have hnc_succ:y3 (g::gs)=y3 gs+1:=by
     unfold y3;rw[BM,ite_eq_left (by simp[Kw,j])];simp
    have h:y3 (g::gs) - 1=y3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma iB:B5.length=j0:=by decide +kernel
lemma Kv:∀ w ∈ B5,w.length=12:=by decide +kernel
lemma Jo:i6≠0/\i6≠c8/\i6&&&c8=i6:=by decide +kernel
lemma gV:(AI 12).all (fun i =>
 let x:=g8 B5 i
 beq x 0||beq x c8||(a3.map (fun u=>land u c8)).contains x)=AC:=by decide +kernel
def V7 (i j w:Nat):Nat:=S8 (CE 2 i) fun pi=>S8 (CE 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q34 (i j w:Nat):V7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold V7;rw[De,De,X5,X5];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma dX (i j w k:Nat) :
  (V7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q34]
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
def m4:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>V7 i j (m4 xs w)
def By:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (By xs)
lemma M5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m4 xs w).testBit k=w.testBit (By xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (dX i j _ k).trans (ih _)
lemma dV (xs:W (Nat×Nat)):Function.Injective (m4 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(By xs).surjective k;simpa only[M5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma dU (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a&&&b)=m4 xs a&&&m4 xs b:=by
 apply aw;intro j;simp only[M5,ar]
lemma eE (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a|||b)=m4 xs a|||m4 xs b:=by
 apply aw;intro j;simp only[M5,au]
lemma dW (xs:W (Nat×Nat)) (a b:Nat) :
  m4 xs (a^^^b)=m4 xs a^^^m4 xs b:=by
 apply aw;intro j;simp only[M5,ay]
lemma dK (xs:W (Nat×Nat)):m4 xs 0=0:=by
 apply aw;intro j;simp[M5]
lemma Iq (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l4 (f2 m) (g2 m) g k nu s ->
  l4 (f2 (m4 xs m)) (g2 (m4 xs m))
   (m4 xs g) k nu (s.image (m4 xs)):=by
 let f:=m4 xs;have fi:Function.Injective f:=dV xs;have z0:f 0=0:=dK xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact AU f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,AU f ha,f b,AU f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (dU xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (eE xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AU f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (dW xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l7 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l4 (f2 M) (g2 M) (i6&&&M) k 1 (l7 M A)
def E1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E1 xs (am/2) else E1 xs (am/2)
def B (am:ℕ):W ℕ:=E1 a3 am
lemma dN {M k:ℕ} (h:c7 M k):U M a3 k:=h
lemma Jh {M k:ℕ} (h:U M a3 k):c7 M k:=h
lemma gG {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l7 M A ⊆ l7 M A':=by
 intro x hx;simp only[l7,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ir {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (I3 hb (gG h))
lemma dC {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC)
  (h':U M A' k):U M A k :=
 Ir (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma V6 (L:W ℕ):∀ (am a:ℕ),a ∈ E1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[E1] at ha
 | cons x xs ih =>
  intro am a ha;simp only[E1] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma cG (am:ℕ) {M k:ℕ} (h:c7 M k):U M (B am) k :=
 Ir (fun a ha=>V6 a3 am a ha) h
def Z (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ o2 (f2 M) (g2 M) (i6&&&M) 1 0 zs S
lemma Bc {M K:ℕ} {A:W ℕ} (h:Z M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=eB hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma eP (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AC)
  (h1:Z M A' K f) (h2:Z M A K (w::f)):Z M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l7,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def O9 (M:ℕ) (d:W ℕ) (l:W H):ac:=d.all (fun r=>(l.map H.tt).contains (land r M))
def m7 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=v3 M d (AI j0)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w3 raw []).map (L6 e f)
def A9 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):ac :=
 let g:=v3 M d (AI j0)
 beq (land M c8) M &&
 beq d (land i6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i6 p.1) 0&&!beq (land i6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (J5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=v3 M d (AI j0)
 beq (land M c8) M &&
 beq d (land i6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i6 p.1) 0&&!beq (land i6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m8 (M d f g:ℕ):ac :=
 let e:=v3 M d (AI j0)
 beq (land M c8) M &&
 beq d (land i6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b7 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l6 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i6 p.1) 0&&!beq (land i6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b9 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m8 M d e i=AC)
  (hl:b7 M g h K f=AC) :
  e0 M d e i g h K f=AC:=by
 unfold e0;unfold m8 at hb;unfold b7 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma eJ (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W H)
  (A:W ℕ) :
  A9 M d g j h i K f e A =
   (e0 M d g j h i K f &&
   decide (e.map H.tt).Nodup &&
   e.all (J5 M (v3 M d (AI j0)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map H.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Kd:∀ (xs d:W ℕ) (y:ℕ),y ∈ w3 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[w3]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AC
  . have hx:x ∈ d:=bu.mp hc;rw[w3,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[w3,ite_eq_right hc,ih,aN,aN];tauto
lemma eK:∀ (xs d:W ℕ),d.Nodup->(w3 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[w3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AC
  . rw[w3,ite_eq_left hc];exact ih d h
  . rw[w3,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma iS (d e:W (ℕ×ℕ)) (w:ℕ):(L6 d e w).tt=w:=rfl
lemma gA (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (L6 d e)).map H.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,iS]
lemma Kl (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m7 M d e A).map H.tt =
   w3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 gA _ _ _
lemma fY {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AB) (h1:beq y M=AB) :
  J5 M d e (L6 d e y)=AC:=by
 unfold J5 L6;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Ki {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:H}
  (hw:w ∈ m7 M d e A) :
  ∃ x ∈ A,w=L6 (v3 M d (AI j0)) e (land x M) /\
   beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m7,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Kd _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Bx {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:e0 M d f j g i K e=AC) :
  A9 M d f j g i K e (m7 M d e A) A=AC:=by
 rw[eJ,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Kl];exact eK _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Ki hw;exact fY (by rw[i4,i4,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m7 M d e A).map H.tt).contains (land x M))=AC
   rw[Kl]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Kd _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Ki hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=gH ha hl
lemma dM {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AC) (h:Z M A K req'):Z M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma bX {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  Z M A K e:=by
 intro zs S f hS _ d;exact h (I3 (V8 (Im (o6 d)) f (le_refl 1)) hS)
lemma Kc {M d xc zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W H}
  {A zu:W ℕ}
  (zr:A9 M d xc zv m o K e z A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (x4:∀ l ∈ z.sublists.filter (fun l=>O9 M zu l&&A3 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ o2 (f2 M) (g2 M) d 1 0 zs (l.map H.tt).toFinset) :
  Z M A K zu:=by
 unfold A9 at zr
 simp only[ah,cj,beq_eq,ble_eq,i4,v4,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have y1:d≠0:=fun he=>by simp[he] at xg
 have xz:d≠M:=fun he=>by simp[he] at xf
 let i:=v3 M d (AI j0)
 have v:∀ pq ∈ i,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Ca M d (AI j0)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xo⟩,xn⟩,xi⟩,_⟩:=zi p hp
  have z2:d&&&p.1=i6&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xi,?_⟩
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];intro he;simp[he] at xn
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x3 xp xa;rw[<- k] at xa;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map H.tt).Nodup:=by
  have xh:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt List.filter_sublist;exact zk.sublist xh
 have j:∀ w ∈ l,e5 M i e w:=fun w hw =>
  W1 (zj w (ca.mp hw).1)
 have zq:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zl:=x3 xm;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xv,xu⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zm⟩:=az.mp s;exact ⟨w,⟨xd,zm.symm ▸ xm⟩,zm⟩
 have hpor':o2 (f2 M) (g2 M) d 1 0 zs (l.map H.tt).toFinset:=zq ▸ xa;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=o9 htr';rw[bR za,cb] at this;omega
 have xl:=U0 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=N9 j (by omega)
 have zb:=m2 e.length (l6 K e) (g0 l) xl.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have:=y _ s;rw[xl.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:r5 (fun M'=>l7 M' A) e K 1 (o - g0 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have yg:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xl.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xe⟩:=az.mp (ze w zn)
  have xw:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xe,bn,bo M _,yg.1]
  rw[xw]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xk:(o - g0 l)&&&m=m:=by
  rw[x1];exact I0 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yf:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=H9 v j htr';rw[hl,y0] at h1
    have zx:0 < i.length:=by
     have xr:∃ b < j0,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y1;apply aw;intro b;rw[cp]
      by_cases hb':b < j0
      . by_cases z0:M.testBit b=AC
        . exact dg.mpr (zc b hb' z0)
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xs:∃ b < j0,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply xz;apply aw;intro b
      by_cases hb':b < j0
      . by_cases z0:M.testBit b=AC
        . have xy:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xy,z0]
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xi,yd,yc⟩:=xr;obtain ⟨q,yb,ya,y2⟩:=xs
     have s:(p,q) ∈ i:=by
      simp only[i,Bs,N8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xi,yd,yc⟩,q,⟨yb,ya,y2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have ye:A3 zv m o K l=AC:=by
  unfold A3;simp only[yf,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zt,xk⟩,?_⟩,?_⟩
  . rw[xb]
    cases xt:beq l.length (K+1)
    . simp only[aj];exact H9 v j htr'
    . simp only[ai];exact F4 v za j htr' t (beq_eq.mp xt)
  . split_ifs with h
    . rw[xb];exact Bj v za j htr' t h
    . rfl
 have zw:O9 M zu l=AC:=by
  simp only[O9,bt,i4,bu];intro r hr;have xq:=xp r hr;rw[<- zq] at xq;exact aF.mp xq
 have zp:l ∈ z.sublists.filter (fun l=>O9 M zu l&&A3 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,ye]⟩
 exact x4 l zp zs t hpor'
lemma cS {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W H}
  {A:W ℕ}
  (zt:A9 M d ze zn o j K e f A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:A3 zn o j K f=AC ->
   !l5 M d ze zn o K AC 0 (sub j (g0 f)) f=AC) :
  Z M A K A:=by
 unfold A9 at zt
 simp only[ah,cj,beq_eq,ble_eq,i4,v4,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,x4⟩,x3⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xk:d≠0:=fun he=>by simp[he] at x4
 have xj:d≠M:=fun he=>by simp[he] at x3
 let s:=v3 M d (AI j0)
 have r:∀ pq ∈ s,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Ca M d (AI j0)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xi⟩,xh⟩,xa⟩,_⟩:=zl p hp
  have zb:d&&&p.1=i6&&&p.1:=by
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
 have m:∀ w ∈ f,e5 M s e w:=fun w hw=>W1 (zm w hw)
 have xc:(f.map H.tt).toFinset=S:=by
  rw[<- xd];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xt⟩,rfl⟩;exact xt
  . intro xg;have zo:=zz xg;simp only[l7,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xr,xq⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xr
    . exact absurd h1 xq
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xg⟩,zp⟩
 have hpor':o2 (f2 M) (g2 M) d 1 0 zs (f.map H.tt).toFinset:=xc ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=o9 htr';rw[bR g,cb] at this;omega
 have xf:=U0 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=N9 m (by omega)
 have zc:=m2 e.length (l6 K e) (g0 f) xf.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have:=z0 _ y;rw[xf.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:r5 (fun M'=>l7 M' A) e K 1 (j - g0 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have ya:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xf.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l7 (e.getD k (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xs:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,ya.1]
  rw[xs]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xe:(j - g0 f)&&&o=o:=by
  rw[zj];exact I0 (avM_fn:=fun M'=>l7 M' A) v g m zi htr' z
 have y2:f.isEmpty=AB:=by
  cases hl:f
  . exfalso;have h1:=H9 r m htr';rw[hl,y0] at h1
    have zw:0 < s.length:=by
     have xn:∃ b < j0,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xk;apply aw;intro b;rw[cp]
      by_cases hb':b < j0
      . by_cases za:M.testBit b=AC
        . exact dg.mpr (zd b hb' za)
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D6] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xo:∃ b < j0,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xj;apply aw;intro b
      by_cases hb':b < j0
      . by_cases za:M.testBit b=AC
        . have xu:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xu,za]
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D6] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xa,xz,xy⟩:=xn;obtain ⟨q,xx,xw,xv⟩:=xo
     have y:(p,q) ∈ s:=by
      simp only[s,Bs,N8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xa,xz,xy⟩,q,⟨xx,xw,xv⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have y1:A3 zn o j K f=AC:=by
  unfold A3;simp only[y2,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zu,xe⟩,?_⟩,?_⟩
  . rw[zr]
    cases xp:beq f.length (K+1)
    . simp only[aj];exact H9 r m htr'
    . simp only[ai];exact F4 r g m htr' z (beq_eq.mp xp)
  . split_ifs with h
    . rw[zr];exact Bj r g m htr' z h
    . rfl
 have h1:=Jk (avM_fn:=fun M'=>l7 M' A) xk xj r v K AC 0
  (j - g0 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv y1;change !l5 M d ze zn o K AC 0 (j - g0 f) f=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma T2 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e0 M d f j g h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g0 (m7 M d e A)),m7 M d e A⟩]:W i0).all
   (fun s=>!l5 M d f j g K AC s.ls s.pz s.ws)=AC) :
  Z M A K A :=
 cS (Bx k) hL (fun _=>by simpa using i)
lemma cV {K m:ℕ}
  (d:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=AC)
  (h:Z c8 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ o2 (f2 c8) (g2 c8) i6 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp d x (V6 a3 m x hx);simpa[ah,i4,and_assoc] using hp
 have ht:i6&&&c8=i6:=Jo.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b6 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC) (h':U M A' k):U M A k:=dC h h'
lemma a4 (am:ℕ) {M k:ℕ} (h:c7 M k):U M (B am) k:=cG am h
lemma a9 {M k:ℕ} (h:c7 M k):U M a3 k:=h
lemma d5 {M k:ℕ} (h:U M a3 k):c7 M k:=h
lemma d4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AC) (h1:Z M A' K d) (h2:Z M A K (w::d)):Z M A K d:=eP w hA h1 h2
lemma d0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AC) (h:Z M A K req'):Z M A K d:=dM e h
lemma n0 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):Z M A K d:=bX d h
lemma k7 {M K:ℕ} {A:W ℕ} (h:Z M A K []):U M A K:=Bc h
lemma N {a b:ac} (h:(a&&b)=AC):a=AC:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AC):b=AC:=(ah a b ▸ h).2
lemma J {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def X4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ij {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ X4 M A<->x ∈ l7 M A:=by
 simp only[X4,l7,ca,az,bi,aF,
  ah,cj,i4]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,dg.mpr (fun h=>h0 (beq_eq.mp h)),dg.mpr (fun h=>h1 (beq_eq.mp h))⟩
def X (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m4 xs M) M'&&beq (m4 xs (land i6 M)) (land i6 M')&&(X4 M A).all (fun x=>(X4 M' A').contains (m4 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=AC)
  (h:U M' A' k):U M A k:=by
 unfold V at d;simp only[ah,beq_eq,i4,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Iq xs M (i6&&&M) k 1 (l7 M A) hb;rw[hM,hT] at hb';apply h;apply I3 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ij.mp (e x (Ij.mpr hx))
lemma Bw:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(E1 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold E1
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (V6 xs (m/2) x e),Bw xs (m/2) d.2⟩
  . exact Bw xs (m/2) d.2
def g5 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c8) M_sub&&!beq (land i6 M_sub) 0&&!beq (land i6 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma g9 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=AC)
  (z1:a3.Nodup)
  (d:g5 M_sub K_sub K (B m)=AC)
  (hL:U M_sub (B m) K_sub) :
  Z c8 (B m) K (B m):=by
 unfold g5 at d;simp only[ah,cj,beq_eq,ble_eq,i4] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:i6&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:i6&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:i6&&&c8=i6:=Jo.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp p x (V6 a3 m x hx);simpa[ah,i4,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l7,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k9 M_sub (l7 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ik j z0 z zs 1 (B m).toFinset (l7 M_sub (B m)) y g;have q:(B m).Nodup:=Bw a3 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=AC)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=AC)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (V8 z2 e (le_refl 1))
def I7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W i0
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i0) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i0) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j7 e l) (beq len K))
       (beq (a8 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W i0) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i0)
       (AA (motive:=fun _=>W i0) []
        (I7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i0) []
       (S8 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i0) []
         (S8 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i0) []
           (I7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def t8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W i0:=I7 h e K g M d (J6 AC d) 0 f 0 []
lemma fW (l1 l2:W H):g0 (l1++l2)=g0 l1+g0 l2:=by
 induction l1 with
 | nil=>simp[g0]
 | cons w ws ih=>change w.c+g0 (ws++l2)=(w.c+g0 ws)+g0 l2;omega
lemma Be {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W H} (g:∀ w ∈ ws,e5 M e f w) (r:ℕ) (hr:e.length<=r) :
  (a8 d ws).testBit r=AB:=by
 rw[l9];simp only[AX];intro w hw;have h1:=Kn (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AC);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AC);rw[h1];decide
lemma Ip {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W H} (g:∀ w ∈ ws,e5 M d f w) (h:a8 AB ws=2^d.length - 1) :
  a8 AC ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l9,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l9,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Be g r i,ax];simp[hr]
lemma Ih {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W H} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e5 M d e w) (g:∀ w ∈ ws,e5 M d e w)
  (f:a8 AC (l1++l2)=2^d.length - 1) :
  lor (a8 AC l1) (a8 AC ws)=2^d.length - 1:=by
 apply aw;intro r;change ((a8 AC l1)|||(a8 AC ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,A7,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l9,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a8 AC ws).testBit r=AC:=by
      rw[l9,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,CD]
 . have j:d.length<=r:=by omega
   rw[Be h r j,Be g r j,ax];simp[hr]
lemma dG {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W H} (m:∀ w ∈ p,e5 M l d w) (o:∀ w ∈ q,e5 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l6 K d - g0 (p++q))&&&f8 d.length=f8 d.length) :
  (l6 K d - g0 p)&&&f8 d.length=f8 d.length:=by
 have u:=U0 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e5 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=N9 n (by omega);have j:=N9 m (by simp at t;omega)
 have i:=m2 d.length (l6 K d) (g0 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m2 d.length (l6 K d) (g0 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v6 d.length _ i.1] at hg;rw[v6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i2 p f<=i2 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i2]
  | cons w ws ih=>simp only[ci,i2];exact Nat.add_le_add_left ih _
 omega
lemma Ii {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W H),
   l2.Sublist ws ->
   ((d.reverse++ws).map H.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e5 M e lanes w) ->
   O9 M zb (d.reverse++l2)=AC ->
   A3 (2^e.length - 1) (f8 lanes.length) (l6 K lanes) K (d.reverse++l2)=AC ->
   (⟨0,l6 K lanes - g0 (d.reverse++l2),d.reverse++l2⟩:i0) ∈
    I7 (2^e.length - 1) (f8 lanes.length) K zb M ws (J6 AC ws)
     d.length (l6 K lanes - g0 d.reverse) (a8 AC d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[AN] at o q ⊢;unfold A3 at q;simp only[ah,cj,ble_eq,beq_eq,i4] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AC:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:a8 AC d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ip o hnc
  unfold I7
  have zi:(!d.isEmpty&&beq (a8 AC d.reverse) (2^e.length - 1))=AC:=by
   simp[z2,zq]
  have zh:AA
    (AA AC (j7 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (a8 AB d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AC:=by
   cases h1:d.length.beq (K+1)
   . simp only[h9]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l6 K lanes - g0 d.reverse,d.reverse⟩:i0) ∈
   AA (motive:=fun _=>W i0) [] [⟨0,l6 K lanes - g0 d.reverse,d.reverse⟩]
    (AA
     (AA AC (j7 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (a8 AB d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e5 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e5 M e lanes w:=o w (BK _ (List.mem_cons_self));have j:∀ x ∈ ws,e5 M e lanes x:=fun x hx=>o x (BK _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e5 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BK _ (t.subset hl))
  have i:=q;unfold A3 at i;simp only[ah,cj,ble_eq,beq_eq,i4] at i
  have l:a8 AC (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ip zm hnc
  rw[fU AC (w::ws)];unfold I7;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[BF,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[BF,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map H.tt hsub').subset za)
   have k:lor (a8 AC d.reverse) (a8 AC ws)=2^e.length - 1 :=
    Ih hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map H.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map H.tt)
   have hwf':∀ x ∈ d.reverse++ws,e5 M e lanes x:=fun x hx=>by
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
    rw[be,fW];change g0 d.reverse+(w.c+0)=_;omega
   have zf:sub (l6 K lanes - g0 d.reverse) w.c =
     l6 K lanes - g0 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e5 M e lanes x:=fun x hx=>by
    rw[be,bp,BW] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e5 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l6 K lanes - g0 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply dG zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (a8 AC d.reverse) w.s1=a8 AC (w::d).reverse:=by
    rw[be,A7];change (a8 AC d.reverse)|||w.s1=(a8 AC d.reverse)|||(w.s1|||0);simp
   have k:lor (a8 AC (w::d).reverse) (a8 AC ws)=2^e.length - 1:=by
    apply Ih hsub' m j;rw[n];exact l
   simp only[s,h9,↓reduceIte,De,zf,i4,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map H.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e5 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma eF {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W H}
  {A zr:W ℕ}
  (zc:A9 M e z1 zf k g K d m A=AC)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(t8 zf k g K zr M m).all
   (fun s=>!l5 M e z1 zf k K AC s.ls s.pz s.ws)=AC) :
  Z M A K zr:=by
 have zz:=zc;unfold A9 at zc
 simp only[ah,cj,beq_eq,ble_eq,i4,v4,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,x4⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xc:e≠0:=fun he=>by simp[he] at zx
 have xb:e≠M:=fun he=>by simp[he] at zw
 let z0:=v3 M e (AI j0)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
   M.testBit pq.2=AC/\e.testBit pq.2=AB:=Ca M e (AI j0)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,x3⟩,x2⟩,xd⟩,_⟩:=v p hp
  have q:e&&&p.1=i6&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xd,?_⟩
  . rw[q];intro he;simp[he] at x3
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e5 M z0 d w:=fun w hw=>W1 (zd w hw);apply Kc zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g0 l,l⟩:i0) ∈ t8 zf k g K zr M m:=by
  unfold t8;rw[zi,r,t]
  have h1:=Ii x4 i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g0,a8] using h1
 have zg:∀ w ∈ l,e5 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map H.tt).Nodup:=n.sublist (j.map H.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o9 htr';rw[bR zj,cb] at this;omega
 have x1:=U0 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=N9 zg (by omega)
 have y:=m2 d.length (l6 K d) (g0 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:r5 (fun M'=>l7 M' A) d K 1 (g - g0 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have xe:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l7 (d.getD h (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xa:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xe.1]
  rw[xa]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Jk (avM_fn:=fun M'=>l7 M' A) xc xb zn o K AC 0
  (g - g0 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g0 l,l⟩ ze;change !l5 M e z1 zf k K AC 0 (g - g0 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:e0 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(t8 j f h K k M (m7 M d e A)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  Z M A K k :=
 eF (Bx l) hL i
lemma e4 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e0 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(t8 j f h K [] M (m7 M d e A)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  U M A K :=
 Bc (c6 k hL i)
lemma x7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:e0 M d g j f h K e=AC)
  (hL:∀ p ∈ e,c7 p.1 (p.2 - 1))
  (i:(t8 j f h K [] M (m7 M d e a3)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  c7 M K :=
 Jh (e4 k (fun p hp=>dN (hL p hp)) i)
abbrev E3 (cell target ngoal m60 guard k:ℕ) (s:i0):ac :=
 !l5 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev X3 (cell target ngoal m60 guard k:ℕ) (q:ac×i0):ac :=
 !l5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a6 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (t8 M60 GD BI K req M (m7 M T L A)).all (E3 M T NG M60 GD K)
lemma fR {K u t:ℕ} {masks:W ℕ}
  (z1:e0 c8 i6 t u 0 0 K []=AC)
  (v:a3.all (fun x=>(land x c8==x)&&(x != 0)&&(x != c8))=AC)
  (z0:(t8 u 0 0 K [] c8 (m7 c8 i6 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map H.tt==B m))=AC)
  (every:∀ m ∈ masks,Z c8 (B m) K (B m)) :
  c7 c8 K:=by
 have d:=Bx (A:=a3) z1;have z:=d;unfold A9 at d
 simp only[ah,cj,beq_eq,ble_eq,i4,v4,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=v3 c8 i6 (AI j0)
 have k:∀ w ∈ m7 c8 i6 [] a3,e5 c8 r [] w :=
  fun w hw=>W1 (g w hw)
 apply Jh;apply Bc;apply Kc z a5;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m7 c8 i6 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g0 l,l⟩:i0) ∈
   t8 u 0 0 K [] c8 (m7 c8 i6 [] a3):=by
  unfold t8
  have h1:=Ii (lanes:=[]) z2 (fun _ h=>by cases h)
   (m7 c8 i6 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l6] using y)
  rw[q];simpa[g0,a8,f8,l6] using h1
 have h:=bt.mp z0 ⟨0,0 - g0 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact cV v (every m hm) zs hz hp
abbrev dh:=[(65431388220,10)]
abbrev di:=[(920346678,10)]
abbrev dj:=[(851968050,8)]
abbrev dk:=[(436314138,8)]
abbrev dl:=[(318844947,8)]
abbrev dm:=B 4079
abbrev dn:=B 3967
abbrev dp:=B 4094
abbrev dq:=B 3071
abbrev dr:=B 4091
abbrev ds:=B 4093
abbrev dt:=B 3583
abbrev du:=B 4031
abbrev dv:=B 4087
abbrev dw:=B 2047
abbrev dx:=B 4063
abbrev dy:=B 3839
abbrev dz:=B 2031
abbrev ea:=B 3055
abbrev eb:=B 3951
abbrev ec:=B 4023
abbrev ed:=B 3999
abbrev ee:=B 3965
abbrev ef:=B 4015
abbrev eg:=B 3963
abbrev eh:=B 3837
abbrev ei:=B 4029
abbrev ej:=B 3966
abbrev ek:=B 3935
abbrev el:=B 3070
abbrev em:=B 3582
abbrev en:=B 3069
abbrev eo:=B 3063
abbrev ep:=B 3959
abbrev er:=B 3838
abbrev es:=B 3567
abbrev et:=B 3551
abbrev eu:=B 2045
abbrev ev:=B 4027
abbrev ew:=B 3575
abbrev ex:=B 3039
abbrev ey:=B 3831
abbrev ez:=B 3067
abbrev fa:=B 2039
abbrev fb:=B 2046
abbrev fc:=B 3823
abbrev fd:=B 3807
abbrev fe:=B 3579
abbrev ff:=B 2015
abbrev fg:=B 4030
abbrev fh:=17452565520
abbrev fj:=1090785345
abbrev fk:=34905131040
abbrev fl:=2181570690
abbrev fm:=8726282760
abbrev fo:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fp:=4363141380
abbrev fq:=1056964608
abbrev fr:=67645734912
abbrev fs:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ft:=16515072
abbrev fu:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fv:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fw:=0x7fffffffffffffff
abbrev fx:=25082032151
abbrev fy:=0x7ffffffffffffffffffffffff
abbrev fz:=66537902141
abbrev ga:=0xffffffffffffffffffffffff
abbrev gb:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gc:=64356335296
abbrev gf:=0xffffffffffffffff
abbrev gg:=258048
abbrev gh:=25082033623
abbrev gi:=64356335355
abbrev gj:=29444124699
abbrev gk:=67628687422
abbrev gl:=59992968695
abbrev gm:=63265546298
abbrev gn:=58902405174
abbrev gp:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev gq:=32715694110
abbrev gr:=0xfffffffffffffffffffffffff
abbrev gu:=59993193975
abbrev gv:=0xfffffffffffffff
abbrev gw:=0x7ffffffff
abbrev gx:=0x20820820
abbrev gy:=988520506
abbrev gz:=937393655
abbrev ia:=0x820820
abbrev ib:=33806217247
abbrev ic:=385971671
abbrev ie:=453097179
abbrev ig:=0x820820820820820820820820820820820820820820
abbrev ii:=23991418902
abbrev ij:=0x7ffffffffffffffffffffff
abbrev ik:=920346678
abbrev il:=318846163
abbrev im:=0x20820820820820820820820820820820820820
abbrev io:=57811402805
abbrev ip:=22900899861
abbrev iq:=19629342738
abbrev ir:=369188886
abbrev it:=27263078400
abbrev iu:=0x820820820
abbrev iv:=63265546240
abbrev iw:=869219571
abbrev ix:=851968050
abbrev iy:=62174760960
abbrev iz:=28353601536
abbrev ja:=23991508992
abbrev jb:=0xfffffffff
abbrev jc:=0x820820820820820820820820820820
abbrev jd:=58902183990
abbrev je:=52894420996
abbrev jf:=13643481145
abbrev jg:=835129344
abbrev jh:=7516221895
abbrev ji:=58888249398
abbrev jj:=45108338688
abbrev jk:=23991509014
abbrev jl:=903306560
abbrev jm:=318768339
abbrev jn:=0x820820820820
abbrev jo:=886046772
abbrev jp:=58902405120
abbrev jq:=55041891392
abbrev jr:=29444126400
abbrev js:=0x7fffffffffffff
abbrev jt:=0x20820
abbrev ju:=55041891394
abbrev jv:=28998219456
abbrev jw:=28353601562
abbrev jx:=25081939415
abbrev jy:=24696156183
abbrev jz:=22900985856
abbrev kc:=469876764
abbrev kd:=436314138
abbrev ke:=65431388220
abbrev kf:=61069295616
abbrev kg:=59978772535
abbrev kh:=56706990132
abbrev kk:=20669551686
abbrev kl:=838864050
abbrev km:=352408917
abbrev kn:=9314443961
abbrev ko:=9314443904
abbrev kp:=7516193223
abbrev kq:=1005567680
abbrev kr:=57811619893
abbrev ks:=55630049331
abbrev kt:=55041854534
abbrev ku:=53968158726
abbrev kv:=27924209664
abbrev kx:=23622410262
abbrev ky:=20669566978
abbrev kz:=13660528696
abbrev la:=0x20820820820
abbrev lc:=285283392
abbrev ld:=7516221447
abbrev lf:=4412481937
abbrev lg:=0x2aaaa9a69a6a68a69a69a698a28a59259a69259a88a5a21965a28965a28a28a268e69a8a229a59a8965a28a28a28
abbrev lh:=954433536
abbrev li:=453097152
abbrev lj:=352408896
abbrev lk:=63265308730
abbrev ll:=57811619840
abbrev lm:=55041907782
abbrev ln:=54539059250
abbrev lp:=46182349504
abbrev lq:=45108338730
abbrev lr:=44722196480
abbrev lu:=23622320150
abbrev lv:=22900985877
abbrev lw:=11995755200
abbrev lx:=8774557721
abbrev ly:=4951114161
abbrev lz:=3221237763
abbrev ma:=0xfffff
abbrev mb:=0x20820820820820820
abbrev md:=0x7166d5653612
abbrev me:=0x6586d84d25528cb88a8477c64454043c13013400c0
abbrev mf:=55041875014
abbrev mg:=53968142338
abbrev mh:=53968125958
abbrev mi:=30064885788
abbrev mj:=20669550598
abbrev ml:=19332071442
abbrev mm:=0x820820820820820820820820820
abbrev mo:=1022607420
abbrev mq:=973319866
abbrev mr:=869010675
abbrev ms:=620910949
abbrev mt:=352407573
abbrev mu:=302063634
abbrev mv:=9297403960
abbrev mw:=57797726261
abbrev mx:=54525955250
abbrev my:=49404370990
abbrev mz:=4934279216
abbrev nd:=46903767083
abbrev nf:=4412481553
abbrev ng:=28998217755
abbrev nh:=24702185495
abbrev ni:=24702092759
abbrev nj:=22554169365
abbrev nl:=12247086
abbrev nm:=11811205131
abbrev nn:=872631552
abbrev np:=869219520
abbrev nq:=0xffffffffffffff
abbrev nr:=0x20820820820820820820820
abbrev ns:=4951318961
abbrev nt:=3221225667
abbrev nv:=1056694334
abbrev nx:=903089525
abbrev ny:=886259712
abbrev nz:=66521911357
abbrev oa:=58888252800
abbrev ob:=48330362925
abbrev oc:=41439879206
abbrev od:=385970199
abbrev oe:=32715571230
abbrev og:=28998217728
abbrev oh:=28353495066
abbrev oi:=281041990
abbrev oj:=26850201600
abbrev ol:=24696157655
abbrev oo:=18538893312
abbrev oq:=16106188815
abbrev os:=13677568953
abbrev ot:=87381
abbrev ou:=0x8e25d6450144
abbrev ov:=0x20820820820820820820
abbrev ow:=7633661959
abbrev ox:=656351665
abbrev oy:=503439390
abbrev oz:=3221245958
abbrev pa:=318844947
abbrev pb:=6657600
abbrev pc:=56707203072
abbrev pd:=50478379055
abbrev pe:=45812809728
abbrev pf:=45108166698
abbrev pg:=44034330624
abbrev ph:=41886157287
abbrev pk:=41449684992
abbrev pl:=39738298405
abbrev pm:=39738146853
abbrev pn:=31625170973
abbrev po:=25082033600
abbrev pp:=23628177430
abbrev pt:=11995754507
abbrev pu:=11714604
abbrev pv:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev pw:=0x820820820820820820
abbrev px:=0x69070e64d8048827c1
abbrev py:=971480640
abbrev ra:=596379840
abbrev rb:=285282321
abbrev rc:=268473410
abbrev rd:=184623769
abbrev re:=7633661952
abbrev rf:=7518056455
abbrev rg:=153957
abbrev rh:=0x8606da5543ce
abbrev ri:=0x716694653612
abbrev rj:=59993193920
abbrev rk:=46182346795
abbrev rl:=41439725990
abbrev rm:=40349356069
abbrev rn:=31146233885
abbrev ro:=25081937943
abbrev rp:=23622410240
abbrev rq:=22554083349
abbrev rr:=20669583366
abbrev rt:=19595837446
abbrev ru:=18258137088
abbrev rv:=13136633881
abbrev rx:=13119856664
abbrev ry:=11995710144
abbrev rz:=0x88a808786
abbrev sc:=0x820820820820820
abbrev sd:=0x6d83cc0c0
abbrev se:=855850176
abbrev sf:=835132480
abbrev sg:=613416996
abbrev sh:=10918464
abbrev si:=0x9a69a69a69a69e79e79e79e8a288e49248e18628a4
abbrev sj:=0x20820820820820
abbrev sk:=9701733
abbrev sn:=9177315
abbrev so:=5592405
abbrev sp:=5506389
abbrev sq:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev sr:=0x238a49a18e39a49a49229668a79e69e69e79e5
abbrev ss:=87360
abbrev su:=79059
abbrev sv:=58888031670
abbrev sw:=55630052595
abbrev sx:=50343939
abbrev sy:=47244820524
abbrev s2:=46903593664
abbrev s3:=45801802368
abbrev s4:=45097159338
abbrev s5:=44722028544
abbrev s6:=44711448576
abbrev s7:=41886314535
abbrev s8:=40802347430
abbrev s9:=39728447525
abbrev ta:=38654853156
abbrev tb:=33294250015
abbrev tc:=29444124672
abbrev td:=29444015835
abbrev te:=27924103194
abbrev tf:=27917395584
abbrev tg:=23622411670
abbrev th:=15036112910
abbrev ti:=11811160779
abbrev tj:=0xffffffffffffffffffffffffffffffffffff
abbrev tk:=0x8545cf8ce3454c37c2
abbrev tm:=0x7cc407886204381800
abbrev tn:=0x6d865888a8088477c64043823013c10c0340
abbrev tp:=0x6586d84d25528cb88a8477c6445404343301
abbrev tq:=0x5cb58a5084c7
abbrev tr:=0x4502ca144
abbrev ts:=0x38a408306684702600
abbrev tu:=869216256
abbrev tv:=835132529
abbrev tw:=707469368
abbrev tx:=639311920
abbrev ty:=588193969
abbrev tz:=5592384
abbrev ua:=369098774
abbrev ub:=352322901
abbrev uc:=281051138
abbrev ud:=281034758
abbrev ue:=0x3ffff
abbrev uf:=7633633287
abbrev ug:=7518056448
abbrev uh:=7516221888
abbrev ui:=7516192775
abbrev uj:=5368729605
abbrev uk:=9853248
abbrev ul:=9320675
abbrev um:=50331843
abbrev uo:=4981971
abbrev uq:=3727374
abbrev ur:=29127
abbrev ut:=28679
abbrev uu:=0xa22a29965a28a28a289669e28a2965
abbrev uv:=0x9e79e49249a69a69a69a69a38e38e3
abbrev uw:=0x8e3861
abbrev ux:=0x8a39639658a59658e5965965966965
abbrev uy:=0x6d98d78968148534454043433823c1
abbrev uz:=0x6d865888a8477c64043013c10c0340
abbrev va:=0x239a59659659659659658e39a5962
abbrev vb:=0x20820820820820820820820820820
abbrev vc:=973316154
abbrev vd:=939757056
abbrev ve:=906190902
abbrev vf:=889412928
abbrev vg:=872418612
abbrev vh:=855846963
abbrev vi:=838860850
abbrev vj:=715825194
abbrev vk:=622264576
abbrev vl:=604129536
abbrev vm:=596520995
abbrev vn:=469762076
abbrev vo:=369188864
abbrev vp:=281041984
abbrev vq:=268457030
abbrev vr:=268440642
abbrev vs:=117514641
abbrev vt:=117469191
abbrev vu:=67628691390
abbrev vv:=67612438462
abbrev vw:=64356331520
abbrev vx:=64340868800
abbrev vy:=63250345658
abbrev vz:=63250345600
abbrev wc:=63250108090
abbrev wd:=62174761017
abbrev we:=62159818809
abbrev wf:=59993190455
abbrev wg:=55041855490
abbrev wh:=55029288966
abbrev wi:=53968109570
abbrev wj:=53955543046
abbrev wk:=53955529730
abbrev wl:=53448478769
abbrev wm:=53448478720
abbrev wn:=52894404608
abbrev wo:=50176122926
abbrev wp:=49392312366
abbrev wq:=46903769792
abbrev wr:=46892497600
abbrev wt:=46182173419
abbrev wu:=45812981802
abbrev wv:=44034330665
abbrev ww:=42540625959
abbrev wx:=41449685030
abbrev wy:=40812306470
abbrev wz:=40802191782
abbrev xd:=40359055360
abbrev xe:=39728599077
abbrev xf:=37590282275
abbrev xg:=37589389314
abbrev xh:=37581109475
abbrev xi:=32220241950
abbrev xj:=29444014107
abbrev xk:=27917393946
abbrev xl:=27263078425
abbrev xm:=25082032128
abbrev xn:=24702091287
abbrev xo:=24696157632
abbrev xp:=23628177408
abbrev xq:=23622411648
abbrev xr:=22548664341
abbrev xt:=22548578325
abbrev xu:=20719939603
abbrev xv:=20669568064
abbrev xw:=19595804678
abbrev xx:=19595788294
abbrev xy:=19327354002
abbrev xz:=16357847055
abbrev ya:=13119782936
abbrev yc:=11995709451
abbrev yd:=11814089408
abbrev ye:=0x9659659669a69a68e38e4921862
abbrev yf:=0x9659638e38a38e38e49248638e1
abbrev yg:=0x269659669a69658e38e18628a2
abbrev yh:=0x20820820820820820820820820
abbrev yi:=5059795
abbrev yj:=9314377769
abbrev yk:=9297199160
abbrev yl:=8774558336
abbrev ym:=8774492800
abbrev yn:=7633662407
abbrev yo:=7633633735
abbrev yp:=5452595205
abbrev yq:=50405521
abbrev yr:=4949483569
abbrev yu:=4932706352
abbrev yv:=4395704336
abbrev yw:=4294975489
abbrev yx:=3221278726
abbrev yy:=3221262400
abbrev yz:=3221246022
abbrev zd:=141474
abbrev ze:=108186
abbrev zf:=1039654781
abbrev zg:=10383399
abbrev zi:=0x9259669a28a38e38e38e38e3
abbrev zj:=0x8e25d64502ca
abbrev zk:=0x8cb88a808786
abbrev zm:=0x8606da3ce248
abbrev zn:=0x820820820820820820820820
abbrev zo:=0x7de6584d2445404382301340
abbrev zp:=0x6584d28cb88a7c6445404301
abbrev zq:=0x5cb58a5494c7
abbrev zr:=0x279e48a59629648a5925966
abbrev zu:=0x259269618e69249e79a79e7
abbrev zv:=973319808
abbrev zw:=939753472
abbrev zx:=906194358
abbrev zy:=906194304
abbrev zz:=903306613
abbrev F1:=889412981
abbrev F2:=855850227
abbrev L0:=775626808
abbrev St:=724509312
abbrev aa0:=704848568
abbrev aa1:=698784320
abbrev aa2:=620888353
abbrev aa3:=603982116
abbrev aa4:=588193841
abbrev aa5:=570425520
abbrev aa6:=554106929
abbrev aa7:=419534425
abbrev aa8:=402751512
abbrev aa9:=335627520
abbrev ab0:=335545620
abbrev ab1:=281067526
abbrev ab2:=281058368
abbrev ab3:=281025602
abbrev ab4:=268471298
abbrev ab5:=268468226
abbrev ab6:=0x8e27176d5694653450144
abbrev ab7:=0x85088f7ce80d78c103081
abbrev ab8:=0x7de6584d2445404382340
abbrev ab9:=0x7de658445404382301340
abbrev ac0:=0x6d95534454043433823c1
abbrev ac1:=9853285
abbrev ac2:=9850917
abbrev ac3:=7190235
abbrev ac4:=174762
abbrev ac5:=0x279e79239249268618a2
abbrev ac6:=0x269a49259a68a39218a2
lemma g6:a3.all (fun x=>(Nat.land x c8==x)&&(x != 0)&&(x != c8))=AC:=by decide +kernel
lemma h7:a3.Nodup:=by decide +kernel
abbrev bO:List (ℕ×ℕ):=[]
abbrev Zx:=[(ny,7),(ja,7),(40812306432,7)]
abbrev Zy:List (ℕ×ℕ):=[]
abbrev Zz:List (ℕ×ℕ):=[]
abbrev aA:=[(ta,5),(s9,4)]
abbrev aB:List (ℕ×ℕ):=[]
abbrev aC:List (ℕ×ℕ):=[]
abbrev aD:List (ℕ×ℕ):=[]
abbrev aE:=[(su,7),(jm,7),(sx,5)]
abbrev aG:=[(ur,7),(ir,6),(mt,6),(ut,5),(il,9),(ab0,5)]
abbrev aH:=[(mu,5)]
abbrev aI:=dl
abbrev aJ:=[(lz,5)]
abbrev aK:=[(lj,7),(ot,7),(lc,5),(20805,5)]
abbrev aL:=[(km,9)]
abbrev aM:List (ℕ×ℕ):=[]
abbrev aO:=[(kx,6),(ja,6),(ir,6),(ii,6)]
abbrev aP:=[(lj,7),(ut,5),(rb,5),(ir,6),(ss,5),(95703,8),(aa9,5),(mt,6)]
abbrev Ld:=dl
abbrev Le:=dl
abbrev Lf:=[(jm,7)]
abbrev Lg:=[(jw,9)]
abbrev Lh:=[(ss,5)]
abbrev Li:=[(kx,8)]
abbrev Lj:List (ℕ×ℕ):=[]
abbrev Lk:=[(pu,6),(uq,5)]
abbrev Ll:=[(ja,6),(jw,8),(lu,5),(kx,7),(mi,6)]
abbrev Lm:=[(ii,7)]
abbrev Ln:=[(kc,7),(mi,7),(jz,7),(lv,8),(xl,8),(vn,5)]
abbrev Lo:=[(ur,7),(kp,7),(ut,5),(ui,5)]
abbrev Lp:List (ℕ×ℕ):=[]
abbrev Lq:=[(ld,6),(vt,5),(uf,5),(re,5)]
abbrev Lr:=[(oq,9),(15267323918,8),(pt,8),(ow,7)]
abbrev Ls:=[(15032442894,7),(nm,7),(ut,5),(57358,5)]
abbrev Lt:=[(ip,7),(jy,9),(ja,6)]
abbrev Lu:=[(jy,9)]
abbrev Lv:=[(od,9)]
abbrev Lw:=[(od,9),(jz,7),(ii,7),(iq,5)]
abbrev Lx:=[(lz,5),(ut,5)]
abbrev Ly:=[(ld,8)]
abbrev Lz:=[(mt,6),(lu,5),(ui,5),(ut,5),(sx,5),(ii,7),(ip,7)]
abbrev Ma:=[(jk,8),(ir,6),(iq,5),(lz,5),(ow,7)]
abbrev Mb:=[(jk,8),(ir,6),(kx,6),(uf,5),(ja,6),(ow,7),(iq,5),(lz,5),(ua,4),(rp,4)]
abbrev Mc:=[(jk,8),(ir,6),(kx,6),(lv,8),(re,5),(uf,5),(vt,5),(xr,6),(ip,6),(ja,6),(ld,6),(ow,7),(mt,6),(ii,6),(jz,6),(ua,4),(rp,4),(xt,4)]
abbrev Md:=[(jh,9),(fx,10)]
abbrev Me:=[(il,9),(fx,10)]
abbrev Mf:=[(su,7),(xr,6),(ot,6),(jh,9),(lu,5)]
abbrev Mg:=[(ol,10),(fx,10)]
abbrev Mh:=[(ic,10),(fx,10)]
abbrev Mi:=[(ic,10)]
abbrev Mj:=[(fx,10)]
abbrev Mk:=[(tz,7),(lj,6)]
abbrev Ml:=[(kl,7),(iq,5)]
abbrev Mm:=[(sf,8)]
abbrev Mn:=[(uk,6),(ny,6),(lj,6),(nn,6),(jg,6),(tz,6)]
abbrev Mo:=[(io,10),(nx,10),(jp,10),(6125015,10),(mw,10),(F1,10),(42530402343,10),(ji,10),(oa,10),(41886317031,11),(gh,11),(vg,7),(rg,7),(nj,8),(tg,8),(jd,9)]
abbrev Mp:=[(ii,7),(kp,7),(jm,7),(ip,7)]
abbrev Mq:=[(jh,9),(il,9),(ol,10),(ic,10),(jx,10),(fx,10),(kp,7),(jm,7),(km,8),(tg,8),(ab0,5),(yp,5)]
abbrev Mr:=[(pm,6),(ip,6)]
abbrev Ms:=[(iq,5),(xy,5)]
abbrev Mt:=[(wm,9)]
abbrev Mu:=[(wm,9)]
abbrev Mv:=[(ip,6),(lv,9),(pm,6),(pl,9),(io,9),(wl,10),(ll,10)]
abbrev Mw:=[(zz,12)]
abbrev Mx:List (ℕ×ℕ):=[]
abbrev My:=[(uq,5)]
abbrev Mz:=[(ir,6)]
abbrev Na:List (ℕ×ℕ):=[]
abbrev Nb:=[(se,8),(11451072,8),(li,8),(zv,7),(ra,4)]
abbrev Nc:=[(ul,9),(il,9),(mr,10),(937393600,11),(kl,7)]
abbrev Nd:=[(nn,7),(153920,5),(ss,5),(vl,5)]
abbrev Nf:=[(rg,8)]
abbrev Ng:=[(ot,8)]
abbrev Nh:=[(vf,9),(ms,9),(so,9),(nx,10),(vg,7)]
abbrev Ni:List (ℕ×ℕ):=[]
abbrev Nj:=[(rg,7)]
abbrev Nk:List (ℕ×ℕ):=[]
abbrev Nl:=[(sf,8)]
abbrev Nm:=[(ln,8),(pf,5),(oh,5),(te,5)]
abbrev Nn:=[(kl,6),(sn,6),(uo,6),(um,5),(74898,5),(il,8),(zd,5),(ul,8),(yi,8),(tv,9),(np,9)]
abbrev No:=[(vl,5),(153920,5),(zd,5),(kl,6),(aa3,5),(149796,5),(158118,8),(ms,8),(sn,6),(tv,9),(iw,11),(uk,7),(sk,6),(ul,8),(rg,7)]
abbrev Np:=[(tz,7),(sf,8),(nn,6),(lj,6)]
abbrev Nq:=[(ub,6),(sp,6),(iw,11),(91542,8),(jl,10)]
abbrev Nr:=[(jo,7),(ir,7)]
abbrev Ns:=[(jo,8)]
abbrev Nt:=[(jo,7),(10117158,7)]
abbrev Nu:=dj
abbrev Nv:=[(jo,7),(ix,7),(ve,7)]
abbrev Nw:=[(zy,7),(ss,5),(153920,5),(zd,5),(kl,6),(um,5),(su,6),(aa3,5),(149796,5),(zx,10),(ub,6),(ot,7),(ic,10),(ms,8),(162279,8),(uo,6),(yi,8),(sn,6),(tv,9),(np,9),(iw,11),(sk,6),(ac1,8),(10385895,10),(jl,9)]
abbrev Nx:List (ℕ×ℕ):=[]
abbrev Ny:=[(mu,5),(iq,5),(ir,7),(ja,6)]
abbrev Nz:=[(5058579,8),(rf,9),(nj,9),(rq,6),(ug,5)]
abbrev Oa:=[(ld,8),(kx,7),(lz,5),(lu,5),(rp,4)]
abbrev Ob:=[(jh,10)]
abbrev Oc:List (ℕ×ℕ):=[]
abbrev Od:=[(lj,7),(xo,8),(lc,5),(ss,5),(uh,6)]
abbrev Oe:List (ℕ×ℕ):=[]
abbrev Of:=[(jh,9),(km,9),(po,10),(ot,7),(il,8),(jx,9),(nt,5),(um,5),(su,6),(kp,7),(ur,7),(lc,5),(20805,5)]
abbrev Og:=[(jh,10)]
abbrev Oh:=[(yn,11)]
abbrev Oi:=[(fx,11)]
abbrev Oj:=[(jh,9),(ic,10),(fx,10),(ur,7),(kp,7),(km,8),(lv,8),(xo,8),(20805,5),(uj,5),(lz,5),(lc,5),(oo,5),(ub,6),(ip,6),(su,6),(jm,6),(uh,6)]
abbrev Ok:=[(zd,5),(74898,5),(ac4,8),(ze,8),(1690,5),(kl,7),(zv,7)]
abbrev Ol:=[(gy,11)]
abbrev Om:=[(lq,9),(jw,9),(iv,10),(kf,7),(lk,9),(pf,5)]
abbrev On:=[(kl,7),(ze,8),(kd,8),(ac4,8)]
abbrev Oo:=[(gy,11)]
abbrev Op:=[(ry,4)]
abbrev Oq:=[(pa,8),(jm,7),(kl,7),(mu,5),(se,7),(vi,5)]
abbrev Os:=[(63250341946,11)]
abbrev Ot:=[(sp,8),(jo,8),(sk,8),(vg,7)]
abbrev Ou:=[(iv,11)]
abbrev Ov:=dj
abbrev Ow:=dk
abbrev Ox:=dk
abbrev Oy:=[(11182122,8)]
abbrev Oz:=[(ix,7)]
abbrev Pa:=[(lq,9),(jw,9),(iv,10),(gy,10),(jj,7),(kv,7),(lh,7),(kf,7)]
abbrev Pb:List (ℕ×ℕ):=[]
abbrev Pc:=[(gq,10),(pn,10),(jy,9),(xu,9),(ii,7),(jz,7),(ip,6),(ja,6),(lu,5),(rp,4)]
abbrev Pd:=[(ru,5),(oj,7)]
abbrev Pe:=[(tc,9)]
abbrev Pf:=dk
abbrev Pg:=[(xu,9)]
abbrev Ph:=[(it,8)]
abbrev Pi:=[(iz,6),(iq,5),(it,7)]
abbrev Pj:=[(jz,8),(oy,9),(gj,10)]
abbrev Pk:=[(mi,7),(kd,8),(ii,8)]
abbrev Pl:=[(gq,11)]
abbrev Pm:=[(vn,5),(vo,5),(ir,8),(mt,8),(tc,9),(ro,9),(xm,9)]
abbrev Pn:=[(od,9),(oy,9),(pn,10),(gj,10),(kc,7),(ii,7),(jz,7),(it,7),(vn,5),(vo,5),(iz,6)]
abbrev Po:=[(wx,8),(ix,6),(jo,6),(kh,6)]
abbrev Pp:=[(kc,7),(pu,7),(ny,6),(jo,6),(lh,6)]
abbrev Pq:=[(ii,6),(ua,4),(oh,5)]
abbrev Pr:List (ℕ×ℕ):=[]
abbrev Ps:=[(zg,9),(s7,10),(xd,8),(wx,8),(rm,7),(vm,7)]
abbrev Pt:=[(kh,6),(pc,6),(jk,8),(oc,7)]
abbrev Pu:=[(od,9),(mw,9),(ji,9),(kh,6),(oc,7),(vh,7),(pc,6),(rm,7)]
abbrev Pv:=[(kf,6),(lh,6),(pe,4)]
abbrev Pw:=[(ll,10),(jd,10),(ik,10),(ww,11),(kg,11),(zg,9),(io,9),(jp,9),(ac2,7),(10117158,7),(jg,6),(ix,6),(kh,6),(vm,7),(oc,7),(vh,7),(pc,6)]
abbrev Px:=[(wf,13)]
abbrev Py:=[(fx,11)]
abbrev Pz:=[(kg,12)]
abbrev Qa:=[(kg,12)]
abbrev Qb:=[(iq,5)]
abbrev Qc:=[(63250104378,8),(iv,9),(mu,5),(iq,5),(aa8,5),(iz,6)]
abbrev Qd:=di
abbrev Qe:=[(ji,10)]
abbrev Qf:=dj
abbrev Qg:=[(jp,10)]
abbrev Qh:=di
abbrev Qi:=[(jk,9)]
abbrev Qj:=[(ji,10)]
abbrev Qk:=[(ir,6),(iq,5),(wy,8),(ix,7),(ml,5),(ln,8),(jk,8),(ja,6),(pp,8)]
abbrev Ql:=[(ir,8)]
abbrev Qm:=[(ir,7),(jd,9),(ji,9),(mu,5),(ii,6),(ja,6),(kh,6),(oc,7),(pk,4)]
abbrev Qn:=[(ro,9),(xm,9),(iw,11),(kr,11),(gn,11),(io,9),(vo,5),(ub,6)]
abbrev Qo:=[(tc,9)]
abbrev Qp:=[(iy,10)]
abbrev Qq:=[(vz,10),(iv,10)]
abbrev Qr:=[(li,7),(iz,6),(it,6),(lw,7)]
abbrev Qs:=[(ix,6),(pf,5),(oh,5),(pe,4)]
abbrev Qt:=[(li,7),(ra,4),(np,8),(aa1,7),(py,9)]
abbrev Qu:=[(jr,9),(kq,10),(iz,6),(se,7),(ra,4)]
abbrev Qv:=[(yd,8),(4527168,5),(ru,5)]
abbrev Qw:=[(jr,10)]
abbrev Qx:=[(jr,9),(vd,6),(kf,6),(wr,8)]
abbrev Qy:=[(ry,4),(s3,4),(s5,4),(ra,4),(pe,4)]
abbrev Qz:=[(iy,9),(jr,9),(kq,10),(vx,10),(oo,5),(aa1,7),(lr,7),(lw,7),(np,8),(s2,7),(ra,4),(ry,4),(s3,4)]
abbrev Ra:=[(jx,10)]
abbrev Rb:=[(mr,10)]
abbrev Rc:=[(io,10),(nx,10)]
abbrev Rd:=[(jd,10)]
abbrev Re:=[(ro,9)]
abbrev Rf:=[(iq,5),(kl,6),(jm,6),(rl,7),(kh,6),(sv,9),(yo,7),(ip,6),(jx,9),(ix,6),(jo,6),(jd,9),(42540468672,7),(7633633728,4),(pk,4)]
abbrev Rg:=[(mu,5),(lc,5),(jg,6),(kl,6),(jm,6),(np,8)]
abbrev Rh:=[(od,9),(kr,11),(58888252854,11),(rj,12),(gl,12),(s7,10),(po,9),(jx,9),(mw,9),(iw,10),(lc,5),(oo,5),(iq,5),(lj,6),(jm,6),(ip,6),(jg,6),(pc,6),(kh,6),(ja,6),(7633662400,7),(yo,7),(ms,7),(rm,7),(ow,7),(vh,7),(oc,7),(117469639,7)]
abbrev Ri:=[(kr,11)]
abbrev Rj:=dh
abbrev Rk:=[(nz,11)]
abbrev Rl:=[(ob,10)]
abbrev Rm:=[(mo,10)]
abbrev Rn:=[(lh,7),(it,6),(lr,7),(s5,4),(kf,7)]
abbrev Ro:=[(iy,10)]
abbrev Rp:=[(wd,11)]
abbrev Rq:=[(nz,11)]
abbrev Rr:=[(62159818752,9)]
abbrev Rs:=[(we,10)]
abbrev Rt:=[(mi,6),(lh,7),(kf,7),(lr,7),(ob,9),(rn,9)]
abbrev Ru:=[(rn,10),(ke,10)]
abbrev Rv:=[(mo,10)]
abbrev Rw:=[(kr,11)]
abbrev Rx:=[(io,10)]
abbrev Ry:=[(mw,10)]
abbrev Rz:=dh
abbrev Sa:=dh
abbrev Sb:=[(kf,6),(it,6),(s6,5),(pc,6),(kh,6),(kc,6),(sy,6),(ip,6),(mt,6),(lv,8),(lh,6),(jg,6),(pg,6),(iy,9),(jo,6),(pu,6),(nj,8),(pm,6),(pl,8),(ll,9)]
abbrev Sc:=[(mr,10)]
abbrev Sd:=[(xn,9)]
abbrev Se:=[(ni,10)]
abbrev Sf:=[(41886154791,9)]
abbrev Sg:=[(iy,9),(tu,7),(kv,6),(jj,6)]
abbrev Sh:=[(ix,6),(uo,6),(sn,6),(sg,5),(jd,9),(rq,6),(sp,6),(ni,9),(pm,6),(sk,6),(ph,9),(59992965175,10)]
abbrev Si:=[(py,9),(tu,7),(7190208,7)]
abbrev Sj:=[(kv,6),(iv,9),(tu,7),(np,8),(7190208,7),(jv,9),(lp,9),(kq,10)]
abbrev Sk:=[(og,9)]
abbrev Sl:=[(46182346752,9)]
abbrev Sm:=[(lp,10)]
abbrev Sn:=[(wq,11)]
abbrev So:=[(kv,6),(jj,6),(lh,6),(ru,5),(8788032,5),(pb,6),(jv,9),(sh,6),(lp,9),(iy,9),(py,9)]
abbrev Sp:=[(45771,6),(aa7,7)]
abbrev Sq:=[(jm,7),(su,6)]
abbrev Sr:=[(jm,6),(lc,5)]
abbrev Ss:=[(il,8)]
abbrev Su:=[(su,7)]
abbrev Sv:=[(li,7)]
abbrev Sw:=[(45771,6),(jm,6),(su,6),(li,7)]
abbrev Sx:=[(xk,7),(iz,7)]
abbrev Sy:=[(lz,5),(oo,5)]
abbrev Sz:=[(xl,8)]
abbrev Ta:=[(jw,8)]
abbrev Tb:=[(pt,8)]
abbrev Tc:=[(iz,6),(it,6),(oh,5)]
abbrev Td:=[(6123543,9),(nl,9),(fz,12),(gl,12),(rj,12),(7454748,7),(nj,8),(ac3,9),(pm,6),(kv,6),(lh,6),(rq,6),(jj,6),(ny,6),(iy,9),(ng,9),(ru,5),(pg,6),(gc,12),(xp,6)]
abbrev Te:=di
abbrev Tf:=[(nl,9)]
abbrev Tg:=[(my,10),(nv,11)]
abbrev Th:=[(my,10),(gq,10)]
abbrev Ti:=[(7987230,9),(gq,10)]
abbrev Tj:=[(lq,9),(jw,9)]
abbrev Tk:=[(ji,10),(jp,10)]
abbrev Tl:=[(nl,9)]
abbrev Tm:=[(oy,9)]
abbrev Tn:=[(gq,10)]
abbrev To:=[(my,10)]
abbrev Tp:=[(wo,11)]
abbrev Tq:=[(jp,10)]
abbrev Tr:=[(gq,10)]
abbrev Ts:=[(jd,9),(ny,6),(40812150822,6),(pf,5),(wp,8),(pp,8),(sy,6),(pu,6),(jj,6),(kf,6),(kc,6),(jo,6),(ix,6),(ir,6),(ii,6),(lh,6),(iz,6),(oh,5),(jk,8)]
abbrev Tt:=[(xi,10),(ph,10),(io,10),(vv,12),(zf,12),(mr,10),(jx,10)]
abbrev Tu:=[(it,7),(iz,7),(li,8),(28991141568,8),(104000,5)]
abbrev Tv:=[(mo,10),(oa,10),(nj,8),(oj,7),(ke,10),(jv,10),(lp,10),(ot,6)]
abbrev Tw:=[(gk,13)]
abbrev Tx:=[(lq,9),(jw,9),(27917395610,9)]
abbrev Ty:=[(jj,6),(iz,6),(iq,5),(ml,5),(ln,8),(lq,8)]
abbrev Tz:=[(gy,10)]
abbrev Ua:=[(ln,8),(lz,5)]
abbrev Ub:=[(869216307,10)]
abbrev Uc:=[(iw,11),(ks,11)]
abbrev Ud:=[(iw,11)]
abbrev Ue:=[(sw,12)]
abbrev Uf:=[(vj,7)]
abbrev Ug:=[(lr,8),(vm,7),(vj,7),(wu,9)]
abbrev Uh:=[(rk,10)]
abbrev Ui:=[(nd,11)]
abbrev Uj:=[(mr,10),(gm,11)]
abbrev Uk:=[(sw,12)]
abbrev Ul:=[(ng,10),(gj,10)]
abbrev Um:=[(gc,12)]
abbrev Un:=[(gc,12)]
abbrev Uo:=[(gm,11)]
abbrev Up:=[(gy,10)]
abbrev Uq:=[(lp,10)]
abbrev Ur:=[(py,9),(ac3,9),(gj,9),(iy,9),(rk,9),(kl,6),(uo,6),(kf,6),(it,6),(jg,6),(kv,6),(sn,6),(pg,6),(jj,6),(wt,8),(td,8),(wc,8),(s4,5),(ti,5),(s6,5)]
abbrev Us:=[(tf,6),(45097331328,6),(vd,6),(it,6),(jm,6),(su,6),(gj,9),(ie,9),(wz,6),(s8,8),(sv,9),(wp,8),(vv,12),(kp,6),(ip,6),(lv,8),(km,8),(gh,11),(162279,8),(ix,6),(lh,6),(sn,6),(jg,6),(pb,6),(ng,9),(ac3,9),(pg,6),(sh,6),(iy,9),(py,9),(gi,13),(xp,6),(jd,9),(gk,12),(sp,6),(so,8),(ni,9),(nh,10),(pl,8),(ac1,8),(ph,9),(s7,10),(jl,9),(gz,12),(fz,12),(zf,12),(re,5),(s4,5),(pf,5),(s6,5),(ug,5),(oh,5),(sy,6),(ti,5),(wr,8),(td,8),(wt,8),(lk,8),(pe,4),(pk,4),(ry,4)]
lemma b4:(((((((((((V (X 0x717611490) jg jg dr du)&&(V (X 0x69851238c) ny jg dr dr))&&((V (X 0x49151058e5cc605702740) ac2 jg dw du)&&(V (X 0x5523cc0c0) pu ac2 dw dw)))&&((V (X tk) jj pu dr dw)&&(V (X 0x7d785154d) jj jj dt dr)))&&((V (X 0x8e25d6450) kv jj dt dt)&&(V (X 0x7166d5653) iz kv dt dt)))&&(((((V (X 0x89f40d6446c3701) xk iz dt dt)&&(V (X 0x85088f7ce80d103081) mi xk dq dt))&&((V (X 0x89c85b81a) kc mi dq dq)&&(V (X 0x6906c43c2) kc kc dm dq)))&&((V (X 0x6d94043433823c1) ir kc dm dm)&&(V (X px) ja ir dr dm)))&&((V (X 0x8605543ce) 40812306432 jj dr dr)&&(V (X ab8) io jp dp dr))))&&(((((V (X 0x6995138cb88a807786081) mr io dp dp)&&(V (X 0x75258b7064c51c4640) mr mr dn dp))&&((V (X 0x699513207081) nx mr dy dn)&&(V (X zk) io nx dy dy)))&&((V (X 0x8d64d164d60d2ca5ca88a7474874077c6706205804381680) oa mr dr dn)&&(V (X 0x7dc8108503ce68d6cd8ca248448747) vz oa dt dr)))&&((V (X zm) oa vz dy dt)&&(V (X tq) jp oa dy dy))))&&(((((V (X 0x8cb808786) rg xe ds dx)&&(V (X tr) ot rg ds ds))&&((V (X 0x40d38c1c4182281200) ur ot dp ds)&&(V (X 0x5cb58a508) ny nn a3 a3)))&&((V (X 0x69851238c) jg ny a3 a3)&&(V (X 0x6584d2445404301) ix jg a3 a3)))&&((V (X 0x5cf4cd58c749647706143100) 45771 ix a3 a3)&&(V (X 0x40d38c1c4243843182881800) mi 45771 a3 a3))))&&((((((((V (X 0x89c85b81a) kc mi a3 a3)&&(V (X sd) mt kc a3 a3))&&((V (X 0x658404382301340) ir mt a3 a3)&&(V (X 0x716653) iq ml dq dq)))&&((V (X 0x70e88c6487c6404281) ss iq dr dq)&&(V (X 0x38a408306) ss ss ds dr)))&&((V (X 0x38a3ca248408306) 104000 ss dr ds)&&(V (X 0x40d38c243182281) 57358 104000 dr dr)))&&(((((V (X 0x3cc0c0) ut 57358 dr dr)&&(V (X 0x382301340) ut ut dp dr))&&((V (X 0x40d38c6441c4182701281680) su ir dp dm)&&(V (X 0x5105cf58e6c5684743702) jo kc dp dm)))&&((V (X 0x758797896814140) ip jo dp dp)&&(V (X 0x69988a807786081) jm ip dp dp)))&&((V (X 0x6d14d155070f5cf74d) 11182080 zw dt dq)&&(V (X 0x7176557533454443c1) vi 11182080 dn dt))))&&(((((V (X 0x74d405701) mu vi dm dn)&&(V (X 0x61064d70c100) sx mu dr dm))&&((V (X 0x40d644701600) rb sx dr dr)&&(V (X 0x61070c100) rb rb dm dr)))&&((V (X 0x40d644701600) sx rb dp dm)&&(V (X 0x8dc81a450144) 335626260 ta dm dx)))&&((V (X 0x45070b688144) 149796 335626260 ds dm)&&(V (X 0x38a2ca448408685702) aa9 149796 dr ds))))&&(((((V (X 0x404382) ab0 aa9 dp dr)&&(V (X 0x60d687386282701400) ic ic dq dp))&&((V (X tn) gq ic dq dq)&&(ex.all (fun a=>dq.contains a))))&&((eb.all (fun a=>dm.contains a))&&(V (X sd) pa kd eb eb)))&&((V (X 0x61064d70c100) pa pa eg eb)&&(V (X 0x88a8087c6404382301) lu ss dp dr)))))&&((((((((V (X 0x89e100) ui lu dp dp)&&(V (X 0x7ce782301) uj ui du dp))&&((V (X 0x7ce80d78c081) lz uj du du)&&(ed.all (fun a=>du.contains a))))&&((V (X 0x3ce40d7ca848786683701600) lj nm ei ed)&&(V (X 0x808786) 20805 uj du du)))&&((V (X 0x38a408306702600) lc 20805 du du)&&(ei.all (fun a=>ds.contains a))))&&(((((ei.all (fun a=>du.contains a))&&(V (X ts) km km ev ei))&&((V (X ts) lj ot dr ds)&&(V (X 0x5d65544503ce2ca248) uk pb a3 a3)))&&((V (X 0x5d64502ca) tz uk a3 a3)&&(V (X 0x71669465288a8087c6404382301) ii tz a3 a3)))&&((V (X px) kx ii a3 a3)&&(V (X 0x699513081) jo ix a3 a3))))&&(((((V (X 0x8d7896814) kh jo a3 a3)&&(V (X 0x8df759345404382) ja kh a3 a3))&&((V (X 0x70a688647) tg jk a3 a3)&&(V (X 0x8e24502ca144) s8 tg a3 a3)))&&((V (X 0x7cc4478c6205381800) 162279 s8 a3 a3)&&(V (X tr) 95703 162279 a3 a3)))&&((dr.all (fun a=>a==fj||ev.contains a))&&([fj,fl].all (fun r=>(fj::[fl]).contains r)))))&&(((((dr.all (fun a=>a==fl||eg.contains a))&&([fl].all (fun r=>(fl::[]).contains r)))&&((V (X tn) gq ic dp dr)&&(V (X 0x85a70f88e3446437c2) gq gq dn dp)))&&((ek.all (fun a=>dn.contains a))&&(ej.all (fun a=>dp.contains a))))&&((V (X 0x6935ce74d405582701) ix ir dn dm)&&(V (X 0x5cb58a4c7) kl ix dn dn)))))&&((((((((V (X 0x7582c6140) jm kl dn dn)&&(dn.all (fun a=>a==fq||eb.contains a)))&&(([63,gg,fq].all (fun r=>(fq::[63,gg]).contains r))&&(dn.all (fun a=>a==gg||eg.contains a))))&&(([63,gg].all (fun r=>(gg::[63]).contains r))&&(dn.all (fun a=>a==63||ej.contains a))))&&(([63].all (fun r=>(63::[]).contains r))&&(V (X uz) jw il dt dn)))&&(((((et.all (fun a=>dt.contains a))&&(eh.all (fun a=>ds.contains a)))&&((V (X 0x88a8087c6404382301340) kx ot fd eh)&&(V (X 0x7176d5694450144) pu kc a3 a3)))&&((V (X 0x54d48d3cc5073861444032825c1581440) yi nl ds dy)&&(V (X 0x716653612) il yi ds ds)))&&((V (X uz) jw il dx ds)&&(V (X 0x8048827c1) lu lu dx dp))))&&(((((V (X 0x48d2485473863c6282581400) pb ur dq dp)&&(V (X 0x5d64502ca) sh pb dw dq))&&((V (X 0x69581270f88c6497c64445c22c1) ii sh dp dw)&&(V (X px) kx ii dx dp)))&&((dx.all (fun a=>a==fp||fd.contains a))&&([fl,fp,fm,fh].all (fun r=>(fp::[fl,fm,fh]).contains r))))&&((dx.all (fun a=>a==fm||et.contains a))&&([fl,fm,fh].all (fun r=>(fm::[fl,fh]).contains r)))))&&(((((dx.all (fun a=>a==fl||ek.contains a))&&([fl,fh].all (fun r=>(fl::[fh]).contains r)))&&((dx.all (fun a=>a==fh||ex.contains a))&&([fh].all (fun r=>(fh::[]).contains r))))&&((V (X 0x6586d888a8088477c64043823c13013400c0) ic gq ds dx)&&(V (X 0x65360d48d687507386282701581400) 6125015 ic dy ds)))&&((V (X 0x7166d5612) 419534400 pb dq dq)&&(V (X 0x88a849786) it 419534400 dq dq)))))=AC:=by decide +kernel
abbrev q38:=G b4
abbrev q3b:=E b4
abbrev q3h:=F b4
abbrev mJ:=J b4
abbrev mL:=N (J (F q38))
abbrev mN:=N (G (E q38))
abbrev mO:=E q3h
abbrev mP:=J (F q3b)
abbrev mV:=J q3b
abbrev mY:=O (E (J q38))
abbrev nF:=E q3b
abbrev nS:=E q38
abbrev nZ:=N (G mO)
abbrev oG:=O (F mO)
abbrev pE:=J q3h
abbrev pF:=F q3h
abbrev pG:=G q3h
abbrev pH:=G q38
abbrev pI:=G q3b
abbrev pM:=O (F nF)
abbrev qC:=J q38
abbrev qD:=F q38
abbrev qG:=J mJ
abbrev qH:=F mJ
abbrev qI:=G mJ
abbrev qJ:=E mJ
abbrev rS:=F q3b
abbrev rT:=O (J nS)
abbrev sK:=N mP
abbrev sO:=O (G mV)
abbrev sP:=O (G nS)
abbrev sQ:=O (F mV)
abbrev sR:=O (J mV)
abbrev sS:=O mP
lemma b3:(((((((((((V (X 0x8606da3ce) jz it dq dq)&&(V (X 0x48d507386282581400) so 95703 a3 a3))&&((V (X 0x716694612) km so a3 a3)&&(V (X rz) lv km a3 a3)))&&((V (X 0x6586d869888a8098477c64043433c2301) li oe dr dp)&&(V (X 0x7ca30a8476077866c36433434033c1701240) pt li dn dr)))&&((V (X 0x89f40d6446c3701600) xl pt dq dn)&&(V (X sd) aa8 rb dm dm)))&&(((((V (X 0x6906c43c2) vn aa8 dq dm)&&(V (X 0x6d18cf60d7cc845804404684743882382702781640) ji pn dy dq))&&((V (X 0x6588cb88a8087c6445404382301340) F1 ji dy dy)&&(V (X zk) mw F1 dy dy)))&&((V (X 0x7ce80d78c207081) kp ur dp dp)&&(V (X 0x78e8483c61c37c2340) oq jh dn dp)))&&((V (X 0x69838c8437827c1800) 15267323918 pt dn dn)&&(V (X 0x6156946533cc0c0) vt uq a3 a3))))&&(((((V (X 0x51255238c3cc8037827c1) ug uq a3 a3)&&(V (X 0x694653612) re ug a3 a3))&&((V (X 0x7de658382301340) uf re a3 a3)&&(V (X 0x75b6998518cf7ce80d78c143081) 42530402343 xz dy dn)))&&((V (X 0x88a849786) oj pb dq dq)&&(V (X 0x85258f88c) oj oj dr dq)))&&((V (X 0x89f40d543581480) nm oj dr dr)&&(V (X 0x38c8437827c1800) 15032442894 nm dr dr))))&&(((((V (X ab7) jy oq dx dr)&&(V (X tm) jh jy du dx))&&((V (X 0x699758797896813081140) ip ix dy dn)&&(V (X ab7) jy oq dy dn)))&&((ek.all (fun a=>dx.contains a))&&(V (X 0x8e27176d5653450144) lq jw dt dt)))&&((V (X tk) nl lq dv dt)&&(V (X 0x7176d5694653450144) oy nl dm dv))))&&((((((((V (X sd) od oy dm dm)&&(V (X 0x65570f38a5076031823015814c0340400100) 7987230 il dq dp))&&((V (X 0x5d6450144) nl 7987230 dw dq)&&(V (X 0x5523cc0c0) zg nl dw dw)))&&((V (X 0x7176946536d24503cc1440c0) oy zg dq dw)&&(V (X sd) od oy dq dq)))&&((V (X 0x3862c2440) rg rg dy ds)&&(V (X 0x44d38c1c51822c1200) ur rg du dy)))&&(((((V (X 0x7ce80d78c207081) kp ur du du)&&(V (X 0x89e688647706100) ii kp dq du))&&((el.all (fun a=>dq.contains a))&&(V (X 0x89f4c4581) ml ml dn dq)))&&((V (X 0x89e4c7586100) nt ml dn dn)&&(V (X 0x347306) lz nt dn dn)))&&((ej.all (fun a=>dn.contains a))&&(dp.all (fun a=>a==fl||ej.contains a)))))&&(((((dp.all (fun a=>a==fh||el.contains a))&&(V (X 0x7de658404382301340) fx fx dr dp))&&((eg.all (fun a=>dr.contains a))&&(V (X 0x89e286100) xy nt dn dn)))&&((V (X 0x70a647) iq xy dn dn)&&([63,gg,fq,fr].all (fun r=>(63::[gg,fq,fr]).contains r))))&&(([gg,fq,fr].all (fun r=>(gg::[fq,fr]).contains r))&&([fq,fr].all (fun r=>(fq::[fr]).contains r)))))&&(((((dn.all (fun a=>a==fr||ek.contains a))&&([fr].all (fun r=>(fr::[]).contains r)))&&((V (X 0x7de658404382301340) fx fx du dn)&&(V (X 0x8e2144) xt s9 a3 a3)))&&((V (X 0x8045048825827814c0) 5767190 xt a3 a3)&&(V (X 0x716694653) ua 5767190 a3 a3)))&&((V (X px) rp ua a3 a3)&&(V (X 0x7de658404382301) jz ii a3 a3)))))&&((((((((V (X rz) lj jz a3 a3)&&(V (X ts) ot lj a3 a3))&&((V (X rz) xr ot a3 a3)&&(V (X 0x8de758140) ip kh a3 a3)))&&((a3.all (fun a=>a==fl||dn.contains a))&&([63,gg,fq,fr,fj,fl,fp,fh].all (fun r=>(fl::[63,gg,fq,fr,fj,fp,fh]).contains r))))&&((a3.all (fun a=>a==fr||dx.contains a))&&([63,gg,fq,fr,fj,fp,fh].all (fun r=>(fr::[63,gg,fq,fj,fp,fh]).contains r))))&&(((((a3.all (fun a=>a==fq||dm.contains a))&&([63,gg,fq,fj,fp,fh].all (fun r=>(fq::[63,gg,fj,fp,fh]).contains r)))&&((a3.all (fun a=>a==gg||dr.contains a))&&([63,gg,fj,fp,fh].all (fun r=>(gg::[63,fj,fp,fh]).contains r))))&&((a3.all (fun a=>a==63||dp.contains a))&&([63,fj,fp,fh].all (fun r=>(63::[fj,fp,fh]).contains r))))&&((a3.all (fun a=>a==fh||dq.contains a))&&([fj,fp,fh].all (fun r=>(fh::[fj,fp]).contains r)))))&&(((((a3.all (fun a=>a==fj||du.contains a))&&([fj,fp].all (fun r=>(fj::[fp]).contains r)))&&((a3.all (fun a=>a==fp||dy.contains a))&&([fp].all (fun r=>(fp::[]).contains r))))&&((V (X tm) ol ol dy dp)&&(a3.all (fun a=>a==4032||ds.contains a))))&&(([4032,fj,fl,fp,fh].all (fun r=>(4032::[fj,fl,fp,fh]).contains r))&&([fj,fl,fp,fh].all (fun r=>(fh::[fj,fl,fp]).contains r)))))&&((((([fj,fl,fp].all (fun r=>(fp::[fj,fl]).contains r))&&([fj,fl].all (fun r=>(fl::[fj]).contains r)))&&(([fj].all (fun r=>(fj::[]).contains r))&&(V (X 0x8e27176946536124502ca144) 41886317031 gh a3 a3)))&&((V (X 0x69838c5cb58a488) nn jg dy du)&&(V (X 0x445404382) vg nn dy dy)))&&((V (X 0x716694612) nj lv a3 a3)&&(V (X 0x5543ce248) tz pb dq dq)))))&&((((((((V (X 0x5cb58a4c7) ln mx dn dn)&&(V (X zp) sf ln du dn))&&(([fj,fh].all (fun r=>(fj::[fh]).contains r))&&(V (X 0x6da5543ce248) py jl a3 a3)))&&((V (X 0x8cb88a849786) iy py a3 a3)&&(V (X rh) ll iy a3 a3)))&&((V (X 0x7de6584d2445404382301) jd ll a3 a3)&&(g5 gu 13 14 ey)))&&(((((ey.all (fun a=>dy.contains a))&&(V (X 0x45070b647144) zd mu ds dm))&&((V (X 0x61164d2c6140) um zd ds ds)&&(V (X 0x6586981827811c0800) yp um dp ds)))&&((g5 gh 11 14 er)&&(er.all (fun a=>dp.contains a))))&&((g5 gu 13 14 (B 3835))&&((B 3835).all (fun a=>dy.contains a)))))&&(((((g5 gu 13 14 fc)&&(fc.all (fun a=>dy.contains a)))&&((V (X rz) lv km ed ei)&&(V (X 0x69988a807786081) jm ip a3 a3)))&&((V (X 0x716653612) uo jm a3 a3)&&(V (X 0x5d62ca144) sn uo a3 a3)))&&((V (X 0x513207081) sk sn a3 a3)&&(V (X 0x5d62ca144) sp sk a3 a3))))&&(((((V (X rz) rq sp a3 a3)&&(V (X 0x8e25d6144) pm rq a3 a3))&&((V (X 0x7176946124508ca808786144) pl km ed ei)&&(V (X 0x7de6585cb58a487445404301) wm mx ed ek)))&&((V (X zk) zz kr ei ed)&&(V (X 0x4d25528cb8477c64453c13013400c0) ul lq dn dt)))&&((V (X 0x6d5653612) yd lw ec ef)&&(V (X 0x85865570f4cd40d30a7ca7494874477862c6) se yd ee ec)))))=AC:=by decide +kernel
abbrev q36:=G b3
abbrev q3f:=F b3
abbrev mA:=E b3
abbrev mD:=J b3
abbrev mK:=F q36
abbrev mQ:=G q36
abbrev mT:=J q36
abbrev mW:=E q36
abbrev mZ:=F q3f
abbrev nH:=E q3f
abbrev nR:=N (E mK)
abbrev nV:=G q3f
abbrev oA:=N (J mQ)
abbrev oH:=E mD
abbrev oJ:=N (G mT)
abbrev oK:=G mA
abbrev pJ:=J q3f
abbrev pN:=N (G mK)
abbrev pO:=N (E mT)
abbrev pP:=F mA
abbrev qL:=J mD
abbrev qN:=F mD
abbrev qO:=G mD
abbrev qQ:=J mA
abbrev qR:=E mA
abbrev rU:=N (F mZ)
abbrev rV:=J nH
abbrev rW:=N (G oH)
abbrev rX:=N (F mQ)
abbrev rY:=N (F mK)
abbrev rZ:=N (J mK)
abbrev sA:=N (F mW)
abbrev sF:=O (J oK)
abbrev sL:=J mW
abbrev sU:=E mZ
abbrev sV:=N (J nV)
abbrev sW:=O (G mQ)
lemma c0:(((((((((((V (X 0x7cf5cf4cd54d84d44d38b809507483182301) 11451072 th ee ey)&&(V (X 0x85b6557cf70f4cd40d38a809507603182301) li th ee ey))&&((V (X 0x65169070e74d1c52042822c1) zy ve ds dp)&&(V (X 0x69838c5cb58a4884c7) tu zy dv ds)))&&((V (X 0x6d83cc5cb58a4894c7) zv tu ds dv)&&(V (X 0x8df7595435c1480) s5 yc a3 a3)))&&((V (X 0x6d95538cb847786) ra s5 a3 a3)&&(ee.all (fun a=>ds.contains a))))&&(((((V (X 0x6da5543ce248) 937393600 kq ee ee)&&(ee.all (fun a=>dn.contains a)))&&((V (X 0x4502ca) 153920 ss ds ds)&&(V (X 0x758797814140) sg yp dp dp)))&&((V (X 0x75a5055c2) sg sg dv dp)&&(V (X 0x5cb508445382) vl sg ds dv)))&&((eh.all (fun a=>dy.contains a))&&(V (X tr) rg ot eh eh))))&&(((((V (X 0x5cb58a4c7) kl ix a3 a3)&&(V (X 0x445382) aa3 vl ds ds))&&((V (X 0x2474043433823c1) 91542 116508 en en)&&(V (X tr) 158118 91542 eu en)))&&((V (X 0x89e75164d70c5cb4c7586100) ln xh dx dx)&&(V (X zp) sf ln ds dx)))&&((V (X 0x70a647) 74898 mu ds dm)&&(V (X 0x5d64502ca144) ul yi ds ds))))&&(((((V (X 0x65360d48d6873862c25c1440) 9320640 vt a3 a3)&&(V (X 0x7176536124502ca) 318846144 9320640 a3 a3))&&((V (X 0x30b7ca3494078478c6605643701) s4 318846144 a3 a3)&&(V (X 0x8de2c6140) ti s4 a3 a3)))&&((V (X 0x89e5494c7586100) te ti a3 a3)&&(V (X 0x8e25d6144) pf te a3 a3)))&&((V (X 0x7166d5653) oh te a3 a3)&&(V (X tp) np lk ds dx))))&&((((((((V (X 0x5543ce248) uk sh dw dw)&&(eu.all (fun a=>ds.contains a)))&&((eu.all (fun a=>dw.contains a))&&(V (X rz) ub ip a3 a3)))&&((en.all (fun a=>dq.contains a))&&(en.all (fun a=>ds.contains a))))&&((V (X 0x3ca409347306103) su 45771 a3 a3)&&(V (X 0x650684381) ir ir dq dm)))&&(((((el.all (fun a=>dp.contains a))&&(V (X 0x3cc70a6096880c0) mt 116508 ea en))&&((V (X 0x51058e5cc605684702740) jo mt er ea)&&(V (X 0x4d2445382301340) 10117158 ac2 dw dw)))&&((fb.all (fun a=>dp.contains a))&&(fb.all (fun a=>dw.contains a))))&&((V (X 0x65170e74d1c54c52045822c15c1) ix 158118 ej eu)&&(V (X 0x699513081) ix jo dp dp))))&&((((([fl,fp,fh,fk].all (fun r=>(fl::[fp,fh,fk]).contains r))&&(dp.all (fun a=>a==fk||fb.contains a)))&&(([fp,fh,fk].all (fun r=>(fk::[fp,fh]).contains r))&&(dp.all (fun a=>a==fp||er.contains a))))&&(([fp,fh].all (fun r=>(fp::[fh]).contains r))&&(V (X uy) ke ik dr dp)))&&((V (X 0x85a70f88e4447438c2) ke ke dq dr)&&(V (X 0x7178d78968505106854456c56458044c43430813813c1) ik ke dv dq))))&&(((((V (X tq) zx ik ds dv)&&(V (X 0x5d64502ca144) ac1 so a3 a3))&&((V (X 0x7176946536124502ca144) 10385895 ic ds ds)&&(ds.all (fun a=>a==fh||en.contains a))))&&(([fj,fl,fp,fh,fk].all (fun r=>(fh::[fj,fl,fp,fk]).contains r))&&(ds.all (fun a=>a==fk||eu.contains a))))&&(([fj,fl,fp,fk].all (fun r=>(fk::[fj,fl,fp]).contains r))&&(ds.all (fun a=>a==fp||eh.contains a))))))&&((((((((ds.all (fun a=>a==fl||ee.contains a))&&(ds.all (fun a=>a==fj||ei.contains a)))&&((g5 gz 12 14 eh)&&(g5 gu 13 14 fd)))&&((fd.all (fun a=>dy.contains a))&&(g5 gu 13 14 dy)))&&((V (X 0x716613652404301340) 5058579 pa ec eb)&&(V (X 0x51238c7827c1800) rf rf ec ey)))&&(((((eb.all (fun a=>dn.contains a))&&(V (X 0x716694653) pp jk ep eb))&&((V (X 0x7de4d2404382301340) nj pp ec ep)&&(g5 nh 10 14 ec)))&&((g5 gh 11 14 fg)&&(fg.all (fun a=>dp.contains a))))&&((V (X 0x38c7827c1800) ld ld ek ej)&&(V (X tm) jh jy ev ek))))&&(((((V (X 0x7968964d064d7cc70c5ca7478c6205804381) xo ln du dx)&&(V (X tq) sv jd a3 a3))&&((V (X 0x8de7166946537522c6140) ni sv a3 a3)&&(V (X ri) jx ni a3 a3)))&&((V (X 0x4088861c40813813017817c1800340) jh jy ed ek)&&(V (X ri) fx nh ef ec)))&&((V (X 0x60d687386282701400) ic ic du dr)&&(V (X 0x88a786) oo lc du du))))&&(((((du.all (fun a=>a==fq||ef.contains a))&&([63,4032,gg,fq,fr].all (fun r=>(fq::[63,4032,gg,fr]).contains r)))&&((du.all (fun a=>a==63||fg.contains a))&&([63,4032,gg,fr].all (fun r=>(63::[4032,gg,fr]).contains r))))&&((du.all (fun a=>a==fr||ed.contains a))&&([4032,gg,fr].all (fun r=>(fr::[4032,gg]).contains r))))&&((du.all (fun a=>a==4032||ei.contains a))&&([4032,gg].all (fun r=>(4032::[gg]).contains r))))))&&((((((((du.all (fun a=>a==gg||ev.contains a))&&([gg].all (fun r=>(gg::[]).contains r)))&&((g5 gh 11 14 ev)&&(ev.all (fun a=>du.contains a))))&&((g5 fx 10 14 ef)&&(g5 zz 11 14 ei)))&&((g5 jh 9 14 ed)&&(g5 gh 11 14 du)))&&(((((V (X 0x70a6c9647) ze kd ee eb)&&(V (X tr) ac4 ze ee ee))&&((V (X 0x70a749647143) 1690 vi dn dn)&&(V (X 0x6d95cb58a4c95474454043433c1) gy mq ew ee)))&&((g5 gy 10 14 ew)&&(V (X rh) iv jp dt dy)))&&((V (X 0x8df75944d) kf iz dt dt)&&(et.all (fun a=>dx.contains a)))))&&(((((V (X 0x3ca70a4096c9347647103) ze kd eg eb)&&(V (X 0x6106d064d3cc70c0c0100) kd pa eg eb))&&((V (X 0x61170f30b409347647103140) ac4 pa eg eb)&&(eg.all (fun a=>dn.contains a))))&&((V (X 0x6d92474454043433c1) mq mq em eg)&&(V (X zq) gy mq em em)))&&((V (X 0x6986585124d28cb8077c6) pk ra a3 a3)&&(V (X 0x8606da554) pe pk a3 a3))))&&(((((V (X 0x5cb5494c7) s3 pe a3 a3)&&(V (X 0x8de7582c6) ry s3 a3 a3))&&((V (X 0x7dc85078a4496073476c77473063c62c6) se lw dn dm)&&(V (X 0x6d86588cb88a8477c64454043013c10c0340) 63250341946 F2 es eb)))&&((V (X 0x51058e48d2042821811c0) sp 91542 er en)&&(V (X 0x5115ce48d2052c21811c0) sk 158118 er eu)))&&((er.all (fun a=>dy.contains a))&&(V (X 0x6da6585544d28cb88a8487c64454043c2340) iv nx fe er)))))=AC:=by decide +kernel
abbrev q39:=O (J (J (F c0)))
abbrev lW:=J c0
abbrev lX:=G c0
abbrev lZ:=F c0
abbrev mI:=E c0
abbrev mS:=N (J (F lX))
abbrev nJ:=O (J (F lW))
abbrev oL:=J lW
abbrev oM:=E lZ
abbrev pQ:=F lW
abbrev pR:=J lZ
abbrev pS:=F lZ
abbrev pU:=G lZ
abbrev pV:=G mI
abbrev qT:=G lW
abbrev qV:=E lW
abbrev qW:=J lX
abbrev qX:=F lX
abbrev qZ:=G lX
abbrev rA:=J mI
abbrev rB:=E lX
abbrev rC:=F mI
abbrev rD:=E mI
abbrev sB:=O (E oL)
abbrev sX:=N (E pQ)
abbrev sY:=O (G pR)
abbrev sZ:=N (G oM)
lemma b5:(((((((((((V (X 0x6c43446434037013c1) kd kd em eb)&&(V (X 0x40d6446c3701) kd kd el eb))&&((V (X 0x40d44d6454c46c35437015c1) 11182122 kd fb eb)&&([fl,fm,fh,fk].all (fun r=>(fk::[fl,fm,fh]).contains r))))&&(([fl,fm,fh].all (fun r=>(fh::[fl,fm]).contains r))&&(dp.all (fun a=>a==fm||em.contains a))))&&(([fl,fm].all (fun r=>(fm::[fl]).contains r))&&(V (X 0x7176d15506454c4343) gy gy dn dp)))&&(((((V (X 0x6d95534454043433c1) gy gy dt dn)&&(V (X 0x6d85523cc) lh jg dt du))&&((dt.all (fun a=>a==gg||fe.contains a))&&([63,gg,ft,fq,fr].all (fun r=>(gg::[63,ft,fq,fr]).contains r))))&&((dt.all (fun a=>a==fq||es.contains a))&&([63,ft,fq,fr].all (fun r=>(fq::[63,ft,fr]).contains r))))&&((dt.all (fun a=>a==63||em.contains a))&&([63,ft,fr].all (fun r=>(63::[ft,fr]).contains r)))))&&(((((dt.all (fun a=>a==fr||et.contains a))&&([ft,fr].all (fun r=>(fr::[ft]).contains r)))&&((dt.all (fun a=>a==ft||ew.contains a))&&([ft].all (fun r=>(ft::[]).contains r))))&&((g5 gm 11 14 em)&&(em.all (fun a=>dt.contains a))))&&((g5 gm 11 14 fe)&&(fe.all (fun a=>dt.contains a)))))&&(((((g5 gm 11 14 es)&&(es.all (fun a=>dt.contains a)))&&((V (X zq) vy gm dt dt)&&(g5 vy 11 14 (B 3581))))&&(((B 3581).all (fun a=>dt.contains a))&&(g5 gm 11 14 et)))&&((g5 vy 11 14 dt)&&(V (X 0x8e2717653612450144) xu xf ex ff))))&&((((((((ex.all (fun a=>dx.contains a))&&(V (X 0x88a38a808408786306684702600) jz ot ez eh))&&((V (X 0x89e647706100) iq nt dm ds)&&(V (X 0x65888a7c6404301) lc iq dm dm)))&&((V (X 0x7176124502ca) 8788032 lc dv dm)&&(V (X 0x5d645088b786) ru 8788032 dv dv)))&&((eo.all (fun a=>dv.contains a))&&(eo.all (fun a=>dq.contains a))))&&(((((V (X md) tc og ea eo)&&(V (X 0x88e3ca8484087863066c4702600) it ot ez eh))&&((V (X 0x8603ce70a689647) tf ja a3 a3)&&(V (X 0x70a6c9647) iz tf a3 a3)))&&((dq.all (fun a=>a==gg||ez.contains a))&&([63,gg,fq,fr].all (fun r=>(gg::[63,fq,fr]).contains r))))&&((dq.all (fun a=>a==fr||ex.contains a))&&([63,fq,fr].all (fun r=>(fr::[63,fq]).contains r)))))&&(((((dq.all (fun a=>a==63||el.contains a))&&([63,fq].all (fun r=>(63::[fq]).contains r)))&&((dq.all (fun a=>a==fq||ea.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((ez.all (fun a=>dq.contains a))&&(V (X 0x81088e7cc204684282702181640) ii ot el eh)))&&((V (X 0x650684381) vo mu dq dm)&&(V (X 0x70a688647) ir 91542 ea en))))&&(((((V (X 0x8607de7166956136524043c2301340) ro og ea eo)&&(V (X 0x8607166956536123ce) xm og ea eo))&&((ea.all (fun a=>dq.contains a))&&([63,gg,fq,fr].all (fun r=>(fq::[63,gg,fr]).contains r))))&&(([63,gg,fr].all (fun r=>(63::[gg,fr]).contains r))&&([gg,fr].all (fun r=>(gg::[fr]).contains r))))&&((V (X 0x7166d5694653612) tb ib dq dq)&&(V (X ou) pd tb dw dq)))))&&((((((((g5 pd 11 14 fa)&&(fa.all (fun a=>dw.contains a)))&&((g5 pd 11 14 fb)&&(g5 pd 11 14 (B 2043))))&&(((B 2043).all (fun a=>dw.contains a))&&(V (X 0x8608df6da7593ce44d5035c1480) xd pt dw dn)))&&((V (X rh) lr xd dw dw)&&(V (X 0x8607de6da6585544d24453c2301) wx lr dw dw)))&&(((((dz.all (fun a=>dw.contains a))&&(V (X 0x8607de6da6585544d24454043c2301) iy jd dz dz))&&((V (X rh) ll iy dz dz)&&(V (X 0x6d85523cc) lh jg a3 a3)))&&((dz.all (fun a=>dm.contains a))&&(V (X ac0) ik mo dz dz)))&&((V (X ri) nh fx a3 a3)&&(V (X ou) s7 nh a3 a3))))&&(((((V (X 0x7de69581270f88c4446c31435c28c1840640) wv oe a3 a3)&&(V (X 0x7456c3600) lr wv a3 a3))&&((V (X 0x8607de6da6585cb5484874453c2301) rl lr a3 a3)&&(V (X 0x75a38b4483478058c27c1) oc rl a3 a3)))&&((V (X 0x7de658445382301340) rm oc a3 a3)&&(V (X 0x7176514d06c55443c1) vj vc dw dm)))&&((V (X 0x6d85523cc0c0) vm vj dw dw)&&(V (X 0x445404382) pc kh a3 a3))))&&(((((V (X ab9) mw ji a3 a3)&&(V (X sd) vh vc dm dm))&&((V (X 0x6da3ce248) vd nn a3 a3)&&(V (X 0x8cb88a849) kf vd a3 a3)))&&((V (X rh) jp iv dz dz)&&(V (X ab8) io jp dz dz)))&&((V (X ab9) kg kg eb ef)&&(V (X 0x8de758140) 63250104378 xj ea ea)))))&&((((((((V (X 0x79c8d6752505804680) io io ea ed)&&(V (X 0x8607de6da6585544d24454043c2340) iv io ea ea))&&((ea.all (fun a=>dm.contains a))&&(V (X me) iw gm ea ea)))&&((ep.all (fun a=>dv.contains a))&&(V (X 0x5cb5084c7) wy s8 a3 a3)))&&((V (X 0x716694653) pp jk a3 a3)&&([63,gg,ft,fq].all (fun r=>(fq::[63,gg,ft]).contains r))))&&(((((dn.all (fun a=>a==ft||ep.contains a))&&([63,gg,ft].all (fun r=>(ft::[63,gg]).contains r)))&&((dm.all (fun a=>a==fh||ea.contains a))&&([fl,fp,fh,fk].all (fun r=>(fh::[fl,fp,fk]).contains r))))&&((dm.all (fun a=>a==fl||eb.contains a))&&([fl,fp,fk].all (fun r=>(fl::[fp,fk]).contains r))))&&((dm.all (fun a=>a==fp||fc.contains a))&&([fp,fk].all (fun r=>(fp::[fk]).contains r)))))&&(((((dm.all (fun a=>a==fk||dz.contains a))&&([fk].all (fun r=>(fk::[]).contains r)))&&((V (X zo) kr gn dm dm)&&(V (X tq) 58888252854 gn dm dm)))&&((V (X 0x7176d56124508ca849786144) aa7 wv a3 a3)&&(V (X 0x70f30a6093446431c0) li aa7 a3 a3)))&&((V (X 0x8606da3ce) it jz a3 a3)&&(V (X tp) np lk a3 a3))))&&(((((V (X 0x8cb849786) aa1 lr a3 a3)&&(V (X 0x716612) 4527168 lc du du))&&((ec.all (fun a=>du.contains a))&&(ec.all (fun a=>dv.contains a))))&&((V (X md) jr jv ef ec)&&(V (X 0x7dc8d685078a4494897474c76c73476072c65c63c6306) wr np a3 a3)))&&((V (X 0x88a786) oo lc dm dm)&&(dm.all (fun a=>a==fj||ef.contains a))))))=AC:=by decide +kernel
abbrev q3a:=E b5
abbrev q3c:=N (J (F (G b5)))
abbrev q3e:=F b5
abbrev lY:=J b5
abbrev mF:=G b5
abbrev mR:=F q3a
abbrev mX:=J q3a
abbrev nA:=G q3e
abbrev nB:=N (F (E q3e))
abbrev nN:=G q3a
abbrev oC:=J q3e
abbrev oD:=F q3e
abbrev oE:=E q3a
abbrev oN:=E lY
abbrev oU:=F lY
abbrev oV:=G lY
abbrev oW:=F mF
abbrev pW:=N (G mX)
abbrev qE:=E q3e
abbrev rE:=J lY
abbrev rG:=J mF
abbrev rH:=G mF
abbrev rI:=E mF
abbrev sC:=N (G oW)
abbrev sE:=N (J nN)
abbrev sG:=N (G mR)
abbrev sH:=N (F mR)
abbrev sI:=O (J oN)
abbrev sJ:=N (F mX)
abbrev tB:=F nA
abbrev tD:=N (G nA)
abbrev tE:=O (J nN)
abbrev tF:=N (E mR)
abbrev tG:=O (E oE)
lemma c9:((((((((((([fj,fl,fm,fh,fk].all (fun r=>(fj::[fl,fm,fh,fk]).contains r))&&([fl,fm,fh,fk].all (fun r=>(fl::[fm,fh,fk]).contains r)))&&((dm.all (fun a=>a==fm||es.contains a))&&([fm,fh,fk].all (fun r=>(fm::[fh,fk]).contains r))))&&(([fh,fk].all (fun r=>(fk::[fh]).contains r))&&(V (X 0x8606da5543ce248) rj gc dm dm)))&&((V (X 0x8de75858a5084c75c6140) jx jd ef dz)&&(V (X 0x8de7582c6140) yo rl a3 a3)))&&(((((V (X 0x8606da554248) 42540468672 s2 dm dm)&&(V (X 0x8de7585084c75c6) 7633633728 pk a3 a3))&&((V (X zm) po jr dm dm)&&(V (X zm) 7633662400 lw dm dm)))&&((V (X 0x8cb808786) ms rm a3 a3)&&(V (X 0x6997587ce80d8cc2072c6081140) 117469639 rl a3 a3)))&&(([fj,fl,fp,fk].all (fun r=>(fj::[fl,fp,fk]).contains r))&&(g5 gu 13 14 dz))))&&(((((g5 gz 12 14 eu)&&(g5 pd 11 14 ff))&&((ff.all (fun a=>dw.contains a))&&(g5 pd 11 14 dw)))&&((g5 tb 11 14 eo)&&(g5 ib 11 14 el)))&&((g5 ib 11 14 ez)&&(g5 ib 11 14 ea))))&&(((((g5 gz 12 14 en)&&(g5 ib 11 14 ex))&&((g5 tb 11 14 dq)&&(V (X me) iw gm dn dt)))&&((g5 iw 11 14 ep)&&(ep.all (fun a=>dn.contains a))))&&((g5 iw 11 14 ej)&&(g5 iw 11 14 eg))))&&((((((((g5 kg 11 14 eb)&&(g5 mq 10 14 ee))&&((g5 jy 9 14 ek)&&(g5 iw 11 14 dn)))&&((V (X ri) 6123543 od dv dm)&&(V (X zo) kr gn du dn)))&&((V (X uy) ke ik dz dz)&&(V (X 0x8e27176d5694612450144) ob pn dw dq)))&&(((((dw.all (fun a=>a==fq||dz.contains a))&&([fq,fj].all (fun r=>(fq::[fj]).contains r)))&&((V (X 0x6d98cb88a8088474454043433823c1) ke zx dx ds)&&(V (X 0x8d7896855814) mo ke dv dx)))&&((ew.all (fun a=>dv.contains a))&&(V (X 0x8518108cf88e78c6c5684743702600) nz nz em dz)))&&((V (X 0x6da3ce8cb88a848786) 62159818752 vf et eh)&&(V (X 0x85045081088e3ce8ce78c6855455047437025c2600480) ob mw a3 a3))))&&(((((V (X ou) rn ob a3 a3)&&([63,ft,fq,fr,fj,fk].all (fun r=>(fr::[63,ft,fq,fj,fk]).contains r)))&&(([63,ft,fq,fj,fk].all (fun r=>(63::[ft,fq,fj,fk]).contains r))&&([ft,fq,fj,fk].all (fun r=>(fq::[ft,fj,fk]).contains r))))&&(([ft,fj,fk].all (fun r=>(ft::[fj,fk]).contains r))&&(V (X ou) rn ob dq dw)))&&((V (X 0x75a6d98117cf8ce84d78c) s6 re a3 a3)&&(V (X 0x8d7855814) sy pu a3 a3))))&&(((((V (X 0x8e27176d5612450) pg it a3 a3)&&(V (X 0x8cb808786) pl ac1 a3 a3))&&(([63,gg,ft,fq,fr,fj,fp,fm,fh,fk].all (fun r=>(gg::[63,ft,fq,fr,fj,fp,fm,fh,fk]).contains r))&&([63,ft,fq,fr,fj,fp,fm,fh,fk].all (fun r=>(fr::[63,ft,fq,fj,fp,fm,fh,fk]).contains r))))&&(([63,ft,fq,fj,fp,fm,fh,fk].all (fun r=>(fp::[63,ft,fq,fj,fm,fh,fk]).contains r))&&([63,ft,fq,fj,fm,fh,fk].all (fun r=>(63::[ft,fq,fj,fm,fh,fk]).contains r))))&&(([ft,fq,fj,fm,fh,fk].all (fun r=>(fq::[ft,fj,fm,fh,fk]).contains r))&&(a3.all (fun a=>a==ft||dv.contains a))))))&&(((((((([ft,fj,fm,fh,fk].all (fun r=>(ft::[fj,fm,fh,fk]).contains r))&&([fj,fm,fh,fk].all (fun r=>(fh::[fj,fm,fk]).contains r)))&&((a3.all (fun a=>a==fm||dt.contains a))&&([fj,fm,fk].all (fun r=>(fm::[fj,fk]).contains r))))&&((a3.all (fun a=>a==fk||dw.contains a))&&([fj,fk].all (fun r=>(fk::[fj]).contains r))))&&((V (X ri) xn ro eo ea)&&(V (X 0x8de75258a70a5086884c76475c6140) ni jd ec dz)))&&(((((V (X 0x8e25d6144) 41886154791 xn fa eo)&&(V (X 0x8e25d62ca144) ph ni a3 a3))&&((V (X 0x70a688647) xq ja a3 a3)&&(V (X 0x8603ce58a5484c7) kv xq a3 a3)))&&((V (X 0x8e25d6450) jj kv a3 a3)&&(V (X 0x8607de6da6585544d24454043c2301340) 59992965175 vw dv dv)))&&((dv.all (fun a=>a==fp||ey.contains a))&&([fj,fl,fp,fh,fk].all (fun r=>(fp::[fj,fl,fh,fk]).contains r)))))&&(((((dv.all (fun a=>a==fk||fa.contains a))&&([fj,fl,fh,fk].all (fun r=>(fk::[fj,fl,fh]).contains r)))&&((dv.all (fun a=>a==fj||ec.contains a))&&([fj,fl,fh].all (fun r=>(fj::[fl,fh]).contains r))))&&((dv.all (fun a=>a==fh||eo.contains a))&&([fl,fh].all (fun r=>(fh::[fl]).contains r))))&&((dv.all (fun a=>a==fl||ep.contains a))&&(V (X 0x7dc8d67535518506cd) iv iv ep dz))))&&(((((V (X md) 7190208 li a3 a3)&&(V (X md) jv jr dv dm))&&((V (X zj) lp jv dv dv)&&(V (X 0x8e25d6450) 46182346752 og fa eo)))&&((ew.all (fun a=>dt.contains a))&&(V (X zj) lp jv ec ec)))&&((V (X 0x8cb849786) sh pg a3 a3)&&(dv.all (fun a=>a==fm||ew.contains a))))))&&(((((((([fl,fm,fh,fk].all (fun r=>(fm::[fl,fh,fk]).contains r))&&([fl,fh,fk].all (fun r=>(fk::[fl,fh]).contains r)))&&((V (X 0x8606da5543ce248) rj gc dv dv)&&(V (X 0x7166d5694) 7454748 kc dv dm)))&&(([63,4032,fj,fl,fm,fh].all (fun r=>(fh::[63,4032,fj,fl,fm]).contains r))&&([63,4032,fj,fl,fm].all (fun r=>(63::[4032,fj,fl,fm]).contains r))))&&(([4032,fj,fl,fm].all (fun r=>(4032::[fj,fl,fm]).contains r))&&([fj,fl,fm].all (fun r=>(fj::[fl,fm]).contains r))))&&((((([fl,fm].all (fun r=>(fl::[fm]).contains r))&&([fm].all (fun r=>(fm::[]).contains r)))&&((V (X md) ac3 ie a3 a3)&&([fr,fj,fl,fm,fh].all (fun r=>(fl::[fr,fj,fm,fh]).contains r))))&&(([fr,fj,fm,fh].all (fun r=>(fr::[fj,fm,fh]).contains r))&&([fj,fm,fh].all (fun r=>(fh::[fj,fm]).contains r))))&&(([fj,fm].all (fun r=>(fj::[fm]).contains r))&&(V (X md) ng gj a3 a3))))&&(((((V (X 0x58a5084c7) xp xq a3 a3)&&(V (X 0x7166d5694653) xi gq dp dp))&&((V (X 0x8e27176946536122ca144) ph jx dp dp)&&(V (X ab6) my gq dw dq)))&&((V (X 0x85445058f5cf88e8ce1443444c37c2) my xi dn dp)&&(V (X ab6) my gq dx dx)))&&((V (X 0x89e688647706100) kp ii a3 a3)&&(V (X 0x8de2c6140) wz kp a3 a3))))&&(((((V (X 0x5cb5084c7) 40812150822 wz a3 a3)&&(V (X tk) wp wy a3 a3))&&(([63,gg,ft,fq,fr,fl,fp,fm,fh,fk].all (fun r=>(63::[gg,ft,fq,fr,fl,fp,fm,fh,fk]).contains r))&&([gg,ft,fq,fr,fl,fp,fm,fh,fk].all (fun r=>(gg::[ft,fq,fr,fl,fp,fm,fh,fk]).contains r))))&&(([ft,fq,fr,fl,fp,fm,fh,fk].all (fun r=>(fr::[ft,fq,fl,fp,fm,fh,fk]).contains r))&&([ft,fq,fl,fp,fm,fh,fk].all (fun r=>(fq::[ft,fl,fp,fm,fh,fk]).contains r))))&&(([ft,fl,fp,fm,fh,fk].all (fun r=>(ft::[fl,fp,fm,fh,fk]).contains r))&&([fl,fp,fm,fh,fk].all (fun r=>(fp::[fl,fm,fh,fk]).contains r))))))=AC:=by decide +kernel
abbrev q3i:=G c9
abbrev mB:=F c9
abbrev mC:=E c9
abbrev mG:=J c9
abbrev nC:=J q3i
abbrev nQ:=G q3i
abbrev oQ:=F mC
abbrev oX:=F mB
abbrev oY:=E mB
abbrev pK:=F q3i
abbrev pL:=E q3i
abbrev pX:=J mG
abbrev pY:=E mG
abbrev pZ:=N (F nC)
abbrev qA:=J mC
abbrev rK:=F mG
abbrev rL:=J mB
abbrev rM:=G mB
abbrev rO:=G mC
abbrev rP:=E mC
abbrev rR:=G mG
abbrev tH:=N (G nC)
abbrev tI:=N (J oX)
abbrev tJ:=O (E oY)
abbrev tK:=O (J oQ)
lemma i8:(((((((([fl,fh,fk].all (fun r=>(fh::[fl,fk]).contains r))&&([fl,fk].all (fun r=>(fl::[fk]).contains r)))&&((V (X 0x5cb58a5495084c7) vv gk a3 a3)&&(V (X 0x8cb88a849808786) zf fz a3 a3)))&&((V (X ac0) mo ik dr dp)&&(V (X 0x89f40d6c3701600) it nm dr dr)))&&((V (X 0x8606da3ce) iz ja dr dr)&&((V (X 0x64d7cc70c2ca78a88a7474078c62458443c1) 28991141568 mx dr dn)&&(V (X md) jv jr dr dr))))&&(((((V (X zj) lp jv dr dr)&&(g5 gu 13 14 dm))&&((g5 gz 12 14 ds)&&((V (X 0x6d86585524d28cb88a8088477c64454043823013c10c0340) gk gz dx ds)&&(g5 vu 13 14 dx))))&&((V (X 0x8e24502ca) 45097331328 tf a3 a3)&&(V (X 0x70a6c9647) 27917395610 jw dt dt)))&&((V (X 0x8e27176d5653450144) lq jw dx dx)&&((V (X me) iw gm du dn)&&(V (X 0x6d85523cc0c0) 869216307 gy dn dn)))))&&(((((V (X 0x7de6584d2445404301340) ks ks du dn)&&(V (X md) ng gj dq dq))&&((V (X ou) rk ng dw dq)&&((dw.all (fun a=>a==4032||eu.contains a))&&([4032,fj,fm].all (fun r=>(4032::[fj,fm]).contains r)))))&&((V (X 0x6d86585524d28cb88a8477c64454043013c10c0340) gm iw dx ds)&&(V (X ou) rk ng a3 a3)))&&((V (X zq) wc lk a3 a3)&&((V (X 0x8de7582c6140) td wc a3 a3)&&(V (X 0x8e27176d56536122ca144) wt td a3 a3)))))&&((((([63,4032,gg,ft,fq,fr,fj,fl,fm,fh,fk].all (fun r=>(gg::[63,4032,ft,fq,fr,fj,fl,fm,fh,fk]).contains r))&&([63,4032,ft,fq,fr,fj,fl,fm,fh,fk].all (fun r=>(63::[4032,ft,fq,fr,fj,fl,fm,fh,fk]).contains r)))&&(([4032,ft,fq,fr,fj,fl,fm,fh,fk].all (fun r=>(fr::[4032,ft,fq,fj,fl,fm,fh,fk]).contains r))&&(([4032,ft,fq,fj,fl,fm,fh,fk].all (fun r=>(ft::[4032,fq,fj,fl,fm,fh,fk]).contains r))&&([4032,fq,fj,fl,fm,fh,fk].all (fun r=>(fq::[4032,fj,fl,fm,fh,fk]).contains r)))))&&(([4032,fj,fl,fm,fh,fk].all (fun r=>(fh::[4032,fj,fl,fm,fk]).contains r))&&([4032,fj,fl,fm,fk].all (fun r=>(4032::[fj,fl,fm,fk]).contains r))))&&(([fj,fl,fm,fk].all (fun r=>(fl::[fj,fm,fk]).contains r))&&(([fj,fm,fk].all (fun r=>(fk::[fj,fm]).contains r))&&(V (X 0x6586d84d25528cb88a8088477c64454043823c13013400c0) gz gk a3 a3)))))=AC:=by decide +kernel
abbrev pB:=F i8
abbrev pC:=G i8
abbrev pD:=E i8
abbrev qB:=J i8
lemma j9:((((((((e0 jg 281022464 554106880 ma 0 0 6 bO)&&(e0 jp 53968125952 4934279168 fw jt 0x228a2 9 Zx))&&((e0 ta 34359754756 4295098400 511 0 0 4 Zy)&&(e0 s9 35433480196 4294967329 511 0 0 3 Zz)))&&((e0 xe 35433500676 4295098401 ma 2080 2209 6 aA)&&(e0 nn 268454912 604176640 ma 0 0 5 aB)))&&((e0 ml 19331547138 524304 255 0 0 4 aC)&&(e0 zw 268468224 671285248 255 0 0 4 aD)))&&(((((e0 kd ab5 167845912 ue 32 34 7 aH)&&(e0 nm 3221262338 8589942793 ma 32 33 6 aJ))&&((e0 km 268457028 83951889 jb ia uw 8 aK)&&(e0 pb 4232256 2425344 ma 0 0 5 aM)))&&((e0 jk xw yv jb ia 0x861861 7 aO)&&(e0 ot 21572 65809 ma 32 34 7 Lh)))&&((e0 uq 49158 3678216 ma 0 0 4 Lj)&&(e0 nl 8437766 3809320 gw 2080 2209 7 Lk))))&&(((((e0 oe xx ya gw 32 32 7 Lm)&&(e0 pn 18522099716 13103071257 fw iu 0x9218628a2 9 Ln))&&((e0 jh yz 4294975873 gw ia uw 8 Lo)&&(e0 ld oz yw ue 0 0 5 Lp)))&&((e0 ow oz 4412416001 jb ia 0x861860 6 Lq)&&(e0 xz yx 13136568329 fw ia 0x8a1860 9 Lr)))&&((e0 oq yx 12884910089 gw ia uw 8 Ls)&&(e0 ld oz yw ue 2080 2210 7 Lx))))&&(((((e0 ol 20401116230 4295041425 fw gx 0x248238e2 9 Mf)&&(e0 mx wk aa5 gw 2080 2208 7 Ml))&&((e0 jx 20669531206 4412408209 gf ia 0x8a28a2 9 Mp)&&(e0 io 52894367748 4917035057 fw 2080 2210 8 Mr)))&&((e0 mx wk aa5 gw 2080 2275 8 Ms)&&(e0 wl 52894371840 aa6 nq 32 32 9 Mt)))&&((e0 ll 52894388224 4917231616 gf 32 32 9 Mu)&&(e0 kr 52894388228 4917231665 fy la 0x218628a58a5 11 Mv))))=AC:=by decide +kernel
abbrev qF:=J j9
abbrev qK:=F j9
abbrev qM:=G j9
abbrev qP:=E j9
lemma k4:((((((((e0 lw yy ym gw 0 0 7 Mx)&&(e0 th 2147532806 12888580104 gw 32 34 7 My))&&((e0 ve 268451846 637739056 0xffffffff 32 32 6 Mz)&&(e0 yc 3221225474 8774483977 ue 0 0 3 Na)))&&((e0 vf 268459072 620953856 jb ia 0x8e38e1 8 Nd)&&(e0 ms 22596 aa2 gw 32 32 8 Nf)))&&((e0 so 4215876 1376529 jb 32 32 8 Ng)&&(e0 116508 50180 66328 ma 0 0 7 Ni)))&&(((((e0 ms 22596 aa2 gw 32 32 7 Nj)&&(e0 xh 37580970050 139425 gw 0 0 7 Nk))&&((e0 tv 281025600 aa6 nq 32 32 8 Nl)&&(e0 lk wi yk fw ia 0x8e38e0 8 Nm)))&&((e0 iw ab3 ty ga mb 0x218628a58a5964924 10 Nn)&&(e0 rf oz 4296810497 jb 0 0 8 Nx)))&&((e0 jk xw yv jb ia 0x8a18e3 8 Ny)&&(e0 nh 20405309446 4296876049 gf gx 0x25921862 10 Nz))))&&(((((e0 jy 20401115142 4295041041 gw gx 0x259248a1 9 Oa)&&(e0 uh 3221246016 4294975872 ma 0 0 5 Oc))&&((e0 po 20669551680 4412481920 gf gx 0x23924862 9 Od)&&(e0 nt 3221225538 129 255 0 0 4 Oe)))&&((e0 yn yz 4412416385 nq 32 32 10 Og)&&(e0 mq ab4 aa0 js la 0x238e58a2965 10 Ok)))&&((e0 mq ab4 aa0 js ia 0x8a28a3 10 On)&&(e0 lw yy ym gw 32 34 6 Op))))&&(((((e0 F2 268442690 587407537 gv iu 0x9639638e2 10 Oq)&&(e0 nx 281021508 622068017 fw ia 0x8e28a2 10 Ot))&&((e0 xf 37589356546 925729 jb 0 0 8 Pb)&&(e0 og 20405325824 8592891904 jb 2080 2147 8 Pd)))&&((e0 jd 53968109574 4934074416 gf ia 0x8e38e1 9 Po)&&(e0 mo 281067524 741539896 gv gx 0x238e38a2 9 Pp)))&&((e0 oe xx ya gw jt 0x218a0 6 Pq)&&(e0 vc ab5 704847928 0x7ffffff 0 0 6 Pr))))=AC:=by decide +kernel
abbrev qS:=J k4
abbrev qU:=F k4
abbrev qY:=G k4
abbrev rF:=E k4
lemma k6:(((((((e0 ww 37589372934 4951253025 ga iu 0x8e38a2821 10 Ps)&&((e0 ji wj yu fw ia 0x8608a2 8 Pt)&&(e0 kg wh yr fy jn 0x8e48e3921861 10 Pu)))&&((e0 iv 53968142336 9297403904 fw jt 0x248a2 8 Pv)&&(e0 wf 55041871878 4951318577 sq yh yg 12 Pw)))&&((e0 kg wh yr fy 32 32 11 Py)&&(e0 xj 20669530114 8774483993 gw 32 34 7 Qb)))&&(((((e0 ji wj yu fw 32 32 9 Qi)&&(e0 jr xv yl gf ia 0x8628a1 8 Qr))&&((e0 lk wi yk fw ia 0x8e28a1 7 Qs)&&(e0 jv 20405326912 8592892544 gf jt 0x24921 9 Qv)))&&((e0 vx 55029308480 9311560320 gr ia 0x8638e0 9 Qx)&&(e0 s2 37589354560 9314239104 gv gx 0x228a28a2 6 Qy)))&&((e0 iw ab3 ty ga iu 0x8638e3924 9 Rg)&&(e0 nz 52881838084 13640073273 ga 32 32 10 Rj))))&&(((((e0 iy wn 9280356352 gf gx 0x229628e2 9 Rn)&&(e0 wd wn 9280356409 ga 32 32 10 Ro))&&((e0 we 52881821696 9277997113 gv 32 32 9 Rr)&&(e0 vw 55041888256 9314443264 fy ia 0x8e38a0 9 Sg)))&&((e0 wq 37589391424 9314378368 ga 32 32 10 Sm)&&(e0 nv ab1 L0 ij 32 32 10 Te)))&&((e0 nv ab1 L0 ij 32 33 10 Tf)&&(e0 wo 36515659782 13660463144 ij 32 32 10 To))))&&(((((e0 jr xv yl gf gx 0x248618a2 9 Tu)&&(e0 vu 53968161798 13660529592 pv 32 32 13 Tw))&&((e0 ks wg aa4 fy 2080 2402 10 Ua)&&(e0 ks wg aa4 fy 32 32 10 Ub)))&&((e0 sw 55041858626 ty tj 32 32 11 Ud)&&(e0 wu 36515643394 9297338408 0x3ffffffffffff 32 33 8 Uf)))&&((e0 nd xg yj ij ia 0x8638e2 10 Ug)&&(e0 nd xg yj ij 32 32 10 Uh))))=AC:=by decide +kernel
abbrev rJ:=F k6
abbrev rN:=G k6
abbrev rQ:=E k6
abbrev sD:=J k6
lemma b8:(((((((m8 il vr yq gw)&&(m8 ic vq vs fw))&&(m8 gq rt rx fw))&&((m8 fx mj nf gf)&&(m8 gh kk lf gr)))&&((((m8 jl vp vk gf)&&((m8 gu mf ns gb)&&(m8 gz oi ox fo)))&&(m8 kq ab2 St ga))&&((m8 ik ud tx gv)&&(m8 gm mg mv ga))))&&((((m8 gy uc tw js)&&(m8 ib rr rv fy))&&(m8 gj ky lx fw))&&((m8 gn mh mz fy)&&(m8 gc jq ko fs))))&&((((m8 gl kt ly fs)&&((m8 fz je jf fo)&&(m8 ie rc rd gv)))&&(m8 c8 lm os fv))&&((m8 gk ku kz fo)&&(m8 gi ju kn fu))))=AC:=by decide +kernel
abbrev q37:=E b8
abbrev q3d:=E (J b8)
abbrev q3g:=E (G b8)
abbrev mE:=N (F q37)
abbrev mH:=F b8
abbrev mM:=E q37
abbrev mU:=G b8
abbrev nD:=O (E mH)
abbrev nT:=O q3d
abbrev nU:=O (F q37)
abbrev nW:=O q3g
abbrev nX:=J q37
abbrev nY:=J b8
abbrev oB:=O mM
abbrev oF:=F mH
abbrev oI:=N q3d
abbrev oO:=G mU
abbrev oP:=N q3g
abbrev oS:=N mM
abbrev pT:=N (E mH)
abbrev sM:=N oF
abbrev sN:=O oF
abbrev sT:=G nY
abbrev tA:=J mU
abbrev tC:=F mU
abbrev tL:=G q37
lemma f3:((((((((((b7 il jt 0x23861 8 aE)&&(b7 ic iu 0x9209238e2 9 aG))&&(b7 ic 32 33 9 aI))&&(b7 ic 32 32 9 aL))&&((((b7 ic jn 0x8e48648e4922 9 aP)&&(b7 il 32 32 8 Ld))&&(b7 il 32 32 8 Le))&&(b7 il 32 33 8 Lf)))&&((((b7 gq 32 32 9 Lg)&&(b7 gq 32 33 9 Li))&&(b7 gq gx 0x238a4863 9 Ll))&&(b7 fx jt 0x23822 9 Lt)))&&((((b7 fx 32 32 9 Lu)&&(b7 fx 32 32 9 Lv))&&(b7 fx ia 0x9228a0 9 Lw))&&(b7 fx 32 33 9 Ly)))&&(((((((b7 fx la 0x228a4924923 9 Lz)&&(b7 fx gx 0x229248e1 9 Ma))&&(b7 fx sc 0x9659248a39238e1 9 Mb))&&(b7 fx mm yf 9 Mc))&&((((b7 gh 2080 2081 10 Md)&&(b7 gh 2080 2081 10 Me))&&(b7 gh 2080 2080 10 Mg))&&(b7 gh 2080 2080 10 Mh)))&&((((b7 gh 32 32 10 Mi)&&(b7 gh 32 32 10 Mj))&&(b7 jl 2080 2209 8 Mk))&&(b7 jl 32 32 8 Mm)))&&((((b7 jl iu 0x8a28a28a2 8 Mn)&&(b7 gu zn zi 13 Mo))&&(b7 gh pw 0x9a68e39248618618a2 11 Mq))&&(b7 gz 32 32 12 Mw))))&&(((((((b7 kq gx 0x268e28a2 10 Nb)&&(b7 gz gx 0x258628e3 12 Nc))&&(b7 gz gx 0x258a38e3 12 Nh))&&(b7 gz nr zu 12 No))&&((((b7 jl ia 0x8e3862 9 Np)&&(b7 gz gx 0x229219a6 12 Nq))&&(b7 ik 2080 2210 9 Nr))&&(b7 ik 32 33 9 Ns)))&&((((b7 ik 2080 2210 9 Nt)&&(b7 ik 32 33 9 Nu))&&(b7 ik jt 0x228a2 9 Nv))&&(b7 gz im sr 12 Nw)))&&((((b7 gh 32 33 11 Ob)&&(b7 gh ov ac6 11 Of))&&(b7 gh 32 32 11 Oh))&&(b7 gh 32 32 11 Oi))))&&(((((((b7 gh mm ye 11 Oj)&&(b7 gm 32 32 11 Ol))&&(b7 gm iu 0x9a29218a2 11 Om))&&(b7 gm 32 32 11 Oo))&&((((b7 gm 32 32 11 Os)&&(b7 gm 32 32 11 Ou))&&(b7 gy 32 33 9 Ov))&&(b7 gy 32 33 9 Ow)))&&((((b7 gy 32 33 9 Ox)&&(b7 gy 32 33 9 Oy))&&(b7 gy 32 34 9 Oz))&&(b7 gm jn 0x9249248618a2 11 Pa)))&&((((b7 ib sc 0x9e69659248a2861 11 Pc)&&(b7 gj 32 32 9 Pe))&&(b7 gj 32 33 9 Pf))&&(b7 gj 32 32 9 Pg))))=AC:=by decide +kernel
abbrev nE:=J f3
abbrev nG:=F f3
abbrev nI:=G f3
abbrev nK:=E f3
lemma f4:((((((((((b7 gj 32 33 9 Ph)&&(b7 gj jt 0x22923 9 Pi))&&(b7 ib jt 0x218a3 11 Pj))&&(b7 gq jt 0x228a3 10 Pk))&&((((b7 ib 32 32 11 Pl)&&(b7 ib la 0x228a28e39a6 11 Pm))&&(b7 ib mb 0x259a69249248618a2 11 Pn))&&(b7 gu 32 32 13 Px)))&&((((b7 gu 32 33 13 Pz)&&(b7 gu 32 33 13 Qa))&&(b7 gm iu 0x925965862 10 Qc))&&(b7 gn 32 32 10 Qd)))&&((((b7 gn 32 32 10 Qe)&&(b7 gn 32 34 10 Qf))&&(b7 gn 32 32 10 Qg))&&(b7 gn 32 32 10 Qh)))&&(((((((b7 gn 32 32 10 Qj)&&(b7 gn sj 0x229228a58e2964 10 Qk))&&(b7 gn 32 34 10 Ql))&&(b7 gn sj 0x268e4924961863 10 Qm))&&((((b7 gu jn 0x9e89228a2924 13 Qn)&&(b7 gc 32 34 11 Qo))&&(b7 gc 32 33 11 Qp))&&(b7 gc 2080 2145 11 Qq)))&&((((b7 kq gx 0x208a1962 9 Qt)&&(b7 gc gx 0x27925862 11 Qu))&&(b7 gc 32 33 11 Qw))&&(b7 gc ov ac5 11 Qz)))&&((((b7 gl 32 33 11 Ra)&&(b7 gl 32 33 11 Rb))&&(b7 gl 2080 2145 11 Rc))&&(b7 gl 32 33 11 Rd))))&&(((((((b7 gl 32 34 11 Re)&&(b7 gl nr zr 11 Rf))&&(b7 gu ig si 13 Rh))&&(b7 fz 32 32 11 Ri))&&((((b7 fz 32 32 11 Rk)&&(b7 fz 32 33 11 Rl))&&(b7 fz 32 33 11 Rm))&&(b7 fz 32 32 11 Rp)))&&((((b7 fz 32 32 11 Rq)&&(b7 fz 32 33 11 Rs))&&(b7 fz iu 0x8a2924925 11 Rt))&&(b7 fz 2080 2145 11 Ru)))&&((((b7 fz 32 33 11 Rv)&&(b7 fz 32 32 11 Rw))&&(b7 fz 32 33 11 Rx))&&(b7 fz 32 33 11 Ry))))&&(((((((b7 fz 32 33 11 Rz)&&(b7 fz 32 33 11 Sa))&&(b7 fz jc ux 11 Sb))&&(b7 gl 32 33 11 Sc))&&((((b7 gl 32 34 11 Sd)&&(b7 gl 32 33 11 Se))&&(b7 gl 32 34 11 Sf))&&(b7 gl pw 0x8629658a59629a5965 11 Sh)))&&((((b7 kq jt 0x228a0 9 Si)&&(b7 gc jn 0x8628a48e48a5 11 Sj))&&(b7 gc 32 34 11 Sk))&&(b7 gc 32 34 11 Sl)))&&((((b7 gc 32 32 11 Sn)&&(b7 gc mb 0x228a29629669a5965 11 So))&&(b7 ie 2080 2146 8 Sp))&&(b7 ie 2080 2209 8 Sq))))=AC:=by decide +kernel
abbrev nL:=J f4
abbrev nM:=F f4
abbrev nO:=G f4
abbrev nP:=E f4
lemma i5:((((((((b7 ie 2080 2274 8 Sr)&&(b7 ie 32 32 8 Ss))&&((b7 ie 32 33 8 Su)&&((b7 ie 32 33 8 Sv)&&(b7 ie ia 0x8628a2 8 Sw))))&&((b7 gj 2080 2145 8 Sx)&&(b7 gj 2080 2275 8 Sy)))&&((b7 gj 32 32 8 Sz)&&((b7 gj 32 32 8 Ta)&&(b7 gj 32 32 8 Tb))))&&(((((b7 gj jt 0x238a2 8 Tc)&&(b7 c8 jc uu 14 Td))&&((b7 gk 2080 2081 11 Tg)&&((b7 gk 2080 2145 11 Th)&&(b7 gk 2080 2146 11 Ti))))&&((b7 gk 2080 2210 11 Tj)&&((b7 gk 2080 2145 11 Tk)&&(b7 gk 32 34 11 Tl))))&&((b7 gq 32 32 9 Tm)&&((b7 gk 32 33 11 Tn)&&(b7 gk 32 32 11 Tp)))))&&(((((b7 gk 32 33 11 Tq)&&(b7 gk 32 33 11 Tr))&&((b7 gk vb va 11 Ts)&&((b7 c8 la 0x249228a4924 14 Tt)&&(b7 c8 jn 0xa249249e6924 14 Tv))))&&((b7 gi jt 0x238e3 12 Tx)&&(b7 gm iu 0x8a2965924 10 Ty)))&&((b7 gm 32 32 10 Tz)&&((b7 gi 2080 2145 12 Uc)&&(b7 gi 32 32 12 Ue)))))&&(((((b7 gi 32 33 12 Ui)&&(b7 gi 2080 2146 12 Uj))&&((b7 gi 32 32 12 Uk)&&((b7 gi 2080 2210 12 Ul)&&(b7 gi 32 32 12 Um))))&&((b7 gi 32 32 12 Un)&&((b7 gi 32 33 12 Uo)&&(b7 gi 32 34 12 Up))))&&((b7 gi 32 34 12 Uq)&&((b7 gi jc uv 12 Ur)&&(b7 c8 gp lg 14 Us)))))=AC:=by decide +kernel
abbrev oR:=F i5
abbrev oT:=E i5
abbrev oZ:=J i5
abbrev pA:=G i5
set_option maxHeartbeats 0 in
lemma q1:(((((((a6 jg 281022464 554106880 ma 0 0 6 [] bO du)&&(a6 jp 53968125952 4934279168 fw jt 0x228a2 9 [] Zx dr))&&(a6 ta 34359754756 4295098400 511 0 0 4 [] Zy dx))&&(a6 s9 35433480196 4294967329 511 0 0 3 [] Zz a3))&&((((a6 xe 35433500676 4295098401 ma 2080 2209 6 [] aA dx)&&(a6 nn 268454912 604176640 ma 0 0 5 [] aB a3))&&(a6 ml 19331547138 524304 255 0 0 4 [] aC dq))&&(a6 zw 268468224 671285248 255 0 0 4 [] aD dq)))&&((((a6 il vr yq gw jt 0x23861 8 [] aE dp)&&(a6 ic vq vs fw iu 0x9209238e2 9 [] aG dp))&&(a6 kd ab5 167845912 ue 32 34 7 [] aH eb))&&(a6 ic vq vs fw 32 33 9 [] aI eg)))&&((((a6 nm 3221262338 8589942793 ma 32 33 6 [] aJ ed)&&(a6 km 268457028 83951889 jb ia uw 8 [] aK ei))&&(a6 ic vq vs fw 32 32 9 [fl] aL ev))&&(a6 pb 4232256 2425344 ma 0 0 5 [] aM a3)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u0:(((((a6 jk xw yv jb ia 0x861861 7 [] aO a3)&&((a6 il vr yq gw 32 32 8 [63] Ld eg)&&(a6 il vr yq gw 32 32 8 [63,gg] Le eb)))&&((((a6 gq rt rx fw 32 32 9 [] Lg dt)&&(a6 ot 21572 65809 ma 32 34 7 [] Lh eh))&&(a6 gq rt rx fw 32 33 9 [fl,fm,fh] Li fd))&&(a6 uq 49158 3678216 ma 0 0 4 [] Lj a3)))&&((a6 nl 8437766 3809320 gw 2080 2209 7 [] Lk dy)&&((a6 oe xx ya gw 32 32 7 [] Lm dp)&&(a6 pn 18522099716 13103071257 fw iu 0x9218628a2 9 [] Ln dq))))&&((((a6 jh yz 4294975873 gw ia uw 8 [] Lo dp)&&(a6 ld oz yw ue 0 0 5 [] Lp a3))&&(a6 ow oz 4412416001 jb ia 0x861860 6 [] Lq a3))&&(a6 xz yx 13136568329 fw ia 0x8a1860 9 [] Lr dn)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a6 fx mj nf gf jt 0x23822 9 [] Lt dy)&&(a6 fx mj nf gf 32 32 9 [] Lu dx))&&(a6 fx mj nf gf 32 32 9 [] Lv dm))&&(a6 fx mj nf gf ia 0x9228a0 9 [] Lw dq))&&((((a6 ld oz yw ue 2080 2210 7 [] Lx ej)&&(a6 fx mj nf gf 32 33 9 [fh] Ly ej))&&(a6 gh kk lf gr 2080 2081 10 [] Md du))&&(a6 gh kk lf gr 2080 2081 10 [fj] Me dn)))&&((((a6 ol 20401116230 4295041425 fw gx 0x248238e2 9 [] Mf dp)&&(a6 gh kk lf gr 2080 2080 10 [fj,fl] Mg dy))&&(a6 gh kk lf gr 2080 2080 10 [fj,fl,fp] Mh dq))&&(a6 gh kk lf gr 32 32 10 [fj,fl,fp,fh] Mi ds)))&&((((a6 gh kk lf gr 32 32 10 [4032,fj,fl,fp,fh] Mj a3)&&(a6 jl vp vk gf 2080 2209 8 [] Mk dq))&&(a6 mx wk aa5 gw 2080 2208 7 [] Ml dn))&&(a6 jl vp vk gf 32 32 8 [fh] Mm du)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a6 jx 20669531206 4412408209 gf ia 0x8a28a2 9 [] Mp dp)&&(a6 io 52894367748 4917035057 fw 2080 2210 8 [] Mr ed))&&(a6 wl 52894371840 aa6 nq 32 32 9 [] Mt ed))&&(a6 ll 52894388224 4917231616 gf 32 32 9 [] Mu ed))&&((((a6 gz oi ox fo 32 32 12 [] Mw ei)&&(a6 lw yy ym gw 0 0 7 [] Mx ef))&&(a6 th 2147532806 12888580104 gw 32 34 7 [] My ey))&&(a6 ve 268451846 637739056 0xffffffff 32 32 6 [] Mz dp)))&&((((a6 yc 3221225474 8774483977 ue 0 0 3 [] Na a3)&&(a6 gz oi ox fo gx 0x258628e3 12 [fj] Nc ee))&&(a6 vf 268459072 620953856 jb ia 0x8e38e1 8 [] Nd eh))&&(a6 ms 22596 aa2 gw 32 32 8 [] Nf eh)))&&((((a6 so 4215876 1376529 jb 32 32 8 [] Ng eh)&&(a6 gz oi ox fo gx 0x258a38e3 12 [fj,fl] Nh eh))&&(a6 116508 50180 66328 ma 0 0 7 [] Ni en))&&(a6 ms 22596 aa2 gw 32 32 7 [] Nj ds)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((a6 tv 281025600 aa6 nq 32 32 8 [] Nl ds)&&((a6 lk wi yk fw ia 0x8e38e0 8 [] Nm dx)&&(a6 jl vp vk gf ia 0x8e3862 9 [] Np en)))&&((((a6 ik ud tx gv 2080 2210 9 [] Nr el)&&(a6 ik ud tx gv 32 33 9 [fh] Ns er))&&(a6 ik ud tx gv 2080 2210 9 [fp,fh] Nt fb))&&(a6 ik ud tx gv 32 33 9 [fp,fh,fk] Nu ej)))&&((((a6 jk xw yv jb ia 0x8a18e3 8 [] Ny eb)&&(a6 gh kk lf gr 32 33 11 [] Ob ev))&&(a6 uh 3221246016 4294975872 ma 0 0 5 [] Oc du))&&(a6 nt 3221225538 129 255 0 0 4 [] Oe ds)))&&((((a6 yn yz 4412416385 nq 32 32 10 [] Og ed)&&(a6 gh kk lf gr 32 32 11 [4032,gg] Oh ed))&&(a6 gh kk lf gr 32 32 11 [63,4032,gg,fr] Oi ef))&&(a6 gm mg mv ga 32 32 11 [] Ol ew)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a6 gm mg mv ga iu 0x9a29218a2 11 [ft] Om et)&&(a6 gm mg mv ga 32 32 11 [ft,fr] Oo em))&&(a6 lw yy ym gw 32 34 6 [] Op dm))&&(a6 gm mg mv ga 32 32 11 [63,ft,fr] Os es))&&((((a6 nx 281021508 622068017 fw ia 0x8e28a2 10 [] Ot er)&&(a6 gm mg mv ga 32 32 11 [63,ft,fq,fr] Ou fe))&&(a6 gy uc tw js 32 33 9 [] Ov ej))&&(a6 gy uc tw js 32 33 9 [fl] Ow em)))&&((((a6 gy uc tw js 32 33 9 [fl,fm] Ox el)&&(a6 gy uc tw js 32 33 9 [fl,fm,fh] Oy fb))&&(a6 ib rr rv fy sc 0x9e69659248a2861 11 [] Pc ex))&&(a6 og 20405325824 8592891904 jb 2080 2147 8 [] Pd eo)))&&((((a6 gj ky lx fw 32 32 9 [] Pe ea)&&(a6 gj ky lx fw 32 33 9 [fq] Pf el))&&(a6 gj ky lx fw 32 32 9 [63,fq] Pg ex))&&(a6 gj ky lx fw 32 33 9 [63,fq,fr] Ph ez)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a6 ib rr rv fy jt 0x218a3 11 [fr] Pj ez)&&(a6 gq rt rx fw jt 0x228a3 10 [] Pk el))&&(a6 ib rr rv fy 32 32 11 [gg,fr] Pl el))&&(a6 ib rr rv fy la 0x228a28e39a6 11 [63,gg,fr] Pm ea))&&((((a6 oe xx ya gw jt 0x218a0 6 [] Pq a3)&&(a6 vc ab5 704847928 0x7ffffff 0 0 6 [] Pr dm))&&(a6 ww 37589372934 4951253025 ga iu 0x8e38a2821 10 [] Ps dw))&&(a6 ji wj yu fw ia 0x8608a2 8 [] Pt a3)))&&((((a6 iv 53968142336 9297403904 fw jt 0x248a2 8 [] Pv dz)&&(a6 gu mf ns gb 32 32 13 [] Px dz))&&(a6 kg wh yr fy 32 32 11 [] Py ef))&&(a6 gu mf ns gb 32 33 13 [fp,fk] Pz eb)))&&((((a6 gu mf ns gb 32 33 13 [fl,fp,fk] Qa ef)&&(a6 xj 20669530114 8774483993 gw 32 34 7 [] Qb ea))&&(a6 gn mh mz fy 32 32 10 [] Qd dz))&&(a6 gn mh mz fy 32 32 10 [fk] Qe fc)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a6 gn mh mz fy 32 34 10 [] Qf ej)&&(a6 gn mh mz fy 32 32 10 [63] Qg eg))&&(a6 gn mh mz fy 32 32 10 [63,gg] Qh ep))&&(a6 ji wj yu fw 32 32 9 [] Qi eb))&&((((a6 gn mh mz fy 32 32 10 [63,gg,ft] Qj eb)&&(a6 gn mh mz fy sj 0x229228a58e2964 10 [63,gg,ft,fq] Qk dn))&&(a6 gn mh mz fy 32 34 10 [fl,fp,fk] Ql ea))&&(a6 gu mf ns gb jn 0x9e89228a2924 13 [fj,fl,fp,fk] Qn ea)))&&((((a6 gc jq ko fs 32 34 11 [] Qo ea)&&(a6 gc jq ko fs 32 33 11 [fh] Qp dz))&&(a6 gc jq ko fs 2080 2145 11 [] Qq dt))&&(a6 jr xv yl gf ia 0x8628a1 8 [] Qr dm)))&&((((a6 lk wi yk fw ia 0x8e28a1 7 [] Qs a3)&&(a6 gc jq ko fs 32 33 11 [fl,fm,fh,fk] Qw ef))&&(a6 vx 55029308480 9311560320 gr ia 0x8638e0 9 [] Qx dm))&&(a6 s2 37589354560 9314239104 gv gx 0x228a28a2 6 [] Qy dm)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a6 gl kt ly fs 32 33 11 [] Ra ef)&&(a6 gl kt ly fs 32 33 11 [fj] Rb eb))&&(a6 gl kt ly fs 2080 2145 11 [] Rc dy))&&(a6 gl kt ly fs 32 33 11 [fj,fl,fp] Rd dz))&&((((a6 gl kt ly fs 32 34 11 [fj,fl,fp,fk] Re ea)&&(a6 iw ab3 ty ga iu 0x8638e3924 9 [] Rg dm))&&(a6 fz je jf fo 32 32 11 [] Ri du))&&(a6 nz 52881838084 13640073273 ga 32 32 10 [] Rj dz)))&&((((a6 fz je jf fo 32 32 11 [fj] Rk dz)&&(a6 fz je jf fo 32 33 11 [fq,fj] Rl dw))&&(a6 fz je jf fo 32 33 11 [fj,fk] Rm ew))&&(a6 wd wn 9280356409 ga 32 32 10 [] Ro es)))&&((((a6 fz je jf fo 32 32 11 [ft,fj,fk] Rp es)&&(a6 fz je jf fo 32 32 11 [ft,fq,fj,fk] Rq em))&&(a6 we 52881821696 9277997113 gv 32 32 9 [] Rr et))&&(a6 fz je jf fo 32 33 11 [63,ft,fq,fj,fk] Rs et)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a6 fz je jf fo 2080 2145 11 [fj,fm,fk] Ru dq)&&(a6 fz je jf fo 32 33 11 [fj,fm,fh,fk] Rv dv))&&(a6 fz je jf fo 32 32 11 [ft,fj,fm,fh,fk] Rw dm))&&(a6 fz je jf fo 32 33 11 [ft,fq,fj,fm,fh,fk] Rx dp))&&((((a6 fz je jf fo 32 33 11 [63,ft,fq,fj,fm,fh,fk] Ry dy)&&(a6 fz je jf fo 32 33 11 [63,ft,fq,fj,fp,fm,fh,fk] Rz dx))&&(a6 fz je jf fo 32 33 11 [63,ft,fq,fr,fj,fp,fm,fh,fk] Sa dr))&&(a6 gl kt ly fs 32 33 11 [] Sc ep)))&&((((a6 gl kt ly fs 32 34 11 [fl] Sd eo)&&(a6 gl kt ly fs 32 33 11 [fl,fh] Se ec))&&(a6 gl kt ly fs 32 34 11 [fj,fl,fh] Sf fa))&&(a6 vw 55041888256 9314443264 fy ia 0x8e38a0 9 [] Sg dv)))&&((((a6 kq ab2 St ga jt 0x228a0 9 [] Si dv)&&(a6 gc jq ko fs 32 34 11 [fl] Sk eo))&&(a6 gc jq ko fs 32 34 11 [fl,fh] Sl fa))&&(a6 wq 37589391424 9314378368 ga 32 32 10 [] Sm ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a6 gc jq ko fs 32 32 11 [fl,fm,fh,fk] Sn ec)&&(a6 ie rc rd gv 2080 2209 8 [fm] Sq dn))&&(a6 ie rc rd gv 2080 2274 8 [fl,fm] Sr du))&&(a6 ie rc rd gv 32 32 8 [fj,fl,fm] Ss ds))&&((((a6 ie rc rd gv 32 33 8 [4032,fj,fl,fm] Su dp)&&(a6 ie rc rd gv 32 33 8 [63,4032,fj,fl,fm] Sv dq))&&(a6 ie rc rd gv ia 0x8628a2 8 [63,4032,fj,fl,fm,fh] Sw a3))&&(a6 gj ky lx fw 2080 2145 8 [] Sx dt)))&&((((a6 gj ky lx fw 2080 2275 8 [fm] Sy du)&&(a6 gj ky lx fw 32 32 8 [fj,fm] Sz dq))&&(a6 gj ky lx fw 32 32 8 [fj,fm,fh] Ta dx))&&(a6 gj ky lx fw 32 32 8 [fr,fj,fm,fh] Tb dn)))&&((((a6 gj ky lx fw jt 0x238a2 8 [fr,fj,fl,fm,fh] Tc a3)&&(a6 nv ab1 L0 ij 32 32 10 [] Te dz))&&(a6 nv ab1 L0 ij 32 33 10 [fq] Tf dw))&&(a6 gk ku kz fo 2080 2081 11 [] Tg dw)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a6 gk ku kz fo 2080 2145 11 [fk] Th dn)&&(a6 gk ku kz fo 2080 2146 11 [fl,fk] Ti dq))&&(a6 gk ku kz fo 2080 2210 11 [fl,fh,fk] Tj dt))&&(a6 gk ku kz fo 2080 2145 11 [fl,fm,fh,fk] Tk dy))&&((((a6 gk ku kz fo 32 34 11 [fl,fp,fm,fh,fk] Tl dv)&&(a6 gq rt rx fw 32 32 9 [] Tm dm))&&(a6 gk ku kz fo 32 33 11 [ft,fl,fp,fm,fh,fk] Tn dm))&&(a6 wo 36515659782 13660463144 ij 32 32 10 [] To dx)))&&((((a6 gk ku kz fo 32 32 11 [ft,fq,fl,fp,fm,fh,fk] Tp dx)&&(a6 gk ku kz fo 32 33 11 [ft,fq,fr,fl,fp,fm,fh,fk] Tq dr))&&(a6 gk ku kz fo 32 33 11 [gg,ft,fq,fr,fl,fp,fm,fh,fk] Tr dp))&&(a6 jr xv yl gf gx 0x248618a2 9 [] Tu dr)))&&((((a6 vu 53968161798 13660529592 pv 32 32 13 [] Tw dx)&&(a6 gi ju kn fu jt 0x238e3 12 [] Tx dt))&&(a6 gm mg mv ga iu 0x8a2965924 10 [] Ty ek))&&(a6 gm mg mv ga 32 32 10 [fr] Tz dn)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a6 ks wg aa4 fy 2080 2402 10 [] Ua ek)&&(a6 ks wg aa4 fy 32 32 10 [fr] Ub dn))&&(a6 gi ju kn fu 2080 2145 12 [fm] Uc du))&&(a6 sw 55041858626 ty tj 32 32 11 [] Ud ds))&&((((a6 gi ju kn fu 32 32 12 [fj,fm] Ue eu)&&(a6 wu 36515643394 9297338408 0x3ffffffffffff 32 33 8 [] Uf dz))&&(a6 nd xg yj ij 32 32 10 [fq] Uh dw))&&(a6 gi ju kn fu 32 33 12 [4032,fj,fm] Ui dw)))&&((((a6 gi ju kn fu 2080 2146 12 [fj,fm,fk] Uj dn)&&(a6 gi ju kn fu 32 32 12 [fj,fl,fm,fk] Uk ds))&&(a6 gi ju kn fu 2080 2210 12 [4032,fj,fl,fm,fk] Ul dq))&&(a6 gi ju kn fu 32 32 12 [4032,fj,fl,fm,fh,fk] Um dm)))&&((((a6 gi ju kn fu 32 32 12 [4032,fq,fj,fl,fm,fh,fk] Un dv)&&(a6 gi ju kn fu 32 33 12 [4032,ft,fq,fj,fl,fm,fh,fk] Uo dx))&&(a6 gi ju kn fu 32 34 12 [4032,ft,fq,fr,fj,fl,fm,fh,fk] Up dp))&&(a6 gi ju kn fu 32 34 12 [63,4032,ft,fq,fr,fj,fl,fm,fh,fk] Uq dr)))=AC:=by decide +kernel
lemma s0:U jg du 6:=e4 (N (J qF)) a5 (J (J q1))
lemma s1:U jg dr 6:=Y (N (J qG)) s0
lemma i9:U ny dr 6:=Y (O (J qG)) s1
lemma Id:U ac2 dw 6:=Y (N (F qG)) s0
lemma bP:U pu dw 6:=Y (O (F qG)) Id
lemma bQ:U jj dr 6:=Y (N (G qG)) bP
lemma bS:U jj dt 6:=Y (O (G qG)) bQ
lemma bT:U kv dt 6:=Y (N (E qG)) bS
lemma Ie:U iz dt 6:=Y (O (E qG)) bT
lemma bU:U xk dt 6:=Y (N (J qH)) Ie
lemma Hi:U mi dq 6:=Y (O (J qH)) bU
lemma Hj:U kc dq 6:=Y (N (F qH)) Hi
lemma Ao:U kc dm 6:=Y (O (F qH)) Hj
lemma L7:U ir dm 6:=Y (N (G qH)) Ao
lemma aQ:U ja dr 6:=Y (O (G qH)) L7
lemma Hk:U jp dr 9:=e4 (O (J qF)) (I i9 (I aQ (I (Y (N (E qH)) bQ) a5))) (F (J q1))
lemma Hl:U io dp 9:=Y (O (E qH)) Hk
lemma aR:U mr dp 9:=Y (N (J qI)) Hl
lemma L8:U mr dn 9:=Y (O (J qI)) aR
lemma Ap:U nx dy 9:=Y (N (F qI)) L8
lemma aS:U io dy 9:=Y (O (F qI)) Ap
lemma aT:U oa dr 9:=Y (N (G qI)) L8
lemma aU:U vz dt 9:=Y (O (G qI)) aT
lemma aV:U oa dy 9:=Y (N (E qI)) aU
lemma Hm:U jp dy 9:=Y (O (E qI)) aV
lemma aW:U ta dx 4:=e4 (N (F qF)) a5 (G (J q1))
lemma aX:c7 s9 3:=x7 (O (F qF)) a5 (E (J q1))
lemma Aq:U rg ds 6:=Y (N (J qJ)) (e4 (N (G qF)) (I aW (I (a4 4063 aX) a5)) (J (F q1)))
lemma S4:U ot ds 6:=Y (O (J qJ)) Aq
lemma Ar:U ur dp 6:=Y (N (F qJ)) S4
lemma As:c7 nn 5:=x7 (O (G qF)) a5 (F (F q1))
lemma S5:c7 ny 5:=d5 (Y (O (F qJ)) (a9 As))
lemma C7:c7 jg 5:=d5 (Y (N (G qJ)) (a9 S5))
lemma A5:c7 ix 5:=d5 (Y (O (G qJ)) (a9 C7))
lemma At:c7 45771 5:=d5 (Y (N (E qJ)) (a9 A5))
lemma Hn:c7 mi 5:=d5 (Y (O (E qJ)) (a9 At))
lemma Au:c7 kc 5:=d5 (Y (N (J pE)) (a9 Hn))
lemma L9:c7 mt 5:=d5 (Y (O (J pE)) (a9 Au))
lemma C8:c7 ir 5:=d5 (Y (N (F pE)) (a9 L9))
lemma aY:U ml dq 4:=e4 (N (E qF)) a5 (G (F q1))
lemma S6:U iq dq 4:=Y (O (F pE)) aY
lemma Ho:U ss dr 4:=Y (N (G pE)) S6
lemma M0:U ss ds 4:=Y (O (G pE)) Ho
lemma aZ:U 104000 dr 4:=Y (N (E pE)) M0
lemma bA:U 57358 dr 4:=Y (O (E pE)) aZ
lemma Hp:U ut dr 4:=Y (N (J pF)) bA
lemma Av:U ut dp 4:=Y (O (J pF)) Hp
lemma Hq:U su dp 6:=Y (N (F pF)) L7
lemma S7:U jo dp 6:=Y (O (F pF)) Ao
lemma Hr:U ip dp 6:=Y (N (G pF)) S7
lemma Hs:U jm dp 6:=Y (O (G pF)) Hr
lemma Ht:U vi dn 4:=Y (O (E pF)) (Y (N (E pF)) (e4 (O (E qF)) a5 (E (F q1))))
lemma A6:U mu dm 4:=Y (N (J pG)) Ht
lemma bB:U rb dr 4:=Y (N (F pG)) (Y (O (J pG)) A6)
lemma bC:U rb dm 4:=Y (O (F pG)) bB
lemma bD:U sx dp 4:=Y (N (G pG)) bC
lemma Aw:U il dp 8:=e4 (b9 (J nY) (J (J nE))) (I Hq (I Hs (I bD a5))) (J (G q1))
lemma Hu:U 149796 ds 4:=Y (N (E pG)) (Y (O (G pG)) aW)
lemma bE:U aa9 dr 4:=Y (O (E pG)) Hu
lemma bF:U ab0 dp 4:=Y (N (J mO)) bE
lemma bG:U ic dp 9:=e4 (b9 (F nY) (F (J nE))) (I Ar (I (a4 4094 C8) (I (a4 4094 L9) (I Av (I Aw (I bF a5)))))) (F (G q1))
lemma bH:U ic dq 9:=Y (O (J mO)) bG
lemma Ax:U gq dq 9:=Y (N (F mO)) bH
lemma M1:U kd eb 7:=e4 (N (J qK)) (I (b6 nZ A6) a5) (G (G q1))
lemma M2:U pa eb 7:=Y (O (G mO)) M1
lemma bI:U pa eg 7:=Y (N (E mO)) M2
lemma Ay:U lu dp 4:=Y (O (E mO)) Ho
lemma Hv:U ui dp 4:=Y (N (J qC)) Ay
lemma Hw:U uj du 4:=Y (O (J qC)) Hv
lemma Hx:U lz du 4:=Y (N (F qC)) Hw
lemma bJ:U lj ei 6:=Y (N (G qC)) (e4 (O (J qK)) (I (b6 (O (F qC)) Hx) a5) (J (E q1)))
lemma Az:U 20805 du 4:=Y (O (G qC)) Hw
lemma H4:U lc du 4:=Y (N (E qC)) Az
lemma Ba:U km ei 8:=e4 (N (F qK)) (I bJ (I (b6 mY S4) (I (b6 mL H4) (I (b6 mL Az) a5)))) (F (E q1))
lemma Hy:c7 pb 5:=x7 (O (F qK)) a5 (E (E q1))
lemma bK:c7 uk 5:=d5 (Y (O (F qD)) (a9 Hy))
lemma bM:c7 tz 5:=d5 (Y (N (G qD)) (a9 bK))
lemma E8:c7 ii 5:=d5 (Y (O (G qD)) (a9 bM))
lemma Hz:c7 kx 5:=d5 (Y (N (E qD)) (a9 E8))
lemma M3:c7 jo 5:=d5 (Y (O (E qD)) (a9 A5))
lemma y8:c7 kh 5:=d5 (Y (N (J pH)) (a9 M3))
lemma x0:c7 ja 5:=d5 (Y (O (J pH)) (a9 y8))
lemma E9:c7 jk 7:=x7 (N (G qK)) (I Hz (I x0 (I C8 (I E8 a5)))) (N (J u0))
lemma Ia:c7 tg 7:=d5 (Y (N (F pH)) (a9 E9))
lemma Ib:c7 s8 7:=d5 (Y (O (F pH)) (a9 Ia))
lemma Ic:c7 162279 7:=d5 (Y (N (G pH)) (a9 Ib))
lemma bN:c7 95703 7:=d5 (Y (O (G pH)) (a9 Ic))
set_option maxHeartbeats 0 in
lemma q35:a6 ic vq vs fw jn 0x8e48648e4922 9 [fj,fl] aP dr=AC:=by decide +kernel
lemma Ut:U ic dr 9:=k7 (d4 fl (N (J nS)) (c6 (b9 (F nY) (G (J nE))) (I bI a5) (E (G q1))) (d0 rT (d4 fj (N (E pH)) (c6 (b9 (F nY) (E (J nE))) (I (Y (O (J qD)) Ba) a5) (G (E q1))) (d0 (O (E pH)) (c6 (b9 (F nY) (J (F nE))) (I (Y (N (F qD)) S4) (I Hp (I bB (I (a4 4091 C8) (I Ho (I (a4 4091 bN) (I bE (I (a4 4091 L9) a5)))))))) q35)))))
lemma Ed:U gq dp 9:=Y (N (F nS)) Ut
lemma Uu:U gq dn 9:=Y (O (F nS)) Ed
lemma Ee:U ix dn 6:=Y (N (E nS)) L7
lemma J8:U kl dn 6:=Y (O (E nS)) Ee
lemma Ef:U jm dn 6:=Y (N (J mV)) J8
set_option maxHeartbeats 0 in
lemma jM:a6 il vr yq gw 32 33 8 [63,gg,fq] Lf dn=AC:=by decide +kernel
lemma Eg:U il dn 8:=k7 (d4 63 sO (n0 [] (b6 sP Aw)) (d0 (N (E mV)) (d4 gg sQ (c6 (b9 (J nY) (F (F nE))) (I bI a5) (N (O (J u0)))) (d0 (N (G mV)) (d4 fq sR (c6 (b9 (J nY) (G (F nE))) (I M2 a5) (O (O (J u0)))) (d0 (N (F mV)) (c6 (b9 (J nY) (E (F nE))) (I Ef a5) jM)))))))
lemma G6:U jw dt 8:=Y (O (E mV)) Eg
lemma J9:U ot eh 7:=e4 (O (G qK)) (I (b6 sS M0) a5) (F (F u0))
lemma X6:c7 pu 5:=d5 (Y (O (F rS)) (a9 Au))
lemma X7:c7 uq 4:=x7 (N (E qK)) a5 (E (F u0))
lemma X8:U yi ds 7:=Y (N (G rS)) (e4 (O (E qK)) (I (a4 3839 X6) (I (a4 3839 X7) a5)) (N (G u0)))
lemma X9:U il ds 7:=Y (O (G rS)) X8
lemma Eh:U jw dx 7:=Y (N (E rS)) X9
lemma Ei:U lu dx 4:=Y (O (E rS)) Ay
lemma Y0:U pb dq 6:=Y (N (J pI)) Ar
lemma Uv:U sh dw 6:=Y (O (J pI)) Y0
lemma Y1:U ii dp 6:=Y (N (F pI)) Uv
lemma Uw:U kx dx 6:=Y (O (F pI)) Y1
lemma jN:a6 gq rt rx fw gx 0x238a4863 9 [fl,fp,fm,fh] Ll dx=AC:=by decide +kernel
lemma Ux:U gq dx 9:=k7 (d4 fh (N (F nF)) (n0 [] (b6 oG Ax)) (d0 pM (d4 fl (N (J nF)) (n0 [fh] (b6 mN Uu)) (d0 (O (J nF)) (d4 fm (N (E pI)) (n0 [fl,fh] (b6 sK (e4 (b9 sT (J (G nE))) (I G6 a5) (J (F u0))))) (d0 (O (E pI)) (d4 fp (N (G pI)) (c6 (b9 sT (F (G nE))) (I (Y (N (F rS)) J9) a5) (G (F u0))) (d0 (O (G pI)) (c6 (b9 sT (G (G nE))) (I (a4 4063 x0) (I Eh (I Ei (I Uw (I (a4 4063 Hn) a5))))) jN)))))))))
lemma Y2:U ic ds 9:=Y (N (G nF)) Ux
lemma Ej:U it dq 6:=Y (O (E nF)) (Y (N (E nF)) Y0)
lemma Y3:U jz dq 6:=Y (N (J qL)) Ej
lemma Ek:c7 so 7:=d5 (Y (O (J qL)) (a9 bN))
lemma Y4:c7 km 7:=d5 (Y (N (F qL)) (a9 Ek))
lemma K0:c7 lv 7:=d5 (Y (O (F qL)) (a9 Y4))
lemma Uy:U li dr 7:=Y (N (G qL)) (e4 (N (J qM)) (I Y1 a5) (N (O (G u0))))
lemma Q0:U pt dn 7:=Y (O (G qL)) Uy
lemma Uz:U xl dq 7:=Y (N (E qL)) Q0
lemma Va:U aa8 dm 4:=Y (O (E qL)) bC
lemma El:U vn dq 4:=Y (N (J qN)) Va
lemma Y5:U pn dq 9:=e4 (O (J qM)) (I Hj (I Hi (I Y3 (I (a4 3071 K0) (I Uz (I El a5)))))) (O (O (G u0)))
lemma Y6:U ji dy 9:=Y (O (J qN)) Y5
lemma Vb:U F1 dy 9:=Y (N (F qN)) Y6
lemma Vc:U mw dy 9:=Y (O (F qN)) Vb
lemma Em:U kp dp 6:=Y (N (G qN)) Ar
lemma En:U jh dp 8:=e4 (N (F qM)) (I Ar (I Em (I Av (I Hv a5)))) (J (E u0))
lemma Vd:U oq dn 8:=Y (O (G qN)) En
lemma Ve:c7 ld 5:=x7 (O (F qM)) a5 (F (E u0))
lemma Eo:c7 vt 4:=d5 (Y (O (E qN)) (a9 X7))
lemma Ep:c7 ug 4:=d5 (Y (N (J qO)) (a9 X7))
lemma Q1:c7 re 4:=d5 (Y (O (J qO)) (a9 Ep))
lemma Eq:c7 uf 4:=d5 (Y (N (F qO)) (a9 Q1))
lemma Q2:c7 ow 6:=x7 (N (G qM)) (I Ve (I Eo (I Eq (I Q1 a5)))) (G (E u0))
lemma Vf:U oj dq 6:=Y (N (G qO)) Y0
lemma Vg:U oj dr 6:=Y (O (G qO)) Vf
lemma Er:U nm dr 6:=Y (N (E qO)) Vg
set_option maxHeartbeats 0 in
lemma jO:a6 oq yx 12884910089 gw ia uw 8 [] Ls dr=AC:=by decide +kernel
lemma Es:U jy dx 8:=Y (N (J oH)) (e4 (N (E qM)) (I (Y (O (E qO)) Er) (I Er (I Hp (I bA a5)))) jO)
lemma Et:U jh du 8:=Y (O (J oH)) Es
lemma Vh:U fx dy 9:=e4 (b9 oI (E (G nE))) (I (Y (N (F oH)) Ee) (I (Y (O (F oH)) Vd) (I (a4 3839 x0) a5))) (J (J q2))
lemma Vi:U fx dx 9:=e4 (b9 oI (J (E nE))) (I Es a5) (F (J q2))
lemma K1:U lq dt 8:=Y (O (G oH)) G6
lemma Eu:U nl dv 8:=Y (N (E oH)) K1
lemma Vj:U oy dm 8:=Y (O (E oH)) Eu
lemma Y7:U od dm 8:=Y (N (J pJ)) Vj
lemma Vk:U fx dm 9:=e4 (b9 oI (F (E nE))) (I Y7 a5) (G (J q2))
lemma Vl:U 7987230 dq 8:=Y (O (J pJ)) Aw
lemma Vm:U nl dw 8:=Y (N (F pJ)) Vl
lemma Ev:U zg dw 8:=Y (O (F pJ)) Vm
lemma Ew:U oy dq 8:=Y (N (G pJ)) Ev
lemma Vn:U od dq 8:=Y (O (G pJ)) Ew
lemma Vo:U rg dy 6:=Y (N (E pJ)) Aq
lemma Ex:U ur du 6:=Y (O (E pJ)) Vo
lemma Ey:U kp du 6:=Y (N (J mZ)) Ex
lemma Ez:U ii dq 6:=Y (O (J mZ)) Ey
lemma Fa:U fx dq 9:=e4 (b9 oI (G (E nE))) (I Vn (I Y3 (I Ez (I S6 a5)))) (E (J q2))
lemma Fb:U ml dn 4:=Y (O (F mZ)) aY
lemma Vp:U nt dn 4:=Y (N (G mZ)) Fb
lemma Q3:U lz dn 4:=Y (O (G mZ)) Vp
lemma Vq:U ld ej 7:=e4 (O (E qM)) (I (b6 (N sU) Q3) (I (b6 sP Av) a5)) (J (F q2))
set_option maxHeartbeats 0 in
lemma jP:a6 fx mj nf gf la 0x228a4924923 9 [fl,fh] Lz dp=AC:=by decide +kernel
lemma Y8:U fx dp 9:=k7 (d4 fh sV (n0 [] (b6 rU Fa)) (d0 pM (d4 fl (O sU) (c6 (b9 oI (E (E nE))) (I Vq a5) (F (F q2))) (d0 (O (J nF)) (c6 (b9 oI (J (J nG))) (I (a4 4094 L9) (I Ay (I Hv (I Av (I bD (I Y1 (I Hr a5))))))) jP)))))
lemma Vr:U fx dr 9:=Y (O (J nV)) Y8
lemma Vs:U xy dn 4:=Y (O (F nV)) Vp
lemma G7:U iq dn 4:=Y (N (G nV)) Vs
set_option maxHeartbeats 0 in
lemma jQ:a6 fx mj nf gf gx 0x229248e1 9 [63,gg,fq,fr] Ma dn=AC:=by decide +kernel
lemma Vt:U fx dn 9:=k7 (d4 fr (N rV) (n0 [] (b6 rW Vi)) (d0 (O rV) (d4 fq sR (n0 [fr] (b6 nZ Vk)) (d0 (O (E nV)) (d4 gg sQ (n0 [fq,fr] (b6 (N (F nV)) Vr)) (d0 (N (E nV)) (d4 63 sO (n0 [gg,fq,fr] (b6 sP Y8)) (d0 (O (G nV)) (c6 (b9 oI (F (J nG))) (I (a4 3967 E9) (I (a4 3967 C8) (I G7 (I Q3 (I (a4 3967 Q2) a5))))) jQ)))))))))
lemma Vu:U fx du 9:=Y (N (F nH)) Vt
lemma Vv:c7 xt 3:=d5 (Y (O (F nH)) (a9 aX))
lemma Y9:c7 ua 3:=d5 (Y (O (G nH)) (a9 (d5 (Y (N (G nH)) (a9 Vv)))))
lemma Z0:c7 rp 3:=d5 (Y (N (E nH)) (a9 Y9))
set_option maxHeartbeats 0 in
lemma jR:a6 fx mj nf gf sc 0x9659248a39238e1 9 [63,gg,fq,fr,fj,fp,fh] Mb dn=AC:=by decide +kernel
lemma Fc:c7 jz 5:=d5 (Y (O (E nH)) (a9 E8))
lemma Q4:c7 lj 5:=d5 (Y (N (J mT)) (a9 Fc))
lemma Fd:c7 ot 5:=d5 (Y (O (J mT)) (a9 Q4))
lemma Vw:c7 xr 5:=d5 (Y (N (F mT)) (a9 Fd))
lemma y5:c7 ip 5:=d5 (Y (O (F mT)) (a9 y8))
set_option maxHeartbeats 0 in
lemma jS:a6 fx mj nf gf mm yf 9 [63,gg,fq,fr,fj,fl,fp,fh] Mc a3=AC:=by decide +kernel
lemma Fe:c7 fx 9:=d5 (k7 (d4 fp rX (n0 [] Vh) (d0 (O (F mQ)) (d4 fj oA (n0 [fp] Vu) (d0 (O (J mQ)) (d4 fh nR (n0 [fj,fp] Fa) (d0 (O (E mK)) (d4 63 pN (n0 [fj,fp,fh] Y8) (d0 (O (G mK)) (d4 gg rY (n0 [63,fj,fp,fh] Vr) (d0 (O (F mK)) (d4 fq rZ (n0 [63,gg,fj,fp,fh] Vk) (d0 (O (J mK)) (d4 fr pO (n0 [63,gg,fq,fj,fp,fh] Vi) (d0 (O (E mT)) (d4 fl oJ (c6 (b9 oI (G (J nG))) (I (a4 3967 E9) (I (a4 3967 C8) (I (a4 3967 Hz) (I (a4 3967 Eq) (I (a4 3967 x0) (I (a4 3967 Q2) (I G7 (I Q3 (I (a4 3967 Y9) (I (a4 3967 Z0) a5)))))))))) jR) (d0 (O (G mT)) (c6 (b9 oI (E (J nG))) (I (a9 E9) (I (a9 C8) (I (a9 Hz) (I (a9 K0) (I (a9 Q1) (I (a9 Eq) (I (a9 Eo) (I (a9 Vw) (I (a9 y5) (I (a9 x0) (I (a9 Ve) (I (a9 Q2) (I (a9 L9) (I (a9 E8) (I (a9 Fc) (I (a9 Y9) (I (a9 Z0) (I (a9 Vv) a5)))))))))))))))))) jS))))))))))))))))))
lemma Vx:U ol dp 9:=e4 (N (J qP)) (I Hq (I (a4 4094 Vw) (I (a4 4094 Fd) (I En (I Ay a5))))) (J (G q2))
lemma Ff:c7 gh 10:=d5 (k7 (d4 fj oA (c6 (b9 nT (J (F nG))) (I Et (I (a4 4031 Fe) a5)) (G (F q2))) (d0 sA (d4 fl oJ (c6 (b9 nT (F (F nG))) (I Eg (I Vt a5)) (E (F q2))) (d0 (O sL) (d4 fp rX (c6 (b9 nT (G (F nG))) (I (Y (N (G mQ)) Vx) (I Vh a5)) (F (G q2))) (d0 (N sL) (d4 fh nR (c6 (b9 nT (E (F nG))) (I bH (I Fa a5)) (G (G q2))) (d0 (O (E mQ)) (d4 4032 sW (c6 (b9 nT (J (G nG))) (I Y2 a5) (E (G q2))) (d0 (N (E mQ)) (c6 (b9 nT (F (G nG))) (I (a9 Fe) a5) (J (E q2))))))))))))))
lemma Vy:U nn dy 6:=Y (N (G mW)) s0
lemma Fg:U vg dy 6:=Y (O (G mW)) Vy
lemma Z1:c7 nj 7:=d5 (Y (N (E mW)) (a9 K0))
lemma Vz:U tz dq 6:=Y (O (E mW)) Y0
lemma Wa:U mx dn 7:=e4 (O (J qP)) (I J8 (I G7 a5)) (G (E q2))
lemma Z2:U ln dn 7:=Y (N (J qQ)) Wa
set_option maxHeartbeats 0 in
lemma jT:a6 jl vp vk gf iu 0x8a28a28a2 8 [fj,fh] Mn a3=AC:=by decide +kernel
lemma Fh:c7 jl 8:=d5 (k7 (d4 fh nR (c6 (b9 (J mH) (G (G nG))) (I Vz (I (a4 3071 Q4) a5)) (F (E q2))) (d0 pM (d4 fj oA (c6 (b9 (J mH) (E (G nG))) (I (Y (O (J qQ)) Z2) a5) (E (E q2))) (d0 (N (F qQ)) (c6 (b9 (J mH) (J (E nG))) (I (a9 bK) (I (a9 S5) (I (a9 Q4) (I (a9 As) (I (a9 C7) (I (a9 bM) a5)))))) jT))))))
lemma K2:c7 py 8:=d5 (Y (O (F qQ)) (a9 Fh))
lemma E5:c7 iy 8:=d5 (Y (N (G qQ)) (a9 K2))
lemma Wb:c7 ll 8:=d5 (Y (O (G qQ)) (a9 E5))
lemma G8:c7 jd 8:=d5 (Y (N (E qQ)) (a9 Wb))
set_option maxHeartbeats 0 in
lemma jU:a6 gu mf ns gb zn zi 13 [] Mo dy=AC:=by decide +kernel
lemma K3:U gu dy 13:=e4 (b9 sM (F (E nG))) (I aS (I Ap (I Hm (I (Y (O (G nF)) Y2) (I Vc (I Vb (I (Y (O (F qO)) (e4 (O (G qM)) (I Vd (I (Y (N (E qN)) Q0) (I Q0 (I (a4 3967 Q2) a5)))) (E (E u0)))) (I Y6 (I aV (I (a4 3839 (d5 (Y (O (F mW)) (a9 Ff)))) (I (a4 3839 Ff) (I Fg (I Vo (I (a4 3839 Z1) (I (a4 3839 Ia) (I (a4 3839 G8) a5)))))))))))))))) jU
lemma Fi:U jx dp 9:=e4 (N (F qP)) (I Y1 (I Em (I Hs (I Hr a5)))) (J (J q3))
lemma Q5:U zd ds 4:=Y (O (J pP)) A6
lemma Z3:U um ds 4:=Y (N (F pP)) Q5
lemma Wc:U yp dp 4:=Y (O (F pP)) Z3
set_option maxHeartbeats 0 in
lemma jV:a6 gh kk lf gr pw 0x9a68e39248618618a2 11 [] Mq dp=AC:=by decide +kernel
lemma Fj:U gh dp 11:=e4 (b9 nT (G (E nG))) (I En (I Aw (I Vx (I bG (I Fi (I Y8 (I Em (I Hs (I (a4 4094 Y4) (I (a4 4094 Ia) (I bF (I Wc a5)))))))))))) jV
lemma E6:c7 jm 5:=d5 (Y (O (F oK)) (a9 y5))
lemma Q6:c7 uo 5:=d5 (Y (N (G oK)) (a9 E6))
lemma G9:c7 sn 5:=d5 (Y (O (G oK)) (a9 Q6))
lemma Z4:c7 sk 5:=d5 (Y (N (E oK)) (a9 G9))
lemma Z5:c7 sp 5:=d5 (Y (O (E oK)) (a9 Z4))
lemma Z6:c7 rq 5:=d5 (Y (N (J qR)) (a9 Z5))
lemma Q7:c7 pm 5:=d5 (Y (O (J qR)) (a9 Z6))
lemma Wd:U io ed 8:=e4 (O (F qP)) (I (a4 3999 Q7) (I (a4 3999 y5) a5)) (F (J q3))
lemma jW:a6 mx wk aa5 gw 2080 2275 8 [] Ms ek=AC:=by decide +kernel
lemma We:U wm ed 8:=Y (O (F qR)) (e4 (N (G qP)) (I (b6 mN G7) (I (b6 mN Vs) a5)) jW)
lemma jX:a6 kr 52894388228 4917231665 fy la 0x218628a58a5 11 [] Mv ed=AC:=by decide +kernel
lemma Wf:U zz ei 11:=Y (N (G qR)) (e4 (O (E qP)) (I (a4 3999 y5) (I (Y (N (F oK)) Ba) (I (a4 3999 Q7) (I (Y (N (F qR)) Ba) (I Wd (I (e4 (O (G qP)) (I We a5) (G (J q3))) (I (e4 (N (E qP)) (I We a5) (E (J q3))) a5))))))) jX)
lemma Wg:U yd ec 7:=Y (N (E qR)) (e4 (N (J qS)) a5 (F (F q3)))
lemma Wh:U th ey 7:=e4 (O (J qS)) (I (a4 3831 X7) a5) (G (F q3))
lemma Wi:U ve dp 6:=e4 (N (F qS)) (I (a4 4094 C8) a5) (E (F q3))
lemma Wj:U zy ds 6:=Y (N (F oL)) Wi
lemma Z7:U tu dv 6:=Y (O (F oL)) Wj
lemma Wk:U zv ds 6:=Y (N (G oL)) Z7
lemma Fk:c7 s5 3:=d5 (Y (O (G oL)) (a9 (x7 (O (F qS)) a5 (J (G q3)))))
lemma K4:c7 ra 3:=d5 (Y (N (E oL)) (a9 Fk))
set_option maxHeartbeats 0 in
lemma jY:a6 kq ab2 St ga gx 0x268e28a2 10 [] Nb ee=AC:=by decide +kernel
lemma Fl:U 153920 ds 4:=Y (N (F pQ)) M0
lemma Wl:U sg dv 4:=Y (N (G pQ)) (Y (O (F pQ)) Wc)
lemma Fm:U vl ds 4:=Y (O (G pQ)) Wl
lemma Wm:U vf eh 8:=e4 (N (G qS)) (I (b6 sX Vy) (I (b6 sS Fl) (I (b6 sS M0) (I (b6 sS Fm) a5)))) (G (G q3))
lemma K5:c7 kl 5:=d5 (Y (N (J qT)) (a9 A5))
lemma Wn:U aa3 ds 4:=Y (O (J qT)) Fm
lemma Wo:U 116508 en 7:=e4 (O (E qS)) a5 (G (E q3))
lemma Z8:U 91542 en 7:=Y (N (F qT)) Wo
lemma Fn:U 158118 eu 7:=Y (O (F qT)) Z8
lemma Wp:U ms ds 7:=e4 (N (J qU)) (I Aq a5) (E (E q3))
set_option maxHeartbeats 0 in
lemma jZ:a6 xh 37580970050 139425 gw 0 0 7 [] Nk dx=AC:=by decide +kernel
lemma Fo:U ln dx 7:=Y (N (G qT)) (e4 (O (J qU)) a5 jZ)
lemma Wq:U sf ds 7:=Y (O (G qT)) Fo
lemma Fp:U tv ds 8:=e4 (N (F qU)) (I Wq a5) (N (J t0))
lemma Wr:U 74898 ds 4:=Y (N (E qT)) A6
lemma Ws:U ul ds 7:=Y (O (E qT)) X8
lemma Fq:c7 s4 4:=d5 (Y (N (F qV)) (a9 (d5 (Y (O (J qV)) (a9 (d5 (Y (N (J qV)) (a9 Eo))))))))
lemma Fr:c7 ti 4:=d5 (Y (O (F qV)) (a9 Fq))
lemma Fs:c7 te 4:=d5 (Y (N (G qV)) (a9 Fr))
lemma Q8:c7 pf 4:=d5 (Y (O (G qV)) (a9 Fs))
lemma K6:c7 oh 4:=d5 (Y (N (E qV)) (a9 Fs))
lemma Wt:U lk dx 8:=e4 (O (F qU)) (I Fo (I (a4 4063 Q8) (I (a4 4063 K6) (I (a4 4063 Fs) a5)))) (N (O (J t0)))
lemma Wu:U np ds 8:=Y (O (E qV)) Wt
set_option maxHeartbeats 0 in
lemma kA:a6 iw ab3 ty ga mb 0x218628a58a5964924 10 [] Nn ds=AC:=by decide +kernel
lemma Q9:U iw ds 10:=e4 (N (G qU)) (I (a4 4093 K5) (I (a4 4093 G9) (I (a4 4093 Q6) (I Z3 (I Wr (I X9 (I Q5 (I Ws (I X8 (I Fp (I Wu a5))))))))))) kA
set_option maxHeartbeats 0 in
lemma kB:a6 gz oi ox fo nr zu 12 [fj,fl,fp] No eu=AC:=by decide +kernel
lemma Z9:c7 ub 5:=d5 (Y (O (F pR)) (a9 y5))
set_option maxHeartbeats 0 in
lemma kC:a6 gz oi ox fo gx 0x229219a6 12 [fj,fl,fp,fk] Nq en=AC:=by decide +kernel
lemma K7:c7 su 5:=d5 (Y (N (E pR)) (a9 At))
lemma Wv:U mt ea 7:=Y (O (J pS)) Wo
lemma Ww:U jo er 7:=Y (N (F pS)) Wv
lemma Wx:U 10117158 dw 6:=Y (O (F pS)) Id
lemma Ft:U ix ej 7:=Y (N (E pS)) Fn
lemma Wy:U ix dp 6:=Y (O (E pS)) S7
lemma kD:a6 ik ud tx gv jt 0x228a2 9 [fl,fp,fh,fk] Nv dp=AC:=by decide +kernel
lemma Wz:U ik dp 9:=k7 (d4 fh sV (c6 (b9 pT (G (F nI))) (I (b6 (N (J pS)) S7) (I (b6 rU (Y (O (E pR)) L7)) a5)) (J (F t0))) (d0 pM (d4 fp (O (F pU)) (c6 (b9 pT (E (F nI))) (I Ww a5) (F (F t0))) (d0 (N (G pU)) (d4 fk (O (J pU)) (c6 (b9 pT (J (G nI))) (I (b6 (N (G pS)) S7) (I (b6 (O (G pS)) Wx) a5)) (G (F t0))) (d0 (N (F pU)) (d4 fl (O sU) (c6 (b9 pT (F (G nI))) (I Ft a5) (E (F t0))) (d0 (N (J pU)) (c6 (b9 pT (G (G nI))) (I S7 (I Wy (I Wi a5))) kD)))))))))
lemma Fu:U ke dr 9:=Y (O (G pU)) Wz
lemma Xa:U ke dq 9:=Y (N (E pU)) Fu
lemma Xb:U ik dv 9:=Y (O (E pU)) Xa
lemma Xc:U zx ds 9:=Y (N (J oM)) Xb
lemma Fv:c7 ac1 7:=d5 (Y (O (J oM)) (a9 Ek))
abbrev jA:=m7 gz oi Nw ds
abbrev jD:=E3 gz oi ox fo im
abbrev Dy:=t8 fo im sr 12 [fj,fl,fp,fh,fk] gz jA
abbrev Dt:=Dy.flatMap (fun s=>t9 gz fo im 11 (AC,s))
abbrev Dg:=X3 gz oi ox fo im 11
set_option maxHeartbeats 0 in
lemma iC:(Dt.take 13).all (Dg)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iD:(Dt.drop 13).all (Dg)=AC:=by decide +kernel
lemma iW:Dt.all (Dg)=AC:=Bb iC iD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kE:Dy.all (jD 12)=AC:=T7 gz oi ox fo im 9 Dy (by decide +kernel) iW
lemma R0:U gz ds 12:=k7 (d4 fj (O (J qW)) (c6 (b9 sN (E (E nG))) (I Wf a5) (J (F q3))) (d0 sA (d4 fl (N (J qW)) (c6 (b9 sN (F (J nI))) (I (b6 nJ (Y (O (G qR)) K1)) (I (b6 nJ Eg) (I (b6 nJ L8) (I (Y (N (J pQ)) (e4 (b9 (G mH) (J (J nI))) (I (Y (O (E qR)) Wg) (I (Y (N (J oL)) Wh) (I (Y (O (J oL)) Wh) (I (b6 sB Wk) (I (a4 3965 K4) a5))))) jY)) (I (b6 nJ J8) a5))))) (F (G q3))) (d0 (O sL) (d4 fp (O (E oM)) (c6 (b9 sN (G (J nI))) (I Wm (I (e4 (O (G qS)) (I (Y (O (E pQ)) J9) a5) (E (G q3))) (I (e4 (N (E qS)) (I J9 a5) (J (E q3))) (I (b6 sX Ap) (I (b6 sX Fg) a5))))) (F (E q3))) (d0 (N sL) (d4 fk (O (G oM)) (c6 (b9 sN (E (J nI))) (I (b6 q39 Fm) (I (b6 q39 Fl) (I (b6 q39 Q5) (I (a4 2045 K5) (I (b6 q39 Wn) (I (b6 q39 Hu) (I Fn (I (b6 q39 Wp) (I (a4 2045 G9) (I (b6 q39 Fp) (I (b6 q39 Q9) (I (b6 (N (F pR)) (Y (N (J pR)) Uv)) (I (a4 2045 Z4) (I (b6 q39 Ws) (I (b6 q39 Aq) a5))))))))))))))) kB) (d0 (N (E oM)) (d4 fh (O (F oM)) (c6 (b9 sN (F (F nI))) (I (a4 3069 Z9) (I (a4 3069 Z5) (I (b6 sY Q9) (I Z8 (I (e4 (b9 (J mH) (J (F nI))) (I (b6 (N (G pR)) Vz) (I (b6 sY Wq) (I (a4 3069 As) (I (a4 3069 Q4) a5)))) (O (O (J t0)))) a5))))) kC) (d0 sZ (c6 (b9 sN (E (G nI))) (I Wj (I M0 (I Fl (I Q5 (I (a4 4093 K5) (I Z3 (I (a4 4093 K7) (I Wn (I Hu (I Xc (I (a4 4093 Z9) (I S4 (I Y2 (I Wp (I (a4 4093 Ic) (I (a4 4093 Q6) (I X8 (I (a4 4093 G9) (I Fp (I Wu (I Q9 (I (a4 4093 Z4) (I (a4 4093 Fv) (I (Y (N (F oM)) Y2) (I (a4 4093 Fh) a5))))))))))))))))))))))))) kE)))))))))))
set_option maxHeartbeats 0 in
lemma kF:a6 rf oz 4296810497 jb 0 0 8 [] Nx ey=AC:=by decide +kernel
lemma Xd:U jk eb 8:=e4 (N (E qU)) (I (b6 nZ A6) (I (b6 mS G7) (I (b6 nZ L7) (I (a4 3951 x0) a5)))) (J (G t0))
set_option maxHeartbeats 0 in
lemma kG:a6 nh 20405309446 4296876049 gf gx 0x25921862 10 [] Nz ec=AC:=by decide +kernel
lemma Xe:U nh ec 10:=e4 (O (E qU)) (I (Y (N (E qW)) M2) (I (Y (O (E qW)) (e4 (O (G qU)) a5 kF)) (I (Y (N (F qX)) (Y (O (J qX)) Xd)) (I (a4 4023 Z6) (I (a4 4023 Ep) a5))))) kG
set_option maxHeartbeats 0 in
lemma kH:a6 jy 20401115142 4295041041 gw gx 0x259248a1 9 [] Oa ek=AC:=by decide +kernel
lemma Fw:U jy ek 9:=e4 (N (J qY)) (I (Y (N (E qX)) Vq) (I (b6 rW Uw) (I (b6 mN Q3) (I (b6 rW Ei) (I (a4 3935 Z0) a5))))) kH
lemma Xf:U xo du 7:=Y (N (J qZ)) Fo
lemma Xg:U uh du 5:=e4 (O (J qY)) a5 (G (G t0))
set_option maxHeartbeats 0 in
lemma kI:a6 po 20669551680 4412481920 gf gx 0x23924862 9 [] Od ei=AC:=by decide +kernel
lemma Fx:c7 sv 8:=d5 (Y (O (J qZ)) (a9 G8))
lemma Aa:c7 ni 8:=d5 (Y (N (F qZ)) (a9 Fx))
lemma Fy:c7 jx 8:=d5 (Y (O (F qZ)) (a9 Aa))
lemma Xh:U nt ds 4:=e4 (O (F qY)) a5 (E (G t0))
set_option maxHeartbeats 0 in
lemma kJ:a6 gh kk lf gr ov ac6 11 [gg] Of ei=AC:=by decide +kernel
lemma Xi:U jh ed 9:=Y (N (G qZ)) Fw
lemma Fz:U fx ef 10:=Y (O (G qZ)) Xe
lemma Xj:U oo du 4:=Y (O (E qZ)) H4
set_option maxHeartbeats 0 in
lemma kK:a6 gh kk lf gr mm ye 11 [63,4032,gg,fq,fr] Oj du=AC:=by decide +kernel
lemma Xk:U gh du 11:=k7 (d4 gg (N (J rA)) (c6 (b9 nT (J (E nI))) (I (Y (O (E qX)) Fw) a5) (F (G t0))) (d0 (O (J rA)) (d4 4032 (N (E rB)) (c6 (b9 nT (F (E nI))) (I (b6 mL Et) (I Ba (I (e4 (N (F qY)) (I bJ (I (b6 mL Xf) (I (b6 mL H4) (I (b6 mY M0) (I (b6 mL Xg) a5))))) kI) (I (b6 mY S4) (I (b6 mY X9) (I (a4 4029 Fy) (I (b6 mY Xh) (I (b6 mY Z3) (I (a4 4029 K7) (I (b6 mL Ey) (I (b6 mL Ex) (I (b6 mL H4) (I (b6 mL Az) a5))))))))))))) kJ) (d0 (O (E rB)) (d4 fr (N (G rB)) (c6 (b9 nT (G (E nI))) (I (e4 (N (G qY)) (I Xi a5) (J (E t0))) a5) (F (E t0))) (d0 (O (G rB)) (d4 63 (N (F rB)) (n0 [4032,gg,fr] (b6 (O (G qX)) Fj)) (d0 (O (F rB)) (d4 fq (N (J rB)) (c6 (b9 nT (E (E nI))) (I Fz a5) (G (E t0))) (d0 (O (J rB)) (c6 (b9 nT (J (J nK))) (I Et (I (Y (N (E qZ)) Ut) (I Vu (I Ex (I Ey (I (a4 4031 Y4) (I (a4 4031 K0) (I Xf (I Az (I Hw (I Hx (I H4 (I Xj (I (a4 4031 Z9) (I (a4 4031 y5) (I (a4 4031 K7) (I (a4 4031 E6) (I Xg a5)))))))))))))))))) kK)))))))))))
lemma Xl:U ze ee 7:=Y (N (J rC)) M1
set_option maxHeartbeats 0 in
lemma kL:a6 mq ab4 aa0 js la 0x238e58a2965 10 [] Ok ee=AC:=by decide +kernel
lemma Xm:U mq ee 10:=e4 (O (G qY)) (I (b6 sB Q5) (I (b6 sB Wr) (I (Y (O (J rC)) Xl) (I Xl (I (b6 nJ (Y (N (F rC)) Ht)) (I (b6 nJ J8) (I (b6 sB Wk) a5))))))) kL
lemma Xn:U gy ew 10:=Y (O (F rC)) Xm
lemma Ga:U iv dt 9:=Y (O (G rC)) Hm
lemma Ab:U kf dt 6:=Y (N (E rC)) Ie
set_option maxHeartbeats 0 in
lemma kM:a6 mq ab4 aa0 js ia 0x8a28a3 10 [] On eg=AC:=by decide +kernel
lemma R1:c7 pk 3:=d5 (Y (N (E pV)) (a9 K4))
lemma R2:c7 pe 3:=d5 (Y (O (E pV)) (a9 R1))
lemma Gb:c7 s3 3:=d5 (Y (N (J rD)) (a9 R2))
lemma Ac:c7 ry 3:=d5 (Y (O (J rD)) (a9 Gb))
lemma Ad:U lw dm 6:=e4 (O (E qY)) (I (a4 4079 Ac) a5) (G (J q4))
lemma Xo:U se dn 6:=Y (N (F rD)) Ad
set_option maxHeartbeats 0 in
lemma kN:a6 F2 268442690 587407537 gv iu 0x9639638e2 10 [] Oq eb=AC:=by decide +kernel
lemma Gc:U kd el 7:=Y (O (J rE)) M1
set_option maxHeartbeats 0 in
lemma kO:a6 gy uc tw js 32 34 9 [fl,fm,fh,fk] Oz dp=AC:=by decide +kernel
lemma Xp:U gy dp 9:=k7 (d4 fl (O sU) (c6 (b9 tA (G (F nK))) (I Ft a5) (G (F q4))) (d0 rT (d4 fm (O (G rE)) (c6 (b9 tA (E (F nK))) (I (Y (N (J rE)) M1) a5) (E (F q4))) (d0 (N (E rE)) (d4 fh sV (c6 (b9 tA (J (G nK))) (I Gc a5) (J (G q4))) (d0 (N (G rE)) (d4 fk (O (J pU)) (c6 (b9 tA (F (G nK))) (I (Y (N (F rE)) M1) a5) (F (G q4))) (d0 (O (F rE)) (c6 (b9 tA (G (G nK))) (I Wy a5) kO)))))))))
lemma Gd:U gy dn 9:=Y (O (E rE)) Xp
lemma Ge:U lh dt 6:=Y (O (J oU)) s0
set_option maxHeartbeats 0 in
lemma kP:a6 gm mg mv ga jn 0x9249248618a2 11 [63,gg,ft,fq,fr] Pa dt=AC:=by decide +kernel
lemma K8:U gm dt 11:=k7 (d4 ft (N (F oV)) (c6 (b9 nD (F (J nK))) (I Xn a5) (E (E t0))) (d0 (O (F oV)) (d4 fr (N (J oV)) (c6 (b9 nD (G (J nK))) (I (b6 sK K1) (I (b6 sK G6) (I (b6 sK Ga) (I (b6 sK Ab) (I (b6 (O (E rC)) Wt) (I (a4 3551 Q8) a5)))))) (J (J q4))) (d0 (O (J oV)) (d4 63 (N (E oU)) (c6 (b9 nD (E (J nK))) (I (Y (O (G pV)) (Y (N (G pV)) (e4 (N (E qY)) (I (b6 (O (F pV)) J8) (I (Y (N (J pV)) M1) (I (Y (O (J pV)) M2) (I (Y (N (F pV)) M2) a5)))) kM))) a5) (F (J q4))) (d0 (O (E oU)) (d4 fq (N (G oU)) (c6 (b9 nD (J (F nK))) (I (Y (O (F rD)) (e4 (N (J rF)) (I M2 (I (b6 mS Ef) (I (b6 mS J8) (I (b6 nZ A6) (I (b6 mS Xo) (I (b6 mS Ht) a5)))))) kN)) a5) (E (J q4))) (d0 (O (G oU)) (d4 gg (N (F oU)) (c6 (b9 nD (F (F nK))) (I (Y (O (E rD)) (e4 (O (J rF)) (I (Y (N (G rD)) Z8) (I Ww (I (Y (O (G rD)) Fn) (I (b6 (N (E rD)) Fg) a5)))) (J (F q4)))) a5) (F (F q4))) (d0 (O (F oU)) (c6 (b9 nD (E (G nK))) (I K1 (I G6 (I Ga (I (Y (N (J oU)) Gd) (I bS (I bT (I Ge (I Ab a5)))))))) kP)))))))))))
lemma Xq:U vy dt 11:=Y (N (F oN)) K8
lemma kQ:a6 xf 37589356546 925729 jb 0 0 8 [] Pb ff=AC:=by decide +kernel
lemma Xr:U xu ex 8:=Y (O (E oN)) (e4 (N (F rF)) a5 kQ)
lemma Gf:U iq dm 4:=Y (N (F oC)) Xh
lemma Ae:U lc dm 4:=Y (O (F oC)) Gf
lemma Xs:U 8788032 dv 4:=Y (N (G oC)) Ae
lemma Af:U ru dv 4:=Y (O (G oC)) Xs
lemma R3:U og eo 8:=e4 (O (F rF)) (I (b6 (N (E oC)) Af) (I (b6 (O (E oC)) Vf) a5)) (E (G q4))
lemma Gg:U tc ea 8:=Y (N (J oD)) R3
lemma Gh:c7 tf 5:=d5 (Y (N (F oD)) (a9 x0))
lemma E7:c7 iz 5:=d5 (Y (O (F oD)) (a9 Gh))
set_option maxHeartbeats 0 in
lemma kR:a6 gj ky lx fw jt 0x22923 9 [63,gg,fq,fr] Pi dq=AC:=by decide +kernel
lemma Ag:U gj dq 9:=k7 (d4 fq (N tB) (c6 (b9 oO (F (E nK))) (I Gg a5) (J (E q4))) (d0 (O tB) (d4 63 (N (J nA)) (c6 (b9 oO (G (E nK))) (I Gc a5) (F (E q4))) (d0 (O (J nA)) (d4 fr (N (E oD)) (c6 (b9 oO (E (E nK))) (I Xr a5) (G (E q4))) (d0 (O (E oD)) (d4 gg (N (G oD)) (c6 (b9 oO (J (J nL))) (I (Y (O (J oD)) J9) a5) (E (E q4))) (d0 (O (G oD)) (c6 (b9 oO (F (J nL))) (I (a4 3071 E7) (I S6 (I Ej a5))) kR)))))))))
lemma Gi:U vo dq 4:=Y (N (E nA)) A6
lemma Xt:U ir ea 7:=Y (O (E nA)) Z8
lemma Ah:U ro ea 8:=Y (N (J qE)) R3
lemma Xu:U xm ea 8:=Y (O (J qE)) R3
set_option maxHeartbeats 0 in
lemma kS:a6 ib rr rv fy mb 0x259a69249248618a2 11 [63,gg,fq,fr] Pn dq=AC:=by decide +kernel
lemma R4:U ib dq 11:=k7 (d4 fr (N (E oD)) (c6 (b9 tC (J (E nK))) (I (b6 oG Ax) (I (b6 oG Y5) (I (b6 (N (J oC)) Es) (I Xr (I (b6 oG Ez) (I (b6 oG Y3) (I (a4 3039 y5) (I (a4 3039 x0) (I (b6 (N (J oC)) Ei) (I (a4 3039 Z0) a5)))))))))) (G (G q4))) (d0 (O rV) (d4 gg (N (G oD)) (c6 (b9 tC (G (J nL))) (I (Y (O (J oC)) J9) (I (b6 tD Ew) (I (b6 tD Ag) a5))) (J (J q5))) (d0 (O (G qE)) (d4 63 (N (J nA)) (c6 (b9 tC (J (F nL))) (I (e4 (b9 sT (E (J nL))) (I (b6 rU Hi) (I Gc (I (Y (O (G nA)) J9) a5))) (F (J q5))) a5) (G (J q5))) (d0 (N (G qE)) (d4 fq (N tB) (c6 (b9 tC (F (F nL))) (I (b6 nB El) (I (b6 nB Gi) (I Xt (I Wv (I Gg (I Ah (I Xu a5))))))) (E (J q5))) (d0 (O (F qE)) (c6 (b9 tC (G (F nL))) (I Vn (I Ew (I Y5 (I Ag (I Hj (I Ez (I Y3 (I Ej (I El (I Gi (I (a4 3071 E7) a5))))))))))) kS)))))))))
lemma Gj:U tb dq 11:=Y (N (E qE)) R4
lemma R5:U pd dw 11:=Y (O (E qE)) Gj
lemma Xv:U xd dw 7:=Y (O (G rG)) Q0
lemma Xw:U lr dw 7:=Y (N (E rG)) Xv
lemma Xx:U wx dw 7:=Y (O (E rG)) Xw
set_option maxHeartbeats 0 in
lemma kT:a6 jd 53968109574 4934074416 gf ia 0x8e38e1 9 [] Po dz=AC:=by decide +kernel
lemma R6:U jd dz 9:=e4 (N (G rF)) (I (b6 q3c Xx) (I (a4 2031 A5) (I (a4 2031 M3) (I (a4 2031 y8) a5)))) kT
lemma Xy:U iy dz 9:=Y (O (J oW)) R6
lemma H0:c7 lh 5:=d5 (Y (O (F oW)) (a9 C7))
set_option maxHeartbeats 0 in
lemma kU:a6 mo 281067524 741539896 gv gx 0x238e38a2 9 [] Pp dz=AC:=by decide +kernel
lemma Ai:U ik dz 9:=Y (O (G oW)) (e4 (O (G rF)) (I (b6 sC Ao) (I (b6 q3c bP) (I (a4 2031 S5) (I (a4 2031 M3) (I (a4 2031 H0) a5))))) kU)
lemma Xz:c7 nh 9:=d5 (Y (N (E oW)) (a9 Fe))
lemma Gk:c7 s7 9:=d5 (Y (O (E oW)) (a9 Xz))
lemma Ya:c7 wv 6:=d5 (Y (N (J rH)) (a9 (x7 (N (E rF)) (I E8 (I Y9 (I K6 a5))) (J (F q5)))))
lemma R7:c7 lr 6:=d5 (Y (O (J rH)) (a9 Ya))
lemma Aj:c7 rl 6:=d5 (Y (N (F rH)) (a9 R7))
lemma K9:c7 oc 6:=d5 (Y (O (F rH)) (a9 Aj))
lemma Ak:c7 rm 6:=d5 (Y (N (G rH)) (a9 K9))
lemma Yb:U vc dm 6:=e4 (O (E rF)) a5 (F (F q5))
lemma Gl:U vj dw 6:=Y (O (G rH)) Yb
lemma Gm:U vm dw 6:=Y (N (E rH)) Gl
lemma R8:c7 pc 5:=d5 (Y (O (E rH)) (a9 y8))
lemma Gn:c7 ji 8:=x7 (N (F sD)) (I y8 (I R8 (I E9 (I K9 a5)))) (E (F q5))
lemma Go:c7 mw 8:=d5 (Y (N (J rI)) (a9 Gn))
lemma Gp:U vh dm 6:=Y (O (J rI)) Yb
set_option maxHeartbeats 0 in
lemma kV:a6 kg wh yr fy jn 0x8e48e3921861 10 [] Pu dm=AC:=by decide +kernel
lemma Gq:c7 vd 5:=d5 (Y (N (F rI)) (a9 As))
lemma R9:c7 kf 5:=d5 (Y (O (F rI)) (a9 Gq))
lemma Yc:U iv dz 8:=e4 (N (G sD)) (I (a4 2031 R9) (I (a4 2031 H0) (I (a4 2031 R2) a5))) (J (G q5))
lemma Yd:U jp dz 8:=Y (N (G rI)) Yc
set_option maxHeartbeats 0 in
lemma kW:a6 wf 55041871878 4951318577 sq yh yg 12 [] Pw dz=AC:=by decide +kernel
lemma Ye:U kg ef 11:=e4 (N (E sD)) (I Fz a5) (G (G q5))
lemma Yf:U kg eb 11:=Y (N (E rI)) Ye
lemma Yg:U io ea 8:=Y (N (J mX)) Wd
set_option maxHeartbeats 0 in
lemma kX:a6 gm mg mv ga iu 0x925965862 10 [] Qc ea=AC:=by decide +kernel
lemma Yh:c7 wy 7:=d5 (Y (O (G mX)) (a9 Ib))
lemma Yi:c7 pp 7:=d5 (Y (N (E mX)) (a9 E9))
lemma Yj:U gn dn 10:=k7 (d4 63 sO (c6 (b9 oP (F (E nL))) (I Ft a5) (J (J q6))) (d0 (N (E mV)) (d4 gg sQ (c6 (b9 oP (G (E nL))) (I (b6 (N (F nV)) Hk) a5) (F (J q6))) (d0 (N (G mV)) (d4 ft (N (J mR)) (c6 (b9 oP (E (E nL))) (I (b6 pW Xb) a5) (G (J q6))) (d0 (O (J mR)) (d4 fq sR (c6 (b9 oP (J (J nM))) (I (e4 (N (J rJ)) (I Xd a5) (E (J q6))) a5) (J (F q6))) (d0 (O (E mX)) (c6 (b9 oP (F (J nM))) (I (a4 3967 C8) (I G7 (I (a4 3967 Yh) (I Ee (I Fb (I Z2 (I (a4 3967 E9) (I (a4 3967 x0) (I (a4 3967 Yi) a5))))))))) (F (F q6)))))))))))
set_option maxHeartbeats 0 in
lemma kY:a6 gn mh mz fy sj 0x268e4924961863 10 [fl,fp,fh,fk] Qm dm=AC:=by decide +kernel
lemma Gr:U gn dm 10:=k7 (d4 fk sE (c6 (b9 oP (E (G nL))) (I Ai a5) (G (E q5))) (d0 tE (d4 fp tF (c6 (b9 oP (J (E nL))) (I (b6 sF Y6) a5) (E (E q5))) (d0 (O (E mR)) (d4 fl sG (n0 [fp,fk] (b6 mS Yj)) (d0 (O (G mR)) (d4 fh sH (c6 (b9 oP (G (J nM))) (I Xt a5) (G (F q6))) (d0 (O (F mR)) (c6 (b9 oP (E (J nM))) (I L7 (I (a4 4079 G8) (I (a4 4079 Gn) (I A6 (I (a4 4079 E8) (I (a4 4079 x0) (I (a4 4079 y8) (I (a4 4079 K9) (I (a4 4079 R1) a5))))))))) kY)))))))))
lemma Gs:U kr dm 10:=Y (N (F nN)) Gr
lemma Yk:U gc dt 11:=e4 (b9 nW (E (F nM))) (I aU (I Ga a5)) (G (G q6))
lemma Yl:c7 aa7 6:=d5 (Y (N (G nN)) (a9 Ya))
lemma S0:c7 li 6:=d5 (Y (O (G nN)) (a9 Yl))
lemma H1:c7 it 5:=d5 (Y (N (E nN)) (a9 Fc))
lemma S1:U jr dm 8:=e4 (O (J rJ)) (I (a4 4079 S0) (I (a4 4079 E7) (I (a4 4079 H1) (I Ad a5)))) (E (G q6))
lemma Gt:c7 lk 7:=x7 (N (F rJ)) (I A5 (I Q8 (I K6 (I R2 a5)))) (J (E q6))
lemma S2:c7 np 7:=d5 (Y (O (E nN)) (a9 Gt))
lemma Ym:c7 aa1 6:=d5 (Y (N (J oE)) (a9 R7))
set_option maxHeartbeats 0 in
lemma kZ:a6 kq ab2 St ga gx 0x208a1962 9 [] Qt dm=AC:=by decide +kernel
lemma Yn:U kq dm 9:=e4 (b9 (G mH) (J (G nM))) (I (a4 4079 S0) (I (a4 4079 K4) (I (a4 4079 S2) (I (a4 4079 Ym) (I (a4 4079 K2) a5))))) kZ
abbrev jB:=m7 gc jq Qu eb
abbrev jE:=E3 gc jq ko fs gx
abbrev Dz:=t8 fs gx 0x27925862 11 [fm,fh,fk] gc jB
abbrev Du:=Dz.flatMap (fun s=>t9 gc fs gx 10 (AC,s))
abbrev Dh:=X3 gc jq ko fs gx 10
set_option maxHeartbeats 0 in
lemma iE:(Du.take 32).all (Dh)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iF:(Du.drop 32).all (Dh)=AC:=by decide +kernel
lemma iX:Du.all (Dh)=AC:=Bb iE iF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lA:Dz.all (jE 11)=AC:=T7 gc jq ko fs gx 8 Dz (by decide +kernel) iX
set_option maxHeartbeats 0 in
lemma lB:a6 jv 20405326912 8592892544 gf jt 0x24921 9 [] Qv ec=AC:=by decide +kernel
lemma Yo:U jv ec 9:=e4 (O (F rJ)) (I Wg (I (b6 (N (F oE)) (Y (O (J oE)) H4)) (I (b6 (O (F oE)) Af) a5))) lB
lemma Yp:c7 wr 7:=d5 (Y (O (G oE)) (a9 S2))
lemma Yq:U oo dm 4:=Y (N (E oE)) Ae
lemma Yr:U s2 dm 6:=e4 (O (G rJ)) (I (a4 4079 Ac) (I (a4 4079 Gb) (I (a4 4079 Fk) (I (a4 4079 K4) (I (a4 4079 R2) a5))))) (E (E q6))
set_option maxHeartbeats 0 in
lemma lC:a6 gc jq ko fs ov ac5 11 [fj,fl,fm,fh,fk] Qz dm=AC:=by decide +kernel
lemma Ys:U gc dm 11:=k7 (d4 fh sH (c6 (b9 nW (F (F nM))) (I Gg a5) (J (G q6))) (d0 pM (d4 fk sE (c6 (b9 nW (G (F nM))) (I Xy a5) (F (G q6))) (d0 (N (G pX)) (d4 fm (N (F pX)) (n0 [fh,fk] (b6 sI Yk)) (d0 (O (F pX)) (d4 fl sG (c6 (b9 nW (F (G nM))) (I (b6 nZ S1) (I (b6 nZ Yn) (I (a4 3951 E7) (I (b6 mS Xo) (I (a4 3951 K4) a5))))) lA) (d0 (O (J pX)) (d4 fj tG (c6 (b9 nW (G (G nM))) (I (Y (N (G oE)) Yo) a5) (F (E q6))) (d0 (N (J pX)) (c6 (b9 nW (E (G nM))) (I (a4 4079 E5) (I S1 (I Yn (I (e4 (N (G rJ)) (I S1 (I (a4 4079 Gq) (I (a4 4079 R9) (I (a4 4079 Yp) a5)))) (G (E q6))) (I Yq (I (a4 4079 Ym) (I (a4 4079 R7) (I Ad (I (a4 4079 S2) (I Yr (I (a4 4079 K4) (I (a4 4079 Ac) (I (a4 4079 Gb) a5))))))))))))) lC)))))))))))
lemma Yt:U gl dy 11:=e4 (b9 nX (G (E nM))) (I aS (I Ap a5)) (G (J q7))
lemma Yu:c7 yo 6:=d5 (Y (O (E pX)) (a9 Aj))
set_option maxHeartbeats 0 in
lemma lD:a6 gl kt ly fs nr zr 11 [fj,fl,fp,fh,fk] Rf dm=AC:=by decide +kernel
abbrev jC:=m7 gu mf Rh dm
abbrev jF:=E3 gu mf ns gb ig
abbrev Ea:=t8 gb ig si 13 [fj,fl,fp,fh,fk] gu jC
abbrev Dv:=Ea.flatMap (fun s=>t9 gu gb ig 12 (AC,s))
abbrev Di:=X3 gu mf ns gb ig 12
set_option maxHeartbeats 0 in
lemma iG:(Dv.take 9).all (Di)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iH:(Dv.drop 9).all (Di)=AC:=by decide +kernel
lemma iY:Dv.all (Di)=AC:=Bb iG iH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lE:Ea.all (jF 13)=AC:=T7 gu mf ns gb ig 10 Ea (by decide +kernel) iY
lemma xT:Z gu dm 13 [fk]:=d4 fp tF (n0 [fk] (b6 sF K3)) (d0 (O (E mR)) (d4 fl sG (c6 (b9 sM (J (G nL))) (I Yf a5) (E (G q5))) (d0 (O (G mR)) (d4 fj tG (c6 (b9 sM (F (G nL))) (I Ye a5) (J (E q5))) (d0 (N (E rK)) (d4 fh sH (c6 (b9 sM (J (F nM))) (I Ah (I Xu (I (Y (O (F mX)) (e4 (b9 nD (G (G nL))) (I (Y (O (E rI)) (e4 (O (E sD)) (I (b6 nB S6) a5) (F (E q5)))) (I (Y (O (J mX)) Yg) (I (b6 sJ A6) (I (b6 nB S6) (I (b6 sJ Va) (I (a4 3055 E7) a5)))))) kX)) (I (b6 sJ Gs) (I (b6 sJ Gr) (I Yg (I (b6 nB Gi) (I (a4 3055 Z9) a5)))))))) (E (F q6))) (d0 sZ (c6 (b9 sM (G (J nO))) (I Y7 (I Gs (I (Y (O (F nN)) Gr) (I (Y (O (G pX)) Ys) (I (k7 (d4 fj tG (c6 (b9 nX (J (E nM))) (I (Y (N (E pX)) R6) a5) (J (J q7))) (d0 sA (d4 fl sG (c6 (b9 nX (F (E nM))) (I (b6 mS L8) a5) (F (J q7))) (d0 (O sL) (d4 fp tF (n0 [fj,fl] (b6 sF Yt)) (d0 (N sL) (d4 fk sE (c6 (b9 nX (E (E nM))) (I R6 a5) (E (J q7))) (d0 (N (E oM)) (d4 fh sH (c6 (b9 nX (J (J nO))) (I Ah a5) (J (F q7))) (d0 sZ (c6 (b9 nX (F (J nO))) (I Gf (I (a4 4079 K5) (I (a4 4079 E6) (I (a4 4079 Aj) (I (a4 4079 y8) (I (a4 4079 Fx) (I (a4 4079 Yu) (I (a4 4079 y5) (I (a4 4079 Fy) (I (a4 4079 A5) (I (a4 4079 M3) (I (a4 4079 G8) (I (Y (N (J rK)) Yr) (I (a4 4079 (d5 (Y (O (J rK)) (a9 R1)))) (I (a4 4079 R1) a5))))))))))))))) lD)))))))))))) (I (a4 4079 Gk) (I (Y (N (F rK)) S1) (I (a4 4079 Fy) (I (a4 4079 Go) (I (e4 (N (E rJ)) (I A6 (I Ae (I (a4 4079 C7) (I (a4 4079 K5) (I (a4 4079 E6) (I (a4 4079 S2) a5)))))) (F (F q7))) (I Ae (I Yq (I Gf (I (a4 4079 Q4) (I (a4 4079 E6) (I (a4 4079 y5) (I (a4 4079 C7) (I (a4 4079 R8) (I (a4 4079 y8) (I (a4 4079 x0) (I (Y (O (F rK)) Ad) (I (a4 4079 Yu) (I (a4 4079 (d5 (Y (N (G rK)) (a9 Ak)))) (I (a4 4079 Ak) (I (a4 4079 Q2) (I Gp (I (a4 4079 K9) (I (a4 4079 (d5 (Y (O (G rK)) (a9 Aj)))) a5)))))))))))))))))))))))))))) lE))))))))
lemma Yv:U gu dm 13:=k7 (d4 fk sE (c6 (b9 sM (E (F nL))) (I (e4 (O (G sD)) (I (Y (N (F oW)) Xy) (I R6 (I Ai (I (b6 q3c (e4 (J sD) (I Ev (I (a4 2047 Gk) (I Xv (I Xx (I (a4 2047 Ak) (I Gm a5)))))) (G (F q5)))) (I (b6 sC (e4 (O (F sD)) (I Y7 (I (a4 4079 Go) (I (a4 4079 Gn) (I (a4 4079 y8) (I (a4 4079 K9) (I Gp (I (a4 4079 R8) (I (a4 4079 Ak) a5)))))))) kV)) (I (b6 q3c Ev) (I (Y (O (G rI)) Yd) (I Yd (I (b6 q3c Id) (I (b6 q3c Wx) (I (a4 2031 C7) (I (a4 2031 A5) (I (a4 2031 y8) (I (b6 q3c Gm) (I (a4 2031 K9) (I (b6 sC Gp) (I (a4 2031 R8) a5))))))))))))))))) kW) a5) (F (G q5))) (d0 tE xT))
lemma Al:U iw dn 11:=Y (O (F pY)) K8
lemma Yw:U nz dz 10:=e4 (O (E rJ)) (I (Y (N (E rL)) Ai) a5) (E (F q7))
lemma Yx:U ob dw 9:=Y (O (E rL)) Y5
lemma Yy:U ke dx 9:=Y (N (F oX)) Xc
lemma Yz:U mo dv 9:=Y (O (F oX)) Yy
set_option maxHeartbeats 0 in
lemma lF:a6 iy wn 9280356352 gf gx 0x229628e2 9 [] Rn es=AC:=by decide +kernel
lemma Za:c7 ob 8:=d5 (Y (O (E oX)) (a9 Go))
set_option maxHeartbeats 0 in
lemma lG:a6 fz je jf fo iu 0x8a2924925 11 [63,ft,fq,fr,fj,fk] Rt dt=AC:=by decide +kernel
lemma Gu:c7 s6 4:=d5 (Y (N (E rM)) (a9 Q1))
lemma Gv:c7 sy 5:=d5 (Y (O (E rM)) (a9 X6))
lemma S3:c7 pg 5:=d5 (Y (N (J oY)) (a9 H1))
lemma Zb:c7 pl 7:=d5 (Y (O (J oY)) (a9 Fv))
set_option maxHeartbeats 0 in
lemma lH:a6 fz je jf fo jc ux 11 [63,gg,ft,fq,fr,fj,fp,fm,fh,fk] Sb a3=AC:=by decide +kernel
lemma Gw:c7 fz 11:=d5 (k7 (d4 fj oA (c6 (b9 mE (E (J nO))) (I (Y (O (G rL)) Yj) a5) (G (F q7))) (d0 sA (d4 fk tH (d4 fq tI (c6 (b9 mE (J (F nO))) (I Yw a5) (J (G q7))) (d0 (O (J oX)) (c6 (b9 mE (F (F nO))) (I Yx a5) (F (G q7))))) (d0 (O (G nC)) (d4 fm pZ (d4 ft (N (F oV)) (c6 (b9 mE (G (F nO))) (I (b6 (N (G oX)) Yz) a5) (G (G q7))) (d0 (N (G rM)) (d4 fq (N (G oU)) (c6 (b9 mE (E (F nO))) (I (e4 (O (J rN)) (I (e4 (N (J rN)) (I (b6 sI Ge) (I (a4 3567 H1) (I (a4 3567 R7) (I (a4 3567 Fk) (I (b6 sI Ab) a5))))) lF) a5) (E (G q7))) a5) (J (E q7))) (d0 (O (F rM)) (d4 63 (N (E oU)) (c6 (b9 mE (J (G nO))) (I (Y (O (G oX)) Yw) a5) (F (E q7))) (d0 (N (F rM)) (d4 fr (N (J oV)) (c6 (b9 mE (F (G nO))) (I (e4 (N (F rN)) (I (Y (N (E oX)) Wm) a5) (G (E q7))) a5) (E (E q7))) (d0 (O (J rM)) (c6 (b9 mE (G (G nO))) (I (a4 3583 Hn) (I Ge (I Ab (I (a4 3583 R7) (I (a4 3583 Za) (I (a4 3583 (d5 (Y (N (J rM)) (a9 Za)))) a5)))))) lG))))))))) (d0 (O (F nC)) (d4 fh nR (c6 (b9 mE (E (G nO))) (I (Y (O (G rM)) Yx) (I Xa a5)) (J (J q8))) (d0 (O (J nC)) (d4 ft tJ (c6 (b9 mE (J (E nO))) (I Yz a5) (F (J q8))) (d0 (N (J nC)) (d4 fq rZ (c6 (b9 mE (F (E nO))) (I Gs a5) (G (J q8))) (d0 (N (E oY)) (d4 63 pN (c6 (b9 mE (G (E nO))) (I Hl a5) (E (J q8))) (d0 (O (G oY)) (d4 fp rX (c6 (b9 mE (E (E nO))) (I Vc a5) (J (F q8))) (d0 (N (G oY)) (d4 fr pO (c6 (b9 mE (J (J nP))) (I Yy a5) (F (F q8))) (d0 (O (F oY)) (d4 gg rY (c6 (b9 mE (F (J nP))) (I Fu a5) (G (F q8))) (d0 (N (F oY)) (c6 (b9 mE (G (J nP))) (I (a9 R9) (I (a9 H1) (I (a9 Gu) (I (a9 R8) (I (a9 y8) (I (a9 Au) (I (a9 Gv) (I (a9 y5) (I (a9 L9) (I (a9 K0) (I (a9 H0) (I (a9 C7) (I (a9 S3) (I (a9 E5) (I (a9 M3) (I (a9 X6) (I (a9 Z1) (I (a9 Q7) (I (a9 Zb) (I (a9 Wb) a5)))))))))))))))))))) lH))))))))))))))))))))))
lemma Zc:U xn eo 8:=Y (N (E nC)) Ah
lemma Zd:c7 ph 8:=d5 (Y (O (J pK)) (a9 Aa))
lemma Ze:c7 xq 5:=d5 (Y (N (F pK)) (a9 x0))
lemma L1:c7 kv 5:=d5 (Y (O (F pK)) (a9 Ze))
lemma L2:c7 jj 5:=d5 (Y (N (G pK)) (a9 L1))
set_option maxHeartbeats 0 in
lemma lI:a6 gl kt ly fs pw 0x8629658a59629a5965 11 [fj,fl,fp,fh,fk] Sh dv=AC:=by decide +kernel
lemma Zf:c7 7190208 6:=d5 (Y (N (J pL)) (a9 S0))
lemma Gx:U jv dv 8:=Y (O (J pL)) S1
lemma Zg:U lp dv 8:=Y (N (F pL)) Gx
set_option maxHeartbeats 0 in
lemma lJ:a6 gc jq ko fs jn 0x8628a48e48a5 11 [] Sj ep=AC:=by decide +kernel
lemma Zh:c7 sh 5:=d5 (Y (N (E pL)) (a9 S3))
set_option maxHeartbeats 0 in
lemma lK:a6 gc jq ko fs mb 0x228a29629669a5965 11 [fj,fl,fm,fh,fk] So dv=AC:=by decide +kernel
lemma Gy:U gc dv 11:=k7 (d4 fl (N (E nQ)) (c6 (b9 nW (F (G nP))) (I (a4 3959 L1) (I (Y (O (E nQ)) Yc) (I (b6 pW Z7) (I (a4 3959 S2) (I (a4 3959 Zf) (I (b6 pW Gx) (I (b6 pW Zg) (I (b6 pW (e4 (b9 (G mH) (J (G nP))) (I (a4 4087 K2) (I Z7 (I (a4 4087 Zf) a5))) (J (E q8)))) a5)))))))) lJ) (d0 rT (d4 fh (N (G nQ)) (c6 (b9 nW (G (G nP))) (I R3 a5) (F (E q8))) (d0 (O (G nQ)) (d4 fk (N (J nQ)) (c6 (b9 nW (E (G nP))) (I (Y (O (F pL)) R3) a5) (G (E q8))) (d0 (O (J qA)) (d4 fm (O (E pL)) (n0 [fl,fh,fk] (b6 (N (G pL)) Yk)) (d0 (N (J qA)) (d4 fj (N (F nQ)) (c6 (b9 nW (J (E nP))) (I (e4 (N (G rN)) (I (Y (O (G pL)) Yo) a5) (E (E q8))) a5) (J (J p8))) (d0 (N (J pX)) (c6 (b9 nW (F (E nP))) (I (a4 4087 L1) (I (a4 4087 L2) (I (a4 4087 H0) (I Af (I Xs (I (a4 4087 Hy) (I Gx (I (a4 4087 Zh) (I Zg (I (a4 4087 E5) (I (a4 4087 K2) a5))))))))))) lK)))))))))))
lemma lL:a6 ie rc rd gv 2080 2146 8 [] Sp dt=AC:=by decide +kernel
lemma Zi:c7 ie 8:=d5 (k7 (d4 fm pZ (c6 (b9 nU (G (E nP))) (I (a4 3583 At) (I (a4 3583 Yl) a5)) lL) (d0 tK (d4 fl oJ (c6 (b9 nU (E (E nP))) (I Ef (I (a4 3967 K7) a5)) (F (J p8))) (d0 (N (J oQ)) (d4 fj oA (c6 (b9 nU (N (J oZ))) (I (a4 4031 E6) (I H4 a5)) (G (J p8))) (d0 (O (E qA)) (d4 4032 sW (c6 (b9 nU (O (J oZ))) (I X9 a5) (E (J p8))) (d0 (N (E qA)) (d4 63 pN (c6 (b9 nU (N (F oZ))) (I Hq a5) (J (F p8))) (d0 (O (G qA)) (d4 fh nR (c6 (b9 nU (N (O (F oZ)))) (I (a4 3071 S0) a5) (F (F p8))) (d0 (N (G qA)) (c6 (b9 nU (O (O (F oZ)))) (I (a9 At) (I (a9 E6) (I (a9 K7) (I (a9 S0) a5)))) (G (F p8))))))))))))))))
lemma Gz:c7 ac3 8:=d5 (Y (N (F oQ)) (a9 Zi))
lemma Ha:c7 gj 8:=d5 (k7 (d4 fm pZ (c6 (b9 oO (N (G oZ))) (I bU (I Ie a5)) (E (F p8))) (d0 tK (d4 fj oA (c6 (b9 oO (O (G oZ))) (I Hx (I Xj a5)) (J (G p8))) (d0 (N (E oQ)) (d4 fh nR (c6 (b9 oO (N (E oZ))) (I Uz a5) (F (G p8))) (d0 (O (G oQ)) (d4 fr pO (c6 (b9 oO (N (O (E oZ)))) (I Eh a5) (G (G p8))) (d0 (N (G oQ)) (d4 fl oJ (c6 (b9 oO (O (O (E oZ)))) (I Q0 a5) (E (G p8))) (d0 (O (F oQ)) (c6 (b9 oO (N (J oR))) (I (a9 E7) (I (a9 H1) (I (a9 K6) a5))) (J (E p8))))))))))))))
lemma Hb:c7 ng 8:=d5 (Y (O (E oQ)) (a9 Ha))
lemma Zj:c7 xp 5:=d5 (Y (N (J rO)) (a9 Ze))
abbrev Kz:=m7 c8 lm Td dv
abbrev jG:=E3 c8 lm os fv jc
abbrev lT:List i0:=[⟨0,Nat.sub uu (g0 Kz),Kz⟩]
set_option maxHeartbeats 0 in
lemma lM:lT.all (jG 14)=AC:=by decide +kernel
lemma Zk:U xi dp 9:=Y (O (J rO)) Ed
lemma Zl:c7 kp 5:=d5 (Y (N (E rO)) (a9 E8))
lemma Zm:c7 wz 5:=d5 (Y (O (E rO)) (a9 Zl))
lemma Zn:c7 wp 7:=d5 (Y (O (J rP)) (a9 Yh))
set_option maxHeartbeats 0 in
lemma lN:a6 gk ku kz fo vb va 11 [63,gg,ft,fq,fr,fl,fp,fm,fh,fk] Ts a3=AC:=by decide +kernel
lemma Hc:c7 gk 11:=d5 (k7 (d4 fk tH (c6 (b9 oS (N (F oR))) (I (Y (O (F rO)) Ax) (I (k7 (d4 fq tI (c6 (O (G rN)) (I Ai a5) (F (E p8))) (d0 (O tB) (c6 (N (E rN)) (I Vm a5) (G (E p8)))))) a5)) (E (E p8))) (d0 tE (d4 fl oJ (c6 (b9 oS (N (O (F oR)))) (I (Y (N (G rO)) Zk) (I Uu a5)) (J (J p9))) (d0 (O (J qB)) (d4 fh nR (c6 (b9 oS (O (O (F oR)))) (I Vl (I Ax a5)) (F (J p9))) (d0 (N (J qB)) (d4 fm pZ (c6 (b9 oS (N (G oR))) (I K1 (I G6 a5)) (G (J p9))) (d0 (N (J qA)) (d4 fp rX (c6 (b9 oS (N (O (G oR)))) (I Y6 (I Hm a5)) (E (J p9))) (d0 (O (E rP)) (d4 ft tJ (c6 (b9 oS (O (O (G oR)))) (I Eu a5) (J (F p9))) (d0 (N (E rP)) (d4 fq rZ (c6 (b9 oS (N (O (E oR)))) (I (e4 (b9 sT (N (E oR))) (I Vj a5) (F (F p9))) a5) (G (F p9))) (d0 (O (G rP)) (d4 fr pO (c6 (b9 oS (O (O (E oR)))) (I (e4 (O (E rN)) (I (Y (O (G rO)) Ux) a5) (E (F p9))) a5) (J (G p9))) (d0 (N (G rP)) (d4 gg rY (c6 (b9 oS (N (J pA))) (I Hk a5) (F (G p9))) (d0 (O (F rP)) (d4 63 pN (c6 (b9 oS (O (J pA))) (I Ed a5) (G (G p9))) (d0 (N (F rP)) (c6 (b9 oS (N (F pA))) (I (a9 G8) (I (a9 S5) (I (a9 (d5 (Y (N (J rP)) (a9 Zm)))) (I (a9 Q8) (I (a9 Zn) (I (a9 Yi) (I (a9 Gv) (I (a9 X6) (I (a9 L2) (I (a9 R9) (I (a9 Au) (I (a9 M3) (I (a9 A5) (I (a9 C8) (I (a9 E8) (I (a9 H0) (I (a9 E7) (I (a9 K6) (I (a9 E9) a5))))))))))))))))))) lN))))))))))))))))))))))
lemma Zo:c7 vv 11:=d5 (Y (N (F qB)) (a9 Hc))
lemma Zp:c7 zf 11:=d5 (Y (O (F qB)) (a9 Gw))
abbrev La:=m7 c8 lm Tt dp
abbrev jH:=E3 c8 lm os fv la
abbrev lU:List i0:=[⟨0,Nat.sub 0x249228a4924 (g0 La),La⟩]
lemma lO:lU.all (jH 14)=AC:=by decide +kernel
lemma Zq:U jv dr 9:=Y (O (O (E qB))) (e4 (N (J rQ)) (I (Y (O (G qB)) Er) (I (Y (N (E qB)) aQ) (I Uy (I (Y (N (O (E qB))) Wa) (I aZ a5))))) (E (G p9)))
lemma Zr:U lp dr 9:=Y (N (J pB)) Zq
abbrev Lb:=m7 c8 lm Tv dr
abbrev jI:=E3 c8 lm os fv jn
abbrev lV:List i0:=[⟨0,Nat.sub 0xa249249e6924 (g0 Lb),Lb⟩]
lemma lP:lV.all (jI 14)=AC:=by decide +kernel
lemma Zs:U gm dn 10:=k7 (d4 fr (N rV) (c6 (b9 nD (O (G pA))) (I (a4 3935 L2) (I (a4 3935 E7) (I (b6 mN G7) (I (b6 mN Fb) (I (b6 mN Z2) (I (b6 rW (Y (N (E pB)) Eh)) a5)))))) (G (E p9))) (d0 (O rV) (c6 (b9 nD (N (E pA))) (I Gd a5) (E (E p9)))))
lemma Zt:U sw ds 11:=e4 (N (G rQ)) (I Q9 a5) (E (J q0))
set_option maxHeartbeats 0 in
lemma lQ:a6 nd xg yj ij ia 0x8638e2 10 [] Ug dz=AC:=by decide +kernel
lemma Zu:U ng dq 9:=Y (O (J pC)) Ag
lemma Zv:c7 wc 7:=d5 (Y (N (E pC)) (a9 Gt))
lemma Hd:c7 td 7:=d5 (Y (N (O (E pC))) (a9 Zv))
lemma Zw:c7 wt 7:=d5 (Y (O (O (E pC))) (a9 Hd))
set_option maxHeartbeats 0 in
lemma lR:a6 gi ju kn fu jc uv 12 [63,4032,gg,ft,fq,fr,fj,fl,fm,fh,fk] Ur a3=AC:=by decide +kernel
lemma q30:Z gi a3 12 []:=d4 fm pZ (c6 (b9 oB (N (G pA))) (I K1 (I G6 (I (Y (O (G pB)) G6) a5))) (F (E p9))) (d0 tK (d4 fj oA (c6 (b9 oB (N (O (E pA)))) (I (Y (N (O (E pB))) Zs) (I (Y (N (J pC)) (k7 (d4 fr (N rV) (c6 (N (F rQ)) (I (b6 mN Z2) (I (b6 mN Q3) a5)) (J (J q0))) (d0 (O rV) (c6 (O (F rQ)) (I (Y (O (O (E pB))) Gd) a5) (F (J q0))))))) a5)) (G (J q0))) (d0 (N (E oQ)) (d4 fk tH (d4 4032 (N (O (F pC))) (c6 (b9 oB (O (O (E pA)))) (I (b6 q39 Zt) a5) (J (F q0))) (d0 (O (O (F pC))) (c6 (b9 oB (N (J oT))) (I (k7 (d4 fq tI (c6 (N (E rQ)) (I (b6 q3c Xw) (I (b6 q3c Gm) (I (b6 q3c Gl) (I (e4 (O (G rQ)) (I (b6 q3c Gl) a5) (F (F q0))) a5)))) lQ) (d0 (O tB) (c6 (O (E rQ)) (I (Y (N (F pC)) Zu) a5) (G (F q0)))))) a5) (E (F q0))))) (d0 (N (O (E pD))) (d4 fl oJ (c6 (b9 oB (O (J oT))) (I L8 (I Zs a5)) (J (G q0))) (d0 (N (E pD)) (d4 4032 sW (c6 (b9 oB (N (F oT))) (I Zt a5) (F (G q0))) (d0 (O (G pD)) (d4 fh nR (c6 (b9 oB (N (O (F oT)))) (I Zu (I Ag a5)) (G (G q0))) (d0 (N (G pD)) (d4 fq rZ (c6 (b9 oB (O (O (F oT)))) (I Ys a5) (E (G q0))) (d0 (O (O (F pD))) (d4 ft tJ (c6 (b9 oB (N (G oT))) (I Gy a5) (J (E q0))) (d0 (N (O (F pD))) (d4 fr pO (c6 (b9 oB (N (O (G oT)))) (I (Y (N (G pC)) Q9) a5) (F (E q0))) (d0 (N (F pD)) (d4 63 pN (c6 (b9 oB (O (O (G oT)))) (I Xp a5) (G (E q0))) (d0 (O (J pD)) (d4 gg rY (c6 (b9 oB (N (E oT))) (I Zr a5) (E (E q0))) (d0 (N (J pD)) (c6 (b9 oB (N (O (E oT)))) (I (a9 K2) (I (a9 Gz) (I (a9 Ha) (I (a9 E5) (I (a9 (d5 (Y (O (G pC)) (a9 Hb)))) (I (a9 K5) (I (a9 Q6) (I (a9 R9) (I (a9 H1) (I (a9 C7) (I (a9 L1) (I (a9 G9) (I (a9 S3) (I (a9 L2) (I (a9 Zw) (I (a9 Hd) (I (a9 Zv) (I (a9 Fq) (I (a9 Fr) (I (a9 Gu) a5)))))))))))))))))))) lR))))))))))))))))))))))
abbrev Lc:=m7 c8 lm Us (B 4095)
abbrev jJ:=E3 c8 lm os fv gp
abbrev Eb:List i0:=[⟨0,Nat.sub lg (g0 Lc),Lc⟩]
abbrev r8:=Eb.flatMap (fun s=>t9 c8 fv gp 13 (AC,s))
abbrev r6:=X3 c8 lm os fv gp 13
set_option maxHeartbeats 0 in
lemma iI:(r8.take 3).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iJ:((r8.drop 3).take 4).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iK:((r8.drop 7).take 1).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iL:((r8.drop 8).take 5).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iM:((r8.drop 13).take 7).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iN:((r8.drop 20).take 2).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iO:((r8.drop 22).take 7).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iP:((r8.drop 29).take 3).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iQ:((r8.drop 32).take 7).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iR:((r8.drop 39).take 4).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hU:((r8.drop 43).take 4).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hV:((r8.drop 47).take 1).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hW:((r8.drop 48).take 1).all (r6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hX:(r8.drop 49).all (r6)=AC:=by decide +kernel
lemma iZ:r8.all (r6)=AC:=Bb iI (x5 iJ (x5 iK (x5 iL (x5 iM (x5 iN (x5 iO (x5 iP (x5 iQ (x5 iR (x5 hU (x5 hV (x5 hW hX))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:Eb.all (jJ 14)=AC:=T7 c8 lm os fv gp 11 Eb (by decide +kernel) iZ
abbrev gQ:List ℕ:=[3831,3838,3835,3823,3837,3807,3839,4023,4030,4027,4015,4029,3999,4031,3575,3582,3579,3567,3581,3551,3583,2039,2046,2043,2031,2045,2015,2047,3063,3070,3067,3055,3069,3039,3071,3959,3966,3963,3951,3965,3935,3967,4087,4094,4091,4079,4093,4063,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gU:e0 c8 i6 os fv 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:(t8 fv 0 0 14 [] c8 (m7 c8 i6 [] a3)).all (fun s=>gQ.any (fun m=>s.ws.map H.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:c7 c8 14:=fR gU g6 fP (I (g9 g6 h7 (O (E qQ)) (b6 (N (J pP)) K3)) (I (g9 g6 h7 (N (G pP)) (b6 (O (G pP)) Fj)) (I (g9 g6 h7 (N (E pP)) (b6 (O (E pP)) K3)) (I (g9 g6 h7 (N (J oK)) (b6 sF K3)) (I (g9 g6 h7 (N (F qW)) (b6 sS R0)) (I (g9 g6 h7 (O (F qW)) (b6 (N (G qW)) K3)) (I (g9 g6 h7 (O (G qW)) K3) (I (g9 g6 h7 (O (F qX)) Xe) (I (g9 g6 h7 (N (G qX)) (b6 (O (G qX)) Fj)) (I (g9 g6 h7 (N (F rA)) (b6 (O (F rA)) Xk)) (I (g9 g6 h7 (N (G rA)) Fz) (I (g9 g6 h7 (O (G rA)) Wf) (I (g9 g6 h7 (N (E rA)) Xi) (I (g9 g6 h7 (O (E rA)) Xk) (I (g9 g6 h7 (N (G rC)) Xn) (I (g9 g6 h7 (N (G oV)) (b6 (O (G oV)) K8)) (I (g9 g6 h7 (N (E oV)) (b6 (O (E oV)) K8)) (I (g9 g6 h7 (N (J oN)) (b6 sI K8)) (I (g9 g6 h7 (O (F oN)) (b6 (N (G oN)) Xq)) (I (g9 g6 h7 (O (G oN)) (b6 sK K8)) (I (g9 g6 h7 (N (E oN)) Xq) (I (g9 g6 h7 (N (J rG)) (b6 (O (J rG)) R5)) (I (g9 g6 h7 (N (F rG)) (b6 (O (G pS)) R5)) (I (g9 g6 h7 (O (F rG)) (b6 (N (G rG)) R5)) (I (g9 g6 h7 (O (E rK)) (b6 sC Yv)) (I (g9 g6 h7 (N (J rR)) (b6 q39 R0)) (I (g9 g6 h7 (O (J rR)) (b6 (N (F rR)) R5)) (I (g9 g6 h7 (O (F rR)) R5) (I (g9 g6 h7 (N (G rR)) (b6 (O (E oC)) Gj)) (I (g9 g6 h7 (O (G rR)) (b6 rU R4)) (I (g9 g6 h7 (N (E rR)) (b6 tD R4)) (I (g9 g6 h7 (O (E rR)) (b6 nB R4)) (I (g9 g6 h7 (N (J pY)) (b6 sY R0)) (I (g9 g6 h7 (O (J pY)) (b6 oG R4)) (I (g9 g6 h7 (N (F pY)) Gj) (I (g9 g6 h7 (N (G pY)) (b6 (O (G pY)) Al)) (I (g9 g6 h7 (N (E pY)) (b6 (N sU) Al)) (I (g9 g6 h7 (O (E pY)) (b6 (O (F pV)) Al)) (I (g9 g6 h7 (N (J rL)) Yf) (I (g9 g6 h7 (O (J rL)) Xm) (I (g9 g6 h7 (N (F rL)) Fw) (I (g9 g6 h7 (O (F rL)) Al) (I (T2 (b9 tL (O (J oR))) (I (Y (N (G rL)) Y7) (I Eu (I (a4 4087 Gw) (I (k7 (d4 fl (N (E nQ)) (c6 (b9 nX (E (J nP))) (I (b6 (O (G pY)) L8) a5) (E (F q8))) (d0 rT (d4 fh (N (G nQ)) (c6 (b9 nX (J (F nP))) (I Zc a5) (J (G q8))) (d0 (O (G nQ)) (d4 fj (N (F nQ)) (c6 (b9 nX (F (F nP))) (I (Y (O (E nC)) R6) a5) (F (G q8))) (d0 (O (F nQ)) (d4 fk (N (J nQ)) (c6 (b9 nX (G (F nP))) (I (Y (N (J pK)) Zc) a5) (G (G q8))) (d0 (O (J nQ)) (d4 fp (N (E pK)) (n0 [fj,fl,fh,fk] (b6 (N (J pP)) Yt)) (d0 (O (E pK)) (c6 (b9 nX (E (F nP))) (I (a4 4087 A5) (I (a4 4087 Q6) (I (a4 4087 G9) (I Wl (I (a4 4087 G8) (I (a4 4087 Z6) (I (a4 4087 Z5) (I (a4 4087 Aa) (I (a4 4087 Q7) (I (a4 4087 Z4) (I (a4 4087 Zd) (I (Y (O (G pK)) (e4 (O (F rN)) (I (a4 4087 E5) (I Z7 (I (a4 4087 L1) (I (a4 4087 L2) a5)))) (E (G q8)))) a5)))))))))))) lI)))))))))))) (I (Y (N (F qA)) Gy) (I (Y (O (F qA)) Ao) (I (a4 4087 Z1) (I (a4 4087 Gz) (I (a4 4087 Q7) (I (a4 4087 L1) (I (a4 4087 H0) (I (a4 4087 Z6) (I (a4 4087 L2) (I (a4 4087 S5) (I (a4 4087 E5) (I (a4 4087 Hb) (I Af (I (a4 4087 S3) (I Gy (I (a4 4087 Zj) a5)))))))))))))))))))) lM) (I (T2 (b9 tL (N (O (F pA)))) (I Zk (I (Y (N (F rO)) Fi) (I Hl (I (a4 4094 Zo) (I (a4 4094 Zp) (I aR (I Fi a5))))))) lO) (I (T2 (b9 tL (O (O (F pA)))) (I (Y (N (G qB)) Wz) (I aT (I (a4 4091 Z1) (I Vg (I Fu (I Zq (I Zr (I (a4 4091 Fd) a5)))))))) lP) (I (g9 g6 h7 (O (J pB)) Yv) (I (g9 g6 h7 (N (F pB)) R0) (I (g9 g6 h7 (O (O (F pB))) (e4 (O (J rQ)) (I (Y (N (O (F pB))) R0) a5) (J (E p9)))) (I (T2 (b9 tL (O (O (E oT)))) (I (a4 4095 Gh) (I (a4 4095 (d5 (Y (N (G pB)) (a9 Gh)))) (I (a4 4095 Gq) (I (a4 4095 H1) (I (a4 4095 E6) (I (a4 4095 K7) (I (a4 4095 Ha) (I (a4 4095 Zi) (I (a4 4095 Zm) (I (a4 4095 Ib) (I (a4 4095 Fx) (I (a4 4095 Zn) (I (a4 4095 Zo) (I (a4 4095 Zl) (I (a4 4095 y5) (I (a4 4095 K0) (I (a4 4095 Y4) (I (a4 4095 Ff) (I (a4 4095 Ic) (I (a4 4095 A5) (I (a4 4095 H0) (I (a4 4095 G9) (I (a4 4095 C7) (I (a4 4095 Hy) (I (a4 4095 Hb) (I (a4 4095 Gz) (I (a4 4095 S3) (I (a4 4095 Zh) (I (a4 4095 E5) (I (a4 4095 K2) (I (a4 4095 (d5 (k7 q30))) (I (a4 4095 Zj) (I (a4 4095 G8) (I (a4 4095 Hc) (I (a4 4095 Z5) (I (a4 4095 Ek) (I (a4 4095 Aa) (I (a4 4095 Xz) (I (a4 4095 Zb) (I (a4 4095 Fv) (I (a4 4095 Zd) (I (a4 4095 Gk) (I (a4 4095 Fh) (I (a4 4095 (d5 (Y (O (O (E pD))) (a9 Hc)))) (I (a4 4095 Gw) (I (a4 4095 Zp) (I (a4 4095 Q1) (I (a4 4095 Fq) (I (a4 4095 Q8) (I (a4 4095 Gu) (I (a4 4095 Ep) (I (a4 4095 K6) (I (a4 4095 Gv) (I (a4 4095 Fr) (I (a4 4095 Yp) (I (a4 4095 Hd) (I (a4 4095 Zw) (I (a4 4095 Gt) (I (a4 4095 R2) (I (a4 4095 R1) (I (a4 4095 Ac) a5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) lS) a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev X2:List (Nat×Nat):=[(20,23),(18,22),(22,19),(23,2),(18,0),(21,3),(20,5),(22,4),(19,1),(23,14),(22,12),(21,15),(20,17),(19,16),(18,13),(17,26),(16,24),(15,27),(14,29),(13,28),(12,25),(8,11),(6,10),(6,7),(5,32),(4,30),(3,33),(2,35),(1,34),(0,31)]
abbrev D4:Nat:=7010788759
lemma Jq:D4≠0/\D4≠c8:=by decide +kernel
lemma eN:y6 (Ks.map (fun p=>(D4:ℕ).testBit (6*p.1.val+p.2.val)))=D4:=by decide +kernel
lemma gB:m4 X2 c8=c8:=by decide +kernel
lemma fM:m4 X2 D4=i6&&&c8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:(L5 c8).image (m4 X2)=L5 c8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Cz g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(7010788759:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k9 c8 (L5 c8) (g8 B5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp gV i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g8 B5 i=0
      . exact Or.inl hx0
      . by_cases hx1:g8 B5 i=c8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (fX Kv (Nat.le_of_not_lt h))
 have hfin:g8 (O7 C.gates B5) C.output=D4:=by
  rw [← eN,g8,gD,List.map_map]
  congr 1;unfold B5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=V8 (nu2:=1) (gE D4 C.gates hF Jq.1 Jq.2 12 B5 (L5 c8) Kv iB hinv C.output hfin) hs (by rw [cF];exact hN)
 have moved:=Iq X2 c8 D4 14 1 (L5 c8) hb
 rw [gB,fM,fL] at moved
 exact fT moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem iV (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (7010788759:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124825__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Db:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,11]⟩,⟨.or,[1,12]⟩,⟨.or,[3,6]⟩,⟨.or,[4,10]⟩,⟨.or,[13,14]⟩,⟨.and,[15,16]⟩,⟨.or,[9,12]⟩,⟨.or,[7,8]⟩,⟨.or,[5,13]⟩,⟨.and,[14,18]⟩,⟨.and,[19,20]⟩,⟨.or,[21,22]⟩,⟨.or,[17,23]⟩,⟨.and,[2,7]⟩,⟨.or,[24,25]⟩],26⟩
theorem iU:PEqualNP.MetaComplexity.FanInTwo Db:=by
 intro g hg
 simp only [Db,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124825__k15_aux
open PEqualNP.Outside.V_meta_124825__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124825__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7010788759 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7010788759 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Db, iU, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => iV C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
