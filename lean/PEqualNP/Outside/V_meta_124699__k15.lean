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
namespace PEqualNP.Outside.V_meta_124699__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, and_self → BP, or_eq_false_iff → BQ, toNat_true → BR, or_true → CD
open List renaming rec → AD, singleton_append → AF, toFinset_cons → AH, range → AI, eq_nil_of_length_eq_zero → AJ, reverse_append → AL, append_nil → AN, reverse_perm → AO, reverse_reverse → AQ, any_map → AV, Perm → AW, any_eq_false → AX, getD_cons_zero → BC, getD_cons_succ → BD, map_append → BF, append_of_mem → BG, getElem?_eq_none → BJ, mem_append_right → BK, mem_flatMap → BL, filter_cons → BM, reverse_nil → BN, perm_middle → BO, reverse → BU, mem_singleton → BW, getElem?_map → CA
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AP, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BB, testBit_shiftRight → BH, le_succ_of_le → BX, pow_mul → BY, zero_or → BZ, xor_assoc → CB, mul → CC, sub → CE, pow → CF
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
def n4:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def In (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r8 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,In bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j0:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r8 bop uop AB s z s'/\j0 nu zs s') \/
   (0 < nu/\r8 bop uop AC s z s'/\j0 (nu - 1) zs s')
variable {bop uop goal}
lemma E6 {k d nu2:ℕ} {av:ad α} (h:l4 bop uop goal k d av) (f:d<=nu2) :
  l4 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma T8 {k n d nu2:ℕ} {av:ad α} (h:l4 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l4 bop uop goal n nu2 av:=by
 have h1:l4 bop uop goal k nu2 av:=E6 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma H5 {k nu:ℕ} {av1 av2:ad α} (h:l4 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Z9 {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Hc {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:l4 bop uop goal m mn av) :
  l4 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using E6 (H5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Gn {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Gp {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Gq {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Gk {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:r8 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Z9 (Gp hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Z9 (Gq hr ha hz) (ce z e)
lemma Gl {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j0 bop uop goal d zs s) (g:d<=nu2) :
  j0 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ha {k nu:ℕ} {av:ad α} (h:l4 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j0 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BX e,t,sub,Gl i (by omega)⟩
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
lemma Gd {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  l4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact de goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,H5 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,H5 hb f⟩)
lemma p3 {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yh (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Yi (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Af (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def L1 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,In bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L1 bop uop AB ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\L1 bop uop AC ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  j0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yo {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Zv {k j:ac} {s0 s1 i7:ad ℕ} {z1 z2:ℕ}
  (h1:r8 bop uop k s0 z1 s1) (h2:r8 bop uop j s1 z2 i7)
  (v:¬ L1 bop uop j z1 s1 z2 i7) :
  (∃ s' ⊆ s0,r8 bop uop k s' z1 i7) \/
  (z2 < z1/\∃ sm,r8 bop uop j s0 z2 sm/\r8 bop uop k sm z1 i7):=by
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
def I5:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\I5 xs ys)
 | _,_=>False
lemma Yn (d:W ℕ) {xs ys:W ℕ} (h:I5 xs ys) :
  I5 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aJ:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ I5 ys xs:=by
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
   (r8 bop uop AB s0 z sm/\t5 bop uop un zs sm s) \/
   (0 < un/\r8 bop uop AC s0 z sm/\t5 bop uop (un - 1) zs sm s)
lemma Zd {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i7:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:t5 bop uop u2 q s1 i7) :
  t5 bop uop (u1+u2) (p++q) s0 i7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zw {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i7:ad ℕ} {z:ℕ}
  (h1:t5 bop uop un p s0 s1) (h2:r8 bop uop isU s1 z i7) :
  t5 bop uop (un+isU.toNat) (p++[z]) s0 i7:=by
 apply Zd h1
 cases isU with
 | false=>exact ⟨i7,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i7,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Xx {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:t5 bop uop u1 p s0 s1) (h2:j0 bop uop goal u2 q s1) :
  j0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yk {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:t5 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i7:ad ℕ),
   n4 bop uop u un0 e s1->t5 bop uop un1 p s1 i7 ->
   n4 bop uop (u+p.length) (un0+un1) e i7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Gk hr i;have d:=ih (u+1) un0 un1 sm i7 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Gk hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i7 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yd:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  t5 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\t5 bop uop d L f e/\r8 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AB,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AC,0,f,by simp only[BR];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AG _,l,by simpa using i⟩⟩,k⟩
lemma Zb {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j0 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j0 bop uop goal m ys s')->¬ I5 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   t5 bop uop h l s0 s ->
   j0 bop uop goal f k s ->
   n9 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r8 bop uop n s z2 d ->
    j0 bop uop goal i k d ->
    L1 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:L1 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg BU zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Yd prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zv zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Z9 (Yk hs0 u) hs'sub
       have w:j0 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BR];omega,o,by simpa using e⟩⟩
       have zr:l4 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Gd w
       have zi:l4 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        E6 (Hc zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ha zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j0 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j0 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BR];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BR];omega,zc,by simpa using h1⟩⟩
       have zh:j0 bop uop goal m ys s0 :=
        Gl (Xx u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:I5 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Yn prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':t5 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zw x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Zy {k nu:ℕ} {g:ad ℕ} (h:l4 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ha h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j0 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  aJ t (fun xs=>∃ s ⊆ g,j0 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Zb hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma cO {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma dC {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma G5 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC :=
 cO L f c h1 h2
lemma k9 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC :=
 dC L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma cQ {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma R8 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ig {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma h7 (a b:ℕ):lor a b=a|||b:=rfl
lemma u9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma h8 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by
 cases c<;>rfl
def c0 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma U2 (x l:ℕ):c0 x l=(x/64^l) % 64:=by
 unfold c0;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p8 (x:ℕ):c0 x 0=x % 64:=by rw[U2];simp
lemma p7 (x l:ℕ):c0 x (l+1)=c0 (x/64) l:=by
 rw[U2,U2,Nat.div_div_eq_div_mul,cn,co]
lemma v6 (x y l:ℕ):c0 (x&&&y) l=c0 x l&&&c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p9 (x y l:ℕ):c0 (x|||y) l=c0 x l|||c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,au,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ac:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l+c0 y l < 64) ->
  x+y < 64^L/\∀ l < L,c0 (x+y) l=c0 x l+c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p8] using d 0 (AG L)
  have e:∀ l < L,c0 (x/64) l+c0 (y/64) l < 64:=fun l hl=>by
   simpa[p7] using d (l+1) (BB hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p8,p8,p8,g]
    | succ l=>rw[p7,p7,p7,h];exact f l (dd hl)
lemma m4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 y l<=c0 x l) ->
  x - y < 64^L/\∀ l < L,c0 (x - y) l=c0 x l - c0 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p8] using g 0 (AG L)
  have d:∀ l < L,c0 (y/64) l<=c0 (x/64) l:=fun l hl=>by
   simpa[p7] using g (l+1) (BB hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c0 b l<=c0 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p8] using h 0 (AG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p7] using h (l+1) (BB hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p8,p8,p8,f]
  | succ l=>rw[p7,p7,p7,i];exact e l (dd hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def l7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l7 K rest
lemma v4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=c0 x l):=by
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
  rw[e];unfold f9;have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p8];exact h0
    | succ l=>rw[p7];exact i l (dd hl)
  . intro h;exact ⟨by simpa[p8] using h 0 (AG L),
     fun l hl=>by simpa[p7] using h (l+1) (BB hl)⟩
lemma S0 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l7 K d < 64^d.length /\
  ∀ l < d.length,c0 (l7 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l7;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p8];simp only[BC];omega
    | succ l =>
     rw[p7];have g:((32+K - p.2)+64*l7 K e)/64=l7 K e:=by omega
     rw[g];simpa[BD] using f l (dd hl)
lemma v3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bm {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma U8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aR {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zm {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zx {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aS {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma bA {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t9 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o5 n
lemma An (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o5;rw[cn,co];omega
lemma K2 (L l:ℕ) (hl:l < L):c0 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o5
  cases l with
  | zero=>rw[p8];omega
  | succ l =>
   rw[p7];have d:(1+64*o5 L)/64=o5 L:=by omega
   rw[d];exact ih l (dd hl)
lemma Yc (L:ℕ):f9 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 o5;rw[ih];omega
lemma Zq (L:ℕ):shiftRight (f9 L) 5=o5 L:=by
 change (f9 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,Yc];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma L4 (x y l:ℕ):c0 (x^^^y) l=c0 x l^^^c0 y l:=by
 unfold c0;apply aw;intro r;simp only[ar,ay,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Hm {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Gv:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c0 x l=c0 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p8] using d 0 (AG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p7] using d (l+1) (BB hl))
  omega
lemma bB {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma bP {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma H4 (a b:ℕ):a<=a|||b:=by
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
lemma K4 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact H4 (a&&&b) a
lemma Ag (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact K4 b a
lemma Be {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have d:a|||b=b:=by
  apply aw;intro r;rw[au]
  cases ha:a.testBit r
  . simp
  . simp[h r ha]
 rw[<- d];exact H4 a b
end BitPacked
section MaskOps
def f2 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Id (M a b:ℕ):f2 M a b=f2 M b a:=by
 simp[f2,bo,bl,Finset.pair_comm]
lemma t4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma u5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L2 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma D1 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Gr {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k7 M' av (a&&&M')) (hb:k7 M' av (b&&&M'))
  (hz:z ∈ f2 M a b) :
  k7 M' av (z&&&M') \/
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
     . rw[u5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BZ];exact hb
       . rw[ha1,bl,D1 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,ct];exact inr (inr e)
         . rw[hb1,D1 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Gs {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k7 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  k7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[L2 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨de _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v5 (M' w:ℕ):g2 M' w=AC<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Gb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j0 (f2 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,k7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AC)).card<=zs.length /\
    l4 (f2 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AB:=by
   cases h:g2 M' f
   . rfl
   . rcases (v5 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,k7 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[v5] at j l ⊢;simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[u5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AC\/g2 M' b=AC\/g2 M' z=AC
    . have i:k7 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v5 M' a).mp j with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u5,h0,BZ];exact p
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bo,bn,cm];exact p
           . rw[u5,h1,bl,D1 (by rw[bn,cm])];right;left;rfl
       . rcases (v5 M' b).mp l with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h0];left;simp
           . rw[u5,h0,ct];exact k
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t4,h1,bn,cm];exact k
           . rw[u5,h1,D1 (by rw[bn,cm])];right;left;rfl
       . rcases (v5 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AB:=dg.mpr j;have hfb':g2 M' b=AB:=dg.mpr l;have hfz':g2 M' z=AB:=dg.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Gr av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,v5,v5,L2 z2];constructor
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
    . have i:k7 M' av (z&&&M'):=by
       rcases (v5 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,E6 hb' (by omega)⟩
    . rcases Gs z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,E6 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def y4:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*y4 l
lemma Az (l:W ac) (i:ℕ):(y4 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y4]
 | cons b l ih =>
  cases i with
  | zero=>simp only[y4,Nat.testBit_zero,BC];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BD,<- ih i];congr 1;simp only[y4];cases b
   . simp
   . simp;omega
lemma V4 (w p:ℕ):beq (land w (CF 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def t0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CF 2 pq.1)) 0)) d
def s9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CF 2 pq.2)) 0)) d
lemma jC (d:W (ℕ×ℕ)) (w:ℕ):t0 d w=y4 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t0 tl w))) (CC 2 (t0 tl w)) (beq (land w (CF 2 pq.1)) 0)=_;rw[V4,ih,bL,y4];cases w.testBit pq.1<;>simp
lemma jB (d:W (ℕ×ℕ)) (w:ℕ):s9 d w=y4 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (s9 tl w))) (CC 2 (s9 tl w)) (beq (land w (CF 2 pq.2)) 0)=_;rw[V4,ih,bL,y4];cases w.testBit pq.2<;>simp
lemma Hk {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by
 simp only[cx,CA];by_cases h:r < l.length<;>simp[h]
lemma u4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AB:=by
 rw[jC,Az,Hk]
lemma u0 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (s9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AB:=by
 rw[jB,Az,Hk]
lemma dU (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a&&&b)=t0 d a&&&t0 d b:=by
 apply aw;intro r;rw[ar,u4,u4,u4];split_ifs<;>simp
lemma eQ (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a|||b)=t0 d a|||t0 d b:=by
 apply aw;intro r;rw[au,u4,u4,u4];split_ifs<;>simp
lemma dI (d:W (ℕ×ℕ)) (a b:ℕ):s9 d (a&&&b)=s9 d a&&&s9 d b:=by
 apply aw;intro r;rw[ar,u0,u0,u0];split_ifs<;>simp
lemma eA (d:W (ℕ×ℕ)) (a b:ℕ):s9 d (a|||b)=s9 d a|||s9 d b:=by
 apply aw;intro r;rw[au,u0,u0,u0];split_ifs<;>simp
lemma dV {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AC) (a:ℕ) :
  t0 d (M^^^a)=(2^d.length - 1)^^^t0 d a:=by
 apply aw;intro r;rw[ay,ax,u4,u4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma dJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AC) (a:ℕ) :
  s9 d (M^^^a)=(2^d.length - 1)^^^s9 d a:=by
 apply aw;intro r;rw[ay,ax,u0,u0]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def L8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bf (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bf (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bf (p,q)).map fun q=>(p,q))
lemma Am (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u8 M d cells<->pq ∈ L8 M d cells:=by
 simp only[u8,L8,bp,BL,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bf (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Au (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u8 M d cells,
   M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=by
 intro pq e;rw[Am] at e;simp only[L8,BL,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g4 where
 ls:ℕ
 pz:ℕ
 ws:W E
 deriving DecidableEq
inductive f5 where
 | nil:f5
 | cons:E->ℕ->ℕ->f5->f5
inductive g1 where
 | nil:g1
 | cons:E->ℕ->ℕ->ℕ->g1->g1
inductive d8 where
 | nil:d8
 | cons:E->ac->ℕ->ℕ->d8->d8
section FastEval
def y8 (n:ℕ) (f:ℕ->ac):ac:=f n
def R0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j1 (n:ℕ) (f:ℕ->ac):y8 n f=f n:=rfl
lemma Ce {α:Type} (n:ℕ) (f:ℕ->α):R0 n f=f n:=rfl
lemma f0 (x y:ac):AA y AC x=(x||y):=by cases x<;>rfl
lemma F7 (x y:ac):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:ac} (h:AA AB t c=AC) :
 c=AC/\t=AC:=by cases c<;>simp_all
lemma f8 {c t:ac} (hc:c=AC) (ht:t=AC) :
 AA AB t c=AC:=by rw[hc];exact ht
def i2 (ls a b s:ℕ):ac:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def D9 (ls a s:ℕ):ac:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma dW (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=AC:=by
 unfold i2;simp only[h8];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma cW (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):D9 ls a s=AC:=by
 unfold D9;simp only[h8];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o7 (ls a b s:ℕ):i2 ls a b s=AC<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i2;simp only[h8]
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
def c9 (d:ac) (w:E):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def a7 (d:ac) (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (c9 d w) ih) ws
lemma x7 (d:ac):a7 d []=0:=rfl
lemma n0 (d:ac) (w:E) (ws:W E):a7 d (w::ws)=(c9 d w)|||a7 d ws:=rfl
lemma A3 (d:ac) (l1 l2:W E):a7 d (l1++l2)=a7 d l1|||a7 d l2:=by
 induction l1 with
 | nil=>simp[x7]
 | cons x xs ih=>simp[n0,ih,bk]
lemma z4 (d:ac) (l:W E):a7 d l.reverse=a7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,A3,ih,n0,n0,x7,ct,bl]
lemma m2 (d:ac) (ws:W E) (r:ℕ) :
  (a7 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp[x7]
 | cons w ws ih=>simp[n0,ih]
def a6 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b9 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def I8 (d:ac):W E->W ℕ
 | []=>[]
 | _::tl =>
  let e:=I8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i7::_=>lor (c9 d w2) i7::e
  | _,[]=>[0]
lemma cA (d:ac):∀ ws:W E,
  I8 d ws=match ws with | []=>[] | _::tl=>a7 d tl::I8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold I8
   simp only[ih];rfl
lemma g6 (ws:W E):a6 ws=a7 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a6 ws)=lor w.s0 (a7 AB ws);rw[ih]
lemma j2 (ws:W E):b9 ws=a7 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b9 ws)=lor w.s1 (a7 AC ws);rw[ih]
def i8:W E->ℕ
 | []=>0
 | w::tl=>lor w.tt (i8 tl)
lemma R4 {w:E} {ws:W E} (hm:w ∈ ws) {r:ℕ} (ht:w.tt.testBit r=AC) :
  (i8 ws).testBit r=AC:=by
 induction ws with
 | nil=>cases hm
 | cons x tl ih =>
  simp only[i8,h7,au,af];rcases aN.mp hm with rfl | d
  . exact inl ht
  . exact inr (ih d)
lemma Hf {w:E} {ws:W E} (hm:w ∈ ws):w.tt<=i8 ws :=
 Be (fun _ ht=>R4 hm ht)
lemma Zz {x:ℕ} {w:E} {ws:W E} (hm:w ∈ ws):lor x w.tt<=lor x (i8 ws) :=
 Be fun r h=>by
  simp only[h7,au,af] at h ⊢
  rcases h with hx | hw
  . exact inl hx
  . exact inr (R4 hm hw)
lemma aA {a b:E} {ws:W E} (ha:a ∈ ws) (hb:b ∈ ws):lor a.tt b.tt<=i8 ws :=
 Be fun r h=>by
  simp only[h7,au,af] at h
  rcases h with h1 | h2
  . exact R4 ha h1
  . exact R4 hb h2
def e7:W E->W E
 | []=>[]
 | a::tl=>a::tl.reverse
lemma H7 (ws:W E):AW (e7 ws) ws:=by
 cases ws with
 | nil=>exact List.Perm.refl _
 | cons a tl=>exact List.Perm.cons a (AO tl)
lemma aT (d:ac) (ws:W E):a7 d (e7 ws)=a7 d ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e7,n0,z4]
lemma E7 (ws:W E):a6 (e7 ws)=a6 ws:=by
 rw[g6,g6,aT]
def g8:W E->f5
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (lor w.tt (i8 tl)) (g8 tl)
def d7:W E->g1
 | []=>.nil
 | w::tl=>.cons w (b9 tl) (a6 tl) (lor w.tt (i8 tl)) (d7 tl)
def e6 (ck:E->ac):W E->d8
 | []=>.nil
 | w::tl=>.cons w (ck w) (b9 tl) (lor w.tt (i8 tl)) (e6 ck tl)
def M2 (l:f5):W E:=f5.rec (motive:=fun _=>W E) [] (fun w _ _ _ ih=>w::ih) l
def k5 (l:g1):W E:=g1.rec (motive:=fun _=>W E) [] (fun w _ _ _ _ ih=>w::ih) l
def l9 (l:d8):W E:=d8.rec (motive:=fun _=>W E) [] (fun w _ _ _ _ ih=>w::ih) l
lemma Al (ws:W E):M2 (g8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::M2 (g8 tl)=w::tl;rw[ih]
lemma g5 (ws:W E):k5 (d7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k5 (d7 tl)=w::tl;rw[ih]
lemma m5 (ck:E->ac) (ws:W E):l9 (e6 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l9 (e6 ck tl)=w::tl;rw[ih]
def U4 (ws:W E) (s0 tt:ℕ) (sl:f5) (k:ℕ->ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->f5->ac) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def U5 (ws:W E) (s0 s1 tt:ℕ) (sl:g1) (k:ℕ->ℕ->ℕ->g1->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g1->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def T2 (ws:W E) (s0 s1 tt:ℕ) (sl:d8) (k:ℕ->ℕ->ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d8->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def S1 (ws:W E) (s0 s1 dup tt:ℕ) (sl:d8) (k:ℕ->ℕ->ℕ->ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->d8->ac) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def L5 (pz d:ℕ) (ws:W E) (s0 s1 tt:ℕ) (sl:d8) (k:ℕ->ℕ->ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d8->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Cd (ws:W E) (k:ℕ->g1->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>U5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Ca (pz d:ℕ) (ws:W E) (k:ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>L5 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Ib (ws:W E) (k:ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>T2 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Hn (ws:W E) (k:ℕ->ℕ->d8->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 0 .nil)
  (fun a tl _=>S1 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Cc (ws:W E) (k:ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>U4 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma aU (ws:W E):∀ d k,
  U4 ws (a6 d) (i8 d) (g8 d) k =
   k (a6 (ws.reverse++d)) (i8 (ws.reverse++d)) (g8 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change U4 tl (a6 (w::d)) (i8 (w::d)) (g8 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma aV (ws:W E):∀ d k,
  U5 ws (a6 d) (b9 d) (i8 d) (d7 d) k =
   k (a6 (ws.reverse++d)) (b9 (ws.reverse++d)) (i8 (ws.reverse++d)) (d7 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change U5 tl (a6 (w::d)) (b9 (w::d)) (i8 (w::d)) (d7 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma Zj (ws:W E):∀ d k,
  T2 ws (a6 d) (b9 d) (i8 d) (e6 (fun _=>AB) d) k =
   k (a6 (ws.reverse++d)) (b9 (ws.reverse++d)) (i8 (ws.reverse++d)) (e6 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change T2 tl (a6 (w::d)) (b9 (w::d)) (i8 (w::d)) (e6 (fun _=>AB) (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma aL (pz d:ℕ) (ws:W E):∀ e k,
  L5 pz d ws (a6 e) (b9 e) (i8 e) (e6 (fun w=>beq (land (sub pz w.c) d) d) e) k =
   k (a6 (ws.reverse++e)) (b9 (ws.reverse++e)) (i8 (ws.reverse++e)) (e6 (fun w=>beq (land (sub pz w.c) d) d) (ws.reverse++e)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro e k
  have h1:∀ (b:ac),beq (land (sub pz w.c) d) d=b ->
    e6 (fun w=>beq (land (sub pz w.c) d) d) (w::e) =
     .cons w b (b9 e) (lor w.tt (i8 e)) (e6 (fun w=>beq (land (sub pz w.c) d) d) e):=fun b hb=>by
   simp only[e6,hb]
  change AA (motive:=fun _=>ac)
   (L5 pz d tl (a6 (w::e)) (b9 (w::e)) (i8 (w::e)) (.cons w AB (b9 e) (lor w.tt (i8 e)) (e6 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (L5 pz d tl (a6 (w::e)) (b9 (w::e)) (i8 (w::e)) (.cons w AC (b9 e) (lor w.tt (i8 e)) (e6 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (beq (land (sub pz w.c) d) d)=_
  cases hc:beq (land (sub pz w.c) d) d <;>
  . rw[<- h1 _ hc,ih];simp only[be,bd,AF]
lemma U9 (ws:W E) (k:ℕ->f5->ac) :
  Cc ws k=k (a6 ws) (g8 (e7 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change U4 tl (a6 []) (i8 []) (g8 []) _=_;rw[aU];simp only[AN,e7,g8];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g6,g6,z4]
lemma V0 (ws:W E) (k:ℕ->g1->ac) :
  Cd ws k=k (a6 ws) (d7 (e7 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change U5 tl (a6 []) (b9 []) (i8 []) (d7 []) _=_;rw[aV];simp only[AN,e7,d7];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g6,g6,z4]
lemma U3 (pz d:ℕ) (ws:W E) (k:ℕ->d8->ac) :
  Ca pz d ws k=k (a6 ws) (e6 (fun w=>beq (land (sub pz w.c) d) d) (e7 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change L5 pz d tl (a6 []) (b9 []) (i8 []) (e6 (fun w=>beq (land (sub pz w.c) d) d) []) _=_;rw[aL];simp only[AN,e7,e6];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g6,g6,z4]
lemma Ho (ws:W E) (k:ℕ->d8->ac) :
  Ib ws k=k (a6 ws) (e6 (fun _=>AB) (e7 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change T2 tl (a6 []) (b9 []) (i8 []) (e6 (fun _=>AB) []) _=_;rw[Zj];simp only[AN,e7,e6];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g6,g6,z4]
def f1:W E->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def d0:W E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||d0 tl
lemma L3 (l1 l2:W E):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih,bk]
lemma U0 (l1 l2:W E):d0 (l1++l2)=(f1 l1&&&f1 l2)|||d0 l1|||d0 l2:=by
 induction l1 with
 | nil=>simp[f1,d0]
 | cons w tl ih =>
  simp only[ci,d0,f1,L3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f1 tl).testBit r<;>cases (f1 l2).testBit r<;>cases (d0 tl).testBit r<;>cases (d0 l2).testBit r<;>rfl
lemma H6 (l:W E):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,L3,ih];simp[f1,bl]
lemma He (ws:W E):f1 ws=b9 ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w.s1|||f1 tl=lor w.s1 (b9 tl);rw[ih];rfl
lemma K9 (l:W E):d0 l.reverse=d0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,U0,H6,ih];simp only[f1,d0,ct,Nat.and_zero];rw[bo,bl]
lemma Aw (ws:W E):d0 (e7 ws)=d0 ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e7,d0,H6,K9]
lemma Yj (ws:W E):∀ d k,
  S1 ws (a6 d) (b9 d) (d0 d) (i8 d) (e6 (fun _=>AB) d) k =
   k (a6 (ws.reverse++d)) (b9 (ws.reverse++d)) (d0 (ws.reverse++d)) (i8 (ws.reverse++d)) (e6 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k
  have hd:lor (d0 d) (land w.s1 (b9 d))=d0 (w::d):=by
   rw[<- He];change d0 d|||(w.s1&&&f1 d)=(w.s1&&&f1 d)|||d0 d;exact bl _ _
  change S1 tl (a6 (w::d)) (b9 (w::d)) (lor (d0 d) (land w.s1 (b9 d))) (i8 (w::d)) (e6 (fun _=>AB) (w::d)) k=_;rw[hd,ih];simp only[be,bd,AF]
lemma Gw (ws:W E) (k:ℕ->ℕ->d8->ac) :
  Hn ws k=k (a6 ws) (d0 ws) (e6 (fun _=>AB) (e7 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change S1 tl (a6 []) (b9 []) (d0 []) (i8 []) (e6 (fun _=>AB) []) _=_;rw[Yj];simp only[AN,e7,e6]
  have hs0:lor a.s0 (a6 tl.reverse)=a6 (a::tl):=by
   change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g6,g6,z4]
  have d:lor (d0 tl.reverse) (land a.s1 (b9 tl.reverse))=d0 (a::tl):=by
   rw[<- He,H6,K9];change d0 tl|||(a.s1&&&f1 tl)=(a.s1&&&f1 tl)|||d0 tl;exact bl _ _
  rw[hs0,d]
lemma Ax (ws:W E) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih]
lemma G9 (ws:W E) (r:ℕ) :
  (d0 ws).testBit r=AB ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AC->w2.s1.testBit r=AC->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d0,au,ar,BQ,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Ax,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Ax,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v9 (ws:W E) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z5 (ws:W E):∀ s d k,
  v9 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||d0 ws):=by
 induction ws with
 | nil=>intro s d k;simp[v9,f1,d0]
 | cons w tl ih =>
  intro s d k;change v9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f1,h7,bk]
  . simp only[f1,d0,h7,i4];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 tl).testBit r<;>cases (d0 tl).testBit r<;>rfl
def Ie (ws:g1) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=g1.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma bE (ws:g1):∀ s d k,Ie ws s d k=v9 (k5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def j5 (d:ℕ) (w:E):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z8 (d:ℕ) (w:E):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m8 (d:ℕ):W E->ℕ
 | []=>0
 | w::tl=>z8 d w|||m8 d tl
lemma T0 (d:ℕ) (l1 l2:W E) :
  m8 d (l1++l2)=m8 d l1|||m8 d l2:=by
 induction l1 with
 | nil=>simp[m8]
 | cons w tl ih=>simp[m8,ih,bk]
lemma Ak (d:ℕ) (l:W E):m8 d l.reverse=m8 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,T0,ih];simp[m8,bl]
lemma aD (d:ℕ) (ws:W E) (r:ℕ) :
  (m8 d ws).testBit r=ws.any (fun w=>(z8 d w).testBit r):=by
 induction ws with
 | nil=>simp[m8]
 | cons w tl ih=>simp[m8,ih]
def o8 (d:ℕ) (ws:W E) (e:ℕ) (k:ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma T9 (d:ℕ) (ws:W E):∀ e k,
  o8 d ws e k=(ws.all (j5 d)&&k (e|||m8 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,m8]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[h8,ih,all_cons,j5,z8,m8,h7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def M1 (d:ℕ) (ws:g1) (e:ℕ) (k:ℕ->ac):ac:=g1.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma bD (d:ℕ) (ws:g1):∀ e k,M1 d ws e k=o8 d (k5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (M1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (M1 d tl (lor e w.a0) k) (M1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def j6 (f:ℕ) (ws:W E):ac:=v9 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma F3 (d:ℕ) (ws:W E) :
  j6 d ws=(ws.all (j5 (d^^^d0 ws))&&beq (m8 (d^^^d0 ws) ws) d):=by
 unfold j6;rw[z5,T9];simp
def Ap (k h g f:ℕ) (i j:W E) (e:g1):ac :=
 v9 i g 0 fun s1 d1 =>
 v9 j s1 d1 fun i7 d2 =>
 Ie e i7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    M1 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A0 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def e8 (e f d:W E):W E:=e.reverse++(f.reverse++d)
lemma R9 (g:ℕ) (nw:E) (e f:W E) (d:g1) :
  Ap g nw.s0 nw.s1 nw.a0 e f d =
   j6 g (nw::e8 e f (k5 d)):=by
 unfold Ap;rw[z5,z5,bE,z5,F3]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d0 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d0 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (k5 d))|||d0 (k5 d))) =
   d0 (nw::e8 e f (k5 d)):=by
  simp only[e8,d0,U0,L3,K9,H6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d0 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d0 f).testBit r <;>
  cases (f1 (k5 d)).testBit r<;>cases (d0 (k5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d0 (nw::e8 e f (k5 d)) from congrArg (g^^^·) i]
 set h:=g^^^d0 (nw::e8 e f (k5 d))
 simp only[h8,bD,T9,e8,all_cons,all_append,all_reverse,
  j5,z8,m8,T0,Ak,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ba (ws:d8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Hi (ws:d8):∀ s d k,Ba ws s d k=v9 (l9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def D4 (d:ℕ) (ws:d8) (e:ℕ) (k:ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Hh (d:ℕ) (ws:d8):∀ e k,D4 d ws e k=o8 d (l9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (D4 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (D4 d tl (lor e w.a0) k) (D4 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def R6 (j m k l:ℕ) (e:E) (h i:W E) (f:d8):ac :=
 v9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v9 i s1 d1 fun i7 d2 =>
 Ba f i7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AB
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma C4 (i:ℕ) (nw d:E) (f g:W E) (e:d8) :
  R6 i nw.s0 nw.s1 nw.a0 d f g e =
   j6 i (nw::d::e8 f g (l9 e)):=by
 unfold R6;rw[z5,z5,Hi,z5,F3]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f1 f)|||d0 f) |||
    ((lor nw.s1 d.s1|||f1 f)&&&f1 g)|||d0 g) |||
    (((lor nw.s1 d.s1|||f1 f)|||f1 g)&&&f1 (l9 e))|||d0 (l9 e))) =
   d0 (nw::d::e8 f g (l9 e)):=by
  simp only[e8,d0,f1,U0,L3,K9,H6,i4,h7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f1 f).testBit r <;>
  cases (d0 f).testBit r<;>cases (f1 g).testBit r<;>cases (d0 g).testBit r <;>
  cases (f1 (l9 e)).testBit r<;>cases (d0 (l9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d0 (nw::d::e8 f g (l9 e)) from congrArg (i^^^·) j]
 set h:=i^^^d0 (nw::d::e8 f g (l9 e))
 simp only[h8,Hh,T9,e8,all_cons,all_append,all_reverse,
  j5,z8,m8,T0,Ak,h7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def R5 (k h g f:ℕ) (i j:W E) (e:d8):ac :=
 v9 i g 0 fun s1 d1 =>
 v9 j s1 d1 fun i7 d2 =>
 Ba e i7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   D4 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma R1 (g:ℕ) (nw:E) (e f:W E) (d:d8) :
  R5 g nw.s0 nw.s1 nw.a0 e f d =
   j6 g (nw::e8 e f (l9 d)):=by
 unfold R5;rw[z5,z5,Hi,z5,F3]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d0 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d0 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (l9 d))|||d0 (l9 d))) =
   d0 (nw::e8 e f (l9 d)):=by
  simp only[e8,d0,U0,L3,K9,H6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d0 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d0 f).testBit r <;>
  cases (f1 (l9 d)).testBit r<;>cases (d0 (l9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d0 (nw::e8 e f (l9 d)) from congrArg (g^^^·) i]
 set h:=g^^^d0 (nw::e8 e f (l9 d))
 simp only[h8,Hh,T9,e8,all_cons,all_append,all_reverse,
  j5,z8,m8,T0,Ak,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Bt (d:ℕ) (ws:W E)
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
lemma Hp (d:ℕ) (ws:W E) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Bt d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!j5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W E) (f:W E) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!j5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BM];have g:(!j5 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,h8,↓reduceIte] using this
       . simp only[ci,Nat.beq,h8];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Bt;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Hy (d:ℕ) (ws:d8)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 d8.rec (motive:=fun _=>ℕ->ℕ->ac)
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
lemma Hg (d:ℕ) (ws:d8) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Hy d ws k0 k1 k2 k3=Bt d (l9 ws) k0 k1 k2 k3:=by
 have go:∀ (l:d8) (v1 v2:ℕ),
   d8.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ _ _ _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    (l9 l) v1 v2:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl ih =>
   intro v1 v2;dsimp only[l9];rw[ih v1 (succ w.tt),ih (succ w.tt) 0,ih v1 v2];rfl
 exact go ws 0 0
def F8 (z:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma eR (z:ℕ) (ws:W E):F8 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (F8 z xs) AC (beq z x.tt)=_;rw[h8,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def u7 (d z:ℕ) (ws:W E):ac:=AA (AA (AA AC AB (F8 z ws)) AB (beq z d)) AB (beq z 0)
def m9 (z:ℕ) (ws:W E):ac:=AA (AA AC AB (F8 z ws)) AB (beq z 0)
def n1 (d z:ℕ) (ws:W E):ac:=AA (AA AC AB (F8 z ws)) AB (beq z d)
lemma Hl {d z:ℕ} {ws:W E} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map E.tt) :
  u7 d z ws=AC:=by
 unfold u7;simp only[h8,eR]
 have b0:beq z 0=AB:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AB:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=AB:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Yl {d z:ℕ} {ws:W E} (h:u7 d z ws=AC) :
  m9 z ws=AC:=by
 unfold u7 at h;unfold m9;simp only[h8] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:F8 z ws<;>simp_all
lemma Yv {d z:ℕ} {ws:W E} (h:u7 d z ws=AC) :
  n1 d z ws=AC:=by
 unfold u7 at h;unfold n1;simp only[h8] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:F8 z ws<;>simp_all
def Cu (xs d:W E) (k:W E->ac):ac:=AD (motive:=fun _=>W E->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Im (xs:W E):∀ d k,Cu xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change Cu xs (x::d) k=_;rw[ih];simp
def Cf (xs ys:W E) (k:W E->ac):ac :=
 AD (motive:=fun _=>(W E->ac)->ac) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Ii (xs ys:W E):∀ k,Cf xs ys k=k (xs++ys):=by
 induction xs with
 | nil=>intro _;rfl
 | cons x tl ih=>intro k;change Cf tl ys (fun r=>k (x::r))=_;rw[ih];rfl
def Bo (l:f5) (d:W E) (k:W E->ac):ac :=
 f5.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Bp (l:g1) (d:W E) (k:W E->ac):ac :=
 g1.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Bi (l:d8) (d:W E) (k:W E->ac):ac :=
 d8.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Hu (l:f5):∀ d k,Bo l d k=k ((M2 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>intro d k;change Bo tl (w::d) k=_;rw[ih];simp[M2]
lemma Hv (l:g1):∀ d k,Bp l d k=k ((k5 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Bp tl (w::d) k=_;rw[ih];simp[k5]
lemma Ht (l:d8):∀ d k,Bi l d k=k ((l9 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Bi tl (w::d) k=_;rw[ih];simp[l9]
def r7:W E->Option (E×W E)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match r7 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Ao (xs:W E) (h:E):r7 (xs++[h])=some (h,xs):=by
 induction xs with
 | nil=>rfl
 | cons x tl ih =>
  cases tl with
  | nil=>rfl
  | cons y ys=>change (match r7 ((y::ys)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[ih]
def n5 (f e d:W E):W E :=
 match r7 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma bN (initP:W E) (h:E) (e d:W E) :
  n5 (initP++[h]) e d=h::(d.reverse++(e++initP)):=by
 simp[n5,Ao]
lemma A4 (f e d:W E):AW (n5 f e d) (e8 f e d):=by
 unfold n5 e8
 cases f with
 | nil =>
  simp only[r7,BN,cq];exact (List.perm_append_comm.trans ((AO e).symm.append (AO d)))
 | cons x xs =>
  have g:∃ initP h,x::xs=initP++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::xs) (by simp);exact ⟨(x::xs).dropLast,(x::xs).getLast (by simp),this.symm⟩
  rcases g with ⟨initP,h,i⟩;rw[i,Ao,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AO d).append ((AO e).symm.append (AO initP).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right d List.perm_append_comm).trans
     (by rw[bd];exact List.Perm.refl _)))
def K8 (d e:W E) (k:ac->E->W E->ac):ac :=
 AD (motive:=fun _=>(ac->E->W E->ac)->ac)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>ac)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Cf e initP fun m=>k hasH h m)
lemma Aj (e f:W E) (k:ac->E->W E->ac) :
  K8 e f k =
   match r7 e with
   | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ f
   | some (h,initP)=>k AC h (f++initP):=by
 have go:∀ (l:W E) (c:ac->E->W E->ac),
   AD (motive:=fun _=>(ac->E->W E->ac)->ac)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x tl ih c=>AD (motive:=fun _=>ac) (c AC x []) (fun _ _ _=>ih fun d h tail=>c d h (x::tail)) tl)
    l c =
   match r7 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x tl ih =>
   intro c
   cases tl with
   | nil=>rfl
   | cons y ys =>
    have i:∃ h' t',r7 (y::ys)=some (h',t'):=by
     have g:=(List.dropLast_append_getLast (l:=y::ys) (by simp)).symm;exact ⟨(y::ys).getLast (by simp),(y::ys).dropLast,(congrArg r7 g).trans (Ao _ _)⟩
    obtain ⟨h',t',j⟩:=i;exact (ih (fun d h tail=>c d h (x::tail))).trans (by simp[r7,j])
 unfold K8;rw[go]
 cases r7 e with
 | none=>simp[Ii]
 | some p=>simp[Ii]
def I6 (e f:W E) (d:f5) (k:W E->ac):ac :=
 K8 e f fun hasH h m=>Bo d m fun r0=>AA (k r0) (k (h::r0)) hasH
def D8 (e f:W E) (d:g1) (k:W E->ac):ac :=
 K8 e f fun hasH h m=>Bp d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z7 (e f:W E) (d:d8) (k:W E->ac):ac :=
 K8 e f fun hasH h m=>Bi d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma Bd (e f:W E) (d:f5) (k:W E->ac) :
  I6 e f d k=k (n5 e f (M2 d)):=by
 unfold I6 n5;rw[Aj]
 cases r7 e with
 | none=>simp[Hu]
 | some p=>simp[Hu]
lemma t6 (e f:W E) (d:g1) (k:W E->ac) :
  D8 e f d k=k (n5 e f (k5 d)):=by
 unfold D8 n5;rw[Aj]
 cases r7 e with
 | none=>simp[Hv]
 | some p=>simp[Hv]
lemma z6 (e f:W E) (d:d8) (k:W E->ac) :
  z7 e f d k=k (n5 e f (l9 d)):=by
 unfold z7 n5;rw[Aj]
 cases r7 e with
 | none=>simp[Ht]
 | some p=>simp[Ht]
lemma cT {l1 l2:W E} (h:AW l1 l2):f1 l1=f1 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[f1,ih]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma cS {l1 l2:W E} (h:AW l1 l2):d0 l1=d0 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih =>
  have hs:=cT ‹_›;simp[d0,hs,ih]
 | swap x y l =>
  simp only[d0,f1];apply aw;intro r;simp only[au,ar]
  cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (d0 l).testBit r<;>rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma bC (d:ℕ) {l1 l2:W E} (h:AW l1 l2):m8 d l1=m8 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[m8,ih]
 | swap x y l=>simp[m8,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Hj (d:ℕ) {l1 l2:W E} (h:AW l1 l2):j6 d l1=j6 d l2:=by
 rw[F3,F3,cS h,bC _ h]
 have e:l1.all (j5 (d^^^d0 l2))=l2.all (j5 (d^^^d0 l2)):=by
  cases ha:l1.all (j5 (d^^^d0 l2))<;>cases hb:l2.all (j5 (d^^^d0 l2))
  . rfl
  . exfalso;rw[bt] at hb;have:l1.all (j5 (d^^^d0 l2))=AC:=bt.mpr (fun x hx=>hb x (h.subset hx));rw[this] at ha;cases ha
  . exfalso;rw[bt] at ha;have:l2.all (j5 (d^^^d0 l2))=AC:=bt.mpr (fun x hx=>ha x (h.symm.subset hx));rw[this] at hb;cases hb
  . rfl
 rw[e]
lemma C7 (g:ℕ) (nw:E) (e f d:W E) :
  j6 g (nw::n5 e f d)=j6 g (nw::e8 e f d) :=
 Hj g (List.Perm.cons nw (A4 e f d))
lemma y9 (h:ℕ) (nw d:E) (f g e:W E) :
  j6 h (nw::d::n5 f g e)=j6 h (nw::d::e8 f g e) :=
 Hj h (List.Perm.cons nw (List.Perm.cons d (A4 f g e)))
lemma I0 (d:ac) {l1 l2:W E} (h:AW l1 l2):a7 d l1=a7 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n0,ih]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
def w5 (d:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Hz (d:ℕ) (ws:W E):w5 d ws=(ws.map E.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w5];rfl
  | cons _ _=>simp[w5]
def w7 (nb:ac) (d e:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B0 (nb:ac) (f d e:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h9 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y0 (ws:W E):h9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change h9 _+1=_+1;rw[ih]
def j3 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j4 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Bu (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (l j:W E):ac :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (a6 l) (a6 j)) a.a0;
      AE (motive:=fun _=>ac) AB (fun tt _ =>
      AE (motive:=fun _=>ac) AB (fun m _ =>
      AE (motive:=fun _=>ac) AB (fun n _ =>
       Cu l j fun r =>
        let nw:E:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (u7 k tt ws))
    (beq (land f d) d))
  (D9 ls a.tt tt)
def t7 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W E->ac) (ws:W E):W E->W E->ac:=fun l f=>AD (motive:=fun _=>W E->ac) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Bu k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev y7:=E->E->ℕ->ℕ->W E->W E->f5->ℕ->ac
abbrev r6:=E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->g1->ℕ->ac
abbrev t8:=E->ac->E->ac->ℕ->ℕ->W E->W E->d8->ℕ->ac
abbrev J7:=E->E->W E->W E->f5->ℕ->ℕ->ℕ->ℕ->ℕ->ac
abbrev J8:=E->E->W E->W E->d8->ℕ->ac
def S2 (e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (n o:W E) (i:f5) (tt k l h g:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j3 d tt k l h g m a b fun nw =>
     I6 n o i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (m9 tt ws))
  (beq (land f e) e)
def S7 (k e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (o p:W E) (i:f5) (tt l m h g:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j4 d tt l m h g n a b fun nw =>
     I6 o p i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n1 k tt ws))
  (beq (land f e) e)
def E8 (p f d pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (n j:ℕ) (m o:W E) (k:f5) (tt:ℕ):ac :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (S2 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def E9 (m q f d pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (o j:ℕ) (n p:W E) (k:f5) (tt:ℕ):ac :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (S7 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def G1 (h j:y7) (a:E) (i:W E) (k:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s0)) AC (j a b f d i g e (lor a.tt b.tt))) AC (h a b f d i g e (land a.tt b.tt)))
  k m0 p0
def Fh (ls:ℕ) (j h:y7) (a:E) (i:W E) (k:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a b f d i g e tt) AB (ble tt ls))
     (AA (h a b f d i g e (lor a.tt b.tt)) AC (j a b f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p0
def Fg (ls:ℕ) (f j:y7) (a:E) (i:W E) (k:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s0)) AC (j a b g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a b g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a b g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p0
def N3 (ls:ℕ) (h:y7) (a:E) (j:W E) (i:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (h a b f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p0
def M5 (h:y7) (a:E) (j:W E) (i:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (h a b f d j g e (lor a.tt b.tt)))
  i m0 p0
def N2 (ls:ℕ) (j h:y7) (a:E) (i:W E) (k:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a b f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (M5 h a i d (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p0
def N4 (e h:y7) (l1:f5) (d:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih g d=>AA (ih (a::g) (lor d a.s0)) AC (G1 e h a g f [] d))
  l1 d p0
def Cr (ls:ℕ) (e g:y7) (l1:f5) (d:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih h d =>
   AA (ih (a::h) (lor d a.s0)) AC (AA
     (AA (Fg ls e g a h f [] d) (Fh ls e g a h f [] d) (ble a.tt ls))
     (G1 e g a h f [] d) (beq a.tt ls)))
  l1 d p0
def N5 (ls:ℕ) (h f:y7) (l1:f5) (d:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih g d =>
   AA
    (AA (ih (a2::g) (lor d a2.s0)) AC
     (AA (N2 ls h f a2 g e [] d) (N3 ls f a2 g e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def F6 (ls:ℕ) (d e:y7) (l1:f5):ac :=
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ f _ =>
    AA (Cr ls d e l1 [] 0)
     (AA (N5 ls d e f [a] a.s0) AC (G1 d e a [] f [] 0))
     (beq a.tt ls))
   l1)
  (N4 d e l1 [] 0)
  (beq ls 0)
def Y4 (m:ℕ) (dA dO:J7) (a:E) (zt zl zh:ℕ) (l:W E) (n:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Ck (n ls:ℕ) (dO:J7) (a:E) (zt zl zh:ℕ) (m:W E) (l:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
def Bw (n:ℕ) (dO:J7) (a:E) (zt zl zh:ℕ) (m:W E) (l:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Cj (m ls:ℕ) (dA dO:J7) (a:E) (zt zl zh:ℕ) (l:W E) (n:f5) (m0:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
    (AA (Bw m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Cm (g ls:ℕ) (dA dO:J7) (l1:f5) (d:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Cj g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Ck g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Cl (g:ℕ) (dA dO:J7) (l1:f5) (d:W E) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Y4 g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F0 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E)
  (j:f5) (_pre:W E) (_pre0:ℕ):ac :=
 let dA:=S2 e d pz f ws
 let dO:=S7 i e d pz f ws
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ h _ =>
    AA
     (F6 ls (E8 g e d pz f ws) (E9 i g e d pz f ws) j)
     (AA (Cm g ls dA dO h [a] a.s0) AC (Y4 g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   j)
  (Cl g dA dO j [] 0)
  (beq ls 0)
def D6 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (t:ac) (a b:E) (z1 y:ℕ) (v z:W E) (s:f5) (tt i n u:ℕ):ac :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:E->W E->ac):ac :=
  AA AB
   (let x:=xor l m
    AA
     (j3 e tt n u m l x a b fun nw=>I6 v z s fun r=>k nw r)
     (j4 e tt n u m l x a b fun nw=>I6 v z s fun r=>k nw r)
     t)
   (AA (m9 tt ws) (n1 z0 tt ws) t)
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
def L6 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (p:f5) (_pre:W E) (_pre0:ℕ):ac :=
 F6 ls
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (D6 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (D6 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  p
def y5 (j m:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def C3 (ls:ℕ) (m j:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def C2 (ls:ℕ) (g m:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def B8 (ls:ℕ) (j:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def A9 (j:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def B7 (ls:ℕ) (m j:r6) (a:E) (k:W E) (l:g1) (m0:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (A9 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def B9 (f i:r6) (l2:g1) (d:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (y5 f i a h g [] e d))
  l2 d p1 p0
def C0 (ls:ℕ) (e h:r6) (l2:g1) (d:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (C2 ls e h a i g [] f d) (C3 ls e h a i g [] f d) (ble a.tt ls))
     (y5 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def C1 (ls:ℕ) (i g:r6) (l2:g1) (d:W E) (p1 p0:ℕ):ac :=
 g1.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (B7 ls i g a2 h e [] f d) (B8 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def v7 (ls:ℕ) (d e:r6) (l2:g1):ac :=
 AA
  (g1.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ f _ =>
    AA (C0 ls d e l2 [] 0 0)
     (AA (C1 ls d e f [a] a.s1 a.s0) AC (y5 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (B9 d e l2 [] 0 0)
  (beq ls 0)
def G2 (h j:t8) (a:E) (ka:ac) (i:W E) (k:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Fj (ls:ℕ) (j h:t8) (a:E) (ka:ac) (i:W E) (k:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Fi (ls:ℕ) (f j:t8) (a:E) (ka:ac) (i:W E) (k:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def N7 (ls:ℕ) (h:t8) (a:E) (ka:ac) (j:W E) (i:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def M6 (h:t8) (a:E) (ka:ac) (j:W E) (i:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def N6 (ls:ℕ) (j h:t8) (a:E) (ka:ac) (i:W E) (k:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (M6 h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def N8 (e i:t8) (l1:d8) (g:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (G2 e i a ka h f [] d))
  l1 g p1
def Cs (ls:ℕ) (d g:t8) (l1:d8) (i:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Fi ls d g a ka h f [] e) (Fj ls d g a ka h f [] e) (ble a.tt ls))
     (G2 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def N9 (ls:ℕ) (h f:t8) (l1:d8) (i:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (N6 ls h f a2 ka2 g d [] e) (N7 ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def u6 (ls:ℕ) (d e:t8) (l1:d8):ac :=
 AA
  (d8.rec (motive:=fun _=>ac) AB
   (fun a ka _ _ f _ =>
    AA (Cs ls d e l1 [] 0)
     (AA (N9 ls d e f [a] a.s1) AC (G2 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (N8 d e l1 [] 0)
  (beq ls 0)
def L7 (d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (m n:W E) (j:d8) (tt g:ℕ):ac :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j3 d tt f i h e l a b fun nw=>z7 m n j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (m9 tt ws)
def M0 (l d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (n o:W E) (j:d8) (tt g:ℕ):ac :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j4 d tt f i h e m a b fun nw=>z7 n o j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 l tt ws)
def F4 (q f e:ℕ) (o:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (n p:W E) (k:d8) (tt t m s g:ℕ):ac :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j3 e tt m s h g l a b fun nw=>z7 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (m9 tt ws)) (R6 q h g l d n p k)) (A0 q j h l d.s0 d.a0)) (beq (land i f) f)
def F5 (s q f e:ℕ) (o:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (n p:W E) (k:d8) (tt u m t g:ℕ):ac :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j4 e tt m t h g l a b fun nw=>z7 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n1 s tt ws)) (R6 q h g l d n p k)) (A0 q j h l d.s0 d.a0)) (beq (land i f) f)
def Av (m f e:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j q:W E) (k:d8) (tt p i n g:ℕ):ac :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j3 e tt i n h g o a b fun nw=>z7 j q k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (m9 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Ay (n m f e:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j s:W E) (k:d8) (tt q i o g:ℕ):ac :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j4 e tt i o h g p a b fun nw=>z7 j s k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n1 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def T4 (e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (i j:W E) (g:d8) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB (L7 d h ws a b i j g tt f) (beq (land f e) e)
def T5 (i e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (j k:W E) (g:d8) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB (M0 i d h ws a b j k g tt f) (beq (land f e) e)
def C8 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j f:ℕ) (i k:W E) (g:d8) (tt:ℕ):ac:=AA AB (T4 e d pz h ws a b i k g tt) (beq (lor (lor j f) (xor (land a.lo b.lo) (land a.hi b.hi))) l)
def D0 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (k f:ℕ) (j l:W E) (g:d8) (tt:ℕ):ac:=AA AB (T5 i e d pz h ws a b j l g tt) (beq (lor (lor k f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m)
def S5 (l e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (s p:ℕ) (q r:W E) (i:d8) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (F4 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (L7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def S9 (k m e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (t q:ℕ) (r s:W E) (i:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (F5 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (M0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (s r:ℕ) (p q:W E) (h:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Av j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (F4 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (F4 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (L7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (t s:ℕ) (q r:W E) (h:d8) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Ay j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (F5 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (F5 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (M0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def M4 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:d8) (tt:ℕ):ac :=
 AA
  (AA (C8 l e d pz h ws a b j f i k g tt)
       (S5 l e d pz h ws a b b j f i k g tt) kb)
  (AA (S5 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def M8 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:d8) (tt:ℕ):ac :=
 AA
  (AA (D0 i m e d pz h ws a b k f j l g tt)
       (S9 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (S9 i m e d pz h ws a b a k f j l g tt)
       (p6 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Y5 (i:ℕ) (dA dO:J8) (a:E) (zt zl zh:ℕ) (h:W E) (j:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g e (lor zt b.tt))
      (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    AC
    (AA AB (dA a b h g e (land zt b.tt))
     (beq (lor (lor f d) (xor (land zl b.lo) (land zh b.hi))) i)))
  j m0 p1
def Co (j ls:ℕ) (dO:J8) (a:E) (zt zl zh:ℕ) (i:W E) (h:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
def Bx (j:ℕ) (dO:J8) (a:E) (zt zl zh:ℕ) (i:W E) (h:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC
    (AA AB (dO a b i g e (lor zt b.tt))
     (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) j)))
  h m0 p1
def Cn (i ls:ℕ) (dA dO:J8) (a:E) (zt zl zh:ℕ) (h:W E) (j:d8) (m0:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
    (AA (Bx i dO a zt zl zh h d (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g d (lor zt b.tt))
      (beq (lor (lor f e) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    (ble q ls))
  j m0 p1
def Cq (h ls:ℕ) (dA dO:J8) (l1:d8) (g:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (lor e a2.s1)) AC
     (AA (Cn h ls dA dO a2 a2.tt a2.lo a2.hi f d [] e)
      (Co h ls dO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 g p1
def Cp (h:ℕ) (dA dO:J8) (l1:d8) (f:W E) (p1:ℕ):ac :=
 d8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ _ e ih g d =>
   AA (ih (a::g) (lor d a.s1)) AC (Y5 h dA dO a a.tt a.lo a.hi g e [] d))
  l1 f p1
def T3 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (l1:d8):ac :=
 let dA:=T4 e d pz f ws
 let dO:=T5 i e d pz f ws
 AA
  (d8.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ h _ =>
    AA
     (u6 ls (fun a _ b _=>C8 g e d pz f ws a b)
             (fun a _ b _=>D0 i g e d pz f ws a b) l1)
     (AA (Cq g ls dA dO h [a] a.s1) AC (Y5 g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   l1)
  (Cp g dA dO l1 [] 0)
  (beq ls 0)
def Bq (h g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E):ac :=
 Ca pz e ws fun _ i =>
  u6 ls (M4 g e d pz f ws) (M8 h g e d pz f ws) i
def Br (m l e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d8) (v1:ℕ):ac :=
 let ck (w:E):=beq (land (sub pz w.c) e) e
 let drA:=C8 l e d pz k ws
 let drO:=D0 m l e d pz k ws
 let doA:=M4 l e d pz k ws
 let doO:=M8 m l e d pz k ws
 u6 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Bs (m l e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d8) (v1 v2:ℕ):ac :=
 let ck (w:E):=beq (land (sub pz w.c) e) e
 let drA:=C8 l e d pz k ws
 let drO:=D0 m l e d pz k ws
 let doA:=M4 l e d pz k ws
 let doO:=M8 m l e d pz k ws
 u6 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def I9 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d8):ac :=
 AA
  (Hy (xor i dup) l1d
   (AA (t7 g i e h ls pz AC j ws ws []) AC (Bq g i e d ls pz f ws))
   (fun v1=>AA (t7 g i e h ls pz AC j ws ws []) AC (Br g i e d ls pz f ws l1d v1))
   (Bs g i e d ls pz f ws l1d)
   (T3 g i e d ls pz f ws l1d))
  (AA (t7 g i e h ls pz AC j ws ws []) AC
   (Ca pz e ws fun _ k =>
    u6 ls (p5 i e d pz AC f ws) (p6 g i e d pz AC f ws) k))
  (beq h i)
def K5 (j g e pz:ℕ) (q:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (t o:ℕ) (p s:W E) (k:d8) (tt:ℕ):ac :=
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
       (j3 e tt l n h f m a b fun nw =>
        z7 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (m9 tt ws))
      (R5 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def K7 (t j g e pz:ℕ) (q:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (u o:ℕ) (p s:W E) (k:d8) (tt:ℕ):ac :=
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
        z7 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n1 t tt ws))
      (R5 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bl (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W E->ac) (ws:W E) (l2:g1):ac :=
 let bOneG (z:ac) (a b:E) (s l t m:ℕ) (n o:W E) (f:g1) (tt e w z0:ℕ):ac :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:E->W E->ac):ac :=
   AA AB
    (AA
     (j3 g tt w z0 j i p a b fun nw=>D8 n o f fun r=>k nw r)
     (j4 g tt w z0 j i p a b fun nw=>D8 n o f fun r=>k nw r)
     z)
    (AA (m9 tt ws) (n1 zb tt ws) z)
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
       (Ap q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:E) (s l t m:ℕ) (n o:W E) (f:g1) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:E) (s l t m:ℕ) (n o:W E) (f:g1) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 v7 ls z2 za l2
def N0 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (j:d8):ac :=
 AA
  (u6 ls (fun a _ b _=>K5 h e d pz f ws a b)
          (fun a _ b _=>K7 i h e d pz f ws a b) j)
  (Cd ws fun _ l2=>Bl i h e d ls pz f ws l2)
  (beq g h)
def N1 (za u d g ls pz:ℕ) (y:ac) (j:ℕ->ℕ->W E->ac) (ws:W E) (l2:g1):ac :=
 let bOneG (v:ac) (a b:E) (s i:ℕ) (m o:W E) (f:g1) (tt e h l:ℕ):ac :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:E->W E->ac):ac :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j3 g tt h l w p z a b fun nw=>D8 m o f fun r=>k nw r)
      (j4 g tt h l w p z a b fun nw=>D8 m o f fun r=>k nw r)
      v)
    (AA (m9 tt ws) (n1 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (j6 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:E) (s i _ _:ℕ) (m o:W E) (f:g1) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:E) (s i _ _:ℕ) (m o:W E) (f:g1) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 v7 ls x z2 l2
def U6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=h9 ws;let d:=succ nk;AA (AA AB (Cc ws fun h l0=>AA AB (AA (L6 j k g e d sz ls pz f ws l0 [] 0) (F0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AC (w5 i ws)
def V1 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=h9 ws;let e:=succ nk;AA (AA AB (AA (AA (AA (Cd ws fun d l2=>AA (t7 h k g d ls pz AC i ws ws []) AC (N1 h k g f ls pz (beq (succ (succ sz)) e) j ws l2)) (Hn ws fun d dup l1d=>I9 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e)) (Ib ws fun d m=>AA (t7 h k g d ls pz AB i ws ws []) AC (N0 h k g f d ls pz j ws m)) (beq sz e)) (Cc ws fun d l0=>AA AB (F0 h k g f ls pz i ws l0 [] 0) (beq d k)) (beq sz (succ e))) (ble sz (succ e))) AC (w5 l ws)
def x6 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>w5 d ws,fun _ _ ws=>w5 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>w7 AB d f ws,fun _ _ ws=>w7 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>B0 AB h d f ws,fun _ _ ws=>B0 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun ih0 ih1=>(U6 h d i g e (succ (succ k2)) ih0,V1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l5 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W E):ac:=if nb then (x6 g d e h f k).2 ls pz ws else (x6 g d e h f k).1 ls pz ws
lemma S3 (f e g h d k:ℕ) :
  x6 f e g h d (k+3) =
   (U6 f e h d (shiftRight d 5) (k+2)
    (x6 f e g h d (k+2)).1,
    V1 f e h d (shiftRight d 5) (k+2)
    (x6 f e g h d (k+2)).1
    (x6 f e g h d (k+2)).2):=by
 rfl
def w6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E):W g4:=if chkT then (if beq (a7 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j6 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def n8 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E)
  (a b:E) (sa sb pmCut:ℕ) (r u:W E) (h:ac):W g4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n1 v tt ws else m9 tt ws) then [] else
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
 let nw:E:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (a7 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A0 g other j n a.s0 a.a0)
  then w6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A0 g other j n b.s0 b.a0)
  then w6 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def D5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E) (a:E) (sa:ℕ) (j:W E) :
  W E->W E->ℕ->W g4
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=c9 d b
  let r:=e8 j k g
  n8 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  n8 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  D5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k6 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W g4
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=c9 d a
  D5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k6 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def I2 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W E) (a:E) (f:ℕ) (r k:W E):W g4 :=
 let tt:=xor h a.tt
 if !D9 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !u7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:E:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (a7 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W g4
 | [],_,_=>[]
 | a::post,h,d =>
  I2 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p4 (f g e nk:ℕ) (p:ac×g4):W (ac×g4) :=
 let sz:=h9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (a7 AB p.2.ws) g then
   (k6 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k6 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma m6 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AC then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E) (f:g4->ac) :
  (w6 d chkT chkS ls pz c).any f =
   if chkT then (beq (a7 AB c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (j6 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold w6;cases chkT<;>cases chkS<;>cases beq (a7 AB c) d<;>cases j6 d c<;>simp
lemma Yy (nw a b:E) (e f d:W E) :
  a7 AB (nw::a::b::e8 e f d) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e8,g6,n0,A3,z4,c9,h7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a7 AB e).testBit r<;>cases (a7 AB f).testBit r<;>cases (a7 AB d).testBit r<;>rfl
lemma Zf (nw a:E) (e f d:W E) :
  a7 AB (nw::a::e8 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 simp only[e8,g6,n0,A3,z4,c9,h7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a7 AB e).testBit r<;>cases (a7 AB f).testBit r<;>cases (a7 AB d).testBit r<;>rfl
def j8 (w g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E)
  (a b:E) (sa sb pmCut:ℕ) (v z p:W E) (h:ac):W g4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n1 w tt ws else m9 tt ws) then [] else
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
 let nw:E:=⟨tt,q,s,j,m,n,x,y,zc,znc⟩
 let r:=n5 v z p
 let other:=lor pmCut (a7 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A0 g other j n a.s0 a.a0)
  then w6 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A0 g other j n b.s0 b.a0)
  then w6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma Xz (j k h:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W E)
  (a b:E) (f e:W E) (i:ac) (P:g4->ac) :
  (j8 j k h d g sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d []) (a7 d f)) [] f e i).any P =
  (n8 j k h d g sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d []) (a7 d e)) (e8 [] e f) f i).any P:=by
 have l:lor (lor (a7 d []) (a7 d f)) (a7 d e)=lor (lor (a7 d []) (a7 d e)) (a7 d f):=by
  simp only[x7,h7,BZ];exact bl _ _
 have hr:n5 [] f e=e8 [] e f:=by simp[n5,e8,r7]
 unfold j8 n8;simp only[l,hr,List.isEmpty_nil]
lemma Xv (k n i:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W E)
  (h a b:E) (initP g f:W E) (e:ac) (P:g4->ac) :
  (j8 k n i d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (initP++[h])) (a7 d g)) (initP++[h]) g f e).any P =
  (n8 k n i d j sz ls pz ws b a (c9 d b) (c9 d a) (lor (a7 d (f++[h])) (a7 d g.reverse)) (e8 (f++[h]) g.reverse initP) initP e).any P:=by
 have s:lor (lor (a7 d (initP++[h])) (a7 d g)) (a7 d f) =
   lor (lor (a7 d (f++[h])) (a7 d g.reverse)) (a7 d initP):=by
  simp only[A3,n0,x7,z4,h7,ct];apply aw;intro r;simp only[au]
  cases (a7 d initP).testBit r<;>cases (c9 d h).testBit r<;>cases (a7 d g).testBit r<;>cases (a7 d f).testBit r<;>rfl
 have hr:n5 (initP++[h]) g f=e8 (f++[h]) g.reverse initP:=by
  simp[bN,e8]
 have v:(initP++[h]).isEmpty=AB:=by cases initP<;>rfl
 have o:(if e then lor a.tt b.tt else land a.tt b.tt)=(if e then lor b.tt a.tt else land b.tt a.tt):=by
  cases e<;>simp[bo,bl]
 have q:i2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt) =
   i2 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt):=by
  rw[o];cases h1:i2 ls a.tt b.tt _<;>cases h2:i2 ls b.tt a.tt _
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
 unfold j8 n8;dsimp only;rw[q];simp only[s,hr,v,o,p,u,t,hlo,hhi,m]
 cases i2 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ai,ae,↓reduceIte]
   cases beq (land (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ai,ae,↓reduceIte]
     cases (if e then n1 k (if e then lor b.tt a.tt else land b.tt a.tt) ws else m9 (if e then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ai,ae,↓reduceIte,aq];exact l _ _ _ _
lemma t1 {x:E} {tl m r:W E} (h:x::tl=m.reverse++r) :
  (m=[]/\x::tl=r)\/∃ m',m=m'++[x]/\tl=m'.reverse++r:=by
 cases hm:m.reverse with
 | nil =>
  left;have h0:m=[]:=by simpa using congrArg BU hm
  exact ⟨h0,by simpa[h0] using h⟩
 | cons y ys =>
  rw[hm] at h;simp only[ci,cs] at h;exact inr ⟨ys.reverse,by have:=congrArg BU hm;simpa[be,h.1] using this,by simpa using h.2⟩
lemma z3 {ls a b z:ℕ} (h:i2 ls a b z=AC) (h0:ls≠0) (ha:a≠ls) (hb:b≠ls):ls < z:=by
 rcases (o7 ..).mp h with rfl | rfl | rfl | hlt
 . exact absurd rfl h0
 . exact absurd rfl ha
 . exact absurd rfl hb
 . exact hlt
lemma Xy (k m j:ℕ) (d:ac) (i sz ls pz:ℕ) (ws:W E)
  (a:E) (g:W E) (P:g4->ac) :
  ∀ l e,
   (D5 k m j d i sz ls pz ws a (c9 d a) g l e (lor (a7 d g) (a7 d e))).any P=AC <->
   ∃ m1 b f,l=m1.reverse++b::f /\
    ((n8 k m j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d g) (a7 d (m1++e))) (e8 g (m1++e) f) f AB).any P=AC \/
     (n8 k m j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d g) (a7 d (m1++e))) (e8 g (m1++e) f) f AC).any P=AC):=by
 have p:∀ (g e:W E) (b:E),lor (lor (a7 d g) (a7 d e)) (c9 d b)=lor (a7 d g) (a7 d (b::e)):=fun g e b=>by
  change (a7 d g|||a7 d e)|||c9 d b=a7 d g|||(c9 d b|||a7 d e);rw[bk,bl (a7 d e) (c9 d b)]
 intro l;induction l with
 | nil =>
  intro e;simp only[D5,bc,ae,false_iff,not_exists,not_and];intro m1 b f h;cases m1.reverse<;>simp at h
 | cons b f ih =>
  intro e;simp only[D5,aq,af,p,ih (b::e)];constructor
  . rintro ((h1 | h2) | ⟨m1,b',post',o,h3⟩)
    . exact ⟨[],b,f,rfl,inl (by simpa using h1)⟩
    . exact ⟨[],b,f,rfl,inr (by simpa using h2)⟩
    . exact ⟨m1++[b],b',post',by simpa[AL,bd] using o,by simpa[bd] using h3⟩
  . rintro ⟨m1,b',post',o,h3⟩;rcases t1 o with ⟨rfl,h0⟩ | ⟨m',rfl,n⟩
    . simp only[cs] at h0;rcases h0 with ⟨rfl,rfl⟩;rcases h3 with h1 | h2
      . exact inl (inl (by simpa using h1))
      . exact inl (inr (by simpa using h2))
    . exact inr ⟨m',b',post',n,by simpa[bd] using h3⟩
lemma Ya (l n k:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W E) (P:g4->ac) :
  ∀ m f,
   (k6 l n k d j sz ls pz ws m f (a7 d f)).any P=AC <->
   ∃ p1 a i b e,m=p1.reverse++a::(i.reverse++b::e) /\
    ((n8 l n k d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (p1++f)) (a7 d i)) (e8 (p1++f) i e) e AB).any P=AC \/
     (n8 l n k d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (p1++f)) (a7 d i)) (e8 (p1++f) i e) e AC).any P=AC):=by
 have o:∀ (x:E) (xs:W E),lor (a7 d xs) (c9 d x)=a7 d (x::xs):=fun x xs=>by
  change a7 d xs|||c9 d x=c9 d x|||a7 d xs;exact bl _ _
 have h0:∀ f:W E,a7 d f=lor (a7 d f) (a7 d []):=fun f=>by
  change a7 d f=a7 d f|||0;simp
 intro m;induction m with
 | nil =>
  intro f;simp only[k6,bc,ae,false_iff,not_exists,not_and];intro p1 a i b e h;cases p1.reverse<;>simp at h
 | cons a rest ih =>
  intro f;simp only[k6,aq,af,o,ih (a::f)];rw[h0 f,Xy];constructor
  . rintro (⟨i,b,e,g,h1⟩ | ⟨p1,a',i,b,e,g,h2⟩)
    . exact ⟨[],a,i,b,e,by simpa using congrArg (a::·) g,by simpa using h1⟩
    . exact ⟨p1++[a],a',i,b,e,by simpa[AL,bd] using congrArg (a::·) g,by simpa[bd] using h2⟩
  . rintro ⟨p1,a',i,b,e,p,h1⟩;rcases t1 p with ⟨rfl,h0'⟩ | ⟨p',rfl,g⟩
    . simp only[cs] at h0';rcases h0' with ⟨rfl,g⟩;exact inl ⟨i,b,e,g,by simpa using h1⟩
    . exact inr ⟨p',a',i,b,e,g,by simpa[bd] using h1⟩
lemma Fx (k l j:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E) (P:g4->ac) :
  (k6 k l j d e sz ls pz ws ws [] 0).any P=AC <->
  ∃ i a g b f,e7 ws=i.reverse++a::(g.reverse++b::f) /\
   ((j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
    (j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC):=by
 have m:=Ya k l j d e sz ls pz ws P ws [];simp only[x7,AN] at m;rw[m]
 have n:∀ (h:E) (tl:W E) (dir:ac),
   (∃ i a g b f,h::tl=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (n8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e8 i g f) f AB).any P=AC \/
     (n8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e8 i g f) f AC).any P=AC
     else
     (j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
     (j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC)) ->
   (∃ i a g b f,h::tl.reverse=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
     (j8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC
     else
     (n8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e8 i g f) f AB).any P=AC \/
     (n8 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e8 i g f) f AC).any P=AC)):=by
  rintro h tl dir ⟨i,a,g,b,f,q,o⟩;rcases t1 q with ⟨rfl,h0⟩ | ⟨p',rfl,p⟩
  . simp only[cs] at h0;rcases h0 with ⟨rfl,p⟩;refine ⟨[],h,f,b,g,?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simpa using this
    . cases dir<;>simpa only[↓reduceIte,ae,Xz] using o
  . refine ⟨f++[h],b,g.reverse,a,p',?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simp only[AL,List.reverse_singleton,AF,AQ];exact congrArg (h::·) this
    . cases dir<;>simpa only[↓reduceIte,ae,Xv,AQ] using o
 cases ws with
 | nil =>
  simp only[e7];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h tl =>
  simp only[e7];constructor
  . exact fun hx=>by simpa only[↓reduceIte] using n h tl AC (by simpa only[↓reduceIte] using hx)
  . exact fun hx=>by simpa only[ae,↓reduceIte,AQ] using n h tl.reverse AB (by simpa only[ae,↓reduceIte] using hx)
lemma B6 (x:E) (xs:W E):lor (b9 xs) x.s1=b9 (x::xs):=bl _ _
lemma B4 (x:E) (xs:W E):lor (a6 xs) x.s0=a6 (x::xs):=bl _ _
lemma o4 (p m:W E) (x:E):lor (lor (b9 p) (b9 m)) x.s1=lor (b9 p) (b9 (x::m)):=by
 change (b9 p|||b9 m)|||x.s1=b9 p|||(x.s1|||b9 m);rw[bk,bl (b9 m) x.s1]
lemma o3 (p m:W E) (x:E):lor (lor (a6 p) (a6 m)) x.s0=lor (a6 p) (a6 (x::m)):=by
 change (a6 p|||a6 m)|||x.s0=a6 p|||(x.s0|||a6 m);rw[bk,bl (a6 m) x.s0]
lemma B5 (p:W E):b9 p=lor (b9 p) (b9 []):=by change b9 p=b9 p|||0;simp
lemma B3 (p:W E):a6 p=lor (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma Ch (a:E):a.s1=b9 [a]:=by change a.s1=a.s1|||0;simp
lemma Cg (a:E):a.s0=a6 [a]:=by change a.s0=a.s0|||0;simp
lemma I3 {x y:ℕ} (h:ble x y=AB):y < x:=by
 by_contra d;have:=ble_eq.mpr (cz d);rw[this] at h;cases h
lemma w4 {x y:ℕ} (h:y < x):ble x y=AB:=by
 cases hb:ble x y with | false=>rfl | true=>have:=ble_eq.mp hb;omega
lemma Yq (ls:ℕ) (ws':W E) (k l:r6) :
  v7 ls k l (d7 ws')=AC ->
   ∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
    ((i2 ls a.tt b.tt (land a.tt b.tt)=AC /\
     k a b (lor (b9 d) (b9 e)) (b9 f) (lor (a6 d) (a6 e)) (a6 f) d e (d7 f) (land a.tt b.tt)=AC) \/
     (i2 ls a.tt b.tt (lor a.tt b.tt)=AC /\
     l a b (lor (b9 d) (b9 e)) (b9 f) (lor (a6 d) (a6 e)) (a6 f) d e (d7 f) (lor a.tt b.tt)=AC)):=by
 let Goal:=∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
  ((i2 ls a.tt b.tt (land a.tt b.tt)=AC /\
   k a b (lor (b9 d) (b9 e)) (b9 f) (lor (a6 d) (a6 e)) (a6 f) d e (d7 f) (land a.tt b.tt)=AC) \/
   (i2 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   l a b (lor (b9 d) (b9 e)) (b9 f) (lor (a6 d) (a6 e)) (a6 f) d e (d7 f) (lor a.tt b.tt)=AC))
 have u:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->(ls=0\/a.tt=ls) ->
   y5 k l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i z h;unfold y5 at h;simp only[d7] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (by tauto),h1⟩⟩
   . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (by tauto),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) z h3
 have zb:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C3 ls k l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C3 at h;simp only[d7] at h;rw[f0,af] at h;rcases h with h1 | h2
   . simp only[h8,F7] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte,af] at h1;have za:b.tt=ls:=beq_eq.mp r;rcases h1 with ze | zd
       . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl za))),ze⟩⟩
       . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inl za))),zd⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases j:ble (lor a.tt b.tt) ls
       . rw[j] at h1;simp only[ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (I3 j)))),h1⟩⟩
       . rw[j] at h1;simp at h1
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
 have zc:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C2 ls k l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C2 at h;simp only[d7] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . simp only[h8] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl (beq_eq.mp r)))),h1⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (I3 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H4 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
 have z1:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   B8 ls l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold B8 at h;simp only[d7] at h
   cases o:ble (lor a.tt (lor b.tt (i8 f))) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . simp only[h8] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (I3 j)))),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
     . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
   . simp only[o,h8,ae] at h
 have w:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   A9 l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold A9 at h;simp only[d7] at h;rw[f0,af] at h;rcases h with h1 | h2
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H4 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) n h2
 have z2:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   B7 ls k l a d (d7 g) e (lor (b9 d) (b9 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold B7 at h;simp only[d7] at h
   cases o:ble (lor b.tt (i8 f)) ls
   . simp only[o] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
     . simp only[h8] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (I3 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H4 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
     . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H4 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
     . rw[o4,o3] at h2;exact w a d f (b::e) (by simpa[be,bd] using i) n h2
 have v:∀ g d,ws'=d.reverse++g->ls=0 ->
   B9 k l (d7 g) d (b9 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a m ih =>
   intro d i z h;unfold B9 at h;simp only[d7] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[B5 d,B3 d] at h1;exact u a d m [] (by simpa using i) (inl z) h1
   . rw[B6,B4] at h2;exact ih (a::d) (by simpa[be,bd] using i) z h2
 have y:∀ g d,ws'=d.reverse++g ->
   C0 ls k l (d7 g) d (b9 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a m ih =>
   intro d i h;unfold C0 at h;simp only[d7] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[B5 d,B3 d,h8] at h1
     by_cases s:beq a.tt ls=AC
     . simp only[s,↓reduceIte] at h1;exact u a d m [] (by simpa using i) (inr (beq_eq.mp s)) h1
     . simp only[s,ae,↓reduceIte] at h1
       cases j:ble a.tt ls
       . rw[j] at h1;exact zc a d m [] (by simpa using i) (I3 j) h1
       . rw[j] at h1;exact zb a d m [] (by simpa using i) h1
   . rw[B6,B4] at h2;exact ih (a::d) (by simpa[be,bd] using i) h2
 have z0:∀ g d,ws'=d.reverse++g ->
   C1 ls k l (d7 g) d (b9 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 p ih =>
   intro d i h;unfold C1 at h;simp only[d7] at h
   cases o:ble (lor a2.tt (i8 p)) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . rw[B5 d,B3 d] at h1
       cases j:ble a2.tt ls
       . rw[j] at h1;exact z2 a2 d p [] (by simpa using i) (I3 j) h1
       . rw[j] at h1;exact z1 a2 d p [] (by simpa using i) h1
     . rw[B6,B4] at h2;exact ih (a2::d) (by simpa[be,bd] using i) h2
   . simp only[o,h8,ae] at h
 intro h;unfold v7 at h;rw[h8] at h
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte] at h;exact v ws' [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws' with
   | nil=>cases h
   | cons a m =>
    simp only[d7] at h;rw[h8] at h
    by_cases s:beq a.tt ls=AC
    . simp only[s,↓reduceIte] at h;rw[f0,af] at h;rcases h with h1 | h2
      . exact u a [] m [] rfl (inr (beq_eq.mp s)) h1
      . rw[Ch,Cg] at h2;exact z0 m [a] rfl h2
    . simp only[s,ae,↓reduceIte] at h;exact y (a::m) [] rfl h
lemma Yz (ls:ℕ) (ws':W E) (zo:(ws'.map E.tt).Nodup) (o m:r6)
  {e k j:W E} {a b:E} (zh:ws'=e.reverse++a::(k.reverse++b::j))
  (n:(i2 ls a.tt b.tt (land a.tt b.tt)=AC /\
       o a b (lor (b9 e) (b9 k)) (b9 j) (lor (a6 e) (a6 k)) (a6 j) e k (d7 j) (land a.tt b.tt)=AC) \/
       (i2 ls a.tt b.tt (lor a.tt b.tt)=AC /\
       m a b (lor (b9 e) (b9 k)) (b9 j) (lor (a6 e) (a6 k)) (a6 j) e k (d7 j) (lor a.tt b.tt)=AC)) :
  v7 ls o m (d7 ws')=AC:=by
 have z0:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   y5 o m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩;unfold y5;simp only[d7];rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
     . exact inl h1
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩))
 have zp:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C3 ls o m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t ⟨m1,hr,hm⟩;unfold C3;simp only[d7];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;left;simp only[h8,F7]
     by_cases v:beq x.tt ls=AC
     . simp only[v,↓reduceIte,af];rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
       . exact inl h1
       . exact inr h2
     . simp only[v,ae,↓reduceIte];have p:x.tt≠ls:=fun he=>v (beq_eq.mpr he);rcases n with ⟨l,_⟩ | ⟨l,h2⟩
       . exact absurd (z3 l f i p) (Nat.not_lt.mpr (le_trans (K4 a.tt x.tt) t))
       . simp only[w4 (z3 l f i p),ae,↓reduceIte,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t ⟨m',g,by simpa[bd] using hm⟩)
 have zq:∀ d m0,ls≠0->a.tt≠ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C2 ls o m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i ⟨m1,hr,hm⟩;unfold C2;simp only[d7];rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
     . left;simp only[h8]
       by_cases v:beq x.tt ls=AC
       . simp only[v,↓reduceIte,h1]
       . simp only[v,ae,↓reduceIte];have zd:=z3 l f i (fun he=>v (beq_eq.mpr he));simp only[w4 (lt_of_lt_of_le zd (Ag a.tt x.tt)),w4 zd,ae,↓reduceIte,h1]
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) f i ⟨m',g,by simpa[bd] using hm⟩))
 have zk:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   B8 ls m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q
   have z2:ls < lor a.tt b.tt:=by
    rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact absurd (z3 l f i p) (Nat.not_lt.mpr (le_trans (K4 a.tt b.tt) t))
    . exact z3 l f i p
   have r:ble (lor a.tt (lor x.tt (i8 tl))) ls=AB :=
    w4 (lt_of_lt_of_le z2 (Zz (ws:=x::tl) q))
   unfold B8;simp only[d7,r];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,_⟩ | ⟨_,h2⟩
     . exact absurd (z3 l f i p) (Nat.not_lt.mpr (le_trans (K4 a.tt x.tt) t))
     . left;simp only[w4 z2,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩)
 have zb:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   (m a b (lor (b9 e) (b9 k)) (b9 j) (lor (a6 e) (a6 k)) (a6 j) e k (d7 j) (lor a.tt b.tt)=AC) ->
   A9 m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩ _;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩ ze;unfold A9;simp only[d7];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
   . rw[o4,o3];exact inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have zl:∀ d m0,ls≠0->a.tt≠ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   B7 ls o m a e (d7 d) m0 (lor (b9 e) (b9 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q;unfold B7;simp only[d7]
   cases zn:ble (lor x.tt (i8 tl)) ls
   . rw[f0,f0,af,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
       . left;simp only[h8];have zd:=z3 l f i p;simp only[w4 (lt_of_lt_of_le zd (Ag a.tt x.tt)),w4 zd,ae,↓reduceIte,h1]
       . exact inr (inl h2)
     . rw[o4,o3];exact inr (inr (ih (x::m0) f i (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩))
   . have zi:b.tt<=ls:=le_trans (Hf (ws:=x::tl) q) (ble_eq.mp zn)
     have ze:m a b (lor (b9 e) (b9 k)) (b9 j) (lor (a6 e) (a6 k)) (a6 j) e k (d7 j) (lor a.tt b.tt)=AC:=by
      rcases n with ⟨l,_⟩ | ⟨_,h2⟩
      . exact absurd (z3 l f i p) (Nat.not_lt.mpr (le_trans (Ag a.tt b.tt) zi))
      . exact h2
     rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
     . rw[o4,o3];exact inr (zb tl (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have za:∀ d p0,
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   B9 o m (d7 d) p0 (b9 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 ⟨p1,hr,hp⟩;unfold B9;simp only[d7];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B5 e,B3 e];exact z0 tl [] ⟨k,g,by simp⟩
   . rw[B6,B4];exact inr (ih (x::p0) ⟨p',g,by simpa[bd] using hp⟩)
 have zg:∀ d p0,ls≠0 ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C0 ls o m (d7 d) p0 (b9 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f ⟨p1,hr,hp⟩;unfold C0;simp only[d7];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B5 e,B3 e,h8]
     by_cases w:beq x.tt ls=AC
     . simp only[w,↓reduceIte];exact z0 tl [] ⟨k,g,by simp⟩
     . simp only[w,ae,↓reduceIte];have i:x.tt≠ls:=fun he=>w (beq_eq.mpr he)
       cases zf:ble x.tt ls
       . exact zq tl [] f i ⟨k,g,by simp⟩
       . exact zp tl [] f i (ble_eq.mp zf) ⟨k,g,by simp⟩
   . rw[B6,B4];exact inr (ih (x::p0) f ⟨p',g,by simpa[bd] using hp⟩)
 have zj:∀ d p0,ls≠0->(∀ z ∈ d,z.tt≠ls) ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C1 ls o m (d7 d) p0 (b9 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f hne ⟨p1,hr,hp⟩;have y:a ∈ x::tl:=by rw[hr];simp
   have q:b ∈ x::tl:=by rw[hr];simp
   have i:a.tt≠ls:=hne a y;have p:b.tt≠ls:=hne b q
   have r:ble (lor x.tt (i8 tl)) ls=AB:=by
    apply w4;rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact lt_of_lt_of_le (z3 l f i p) (le_trans (K4 a.tt b.tt) (Hf (ws:=x::tl) y))
    . exact lt_of_lt_of_le (z3 l f i p) (aA (ws:=x::tl) y q)
   unfold C1;simp only[d7,r];rw[f0,af];rcases t1 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[B5 e,B3 e]
     cases zf:ble x.tt ls
     . exact zl tl [] f i (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
     . exact zk tl [] f i (ble_eq.mp zf) (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
   . rw[B6,B4];exact inr (ih (x::p0) f (fun z hz=>hne z (by simp[hz])) ⟨p',g,by simpa[bd] using hp⟩)
 unfold v7;rw[h8]
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte];exact za ws' [] ⟨e,zh,by simp⟩
 . simp only[h0,ae,↓reduceIte];have f:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws' with
   | nil=>cases e.reverse<;>simp at zh
   | cons hd z1 =>
    simp only[d7];rw[h8]
    by_cases w:beq hd.tt ls=AC
    . simp only[w,↓reduceIte];rw[f0,af];rcases t1 zh with ⟨rfl,h0'⟩ | ⟨p',rfl,u⟩
      . simp only[cs] at h0';rcases h0' with ⟨rfl,u⟩;left;exact z0 z1 [] ⟨k,u,by simp⟩
      . have zm:∀ z ∈ z1,z.tt≠ls:=fun z hz he =>
         (bf.mp zo).1 (az.mpr ⟨z,hz,he.trans (beq_eq.mp w).symm⟩)
        right;rw[Ch,Cg];exact zj z1 [hd] f zm ⟨p',u,rfl⟩
    . simp only[w,ae,↓reduceIte];exact zg (hd::z1) [] f ⟨e,zh,by simp⟩
lemma S8 (ls:ℕ) (i k:y7) (fAnd fOr:r6)
  (hA:∀ a b g d f h tt,
   i a b g (a6 h) d f (g8 h) tt =
   fAnd a b (lor (b9 d) (b9 f)) (b9 h) g (a6 h) d f (d7 h) tt)
  (hO:∀ a b g d f h tt,
   k a b g (a6 h) d f (g8 h) tt =
   fOr a b (lor (b9 d) (b9 f)) (b9 h) g (a6 h) d f (d7 h) tt)
  (ws:W E) :
  F6 ls i k (g8 ws)=v7 ls fAnd fOr (d7 ws):=by
 have n:∀ a d e f g,G1 i k a d (g8 e) f g=y5 fAnd fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[G1,y5,g8,d7] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have t:∀ a d e f g,Fh ls i k a d (g8 e) f g=C3 ls fAnd fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Fh,C3,g8,d7] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have u:∀ a d e f g,Fg ls i k a d (g8 e) f g=C2 ls fAnd fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Fg,C2,g8,d7] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have r:∀ a d e f g,N3 ls k a d (g8 e) f g=B8 ls fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N3,B8,g8,d7] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have m:∀ a d e f g,M5 k a d (g8 e) f g=A9 fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[M5,A9,g8,d7] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have s:∀ a d e f g,N2 ls i k a d (g8 e) f g=B7 ls fAnd fOr a d (d7 e) f (lor (b9 d) (b9 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N2,B7,g8,d7] at ih ⊢;rw[hA,hO,o4,m,ih (b::f) (lor g b.s0)]
 have q:∀ e d j,N4 i k (g8 e) d j=B9 fAnd fOr (d7 e) d (b9 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[N4,B9,g8,d7] at ih ⊢;rw[B6,ih,B5 d,n]
 have p:∀ e d j,Cr ls i k (g8 e) d j=C0 ls fAnd fOr (d7 e) d (b9 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Cr,C0,g8,d7] at ih ⊢;rw[B6,ih,B5 d,u,t,n]
 have o:∀ e d j,N5 ls i k (g8 e) d j=C1 ls fAnd fOr (d7 e) d (b9 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[N5,C1,g8,d7] at ih ⊢;rw[B6,ih,B5 d,s,r]
 unfold F6 v7
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[g8,d7] at hg ⊢;rw[Ch a,hg,o l [a] a.s0,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma S4 (ck:E->ac) (ls:ℕ) (i k:t8) (fAnd fOr:r6)
  (hA:∀ a b g d f h tt,
   i a (ck a) b (ck b) g (b9 h) d f (e6 ck h) tt =
   fAnd a b g (b9 h) (lor (a6 d) (a6 f)) (a6 h) d f (d7 h) tt)
  (hO:∀ a b g d f h tt,
   k a (ck a) b (ck b) g (b9 h) d f (e6 ck h) tt =
   fOr a b g (b9 h) (lor (a6 d) (a6 f)) (a6 h) d f (d7 h) tt)
  (ws:W E) :
  u6 ls i k (e6 ck ws)=v7 ls fAnd fOr (d7 ws):=by
 have n:∀ a d e f g,G2 i k a (ck a) d (e6 ck e) f g=y5 fAnd fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[G2,y5,e6,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have t:∀ a d e f g,Fj ls i k a (ck a) d (e6 ck e) f g=C3 ls fAnd fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Fj,C3,e6,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have u:∀ a d e f g,Fi ls i k a (ck a) d (e6 ck e) f g=C2 ls fAnd fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Fi,C2,e6,d7] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have r:∀ a d e f g,N7 ls k a (ck a) d (e6 ck e) f g=B8 ls fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N7,B8,e6,d7] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have m:∀ a d e f g,M6 k a (ck a) d (e6 ck e) f g=A9 fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[M6,A9,e6,d7] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have s:∀ a d e f g,N6 ls i k a (ck a) d (e6 ck e) f g=B7 ls fAnd fOr a d (d7 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N6,B7,e6,d7] at ih ⊢;rw[hA,hO,o3,m,ih (b::f) (lor g b.s1)]
 have q:∀ e d j,N8 i k (e6 ck e) d j=B9 fAnd fOr (d7 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[N8,B9,e6,d7] at ih ⊢;rw[B4,ih,B3 d,n]
 have p:∀ e d j,Cs ls i k (e6 ck e) d j=C0 ls fAnd fOr (d7 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Cs,C0,e6,d7] at ih ⊢;rw[B4,ih,B3 d,u,t,n]
 have o:∀ e d j,N9 ls i k (e6 ck e) d j=C1 ls fAnd fOr (d7 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[N9,C1,e6,d7] at ih ⊢;rw[B4,ih,B3 d,s,r]
 unfold u6 v7
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[e6,d7] at hg ⊢;rw[Cg a,hg,o l [a] a.s1,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma Fw (n k g d ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (l1:f5) :
  F0 n k g d ls pz j ws l1 [] 0 =
   F6 ls (E8 k g d pz j ws) (E9 n k g d pz j ws) l1:=by
 let dA:=S2 g d pz j ws;let dO:=S7 n g d pz j ws;let fA:=E8 k g d pz j ws;let fO:=E9 n k g d pz j ws
 have hF:∀ a f e i h,Y4 k dA dO a a.tt a.lo a.hi f e i h=G1 fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Y4,G1] at ih ⊢;rw[ih];rfl
 have t:∀ a f e i h,Ck k ls dO a a.tt a.lo a.hi f e i h=N3 ls fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Ck,N3] at ih ⊢;rw[ih];rfl
 have p:∀ a f e i h,Bw k dO a a.tt a.lo a.hi f e i h=M5 fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Bw,M5] at ih ⊢;rw[ih];rfl
 have u:∀ a f e i h,Cj k ls dA dO a a.tt a.lo a.hi f e i h=N2 ls fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Cj,N2] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Cl k dA dO e f l=N4 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a m allTT q ih=>intro f l;dsimp only[Cl,N4] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Cm k ls dA dO e f l=N5 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 m allTT rest2 ih=>intro f l;dsimp only[Cm,N5] at ih ⊢;rw[ih,u,t]
 change F0 n k g d ls pz j ws l1 [] 0=F6 ls fA fO l1;unfold F0 F6
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma Gt (n k g d ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (l1:d8) :
  T3 n k g d ls pz j ws l1 =
  u6 ls (fun a _ b _=>C8 k g d pz j ws a b)
         (fun a _ b _=>D0 n k g d pz j ws a b) l1:=by
 let dA:=T4 g d pz j ws;let dO:=T5 n g d pz j ws;let fA:t8:=fun a _ b _=>C8 k g d pz j ws a b;let fO:t8:=fun a _ b _=>D0 n k g d pz j ws a b
 have hF:∀ a ka f e i h,Y5 k dA dO a a.tt a.lo a.hi f e i h=G2 fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Y5,G2] at ih ⊢;rw[ih];rfl
 have t:∀ a ka f e i h,Co k ls dO a a.tt a.lo a.hi f e i h=N7 ls fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Co,N7] at ih ⊢;rw[ih];rfl
 have p:∀ a ka f e i h,Bx k dO a a.tt a.lo a.hi f e i h=M6 fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Bx,M6] at ih ⊢;rw[ih];rfl
 have u:∀ a ka f e i h,Cn k ls dA dO a a.tt a.lo a.hi f e i h=N6 ls fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Cn,N6] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Cp k dA dO e f l=N8 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a ka m allTT q ih=>intro f l;dsimp only[Cp,N8] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Cq k ls dA dO e f l=N9 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 ka2 m allTT rest2 ih=>intro f l;dsimp only[Cq,N9] at ih ⊢;rw[ih,u,t]
 change T3 n k g d ls pz j ws l1=u6 ls fA fO l1;unfold T3 u6
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a ka m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma H0 (n o j:ℕ) (d:ac) (i sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (k m:r6)
  (r:∀ a b f g e,
   e7 ws=f.reverse++a::(g.reverse++b::e) ->
   i2 ls a.tt b.tt (land a.tt b.tt)=AC ->
   k a b (lor (b9 f) (b9 g)) (b9 e) (lor (a6 f) (a6 g)) (a6 e) f g (d7 e) (land a.tt b.tt)=AC ->
   (j8 n o j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AB).any (fun s=>l s.ls s.pz s.ws)=AC)
  (t:∀ a b f g e,
   e7 ws=f.reverse++a::(g.reverse++b::e) ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=AC ->
   m a b (lor (b9 f) (b9 g)) (b9 e) (lor (a6 f) (a6 g)) (a6 e) f g (d7 e) (lor a.tt b.tt)=AC ->
   (j8 n o j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AC).any (fun s=>l s.ls s.pz s.ws)=AC) :
  v7 ls k m (d7 (e7 ws))=AC ->
   (k6 n o j d i sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC:=by
 intro h;obtain ⟨f,a,g,b,e,p,q⟩:=Yq ls (e7 ws) k m h;rw[Fx];refine ⟨f,a,g,b,e,p,?_⟩;rcases q with ⟨hp,hd⟩ | ⟨hp,hd⟩
 . exact inl (r a b f g e p hp hd)
 . exact inr (t a b f g e p hp hd)
lemma G7 (n o i:ℕ) (d:ac) (h sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (t:(ws.map E.tt).Nodup) (j m:r6)
  (r:∀ a b f g e,
   e7 ws=f.reverse++a::(g.reverse++b::e) ->
   (j8 n o i d h sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AB).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i2 ls a.tt b.tt (land a.tt b.tt)=AC /\
   j a b (lor (b9 f) (b9 g)) (b9 e) (lor (a6 f) (a6 g)) (a6 e) f g (d7 e) (land a.tt b.tt)=AC)
  (u:∀ a b f g e,
   e7 ws=f.reverse++a::(g.reverse++b::e) ->
   (j8 n o i d h sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AC).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   m a b (lor (b9 f) (b9 g)) (b9 e) (lor (a6 f) (a6 g)) (a6 e) f g (d7 e) (lor a.tt b.tt)=AC) :
  (k6 n o i d h sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC ->
   v7 ls j m (d7 (e7 ws))=AC:=by
 intro l;rw[Fx] at l;obtain ⟨f,a,g,b,e,p,q⟩:=l;have hnd':((e7 ws).map E.tt).Nodup:=((H7 ws).map E.tt).nodup_iff.mpr t;apply Yz ls (e7 ws) hnd' j m p;rcases q with h1 | h2
 . exact inl (r a b f g e p h1)
 . exact inr (u a b f g e p h2)
lemma Ge (n k e d ls pz:ℕ) (i:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (j:ℕ) (l m f:W E) :
  (AA AB
   (E8 k e (shiftRight e 5) pz i ws a b j (a6 f) l m (g8 f) (land a.tt b.tt))
   (i2 ls a.tt b.tt (land a.tt b.tt))) =
  (j8 n k e AB d (succ d) ls pz ws a b a.s0 b.s0 j l m f AB).any
   (fun s=>i s.ls s.pz s.ws):=by
 unfold E8 S2 j3 j8;simp only[h8,Bd,Al,g6,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have h:ble (succ d) d=AB:=w4 (by omega);have g:ble (succ (succ d)) d=AB:=w4 (by omega)
 cases i2 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor j (a7 AB f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) k
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e<;>cases m9 (land a.tt b.tt) ws<;>simp[h,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m9 (land a.tt b.tt) ws<;>simp[h,g,m7]
lemma Gj (g l e d ls pz:ℕ) (j:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (k:ℕ) (m n f:W E) :
  (AA AB
   (E9 g l e (shiftRight e 5) pz j ws a b k (a6 f) m n (g8 f) (lor a.tt b.tt))
   (i2 ls a.tt b.tt (lor a.tt b.tt))) =
  (j8 g l e AB d (succ d) ls pz ws a b a.s0 b.s0 k m n f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold E9 S7 j4 j8;simp only[h8,Bd,Al,g6,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have i:ble (succ d) d=AB:=w4 (by omega);have h:ble (succ (succ d)) d=AB:=w4 (by omega)
 cases i2 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (a7 AB f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e<;>cases n1 g (lor a.tt b.tt) ws<;>simp[i,h]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 g (lor a.tt b.tt) ws<;>simp[i,h,m7]
lemma Gz (i l d e ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E) :
  F0 i l d (shiftRight d 5) ls pz g ws (g8 (e7 ws)) [] 0=AC ->
   (k6 i l d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;rw[Fw] at h
 rw[S8 ls _ _
  (fun a b _ _ q m j k f tt=>E8 l d (shiftRight d 5) pz g ws a b q m j k (g8 (k5 f)) tt)
  (fun a b _ _ q m j k f tt=>E9 i l d (shiftRight d 5) pz g ws a b q m j k (g8 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)] at h
 refine H0 i l d AB e (succ e) ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ n p;simp only[g5] at p;have o:=Ge i l d e ls pz g ws a b (lor (a6 j) (a6 k)) j k f;simp only[c9,g6] at o ⊢;rw[<- o];exact f8 n p
 . intro a b j k f _ n p;simp only[g5] at p;have o:=Gj i l d e ls pz g ws a b (lor (a6 j) (a6 k)) j k f;simp only[c9,g6] at o ⊢;rw[<- o];exact f8 n p
lemma Gf (h k d e ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (p:(ws.map E.tt).Nodup) :
  (k6 h k d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   F0 h k d (shiftRight d 5) ls pz g ws (g8 (e7 ws)) [] 0=AC:=by
 intro o;rw[Fw]
 rw[S8 ls _ _
  (fun a b _ _ n l i j f tt=>E8 k d (shiftRight d 5) pz g ws a b n l i j (g8 (k5 f)) tt)
  (fun a b _ _ n l i j f tt=>E9 h k d (shiftRight d 5) pz g ws a b n l i j (g8 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)]
 refine G7 h k d AB e (succ e) ls pz g ws p _ _ ?_ ?_ o
 . intro a b i j f _ hk;have m:=Ge h k d e ls pz g ws a b (lor (a6 i) (a6 j)) i j f;simp only[c9,g6] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g5,g6] using hd⟩
 . intro a b i j f _ hk;have m:=Gj h k d e ls pz g ws a b (lor (a6 i) (a6 j)) i j f;simp only[c9,g6] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g5,g6] using hd⟩
lemma S6 (i t e d sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (u:sz<=d) (f:ac) (a b:E) (q:ℕ) (p r g:W E) :
  (AA AB
   (let o:=sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (D6 i t e (shiftRight e 5) d sz pz k ws f a b q (a6 g) p r (g8 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) o
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land o e) e))
   (i2 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (j8 i t e AB d sz ls pz ws a b a.s0 b.s0 q p r g f).any (fun s=>k s.ls s.pz s.ws):=by
 have n:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have m:ble sz d=AC:=ble_eq.mpr u;have h:∀ c:ac,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:ac,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c1&&c2)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have j:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c2&&c1)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have l:∀ x1 x2 x3 x4:ac,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold D6 j3 j4 j8
 simp only[h8,F7,Bd,Al,g6,n,m,
  al,ak,aj,an,ao,ap]
 cases f
 . simp only[ae,↓reduceIte]
   cases i2 ls a.tt b.tt (land a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m9 (land a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m6,m7];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
 . simp only[↓reduceIte]
   cases i2 ls a.tt b.tt (lor a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 i (lor a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m6,m7];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
lemma aG (i l d e sz ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (t:sz<=e) :
  L6 i l d (shiftRight d 5) e sz ls pz g ws (g8 (e7 ws)) [] 0=AC ->
   (k6 i l d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;unfold L6 at h
 rw[S8 ls _ _
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (D6 i l d (shiftRight d 5) e sz pz g ws AB a b r m j k (g8 (k5 f)) tt n (land a.lo b.lo) (land a.hi b.hi)) (beq (land n d) d))
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (D6 i l d (shiftRight d 5) e sz pz g ws AC a b r m j k (g8 (k5 f)) tt n (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land n d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)] at h
 refine H0 i l d AB e sz ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ o q;simp only[g5] at q;have p:=S6 i l d e sz ls pz g ws t AB a b (lor (a6 j) (a6 k)) j k f;simp only[ae,↓reduceIte,c9,g6] at p ⊢;rw[<- p];exact f8 o q
 . intro a b j k f _ o q;simp only[g5] at q;have p:=S6 i l d e sz ls pz g ws t AC a b (lor (a6 j) (a6 k)) j k f;simp only[↓reduceIte,c9,g6] at p ⊢;rw[<- p];exact f8 o q
lemma Ys (h k d e sz ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (q:(ws.map E.tt).Nodup) (p:sz<=e) :
  (k6 h k d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   L6 h k d (shiftRight d 5) e sz ls pz g ws (g8 (e7 ws)) [] 0=AC:=by
 intro hkids;unfold L6
 rw[S8 ls _ _
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (D6 h k d (shiftRight d 5) e sz pz g ws AB a b o l i j (g8 (k5 f)) tt m (land a.lo b.lo) (land a.hi b.hi)) (beq (land m d) d))
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (D6 h k d (shiftRight d 5) e sz pz g ws AC a b o l i j (g8 (k5 f)) tt m (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land m d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)]
 refine G7 h k d AB e sz ls pz g ws q _ _ ?_ ?_ hkids
 . intro a b i j f _ hk;have n:=S6 h k d e sz ls pz g ws p AB a b (lor (a6 i) (a6 j)) i j f;simp only[ae,↓reduceIte,c9,g6] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g5,g6] using hd⟩
 . intro a b i j f _ hk;have n:=S6 h k d e sz ls pz g ws p AC a b (lor (a6 i) (a6 j)) i j f;simp only[↓reduceIte,c9,g6] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g5,g6] using hd⟩
lemma At (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W E->ac) (ws:W E)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   t7 i l e j ls pz d k ws o g=AC ->
    (w8 i l e f sz ls pz ws o g (a6 g)).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have p:ble sz f=AC:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (t7 i l e j ls pz d k ws m (a::g)) AC _=AC at h;rw[f0,af] at h;simp only[w8,aq,af];rcases h with h1 | h2
  . left;unfold I2;simp only[Bu,h8,Im,g6] at h1
    by_cases hw:beq (lor j a.s1) l=AC
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:D9 ls a.tt (xor i a.tt)=AC
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AC
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:u7 i (xor i a.tt) ws=AC
          . simp only[hf,↓reduceIte,F7,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m6,List.any_cons,bc,bq,p,ak,
             <- u,g6,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a7 AB g) (a7 AB m)) a.a0) l=AC
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AC
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AC
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (a7 AB g) (a7 AB m)) a.a0) a.s0) l=AC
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
lemma E3 (j e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (i f:ℕ) (k l:W E) (g:d8) (tt:ℕ) :
  C8 j e d pz h ws a b i f k l g tt =
  p5 j e d pz AB h ws a AB b AB i f k l g tt:=by
 unfold C8 T4 p5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[h8]
lemma E4 (i k e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (j f:ℕ) (l m:W E) (g:d8) (tt:ℕ) :
  D0 i k e d pz h ws a b j f l m g tt =
  p6 i k e d pz AB h ws a AB b AB j f l m g tt:=by
 unfold D0 T5 p6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[h8]
lemma H8 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:d8) (tt:ℕ) :
  M4 l e d pz h ws a ka b kb j f i k g tt =
  p5 l e d pz AB h ws a ka b kb j f i k g tt:=by
 unfold M4
 cases ka<;>cases kb
 . exact E3 ..
 . simp[S5,p5,h8]
 . simp[S5,p5,h8]
 . rfl
lemma I1 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:d8) (tt:ℕ) :
  M8 i m e d pz h ws a ka b kb k f j l g tt =
  p6 i m e d pz AB h ws a ka b kb k f j l g tt:=by
 unfold M8
 cases ka<;>cases kb
 . exact E4 ..
 . simp[S9,p6,h8]
 . simp[S9,p6,h8]
 . rfl
lemma Aa {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {k f:ℕ} {j l:W E} {g:d8} {tt:ℕ} :
  p5 m e d pz w0 i ws a AB b AB k f j l g tt=AC ->
  p5 m e d pz w0 i ws a ka b kb k f j l g tt=AC:=by
 unfold p5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h8]<;>tauto
lemma Ab {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {l f:ℕ} {k m:W E} {g:d8} {tt:ℕ} :
  p6 j n e d pz w0 i ws a AB b AB l f k m g tt=AC ->
  p6 j n e d pz w0 i ws a ka b kb l f k m g tt=AC:=by
 unfold p6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h8]<;>tauto
abbrev e5 (guard:ℕ) (isOr:ac) (a b:E):E :=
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
abbrev D3 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W E->ac) (ws:W E) (isOr:ac) (a b:E) (pre mid post:W E):ac :=
 y8 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (y8 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    y8 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    y8 (xor zlo zhi) fun zs1 =>
    y8 (lor (lor (lor (b9 pre) (b9 mid)) (b9 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->W E->ac):ac :=
      AA AB (y8 (land zlo zs1) fun zs0=>y8 (xor zs1 zs0) fun za0=>AA (j3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>D8 pre mid (d7 post) fun r=>k nw r) (j4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>D8 pre mid (d7 post) fun r=>k nw r) isOr) (AA (m9 tt ws) (n1 cell tt ws) isOr)
     AA (AA (AA (y8 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (j6 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (y8 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (y8 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma R2 (nw a b:E) (e f d:W E) :
  a7 AB (AA (nw::b::a::n5 e f d) (nw::a::b::n5 e f d) e.isEmpty) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 have hp:AW (AA (nw::b::a::n5 e f d) (nw::a::b::n5 e f d) e.isEmpty)
   (nw::a::b::e8 e f d):=by
  cases e.isEmpty
  . exact (List.Perm.cons nw (List.Perm.swap a b _)).trans (List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (A4 e f d))))
  . exact List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (A4 e f d)))
 rw[I0 AB hp];exact Yy nw a b e f d
lemma C5 (nw a:E) (e f d:W E) :
  a7 AB (nw::a::n5 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 rw[I0 AB (List.Perm.cons nw (List.Perm.cons a (A4 e f d)))];exact Zf nw a e f d
lemma cY (m j d e sz ls pz:ℕ) (u k:ℕ->ℕ->W E->ac) (ws:W E)
  (zl:succ sz=e) :
  I9 m j d (shiftRight d 5) (a6 ws) (d0 ws) ls pz u k ws (e6 (fun _=>AB) (e7 ws))=AC ->
   (k6 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC \/
   t7 m j d (a6 ws) ls pz AC u ws ws []=AC:=by
 have zc:ble (sub sz 1) e=AC:=ble_eq.mpr (by change sz - 1<=e;omega);have zb:ble sz e=AC:=ble_eq.mpr (by omega);have za:ble (succ sz) e=AC:=ble_eq.mpr (by omega);have zf:beq sz e=AB:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have ze:beq (succ sz) e=AC:=beq_eq.mpr zl;have zd:beq (succ (succ sz)) e=AB:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:∀ (ck':E->ac) (q:ac) a b g i f,
   e7 ws=g.reverse++a::(i.reverse++b::f) ->
   i2 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if q then p6 m j d (shiftRight d 5) pz (beq (a6 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (e6 ck' f) (lor a.tt b.tt)
    else p5 j d (shiftRight d 5) pz (beq (a6 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b9 g) (b9 i)) (b9 f) g i (e6 ck' f) (land a.tt b.tt))=AC ->
   (j8 m j d AC e sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) g i f q).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p5,p6,ae,↓reduceIte] at o h;obtain ⟨zm,h⟩:=f6 h;rw[f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,o,zm,ai,zc,zb,za,zf,ze,zd,
    aj,ak,an,ao,ap,j2]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1
     first | unfold L7 at h1 | unfold M0 at h1
     obtain ⟨hf,h1⟩:=f6 h1;simp only[j2] at hb
     (first | unfold j3 at h1 | unfold j4 at h1);simp only[z6,m5] at h1
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f6 h2;obtain ⟨hb,h2⟩:=f6 h2;simp only[j2] at hb
     first | unfold F4 at h2 | unfold F5 at h2
     obtain ⟨zi,h2⟩:=f6 h2;obtain ⟨v,h2⟩:=f6 h2;simp only[j2] at v;obtain ⟨r,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold j3 at h2 | unfold j4 at h2);simp only[z6,m5] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=C4 j (e5 d AB a b) a g i (e6 ck' f);simp only[m5,<- y9,e5,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=C4 j (e5 d AC a b) a g i (e6 ck' f);simp only[m5,<- y9,e5,↓reduceIte] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zi,hb⟩,v⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f6 h3;obtain ⟨hb,h3⟩:=f6 h3;simp only[j2] at hb
     first | unfold F4 at h3 | unfold F5 at h3
     obtain ⟨zh,h3⟩:=f6 h3;obtain ⟨v,h3⟩:=f6 h3;simp only[j2] at v;obtain ⟨r,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold j3 at h3 | unfold j4 at h3);simp only[z6,m5] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=C4 j (e5 d AB a b) b g i (e6 ck' f);simp only[m5,<- y9,e5,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=C4 j (e5 d AC a b) b g i (e6 ck' f);simp only[m5,<- y9,e5,↓reduceIte] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,v⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zg,h4⟩:=f6 h4;have z2:a6 (e7 ws)=j:=by rw[E7];exact beq_eq.mp zg
     first | unfold Av at h4 | unfold Ay at h4
     obtain ⟨z1,h4⟩:=f6 h4;obtain ⟨z,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at z=>arg 1;arg 1;rw[<- z2]
     (first | unfold j3 at h4 | unfold j4 at h4);simp only[z6,m5] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hc:=(R2 (e5 d AB a b) a b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     | (have hc:=(R2 (e5 d AC a b) a b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     right;exact ag.mpr ⟨z1,ag.mpr ⟨z,h4⟩⟩)
 let ck (w:E):=beq (land (sub pz w.c) d) d
 have y:∀ (ck':E->ac) (fA fO:t8),
   (∀ a b p l g i f tt,fA a (ck' a) b (ck' b) p l g i f tt=AC->p5 j d (shiftRight d 5) pz (beq (a6 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   (∀ a b p l g i f tt,fO a (ck' a) b (ck' b) p l g i f tt=AC->p6 m j d (shiftRight d 5) pz (beq (a6 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   u6 ls fA fO (e6 ck' (e7 ws))=AC ->
    (k6 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' fA fO zo zn z0
  rw[S4 ck' ls fA fO
   (fun a b p l _ _ g i f tt=>fA a (ck' a) b (ck' b) p l g i (e6 ck' (k5 f)) tt)
   (fun a b p l _ _ g i f tt=>fO a (ck' a) b (ck' b) p l g i (e6 ck' (k5 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g5])
   (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)] at z0
  exact H0 m j d AC e sz ls pz k ws _ _
   (fun a b g i f t o h=>by simpa only[c9,j2] using x ck' AB a b g i f t o (by simpa only[g5,ae,↓reduceIte] using zo a b _ _ g i _ _ h))
   (fun a b g i f t o h=>by simpa only[c9,j2] using x ck' AC a b g i f t o (by simpa only[g5,↓reduceIte] using zn a b _ _ g i _ _ h)) z0
 unfold I9
 cases n:beq (a6 ws) j
 . rw[Hg,m5,Hp]
   cases (e7 ws).filter (fun w=>!j5 (xor j (d0 ws)) w) with
   | nil =>
    rw[f0,af];rintro (hb | hu)
    . left;unfold Bq at hb;rw[U3] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,H8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,I1];exact id) hb
    . exact inr hu
   | cons u1 zk =>
    cases zk with
    | nil =>
     rw[f0,af];rintro (hb | hu)
     . left;unfold Br at hb
       exact y (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[H8] at h;exact h) | (rw[E3] at h;exact Aa h))
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I1] at h;exact h) | (rw[E4] at h;exact Ab h)) hb
     . exact inr hu
    | cons u2 zj =>
     cases zj with
     | nil =>
      intro hb;left;unfold Bs at hb
      exact y (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[H8] at h;exact h) | (rw[E3] at h;exact Aa h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I1] at h;exact h) | (rw[E4] at h;exact Ab h)) hb
     | cons u3 tl3 =>
      intro hb;left;rw[Gt] at hb;exact y (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[E3] at h;exact Aa h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[E4] at h;exact Ab h) hb
 . rw[f0,af];rintro (hb | hu)
   . left;rw[U3] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) hb
   . exact inr hu
lemma cX (l j e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) :
  N0 l j e (shiftRight e 5) (a6 ws) ls pz k ws (e6 (fun _=>AB) (e7 ws))=AC ->
   (k6 l j e AC d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AC:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AC:=beq_eq.mpr rfl;have v:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold N0
 cases beq (a6 ws) j
 . intro x
   rw[S4 (fun _=>AB) ls _ _
    (fun a b y p _ _ g i f tt=>K5 j e (shiftRight e 5) pz k ws a b y p g i (e6 (fun _=>AB) (k5 f)) tt)
    (fun a b y p _ _ g i f tt=>K7 l j e (shiftRight e 5) pz k ws a b y p g i (e6 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g5])
    (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)] at x
   refine H0 l j e AC d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[K5,K7] at h;simp only[g5] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨z,h⟩:=f6 h;obtain ⟨m,h⟩:=f6 h;obtain ⟨n,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[j2] at hb m;rw[f0] at m
    (first | unfold j3 at h | unfold j4 at h);simp only[z6,m5] at h
    unfold j8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     aq,bc,m6,m7,af,bq,c9]
    first
    | (have hd:=R1 j (e5 e AB a b) g i (e6 (fun _=>AB) f);simp only[m5,<- C7,e5,ae,↓reduceIte] at hd;rw[hd] at n)
    | (have hd:=R1 j (e5 e AC a b) g i (e6 (fun _=>AB) f);simp only[m5,<- C7,e5,↓reduceIte] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[V0];unfold Bl;refine H0 l j e AC d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f6 h;rw[f0,af] at h;unfold j8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,c9]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f6 h1;simp only[j2] at hb;obtain ⟨m,h1⟩:=f6 h1;simp only[j2] at m;obtain ⟨n,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
      (first | unfold j3 at h1 | unfold j4 at h1);simp only[t6,g5] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
      first
      | (have hd:=R9 j (e5 e AB a b) g i (d7 f);simp only[g5,<- C7,e5,ae,↓reduceIte] at hd;rw[hd] at n)
      | (have hd:=R9 j (e5 e AC a b) g i (d7 f);simp only[g5,<- C7,e5,↓reduceIte] at hd;rw[hd] at n)
      rw[f0] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f0,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f6 h2;obtain ⟨z1,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j3 at h2 | unfold j4 at h2);simp only[t6,g5] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(C5 (e5 e AB a b) a g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(C5 (e5 e AC a b) a g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f6 h3;obtain ⟨z0,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j3 at h3 | unfold j4 at h3);simp only[t6,g5] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(C5 (e5 e AB a b) b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(C5 (e5 e AC a b) b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma cZ (m n e d sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (hsz:succ sz < d) :
  N1 m n e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) k ws (d7 (e7 ws))=AC ->
   (k6 m n e AC d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have w:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j f,
   e7 ws=i.reverse++a::(j.reverse++b::f) ->
   i2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   D3 m n e d sz pz k ws l a b i j f=AC ->
   (j8 m n e AC d sz ls pz ws a b a.s1 b.s1 (lor (b9 i) (b9 j)) i j f l).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro l a b i j f _ g h
  cases l<;>(
   simp only[D3,ae,↓reduceIte] at g h;rw[j1] at h;obtain ⟨z,h⟩:=f6 h;rw[j1,j1,j1,j1,f0,f0,f0,af,af,af] at h;unfold j8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,j2]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only[j2] at hb;rw[j1,j1] at h1;(first | unfold j3 at h1 | unfold j4 at h1);simp only[t6,g5] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only[j2] at hb;rw[j1] at h2;obtain ⟨y,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw[j1,j1] at h2;(first | unfold j3 at h2 | unfold j4 at h2);simp only[t6,g5] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only[j2] at hb;rw[j1] at h3;obtain ⟨x,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw[j1,j1] at h3;(first | unfold j3 at h3 | unfold j4 at h3);simp only[t6,g5] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[j1] at h4;obtain ⟨q,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw[j1,j1] at h4;(first | unfold j3 at h4 | unfold j4 at h4);simp only[t6,g5] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f6 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold N1
 exact H0 m n e AC d sz ls pz k ws _ _
  (fun a b i j f p g h=>by simpa only[c9,j2] using o AB a b i j f p g (by simpa only[D3,j1,ae,↓reduceIte] using h))
  (fun a b i j f p g h=>by simpa only[c9,j2] using o AC a b i j f p g (by simpa only[D3,j1,↓reduceIte] using h))
lemma cL (f i m g e k2:ℕ) (p:ac×g4) :
  l5 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AC ->
   (w5 i p.2.ws||(p4 f g e (succ (succ k2)) p).any
    (fun q=>l5 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases s:p.1
 . unfold l5 p4;simp only[s,ae,↓reduceIte,aj,an,S3];unfold U6;simp only[f0,U9,g6,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs]
     cases n:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:h9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r;have hne:h9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at n;cases n
        omega
       exact aG f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w d
     . rw[n] at d;rw[beq_eq.mp n];exact Gz f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
 . unfold l5 p4;simp only[s,↓reduceIte,ai,ao,S3];unfold V1;simp only[f0,U9,V0,Ho,Gw,g6,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;have hle_all:h9 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AV,bs,af];have hneT:h9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at j;cases j
       cases l:beq (h9 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d;have hne0:h9 p.2.ws≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (h9 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d;have hne1:succ (h9 p.2.ws)≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at k;cases k
           have v:succ (h9 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact cZ f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact At f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;have t:succ (h9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases cY f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws t (by simpa[g6] using d) with hb | hu
           . exact inl hb
           . exact inr (At f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g6] using hu))
       . rw[l] at d;rw[af] at d;have u:h9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact cX f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[g6] using hb)
         . right
           have y:AB=ble (succ (h9 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (h9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact At f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs];rw[beq_eq.mp j];exact Gz f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
lemma G8 (f d g i e k2:ℕ) (ps:W (ac×g4))
  (k:ps.all (fun p=>!w5 d p.2.ws)=AC)
  (j:(ps.flatMap (p4 f i e (succ (succ k2)))).all
   (fun q=>!l5 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  ps.all (fun p=>!l5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w5 d p.2.ws=AB:=by simpa using k p hp
 rw[cj]
 cases h:l5 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=cL f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p4 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Gm (g d f h e k2:ℕ) (rs:W g4)
  (j:rs.all (fun s=>!w5 d s.ws)=AC)
  (i:(rs.flatMap (fun s=>p4 g h e (succ (succ k2)) (AC,s))).all
   (fun q=>!l5 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  rs.all (fun s=>!l5 g d f h e (succ (succ (succ k2))) AC s.ls s.pz s.ws)=AC:=by
 have h1:=G8 g d f h e k2 (rs.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def z9 (f d e k:ℕ) (l:W E):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (a7 (!beq l.length (k+1)) l) f&&(if beq l.length k then j6 f l else AC)
end FastEval
section Soundness
def M3 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c0 x l<=1/\(c0 x l=1->P l)
structure e0 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t0 pairs w.tt
 hhi:w.hi=s9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:M3 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:M3 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma n7 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (hw:e0 M e d w) :
  M3 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨hw.hc ▸ t9 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bm i g;refine ⟨h1,fun he=>(v5 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e0 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,u4,u0];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e0 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u4,u0];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma x0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e0 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AB:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,u4,u0];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aZ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e0 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma dY {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e0 M e d a) (hb:e0 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,dU]
 . rw[ha.hhi,hb.hhi,dI]
 . refine ⟨t9 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bm u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v3 ha.hb.1,fun l hl=>?_⟩;rw[v6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=U8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t4,uP (h2 he).1,vP (h2 he).2,cm]
lemma eS {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e0 M e d a) (hb:e0 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,eQ]
 . rw[ha.hhi,hb.hhi,eA]
 . refine ⟨v3 ha.ha.1,fun l hl=>?_⟩;rw[v6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=U8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t9 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bm u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u5];rcases h2 he with h | h
   . rw[uP h,bl,D1 (by rw[bn,cm])]
   . rw[vP h,D1 (by rw[bn,cm])]
lemma dZ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:E}
  (j:∀ pq ∈ d,M.testBit pq.1=AC/\M.testBit pq.2=AC)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e0 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e0 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,dV (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,dJ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,u4,u0]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[L2 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[L2 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma bY {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e0 M o e a) (hb:e0 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c0 pz l)
  (v:∀ l < e.length,c0 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:E),e0 M o e w->∀ l < e.length,¬(c0 w.a l=1/\c0 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cx,cy hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Hm (An _) (n7 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Hm (An _) (n7 hb).1;have x:a.c < 64^e.length:=(n7 ha).1;have hbc_lt:b.c < 64^e.length:=(n7 hb).1
 have j:=Ac e.length pz (a.c&&&b.c) m (v3 x) (fun l hl=>by
  rw[v6];have:=v l hl;have:=((n7 ha).2 l hl).1;have:=((n7 hb).2 l hl).1;have:=(U8 (by omega:c0 a.c l<=1) (by omega:c0 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i4,h7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t9 (v3 ha.ha.1) (v3 hb.ha.1);have k:zc < 64^e.length:=t9 (t9 ha.ha.1 hb.ha.1) (v3 ha.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=bB h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,L4,K2 _ _ hl,p9]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,L4,K2 _ _ hl,p9]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,p9]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,p9]
    simpa[d,zc,p9,v6,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gv e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t9 (v3 ha.hb.1) (v3 hb.hb.1);have k:zc < 64^e.length:=t9 (v3 ha.ha.1) (t9 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c0 d l<=1/\c0 d l+c0 (a.c&&&b.c) l=c0 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=bP h1 h2 h3 h4 h5 h6
    have t:c0 a.nc l=1^^^(c0 a.a l|||c0 a.b l):=by
     rw[ha.hnc,ha.hc,L4,K2 _ _ hl,p9]
    have s:c0 b.nc l=1^^^(c0 b.a l|||c0 b.b l):=by
     rw[hb.hnc,hb.hc,L4,K2 _ _ hl,p9]
    have z:c0 a.c l=c0 a.a l|||c0 a.b l:=by rw[ha.hc,p9]
    have y:c0 b.c l=c0 b.a l|||c0 b.b l:=by rw[hb.hc,p9]
    simpa[d,zc,p9,v6,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gv e.length _ _ i.1 h.1 (fun l hl=>by
    change c0 (pz - d) l=c0 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Yt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e0 M e d a) (hb:e0 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c0 (a.c&&&b.c) l<=c0 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v6,p9]
 . exact Zm h1 h2 h3 h4
 . exact Zx h1 h2 h3 h4
lemma dE (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma dX (M p q:ℕ) (hp:M.testBit p=AC) (hq:M.testBit q=AC)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma I4 (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cR (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H1 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AC/\f.testBit pq.1=AC /\
            M.testBit pq.2=AC/\f.testBit pq.2=AB)
  {nu:ℕ} {zs:W ℕ} {ws:W E} (k:∀ w ∈ ws,e0 M e i w)
  (h:j0 (f2 M) (g3 M) f nu zs (ws.map E.tt).toFinset) :
  a7 AC ws=2^e.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yh (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (dE M e[r].1 e[r].2) (dX M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AC;rw[n2 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AC at j;rw[n2 (k w hw)] at j;simp[hr] at j
lemma Ah {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {zs:W ℕ} {ws:W E} (i:∀ w ∈ ws,e0 M d f w)
  (h:j0 (f2 M) (g3 M) e 0 zs (ws.map E.tt).toFinset) :
  a7 AB ws=2^d.length - 1:=by
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yi (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    k (I4 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n6 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AC at g;rw[n6 (i w hw)] at g;simp[hr] at g
lemma E5 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (n:(ws.map E.tt).Nodup)
  (l:∀ w ∈ ws,e0 M d g w)
  (h:j0 (f2 M) (g3 M) e nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a7 AB ws=2^d.length - 1:=by
 have f:=p3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m2,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Af (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    o (I4 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n6 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AC at i;rw[n6 (l w hw)] at i;simp[hr] at i
lemma Z7 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j0 (f2 M) (g3 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BV,AK ha'] at hc;have:=cu b e;omega
       . rw[AK hb'] at hc;have:=cu a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,df _,BE _,AM _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Af (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
       ⟨o.2.1,o.2.2.2⟩ (I4 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases I4 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases I4 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases cR M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AK hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Af (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
     ⟨o.2.1,o.2.2.2⟩ (I4 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,de _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Go {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W E) (h:∀ w ∈ ws,e0 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AC/\u.testBit e[r].2=AB) \/
   (∃ u ∈ S,u.testBit e[r].1=AB/\u.testBit e[r].2=AC)) :
  j6 (2^e.length - 1) ws=AC:=by
 rw[F3,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d0 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AB:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n6 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,l.1,l.2]
  have k:(d0 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=G9 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=G9 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AB:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[x0 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,m.1,m.2]
  have k:(d0 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=G9 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=G9 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold j5;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact da.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[aD,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact da.mp q hu (x w hw o))
       unfold z8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AC
       . simp only[t,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n6 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold z8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AC
       . simp only[s,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[x0 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(z8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold z8 at n;split_ifs at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
       . rw[x0 (h w hw)] at n;simp[hr] at n
       . rw[n6 (h w hw)] at n;simp[hr] at n
lemma Ad {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
            M.testBit pq.2=AC/\d.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (m:(ws.map E.tt).Nodup)
  (j:∀ w ∈ ws,e0 M f l w)
  (h:j0 (f2 M) (g3 M) d nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  j6 (2^f.length - 1) ws=AC:=by
 have g:=p3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=E5 hp m j h (Nat.le_refl _) (by omega);refine Go ws j (ws.map E.tt).toFinset ∅ (df _) (BE _) (AM _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m2,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AC at e;rw[n6 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Z7 hp zs nu (ws.map E.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Go ws j R S hR hS n q
lemma aE {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw:E} {r:W E} (z0:((nw::r).map E.tt).Nodup)
  (s:∀ w ∈ nw::r,e0 M d p w)
  (h:j0 (f2 M) (g3 M) j nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a7 AC r) nw.s0) (2^d.length - 1) ||
   beq (lor (a7 AC r) nw.a0) (2^d.length - 1))=AC:=by
 have o:=p3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have z2:=E5 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map E.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m2,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AC at n;rw[n6 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Z7 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e0 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(a7 AC r).testBit i=AB:=fun i hi=>by
  rw[m2];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[h7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n6 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (da.mp z1 v)
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[n6 e];simp[hi]
 . right;apply aw;intro i;rw[h7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[x0 e];simp[hi,m,l]
       . left;rw[m2,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[x0 e];simp[hi]
lemma Hd {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw kw:E} {r:W E} (z2:((nw::kw::r).map E.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e0 M d s w)
  (h:j0 (f2 M) (g3 M) j nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A0 (2^d.length - 1) (a7 AC r) nw.s0 nw.a0 kw.s0 kw.a0=AC:=by
 have q:=p3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have za:=E5 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map E.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m2,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AC at m;rw[n6 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Z7 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e0 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(a7 AC r).testBit i=AB:=fun i hi=>by
  rw[m2];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AC->nw.tt ∉ S)->(b1=AB->nw.tt ∉ R) ->
   (b2=AC->kw.tt ∉ S)->(b2=AB->kw.tt ∉ R) ->
   lor (lor (a7 AC r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[h7,h7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n6 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n6 f];simp[hi,p,o]
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[x0 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[x0 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m2,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cz hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[x0 e,x0 f];simp[hi]
    . rw[x0 e,n6 f];simp[hi]
    . rw[n6 e,x0 f];simp[hi]
    . rw[n6 e,n6 f];simp[hi]
 unfold A0;simp only[f0,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AC AC (fun _=>da.mp l z0) (by simp) (fun _=>da.mp l z1) (by simp)
 . right;left;exact g AC AB (fun _=>da.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AB AC (by simp) (fun _=>z0) (fun _=>da.mp l z1) (by simp)
 . right;right;right;exact g AB AB (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Ai {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (j:(ws.map E.tt).Nodup)
  (h:j0 (f2 M) (g3 M) d nb.toNat zs (ws.map E.tt).toFinset) (s:zs.length<=1) :
  w7 nb d (M^^^d) ws=AC:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=R8 j h;simp[w7,ha]
 | cons z zs =>
  have p:zs=[]:=AJ (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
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
     simp only[f2,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w7,f0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w7,f0,af,beq_eq,i4];left;rw[h1,h2,bo,<- he]
       . simp only[w7,f0,af,beq_eq,h7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=R8 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- CB] using this.symm
     simp[w7,f0,hx,t]
lemma Gx {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (xb:(ws.map E.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (x4:e≠0) (x3:e≠M)
  (h:j0 (f2 M) (g3 M) e nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  B0 nb M e (M^^^e) ws=AC:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Ai xb h h1
   cases ws with
   | nil=>simp[w7] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[B0,w7] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w7,f0,af,beq_eq] at zw;simp only[B0,f0,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w7] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p3 h;rw[bR xb,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xt:∃ za o s1 i7,
      za.toNat+o.toNat<=nb.toNat /\
      r8 (f2 M) (g3 M) za (ws.map E.tt).toFinset z1 s1 /\
      r8 (f2 M) (g3 M) o s1 z2 i7/\i7={e}:=by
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
       simp only[B0,f0,af,beq_eq,i4,h7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[B0,f0,af,beq_eq,i4,h7,u9];rcases zn with he | he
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
        simp only[B0,f0,af,beq_eq,i4,h7,u9];rcases xn with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B0,f0,af,beq_eq,i4,h7]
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
def i1 (ws:W E) (l:ℕ):ℕ:=(ws.map fun w=>c0 w.c l).sum
lemma Zc {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (k:(ws.map E.tt).Nodup) (i:∀ w ∈ ws,e0 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i1 ws l<=((ws.map E.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC)).card:=by
 induction ws with
 | nil=>simp[i1]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e0 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n7 g).2 l hl;simp only[i1,bL,db,AH,AY]
  have j:w.tt ∉ (f.map E.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AC
  . simp only[hf,↓reduceIte,bv j];unfold i1 at iht;omega
  . have n:c0 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def r9 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W E):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c0 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (f2 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,k7 e av (w.tt&&&e)) /\
   c0 pz l+lb_l+i1 ws l=32+u+k
lemma Zp {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W E}
  (h:r9 d e k nu2 pz ws) (hle:f<=nu2) :
  r9 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma H2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W E}
  (z2:(ws.map E.tt).Nodup) (y:∀ w ∈ ws,e0 M n d w)
  (j:r9 avM_fn d k nu pz ws)
  (z0:j0 (f2 M) (g3 M) e nu zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 d.length=f9 d.length:=by
 rw[v4 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cx,cy hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map E.tt).toFinset,k7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Gb f q o zs nu (ws.map E.tt).toFinset av z0 i;have g:=Hc r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (T8 g (by omega) z)
 have hfc:=Zc z2 y hl;omega
lemma Yw {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W E} {a b:E} :
  ∀ (l1 j:W E) (e:ℕ) (f:W E) (c:g4),
   (c ∈ n8 k m i d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor e (a7 d l1)) (e8 l (l1.reverse++j) f) f AB \/
    c ∈ n8 k m i d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor e (a7 d l1)) (e8 l (l1.reverse++j) f) f AC) ->
   c ∈ D5 k m i d g sz ls pz ws a (c9 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,D5,bp,BN,x7,h7,ct] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,D5,bp];right;apply ih (y::j) (lor e (c9 d y)) f c;simpa[be,bd,n0,h7,bk] using hc
lemma Yx {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W E} {a b:E} :
  ∀ (l0 i:W E) (e:ℕ) (l1 f:W E) (c:g4),
   (c ∈ n8 j k h d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor (lor e (a7 d l0)) (a7 d l1)) (e8 (l0.reverse++i) l1.reverse f) f AB \/
    c ∈ n8 j k h d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor (lor e (a7 d l0)) (a7 d l1)) (e8 (l0.reverse++i) l1.reverse f) f AC) ->
   c ∈ k6 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,k6,bp,BN,x7,h7,ct] at hc ⊢;left;exact Yw l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,k6,bp];right;apply ih (y::i) (lor e (c9 d y)) l1 f c;simpa[be,bd,n0,h7,bk] using hc
lemma aK {i j g:ℕ} {f sz ls pz:ℕ} {ws:W E} {a:E} :
  ∀ (l0 h:W E) (d:ℕ) (e:W E) (c:g4),
   c ∈ I2 i j g f sz ls pz ws a (lor d (a7 AB l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w8 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w8,bp,BN,x7,h7,ct] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w8,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n0,c9,h7,bk] using hc
lemma Hq {l1 l2:W E} (hp:l1.Perm l2) (l:ℕ):i1 l1 l=i1 l2 l :=
 (hp.map _).sum_eq
lemma Yg {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W E} {a b nw:E} (m:ac)
  (j:e0 M zh e a) (n:e0 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:r9 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c0 pz l)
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
  r9 y e k nu pz' x4 /\
  (z0 < 64^e.length/\∀ l < e.length,c0 z0 l<=62 /\
   c0 z0 l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l):=by
 have g:=n7 j;have h:=n7 n;have zn:a.c&&&b.c < 64^e.length:=v3 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t9 (t9 j.ha.1 n.ha.1) (v3 j.hb.1)
  . exact t9 (v3 j.ha.1) (t9 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c0 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v6,p9]
  . exact aS h1 h2 h3 h4
  . exact bA h1 h2 h3 h4
 have zg:∀ l < e.length,c0 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v6];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (U8 h1 h2).1
 have zm:=Ac e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m4 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x3:=Yt j n m
 have d:∀ l < e.length,c0 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c0 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c0 ((pz+(a.c&&&b.c)) - nw.c) l+c0 nw.c l=c0 pz l+c0 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c0 (a.c&&&b.c) l<=c0 nw.c l:=by rw[zd];exact x3 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (f2 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k7 zo av' (w.tt&&&zo)) /\
    c0 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i1 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=c0 a.c l+c0 b.c l+i1 r l:=by
   rw[Hq v l];simp only[i1,bL,db];omega
  have hsum_nwr:i1 (nw::r) l=c0 nw.c l+i1 r l:=by
   simp only[i1,bL,db]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c0 a.c l=0/\c0 b.c l=0
  . rcases Gr av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Gn zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c0 (a.c&&&b.c) l=0:=by rw[v6,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Gp zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c0 (a.c&&&b.c) l=0:=by rw[v6,t.1,t.2];rfl
        omega
  . have zs:c0 a.c l=1\/c0 b.c l=1:=by omega
    have za:k7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v5 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u5,h0,BZ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bo,bn,cm];exact f b p
         . rw[u5,h1,bl,D1 (by rw[bn,cm])];right;left;rfl
     . rcases (v5 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h0];left;simp
         . rw[u5,h0,ct];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t4,h1,bn,cm];exact f a q
         . rw[u5,h1,D1 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aR zz zy).2 zs;rw[v6] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::b::r) l=c0 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::a::r) l=c0 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m4 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i1 (nw::a::b::r) l=c0 a.c l+c0 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Ym {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W E} {a nw:E}
  (zd:e0 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:r9 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c0 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  r9 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c0 z l<=62/\c0 z l=c0 pz l - c0 a.c l):=by
 have g:=n7 zd
 have e:=m4 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (f2 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k7 z1 av' (w.tt&&&z1)) /\
    c0 (pz - a.c) l+lb_l+i1 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cx,cy hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=c0 a.c l+i1 r l:=by
   rw[Hq v l];simp only[i1,bL,db]
  have hsum_nwr:i1 (nw::r) l=c0 a.c l+i1 r l:=by
   simp only[i1,bL,db,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c0 a.c l=0
  . rcases Gs (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Gn t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Gq t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
  . have hca1':c0 a.c l=1:=by omega
    have q:k7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,L2 (y _ zb)];rcases (v5 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m4 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i1 (nw::a::r) l=c0 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,db];omega
   rw[e.2 l hl] at heq';omega
lemma Ae {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z1:∀ w ∈ ws,e0 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w8 M (2^d.length - 1) i g sz ls pz ws n f (a6 f)).any (fun s=>l s.ls s.pz s.ws)=AC ->
    t7 M (2^d.length - 1) i (a6 ws) ls pz e l ws n f=AC:=by
 have z:ble sz g=AC:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w8,aq,af] at h;change AA (motive:=fun _=>ac) (t7 M (2^d.length - 1) i (a6 ws) ls pz e l ws m (a::f)) AC _=AC;rw[f0,af];rcases h with h1 | h2
  . left;unfold I2 at h1
    cases hp':D9 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':u7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m6,List.any_cons,bc,bq,z,ak,<- ze,g6,af] at h1;simp only[Bu,h8,F7,Im,g6]
    have p:beq (lor (a7 AB ws) a.s1) (2^d.length - 1)=AC:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(a7 AB ws|||a.s1).testBit r=AB:=fun r hr=>by
      rw[au,m2,n2 o]
      have h1:ws.any (fun w=>(c9 AB w).testBit r)=AB:=by
       simp only[AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n6 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (a7 AB f) (a7 AB m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (a7 AB ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[h7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AC:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- h7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:a7 AB ws|||a.s1=((a7 AB f|||a7 AB m)|||a.a0)|||a.s0:=by
         rw[y,A3,z4,n0,<- aZ o];apply aw;intro j;simp only[au,c9]
         cases (a7 AB f).testBit j<;>cases (a7 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cz hr)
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
lemma R3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c0 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c0 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c0 c l<=1)
  (h1:beq (land (sub pz δ) (f9 L)) (f9 L)=AC)
  (h2:beq (land (sub (sub pz δ) c) (f9 L)) (f9 L)=AC) :
  beq (land (sub pz c) (f9 L)) (f9 L)=AC:=by
 have d:=m4 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c0 (pz - δ) l :=
  (v4 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using h1)
 have f:=m4 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c0 (pz - δ - c) l :=
  (v4 L (pz - δ - c) f.1).mp (by simpa[i4,beq_eq] using h2)
 have e:=m4 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v4 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Gu {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c0 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c0 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c0 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c0 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c0 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BY]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[h7,i4,p9,v6];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma U7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:E} (hw:e0 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c0 w.nc l<=1:=by
 have hc:=n7 hw;have h1:o5 d.length < 64^d.length:=An d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BY]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[L4,K2 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c0 w.c l<;>decide
lemma Gi {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W E} {a b:E} (f:ac)
  (k:∀ w ∈ ws,e0 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a6 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[h7,i4,u9,au,ar,ay] at g;rw[<- g]
 cases d:(a6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AB:=by
    by_contra h1;have ht:a.s0.testBit r=AC:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AC:=by
     rw[g6,m2,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AB:=by
    by_contra h1;have ht:b.s0.testBit r=AC:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AC:=by
     rw[g6,m2,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i4,h7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aP {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:e0 M d e a) (hb:e0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i4,h7,u9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aQ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:e0 M d e a) (hb:e0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i4,h7,u9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma T1 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e8 e f d):w ∈ ws:=by
 rw[g];unfold e8 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma R7 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W E} {a b k:E} {isOr:ac}
  (l:∀ w ∈ ws,e0 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:a7 AB (e5 guard isOr a b::k::e8 i j h)=2^d.length - 1) :
  a6 ws=2^d.length - 1:=by
 rw[g6];have ha:e0 M d f a:=l a (g ▸ by simp)
 have hb:e0 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m2]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(a7 AB (e5 guard isOr a b::k::e8 i j h)).testBit r=AC:=by
    rw[o,ax];simp[hr]
   rw[m2,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aP ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,T1 g p,e⟩
 . simp only[hr,decide_false,AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n6 (l w hw)];simp[hr]
lemma Yb (ws:W E) (r:ℕ) :
  (d0 ws).testBit r=AC <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction ws with
 | nil =>
  simp only[d0,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d0,au,ar,af,ah,Ax,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BG f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,cs] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma G6 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W E} {a b i w:E} {p:ac}
  (zt:(ws.map E.tt).Nodup) (zh:∀ u ∈ ws,e0 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e8 k l d)
  (v:j5 ((2^e.length - 1)^^^d0 ws) w=AB) :
  j6 (2^e.length - 1) (e5 n p a b::i::e8 k l d)=AB:=by
 set o:=2^e.length - 1
 have ha:e0 M e q a:=zh a (z ▸ by simp)
 have hb:e0 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=T1 z t;have s:e0 M e q w:=zh w zc
 have j:(a::b::e8 k l d).map E.tt |>.Nodup:=by
  have hp:AW (a::b::e8 k l d) ws:=by
   rw[z];unfold e8;have h1:AW (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BO
   have h2:AW (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map E.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e8 k l d).map E.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e5 n p a b::i::e8 k l d
 have za:∀ r,w.s1.testBit r=AC->(d0 ws).testBit r=AB->(d0 g).testBit r=AB:=by
  intro r z2 zi;by_contra htrue;have ht:(d0 g).testBit r=AC:=by cases h:(d0 g).testBit r<;>simp_all
  rw[Yb] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu zq=>G9 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e5 n p a b).s1.testBit r=AB:=by
   cases h:(e5 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aQ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AB:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e5 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,cs] at y;have z0:e8 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (T1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (T1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,BF,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j5 (o^^^d0 g) w=AB:=by
  unfold j5 at v ⊢;simp only[BQ] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (o^^^d0 ws) f) 0=AB->beq (land (o^^^d0 g) f) 0=AB:=by
   intro f zu zm;have zs:land (o^^^d0 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d0 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d0 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i4,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n2 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AC:=by simp[o,zv]
     have h0':((o^^^d0 g)&&&f).testBit r=AB:=by rw[<- i4,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d0 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[F3]
 have zf:g.all (j5 (o^^^d0 g))=AB:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma H3 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e8 e f d:=by
 rw[g] at hw;unfold e8;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Gc {ws:W E} (d:(ws.map E.tt).Nodup)
  {x y:E} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zo {ws l n j:W E} {a b u1 u2:E}
  (g:(ws.map E.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:E->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e8 l n j,P w=AC:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map E.tt).Nodup:=g.sublist (List.filter_sublist.map E.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BW] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[BF,bL,BF,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AC:=by rw[<- Gc g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AC:=by rw[<- Gc g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BM,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zn {ws k l i:W E} {a b u1 u2 u3:E} {us:W E}
  (m:(ws.map E.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:E->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e8 k l i,P w=AC:=by
 have d:((ws.filter P).map E.tt).Nodup:=m.sublist (List.filter_sublist.map E.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,H3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Ic {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e0 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u4,u0];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Xu {M:ℕ} {d y:W (ℕ×ℕ)} {zi za ls pz:ℕ} {f:ac}
  {v:ℕ->ℕ->W E->ac} {ws:W E} {u1 u2:E}
  (zd:∀ w ∈ ws,e0 M d y w)
  (h1:u1 ∈ ws) (h2:u2 ∈ ws) (zo:u1≠u2)
  (zk:j5 ((2^d.length - 1)^^^d0 ws) u1=AB)
  (zj:j5 ((2^d.length - 1)^^^d0 ws) u2=AB) :
  ∀ n o,(∀ a ∈ n,a ∈ ws)->t7 zi (2^d.length - 1) za (a6 ws) ls pz f v ws n o=AB:=by
 set e:=2^d.length - 1
 have m:∀ u ∈ ws,j5 (e^^^d0 ws) u=AB ->
   ∃ r,e.testBit r=AC/\(a6 ws).testBit r=AB/\∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold j5 at hv;simp only[BQ] at hv;have zn:land (e^^^d0 ws) u.a0≠0:=fun hz=>by rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  have zr:∃ r,(land (e^^^d0 ws) u.a0).testBit r=AC:=by
   by_contra t;push Not at t;apply zn;apply aw;intro r;rw[cp];cases h:(land (e^^^d0 ws) u.a0).testBit r
   . rfl
   . exact absurd h (t r)
  rcases zr with ⟨r,hr⟩;rw[i4,ar,ah,ay] at hr;have j:=zd u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ay] at h2'
   have hs0sub:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>by
    rw[j.hs0,ar,ah] at h0;exact h0.2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have l:(d0 ws).testBit r=AB:=by
   cases hd:(d0 ws).testBit r
   . rfl
   . exfalso;have h1':=hr.1;rw[hd] at h1';have ze:e.testBit r=AB:=by cases hm:e.testBit r<;>simp_all
     have z0:r < d.length:=by
      by_contra zq;rw[Ic j r (cz zq)] at g;cases g.1
     have z:e.testBit r=AC:=by
      change (2^d.length - 1).testBit r=AC;rw[ax];exact decide_eq_true z0
     rw[z] at ze;cases ze
  have p:e.testBit r=AC:=by
   have h1':=hr.1;rw[l] at h1';cases hm:e.testBit r<;>simp_all
  have i:∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=fun a ha zh=>by
   cases zg:a.s1.testBit r
   . rfl
   . exact absurd (G9 ws r l a ha u hu zg g.1) zh
  refine ⟨r,p,?_,i⟩;rw[g6,m2];cases h:ws.any (fun w=>(c9 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,z2⟩:=bz.mp h
    by_cases zf:a=u
    . subst zf;exact absurd z2 (by simp[c9,g.2])
    . have zc:=zd a ha;rw[c9,zc.hs0,ar,ah] at z2;exact absurd z2.2 (by simp[i a ha zf])
 obtain ⟨r1,z,zt,zm⟩:=m u1 h1 zk;obtain ⟨r2,zp,zs,zl⟩:=m u2 h2 zj
 have k:∀ a ∈ ws,beq (lor (a6 ws) a.s1) e=AB:=by
  intro a ha;cases h:beq (lor (a6 ws) a.s1) e
  . rfl
  . exfalso;have z1:=beq_eq.mp h
    by_cases s:a=u1
    . rw[s] at z1;have h':=congrArg (·.testBit r2) z1;rw[h7,au,zs,zl u1 h1 zo,zp] at h';cases h'
    . have h':=congrArg (·.testBit r1) z1;rw[h7,au,zt,zm a ha s,z] at h';cases h'
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a zb ih =>
  intro o q
  change AA (motive:=fun _=>ac) (t7 _ _ _ _ _ _ _ _ _ zb (a::o)) AC
   (AA AB _ (beq (lor (a6 ws) a.s1) e))=AB
  rw[k a (q a (by simp))];exact ih (a::o) (fun x hx=>q x (by simp[hx]))
lemma aX {M:ℕ} {z n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (zd o:ℕ->ℕ->W E->ac) (ws:W E)
  (xm:(ws.map E.tt).Nodup) (xk:∀ w ∈ ws,e0 M z n w)
  (z1:pz < 64^n.length) (ze:∀ l < n.length,32<=c0 pz l)
  (xs:succ sz=j) :
  ((k6 M (2^z.length - 1) (f9 n.length) AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC \/
   t7 M (2^z.length - 1) (f9 n.length) (a6 ws) ls pz AC zd ws ws []=AC) ->
   I9 M (2^z.length - 1) (f9 n.length) (shiftRight (f9 n.length) 5) (a6 ws) (d0 ws) ls pz zd o ws (e6 (fun _=>AB) (e7 ws))=AC:=by
 let e:=f9 n.length;let k:=2^z.length - 1;let ck (w:E):=beq (land (sub pz w.c) e) e;have hnd':((e7 ws).map E.tt).Nodup:=((H7 ws).map E.tt).nodup_iff.mpr xm;have hwf':∀ w ∈ e7 ws,e0 M z n w:=fun w hw=>xk w ((H7 ws).subset hw);have xc:ble (sub sz 1) j=AC:=ble_eq.mpr (by change sz - 1<=j;omega);have xb:ble sz j=AC:=ble_eq.mpr (by omega);have xa:ble (succ sz) j=AC:=ble_eq.mpr (by omega);have xf:beq sz j=AB:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xe:beq (succ sz) j=AC:=beq_eq.mpr xs;have xd:beq (succ (succ sz)) j=AB:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':E->ac) (m:ac) (f:E->E->ac) a b g i d,
   e7 ws=g.reverse++a::(i.reverse++b::d) ->
   ((j6 k (e5 e m a b::a::e8 g i d)=AC \/
    j6 k (e5 e m a b::b::e8 g i d)=AC)->f a b=AC) ->
   (j8 M k e AC j sz ls pz ws a b a.s1 b.s1 (lor (b9 g) (b9 i)) g i d m).any (fun s=>o s.ls s.pz s.ws)=AC ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if m then p6 M k e (shiftRight e 5) pz (beq (a6 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (e6 ck' d) (lor a.tt b.tt)
    else p5 k e (shiftRight e 5) pz (beq (a6 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b9 g) (b9 i)) (b9 d) g i (e6 ck' d) (land a.tt b.tt))=AC:=by
  intro ck' m f a b g i d p zk h;have zn:a ∈ e7 ws:=p ▸ by simp
  have zm:b ∈ e7 ws:=p ▸ by simp
  have u:=hwf' a zn;have t:=hwf' b zm;have za:a.c < 64^n.length/\∀ l < n.length,c0 a.c l<=1:=⟨(n7 u).1,fun l hl=>((n7 u).2 l hl).1⟩;have z2:b.c < 64^n.length/\∀ l < n.length,c0 b.c l<=1:=⟨(n7 t).1,fun l hl=>((n7 t).2 l hl).1⟩;have hδ_and:=Gu ⟨u.ha.1,fun l hl=>(u.ha.2 l hl).1⟩ (U7 t) ⟨t.ha.1,fun l hl=>(t.ha.2 l hl).1⟩ (U7 u);have hδ_or:=Gu ⟨u.hb.1,fun l hl=>(u.hb.2 l hl).1⟩ (U7 t) ⟨t.hb.1,fun l hl=>(t.hb.2 l hl).1⟩ (U7 u)
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,xc,xb,xa,xf,xe,xd,
    aj,ak,an,ao,ap,j2] at h
   first
   | (cases x:i2 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (cases x:i2 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨x,?_⟩;simp only[p5,p6,ae,↓reduceIte];apply f8 z0;rw[f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j2] at hb;apply f8 hb
     first | unfold L7 | unfold M0
     apply f8 hf;(first | unfold j3 | unfold j4);simp only[z6,m5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inl (by rw[<- y9];simpa[e5] using zf))
     have xu:ck a=AC:=by
      first
      | exact R3 z1 ze hδ_and.1 hδ_and.2 za.1 za.2 z0 zx
      | exact R3 z1 ze hδ_or.1 hδ_or.2 za.1 za.2 z0 zx
     apply f8 (by simp[xj,xu]);simp only[<- j2] at hb;apply f8 hb
     first | unfold F4 | unfold F5
     apply f8 zx;simp only[<- j2] at zq;apply f8 zq
     first
     | (have hd:=C4 k (e5 e AB a b) a g i (e6 ck' d);simp only[m5,<- y9,e5,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=C4 k (e5 e AC a b) a g i (e6 ck' d);simp only[m5,<- y9,e5,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f8 zf;apply f8 hf;(first | unfold j3 | unfold j4);simp only[z6,m5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inr (by rw[<- y9];simpa[e5] using zf))
     have xt:ck b=AC:=by
      first
      | exact R3 z1 ze hδ_and.1 hδ_and.2 z2.1 z2.2 z0 zv
      | exact R3 z1 ze hδ_or.1 hδ_or.2 z2.1 z2.2 z0 zv
     apply f8 (by simp[xj,xt]);simp only[<- j2] at hb;apply f8 hb
     first | unfold F4 | unfold F5
     apply f8 zv;simp only[<- j2] at zq;apply f8 zq
     first
     | (have hd:=C4 k (e5 e AB a b) b g i (e6 ck' d);simp only[m5,<- y9,e5,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=C4 k (e5 e AC a b) b g i (e6 ck' d);simp only[m5,<- y9,e5,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f8 zf;apply f8 hf;(first | unfold j3 | unfold j4);simp only[z6,m5];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(R2 (e5 e AB a b) a b g i d).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Gi AB hwf' zn zm (beq_eq.mp zl);rw[E7] at r;have zo:beq (a6 ws) k=AC:=beq_eq.mpr r;apply f8 zo;unfold Av;apply f8 zw;rw[E7,r] at zl;apply f8 zl)
     | (have hc:=(R2 (e5 e AC a b) a b g i d).symm;simp only[e5,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Gi AC hwf' zn zm (beq_eq.mp zl);rw[E7] at r;have zo:beq (a6 ws) k=AC:=beq_eq.mpr r;apply f8 zo;unfold Ay;apply f8 zw;rw[E7,r] at zl;apply f8 zl)
     apply f8 hf;(first | unfold j3 | unfold j4);simp only[z6,m5];exact hn)
 have v:∀ (ck':E->ac) (f:E->E->ac)
   (fA fO:E->ac->E->ac->ℕ->ℕ->W E->W E->d8->ℕ->ac),
   (∀ m a b g i d,e7 ws=g.reverse++a::(i.reverse++b::d) ->
    (j6 k (e5 e m a b::a::e8 g i d)=AC \/
     j6 k (e5 e m a b::b::e8 g i d)=AC)->f a b=AC) ->
   (∀ a b zc y g i d tt,p5 k e (shiftRight e 5) pz (beq (a6 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fA a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (∀ a b zc y g i d tt,p6 M k e (shiftRight e 5) pz (beq (a6 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fO a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (k6 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC ->
   u6 ls fA fO (e6 ck' (e7 ws))=AC:=by
  intro ck' f fA fO zk xw xv q
  rw[S4 ck' ls fA fO
   (fun a b zc y _ _ g i d tt=>fA a (ck' a) b (ck' b) zc y g i (e6 ck' (k5 d)) tt)
   (fun a b zc y _ _ g i d tt=>fO a (ck' a) b (ck' b) zc y g i (e6 ck' (k5 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g5])
   (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)]
  exact G7 M k e AC j sz ls pz o ws xm _ _
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d p (zk AB a b g i d p) (by simpa only[c9,j2] using h);exact ⟨hp,by simpa only[g5,ae,↓reduceIte] using xw a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d p (zk AC a b g i d p) (by simpa only[c9,j2] using h);exact ⟨hp,by simpa only[g5,↓reduceIte] using xv a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) q
 intro zg;change I9 M k e (shiftRight e 5) (a6 ws) (d0 ws) ls pz zd o ws (e6 (fun _=>AB) (e7 ws))=AC;unfold I9
 cases zb:beq (a6 ws) k
 . rw[Hg,m5,Hp];have zz:xor k (d0 ws)=k^^^d0 (e7 ws):=by rw[Aw];rfl
   rw[zz]
   cases hf:(e7 ws).filter (fun w=>!j5 (k^^^d0 (e7 ws)) w) with
   | nil =>
    rw[f0,af];rcases zg with q | hu
    . left;unfold Bq;rw[U3];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,H8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I1];exact id) q
    . exact inr hu
   | cons u1 xp =>
    cases xp with
    | nil =>
     rw[f0,af];rcases zg with q | hu
     . left;unfold Br
       have xi:∀ m a b g i d,e7 ws=g.reverse++a::(i.reverse++b::d) ->
         (j6 k (e5 e m a b::a::e8 g i d)=AC \/
          j6 k (e5 e m a b::b::e8 g i d)=AC)->(beq a.tt u1.tt||beq b.tt u1.tt)=AC:=by
        intro m a b g i d p hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ (e7 ws).filter (fun w=>!j5 (k^^^d0 (e7 ws)) w):=by rw[hf];simp
        have zs:=H3 p (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:j5 (k^^^d0 (e7 ws)) u1=AB:=by simpa using (ca.mp zt).2
        rcases hd with hda | zj
        . rw[G6 hnd' hwf' p (inl rfl) zs zr] at hda;cases hda
        . rw[G6 hnd' hwf' p (inr rfl) zs zr] at zj;cases zj
       exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xi
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,H8,E3];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I1,E4];all_goals exact id) q
     . exact inr hu
    | cons u2 x1 =>
     have x3:t7 M k e (a6 ws) ls pz AC zd ws ws []=AB:=by
      have x4:((u1::u2::x1).map E.tt).Nodup:=by
       rw[<- hf];exact hnd'.sublist (List.filter_sublist.map E.tt)
      have x2:u1.tt≠u2.tt:=fun he=>(bf.mp x4).1 (by simp[he]);have zy:u1≠u2:=fun he=>x2 (congrArg E.tt he);have xo:=ca.mp (hf ▸ (by simp:u1 ∈ u1::u2::x1));have xn:=ca.mp (hf ▸ (by simp:u2 ∈ u1::u2::x1));have xy:u1 ∈ ws:=(H7 ws).subset xo.1;have xx:u2 ∈ ws:=(H7 ws).subset xn.1;have xr:j5 (k^^^d0 ws) u1=AB:=by rw[<- Aw];simpa using xo.2
      have xq:j5 (k^^^d0 ws) u2=AB:=by rw[<- Aw];simpa using xn.2
      exact Xu xk xy xx zy xr xq ws [] (fun _ hx=>hx)
     have q:(k6 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC:=by
      rcases zg with hk | hu
      . exact hk
      . rw[x3] at hu;cases hu
     cases x1 with
     | nil =>
      unfold Bs
      have xh:∀ m a b g i d,e7 ws=g.reverse++a::(i.reverse++b::d) ->
        (j6 k (e5 e m a b::a::e8 g i d)=AC \/
         j6 k (e5 e m a b::b::e8 g i d)=AC)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AC:=by
       intro m a b g i d p hd;rw[ah,beq_eq,beq_eq];by_contra xl;obtain ⟨w,zi,zp⟩:=Zo hnd' p (fun w=>!j5 (k^^^d0 (e7 ws)) w) hf xl;have zh:j5 (k^^^d0 (e7 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[G6 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[G6 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xh
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,H8,E3];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I1,E4];all_goals exact id) q
     | cons u3 tl3 =>
      have xg:∀ m a b g i d,e7 ws=g.reverse++a::(i.reverse++b::d) ->
        (j6 k (e5 e m a b::a::e8 g i d)=AC \/
         j6 k (e5 e m a b::b::e8 g i d)=AC)->AB=AC:=by
       intro m a b g i d p hd;obtain ⟨w,zi,zp⟩:=Zn hnd' p (fun w=>!j5 (k^^^d0 (e7 ws)) w) hf;have zh:j5 (k^^^d0 (e7 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[G6 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[G6 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      rw[Gt];exact v (fun _=>AB) (fun _ _=>AB) _ _ xg (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,E3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,E4];exact id) q
 . rw[f0,af];rcases zg with q | hu
   . left;rw[U3];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) q
   . exact inr hu
lemma aW {M:ℕ} {l r:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (n:ℕ->ℕ->W E->ac) (ws:W E)
  (zd:(ws.map E.tt).Nodup) (ze:∀ w ∈ ws,e0 M l r w) :
  (k6 M (2^l.length - 1) guard AC d d ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=AC ->
   N0 M (2^l.length - 1) guard (shiftRight guard 5) (a6 ws) ls pz n ws (e6 (fun _=>AB) (e7 ws))=AC:=by
 set m:=2^l.length - 1
 have hwf':∀ w ∈ e7 ws,e0 M l r w:=fun w hw=>ze w ((H7 ws).subset hw);have y:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have x:ble d d=AC:=ble_eq.mpr (le_refl _);have v:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq d d=AC:=beq_eq.mpr rfl;have z:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro t;unfold N0
 cases z2:beq (a6 ws) m
 . rw[S4 (fun _=>AB) ls _ _
    (fun a b za q _ _ g i f tt=>K5 m guard (shiftRight guard 5) pz n ws a b za q g i (e6 (fun _=>AB) (k5 f)) tt)
    (fun a b za q _ _ g i f tt=>K7 M m guard (shiftRight guard 5) pz n ws a b za q g i (e6 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g5])
    (fun _ _ _ _ _ _ _=>by simp only[g5]) (e7 ws)]
   refine G7 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f z1 h;unfold j8 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c9] at h
    first
    | (cases e:i2 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (cases e:i2 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold K5 | unfold K7
    simp only[g5];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j2] at hb;apply f8 hb;apply f8 j;simp only[<- j2] at o;rw[<- f0] at o;apply f8 o
      first
      | (have hd:=R1 m (e5 guard AB a b) g i (e6 (fun _=>AB) f);simp only[m5,<- C7,e5,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=R1 m (e5 guard AC a b) g i (e6 (fun _=>AB) f);simp only[m5,<- C7,e5,↓reduceIte] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold j3 | unfold j4);simp only[z6,m5];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have u:a6 (e7 ws)=m:=by
       first
       | exact R7 hwf' z1 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- I0 AB (List.Perm.cons _ (List.Perm.cons a (A4 g i f)))];exact beq_eq.mp (by simpa[e5] using k))
       | exact R7 hwf' z1 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- I0 AB (List.Perm.cons _ (List.Perm.cons a (A4 g i f)))];exact beq_eq.mp (by simpa[e5] using k))
      rw[E7] at u;rw[beq_eq.mpr u] at z2;cases z2
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have u:a6 (e7 ws)=m:=by
       first
       | exact R7 hwf' z1 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- I0 AB (List.Perm.cons _ (List.Perm.cons b (A4 g i f)))];exact beq_eq.mp (by simpa[e5] using k))
       | exact R7 hwf' z1 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- I0 AB (List.Perm.cons _ (List.Perm.cons b (A4 g i f)))];exact beq_eq.mp (by simpa[e5] using k))
      rw[E7] at u;rw[beq_eq.mpr u] at z2;cases z2)
 . rw[V0];unfold Bl;refine G7 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f _ h;unfold j8 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c9] at h
    first
    | (cases e:i2 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (cases e:i2 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f8 j;rw[f0,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j2] at hb;apply f8 hb;simp only[<- j2] at o;rw[<- f0] at o;apply f8 o
      first
      | (have hd:=R9 m (e5 guard AB a b) g i (d7 f);simp only[g5,<- C7,e5,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=R9 m (e5 guard AC a b) g i (d7 f);simp only[g5,<- C7,e5,↓reduceIte] at hd;rw[<- hd] at p)
      apply f8 p;apply f8 hf;(first | unfold j3 | unfold j4);simp only[t6,g5];exact hn
    . right;rw[f0,af];left;obtain ⟨zc,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(C5 (e5 guard AB a b) a g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(C5 (e5 guard AC a b) a g i f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zc;apply f8 hf;(first | unfold j3 | unfold j4);simp only[t6,g5];exact hn
    . right;rw[f0,af];right;obtain ⟨zb,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(C5 (e5 guard AB a b) b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(C5 (e5 guard AC a b) b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply f8 k;apply f8 zb;apply f8 hf;(first | unfold j3 | unfold j4);simp only[t6,g5];exact hn)
lemma aY (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z0:(ws.map E.tt).Nodup) (hsz:succ sz < d) :
  (k6 i o e AC d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC ->
   N1 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (d7 (e7 ws))=AC:=by
 have v:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AC:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have x:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   e7 ws=j.reverse++a::(k.reverse++b::g) ->
   (j8 i o e AC d sz ls pz ws a b a.s1 b.s1 (lor (b9 j) (b9 k)) j k g m).any (fun s=>l s.ls s.pz s.ws)=AC ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   D3 i o e d sz pz l ws m a b j k g=AC:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j2] at h
   first
   | (cases f:i2 ls a.tt b.tt (land a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (cases f:i2 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n1 i (lor a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨f,?_⟩;simp only[D3,ae,↓reduceIte];rw[j1];apply f8 n;rw[j1,j1,j1,j1,f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j2] at hb;apply f8 hb;apply f8 hf;rw[j1,j1]
     (first | unfold j3 | unfold j4);simp only[t6,g5];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j2] at hb;apply f8 hb;rw[j1];apply f8 z;apply f8 hf;rw[j1,j1]
     (first | unfold j3 | unfold j4);simp only[t6,g5];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j2] at hb;apply f8 hb;rw[j1];apply f8 y;apply f8 hf;rw[j1,j1]
     (first | unfold j3 | unfold j4);simp only[t6,g5];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[j1];apply f8 r;apply f8 hf;rw[j1,j1]
     (first | unfold j3 | unfold j4);simp only[t6,g5]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f8 z1 hn)
 unfold N1
 exact G7 i o e AC d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q (by simpa only[c9,j2] using h);exact ⟨hp,by simpa only[D3,j1,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q (by simpa only[c9,j2] using h);exact ⟨hp,by simpa only[D3,j1,↓reduceIte] using hd⟩)
lemma aO {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:ac) (st0:g4)
  (f:(st0.ws.map E.tt).Nodup) (i:∀ w ∈ st0.ws,e0 M pairs lanes w)
  (o:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c0 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w5 target st0.ws||(p4 M (2^pairs.length - 1) (f9 lanes.length) (k+2) (nb,st0)).any
   (fun q=>l5 M target g (2^pairs.length - 1) (f9 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC ->
   l5 M target g (2^pairs.length - 1) (f9 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AC:=by
 have p:ble (h9 st0.ws) (succ (succ (k+2)))=AC:=by rw[y0];exact ble_eq.mpr t
 cases nb
 . unfold l5 p4;simp only[ae,↓reduceIte,aj,an,S3];unfold U6;simp only[h8,F7,U9,g6,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (a7 AB st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢
       cases n:beq (h9 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:h9 st0.ws<=succ (k+2):=by
          rw[y0] at n ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at n;cases n
          omega
         exact Ys M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws f y d
       . simp only[↓reduceIte];rw[beq_eq.mp n] at d;exact Gf M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
 . unfold l5 p4;simp only[↓reduceIte,ai,ao,S3];unfold V1;simp only[h8,F7,U9,V0,Ho,Gw,g6,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (h9 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AV,bs,af] at d ⊢;have s:h9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[y0] at s
       cases m:beq (h9 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[y0,beq_eq.mpr he] at m;cases m
         cases j:beq (succ (h9 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[y0,beq_eq.mpr he] at j;cases j
           have x:succ (h9 st0.ws) < succ (k+2):=by rw[y0];omega
           rcases d with hb | hu
           . left;exact aY M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws f x hb
           . right;rw[<- g6];exact Ae (f9 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[y0];omega) (ble_eq.mpr (by rw[y0];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte];have u:succ (h9 st0.ws)=succ (k+2):=beq_eq.mp j;rw[<- g6];apply aX (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ _ st0.ws f i o r u;rcases d with hb | hu
           . exact inl hb
           . exact inr (Ae (f9 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[y0];omega) (ble_eq.mpr (by rw[y0];omega)).symm st0.ws [] rfl hu)
       . simp only[↓reduceIte,af];have v:h9 st0.ws=succ (k+2):=beq_eq.mp m;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- g6];exact aW (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f i hb
         . right
           have z0:AB=ble (succ (h9 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (h9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- g6];exact Ae (f9 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz AB _ st0.ws i (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (a7 AB st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;exact Gf M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
lemma cB {M y:ℕ} {xf:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AC/\y.testBit pq.1=AC /\
            M.testBit pq.2=AC/\y.testBit pq.2=AB)
  (xl:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (xf p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (yd:(ws.map E.tt).Nodup) (y2:∀ w ∈ ws,e0 M n f w)
  (xv:r9 xf f (k+3) nb.toNat pz ws)
  (uc:n9 (f2 M) (g3 M) y nb.toNat ls zs (ws.map E.tt).toFinset)
  (v1:zs.length<=k+3) (vj:ws.map E.tt≠[y]) :
  ∃ (c:g4) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     a7 AB ws=2^n.length - 1/\nb'=AB /\
     c ∈ k6 M (2^n.length - 1) (f9 f.length) AB (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AC/\c ∈ k6 M (2^n.length - 1) (f9 f.length) AC (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AB/\c ∈ w8 M (2^n.length - 1) (f9 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,e0 M n f w) /\
    r9 xf f (k+2) nb'.toNat c.pz c.ws /\
    n9 (f2 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have ux:=o6 uc
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=R8 yd uc;exact absurd (by simp[hx]) vj
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f9 f.length
  have xt:∀ l < f.length,32<=c0 pz l :=
   (v4 f.length pz xv.1).mp (H2 xl yd y2 xv ux v1)
  have hle':zs'.length<=k+2:=by simp only[bg] at v1;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j0 (f2 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W E),
    (m.map E.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
    (m.map E.tt).toFinset=insert z g ->
    (chkT=AC->m.length=k+3)->(chkS=AC->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ w6 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold w6;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Ad hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=E5 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases uc with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ur,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩ |
            ⟨vg,⟨A,g,⟨a_tt,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p3 zx;rw[bv xp] at xh;have y1:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));have uq:b_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,ym,rfl⟩:=az.mp y1;obtain ⟨wb,yl,rfl⟩:=az.mp uq;have ut:wa≠wb:=fun he=>ur (congrArg E.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:E} {l0 l1 t:W E},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (f2 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W E,(m.map E.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
       (m.map E.tt).toFinset=insert z g->a7 d m=z0) ->
      ∃ c ∈ k6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,e0 M n f w) /\
        r9 xf f (k+2) nu_out c.pz c.ws /\
        n9 (f2 M) (g3 M) y nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 t um xg u2 hz' ub xd up;have q:=o6 xd;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xg];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BO
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BO (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xe:((a::b::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map E.tt:=fun hm=>(bf.mp xe).1 (ch _ hm);have yj:b.tt ∉ r.map E.tt:=(bf.mp (bf.mp xe).2).1;have xb:(r.map E.tt).Nodup:=(bf.mp (bf.mp xe).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xe).1 (by simp[he]);have uj:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e0 M n f a:=y2 a (ze.mem_iff.mpr (by simp));have xa:e0 M n f b:=y2 b (ze.mem_iff.mpr (by simp));have x4:∀ w ∈ r,e0 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uo:u7 M z ws=AC :=
      Hl z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have ul:i2 ls a.tt b.tt z=AC:=dW ls a.tt b.tt z ub
     have uv:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AB,h⟩
      . exact ⟨AC,h⟩
     obtain ⟨e,zw⟩:=uv;let yq:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yv:=if e then a.hi|||b.hi else a.hi&&&b.hi;let yc:=yq^^^yv;let yp:=yq&&&yc;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vb:=yc^^^yp;let znc:=o5 f.length^^^zc;let nw:E:=⟨z,yq,yv,yp,yc,vb,za,zb,zc,znc⟩
     have zr:e0 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw yq yv yc yp za zb zc nw ⊢
      . subst zw;exact dY zg xa
      . subst zw;exact eS zg xa
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yi:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have ye:=Yg (nw:=nw) e zg xa zw rfl hz' ze (Zp xv um) xt o zu;have zm:=ye.1;have zn:=ye.2.1
     have yk:∃ m zi,
       m=(match o,zu with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r) /\
       zi=(match o,zu with | false,AB=>zd | true,AB=>zd - a.c | false,AC=>zd - b.c | true,AC=>(zd - a.c) - b.c) /\
       (m.map E.tt).Nodup/\(∀ w ∈ m,e0 M n f w) /\
       (m.map E.tt).toFinset=insert z g/\m.length<=k+3:=by
      have x3:z ∉ r.map E.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (u2 ▸ by simp[he])
      have yy:z≠b.tt:=fun he=>xm (u2 ▸ by simp[he])
      cases x1:o<;>cases ys:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::r).map E.tt).Nodup:=bf.mpr ⟨x3,xb⟩
        have zp:((nw::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yy,x3],bf.mpr ⟨yj,xb⟩⟩
        have zp:((nw::b::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::a::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
        have zp:((nw::a::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::a::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,yy,x3],bf.mpr ⟨by simp[hab',xk],bf.mpr ⟨yj,xb⟩⟩⟩
        have zp:((nw::a::b::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=yk;have hstep_inv':r9 xf f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=H2 xl hnc u hstep_inv' (zh ▸ q) hle'
     have xr:zd&&&gd=gd:=by
      rw[v4 f.length zd zn];intro l hl;have yo:=(v4 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c0 zi l<=c0 zd l:=by
       rw[zq];have zt:=n7 zg;have xo:=n7 xa
       have us:∀ j < f.length,31<=c0 zd j:=by
        intro j hj;have hq:c0 zd j+c0 nw.c j=c0 pz j+c0 (a.c&&&b.c) j:=(ye.2.2 j hj).2;have:=xt j hj;have:=(n7 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m4 f.length zd b.c zn xo.1 (fun j hj=>by
          have:=us j hj;have:=(xo.2 j hj).1;omega)).2 l hl];omega
       . rw[(m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have u3:=m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)
         have ve:=m4 f.length (zd - a.c) b.c u3.1 xo.1 (fun j hj=>by
          rw[u3.2 j hj];have:=us j hj;have:=(zt.2 j hj).1;have:=(xo.2 j hj).1;omega)
         rw[ve.2 l hl,u3.2 l hl];omega
      omega
     have uf:a7 d m=z0:=up m hnc u zh
     have zz:lor (lor (lor 0 (a7 d l0)) (a7 d l1)) (a7 d t)=a7 d r:=by
      simp[r,A3,bk]
     have uu:⟨z,zi,m⟩ ∈ n8 M z0 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (lor (lor 0 (a7 d l0)) (a7 d l1)) r t e:=by
      unfold n8
      have hpor':i2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i4,h7,<- zw] using ul
      have hfr':(if e then n1 M z ws else m9 z ws)=AC:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Yl uo
       . exact Yv uo
      have va:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xl p hp).2.1 (by rw[h0,Nat.and_zero])
      have ua:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=bY va zg xa xv.1 xt (fun l hl=>(xv.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yh:beq (land zd gd) gd=AC:=beq_eq.mpr xr;simp only[hpor',ua,yh,ai,ae,↓reduceIte]
      have xj:lor (lor (lor (lor 0 (a7 d l0)) (a7 d l1)) (a7 d t)) (if d then yc else yp) =
        c9 d nw|||a7 d r:=by
       rw[zz,h7,bl];cases d<;>rfl
      have xz:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have vd:gd>>>5=o5 f.length:=Zq f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,yq,yv,yc,yp,vb,za,zb,zc,znc,vd]
      have uw:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yw:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yx:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yu:lor (lor (lor (lor 0 (a7 d l0)) (a7 d l1)) (a7 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        c9 d nw|||a7 d r:=by
       cases e<;>simpa[yq,yv,yc,yp,i4,h7,u9] using xj
      rw[xz,uw,yu,zz,yx,yw];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases ys:zu<;>simp only[x1,ys] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AC:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (c9 d nw|||a7 d r) z0=AC:=by simpa[beq_eq,n0] using uf
        have vc:(!(d&&beq ws.length (k+3))||(beq (lor (a7 d r) nw.s0) z0||beq (lor (a7 d r) nw.a0) z0))=AC:=by
         cases ug:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uz⟩:=ag.mp ug;have hlen0':=beq_eq.mp uz;exact aE hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,vc,BP,↓reduceIte]
        exact x2 nu_out g q AB (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd b.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 d nw|||a7 d r) (c9 d b)) z0=AC:=by
         rw[beq_eq,h7,<- uf,n0,n0];apply aw;intro i;simp only[au]
         cases (c9 d nw).testBit i<;>cases (a7 d r).testBit i<;>cases (c9 d b).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A0 z0 (a7 d r) nw.s0 nw.a0 b.s0 b.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Hd hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 d nw|||a7 d r) (c9 d a)) z0=AC:=by
         rw[beq_eq,h7,<- uf,n0,n0];apply aw;intro i;simp only[au]
         cases (c9 d nw).testBit i<;>cases (a7 d r).testBit i<;>cases (c9 d a).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A0 z0 (a7 d r) nw.s0 nw.a0 a.s0 a.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Hd hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub zd a.c) b.c) gd) gd=AC:=beq_eq.mpr zf;simp only[zo,xc,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yr:⟨z,zi,m⟩ ∈ k6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ k6 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Yx l0 [] 0 l1 t ⟨z,zi,m⟩;have vf:e8 (l0.reverse++[]) l1.reverse t=r:=by simp[e8,r]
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
    . have yb:a7 AB ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>exact Ah hp y2 ux
         | true=>simp at hnb0
       . exact E5 hp yd y2 ux v1 (beq_eq.mp xx)
      have zk:n9 (f2 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xx
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb E.tt,<- bR yd,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=cu wa.tt {wb.tt};simp at h2;omega
         have v2:(insert z g).card=zs'.length+1:=by
          rw[bv xp];omega
         exact Yo zl v2
      have xn:∀ (m:W E),(m.map E.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
        (m.map E.tt).toFinset=insert z g->a7 AB m=z0:=fun m _ u zh =>
       Ah hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xg | xg⟩:=Ig ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg hs hz xs zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg (by rw[hs,Finset.pair_comm]) (Id M wa.tt wb.tt ▸ hz) (by tauto) zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
    . have vh:nb=AC:=by
       cases nb with
       | false=>simp at xi
       | true=>rfl
      subst vh
      have ya:beq ws.length (k+4)=AB:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xi (by simp[hb])
      obtain ⟨l0,l1,t,xg | xg⟩:=Ig ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg hs hz xs zl (fun _ _ u zh=>H1 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg (by rw[hs,Finset.pair_comm]) (Id M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>H1 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vg
    | true =>
     have zk:n9 (f2 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have xq:=o6 zk;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p3 xq;rw[bv xp] at xh;have y1:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uh,rfl⟩:=az.mp y1;have z2:=bi.mp hz;have xu:z=M^^^a.tt:=bj.mp z2.1
     have ui:ws.length<=k+3:=by
      rw[<- cb E.tt,<- bR yd,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uo:u7 M z ws=AC :=
      Hl z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have uk:D9 ls a.tt z=AC:=cW ls a.tt z (by
      rcases xy with h0 | hm | uy
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr uy))
     obtain ⟨l0,t,xg⟩:=BG uh;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xg];exact BO
     have yn:((a::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map E.tt:=(bf.mp yn).1;have xb:(r.map E.tt).Nodup:=(bf.mp yn).2;have uj:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e0 M n f a:=y2 a uh;have x4:∀ w ∈ r,e0 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));let nw:E:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e0 M n f nw:=by
      subst xu;exact dZ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xl p h).1) zg
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yi:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yi,<- hs]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have un:v≠a.tt:=fun h=>xk (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact ⟨hr,un⟩
      . rintro ⟨hv,un⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have ye:=Ym (nw:=nw) (fun p h=>(xl p h).1) zg xu rfl hz ze xv xt o;have zm:=ye.1;have zn:=ye.2.1;have x3:z ∉ r.map E.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map E.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨x3,xb⟩
      . exact bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
     have u:∀ w ∈ m,e0 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw
     have zh:(m.map E.tt).toFinset=insert z g:=by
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
      rw[<- cb E.tt,<- bR z1,zh,bv xp];omega
     have zf:zi&&&gd=gd:=H2 xl z1 u zm (zh ▸ xq) hle'
     have xr:(pz - a.c)&&&gd=gd:=by
      rw[v4 f.length (pz - a.c) zn];intro l hl;have yo:=(v4 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yo
      . exact yo
      . have zt:=n7 zg
        have u3:=m4 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(ye.2.2 j hj).2];have:=xt j hj;have:=(zt.2 j hj).1;omega)
        rw[u3.2 l hl] at yo;omega
     have yg:a7 AB m=z0:=Ah hp u (zh ▸ xq)
     have zz:lor (lor 0 (a7 AB l0)) (a7 AB t)=a7 AB r:=by
      simp[r,A3]
     have vi:⟨z,zi,m⟩ ∈ I2 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (a7 AB l0)) r t:=by
      unfold I2;have hpor':D9 ls a.tt (xor M a.tt)=AC:=by simpa[u9,<- xu] using uk
      have hpz0':beq (land (sub pz a.c) gd) gd=AC:=beq_eq.mpr xr;have hfr':u7 M (xor M a.tt) ws=AC:=by simpa[u9,<- xu] using uo
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xz:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp[nw,xu]
      have xj:lor (lor (lor 0 (a7 AB l0)) (a7 AB t)) a.a0 =
        c9 AB nw|||a7 AB r:=by
       rw[zz,h7,bl];rfl
      rw[xz,xj,show xor M a.tt=z from xu.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yg ⊢
      . left;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr ui;have zj:beq (c9 AB nw|||a7 AB r) z0=AC:=by simpa[beq_eq,n0] using yg
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 AB nw|||a7 AB r) a.s0) z0=AC:=by
         rw[beq_eq,h7,<- yg,n0,n0];apply aw;intro i;simp only[au]
         change ((c9 AB nw).testBit i||(a7 AB r).testBit i||(c9 AB a).testBit i) =
             ((c9 AB nw).testBit i||((c9 AB a).testBit i||(a7 AB r).testBit i))
         cases (c9 AB nw).testBit i<;>cases (a7 AB r).testBit i<;>cases (c9 AB a).testBit i<;>rfl
        simp only[zo,xc,zj,BP,↓reduceIte,BW];rfl
     have ue:⟨z,zi,m⟩ ∈ w8 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ w8 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aK l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vi
      rwa [<- xg] at u1
     have ud:beq ws.length (k+4)=AB:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AB,by simp[ud,ue,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Hb {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC /\
            M.testBit pq.2=AC/\target.testBit pq.2=AB)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,e0 M pairs lanes w) ->
   r9 avM_fn lanes k nb.toNat pz ws ->
   n9 (f2 M) (g3 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   l5 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=AC:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AJ (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=R8 e d
  cases nb<;>simp[l5,x6,Hz,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold l5 x6;simp only[ae,↓reduceIte];exact Ai e (o6 d) f
   . unfold l5 x6;simp only[↓reduceIte];exact Ai e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold l5 x6;simp only[ae,↓reduceIte];exact Gx e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold l5 x6;simp only[↓reduceIte];exact Gx e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p3 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c0 pz l :=
     (v4 lanes.length pz j.1).mp (H2 t e m j (o6 d) f)
    apply aO (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map E.tt=[target]
    . left;simp[Hz,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=cB hp t e m j d f hg;unfold p4;simp only[y0]
      by_cases r:(!nb||beq ws.length (k+4))=AC
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (a7 AB ws) (2^pairs.length - 1)=AC:=beq_eq.mpr s;simp only[u,↓reduceIte,AV,bs,bz];exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AV,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
def A6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*A6 tt rest
def A7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*A7 tt rest
lemma Zg (tt:ℕ) (d:W (ℕ×ℕ)) :
  M3 (A6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[A6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold A6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[BC]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*A6 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*A6 tt e)/64 =
       A6 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma Zh (tt:ℕ) (d:W (ℕ×ℕ)) :
  M3 (A7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[A7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold A7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p8];simp only[BC]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*A7 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*A7 tt e)/64 =
       A7 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma L9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (o:∀ w ∈ ws,e0 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c0 (f7 ws) l=i1 ws l/\i1 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,i1,U2],by simp[i1]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e0 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n7 k
  have j:=Ac d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c0 (w.c+f7 e) l=c0 w.c l+i1 e l /\
   c0 w.c l+i1 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i9:ℕ:=36
def b7:ℕ:=68719476735
def g7:ℕ:=2307936689
lemma cU:b7=2^i9 - 1:=by decide +kernel
lemma D2 (r:ℕ):b7.testBit r=decide (r < i9):=by
 rw[cU,ax]
def Ih:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def fH (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def B1:W (W ac):=Ih.map fH
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ff (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d6 (M k:ℕ):Prop:=¬ l4 (f2 M) (g3 M) (g7&&&M) k 1 (Ff M)
def I7 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:E):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t0 e w.tt)&&beq w.hi (s9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (A6 w.tt d)&&beq w.b (A7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def K0 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=t0 e w
 let hi:=s9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=A6 w d
 let b:=A7 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v8 xs d else v8 xs (x::d)
lemma U1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (h:I7 M e d w=AC):e0 M e d w:=by
 unfold I7 at h;simp only[ah,cj,beq_eq,i4,h7,u9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zg w.tt d
 . rw[hb];exact Zh w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def g9 (E:W (W ac)) (i:ℕ):ℕ:=y4 (E.map fun w=>w.getD i AB)
lemma bF (E:W (W ac)) (i r:ℕ) :
  (E.map fun w=>w.getD i AB).getD r AB=(E.getD r []).getD i AB:=by
 simp only[cx,CA];cases E[r]?<;>simp
lemma x5 (E:W (W ac)) (i r:ℕ) :
  (g9 E i).testBit r=(E.getD r []).getD i AB:=by
 rw[g9,Az,bF]
lemma Bk {E:W (W ac)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only[cx,cy h,Option.getD_some];exact cc h
lemma Bj {E:W (W ac)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp[BJ h]
lemma bH {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AB=w.getD i AB:=by
 simp only[step,cx];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma bG {w:W ac} {g:Gate} :
  (step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by
 simp[step]
lemma Hw (E:W (W ac)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only[cx,CA]
 by_cases h:r < E.length
 . simp[h]
 . simp[h]
lemma Bv {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g9 (E.map (fun w=>step w g)) i=g9 E i:=by
 apply aw;intro r;rw[x5,x5,Hw]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];rw[bH (by rw[hl _ (Bk h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Bj (cz h)]
lemma cD {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):g9 E i=0:=by
 apply aw;intro r;rw[x5,cp]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Bk h)];exact hi)
 . rw[Bj (cz h)];rfl
lemma dD {E:W (W ac)} (hN:E.length=i9) (i r:ℕ) (hr:i9<=r) :
  (g9 E i).testBit r=AB:=by
 rw[x5,Bj (by omega)];rfl
lemma If {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=AB):x&&&b7=x:=by
 apply aw;intro r;rw[ar,D2]
 by_cases h:r < i9<;>simp[h];exact hx r (cz h)
lemma Ij {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=AB):x|||b7=b7:=by
 apply aw;intro r;rw[au,D2]
 by_cases h:r < i9<;>simp[h];exact hx r (cz h)
def Bz (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma A8 {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i AB)) /\
   (i9<=r->z.testBit r=AB)) :
  g9 (E.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[x5,Hw]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];have:=bG (w:=E.getD r []) (g:=g);rw[hl _ (Bk h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Il:GateOp->ac
 | GateOp.not=>AC
 | _=>AB
def x8 (gs:W Gate):ℕ:=(gs.filter fun g=>Il g.op).length
lemma Ye (C:Circuit):x8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold x8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma cF {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i9) (av:ad ℕ) (d:∀ i,k7 b7 av (g9 E i))
  (g:Gate) (hg:Bz g) :
  ∃ z,(k7 b7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f2 b7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 b7 a)) /\
   g9 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=dD hN;have m:∀ r,i9<=r->b7.testBit r=AB:=fun r hr=>by rw[D2];simp;omega
 have hmk':∀ r,r < i9->b7.testBit r=AC:=fun r hr=>by rw[D2];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b7,inl (inr (inl rfl)),A8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),A8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b7,inl (inr (inl rfl)),A8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 E i,inl (d i),A8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],hi i r⟩
  . refine ⟨g9 E i,inl (d i),A8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],hi i r⟩
  . refine ⟨b7^^^g9 E i,?_,A8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b7^^^g9 E i=0
        . exact inl (inl f)
        . by_cases e:b7^^^g9 E i=b7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 E i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 E i&&&g9 E j,?_,A8 hl hN _ _ ?_⟩
    . by_cases f:g9 E i&&&g9 E j=0
      . exact inl (inl f)
      . by_cases e:g9 E i&&&g9 E j=b7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,If (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,If (hi i)];exact d i
            . by_cases he:g9 E i=g9 E j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g9 E i|||g9 E j,?_,A8 hl hN _ _ ?_⟩
    . by_cases f:g9 E i|||g9 E j=0
      . exact inl (inl f)
      . by_cases e:g9 E i|||g9 E j=b7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BZ];exact d j
          . rw[hi1,bl,Ij (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,ct];exact d i
            . rw[hj1,Ij (hi i)] at e;exact absurd rfl e
            . by_cases he:g9 E i=g9 E j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x5,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b7^^^g9 E i,?_,A8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b7^^^g9 E i=0
        . exact inl (inl f)
        . by_cases e:b7^^^g9 E i=b7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 E i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def M7 (gs:W Gate) (E:W (W ac)):W (W ac):=gs.foldl (fun E g=>E.map (fun w=>step w g)) E
lemma cM (gs:W Gate) :
  ∀ E,M7 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp[M7]
 | cons g gs ih=>intro E;show M7 gs (E.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma cN (gs:W Gate) (hg:∀ g ∈ gs,Bz g)
  (m:g7≠0) (l:g7≠b7) :
  ∀ (L:ℕ) (E:W (W ac)) (av:ad ℕ),(∀ w ∈ E,w.length=L)->E.length=i9 ->
   (∀ i,k7 b7 av (g9 E i))->∀ o,g9 (M7 gs E) o=g7 ->
   l4 (f2 b7) (g3 b7) g7 gs.length (x8 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN d o ho;obtain ⟨z,hz,f⟩:=cF hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(E.map (fun w=>step w g)).length=i9:=by simp[hN]
  have e:x8 gs<=x8 (g::gs):=by
   unfold x8;rw[BM];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k7 b7 av (g9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Bv hl g hi];exact d i
    exact inl (E6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k7 b7 (insert z av) (g9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bv hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k7 b7 (insert z av) (g9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bv hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    have hnc_succ:x8 (g::gs)=x8 gs+1:=by
     unfold x8;rw[BM,ite_eq_left (by simp[Il,j])];simp
    have h:x8 (g::gs) - 1=x8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma eT:B1.length=i9:=by decide +kernel
lemma Ik:∀ w ∈ B1,w.length=12:=by decide +kernel
lemma K6:g7≠0/\g7≠b7/\g7&&&b7=g7:=by decide +kernel
lemma dH:(AI 12).all (fun i =>
 let x:=g9 B1 i
 beq x 0||beq x b7||(a3.map (fun u=>land u b7)).contains x)=AC:=by decide +kernel
lemma dG:y4 (Ih.map (fun p=>(2307936689:ℕ).testBit (6*p.1.val+p.2.val)))=g7:=by decide +kernel
def T7 (i j w:Nat):Nat:=R0 (CF 2 i) fun pi=>R0 (CF 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1U (i j w:Nat):T7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold T7;rw[Ce,Ce,V4,V4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zu (i j w k:Nat) :
  (T7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1U]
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
 | (i,j)::xs,w=>T7 i j (n3 xs w)
def As:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (As xs)
lemma K3 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (As xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Zu i j _ k).trans (ih _)
lemma Zs (xs:W (Nat×Nat)):Function.Injective (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(As xs).surjective k;simpa only[K3] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zr (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[K3,ar]
lemma aB (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[K3,au]
lemma Zt (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[K3,ay]
lemma Zi (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[K3]
lemma Yp (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l4 (f2 m) (g3 m) g k nu s ->
  l4 (f2 (n3 xs m)) (g3 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:Function.Injective f:=Zs xs;have z0:f 0=0:=Zi xs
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
      . exact bh.mpr (inl (Zr xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (aB xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AU f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zt xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l8 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l4 (f2 M) (g3 M) (g7&&&M) k 1 (l8 M A)
def D7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D7 xs (am/2) else D7 xs (am/2)
def B (am:ℕ):W ℕ:=D7 a3 am
lemma Zl {M k:ℕ} (h:d6 M k):U M a3 k:=h
lemma Gy {M k:ℕ} (h:U M a3 k):d6 M k:=h
lemma cP {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l8 M A ⊆ l8 M A':=by
 intro x hx;simp only[l8,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Gh {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (H5 hb (cP h))
lemma Za {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC)
  (h':U M A' k):U M A k :=
 Gh (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma T6 (L:W ℕ):∀ (am a:ℕ),a ∈ D7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[D7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[D7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Yf (am:ℕ) {M k:ℕ} (h:d6 M k):U M (B am) k :=
 Gh (fun a ha=>T6 a3 am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l8 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (f2 M) (g3 M) (g7&&&M) 1 0 zs S
lemma Z6 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zy hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma aM (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AC)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l8,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def M9 (M:ℕ) (d:W ℕ) (l:W E):ac:=d.all (fun r=>(l.map E.tt).contains (land r M))
def m3 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W E :=
 let e:=u8 M d (AI i9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v8 raw []).map (K0 e f)
def A5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W E)
  (A:W ℕ):ac :=
 let g:=u8 M d (AI i9)
 beq (land M b7) M &&
 beq d (land g7 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f9 e.length) &&
 beq j (l7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g7 p.1) 0&&!beq (land g7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map E.tt).Nodup &&
 f.all (I7 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map E.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e4 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u8 M d (AI i9)
 beq (land M b7) M &&
 beq d (land g7 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f9 e.length) &&
 beq i (l7 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g7 p.1) 0&&!beq (land g7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k8 (M d f g:ℕ):ac :=
 let e:=u8 M d (AI i9)
 beq (land M b7) M &&
 beq d (land g7 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b3 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f9 d.length) &&
 beq f (l7 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g7 p.1) 0&&!beq (land g7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b5 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:k8 M d e i=AC)
  (hl:b3 M g h K f=AC) :
  e4 M d e i g h K f=AC:=by
 unfold e4;unfold k8 at hb;unfold b3 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma aH (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W E)
  (A:W ℕ) :
  A5 M d g j h i K f e A =
   (e4 M d g j h i K f &&
   decide (e.map E.tt).Nodup &&
   e.all (I7 M (u8 M d (AI i9)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Hs:∀ (xs d:W ℕ) (y:ℕ),y ∈ v8 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v8]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AC
  . have hx:x ∈ d:=bu.mp hc;rw[v8,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v8,ite_eq_right hc,ih,aN,aN];tauto
lemma aI:∀ (xs d:W ℕ),d.Nodup->(v8 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AC
  . rw[v8,ite_eq_left hc];exact ih d h
  . rw[v8,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma fF (d e:W (ℕ×ℕ)) (w:ℕ):(K0 d e w).tt=w:=rfl
lemma cK (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (K0 d e)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,fF]
lemma Ia (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m3 M d e A).map E.tt =
   v8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 cK _ _ _
lemma cE {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AB) (h1:beq y M=AB) :
  I7 M d e (K0 d e y)=AC:=by
 unfold I7 K0;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Hx {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:E}
  (hw:w ∈ m3 M d e A) :
  ∃ x ∈ A,w=K0 (u8 M d (AI i9)) e (land x M) /\
   beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m3,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Hs _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ar {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:e4 M d f j g i K e=AC) :
  A5 M d f j g i K e (m3 M d e A) A=AC:=by
 rw[aH,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ia];exact aI _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Hx hw;exact cE (by rw[i4,i4,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m3 M d e A).map E.tt).contains (land x M))=AC
   rw[Ia]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Hs _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Hx hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=cQ ha hl
lemma Zk {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AC) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Xw {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (H5 (T8 (Gd (o6 d)) f (le_refl 1)) hS)
lemma Hr {M d xc zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W E}
  {A zu:W ℕ}
  (zr:A5 M d xc zv m o K e z A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (x4:∀ l ∈ z.sublists.filter (fun l=>M9 M zu l&&z9 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (f2 M) (g3 M) d 1 0 zs (l.map E.tt).toFinset) :
  V M A K zu:=by
 unfold A5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i4,u9,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have y1:d≠0:=fun he=>by simp[he] at xg
 have xz:d≠M:=fun he=>by simp[he] at xf
 let i:=u8 M d (AI i9)
 have v:∀ pq ∈ i,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Au M d (AI i9)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xo⟩,xn⟩,xi⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g7&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xi,?_⟩
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];intro he;simp[he] at xn
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x3 xp xa;rw[<- k] at xa;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map E.tt).Nodup:=by
  have xh:(l.map E.tt).Sublist (z.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zk.sublist xh
 have j:∀ w ∈ l,e0 M i e w:=fun w hw =>
  U1 (zj w (ca.mp hw).1)
 have zq:(l.map E.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zl:=x3 xm;simp only[l8,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xv,xu⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zm⟩:=az.mp s;exact ⟨w,⟨xd,zm.symm ▸ xm⟩,zm⟩
 have hpor':n9 (f2 M) (g3 M) d 1 0 zs (l.map E.tt).toFinset:=zq ▸ xa;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p3 htr';rw[bR za,cb] at this;omega
 have xl:=S0 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=L9 j (by omega)
 have zb:=m4 e.length (l7 K e) (f7 l) xl.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have:=y _ s;rw[xl.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:r9 (fun M'=>l8 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have yg:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xl.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l8 (e.getD g (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xe⟩:=az.mp (ze w zn)
  have xw:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xe,bn,bo M _,yg.1]
  rw[xw]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xk:(o - f7 l)&&&m=m:=by
  rw[x1];exact H2 (avM_fn:=fun M'=>l8 M' A) z1 za j zz htr' t
 have yf:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=H1 v j htr';rw[hl,x7] at h1
    have zx:0 < i.length:=by
     have xr:∃ b < i9,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y1;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=AC
        . exact dg.mpr (zc b hb' z0)
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xs:∃ b < i9,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply xz;apply aw;intro b
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=AC
        . have xy:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xy,z0]
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xi,yd,yc⟩:=xr;obtain ⟨q,yb,ya,y2⟩:=xs
     have s:(p,q) ∈ i:=by
      simp only[i,Am,L8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xi,yd,yc⟩,q,⟨yb,ya,y2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have ye:z9 zv m o K l=AC:=by
  unfold z9;simp only[yf,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zt,xk⟩,?_⟩,?_⟩
  . rw[xb]
    cases xt:beq l.length (K+1)
    . simp only[aj];exact H1 v j htr'
    . simp only[ai];exact E5 v za j htr' t (beq_eq.mp xt)
  . split_ifs with h
    . rw[xb];exact Ad v za j htr' t h
    . rfl
 have zw:M9 M zu l=AC:=by
  simp only[M9,bt,i4,bu];intro r hr;have xq:=xp r hr;rw[<- zq] at xq;exact aF.mp xq
 have zp:l ∈ z.sublists.filter (fun l=>M9 M zu l&&z9 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,ye]⟩
 exact x4 l zp zs t hpor'
lemma Yr {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W E}
  {A:W ℕ}
  (zt:A5 M d ze zn o j K e f A=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:z9 zn o j K f=AC ->
   !l5 M d ze zn o K AC 0 (sub j (f7 f)) f=AC) :
  V M A K A:=by
 unfold A5 at zt
 simp only[ah,cj,beq_eq,ble_eq,i4,u9,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,x4⟩,x3⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xk:d≠0:=fun he=>by simp[he] at x4
 have xj:d≠M:=fun he=>by simp[he] at x3
 let s:=u8 M d (AI i9)
 have r:∀ pq ∈ s,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Au M d (AI i9)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xi⟩,xh⟩,xa⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g7&&&p.1:=by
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
 have m:∀ w ∈ f,e0 M s e w:=fun w hw=>U1 (zm w hw)
 have xc:(f.map E.tt).toFinset=S:=by
  rw[<- xd];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xt⟩,rfl⟩;exact xt
  . intro xg;have zo:=zz xg;simp only[l8,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xr,xq⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xr
    . exact absurd h1 xq
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xg⟩,zp⟩
 have hpor':n9 (f2 M) (g3 M) d 1 0 zs (f.map E.tt).toFinset:=xc ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p3 htr';rw[bR g,cb] at this;omega
 have xf:=S0 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=L9 m (by omega)
 have zc:=m4 e.length (l7 K e) (f7 f) xf.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have:=z0 _ y;rw[xf.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:r9 (fun M'=>l8 M' A) e K 1 (j - f7 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have ya:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xf.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l8 (e.getD k (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xs:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,ya.1]
  rw[xs]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xe:(j - f7 f)&&&o=o:=by
  rw[zj];exact H2 (avM_fn:=fun M'=>l8 M' A) v g m zi htr' z
 have y2:f.isEmpty=AB:=by
  cases hl:f
  . exfalso;have h1:=H1 r m htr';rw[hl,x7] at h1
    have zw:0 < s.length:=by
     have xn:∃ b < i9,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xk;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases za:M.testBit b=AC
        . exact dg.mpr (zd b hb' za)
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xo:∃ b < i9,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xj;apply aw;intro b
      by_cases hb':b < i9
      . by_cases za:M.testBit b=AC
        . have xu:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xu,za]
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xa,xz,xy⟩:=xn;obtain ⟨q,xx,xw,xv⟩:=xo
     have y:(p,q) ∈ s:=by
      simp only[s,Am,L8,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xa,xz,xy⟩,q,⟨xx,xw,xv⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have y1:z9 zn o j K f=AC:=by
  unfold z9;simp only[y2,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zu,xe⟩,?_⟩,?_⟩
  . rw[zr]
    cases xp:beq f.length (K+1)
    . simp only[aj];exact H1 r m htr'
    . simp only[ai];exact E5 r g m htr' z (beq_eq.mp xp)
  . split_ifs with h
    . rw[zr];exact Ad r g m htr' z h
    . rfl
 have h1:=Hb (avM_fn:=fun M'=>l8 M' A) xk xj r v K AC 0
  (j - f7 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv y1;change !l5 M d ze zn o K AC 0 (j - f7 f) f=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma C6 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e4 M d f j g h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f7 (m3 M d e A)),m3 M d e A⟩]:W g4).all
   (fun s=>!l5 M d f j g K AC s.ls s.pz s.ws)=AC) :
  V M A K A :=
 Yr (Ar k) hL (fun _=>by simpa using i)
lemma Yu {K m:ℕ}
  (d:a3.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=AC)
  (h:V b7 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (f2 b7) (g3 b7) g7 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b7=x/\x≠0/\x≠b7:=by
  have hp:=bt.mp d x (T6 a3 m x hx);simpa[ah,i4,and_assoc] using hp
 have ht:g7&&&b7=g7:=K6.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma d5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC) (h':U M A' k):U M A k:=Za h h'
lemma d4 (am:ℕ) {M k:ℕ} (h:d6 M k):U M (B am) k:=Yf am h
lemma c7 {M k:ℕ} (h:d6 M k):U M a3 k:=h
lemma d9 {M k:ℕ} (h:U M a3 k):d6 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AC) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=aM w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AC) (h:V M A K req'):V M A K d:=Zk e h
lemma w9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=Xw d h
lemma j7 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=Z6 h
lemma N {a b:ac} (h:(a&&b)=AC):a=AC:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AC):b=AC:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def V3 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ga {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ V3 M A<->x ∈ l8 M A:=by
 simp only[V3,l8,ca,az,bi,aF,
  ah,cj,i4]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,dg.mpr (fun h=>h0 (beq_eq.mp h)),dg.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land g7 M)) (land g7 M')&&(V3 M A).all (fun x=>(V3 M' A').contains (n3 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AC)
  (h:U M' A' k):U M A k:=by
 unfold X at d;simp only[ah,beq_eq,i4,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Yp xs M (g7&&&M) k 1 (l8 M A) hb;rw[hM,hT] at hb';apply h;apply H5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ga.mp (e x (Ga.mpr hx))
lemma Aq:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(D7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold D7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (T6 xs (m/2) x e),Aq xs (m/2) d.2⟩
  . exact Aq xs (m/2) d.2
def i0 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b7) M_sub&&!beq (land g7 M_sub) 0&&!beq (land g7 M_sub) M_sub&&ble K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma i5 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=AC)
  (z1:a3.Nodup)
  (d:i0 M_sub K_sub K (B m)=AC)
  (hL:U M_sub (B m) K_sub) :
  V b7 (B m) K (B m):=by
 unfold i0 at d;simp only[ah,cj,beq_eq,ble_eq,i4] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g7&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g7&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g7&&&b7=g7:=K6.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b7=x/\x≠0/\x≠b7:=by
  have hp:=bt.mp p x (T6 a3 m x hx);simpa[ah,i4,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l8,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k7 M_sub (l8 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Gb j z0 z zs 1 (B m).toFinset (l8 M_sub (B m)) y g;have q:(B m).Nodup:=Aq a3 m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (T8 z2 e (le_refl 1))
def H9 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W E->W ℕ->ℕ->ℕ->ℕ->W E->W g4
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g4) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g4) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j6 e l) (beq len K))
       (beq (a7 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g4) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g4)
       (AA (motive:=fun _=>W g4) []
        (H9 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g4) []
       (R0 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g4) []
         (R0 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g4) []
           (H9 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def x9 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W E):W g4:=H9 h e K g M d (I8 AC d) 0 f 0 []
lemma cC (l1 l2:W E):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma Z8 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W E} (g:∀ w ∈ ws,e0 M e f w) (r:ℕ) (hr:e.length<=r) :
  (a7 d ws).testBit r=AB:=by
 rw[m2];simp only[AX];intro w hw;have h1:=Ic (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AC);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AC);rw[h1];decide
lemma Gg {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W E} (g:∀ w ∈ ws,e0 M d f w) (h:a7 AB ws=2^d.length - 1) :
  a7 AC ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m2,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m2,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Z8 g r i,ax];simp[hr]
lemma Fy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e0 M d e w) (g:∀ w ∈ ws,e0 M d e w)
  (f:a7 AC (l1++l2)=2^d.length - 1) :
  lor (a7 AC l1) (a7 AC ws)=2^d.length - 1:=by
 apply aw;intro r;change ((a7 AC l1)|||(a7 AC ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,A3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m2,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a7 AC ws).testBit r=AC:=by
      rw[m2,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,CD]
 . have j:d.length<=r:=by omega
   rw[Z8 h r j,Z8 g r j,ax];simp[hr]
lemma Ze {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W E} (m:∀ w ∈ p,e0 M l d w) (o:∀ w ∈ q,e0 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l7 K d - f7 (p++q))&&&f9 d.length=f9 d.length) :
  (l7 K d - f7 p)&&&f9 d.length=f9 d.length:=by
 have u:=S0 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e0 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=L9 n (by omega);have j:=L9 m (by simp at t;omega)
 have i:=m4 d.length (l7 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m4 d.length (l7 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v4 d.length _ i.1] at hg;rw[v4 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i1 p f<=i1 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i1]
  | cons w ws ih=>simp only[ci,i1];exact Nat.add_le_add_left ih _
 omega
lemma Fz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W E),
   l2.Sublist ws ->
   ((d.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e0 M e lanes w) ->
   M9 M zb (d.reverse++l2)=AC ->
   z9 (2^e.length - 1) (f9 lanes.length) (l7 K lanes) K (d.reverse++l2)=AC ->
   (⟨0,l7 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:g4) ∈
    H9 (2^e.length - 1) (f9 lanes.length) K zb M ws (I8 AC ws)
     d.length (l7 K lanes - f7 d.reverse) (a7 AC d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[AN] at o q ⊢;unfold z9 at q;simp only[ah,cj,ble_eq,beq_eq,i4] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AC:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:a7 AC d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gg o hnc
  unfold H9
  have zi:(!d.isEmpty&&beq (a7 AC d.reverse) (2^e.length - 1))=AC:=by
   simp[z2,zq]
  have zh:AA
    (AA AC (j6 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (a7 AB d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AC:=by
   cases h1:d.length.beq (K+1)
   . simp only[h8]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l7 K lanes - f7 d.reverse,d.reverse⟩:g4) ∈
   AA (motive:=fun _=>W g4) [] [⟨0,l7 K lanes - f7 d.reverse,d.reverse⟩]
    (AA
     (AA AC (j6 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (a7 AB d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e0 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e0 M e lanes w:=o w (BK _ (List.mem_cons_self));have j:∀ x ∈ ws,e0 M e lanes x:=fun x hx=>o x (BK _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e0 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BK _ (t.subset hl))
  have i:=q;unfold z9 at i;simp only[ah,cj,ble_eq,beq_eq,i4] at i
  have l:a7 AC (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gg zm hnc
  rw[cA AC (w::ws)];unfold H9;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[BF,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[BF,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map E.tt hsub').subset za)
   have k:lor (a7 AC d.reverse) (a7 AC ws)=2^e.length - 1 :=
    Fy hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map E.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map E.tt)
   have hwf':∀ x ∈ d.reverse++ws,e0 M e lanes x:=fun x hx=>by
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
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,cC];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l7 K lanes - f7 d.reverse) w.c =
     l7 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e0 M e lanes x:=fun x hx=>by
    rw[be,bp,BW] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e0 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l7 K lanes - f7 (w::d).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply Ze zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (a7 AC d.reverse) w.s1=a7 AC (w::d).reverse:=by
    rw[be,A3];change (a7 AC d.reverse)|||w.s1=(a7 AC d.reverse)|||(w.s1|||0);simp
   have k:lor (a7 AC (w::d).reverse) (a7 AC ws)=2^e.length - 1:=by
    apply Fy hsub' m j;rw[n];exact l
   simp only[s,h8,↓reduceIte,Ce,zf,i4,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map E.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e0 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma aC {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W E}
  {A zr:W ℕ}
  (zc:A5 M e z1 zf k g K d m A=AC)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(x9 zf k g K zr M m).all
   (fun s=>!l5 M e z1 zf k K AC s.ls s.pz s.ws)=AC) :
  V M A K zr:=by
 have zz:=zc;unfold A5 at zc
 simp only[ah,cj,beq_eq,ble_eq,i4,u9,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,x4⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xc:e≠0:=fun he=>by simp[he] at zx
 have xb:e≠M:=fun he=>by simp[he] at zw
 let z0:=u8 M e (AI i9)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
   M.testBit pq.2=AC/\e.testBit pq.2=AB:=Au M e (AI i9)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l4 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l8 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,x3⟩,x2⟩,xd⟩,_⟩:=v p hp
  have q:e&&&p.1=g7&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xd,?_⟩
  . rw[q];intro he;simp[he] at x3
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e0 M z0 d w:=fun w hw=>U1 (zd w hw);apply Hr zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:g4) ∈ x9 zf k g K zr M m:=by
  unfold x9;rw[zi,r,t]
  have h1:=Fz x4 i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,a7] using h1
 have zg:∀ w ∈ l,e0 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map E.tt).Nodup:=n.sublist (j.map E.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p3 htr';rw[bR zj,cb] at this;omega
 have x1:=S0 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=L9 zg (by omega)
 have y:=m4 d.length (l7 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:r9 (fun M'=>l8 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have xe:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l8 (d.getD h (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xa:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xe.1]
  rw[xa]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Hb (avM_fn:=fun M'=>l8 M' A) xc xb zn o K AC 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !l5 M e z1 zf k K AC 0 (g - f7 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:e4 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(x9 j f h K k M (m3 M d e A)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  V M A K k :=
 aC (Ar l) hL i
lemma e9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e4 M d g j f h K e=AC)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(x9 j f h K [] M (m3 M d e A)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  U M A K :=
 Z6 (b6 k hL i)
lemma C9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:e4 M d g j f h K e=AC)
  (hL:∀ p ∈ e,d6 p.1 (p.2 - 1))
  (i:(x9 j f h K [] M (m3 M d e a3)).all
   (fun s=>!l5 M d g j f K AC s.ls s.pz s.ws)=AC) :
  d6 M K :=
 Gy (e9 k (fun p hp=>Zl (hL p hp)) i)
abbrev B2 (cell target ngoal m60 guard k:ℕ) (s:g4):ac :=
 !l5 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev V2 (cell target ngoal m60 guard k:ℕ) (q:ac×g4):ac :=
 !l5 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (x9 M60 GD BI K req M (m3 M T L A)).all (B2 M T NG M60 GD K)
lemma bQ {K u t:ℕ} {masks:W ℕ}
  (z1:e4 b7 g7 t u 0 0 K []=AC)
  (v:a3.all (fun x=>(land x b7==x)&&(x != 0)&&(x != b7))=AC)
  (z0:(x9 u 0 0 K [] b7 (m3 b7 g7 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=AC)
  (every:∀ m ∈ masks,V b7 (B m) K (B m)) :
  d6 b7 K:=by
 have d:=Ar (A:=a3) z1;have z:=d;unfold A5 at d
 simp only[ah,cj,beq_eq,ble_eq,i4,u9,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u8 b7 g7 (AI i9)
 have k:∀ w ∈ m3 b7 g7 [] a3,e0 b7 r [] w :=
  fun w hw=>U1 (g w hw)
 apply Gy;apply Z6;apply Hr z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m3 b7 g7 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:g4) ∈
   x9 u 0 0 K [] b7 (m3 b7 g7 [] a3):=by
  unfold x9
  have h1:=Fz (lanes:=[]) z2 (fun _ h=>by cases h)
   (m3 b7 g7 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f9,l7] using y)
  rw[q];simpa[f7,a7,f9,l7] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Yu v (every m hm) zs hz hp
abbrev dh:=[(9320640,8)]
abbrev di:=[(738377772,8)]
abbrev dj:=[(10385895,10)]
abbrev dk:=[(9850917,8)]
abbrev dl:=[(732871360,10),(664697280,10)]
abbrev dm:=[(238551936,7),(15267267456,6)]
abbrev dn:=[(732871360,10)]
abbrev dp:=[(10385895,10),(664537575,10)]
abbrev dq:=[(754977645,9)]
abbrev dr:=[(664537536,9)]
abbrev ds:=[(687865897,5),(151589,5)]
abbrev dt:=[(10385856,9)]
abbrev du:=B 4091
abbrev dv:=B 4079
abbrev dw:=B 4031
abbrev dx:=B 4093
abbrev dy:=B 4087
abbrev dz:=B 4094
abbrev ea:=B 2047
abbrev eb:=B 3967
abbrev ec:=B 3583
abbrev ed:=B 3839
abbrev ee:=B 3071
abbrev ef:=B 4030
abbrev eg:=B 4063
abbrev eh:=B 4027
abbrev ei:=B 3838
abbrev ej:=B 3963
abbrev ek:=B 3579
abbrev el:=B 3835
abbrev em:=B 2043
abbrev en:=B 3067
abbrev eo:=B 3070
abbrev ep:=B 3063
abbrev er:=B 3959
abbrev es:=B 3567
abbrev et:=B 2039
abbrev eu:=B 3069
abbrev ev:=B 3055
abbrev ew:=B 4029
abbrev ex:=B 2046
abbrev ey:=B 4015
abbrev ez:=B 2031
abbrev fa:=B 3551
abbrev fb:=B 3951
abbrev fc:=B 3935
abbrev fd:=B 3039
abbrev fe:=B 4023
abbrev ff:=B 3823
abbrev fg:=B 3965
abbrev fh:=B 3837
abbrev fj:=B 3999
abbrev fk:=B 3966
abbrev fl:=B 3831
abbrev fm:=B 3575
abbrev fo:=B 2045
abbrev fp:=B 3807
abbrev fq:=B 2015
abbrev fr:=B 3581
abbrev fs:=B 3582
abbrev ft:=34905131040
abbrev fu:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fv:=2181570690
abbrev fw:=8726282760
abbrev fx:=1090785345
abbrev fy:=4363141380
abbrev fz:=16515072
abbrev ga:=1056964608
abbrev gb:=0x7fffffffffffffff
abbrev gc:=0x7ffffffffffffffffffffffff
abbrev gf:=0xffffffffffffffffffffffff
abbrev gg:=0x820820820820820820820820820820820820820820820820820820820
abbrev gh:=258048
abbrev gi:=67645734912
abbrev gj:=0xffffffffffffffffffffffffffffffffff
abbrev gk:=41876093415
abbrev gl:=17452565520
abbrev gm:=664697280
abbrev gn:=0x7ffffffffffffffffffffff
abbrev gp:=10385895
abbrev gq:=801045440
abbrev gr:=1005567739
abbrev gu:=41886316992
abbrev gv:=41886317031
abbrev gw:=0xfffffffffffffff
abbrev gx:=0x7ffffffff
abbrev gy:=766955565
abbrev gz:=800852975
abbrev ia:=755161965
abbrev ib:=0x20820820820820820820820820820820820820
abbrev ic:=51254590447
abbrev ie:=50164064302
abbrev ig:=0xffffffffffffffff
abbrev ii:=732695275
abbrev ij:=0xffffffffffffffffffffffffffffffffffff
abbrev ik:=64356331579
abbrev il:=0x3fffffffffffffffffffffffffffffffffffff
abbrev im:=14646775
abbrev io:=2307936689
abbrev ip:=771943342
abbrev iq:=1039650877
abbrev ir:=51266908160
abbrev it:=15270937472
abbrev iu:=0x21819a2592dd1db29c38c3cd0920140d315705511681e85f
abbrev iv:=59070443575
abbrev iw:=41886314535
abbrev ix:=16361779215
abbrev iy:=0x820820820
abbrev iz:=0x7fffffffffffff
abbrev ja:=66411540046
abbrev jb:=801045487
abbrev jc:=664697319
abbrev jd:=0xfffffffff
abbrev je:=0x20820820
abbrev jf:=0x820820820820
abbrev jg:=234939264
abbrev jh:=49073544045
abbrev ji:=0x820820
abbrev jj:=0x75944d4865085c74cb54958a1418df
abbrev jk:=732871360
abbrev jl:=0x20820820820
abbrev jm:=1039401021
abbrev jn:=664537575
abbrev jo:=14110773
abbrev jp:=630607909
abbrev jq:=0x20820
abbrev jr:=755159085
abbrev js:=738377772
abbrev jt:=494260253
abbrev ju:=238551936
abbrev jv:=221564928
abbrev jw:=0xffffffffffffff
abbrev jx:=46903767040
abbrev jy:=698613801
abbrev jz:=0xfffffffffffffffffffff
abbrev kc:=766771245
abbrev kd:=698781696
abbrev ke:=687865897
abbrev kf:=664537536
abbrev kg:=596379875
abbrev kh:=50176122880
abbrev kk:=11995754496
abbrev kl:=0x820820820820820820
abbrev km:=0x7585cc50e4cd49154f5902c61408de
abbrev kn:=0xfffff
abbrev ko:=783813504
abbrev kp:=218157056
abbrev kq:=10383399
abbrev kr:=0x38c3d181e8634d959c51855d49a5db0800c520624b
abbrev ks:=24696157655
abbrev kt:=15267323904
abbrev ku:=8785953
abbrev kv:=988286650
abbrev kx:=766774125
abbrev ky:=754977645
abbrev kz:=654473664
abbrev la:=640592448
abbrev lc:=638462016
abbrev ld:=630607872
abbrev lf:=630456357
abbrev lg:=520222687
abbrev lh:=255652800
abbrev li:=160452992
abbrev lj:=9853285
abbrev lk:=49073541165
abbrev ll:=41886314496
abbrev lm:=40812306432
abbrev ln:=39728588870
abbrev lp:=3222024192
abbrev lq:=23628087318
abbrev lr:=846179914
abbrev lu:=749912108
abbrev lv:=721423083
abbrev lw:=640420430
abbrev lx:=630458688
abbrev ly:=218157888
abbrev lz:=184595136
abbrev ma:=160432545
abbrev mb:=159387825
abbrev md:=151015713
abbrev me:=117469632
abbrev mf:=0x20820820820820
abbrev mg:=26235264
abbrev mh:=13844532
abbrev mi:=11980845
abbrev mj:=1835463
abbrev ml:=7518027783
abbrev mm:=6543138816
abbrev mo:=2147504545
abbrev mq:=749912064
abbrev mr:=48956090958
abbrev ms:=469876764
abbrev mt:=40802347430
abbrev mu:=39738300773
abbrev mv:=39729375302
abbrev mw:=32723435550
abbrev mx:=23628088726
abbrev my:=16357847040
abbrev mz:=9850917
abbrev nd:=9850880
abbrev nf:=0xffffffffffff
abbrev ng:=0x75a00c14e04d0910cf1102c85d48e0
abbrev nh:=0xa28965a27a25a259289e38e29238e39659659669a69a69a8a28a28a28
abbrev ni:=869010624
abbrev nj:=771940398
abbrev nl:=7635496960
abbrev nm:=749734656
abbrev nn:=738200364
abbrev np:=503441310
abbrev nq:=251720640
abbrev nr:=2298499489
abbrev ns:=2156941729
abbrev nt:=79059
abbrev nv:=63265308730
abbrev nx:=20401172499
abbrev ny:=16361779200
abbrev nz:=0x21819a25929d1db2dc38c3cd4110920140d311705515681e85f8a3
abbrev oa:=151589
abbrev ob:=749731884
abbrev oc:=698616425
abbrev od:=664694784
abbrev oe:=606502924
abbrev og:=573311562
abbrev oh:=486659933
abbrev oi:=469763868
abbrev oj:=436209306
abbrev ol:=234938368
abbrev oo:=160452641
abbrev oq:=159383713
abbrev os:=151015457
abbrev ot:=7516221895
abbrev ou:=6442475526
abbrev ov:=1056444350
abbrev ow:=0x74b1577e164934f0551db4c381e68638c09221850070a116
abbrev ox:=0x5005414824c35845c56866c760864970a74b38c3cd81e85f
abbrev oy:=9458097
abbrev oz:=9457697
abbrev pa:=62049460234
abbrev pb:=56913502214
abbrev pc:=5188678
abbrev pd:=48958971904
abbrev pe:=47882346510
abbrev pf:=40802344960
abbrev pg:=39738298405
abbrev ph:=39729375296
abbrev pk:=39729373190
abbrev pl:=38654853156
abbrev pm:=37590282240
abbrev pn:=24696157632
abbrev po:=23622411670
abbrev pp:=20719861779
abbrev pt:=16361717775
abbrev pu:=15270936576
abbrev pv:=14176800768
abbrev pw:=14062231566
abbrev px:=13086277632
abbrev py:=12988187136
abbrev ra:=11811205120
abbrev rb:=0x70d7536076816df45630a3843e21540080e02d225e8d5
abbrev rc:=0x2583da0d985d55c20c08d81151000778b48a1138977c5
abbrev rd:=0x19501779361431621b09d81939c0cb8473ca8c1444362
abbrev re:=879198220
abbrev rf:=86037
abbrev rg:=788724719
abbrev rh:=784001920
abbrev ri:=766958400
abbrev rj:=749734700
abbrev rk:=640592462
abbrev rl:=638462022
abbrev rm:=160453025
abbrev rn:=160452657
abbrev ro:=119275968
abbrev rp:=0x59c8600c224855a6d43ce7a300518b49d6173114d9
abbrev rq:=9584676
abbrev rr:=9458081
abbrev rt:=9320675
abbrev ru:=9320640
abbrev rv:=7518027776
abbrev rx:=2307936256
abbrev ry:=2306871345
abbrev rz:=2299547649
abbrev sc:=2282750336
abbrev sd:=2281717792
abbrev se:=2156941696
abbrev sf:=2156941361
abbrev sg:=2156941345
abbrev sh:=162279
abbrev si:=145635
abbrev sj:=1022361660
abbrev sk:=0x27967a279679e79e3a238e38e38e5966925963
abbrev sn:=91542
abbrev so:=53700198450
abbrev sp:=48922528332
abbrev sq:=46892318763
abbrev sr:=44722028585
abbrev ss:=42540468711
abbrev su:=38654708004
abbrev sv:=37590282275
abbrev sw:=26235297
abbrev sx:=24696156183
abbrev sy:=14159286
abbrev s2:=0x1442ca4505d675c8e2
abbrev s3:=9963942
abbrev s4:=954204216
abbrev s5:=766955520
abbrev s6:=637708814
abbrev s7:=620759360
abbrev s8:=604146252
abbrev ta:=494141469
abbrev tb:=486659904
abbrev tc:=477102108
abbrev td:=453097179
abbrev te:=238551040
abbrev tf:=221511693
abbrev tg:=167813760
abbrev th:=159383585
abbrev ti:=134234528
abbrev tj:=0xfffffffffffffffffffffffffffffffffff
abbrev tk:=0xc08e04d1510cf1100120940531570d5116
abbrev tm:=927814
abbrev tn:=7633661952
abbrev tp:=7518056455
abbrev tq:=187245
abbrev tr:=1022365500
abbrev ts:=9963904
abbrev tu:=9699365
abbrev tv:=95703
abbrev tw:=8788032
abbrev tx:=26234913
abbrev ty:=13634868
abbrev tz:=13631540
abbrev ua:=10385856
abbrev ub:=0x8e044214e2c85d475a4043413003c3
abbrev uc:=0x48658b2971054118a371d5085494c7
abbrev ud:=0x4864cb1d70453517e365d50854958a
abbrev ue:=0x2962d31922551d721475944d1418df
abbrev uf:=0x28911b70340f8a159505901809a15d
abbrev ug:=0x590188a140f11b70328959509a15d
abbrev uh:=0x1809a0590dd15b11c3d124b557863
abbrev ui:=878968844
abbrev uj:=869010675
abbrev uk:=783813550
abbrev ul:=755161920
abbrev um:=562298913
abbrev uo:=436315802
abbrev uq:=234939278
abbrev ur:=218104653
abbrev ut:=184550091
abbrev uu:=167772810
abbrev uv:=160432177
abbrev uw:=153957
abbrev ux:=67628687360
abbrev uy:=67628433470
abbrev uz:=57996435510
abbrev va:=55848206388
abbrev vb:=50175937408
abbrev vc:=48922525708
abbrev vd:=44711280681
abbrev ve:=42540628455
abbrev vf:=40802344998
abbrev vg:=40802191782
abbrev vh:=40359055397
abbrev vi:=40359055360
abbrev vj:=39728601445
abbrev vk:=38177341475
abbrev vl:=37590138880
abbrev vm:=37077647394
abbrev vn:=33814216735
abbrev vo:=29451202587
abbrev vp:=29127
abbrev vq:=24702186967
abbrev vr:=24702185495
abbrev vs:=23622410262
abbrev vt:=22900985877
abbrev vu:=16361718735
abbrev vv:=16357848000
abbrev vw:=16357847055
abbrev vx:=16110120960
abbrev vy:=15267266560
abbrev vz:=14180208640
abbrev wc:=14176801600
abbrev wd:=0x8618669659a18639a69a69a69a6
abbrev we:=0x820820820820820820820820820
abbrev wf:=9177315
abbrev wg:=0x3ffff
abbrev wh:=87381
abbrev wi:=83906880
abbrev wj:=7633662400
abbrev wk:=7633633280
abbrev wl:=7516221888
abbrev wm:=3221237952
abbrev wn:=12061614
abbrev wo:=1022607420
abbrev wp:=903086133
abbrev wq:=834928689
abbrev wr:=738377728
abbrev wt:=732871403
abbrev wu:=732692523
abbrev wv:=647498112
abbrev ww:=630458725
abbrev wx:=620908581
abbrev wy:=606240780
abbrev wz:=604372996
abbrev xd:=604143628
abbrev xe:=604127268
abbrev xf:=562434048
abbrev xg:=494260224
abbrev xh:=460175067
abbrev xi:=460173339
abbrev xj:=369206798
abbrev xk:=352408917
abbrev xl:=318768339
abbrev xm:=255651855
abbrev xn:=152064384
abbrev xo:=150999185
abbrev xp:=143671328
abbrev xq:=134234512
abbrev xr:=103588416
abbrev xt:=0x7ffffff
abbrev xu:=9701733
abbrev xv:=1835015
abbrev xw:=0x7ffffffffffffffffff
lemma i3:a3.all (fun x=>(Nat.land x b7==x)&&(x != 0)&&(x != b7))=AC:=by decide +kernel
lemma i6:a3.Nodup:=by decide +kernel
abbrev Xt:List (ℕ×ℕ):=[]
abbrev Wm:List (ℕ×ℕ):=[]
abbrev Wn:=[(te,5)]
abbrev Wo:=[(ms,8),(oi,8),(oj,8),(sn,7),(jg,7)]
abbrev Wp:=[(nv,11)]
abbrev Wq:=[(xl,7),(oj,8),(lz,7),(nt,7),(1690,5)]
abbrev Wr:=[(td,11)]
abbrev Ws:=[(vo,12)]
abbrev Wt:List (ℕ×ℕ):=[]
abbrev Wu:List (ℕ×ℕ):=[]
abbrev Wv:=[(oj,8),(sn,7),(1820,5),(1690,5),(oi,8),(335545620,5),(1430,5)]
abbrev Ww:=[(kh,11)]
abbrev Wx:=[(64356331520,12)]
abbrev Wy:=[(xv,5)]
abbrev Js:=[(mq,8)]
abbrev Jt:=[(mq,7),(ob,7)]
abbrev Wz:=[(jg,8)]
abbrev Xa:=di
abbrev Xb:=[(704817834,9)]
abbrev Xc:=[(nn,8)]
abbrev Xd:=[(nn,8)]
abbrev Xe:List (ℕ×ℕ):=[]
abbrev Xf:=[(tg,5),(jg,7),(uu,5),(nj,7)]
abbrev Kl:=dm
abbrev Km:=[(pu,8)]
abbrev Kn:=[(pu,8)]
abbrev Jo:=[(ju,8)]
abbrev Jp:=dm
abbrev Ko:List (ℕ×ℕ):=[]
abbrev Kq:List (ℕ×ℕ):=[]
abbrev Kp:List (ℕ×ℕ):=[]
abbrev Ku:=[(wi,5),(kp,5)]
abbrev Nt:=[(jy,7)]
abbrev It:=[(sv,9),(jx,10),(vk,9),(sq,9),(nv,10),(sr,8)]
abbrev Iu:=[(19327426578,5),(sv,9),(jx,10),(3271569408,5),(nx,7),(vk,9),(3222011907,5),(38168166435,7),(29444014107,9),(sq,9),(nv,10)]
abbrev Kr:=[(um,5),(ke,5)]
abbrev Ks:=[(ku,5),(tu,5)]
abbrev Kt:=[(oa,5),(ku,5),(20805,5),(tw,5),(uw,7),(mz,8),(nd,5)]
abbrev Kv:=[(s3,7)]
abbrev Kw:List (ℕ×ℕ):=[]
abbrev Kx:=[(oi,8),(ms,8),(tb,8)]
abbrev Ky:=[(jp,10)]
abbrev Kz:=[(lj,10)]
abbrev La:=[(gm,11)]
abbrev Lb:=[(sn,7),(nt,6),(rf,5)]
abbrev Lc:List (ℕ×ℕ):=[]
abbrev Ld:=[(tq,8),(62415,8)]
abbrev Le:=[(nt,6),(rf,5),(ms,8),(uo,7),(tv,9),(520222656,10)]
abbrev Lf:=[(gq,12)]
abbrev Lg:=[(rh,11)]
abbrev Lh:=[(me,6)]
abbrev Li:=[(rf,5),(83220,5)]
abbrev Lj:=[(uw,8)]
abbrev Lk:=[(41876093376,9)]
abbrev Ll:=dr
abbrev Lm:=[(tu,5),(ke,5),(lf,7),(jy,7)]
abbrev Ln:=[(sh,9)]
abbrev Lo:=[(sh,9)]
abbrev Lp:=[(lz,6),(me,6),(jg,6),(ly,6)]
abbrev Lq:=[(29120,5),(oa,5),(sh,8),(ou,5),(wl,7)]
abbrev Lr:=[(nd,5),(ld,7),(lf,7)]
abbrev Ls:=[(tf,7),(kd,7),(jp,9)]
abbrev Lt:=dk
abbrev Lu:=[(kq,9)]
abbrev Lv:=di
abbrev Lw:=dt
abbrev Lx:=dh
abbrev Ly:=[(wf,6),(xv,5),(vp,7)]
abbrev Jl:=dk
abbrev Jm:=[(rf,5),(oa,5),(rq,5),(mh,7)]
abbrev Lz:=[(lj,9)]
abbrev Ma:=[(rt,9)]
abbrev Mb:=dk
abbrev Mc:=[(mi,9)]
abbrev Md:=[(mi,9)]
abbrev Me:=di
abbrev Mh:List (ℕ×ℕ):=[]
abbrev Mi:=[(mz,6)]
abbrev Mf:=[(ob,6),(rq,5),(ke,5),(oa,5),(kc,8),(mi,7)]
abbrev Mg:=[(kp,5),(ke,5),(jv,7),(jy,7),(lu,9)]
abbrev Iq:=[(sh,8),(si,6),(kq,7),(oa,5),(ku,5),(tw,5),(29120,5),(nd,5)]
abbrev Ir:=[(sh,8),(xu,6),(mz,6),(10226151,8),(si,6),(158118,6),(mj,6),(kq,7)]
abbrev Mj:=[(nm,6),(ip,10),(rq,5),(xu,6),(jk,10),(jn,10),(gp,10),(gy,10),(ku,5),(kx,10)]
abbrev Mk:=[(nt,6),(nx,6),(vs,8),(tv,9),(pn,8)]
abbrev Ml:List (ℕ×ℕ):=[]
abbrev Mm:=[(mm,5),(lp,5)]
abbrev Mn:=[(4719762,5),(83220,5),(jo,9),(wh,7),(sn,8),(5768598,8),(ty,6)]
abbrev Mo:=[(rf,5),(83220,5),(wh,7)]
abbrev Mp:=[(40812308864,9)]
abbrev Mq:=ds
abbrev Mr:=dt
abbrev Ms:=dh
abbrev Mt:=dh
abbrev Mu:=[(lm,6),(nd,5),(ts,5),(40812153216,7)]
abbrev Mv:=dl
abbrev Mw:=dl
abbrev Mx:=[(kf,9),(ko,9)]
abbrev My:=[(kg,9),(13110450,7),(xl,7),(ni,7)]
abbrev Mz:=[(rh,10)]
abbrev Na:=dh
abbrev Nb:=dh
abbrev Nc:=dt
abbrev Nd:=[(kf,9),(9318400,5),(ld,7),(me,7)]
abbrev Nf:=[(kz,7),(tw,5),(29120,5),(nd,5),(od,7),(798912,5)]
abbrev Ng:=[(gm,10)]
abbrev Nh:=dn
abbrev Ni:=dn
abbrev Nj:=dr
abbrev Nk:=[(jr,9)]
abbrev Nl:=dq
abbrev Nm:=[(jr,9)]
abbrev Nn:=[(20805,5),(ky,8),(688033833,6),(wx,6)]
abbrev No:=[(gm,10)]
abbrev Np:=[(kz,8)]
abbrev Nq:=[(lx,7),(ro,6)]
abbrev Nr:=[(798912,5),(tw,5),(nd,5),(29120,5),(kz,7),(od,7)]
abbrev Ns:=[(ld,7)]
abbrev Nu:=[(od,8)]
abbrev Nv:=[(ld,6),(me,6),(ro,6),(lx,6),(wv,5)]
abbrev Jq:=[(nq,8),(ju,7)]
abbrev Jr:=[(ro,6),(ju,6),(jv,6),(nq,8)]
abbrev Nw:=[(od,7),(jg,6),(lx,6),(ju,6),(gm,9),(lh,9),(nq,8),(s5,8),(wv,5),(kz,7),(kd,6),(ri,9)]
abbrev Nx:=[(mh,6),(tz,5),(rf,5)]
abbrev Ny:=ds
abbrev Nz:=di
abbrev Oa:=di
abbrev Ob:=[(vf,8)]
abbrev Oc:=[(ou,5),(mm,5),(pf,5),(pl,5),(155686,5),(xe,5),(ol,5),(px,5)]
abbrev Od:=[(pl,5),(ou,5),(mm,5),(xe,5),(px,5)]
abbrev Oe:=[(mw,10)]
abbrev Of:=[(mw,10)]
abbrev Og:=[(kv,10)]
abbrev Oh:=dh
abbrev Oi:=[(nt,6),(uo,7)]
abbrev Oj:=[(rf,5)]
abbrev Ok:=[(426086425,8)]
abbrev Ol:=[(15179385,9)]
abbrev Om:=dh
abbrev On:List (ℕ×ℕ):=[]
abbrev Oo:=dn
abbrev Op:=[(jg,7)]
abbrev Oq:=[(11274987,8)]
abbrev Os:=[(ut,6),(oc,7),(715653120,5)]
abbrev Ot:=[(lv,8)]
abbrev Ou:=[(kg,8)]
abbrev Ov:=[(wf,6)]
abbrev Ow:=[(jy,7)]
abbrev Ox:=[(wu,8)]
abbrev Oy:=[(ut,6),(wf,6),(oc,7)]
abbrev Jn:=[(13581555,10)]
abbrev Jv:=[(kv,10)]
abbrev Jw:=[(ii,9),(nt,6),(s4,6)]
abbrev Oz:=[(lq,8)]
abbrev Pa:=[(lq,8)]
abbrev Pb:=[(jo,9)]
abbrev Pc:=[(vs,8)]
abbrev Pd:=[(jo,8),(uz,9),(nx,6),(vr,9),(so,6),(tz,5),(rf,5)]
abbrev Pe:=[(gp,10),(jo,9)]
abbrev Iz:=[(sy,8),(13581504,7),(6125015,9),(jo,8),(tz,5)]
abbrev Ja:=dj
abbrev Pf:=[(gp,10),(13581555,10)]
abbrev Jb:=[(tv,9)]
abbrev Jc:=dj
abbrev Jd:=[(sy,8),(mh,6),(ty,6),(6125015,9),(nt,6),(sn,7),(jo,8)]
abbrev Je:=dj
abbrev Pg:=[(jo,9),(gy,10)]
abbrev Ph:=[(jp,9),(ta,9)]
abbrev Pi:=[(gy,10),(jt,10)]
abbrev Pj:=[(jt,10),(gy,10)]
abbrev Iv:=[(jt,9),(wo,9),(s4,6),(xg,7),(rf,5),(jo,8)]
abbrev Iw:=[(gy,10)]
abbrev Pk:=[(gq,11),(po,9),(mx,9),(511182750,10),(jo,8),(31625170973,9),(903089525,9),(vn,11),(uy,11),(gr,11),(iv,11),(im,11),(iq,11),(nt,6),(ik,11),(pn,7),(xg,7),(28360310810,7),(22548665685,7),(vb,9),(tb,7),(pp,6),(15732540,7),(gu,9),(uo,7)]
abbrev Pl:=[(wk,5),(lm,8),(kk,8),(7518056448,8),(vl,5),(vy,5),(ra,5),(tn,7)]
abbrev Pm:=[(kd,7),(715655808,8),(ru,8),(596379840,8)]
abbrev Pn:=[(jx,11)]
abbrev Po:=[(lp,5),(mm,5),(pm,8),(kt,8),(vx,8),(tn,7)]
abbrev Pp:=[(kh,11)]
abbrev Pq:=[(vy,5),(vl,5),(my,9),(vx,8),(ra,5),(15032442880,5),(wk,5),(rv,5),(tn,7),(ll,9),(jx,10),(kh,10)]
abbrev Pr:=[(nn,8),(uw,8),(js,8)]
abbrev Ps:=[(gu,11)]
abbrev Pt:=[(gu,11)]
abbrev Pu:=[(lf,7),(oa,5),(mz,8),(um,5),(ku,5),(tu,5)]
abbrev Pv:=[(jp,10)]
abbrev Pw:=[(mu,11)]
abbrev Px:=[(lj,10)]
abbrev Py:=[(mu,11)]
abbrev Pz:=[(sj,9)]
abbrev Qa:=[(971243577,9)]
abbrev Qb:=[(kc,9)]
abbrev Qc:=[(ke,5),(jy,7),(sj,8)]
abbrev Qd:=[(vf,8)]
abbrev Qe:=[(pg,9)]
abbrev Qf:=dk
abbrev Qg:=[(pm,8)]
abbrev Qh:=[(pl,5),(kq,7),(lm,6),(oa,5),(tp,8),(nd,5)]
abbrev Qi:=[(798912,5),(tw,5),(nd,5),(ku,5),(oa,5),(lp,5),(ou,5),(pl,5),(tp,8),(gp,10),(gk,10),(29120,5),(si,6),(lm,6),(wm,5),(gu,10),(7518056903,10),(iw,10)]
abbrev Qj:=[(jp,9),(kd,6),(jy,7),(um,5),(jv,7),(jr,9)]
abbrev Qk:=[(jt,10),(gm,10),(mh,7),(ko,8),(lj,9),(ks,10),(mw,10),(mq,6),(ly,6)]
abbrev Ql:=[(kp,5),(tg,5),(te,5),(ju,8),(ly,7),(jv,7),(jg,8),(mq,8),(nm,7)]
abbrev Qm:=[(po,9),(ml,8),(nt,7)]
abbrev Qn:=[(si,8)]
abbrev Qo:=[(ot,9)]
abbrev Qp:=[(vp,8)]
abbrev Qq:=[(su,5),(vp,7),(si,7),(mt,8)]
abbrev Qr:=[(kx,10),(jn,10)]
abbrev Qs:=[(jn,10),(kx,10)]
abbrev Qt:=[(kf,9),(rj,9)]
abbrev Qu:=dq
abbrev Qv:=dr
abbrev Qw:=[(lv,9)]
abbrev Qx:=[(ko,9)]
abbrev Qy:=[(kg,9)]
abbrev Ix:=[(kx,10)]
abbrev Iy:=[(10226151,8),(ro,6),(mj,6),(xu,6),(ii,9),(wf,6),(ww,8),(uk,9),(ur,6),(nm,6),(ob,6),(kc,8)]
abbrev Qz:=[(ss,11),(452986587,9),(rt,9),(ll,9),(sx,9),(ie,10),(jx,10)]
abbrev Ra:=[(kt,8)]
abbrev Rb:=[(my,9)]
abbrev Rc:=[(kp,5),(jv,7),(lp,5),(nl,8),(my,8)]
abbrev Rd:=[(ny,10)]
abbrev Re:=[(ts,5),(rq,5),(9054336,5),(s3,7)]
abbrev Rf:=[(221564941,9)]
abbrev Rg:=[(xm,10)]
abbrev Rh:=[(kp,5),(px,5),(mm,5),(kk,6)]
abbrev Ri:=[(kk,6),(mm,5),(ou,5),(px,5),(nl,8),(kp,5),(tp,8),(vw,9)]
abbrev Rj:=[(jt,10),(ia,10),(vv,10),(gk,10),(jp,9),(1005326075,11)]
abbrev Rk:=[(s5,8),(nm,7),(jv,7),(lx,7),(ul,8)]
abbrev Rl:=[(jt,10),(ie,10),(ko,9),(7635468736,9),(rj,9),(kv,10),(ia,10),(ri,10),(kd,6)]
abbrev Rm:=[(gv,12)]
abbrev Rn:=[(gm,10),(ss,11),(mt,8),(gk,10),(lv,9),(486541149,9),(ks,10),(kv,10)]
abbrev Ro:=[(kx,10),(oh,10),(jo,9),(rt,8),(mx,9),(mt,9),(wt,11)]
abbrev Jj:=[(ot,8),(vj,7),(40812153254,8),(gu,9),(sv,9)]
abbrev Jk:=dj
abbrev Rp:=dp
abbrev Rq:=[(kg,9),(rt,9)]
abbrev Rr:=dp
abbrev Rs:=[(kf,9),(jp,9)]
abbrev Jh:=[(jn,10)]
abbrev Ji:=dj
abbrev Rt:=[(pt,10)]
abbrev Ru:=[(15267324800,9),(51254397935,11)]
abbrev Rv:=[(gk,10),(ip,10)]
abbrev Rw:=[(my,9),(lv,9)]
abbrev Rx:=[(ky,9),(gk,10)]
abbrev Ry:=[(vv,10),(gk,10)]
abbrev Rz:=[(vd,5),(pv,5)]
abbrev Jf:=[(sq,9)]
abbrev Jg:=[(rg,11)]
abbrev Is:=[(ia,9),(lk,9)]
abbrev Ju:=[(ia,10)]
abbrev Jx:=dq
abbrev Jy:=[(ur,6),(pv,5),(vd,5),(lk,8),(620759397,6),(vj,7),(wc,7),(ia,9)]
abbrev Ip:=[(mh,6),(lm,6),(23622321558,6),(so,6),(kk,6),(15267267456,6),(pp,6),(s5,8),(ww,8),(tv,8),(sy,8),(ot,8),(wj,8),(tr,9),(wo,9),(uk,9),(ii,9),(uz,9),(gv,11),(ss,11),(jc,11),(gy,10),(ic,12),(lg,11),(gq,11),(15974460,7),(ob,6),(jh,10),(46903590955,9),(s4,6),(vb,9),(kd,6),(pg,7),(nm,6),(42540625920,9),(vr,9),(158118,6),(nt,6)]
lemma b8:(((((((((((X (Y 0x5462520c03cc85e6d84cb1d70453517e365d5081ca4d60443507e265c4c7) te s7 ec dw)&&(X (Y 0x5515b0e108300910f7d48da0a078888e65375915f8c160770d75748b59161201e28c716122) vm te dz ec))&&((X (Y 0x3413054403823c34044d949d5d851a55b59c7a33534573123943d541618b) lp vm du dz)&&(X (Y 0x68e64d6cc60f7107516946536126d57167572201df25e1a12a22e36d82021c11802432842c5246) tg lp dv du)))&&((X (Y tk) uu tg dv dv)&&(X (Y 0x39b81909d21c5184438c12c45c03497c78088cb7ca4c684d85054c8558938148d77d67d279f) pf uu ed dv)))&&((X (Y 0x8e01425ce4482d475a8a310559140b29771d4cd4c748c48654f549) 53700198400 pf ea ed)&&(X (Y 0x1d12852e319d24b21704d10129f0190c709329088426279c84a81624e8420e031a3c825400c78019e6c66d284f549) su 53700198400 dx ea)))&&(((((X (Y 0x4d57db6610431c934f81a8dd79889c) lq tc ep ep)&&(X (Y 0x61231e30669339f51980720d08171642240a6d43e055a84824e0c26d575746344b) ms lq ev ep))&&((X (Y 0x1cd1d329029620e21418c19224f2552d12d7) oi ms ev ev)&&(X (Y 0x2141922552d72961d3) oi tc eu ep)))&&((X (Y 0x1c84d404234e7e065a) oj oi eu eu)&&(X (Y 0x6491db04334f7e14d560668870a74b) oj oj ev eu)))&&((X (Y 0x3d53e13c33943a038235335f34145746344531231e300416422404) jg ju ec ec)&&(X (Y 0x28911b70340f8a159505928671810040c89e59209a11c15d) sn jg ee ec))))&&(((((X (Y 0x68960364f72175538730141f45308611e1522a02d48d6) jg jg dv ec)&&(ev.all (fun a=>ee.contains a)))&&((ev.all (fun a=>dv.contains a))&&(X (Y 0x5116853a381d08b21758d70141f8991072935506c43e285c0ca25620e80252021a48c60049e4984860cf26155b) nv np fa ev)))&&((X (Y 0x51849a5594dd5db59c38c3cd3d14865085c754b4c958a5120800c10c581e85f863) kd jg dy dv)&&(X (Y 0x51769d20b11004d00c0cf09114e823) tf kd dy dy)))&&((X (Y 0x2d22951972531d421615811b01d0d905a09c00608914b1070c804a8de8a189f8a044c40f40d40e) 13110450 tf dx dy)&&(X (Y 0x18b1891887a37a17a00050030026536177557166d469269d61b31130f30e) xl 13110450 dx dx))))&&(((((X (Y ue) lz kd dx dy)&&(X (Y 0x2562d31922951d72140dc15901811b05d09a3d044d8628df) nt kd dx dy))&&((X (Y 0x28659240088c71e11824b5573c58516e30dd38280e6a028959588370f12141b3417cd65f) 1820 s7 ee dw)&&(X (Y 0x7e00421c865a4d434e7e30451cb65d4d73517de0401c66584d234c) 1690 1820 ee ee)))&&((eu.all (fun a=>dx.contains a))&&(eu.all (fun a=>ee.contains a))))&&((X (Y 0x7868087c78cb84988a) vo xh fd eu)&&(X (Y 0x2e220425c1961d01600da01404e85d7977d161564f4cc) 335545620 1820 dx ee))))&&((((((((X (Y 0x7132924151178941d835b05d7da30900b7888907cd78c38f09180e8847c1780803805842823) 1430 xf ee dy)&&(X (Y 0x44d8d014c2d15ce74f8df11e2a35a07217590d825d55a1531160121970140d52c12842c01c51c224318720b) kh np fp eu))&&((X (Y kr) 64356331520 ux fj fp)&&(X (Y 0x3d53e13c33c93943a038238835335f34134745746344544b31231e30030641642240440a) ol te ec ec)))&&((X (Y 0x2c775914144d8df5d32c675814044c8de5d22ca75c1444508e25d6) wr ol ec ec)&&(X (Y 0x88f7898038d57db28c2002d21d810e15405a8a341128b10541735d5904dc4cd) 19327426578 wr eg ec)))&&((X (Y jj) mq jg dv dv)&&(X (Y 0x7526956176536d47162c62091400838de82144c38f) ob tf dv dy)))&&(((((X (Y 0x18901b60348f3217950594cd4df78c49e09a50e52011c5905a215d5d15e3) xv ol dw ec)&&(ef.all (fun a=>dw.contains a)))&&((X (Y 0x39438809a3d254624c85e0d86c02553c941758b2918a311d7053564ca1d07e205c644059) mq mj es ef)&&(dv.all (fun a=>a==fw||es.contains a))))&&(([fw].all (fun r=>(fw::[]).contains r))&&(X (Y 0x21819a2592dd1db29c18c20e1cd2d124f2902062470920140d315705511681e85f) kg lu dx dv)))&&((X (Y 0x7c78cb84988a80878635945d3db41c39a318) sv kg eg dx)&&(X (Y 0x16208a0dc0160502e025a1941ce85d7977d161564f4cc) 83220 1430 dz ee))))&&(((((X (Y 0x2463d26c054c0de85824b5578453d16e30dd3946826a03d541670472235364165f) jg mj es ef)&&(X (Y 0x11988d71340758129f09c81069638a5042220d884c6d23c654025e55b24f0d584915d8d11578cb) ml ms ei ev))&&((X (Y 0x38008620c69251881e3413476533c20c824e6d455a8606d540440a71644544b757) kt ml ek ei)&&(X (Y 0x2c715f0630e11220a001e5d375944d) js kt ek ek)))&&((X (Y 0x39b35945a3dd41c3184433413c23854043002092c85155d48218e0) js js ei ek)&&(X (Y 0x5d875a4592dd15b8dc54c14e3cd2510cf8504865c854748b00978a5121530958161401420c17c481e8e085f) 704817834 nj fb ei)))&&((X (Y 0x1809a0590dd15b11c18c20e1cd2512cf290557863) nn js ff ei)&&(X (Y 0x1982da1d925d21b29c00c14e04d0d108f1100060c804708b14910a5d45571420c58e0863) nn js ez ei))))&&(((((X (Y 0x30e6146536926d57167577a0002188) mm lp du du)&&(X (Y 0x6d86da6d971b24c18e20d2d128f1d02862482872890d20140931571150561000c210110385e86085f8a1) nj ni dv dv))&&((dv.all (fun a=>a==ft||ez.contains a))&&([fv,fy,fw,ft].all (fun r=>(ft::[fv,fy,fw]).contains r))))&&((dv.all (fun a=>a==fy||ff.contains a))&&([fv,fy,fw].all (fun r=>(fy::[fv,fw]).contains r))))&&((dv.all (fun a=>a==fv||fb.contains a))&&([fv,fw].all (fun r=>(fv::[fw]).contains r))))))&&((((((((X (Y 0x39809981d51b21c3cc50e0cd85154f25054650800778b48954a8528141538d78d57960c07c57c37c485e8a3) pt ip ed dv)&&(X (Y 0x5d48c814e2e075a44278600c8490cf88a1107c704d) jk pt ea ed))&&((X (Y 0x7466526806cc71e8cb7d78058518a371d8881d488224e2a071a8493558434210568847c77c1) jx jk eg ea)&&(X (Y 0x3803c134240330444520624724828980c84d7ce88f7908d18527938948157d68d789881979a7db85c8dd) wm 83220 du dz)))&&((X (Y 0x78d8907cc8d180e84f49959c4d85dd51a55b0131160521570940d51812841c02c5202243) 3271569408 wm eg du)&&(X (Y 0x32178f18900349561b3607ce1c80424d465a42389128b10559771d7e23501ca0444d665c) 20719861760 wr dw ec)))&&((X (Y 0x6524de7d81c634c04069351f81920738d08151682269c20a3900846946a06d56e1757763) rv 20719861760 eb dw)&&(X (Y 0x35335985e3d25586cc0c02468606d43da54e0c22488625566dc3d00c424a3d53db45745d) ra rv eb eb)))&&(((((X (Y 0x3cd40f4508148537928958d67d789f8e109a0d901811b15c05d1011432472892ca) nx kd eg dy)&&(X (Y 0x7868498cb88a8087c7) vk kg eg dx))&&((X (Y 0x7817c58c08028438844994dd5d851a55b59c8df7a35d349730d31118718b) 3222011907 vm eg dz)&&(X (Y 0x8d57db80378988f15405a00810e75360770d48b59128c) 38168166435 ju eg ec)))&&((X (Y 0x21819a2592dd1db29c50c48e54d5d14cf5900800c181e85f) ju lz a3 a3)&&(X (Y 0x8557d465a4e00421c834e8d7792896) 15267267456 ju a3 a3)))&&((fr.all (fun a=>ec.contains a))&&(X (Y 0x81551b0a168320938f7d44da0606421c834e8d35d915f7412c744d79749d02360518b31189259811e70028640c11689c) pu tc fa ep))))&&(((((X (Y 0x4c15c55005424835844d95dd55849a51b59c81e86038c3ce206248) pu ml fm ei)&&(X (Y 0x9a5522463cc85e0d86c015d11c059) ju mj es ef))&&((ec.all (fun a=>a==ga||es.contains a))&&([4032,fz,ga,gi].all (fun r=>(ga::[4032,fz,gi]).contains r))))&&((ec.all (fun a=>a==fz||fm.contains a))&&([4032,fz,gi].all (fun r=>(fz::[4032,gi]).contains r))))&&((ec.all (fun a=>a==gi||fa.contains a))&&([4032,gi].all (fun r=>(gi::[4032]).contains r)))))&&(((((ec.all (fun a=>a==4032||fr.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))&&((X (Y 0x75561b66160368970f5d449a4e07425c858e2d31991df4815c728d8d779d18589119201819e10c89611c2a2) kf it dv ec)&&(X (Y 0x6d83cc2465520c085e) ko kf dv dv)))&&((X (Y 0x1db25919a2dd21c2983433c130244538440028818a4cf54d48e5d151058c4d57e17a07a2) lv ko dx dv)&&(X (Y 0x20720a81f82208108451351669969c38d390) ky lv dx dx)))&&((X (Y 0x48654958b5ca5084c78a371d105411) ta ky dy dx)&&(X (Y 0x7928558d78137d48966997868498cb7c780888a08181f38d) 29444014107 ta eg dy)))))&&((((((((X (Y 0x7868498cb88a7c88077928558d78968147d37e065a04234e) sq ky eg dx)&&(X (Y 0x4cd4905cc55150e58f7a28de86305901c1580dd09a11b0531560d211709401518a2c624b) nv jx eg eg))&&((X (Y rp) 27262976025 va a3 a3)&&(X (Y 0x4d05900c01882108f39b68320951582269009c38420a51615115d) pv 27262976025 a3 a3)))&&((X (Y 0x4548c85ce7602da1425d274644c2de8d81403557c94cf6611db0434574d664a3501e27dc044353) wv pv a3 a3)&&(X (Y 0x7166936527556d761461969840a3873464493cb30830d38c08108014381f81e8e1) kp ts dv dy)))&&((X (Y 0x5d849a4d955d51b59c14c00e04d0d108f1105465c84c750b48958a0d21540530970151161401420c58de8e0863) lf ly dy dv)&&(X (Y rd) lf lf dw dy)))&&(((((X (Y 0x2c675214044c8de5d82486d40c23ce86055a716653) jy lf ea dw)&&(fq.all (fun a=>eg.contains a)))&&((fq.all (fun a=>ea.contains a))&&(eg.all (fun a=>a==ft||fq.contains a))))&&(([fx,fw,gl,ft].all (fun r=>(ft::[fx,fw,gl]).contains r))&&(eg.all (fun a=>a==fx||fj.contains a))))&&(([fx,fw,gl].all (fun r=>(fx::[fw,gl]).contains r))&&(eg.all (fun a=>a==gl||fd.contains a)))))&&((((([fw,gl].all (fun r=>(gl::[fw]).contains r))&&(eg.all (fun a=>a==fw||fa.contains a)))&&((i0 ik 12 14 fq)&&(X (Y nz) rh td ez eu)))&&((i0 rh 10 14 ez)&&(X (Y 0x1809a05915d11b0dc40f00608804714b0c910a0120940531571150d68a1) rf kp dz dv)))&&((X (Y 0xc21442482ca60c64d6ce68f7507116126536946d57167576da75c8608e2) ke rf dz dz)&&(X (Y 0x6416c56006827437048635573d124b) ke ke dv dz))))&&(((((X (Y 0x5db7592da45d8dc1584831411823057845495c75483cb84a4864cf44d5ce7d05158168218df) ku ke ea dv)&&(X (Y 0x7a318b49131761d00554f4cd50e590) ku ku dw ea))&&((X (Y 0x48630050b21738509182369d5493c358a4044c7341) 20805 ku dw dw)&&(X (Y 0x78f8c98038957db44638041235814811405a2971dd4dc) oa 20805 du dw)))&&((X (Y 0x3db35945a39d41c3183c33413824454043005494c75c850b58a48644e8e0) ku wi du dv)&&(X (Y 0x4d11014c09100e0cf8de82375869d0531160920171540d52c620b) rq ku dz du)))&&((X (Y 0x8c15c07424432c47d98dd4d87da35b1dc81f51e3a122251331519638d250207) ke rq ea dz)&&(X (Y 0x7a318b31161749d00582120938f69551b08381f20738d513699081694716) tu ke dw ea)))))=AC:=by decide +kernel
abbrev q21:=G (G b8)
abbrev q2b:=I b8
abbrev q2d:=F b8
abbrev iM:=H b8
abbrev q2o:=G b8
abbrev q2p:=O (I q21)
abbrev q2t:=H (F q2b)
abbrev q2u:=N (H q21)
abbrev kV:=O (I (G q2d))
abbrev mN:=H q2b
abbrev mO:=F q2o
abbrev mY:=I q2b
abbrev mZ:=G q2b
abbrev nA:=I q2o
abbrev nB:=H q2o
abbrev nC:=I q2d
abbrev iB:=H q2d
abbrev iC:=F q2d
abbrev nX:=G iM
abbrev nY:=F iM
abbrev oG:=G q2d
abbrev oU:=I iM
abbrev oV:=H iM
abbrev pK:=F q2b
abbrev pS:=O q2t
abbrev qQ:=N q2t
lemma a8:(((((((((((X (Y 0x46038230e4083543da2e340519128b1d725d2a21847907d685c1df34148d5593000d82613c3) tw pf du ed)&&(X (Y 0x60c61e75176368e6a06cf6e171072264d65f) um ku dw dw))&&((ef.all (fun a=>dz.contains a))&&(X (Y 0x3003413c24434043854864c75485c958a50b60c64d6ce74f7106915d45d58608e1) uw jy eh ef)))&&((X (Y ng) mz mz eh ef)&&(X (Y 0x3183da35945d39b41c2485540c2860) kp kp du dv)))&&((X (Y kr) nd kp du du)&&(eh.all (fun a=>du.contains a))))&&(((((eh.all (fun a=>dw.contains a))&&(X (Y km) lj lj et eh))&&((i0 lj 9 14 et)&&(X (Y 0x2d220024c29e1d85055515a34dd0ce12005a42135b7dc) s3 lf dx dw)))&&((X (Y 0x6c768b74964a60870685f8238218227a07416056836c47026403d339745535631441269971d61b44d31138f390) ul wn dv dx)&&(X (Y 0x71d41128b5971058a3) tb ul dv dv)))&&((X (Y tk) ut lz a3 a3)&&(X (Y 0x20769908138d81f513) ur ut a3 a3))))&&(((((X (Y jj) ld me a3 a3)&&(X (Y kr) jv ld a3 a3))&&((X (Y 0x2141922552d72961d3) ly jv a3 a3)&&(X (Y 0x5005414824c35c45856866c760864974a70b38c3cd45081e85f8e2) gm oh fo ev)))&&((X (Y 0x4d265e7d83461cc04072240a6a03886e13c976344b) gu gm em fo)&&(i0 gu 10 14 em)))&&((i0 gm 10 14 fo)&&(X (Y 0x2d819a1d921d25b29c14c00e04d0910cf1102062c80921540530170d51168de8e0) jp lj ex eh))))&&(((((i0 jp 9 14 ex)&&(X (Y 0x7868087c78cb84988a7928147d38d78558967808027c18c5843884) kk lz a3 a3))&&((X (Y 0x64d05960c0188a170f11b40328959511011c68e09a75115d) pp kk a3 a3)&&(X (Y 0x19e3181df3592a241c22039a2613db2e345d) nt pp a3 a3)))&&((X (Y 0x28659210040c89e71828959510340f8a171b) tz tu ee dw)&&(X (Y 0x4163947a300518b61d3174917a100318961b49530f312353) rf tz ee ee)))&&((X (Y 0x35941c3da6ce5542480c286031845d) ms ms en ev)&&(X (Y 0x11b41929a71d59c8983c124210554484038728b50a8064114d07cc5978d28a3) uo nj ee dv))))&&((((((((en.all (fun a=>ee.contains a))&&(X (Y 0x5124d769865d0860c904b14700810a81e7e338c351) 62415 tq ek ek))&&((X (Y 0x8a140f28970311559b6006126826948a341128b58571711d641653) 520222656 195567 en ek)&&(X (Y nz) gq lg em en)))&&((X (Y 0x19561b7a100348930f2142d37598df1415c744d49761d7a300518b311296) lx ju a3 a3)&&(X (Y 0x2465520c03cc85e6d8) nm lx a3 a3)))&&((X (Y 0x5d82da45915b8dc4cc1ce04f7d050608980a015796844) ip ip ea dv)&&(X (Y 0x1570d505381e20638c092698500116) rq ku ea ea)))&&(((((X (Y 0x21438809a2d24465cc8de15874029540958f8a111b70345744b41640a1d3347059) ty jv a3 a3)&&(X (Y 0x7a200418a61c4963107a100318961b49530f) xu ty a3 a3))&&((ei.all (fun a=>dz.contains a))&&(X (Y 0x2ca75c1444508e25d6) uw wh ei ei)))&&((X (Y 0x69865a6d96dd20c1ce24d1912cf2908067c884778b8c988a5124d45535578408c27817c58038848de8e08df863) 41876093376 tq ej ei)&&(X (Y 0x1582da8d945d45b5dc0cc24e84d3d15500461c87c784b8c94ca0927d48138d78557d60427810c578489f863) gk jn ea dv)))&&((em.all (fun a=>ea.contains a))&&(X (Y 0x2182da25919d1db29c2cc18e1cd21124f2905065c854748b4c958a0921540d30170551161401420c181e8e085f) sh kc el ef))))&&(((((X (Y 0x1805a0d909d15b11c00c0ce14d05108f1104864c854750b5c958a5545d31421410c57e085f863) sh kc eh ef)&&(X (Y 0x7528de5d82c644c1406537165d48e075a2c844e1427558e15db2c944f143) so pp a3 a3))&&((X (Y 0x4163533d245531739441c35945831b3dd39a2462c90c014385e8e1) 29120 ts du dy)&&(X (Y 0x1922551d72d321429665d0457e3351) ro lx a3 a3)))&&((X (Y 0x4163533d23154573946d82460c085e) jg ro a3 a3)&&(X (Y uf) tv nq a3 a3)))&&((X (Y s2) sh tv a3 a3)&&(X (Y 0x5911c01815d09a0db0531160121570940d5) ou mm du du))))&&(((((X (Y 0x1478c974a5c84460df6e25603de6444c2340696392418) s3 s3 ea dx)&&(X (Y 0x3054233dd34b39740d78189f8598878133100040220dc78a09630e1827a025a0080143cc6000de6d884625224355b) wl s3 du ea))&&((du.all (fun a=>a==fx||eh.contains a))&&([fx,fv,fy,ft].all (fun r=>(fx::[fv,fy,ft]).contains r))))&&((du.all (fun a=>a==fy||el.contains a))&&([fv,fy,ft].all (fun r=>(fy::[fv,ft]).contains r))))&&((du.all (fun a=>a==ft||em.contains a))&&([fv,ft].all (fun r=>(ft::[fv]).contains r))))))&&((((((((du.all (fun a=>a==fv||ej.contains a))&&([fv].all (fun r=>(fv::[]).contains r)))&&((X (Y 0x39845a31935d3db41c50c5ce48d4d154f59008614800704b0c910a8128d47937d7855896140042) jn gk dy du)&&(X (Y 0x2d28d57531544561d87db05a35c78900830a8033843e2) jn jn ea dy)))&&((X (Y 0x50e4cd5cc54f5904918de7581402c6) nd nd dy du)&&(X (Y 0x51769d20b3003c338534144240431e3e146335f3a0422391) ld lf dy dy)))&&((X (Y iu) gp gy dz dy)&&(X (Y 0xc04d1105d48e075a2c814e4420cf) kq kq eh ef)))&&(((((X (Y 0x6926157576d365471639831b45d3d935a41c08600914b0c704810a3c034344538130240481e82181f38c38f38d) ua jr ew ek)&&(X (Y 0x6d26156576937547163d831b35d39945a41c0c600904b08714810a08508185e7e381f3cc) ru js fe ek))&&((X (Y 0x1401442c62ca5cc4cd50e54f4905915925d675875c8de8e2) wf nt a3 a3)&&(X (Y 0x30020b51738509182369d3c3404341) ld lf dw dw)))&&((X (Y 0xc95430064800885027e335104b4c51d765d7e23504ca1c405665c) me ld dw dw)&&(X (Y 0x1805911c09a0db15d) vp me dw dw)))&&((X (Y 0x2002811822431c42c538c40d51259369871981e89f) sn nt a3 a3)&&(X (Y 0x4cd61c49031618a0047a250e54f5d1) mj sn a3 a3))))&&(((((dw.all (fun a=>a==fz||fe.contains a))&&([63,4032,gh,fz].all (fun r=>(fz::[63,4032,gh]).contains r)))&&((dw.all (fun a=>a==4032||ew.contains a))&&([63,4032,gh].all (fun r=>(4032::[63,gh]).contains r))))&&((dw.all (fun a=>a==gh||eh.contains a))&&([63,gh].all (fun r=>(gh::[63]).contains r))))&&((dw.all (fun a=>a==63||ef.contains a))&&([63].all (fun r=>(63::[]).contains r)))))&&(((((X (Y km) gp gp ea dw)&&(X (Y s2) oa rf dz dz))&&((X (Y 0x1809a05915d11b0dc40f2890120940531570d51161038a1) wh ly dz dv)&&(X (Y 0x14014114344630738834940a3cb5cc48d50e4cf5905514d25535d575875975b8de8df8e1) mh wh dz dz)))&&((dz.all (fun a=>a==fx||ef.contains a))&&([fx].all (fun r=>(fx::[]).contains r))))&&((X (Y 0x6815053808032044dd3587db1dc5633de2624522d6190) lj jo ed dz)&&(X (Y 0x1d805a3594dd35b7dc20c08e08d51104f81000800748b00978a1541531558d60c284486085f) rt kf eb dv)))))&&((((((((X (Y ox) gy gp ec eb)&&(fs.all (fun a=>ec.contains a)))&&((X (Y 0x54f4cd2c67581405cc8de45250e590) mi mi ex ef)&&(X (Y 0x7633cd0c16df8592475537223ce0c28606da2485543cc0c06de858246552) s4 so a3 a3)))&&((X (Y 0x82250420a69c0963905c55434804c1) ob s4 a3 a3)&&(X (Y jj) s5 nq a3 a3)))&&((X (Y 0x4d11000c09114e0cf05f12201e1630a00e169d51708520b) kc s5 a3 a3)&&(X (Y 0x6d93cd5532470c185f6dc3d055624a0c4862) mi kq a3 a3)))&&(((((dz.all (fun a=>a==fy||ei.contains a))&&([fx,fy,fw,ft].all (fun r=>(fy::[fx,fw,ft]).contains r)))&&((dz.all (fun a=>a==ft||ex.contains a))&&([fx,fw,ft].all (fun r=>(ft::[fx,fw]).contains r))))&&(([fx,fw].all (fun r=>(fx::[fw]).contains r))&&(dz.all (fun a=>a==fw||fs.contains a))))&&((X (Y 0x6491db3434cf7e10554c14cd68621838050c81e0927482da4425ce8e015470a40459074b) gp gy du dz)&&(X (Y km) gp gp dy du))))&&(((((X (Y 0x4865084c75cb54958a) jv ly dv dv)&&(X (Y 0x66368b7116d76054e150958f48380788d78108610c28e) jy jy dv ea))&&((X (Y iu) gp gy dx dv)&&(X (Y 0x1401432c62c95cc4cd50e48f5905515525d575875b8de8e1) sy tv a3 a3)))&&((X (Y 0x7a200431018a49661c) 10226151 sy a3 a3)&&(X (Y s2) si nt a3 a3)))&&((X (Y 0x8d515b5e17432c944f7d405a4e06421c834e79201889611c) vg ju a3 a3)&&(X (Y 0x3600427ce1c84d465a46342231e3e1) 158118 vg a3 a3))))&&(((((a3.all (fun a=>a==gh||du.contains a))&&([63,4032,gh,fz,fx,fv,fy,ft].all (fun r=>(gh::[63,4032,fz,fx,fv,fy,ft]).contains r)))&&((a3.all (fun a=>a==4032||dx.contains a))&&([63,4032,fz,fx,fv,fy,ft].all (fun r=>(4032::[63,fz,fx,fv,fy,ft]).contains r))))&&((a3.all (fun a=>a==fz||dy.contains a))&&([63,fz,fx,fv,fy,ft].all (fun r=>(fz::[63,fx,fv,fy,ft]).contains r))))&&((a3.all (fun a=>a==63||dz.contains a))&&([63,fx,fv,fy,ft].all (fun r=>(63::[fx,fv,fy,ft]).contains r))))))=AC:=by decide +kernel
abbrev q1Z:=F (G a8)
abbrev q20:=F (F a8)
abbrev q22:=H a8
abbrev q25:=I a8
abbrev q2l:=G a8
abbrev q2n:=I (I q22)
abbrev q2q:=F a8
abbrev q2s:=I q25
abbrev kR:=H q22
abbrev lF:=I q2l
abbrev lM:=N (H q20)
abbrev lN:=N (G q20)
abbrev lR:=G q25
abbrev lS:=G q1Z
abbrev mC:=N (G q2s)
abbrev mD:=O (F q2s)
abbrev mE:=N (F q1Z)
abbrev mF:=N (H q1Z)
abbrev mG:=F q22
abbrev mJ:=N (I q20)
abbrev mP:=G q2l
abbrev mQ:=O (F kR)
abbrev mR:=I q2q
abbrev mX:=N (F q20)
abbrev iD:=H q25
abbrev nD:=F q25
abbrev nE:=H q2l
abbrev nF:=G q22
abbrev nG:=G q2q
abbrev nH:=H q2q
abbrev nZ:=N (I lF)
abbrev oH:=N q2n
abbrev pI:=O (H q1Z)
abbrev pL:=I q22
abbrev pM:=N (I lR)
abbrev pU:=N lS
abbrev qC:=O lS
abbrev qR:=O q2n
lemma a9:(((((((((((a3.all (fun a=>a==fv||eb.contains a))&&([fx,fv,fy,ft].all (fun r=>(fv::[fx,fy,ft]).contains r)))&&((a3.all (fun a=>a==ft||ea.contains a))&&([fx,fy,ft].all (fun r=>(ft::[fx,fy]).contains r))))&&((a3.all (fun a=>a==fy||ed.contains a))&&([fx,fy].all (fun r=>(fy::[fx]).contains r))))&&((a3.all (fun a=>a==fx||dw.contains a))&&(X (Y iu) gy gp a3 a3)))&&(((((X (Y 0x920551570d30141162181db2dd25919a29c81e7e138c34f) kx jn dz dy)&&(X (Y 0x8c15c07422c344481951821b39c4de1e136219531628f) kx kx ea dz))&&((ea.all (fun a=>a==ga||ez.contains a))&&([63,4032,gh,fz,ga].all (fun r=>(ga::[63,4032,gh,fz]).contains r))))&&((ea.all (fun a=>a==gh||em.contains a))&&([63,4032,gh,fz].all (fun r=>(gh::[63,4032,fz]).contains r))))&&((ea.all (fun a=>a==4032||fo.contains a))&&([63,4032,fz].all (fun r=>(4032::[63,fz]).contains r)))))&&(((((ea.all (fun a=>a==fz||et.contains a))&&([63,fz].all (fun r=>(fz::[63]).contains r)))&&((ea.all (fun a=>a==63||ex.contains a))&&(i0 jb 12 14 ea)))&&((i0 vo 11 14 fd)&&(i0 oh 10 14 ev)))&&((X (Y ug) nx kk a3 a3)&&(X (Y ug) vs kt en ek))))&&(((((X (Y 0x39835a45941d31b3dc20c1ce2cd29118f2508067c88c788b78984a8928547938178d57d68407828017c58838c4) pn ul du dv)&&(en.all (fun a=>du.contains a)))&&((X (Y 0x61d00518b54f4cd50e4915905cc7a3) 57996217782 ks ep en)&&(i0 57996217782 10 14 ep)))&&((i0 lg 11 14 en)&&(i0 td 10 14 eu)))&&((X (Y 0x14704b0c908a1080065df4e35615225a049e75969c44d390) 4719762 su dz dx)&&(X (Y 0x10010328628940c40f59259571871b89e8a1) 5768598 mj eo ef))))&&((((((((X (Y 0x4163533123d545739441c3593183db45d39a) sn 5768598 eo eo)&&(X (Y 0x80d50c68f0902117936150161976610621e321a1d919875b15c2dd2021c11802c32c42452ca) ll nl ed du))&&((X (Y 0x6014e1080140da36340b3173dd7e20443507ca79685c1df19325919e558261) rt ll dz ed)&&(X (Y 0x60c64d68e6cf710751) kg rt dz dz)))&&((eo.all (fun a=>dz.contains a))&&(i0 im 11 14 eo)))&&((X (Y 0x6467526806cc71e4cb5055515a30480ce1203494217ca) jk jk dy ea)&&(X (Y 0x8cf8097837d589b14c0860521187e05ce5080424d459a5cb35741d58a6564c7) wp xk ey eo)))&&(((((X (Y 0x61f65375970d6816c749e7525d858c5005467605d48da88e7428485a271645c4443ca5e18d515b44f7437491572dd) 40812308864 wp et ey)&&(X (Y 0x1db25919a2dd29c2184c35414825c558450034f30e7e17a0) ua jr fl ef))&&((X (Y 0x39835a3d945d31b41c20c1ce24d2d118f2902462482470920540d31570151160400c281e7e085f) ru js er ei)&&(X (Y 0x86324b3d16d755d0c565381e20638c692518080716) lm kk a3 a3)))&&((X (Y 0x68d50c80f0902116946536527d50561d76df6de0e226309a7190580db11c29d2022811c02431442c52872c6) jv wl ed du)&&(X (Y 0x5d44885ce5604da5822d22cc25e1d82808d58cf7db88345735d4053561ca4d07e265c644059) 40812153216 jv dy ed)))&&((dy.all (fun a=>a==fx||fe.contains a))&&(dy.all (fun a=>a==fv||er.contains a)))))&&((((([fv,fy,ft].all (fun r=>(fv::[fy,ft]).contains r))&&(dy.all (fun a=>a==fy||fl.contains a)))&&(([fy,ft].all (fun r=>(fy::[ft]).contains r))&&(dy.all (fun a=>a==ft||et.contains a))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(X (Y 0x4528de7582c65cc1403534163943d5) gu gu du dy)))&&((X (Y 0x18d2901cc2d120e24f61f72265e7636a06e1493001) gm gu dx du)&&(X (Y ud) gm gm dy dx))))&&(((((X (Y ue) jk jk dx dy)&&(X (Y 0x1d821a1992dd25b29c34c4d20407de) ni ni dx dv))&&((X (Y 0x1d805a4dd7db35c18c00e1cd49178f1902460c87c754b84978a5521548d58d60c08038048a1) rh uj ec dx)&&(X (Y 0x7c784b8c988a7888060c50026536d77557166146923d130e) ru kt em ek)))&&((X (Y 0x6d26557576936147162581db2dd21919a29c0c604914b08700810a85e7e181f3cc34f38d) ru js ej ek)&&(X (Y 0x1db2592da19d29c2183433c144230540438018818b4cf54d5ce49159050c4d57e18e07a3) ua jr el ef)))&&((X (Y 0x18c20e1cd2d124f290) rj lu dv dv)&&(X (Y 0xd955a25d3dc8584c21c53447c05c844a8c658e88c812) ko rj ec dv)))))&&((((((((X (Y 0x18961b00330f7a1495) kf ko dw ec)&&(X (Y 0x3003063413474421482ce5d475a8e02c344914f5d575b8e11442ca4505d675c8e244544b) 9318400 xv dw dw))&&((X (Y jj) od kz a3 a3)&&(X (Y 0x2201df19e2612a22e321a1d919825b29c2dd2021c11802432842c5) 798912 lp du du)))&&(([fv,ft].all (fun r=>(fv::[ft]).contains r))&&(X (Y ud) jk jk eb ea)))&&((ew.all (fun a=>dx.contains a))&&(X (Y ng) jr jr eh ef)))&&(((((X (Y 0x6c774b64970a60868685f7a05415c54c35844825003cd30e) ia gm dv dx)&&(ey.all (fun a=>dv.contains a)))&&((X (Y ub) 41886154791 ll ea ed)&&(X (Y 0x1a378b31161749d0051e17c934f6554db04321f80738d6935190812206942a2716) ky 41886154791 dw ea)))&&((X (Y 0x7813054821836048d945d3185da2db45c3634e01e13623972153961cd3d118c20e24f2d0289) wx wq dw dz)&&(X (Y 0x60c7512485540c26ce8603da71064d) 688033833 wx dw dw)))&&((dw.all (fun a=>a==ga||ey.contains a))&&([63,4032,gh,ga].all (fun r=>(ga::[63,4032,gh]).contains r)))))&&((((([63,4032,gh].all (fun r=>(gh::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r)))&&((X (Y ow) gm ia ed dw)&&(X (Y 0x18b18918a7a37a17a26416057436c46827003533174553d639441271d61b41130f) kz wn dx dx)))&&((X (Y 0x6927556d76536147160861490cb04700810a81e8e138c44f) lx tf dv dy)&&(X (Y 0x4e354b59149d5056616c970f49561b68364788d79980189e70640c5924183808a040828e59471a40270a110) od sr dy ea)))&&(([4032,gh,fz,ga,fx].all (fun r=>(fz::[4032,gh,ga,fx]).contains r))&&([4032,gh,ga,fx].all (fun r=>(fx::[4032,gh,ga]).contains r)))))&&((((([4032,gh,ga].all (fun r=>(gh::[4032,ga]).contains r))&&(a3.all (fun a=>a==ga||dv.contains a)))&&(([4032,ga].all (fun r=>(ga::[4032]).contains r))&&(a3.all (fun a=>a==fw||ec.contains a))))&&((X (Y jj) kd lz a3 a3)&&(X (Y 0x3c65522400cc85e6d844b4453883820c93c340a404347341) mq lx a3 a3)))&&((X (Y jj) ri lh a3 a3)&&([4032,gh,fz,ga,fx,fv,fy,fw,ft].all (fun r=>(fy::[4032,gh,fz,ga,fx,fv,fw,ft]).contains r))))))&&(((((((([4032,gh,fz,ga,fx,fv,fw,ft].all (fun r=>(fx::[4032,gh,fz,ga,fv,fw,ft]).contains r))&&([4032,gh,fz,ga,fv,fw,ft].all (fun r=>(fv::[4032,gh,fz,ga,fw,ft]).contains r)))&&(([4032,gh,fz,ga,fw,ft].all (fun r=>(ft::[4032,gh,fz,ga,fw]).contains r))&&([4032,gh,fz,ga,fw].all (fun r=>(gh::[4032,fz,ga,fw]).contains r))))&&(([4032,fz,ga,fw].all (fun r=>(fw::[4032,fz,ga]).contains r))&&([4032,fz,ga].all (fun r=>(ga::[4032,fz]).contains r))))&&(([4032,fz].all (fun r=>(4032::[fz]).contains r))&&([fz].all (fun r=>(fz::[]).contains r))))&&(((((X (Y 0x59511b8a170328940f09a05959771d8a310528b41159211889e70028640c) mx it ee ec)&&(X (Y 0x4163944573d5312353) po mx ee ee))&&((X (Y 0x59110542371d28b8974cd4df8905a250e52048c49e54f561) 511182750 ip ee ea)&&(X (Y 0x40a41c38839a44b45d3c93db306318347359) mh ty a3 a3)))&&((X (Y 0x2c64521405cc8de7583943d5416353) oa tu ea dw)&&(X (Y 0x28b5971054118a371d) 31625170973 lk ee ea)))&&((X (Y 0x15809a05901d11b0dc5cc50e4cd49158f5502c62898de8a1) 14380470 lh a3 a3)&&(X (Y 0x5915054e355d48b70d68165f6d960755329020462225c18a49620e6a00da00818c25e3d86e1) 903089525 14380470 a3 a3))))&&(((((X (Y ng) js js em ei)&&(X (Y 0x1805a0d909d15b11c78c7ce84d8118cf8900060c814704b08910a0121540930d70551167808428c17c58038848608df) vf js ej ei))&&((X (Y 0x34744b3c940a3883063534573d541639431235945d3db41c39a318) pl su du dx)&&(X (Y 0xa00637c53511cb4d765d12201e0e1) 155686 pf ed ed)))&&((X (Y 0x39b4593da35d41c3183c33413824454043003894473c834b40a3065155d38218df) xe uu du dv)&&(X (Y 0x20939b08368f82151535931841c45d) ol ol ed ec)))&&((X (Y 0x34e3cd3cc7d48538127958968d76606df69e62172276361a6196d80420c10c01c8247246) px lp du du)&&(el.all (fun a=>du.contains a)))))&&(((((el.all (fun a=>ed.contains a))&&([fv,fy,fw,ft].all (fun r=>(fy::[fv,fw,ft]).contains r)))&&(([fv,fw,ft].all (fun r=>(fv::[fw,ft]).contains r))&&([fw,ft].all (fun r=>(ft::[fw]).contains r))))&&((du.all (fun a=>a==fw||ek.contains a))&&(X (Y 0x39809a09981d51b21c40c10e20d89158f29028600810778b4898921548138d78d57960427c5803863) mw ie ee du)))&&((X (Y 0x2911c522325d19758d4c151f5591874935843a23dc31630e4824a00da18801449e858543561) kv ip dx ea)&&(X (Y 0x8460cb54a3c86c789211741471302332061f05d35a442) kv kv ec dx)))))=AC:=by decide +kernel
abbrev q2v:=I (I a9)
abbrev q26:=H a9
abbrev q28:=G a9
abbrev q29:=F a9
abbrev q2f:=N (H (I q28))
abbrev q2h:=I a9
abbrev kQ:=F q26
abbrev kS:=F q29
abbrev iH:=N (F q2v)
abbrev lB:=H q2h
abbrev lG:=H q28
abbrev lH:=H q29
abbrev lL:=N (G q2v)
abbrev lT:=G q2h
abbrev mH:=N (H q2v)
abbrev mI:=N (I q2v)
abbrev mK:=I q26
abbrev mL:=G q26
abbrev mS:=O (I kQ)
abbrev nI:=F q2h
abbrev nJ:=G q28
abbrev nK:=F q28
abbrev nL:=H q26
abbrev nM:=I q29
abbrev nN:=G q29
abbrev oA:=N (H lG)
abbrev oB:=O (G kQ)
abbrev oC:=O (F lH)
abbrev oI:=I q28
abbrev pR:=O (I lB)
abbrev qE:=N (H mK)
abbrev qG:=O (I mL)
abbrev qH:=N (H kS)
abbrev qJ:=O (G kS)
abbrev qK:=N (I kS)
lemma c6:(((((((((((ek.all (fun a=>ec.contains a))&&(X (Y 0x3591d37c741c29688a3da6ce2548480c256031819278685584945d2d78cb) 426086425 vt eo eo))&&((X (Y 0x4610c0d215809e28d2532d921f1422c870e6d475a76058f5db5e145c4628dd) 15179385 xi eh eo)&&([fx,fv,fw,gl,ft].all (fun r=>(fv::[fx,fw,gl,ft]).contains r))))&&(([fx,fw,gl,ft].all (fun r=>(fx::[fw,gl,ft]).contains r))&&(du.all (fun a=>a==gl||en.contains a))))&&(([fw,gl,ft].all (fun r=>(gl::[fw,ft]).contains r))&&(X (Y 0x65805a4d935d1db7dc4cc00e48d4d118f7904861485c74cb4c98ca0520940930171558160c21418447de86085f863) 11274987 uq eb dv)))&&(((((X (Y 0x6d80da55925d3db85c3cc00e48d1917902461485c78ca0d20940931570158160427c485e7e0) oc kz a3 a3)&&(X (Y 0x5462520c03cc85e6d84cb1d70453517e365d1c84d404234e7e065a4ca1d60443507e265c) 715653120 s7 ec dw))&&((X (Y 0x1c84d404234e7e065a1ca4d60443507e265c) lv ky dw dw)&&([63,4032,fx,fv,fw,ft].all (fun r=>(ft::[63,4032,fx,fv,fw]).contains r))))&&(([63,4032,fx,fv,fw].all (fun r=>(4032::[63,fx,fv,fw]).contains r))&&([63,fx,fv,fw].all (fun r=>(63::[fx,fv,fw]).contains r))))&&(([fx,fv,fw].all (fun r=>(fx::[fv,fw]).contains r))&&([fv,fw].all (fun r=>(fw::[fv]).contains r)))))&&(((((X (Y 0x31839a35945d3db41c) 13581555 uj dx dx)&&(X (Y 0x60664974b70a6886c74d57e104334f) kv kv dv dx))&&(([4032,gh,fz,ga].all (fun r=>(ga::[4032,gh,fz]).contains r))&&([4032,gh,fz].all (fun r=>(4032::[gh,fz]).contains r))))&&(([gh,fz].all (fun r=>(fz::[gh]).contains r))&&([gh].all (fun r=>(gh::[]).contains r))))&&((X (Y 0x79281351f69920738d0818968558d7) lq lq fd ep)&&(X (Y iu) uk ii a3 a3))))&&(((((X (Y 0x71975a2432812c22051c418040d44e5935d489f8e0) tr uk a3 a3)&&(X (Y 0x30661e44b7633886a03494d50431cf6617db40a722) uz tr a3 a3))&&((X (Y 0x51769d78684980b7c78c888a3003c3385341442404) ny ii a3 a3)&&(X (Y uf) vr ny a3 a3)))&&((ee.all (fun a=>a==gh||en.contains a))&&([63,gh,fz,gi].all (fun r=>(gh::[63,fz,gi]).contains r))))&&((ee.all (fun a=>a==63||eo.contains a))&&([63,fz,gi].all (fun r=>(63::[fz,gi]).contains r)))))&&((((((((ee.all (fun a=>a==fz||ep.contains a))&&([fz,gi].all (fun r=>(fz::[gi]).contains r)))&&((ee.all (fun a=>a==gi||fd.contains a))&&([gi].all (fun r=>(gi::[]).contains r))))&&((X (Y 0x4865494cb58a5085c77e33183db35d41c39a4593003c3445404382341351) 13581504 ni dy dx)&&(X (Y 0x1809a05915d11b0dc40f2895958a1) 6125015 lh a3 a3)))&&((ep.all (fun a=>dy.contains a))&&(ep.all (fun a=>ee.contains a))))&&(((((dy.all (fun a=>a==gl||ep.contains a))&&([63,gl].all (fun r=>(gl::[63]).contains r)))&&(([63,4032,fz,gl].all (fun r=>(gl::[63,4032,fz]).contains r))&&(a3.all (fun a=>a==gl||ee.contains a))))&&(([63,4032,gh,fz,gl].all (fun r=>(gl::[63,4032,gh,fz]).contains r))&&(X (Y 0x6567136927556d761404a1070861490cb00835038c44f7e281e8e1) jt gm du du)))&&((X (Y 0x71d4114865084c758b5495ca1058a3) jt ia dv dv)&&(X (Y 0x1160d309205515701429c2592181db2dd19a3cd38c85f81e) ia gm a3 a3))))&&(((((X (Y uc) jt ia a3 a3)&&(X (Y 0x30644b3883c940a347) wo tr a3 a3))&&((X (Y 0x51849a55959d4db5dc38c3cd4114865084c75cb54958a5125535970800c110581e85f8a3) xg kz a3 a3)&&([63,gh,fz,ga,gl].all (fun r=>(gl::[63,gh,fz,ga]).contains r))))&&(([63,gh,fz,ga].all (fun r=>(ga::[63,gh,fz]).contains r))&&([63,gh,fz].all (fun r=>(gh::[63,fz]).contains r))))&&((X (Y 0x7c788a8087868498cb) ik gr a3 a3)&&(X (Y 0x2d21952172531d429615801b09d0d905a11c8c678980b8477c888a7c08038458c178288444c44f39138d) 39738149221 oc a3 a3))))&&(((((X (Y 0x7464525c02cc8de15868b39750521182309d50869468268e6c93d53c36cf70a41640471064735334164d) vi 39738149221 a3 a3)&&(X (Y 0x68d51038c81120e08f71f5a251e5a32a012161949c21851d19a01b2132161921971d40551c11842802052c22032872c6248) pn vi a3 a3))&&((X (Y 0x8590da3dd25c5588013852045008497c780834b7ca4c68cd8d05cc8558938148d77d67d279f) 47983018028 nj ec dv)&&(X (Y 0x3e134f38944341531b39e1cc2062c02922183607ce3488c28947da4234d188b5c559729d4e205004a5844dc1df64d) 46182346752 47983018028 du ec)))&&((X (Y 0x40e70d10c58f2908917146530526551d67d71e06df0de66126266329a29909871b21c1dd1021011031841852482ca) 28360310810 46182346752 ee du)&&(X (Y 0x45038c8e281e1d92dc21829d19a25b0531560921170140d51c12841802c5202243) 22548665685 vi a3 a3)))&&((X (Y 0x2002411822c32841c56866c760874970a64b68c64d60e6cf7107518128537948d58967d77988d981a7db89c85d) vb ii a3 a3)&&(X (Y 0x51751369d69978684980b8c77c888a3003c33854413424047e381f35138d) vz oc a3 a3)))))&&((((((((X (Y 0x50d20c80f69009121449319279561601779f25e6e20e321a1991d825b19c05d2021c12802431841852872c6) 16106189760 vz a3 a3)&&(X (Y 0x1f18d79960130749361e0180e124f0db12229011c0a020e09a1632d115d) 62415 16106189760 a3 a3))&&((X (Y 0x2002411822831c42c56866c760870964a74b38c3cd40f6926536146d57167576d971b81e85f8a1) tb 62415 a3 a3)&&(X (Y 0x11400814e0e009a0425925865cc55e1184c02955892cf5a14db1c341740b42315d3458961dc7c41d37c7059) 15732540 vz a3 a3)))&&((X (Y 0x85b3c981a38849379961f00130718d8dd44b89c40a) gu gm a3 a3)&&(i0 ik 12 14 fa)))&&((fa.all (fun a=>eg.contains a))&&(X (Y 0x65381e69251838c0802067166d5757) wk rv eb eb)))&&(((((X (Y 0x6587591cc20e2cd19124f2904c65085c748b54958a7c08028c17858438848de8df) lm mj fc ef)&&(X (Y 0x7c064604c3521d84de8416c70cd3d325955f3c26c854e85425a0e088470a8908968c574b8d18d7) kk mj fc ef))&&((X (Y 0x6581cc20e18d2d124f2904d27c08027818c5843884) 7518056448 mj fc ef)&&(X (Y 0x8e05d475a44e1422c88e25d675c4501442ca8e15d575b44f1432c9) vl rv eb eb)))&&((X (Y 0x64d85e6cc3d80c024655282168f39b08320951582269039c08420a516751) vy ra eb eb)&&(X (Y 0x1d835a4dd7db05c20c51180f09048b78900a8d51567808027c18c58438448a1) tn jg eb dv)))&&((fc.all (fun a=>eb.contains a))&&(X (Y 0x65a18c1ce20d2d124f2900120540931570d51167e0) 715655808 js er ei))))&&(((((X (Y 0x69865a6d920c1ce24d2d118f2901c62480920540d31570151160400c281e7e085f) 596379840 js er ei)&&(er.all (fun a=>dy.contains a)))&&((X (Y 0x7868087c78cb84988a7808027c18c5843884) jx jk er er)&&(X (Y 0x4413853003423c340439935d31845a3db41c5df52349e4e05615a25135172c720b) pm ml ej ei)))&&((X (Y 0x6df3cd8590c124755361e7226a0763) kt kt ej ek)&&(X (Y 0x65835a4d91dd7db05c4cc4ce48d19178f0104864c85074cb80908a5125d38d51567c07828c18058438448de7e08a1) vx uq eb dv)))&&((ej.all (fun a=>du.contains a))&&(ej.all (fun a=>eb.contains a)))))&&(((((X (Y 0x51849a4d955d5db59c38c3d18067887c784b8c988a7808027c18c584388481e863) kh jk fb er)&&(X (Y 0x7db05a35d1dc4d880338520450088940b58684f7cd80e85189054c7957978e1) sx rj eb dv))&&((X (Y 0x5904d01800c8605540da6ce3c22488625563dc0d06c424a15d151) my sx eb eb)&&(X (Y 0x81e38c69808020651282239069c08420a516) 15032442880 ra eb eb)))&&((X (Y 0x403461cc4d27d865e38881a3c985b40a89c44b8dd) ll kf eb dw)&&(X (Y 0x84d0d06cc55124e06265e4e31e001c49d19a1562d4282) jx jx eb eg)))&&((X (Y 0x1d84da35935d7db05c2cc5ce44d8cf1502065085c74cb80908a5127950168007828c17c58438448a1) kh ip eb dv)&&(eb.all (fun a=>a==ga||fb.contains a))))))&&(((((((([gh,fz,ga,gi].all (fun r=>(ga::[gh,fz,gi]).contains r))&&(eb.all (fun a=>a==gh||ej.contains a)))&&(([gh,fz,gi].all (fun r=>(gh::[fz,gi]).contains r))&&(eb.all (fun a=>a==fz||er.contains a))))&&((eb.all (fun a=>a==gi||fc.contains a))&&(X (Y 0x2182da25929d1db19c50c5ce54d5914cf4905c65884c748b54950a0921540d31170550168008c28418857c37848de8a0) ov ir ec eb)))&&((i0 ov 11 14 es)&&(es.all (fun a=>ec.contains a))))&&(((((i0 ov 11 14 fm)&&(fm.all (fun a=>ec.contains a)))&&((X (Y 0x1809a05911d15b0dc41140f28b2895975950c51038a38a1) rg lg ek en)&&(i0 rg 11 14 ek)))&&((i0 ov 11 14 fr)&&(i0 ov 11 14 fs)))&&((i0 ov 11 14 ec)&&(i0 kh 10 14 fp))))&&(((((X (Y 0x18c20e1cd2d124f290) nn js ei ei)&&(X (Y uh) ia ia ff ei))&&((i0 ia 10 14 ff)&&(X (Y 0x5005414c24835845c58068477c878988a8cb7cc78d84e80f8908d14d255485881979a7db89c8dd) gu ia ej ff)))&&((X (Y 0x4cd59050c4915ce54f81e8231d929c21819d2da25b0531160920171540d52c620b) mu vh el ef)&&(X (Y 0x5911c01815d09a0db) tp nl du du)))&&((X (Y 0x3ce44c6d46537526957166178608de0c21402482c6) sj ta dv dy)&&(ez.all (fun a=>dv.contains a)))))&&(((((X (Y 0x69551b82108320938f65361749d7a300518b311716) 971243577 wp et ey)&&(X (Y rp) kc kc ex ef))&&((X (Y 0x3886a04d23461cc65e7d80404d51c934f7e165b04344b76340a72234765f) ko ll ed ed)&&(X (Y 0x7a218400a61c4963108e02c214875a5d444e2437de1c00466584d234c1c1) sj ko ea ed)))&&(([63,fz,ga].all (fun r=>(63::[fz,ga]).contains r))&&([fz,ga].all (fun r=>(fz::[ga]).contains r))))&&(([ga].all (fun r=>(ga::[]).contains r))&&(X (Y 0x38542335d3cb31768171f6c76133105045a261c54a4965200c80143cc0c055e6d8246252261) 7518056903 jm du ea)))))=AC:=by decide +kernel
abbrev q2c:=H c6
abbrev q2e:=G c6
abbrev iN:=I c6
abbrev q2g:=F c6
abbrev kX:=N (F (G q2c))
abbrev lJ:=I q2e
abbrev lW:=H q2c
abbrev mT:=G q2e
abbrev mU:=I q2g
abbrev nO:=H q2e
abbrev nP:=F q2e
abbrev nQ:=I q2c
abbrev nR:=F q2c
abbrev nS:=H q2g
abbrev nT:=F q2g
abbrev nW:=G q2g
abbrev oD:=G iN
abbrev oE:=I iN
abbrev oJ:=G q2c
abbrev pE:=H iN
abbrev pF:=F iN
abbrev qM:=O (G lJ)
abbrev qN:=F lW
lemma c8:((((((((((X (Y 0x12000e0481540da5a34914cb55d2a20441901ca4d625c1df78d85919e3d8261) pg kq el ef)&&((X (Y 0x35304d81e39269808c50020609408e8e245675c1505c42ca8e115575b5cf4432c9) pm lq em ep)&&([fx,fv,fy,ft].all (fun r=>(ft::[fx,fv,fy]).contains r))))&&(([fx,fv,fy].all (fun r=>(fx::[fv,fy]).contains r))&&([fv,fy].all (fun r=>(fy::[fv]).contains r))))&&((X (Y km) gv gv dy du)&&(i0 gv 11 14 fl)))&&((((fl.all (fun a=>dy.contains a))&&((i0 mu 10 14 el)&&(X (Y 0x1d905329c11619a30e0146084827a025b0d52dd157) jp lj dw ed)))&&((X (Y uh) jr jr ey ef)&&(ey.all (fun a=>dw.contains a))))&&((X (Y iu) gp gy fh ey)&&(i0 gp 10 14 fh))))&&((((i0 ia 10 14 ei)&&((X (Y 0x69281e51808638c20071389f59910740d2817558e15db14944f2c3) jt gm ed dw)&&(X (Y 0x6815058002033844dd7d81db35c4a31a13222d545628f) mh mh ed dz)))&&((X (Y rc) gk gk ed du)&&(X (Y 0x8a341128b10559771d) ks gk ed ed)))&&((X (Y 0xd955a85d25c3d84c27c51c43408497c75c88cb8ca44654f4cd50e8115d050c4947978168a3) mw ie ed du)&&(i0 ir 11 14 fc))))&&((((i0 kh 10 14 fb)&&((i0 jk 10 14 er)&&(i0 gu 10 14 ej)))&&((X (Y 0x75918c20e2cd1d124f2904865085c74cb54958a5d31418df) nm jg dv dv)&&(es.all (fun a=>dv.contains a))))&&((X (Y 0x30e3cd4500140d30920551561170a005f01e0e112216319a2592181db2dc29d0020c1144) lg gq fg es)&&(i0 lg 11 14 fg))))&&(((((((X (Y 0x4609214c0de11834b3973e341d1c81d404234e26029a4c91d504334f1e159b64a6566627c7) po kf dz dw)&&((X (Y 0x79208120738d81369951f8558968d7) ml ml fk ei)&&(X (Y 0x491db64334f7e14d510729970140d89f59328671810040c89e59210829a70240e8a059470a11c14b15d) nt jg eb ec)))&&((fk.all (fun a=>dz.contains a))&&(fk.all (fun a=>eb.contains a))))&&((i0 vq 11 14 fk)&&(X (Y 0x4112858a371d10b59740d10189f71928759328430e1827a061a008494243) si sn fg eo)))&&((((X (Y 0x8cf8898037957db89e2cc2862002921d814e10811405a40b41735d58a4dc4c7) ot kc fh ef)&&((X (Y 0x69875938c44d08600814704b0c910a5125d381e8df) vp uw ew ei)&&(X (Y 0x1c020c2522982de08d0d311915f3d441a46059b5e1762) vp vp dx dw)))&&((X (Y 0x21819a2d925d1db29c38c44d3d10860081470cb04910a0920140531570d51161410c581e8df863) si jg dx dv)&&(X (Y 0x3db45941a35d31c3982432c12821c518420018818a30e3108558d38947d77968127a07a2) mt kg dx dz)))&&((dx.all (fun a=>a==fx||ew.contains a))&&(dx.all (fun a=>a==fy||fh.contains a)))))&&((((dx.all (fun a=>a==fv||fg.contains a))&&((X (Y 0xd855a2596dd3db85c14c5ce2cd3d18d008650850754b5c980a1125948138578d58961021010c578489f863) jn gk ed dx)&&(X (Y rb) jn jn dz ed)))&&((X (Y ox) kx jn dy dz)&&(X (Y rd) ky rj ed dv)))&&((X (Y 0x7e004234e1c84d465a7e20443501ca4d665c) lv ky eb ed)&&(X (Y 0x8c484a81c7967d07426c861464e0cb0170511951cf4cc) ww kc a3 a3))))&&((((([63,4032,fz,ga,fx,fv,fy,fw,ft].all (fun r=>(ft::[63,4032,fz,ga,fx,fv,fy,fw]).contains r))&&([63,4032,fz,ga,fx,fv,fy,fw].all (fun r=>(4032::[63,fz,ga,fx,fv,fy,fw]).contains r)))&&(([63,fz,ga,fx,fv,fy,fw].all (fun r=>(fw::[63,fz,ga,fx,fv,fy]).contains r))&&([63,fz,ga,fx,fv,fy].all (fun r=>(fv::[63,fz,ga,fx,fy]).contains r))))&&(([63,fz,ga,fx,fy].all (fun r=>(fx::[63,fz,ga,fy]).contains r))&&([63,fz,ga,fy].all (fun r=>(fy::[63,fz,ga]).contains r))))&&(([63,fz,ga].all (fun r=>(ga::[63,fz]).contains r))&&(X (Y rb) ss gz a3 a3)))))&&(((((((X (Y 0x3597c741c88a3da6ce5548480c226031878645d8cb) 452986587 sx eb eb)&&((X (Y 0x627c41ca65c3564d00a03947e30451cb65d4d73510e13d501e31205f353) ie mw eb ee)&&(i0 ik 12 14 fj)))&&((fj.all (fun a=>eg.contains a))&&(i0 gy 10 14 ey)))&&((i0 gv 11 14 fe)&&(fe.all (fun a=>dy.contains a))))&&((((i0 lj 9 14 eh)&&((X (Y 0x4895db4c354f52159530745934158d39f41300615858040c09e11214875a4425ce76071458a2dc40416244b8dd5c5) jk np ew eu)&&(i0 jk 10 14 ew)))&&((i0 jp 9 14 ef)&&(X (Y uc) jt ia dw dw)))&&((X (Y 0x2d845a7598dd5db15c20c44d81150f0902c778b48900a0120941538975951167808028c17c57c38c489f863) vv gk dw dx)&&(X (Y rc) gk gk dw dx))))&&((((X (Y ub) jv jy eh ef)&&((X (Y 0x39881921d51b09c78d19148f0108c75c914a8530d6881) my nl dw du)&&(X (Y 0x49851a4d955d5db59c3d124b0c5863) 9054336 tg dy dv)))&&((et.all (fun a=>dy.contains a))&&(et.all (fun a=>ea.contains a))))&&((X (Y 0x4c05414825835c45056466c760870974a68b54c58d4ce5cf5104915925d35546d871971a75b7de85f8608a18e2) 221564941 10119590 el et)&&([fx,fv,fy,fw].all (fun r=>(fy::[fx,fv,fw]).contains r)))))&&((((X (Y 0x75a00c14e04d0910cf1107868c87c780b84988a5d4) wt ix dz du)&&((X (Y 0x1813024837846053484c97ca64b78c7cd40e58f8907115948566d771a8dc8a0) 1005326075 wt dw dz)&&(i0 ik 12 14 eg)))&&((X (Y 0x7db81985a8dd89c7980430811c920780f84d7ce8d189078c4d5513) ie ie dv du)&&(X (Y 0x14704b0c910a0080865df4e35615a24a051e45935d3db41c31a398) mt kg dz dx)))&&((X (Y 0x6416057406826c37047a33533174523943d541618b) 7635468736 mt dv dz)&&(i0 ve 12 14 dy)))))&&(((((((i0 gv 11 14 du)&&((X (Y 0x1922552d71d3214296) 486541149 ta dx dy)&&(X (Y 0x71d71b41140f28b2895975951051038a38a1) ks gk dx dx)))&&((X (Y 0x591d30dc3d025654a6c486209a21401819215d2d7) oh jt dz dv)&&(X (Y 0x860cc05211815e50754d5995df24e29a2e041b461762) mx kf dz dw)))&&((X (Y 0x8a310541128b59771d) 23622321558 vg a3 a3)&&(X (Y 0x7897db84380f8a18d56077c168d71f75378020c29e2d28024204548841568c5) wj nq a3 a3)))&&((((X (Y 0x1805911c09a0db15d) ot wj a3 a3)&&((X (Y 0x1922d52172531d429601815b09d0d905a11c7868c980b8477c888a3004433853c13424047e17e381f34f35138d) vj oc a3 a3)&&(X (Y 0x5a04c248e5c855a2a31c519125d7c479085c00d0d93d8) 40812153254 sy a3 a3)))&&((a3.all (fun a=>a==gi||eg.contains a))&&(X (Y 0x1d805a4dd35b7dc20c08e04d51108f81000848b00978a1541558d60c2844860) kg kf eb dv)))&&((X (Y 0x8e144f2c97435d515b600682704641) 620759397 ur a3 a3)&&([ga,fx,fv,fy,ft].all (fun r=>(ga::[fx,fv,fy,ft]).contains r)))))&&((((X (Y 0x8626c424a0dc3d65506823948630c524b6dd5573d16c33d5600312641353) 15267324800 mx ec ee)&&((X (Y 0x8d879a85981d7db89c14c00e0cd09104f1108068c87c778b84988a0921540530170d51160c185f) pt ip eg dv)&&(X (Y 0x6815052008033844dd1d87db35c56325e3e22d245628c) 51254397935 vu ec eg)))&&((X (Y 0x5542486ce8600da3c260c0185d52c974f8e115b44371011c64d059) vd pv a3 a3)&&(X (Y ow) rg gq a3 a3)))&&(([gi,fx,fv,fy,fw,ft].all (fun r=>(gi::[fx,fv,fy,fw,ft]).contains r))&&([fx,fv,fy,fw,ft].all (fun r=>(fx::[fv,fy,fw,ft]).contains r)))))&&(((((X (Y 0x8a341128b10559771d) lg rg a3 a3)&&(X (Y 0x1922552172d31d429669d69978684980b8c77c888a3003c338544134240435138d) wc oc a3 a3))&&(([fx,fy,ft].all (fun r=>(fy::[fx,ft]).contains r))&&([fx,ft].all (fun r=>(fx::[ft]).contains r))))&&((X (Y 0x3e144f40930335539b35e5cc5864804d25185e014e1084c20544da46388b3457d77dd4225841d61dc35f653) 15974460 wc a3 a3)&&(X (Y 0x7867c780884988a8cb78c7cd80e84f8908d1) 46903590955 ii a3 a3)))&&((X (Y 0x78f8898038d57db40638045235810815405a58b4dd1dc) pg mi a3 a3)&&(X (Y 0x3803413c24434043058067c78488c988a78b3cc44e6926536d47557166176d875a85e8e0) 42540625920 ii a3 a3)))))=AC:=by decide +kernel
abbrev iL:=I c8
abbrev q2j:=H c8
abbrev q2k:=F c8
abbrev q2m:=G c8
abbrev mA:=O (H (F iL))
abbrev mV:=H q2j
abbrev nU:=F q2m
abbrev gP:=G q2k
abbrev gQ:=F q2k
abbrev oF:=I iL
abbrev oK:=G q2m
abbrev oL:=H q2m
abbrev oM:=I q2m
abbrev oN:=G q2j
abbrev oO:=F q2j
abbrev oP:=I q2k
abbrev oQ:=H q2k
abbrev oR:=I q2j
abbrev pG:=G iL
abbrev pQ:=H iL
abbrev pW:=F iL
lemma j9:((((((((e4 s7 16777472 603981888 255 0 0 4 Xt)&&(e4 tc 135266320 341835788 wg 0 0 7 Wm))&&((e4 ju 135266688 103285248 kn 32 33 6 Wn)&&(e4 np xq xj iz je 0x238e28a2 10 Wo)))&&((e4 td xo 302097994 gw je 0x258e38a3 10 Wq)&&(e4 xh xo 309175882 jz 32 32 11 Wr)))&&((e4 xf 25169920 537264128 511 0 0 4 Wt)&&(e4 lz 150999168 33595968 kn 0 0 5 Wu)))&&(((((e4 np xq xj iz jl 0x259629658e2 10 Wv)&&(e4 ux 2291154944 65337532416 xw 32 32 11 Ww))&&((e4 mj 1048961 786502 kn 32 34 7 Wy)&&(e4 lu xp wy gx 32 32 8 Js)))&&((e4 lu xp wy gx 2080 2145 8 Jt)&&(e4 nj 134234144 637706254 xt 32 32 8 Xa)))&&((e4 ni 25165952 843844672 xt 0 0 6 Xe)&&(e4 va 9437232 55838769156 kn 0 0 4 Ko))))&&(((((e4 wi 16797952 67108928 255 0 0 4 Kq)&&(e4 ts 9437568 526336 255 0 0 4 Kp))&&((e4 ly 151015680 67142208 kn 2080 2145 6 Ku)&&(e4 sr th 44562645000 gx 32 32 7 Nt)))&&((e4 jy th 539230216 kn 2080 2145 6 Kr)&&(e4 mz oz 393220 wg 2080 2210 7 Ks)))&&((e4 lj 9457953 395332 gx jl 0x24862924924 9 Kt)&&(e4 wn 9437600 2624014 gx 32 32 7 Kv))))&&(((((e4 me 16798080 100671552 kn 0 0 5 Kw)&&(e4 oh 151015697 335644236 gb jq 0x228a2 10 Kx))&&((e4 tv 20881 74822 jd jq 0x238a1 8 Lb)&&(e4 tq 20769 166476 gx 0 0 7 Lc)))&&((e4 195567 20897 174670 0x3fffffffffffff 2080 2145 9 Ld)&&(e4 lg 151015825 369206862 gf iy 0x8629239a5 11 Le)))&&((e4 kz 16798080 637675584 gx 32 32 6 Lh)&&(e4 wh 20753 66628 kn 2080 2210 7 Li))))=AC:=by decide +kernel
abbrev oS:=I j9
abbrev oT:=G j9
abbrev oW:=H j9
abbrev oX:=F j9
lemma k4:((((((((e4 tq 20769 166476 gx 32 32 8 Lj)&&(e4 jn 26214817 638322758 gb 32 32 9 Ll))&&((e4 kc 160432161 606339084 jd ji 0x8618e3 8 Lm)&&(e4 nq 151015808 100704832 jd ji 0x861861 7 Lp)))&&((e4 jp tx wz gx jq 0x21863 8 Lr)&&(e4 kq oz 925702 jd 32 32 8 Lt)))&&((e4 jr os xd jd 32 32 8 Lv)&&(e4 mi oz 2523148 jd 32 32 8 Mb)))&&(((((e4 mz oz 393220 wg 0 0 5 Mh)&&(e4 kq oz 925702 jd 32 32 6 Mi))&&((e4 ks 2147504529 22548653126 gb je 0x22862924 10 Mk)&&(e4 wq 25165873 809762816 kn 0 0 5 Ml)))&&((e4 nl 2165329920 5470167040 gx 2080 2210 7 Mm)&&(e4 xk 16797969 335610948 jd jq 0x218e3 8 Mo)))&&((e4 jr os xd jd 2080 2275 8 Mq)&&(e4 uj 25166001 843844674 gw ji 0x8a28a0 9 My))))&&(((((e4 lh xn xr gb 2080 2144 8 Jq)&&(e4 lh xn xr gb ji 0x8228a2 8 Jr))&&((e4 lk os vc gw 2080 2275 8 Ny)&&(e4 vn 2299527185 31514689550 jz 32 32 10 Oe)))&&((e4 uy 2291138608 65337294862 jz 32 32 10 Of)&&(e4 vt 16797713 22884188164 gx 32 34 7 Oj)))&&((e4 xi 150999057 309174282 iz 32 32 8 Ok)&&(e4 uq 134234496 100704782 0xffffffff 32 32 7 Op))))&&(((((e4 wu th 573308938 gx 32 32 7 Ow)&&(e4 jk 159387776 573483584 iz ji 0x8a28a3 10 Pm))&&((e4 jp tx wz gx iy 0x924921922 9 Pu)&&(e4 vh tx 40332820484 jw 32 32 10 Pv)))&&((e4 mu 9457953 39728842820 jw 32 32 10 Px)&&(e4 vq 2148553105 22553633862 gf jq 0x248e2 11 Qm)))&&((e4 ny 2299547648 14062231552 gw je 0x218648a4 9 Rc)&&(e4 10119590 9453984 665606 jd ji 0x8638e3 8 Re))))=AC:=by decide +kernel
abbrev oY:=I k4
abbrev pB:=G k4
abbrev pC:=H k4
abbrev pD:=F k4
lemma J9:((((e4 xm 152064001 103587854 gw 32 32 9 Rf)&&((e4 vw 2298499073 14059347982 gw ji 0x8a38e3 8 Rh)&&(e4 ri 160452864 606505536 gb je 0x218a28a1 9 Rk)))&&(e4 ve 2173718945 40366909510 tj 32 32 12 Rm))&&((e4 vu 2299527553 14062191182 gn 32 32 10 Rt)&&(e4 lk os vc gw 2080 2210 7 Rz)))=AC:=by decide +kernel
lemma b4:(((((((k8 ik ry pa gj)&&((k8 ip ti s6 iz)&&(k8 it sc py gx)))&&((k8 jb rm rk il)&&(k8 gk mo ln gb)))&&((k8 gy oo oe ig)&&(k8 gp rr tm ig)))&&((((k8 jo 9457713 4653060 gx)&&((k8 im oy pc gc)&&(k8 gu se ph gb)))&&((k8 gq li la gf)&&(k8 gm mg lc gb)))&&((k8 ia md s8 gb)&&(k8 ie sd pe nf))))&&((((k8 gr mb lr gj)&&((k8 ii oq og gw)&&(k8 iv sf pb gf)))&&((k8 iq rn re gc)&&(k8 b7 io ja fu)))&&((k8 ir rx pd gn)&&(k8 gv ns mv gc))))&&((((k8 jm uv ui jw)&&((k8 iw sg pk gb)&&(k8 gz ma lw gf)))&&((k8 ix rz pw gn)&&(k8 jc sw rl gc)))&&((k8 ic nr mr ij)&&(k8 jh md sp gn))))=AC:=by decide +kernel
abbrev q23:=H (G b4)
abbrev q24:=H b4
abbrev q27:=I b4
abbrev q2a:=F b4
abbrev q2i:=G (G b4)
abbrev q2r:=O (G q2a)
abbrev kT:=F (G b4)
abbrev kU:=F q27
abbrev kW:=H q27
abbrev iG:=H q24
abbrev lI:=G q24
abbrev lK:=F q24
abbrev lO:=N (F q2a)
abbrev lU:=O q23
abbrev lV:=N q23
abbrev lX:=H q2a
abbrev mB:=G q27
abbrev mM:=I q24
abbrev mW:=N q2i
abbrev nV:=N (G q2a)
abbrev oZ:=O kW
abbrev pA:=O kU
abbrev pH:=O iG
abbrev pJ:=O (F q2a)
abbrev pN:=N kU
abbrev pO:=N lI
abbrev pP:=O lK
abbrev pT:=I q27
abbrev pV:=O q2i
abbrev pX:=N kW
abbrev pY:=N iG
abbrev pZ:=O lX
abbrev qA:=N mB
abbrev qB:=O mB
abbrev qD:=I (G b4)
abbrev qF:=N kT
abbrev qI:=O kT
abbrev qL:=N lK
abbrev qO:=N lX
abbrev qP:=O lI
abbrev qS:=I q2a
lemma f3:((((((((((b3 ik 32 33 12 Wp)&&(b3 ik 32 32 12 Ws))&&(b3 ik 32 32 12 Wx))&&(b3 ip 32 33 9 Wz))&&((((b3 ip 32 32 9 Xb)&&(b3 ip 32 33 9 Xc))&&(b3 ip 32 33 9 Xd))&&(b3 ip ji 0x8a48a4 9 Xf)))&&((((b3 it 2080 2209 8 Kl)&&(b3 it 32 32 8 Km))&&(b3 it 32 32 8 Kn))&&(b3 it 32 32 8 Jo)))&&((((b3 it 2080 2209 8 Jp)&&(b3 ik iy 0x9228e38a3 12 It))&&(b3 ik 0x20820820820820820 0x228e39678e59e28e7 12 Iu))&&(b3 jb 32 34 12 Ky)))&&(((((((b3 jb 32 34 12 Kz)&&(b3 jb 32 33 12 La))&&(b3 jb 32 32 12 Lf))&&(b3 jb 32 33 12 Lg))&&((((b3 gk 32 32 9 Lk)&&(b3 gk 32 32 9 Ln))&&(b3 gk 32 32 9 Lo))&&(b3 gk je 0x22921924 9 Lq)))&&((((b3 gy jq 0x208a2 9 Ls)&&(b3 gp 32 32 9 Lu))&&(b3 gp 32 32 9 Lw))&&(b3 gp 32 33 9 Lx)))&&((((b3 gp jq 0x22923 9 Ly)&&(b3 jo 32 32 8 Jl))&&(b3 jo ji 0x8638e3 8 Jm))&&(b3 gp 32 32 9 Lz))))&&(((((((b3 gp 32 32 9 Ma)&&(b3 gy 32 32 9 Mc))&&(b3 gy 32 32 9 Md))&&(b3 gy 32 33 9 Me))&&((((b3 gy iy 0x8a1924923 9 Mf)&&(b3 gy je 0x208a2924 9 Mg))&&(b3 gp jf 0x9249249228e1 9 Iq))&&(b3 gp jf 0x8a38e38638e1 9 Ir)))&&((((b3 jb 0x820820820820820 0x8a78a28a29a78a6 12 Mj)&&(b3 im jl 0x258e39229a6 11 Mn))&&(b3 gu 32 32 9 Mp))&&(b3 gu 32 32 9 Mr)))&&((((b3 gu 32 33 9 Ms)&&(b3 gu 32 33 9 Mt))&&(b3 gu ji 0x8a4923 9 Mu))&&(b3 gq 2080 2080 10 Mv))))&&(((((((b3 gq 2080 2080 10 Mw)&&(b3 gq 2080 2145 10 Mx))&&(b3 gq 32 32 10 Mz))&&(b3 gm 32 33 9 Na))&&((((b3 gm 32 33 9 Nb)&&(b3 gm 32 32 9 Nc))&&(b3 gm ji 0x8a2920 9 Nd))&&(b3 gm iy 0x922924922 9 Nf)))&&((((b3 gq 32 32 10 Ng)&&(b3 gq 32 32 10 Nh))&&(b3 gq 32 32 10 Ni))&&(b3 gq 32 33 10 Nj)))&&((((b3 ia 32 32 9 Nk)&&(b3 ia 32 32 9 Nl))&&(b3 ia 32 32 9 Nm))&&(b3 ia ji 0x8e3864 9 Nn))))=AC:=by decide +kernel
abbrev kY:=I f3
abbrev kZ:=G f3
abbrev lA:=H f3
abbrev lC:=F f3
lemma f4:((((((((((b3 gq 32 32 10 No)&&(b3 gm 32 32 8 Np))&&(b3 gm 2080 2209 8 Nq))&&(b3 gm iy 0x8618e38e3 8 Nr))&&((((b3 gm 32 33 8 Ns)&&(b3 gm 32 32 8 Nu))&&(b3 gm je 0x238a28a2 8 Nv))&&(b3 gq kl 0x8648e58a2861924923 10 Nw)))&&((((b3 jo jq 0x228a1 7 Nx)&&(b3 ie 32 33 9 Nz))&&(b3 ie 32 33 9 Oa))&&(b3 ie 32 33 9 Ob)))&&((((b3 ie jf 0x924924924924 9 Oc)&&(b3 ie je 0x24924924 9 Od))&&(b3 gr 32 32 10 Og))&&(b3 gr 32 34 10 Oh)))&&(((((((b3 gr 2080 2276 10 Oi)&&(b3 gr 32 33 10 Ol))&&(b3 gr 32 34 10 Om))&&(b3 gr 0 0 10 On))&&((((b3 gr 32 32 10 Oo)&&(b3 ii 32 32 8 Oq))&&(b3 ii jq 0x23862 8 Os))&&(b3 ii 32 32 8 Ot)))&&((((b3 ii 32 32 8 Ou)&&(b3 ii 32 34 8 Ov))&&(b3 ii 32 32 8 Ox))&&(b3 ii jq 0x218a2 8 Oy)))&&((((b3 gr 32 32 10 Jn)&&(b3 gr 32 32 10 Jv))&&(b3 gr jq 0x24921 10 Jw))&&(b3 iv 32 34 10 Oz))))&&(((((((b3 iv 32 34 10 Pa)&&(b3 iv 32 33 10 Pb))&&(b3 iv 32 34 10 Pc))&&(b3 iv jl 0x25964864862 10 Pd))&&((((b3 im 2080 2144 10 Pe)&&(b3 im je 0x258a18e2 10 Iz))&&(b3 im 32 32 10 Ja))&&(b3 im 2080 2080 10 Pf)))&&((((b3 im 32 33 10 Jb)&&(b3 im 32 32 10 Jc))&&(b3 im jl 0x228e4864922 10 Jd))&&(b3 im 32 32 10 Je)))&&((((b3 iq 2080 2081 10 Pg)&&(b3 iq 2080 2145 10 Ph))&&(b3 iq 2080 2080 10 Pi))&&(b3 iq 2080 2080 10 Pj))))&&(((((((b3 iq iy 0x8a58e4861 10 Iv)&&(b3 iq 32 32 10 Iw))&&(b3 b7 ib sk 14 Pk))&&(b3 ir jf 0x9269a68e38e6 11 Pl))&&((((b3 ir 32 32 11 Pn)&&(b3 ir iy 0x9238e39a6 11 Po))&&(b3 ir 32 32 11 Pp))&&(b3 ir kl 0x8618a49a69a68e29a6 11 Pq)))&&((((b3 ia jq 0x228a2 10 Pr)&&(b3 gv 32 32 11 Ps))&&(b3 gv 32 32 11 Pt))&&(b3 gv 32 32 11 Pw)))&&((((b3 gv 32 32 11 Py)&&(b3 jm 32 32 9 Pz))&&(b3 jm 32 32 9 Qa))&&(b3 jm 32 32 9 Qb))))=AC:=by decide +kernel
abbrev lD:=I f4
abbrev lE:=G f4
abbrev gU:=F f4
abbrev gV:=H f4
lemma g0:((((((((b3 jm jq 0x218a4 9 Qc)&&((b3 iw 32 33 9 Qd)&&(b3 iw 32 32 9 Qe)))&&((b3 iw 32 33 9 Qf)&&((b3 iw 32 33 9 Qg)&&(b3 iw iy 0x9219238a4 9 Qh))))&&((b3 gv we wd 11 Qi)&&((b3 gy iy 0x863963921 10 Qj)&&(b3 b7 mf 0x28a249259a7924 14 Qk))))&&((((b3 gq mf 0x248e39248e69a6 11 Ql)&&(b3 gk 32 33 9 Qn))&&(b3 gk 32 32 9 Qo))&&(b3 gk 32 33 9 Qp)))&&(((((b3 gk ji 0x8628a4 9 Qq)&&((b3 gz 2080 2080 10 Qr)&&(b3 gz 2080 2080 10 Qs)))&&((((b3 gz 2080 2145 10 Qt)&&(b3 gz 32 33 10 Qu))&&(b3 gz 32 33 10 Qv))&&(b3 gz 32 33 10 Qw)))&&((b3 gz 32 33 10 Qx)&&((b3 gz 32 33 10 Qy)&&(b3 gz 32 32 10 Ix))))&&((((b3 gz kl 0x8a4924862921924922 10 Iy)&&(b3 b7 jl 0x24925965963 14 Qz))&&(b3 ix 32 34 10 Ra))&&(b3 ix 32 33 10 Rb))))&&(((((b3 ix 32 32 10 Rd)&&((b3 ix 32 32 10 Rg)&&(b3 ix jf 0x862962965964 10 Ri)))&&((b3 b7 iy 0x8e5924924 14 Rj)&&((b3 b7 mf 0x28924925965924 14 Rl)&&(b3 b7 jf 0x9249659268e4 14 Rn))))&&((b3 b7 jl 0x239659a5924 14 Ro)&&((b3 gv je 0x218628e2 10 Jj)&&(b3 gv 32 32 10 Jk))))&&((((b3 jc 2080 2080 10 Rp)&&(b3 jc 2080 2145 10 Rq))&&(b3 jc 2080 2080 10 Rr))&&(b3 jc 2080 2145 10 Rs))))&&(((((b3 jc 32 32 10 Jh)&&((b3 jc 32 32 10 Ji)&&(b3 ic 2080 2082 11 Ru)))&&((((b3 ic 2080 2145 11 Rv)&&(b3 ic 2080 2210 11 Rw))&&(b3 ic 2080 2146 11 Rx))&&(b3 ic 2080 2145 11 Ry)))&&((b3 ic 32 34 11 Jf)&&((b3 ic 32 32 11 Jg)&&(b3 jh 2080 2080 9 Is))))&&((((b3 jh 32 31 9 Ju)&&(b3 jh 32 32 9 Jx))&&(b3 jh jf 0x8228a3864923 9 Jy))&&(b3 b7 gg nh 14 Ip))))=AC:=by decide +kernel
abbrev lP:=G g0
abbrev lQ:=F g0
abbrev lY:=I g0
abbrev lZ:=H g0
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 s7 16777472 603981888 255 0 0 4 [] Xt dw)&&(a5 tc 135266320 341835788 wg 0 0 7 [] Wm ep))&&(a5 ju 135266688 103285248 kn 32 33 6 [] Wn ec))&&(a5 ik ry pa gj 32 33 12 [] Wp fa))&&((((a5 xh xo 309175882 jz 32 32 11 [] Wr eu)&&(a5 ik ry pa gj 32 32 12 [fw] Ws fd))&&(a5 xf 25169920 537264128 511 0 0 4 [] Wt dy))&&(a5 lz 150999168 33595968 kn 0 0 5 [] Wu a3)))&&((((a5 ux 2291154944 65337532416 xw 32 32 11 [] Ww fp)&&(a5 ik ry pa gj 32 32 12 [fw,gl] Wx fj))&&(a5 mj 1048961 786502 kn 32 34 7 [] Wy ef))&&(a5 lu xp wy gx 32 32 8 [] Js es)))&&((((a5 lu xp wy gx 2080 2145 8 [fw] Jt dv)&&(a5 ip ti s6 iz 32 33 9 [] Wz es))&&(a5 nj 134234144 637706254 xt 32 32 8 [] Xa ei))&&(a5 ip ti s6 iz 32 32 9 [fw] Xb fb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 ip ti s6 iz 32 33 9 [fv,fw] Xc ff)&&(a5 ip ti s6 iz 32 33 9 [fv,fy,fw] Xd ez))&&(a5 ni 25165952 843844672 xt 0 0 6 [] Xe dv))&&(a5 it sc py gx 2080 2209 8 [] Kl fr))&&((((a5 it sc py gx 32 32 8 [4032] Km fa)&&(a5 it sc py gx 32 32 8 [4032,gi] Kn fm))&&(a5 it sc py gx 32 32 8 [4032,fz,gi] Jo es))&&(a5 it sc py gx 2080 2209 8 [4032,fz,ga,gi] Jp ec)))&&((((a5 va 9437232 55838769156 kn 0 0 4 [] Ko a3)&&(a5 wi 16797952 67108928 255 0 0 4 [] Kq dv))&&(a5 ts 9437568 526336 255 0 0 4 [] Kp dy))&&(a5 ly 151015680 67142208 kn 2080 2145 6 [] Ku dv)))&&((((a5 sr th 44562645000 gx 32 32 7 [] Nt ea)&&(a5 ik ry pa gj iy 0x9228e38a3 12 [fx,fw,gl] It fq))&&(a5 jy th 539230216 kn 2080 2145 6 [] Kr ef))&&(a5 mz oz 393220 wg 2080 2210 7 [] Ks ef)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 wn 9437600 2624014 gx 32 32 7 [] Kv dx)&&(a5 me 16798080 100671552 kn 0 0 5 [] Kw a3))&&(a5 jb rm rk il 32 34 12 [] Ky ex))&&(a5 jb rm rk il 32 34 12 [63] Kz et))&&((((a5 jb rm rk il 32 33 12 [63,fz] La fo)&&(a5 tv 20881 74822 jd jq 0x238a1 8 [] Lb en))&&(a5 tq 20769 166476 gx 0 0 7 [] Lc ek))&&(a5 jb rm rk il 32 32 12 [63,4032,fz] Lf em)))&&((((a5 jb rm rk il 32 33 12 [63,4032,gh,fz] Lg ez)&&(a5 kz 16798080 637675584 gx 32 32 6 [] Lh a3))&&(a5 wh 20753 66628 kn 2080 2210 7 [] Li ei))&&(a5 tq 20769 166476 gx 32 32 8 [] Lj ei)))&&((((a5 gk mo ln gb 32 32 9 [] Lk ej)&&(a5 jn 26214817 638322758 gb 32 32 9 [] Ll dv))&&(a5 kc 160432161 606339084 jd ji 0x8618e3 8 [] Lm ef))&&(a5 gk mo ln gb 32 32 9 [fv,ft] Ln el)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a5 gk mo ln gb 32 32 9 [fv,fy,ft] Lo eh)&&(a5 nq 151015808 100704832 jd ji 0x861861 7 [] Lp a3))&&(a5 gk mo ln gb je 0x22921924 9 [fx,fv,fy,ft] Lq du))&&(a5 jp tx wz gx jq 0x21863 8 [] Lr dy))&&((((a5 gy oo oe ig jq 0x208a2 9 [] Ls dy)&&(a5 kq oz 925702 jd 32 32 8 [] Lt ef))&&(a5 gp rr tm ig 32 32 9 [63] Lu eh))&&(a5 jr os xd jd 32 32 8 [] Lv ek)))&&((((a5 gp rr tm ig 32 32 9 [63,gh] Lw ew)&&(a5 gp rr tm ig 32 33 9 [63,4032,gh] Lx fe))&&(a5 gp rr tm ig jq 0x22923 9 [63,4032,gh,fz] Ly dw))&&(a5 jo 9457713 4653060 gx 32 32 8 [] Jl ef)))&&((((a5 gp rr tm ig 32 32 9 [] Lz ed)&&(a5 gp rr tm ig 32 32 9 [] Ma eb))&&(a5 mi oz 2523148 jd 32 32 8 [] Mb ef))&&(a5 gy oo oe ig 32 32 9 [fw] Mc ef)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a5 gy oo oe ig 32 32 9 [fx,fw] Md ex)&&(a5 gy oo oe ig 32 33 9 [fx,fw,ft] Me ei))&&(a5 mz oz 393220 wg 0 0 5 [] Mh a3))&&(a5 kq oz 925702 jd 32 32 6 [] Mi a3))&&((((a5 gy oo oe ig je 0x208a2924 9 [] Mg dv)&&(a5 wq 25165873 809762816 kn 0 0 5 [] Ml dz))&&(a5 nl 2165329920 5470167040 gx 2080 2210 7 [] Mm du))&&(a5 im oy pc gc jl 0x258e39229a6 11 [] Mn eo)))&&((((a5 xk 16797969 335610948 jd jq 0x218e3 8 [] Mo eo)&&(a5 gu se ph gb 32 32 9 [] Mp et))&&(a5 jr os xd jd 2080 2275 8 [] Mq ef))&&(a5 gu se ph gb 32 32 9 [ft] Mr fl)))&&((((a5 gu se ph gb 32 33 9 [fy,ft] Ms er)&&(a5 gu se ph gb 32 33 9 [fv,fy,ft] Mt fe))&&(a5 gq li la gf 2080 2080 10 [] Mv dy))&&(a5 gq li la gf 2080 2080 10 [fz] Mw dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a5 gq li la gf 2080 2145 10 [4032,fz] Mx dv)&&(a5 uj 25166001 843844674 gw ji 0x8a28a0 9 [] My dx))&&(a5 gq li la gf 32 32 10 [4032,fz,ga] Mz ec))&&(a5 gm mg lc gb 32 33 9 [] Na em))&&((((a5 gm mg lc gb 32 33 9 [ft] Nb ej)&&(a5 gm mg lc gb 32 32 9 [fv,ft] Nc el))&&(a5 gm mg lc gb ji 0x8a2920 9 [] Nd dw))&&(a5 gq li la gf 32 32 10 [4032,fz,ga,fw] Ng du)))&&((((a5 gq li la gf 32 32 10 [4032,gh,fz,ga,fw] Nh ea)&&(a5 gq li la gf 32 32 10 [4032,gh,fz,ga,fw,ft] Ni eb))&&(a5 gq li la gf 32 33 10 [4032,gh,fz,ga,fv,fw,ft] Nj dw))&&(a5 ia md s8 gb 32 32 9 [] Nk ef)))&&((((a5 ia md s8 gb 32 32 9 [] Nl dx)&&(a5 ia md s8 gb 32 32 9 [63,4032] Nm eh))&&(a5 gq li la gf 32 32 10 [4032,gh,fz,ga,fx,fv,fw,ft] No ed))&&(a5 gm mg lc gb 32 32 8 [] Np dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a5 gm mg lc gb 2080 2209 8 [4032] Nq dv)&&(a5 gm mg lc gb iy 0x8618e38e3 8 [4032,ga] Nr du))&&(a5 gm mg lc gb 32 33 8 [4032,gh,ga] Ns dw))&&(a5 gm mg lc gb 32 32 8 [4032,gh,ga,fx] Nu dy))&&((((a5 gm mg lc gb je 0x238a28a2 8 [4032,gh,fz,ga,fx] Nv a3)&&(a5 lh xn xr gb 2080 2144 8 [] Jq ec))&&(a5 lh xn xr gb ji 0x8228a2 8 [fw] Jr a3))&&(a5 jo 9457713 4653060 gx jq 0x228a1 7 [] Nx ee)))&&((((a5 lk os vc gw 2080 2275 8 [] Ny ea)&&(a5 ie sd pe nf 32 33 9 [] Nz ek))&&(a5 ie sd pe nf 32 33 9 [fw] Oa em))&&(a5 ie sd pe nf 32 33 9 [fw,ft] Ob ej)))&&((((a5 vn 2299527185 31514689550 jz 32 32 10 [] Oe ee)&&(a5 uy 2291138608 65337294862 jz 32 32 10 [] Of ee))&&(a5 gr mb lr gj 32 32 10 [] Og ek))&&(a5 gr mb lr gj 32 34 10 [fw] Oh em)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a5 vt 16797713 22884188164 gx 32 34 7 [] Oj eo)&&(a5 xi 150999057 309174282 iz 32 32 8 [] Ok eo))&&(a5 gr mb lr gj 32 33 10 [fw,gl,ft] Ol eh))&&(a5 gr mb lr gj 32 34 10 [fx,fw,gl,ft] Om ej))&&((((a5 gr mb lr gj 0 0 10 [fx,fv,fw,gl,ft] On du)&&(a5 gr mb lr gj 32 32 10 [gh] Oo dy))&&(a5 uq 134234496 100704782 0xffffffff 32 32 7 [] Op dv))&&(a5 ii oq og gw 32 32 8 [] Oq eb)))&&((((a5 ii oq og gw jq 0x23862 8 [fv] Os ec)&&(a5 ii oq og gw 32 32 8 [fv,fw] Ot dw))&&(a5 ii oq og gw 32 32 8 [fx,fv,fw] Ou dz))&&(a5 ii oq og gw 32 34 8 [63,fx,fv,fw] Ov dx)))&&((((a5 wu th 573308938 gx 32 32 7 [] Ow ea)&&(a5 ii oq og gw 32 32 8 [63,4032,fx,fv,fw] Ox ea))&&(a5 ii oq og gw jq 0x218a2 8 [63,4032,fx,fv,fw,ft] Oy a3))&&(a5 gr mb lr gj 32 32 10 [gh,fz] Jn dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a5 gr mb lr gj 32 32 10 [4032,gh,fz] Jv dv)&&(a5 gr mb lr gj jq 0x24921 10 [4032,gh,fz,ga] Jw a3))&&(a5 iv sf pb gf 32 34 10 [] Oz fd))&&(a5 iv sf pb gf 32 34 10 [gi] Pa ep))&&((((a5 iv sf pb gf 32 33 10 [fz,gi] Pb eo)&&(a5 iv sf pb gf 32 34 10 [63,fz,gi] Pc en))&&(a5 im oy pc gc 2080 2144 10 [] Pe dz))&&(a5 im oy pc gc 32 32 10 [63,gl] Ja dy)))&&((((a5 im oy pc gc 2080 2080 10 [63,fz] Pf dx)&&(a5 im oy pc gc 32 33 10 [63,4032,fz] Jb en))&&(a5 im oy pc gc 32 32 10 [63,4032,fz,gl] Jc du))&&(a5 im oy pc gc 32 32 10 [63,4032,gh,fz,gl] Je a3)))&&((((a5 iq rn re gc 2080 2081 10 [] Pg dz)&&(a5 iq rn re gc 2080 2145 10 [63] Ph dy))&&(a5 iq rn re gc 2080 2080 10 [63,fz] Pi du))&&(a5 iq rn re gc 2080 2080 10 [63,gh,fz] Pj dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a5 iq rn re gc 32 32 10 [63,gh,fz,ga,gl] Iw a3)&&(a5 ir rx pd gn 32 32 11 [gi] Pn er))&&(a5 ir rx pd gn iy 0x9238e39a6 11 [fz,gi] Po ej))&&(a5 ir rx pd gn 32 32 11 [gh,fz,gi] Pp fb))&&((((a5 ia md s8 gb jq 0x228a2 10 [] Pr ei)&&(a5 gv ns mv gc 32 32 11 [] Ps em))&&(a5 gv ns mv gc 32 32 11 [ft] Pt ej))&&(a5 vh tx 40332820484 jw 32 32 10 [] Pv ef)))&&((((a5 gv ns mv gc 32 32 11 [fv,ft] Pw el)&&(a5 mu 9457953 39728842820 jw 32 32 10 [] Px eh))&&(a5 gv ns mv gc 32 32 11 [fv,fy,ft] Py eh))&&(a5 jm uv ui jw 32 32 9 [] Pz ez)))&&((((a5 jm uv ui jw 32 32 9 [ga] Qa et)&&(a5 jm uv ui jw 32 32 9 [fz,ga] Qb ex))&&(a5 iw sg pk gb 32 33 9 [] Qd ej))&&(a5 iw sg pk gb 32 32 9 [fv] Qe el)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 iw sg pk gb 32 33 9 [fv,fy] Qf eh)&&(a5 iw sg pk gb 32 33 9 [fx,fv,fy] Qg em))&&(a5 vq 2148553105 22553633862 gf jq 0x248e2 11 [] Qm fk))&&(a5 gk mo ln gb 32 33 9 [] Qn fg))&&((((a5 gk mo ln gb 32 32 9 [fv] Qo fh)&&(a5 gk mo ln gb 32 33 9 [fv,fy] Qp ew))&&(a5 gz ma lw gf 2080 2080 10 [] Qr dz))&&(a5 gz ma lw gf 2080 2080 10 [63] Qs dy)))&&((((a5 gz ma lw gf 2080 2145 10 [63,fz] Qt dv)&&(a5 gz ma lw gf 32 33 10 [63,fz,ga] Qu ed))&&(a5 gz ma lw gf 32 33 10 [63,fz,ga,fy] Qv dw))&&(a5 gz ma lw gf 32 33 10 [63,fz,ga,fx,fy] Qw eb)))&&((((a5 gz ma lw gf 32 33 10 [63,fz,ga,fx,fv,fy] Qx ec)&&(a5 gz ma lw gf 32 33 10 [63,fz,ga,fx,fv,fy,fw] Qy dx))&&(a5 gz ma lw gf 32 32 10 [63,4032,fz,ga,fx,fv,fy,fw] Ix ea))&&(a5 ix rz pw gn 32 34 10 [] Ra ek)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 ix rz pw gn 32 33 10 [fw] Rb ej)&&(a5 ny 2299547648 14062231552 gw je 0x218648a4 9 [] Rc eh))&&(a5 ix rz pw gn 32 32 10 [fv,fw] Rd eh))&&(a5 10119590 9453984 665606 jd ji 0x8638e3 8 [] Re et))&&((((a5 xm 152064001 103587854 gw 32 32 9 [] Rf el)&&(a5 ix rz pw gn 32 32 10 [fx,fv,fw] Rg el))&&(a5 vw 2298499073 14059347982 gw ji 0x8a38e3 8 [] Rh du))&&(a5 ri 160452864 606505536 gb je 0x218a28a1 9 [] Rk dv)))&&((((a5 ve 2173718945 40366909510 tj 32 32 12 [] Rm dy)&&(a5 gv ns mv gc je 0x218628e2 10 [] Jj eg))&&(a5 gv ns mv gc 32 32 10 [gi] Jk a3))&&(a5 jc sw rl gc 2080 2080 10 [] Rp ea)))&&((((a5 jc sw rl gc 2080 2145 10 [ft] Rq eb)&&(a5 jc sw rl gc 2080 2080 10 [fv,ft] Rr ed))&&(a5 jc sw rl gc 2080 2145 10 [fv,fy,ft] Rs dw))&&(a5 jc sw rl gc 32 32 10 [fx,fv,fy,ft] Jh dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v0:(((((a5 jc sw rl gc 32 32 10 [ga,fx,fv,fy,ft] Ji a3)&&((a5 vu 2299527553 14062191182 gn 32 32 10 [] Rt eg)&&(a5 ic nr mr ij 2080 2082 11 [] Ru ec)))&&((a5 ic nr mr ij 2080 2145 11 [fw] Rv ea)&&((a5 ic nr mr ij 2080 2210 11 [fw,ft] Rw eb)&&(a5 ic nr mr ij 2080 2146 11 [fv,fw,ft] Rx ed))))&&((a5 ic nr mr ij 2080 2145 11 [fv,fy,fw,ft] Ry dw)&&((a5 lk os vc gw 2080 2210 7 [] Rz a3)&&(a5 ic nr mr ij 32 34 11 [fx,fv,fy,fw,ft] Jf eg))))&&((((a5 ic nr mr ij 32 32 11 [gi,fx,fv,fy,fw,ft] Jg a3)&&(a5 jh md sp gn 2080 2080 9 [] Is ea))&&(a5 jh md sp gn 32 31 9 [ft] Ju dw))&&(a5 jh md sp gn 32 32 9 [fx,ft] Jx ed)))=AC:=by decide +kernel
lemma s0:U s7 dw 4:=e9 (N (I oS)) a4 (I (I q3))
lemma s1:U te ec 4:=Z (N (I mY)) s0
lemma i7:U vm dz 4:=Z (O (I mY)) s1
lemma E2:U lp du 4:=Z (N (G mY)) i7
lemma Z4:U tg dv 4:=Z (O (G mY)) E2
lemma Fu:U uu dv 4:=Z (N (H mY)) Z4
lemma Z5:U pf ed 4:=Z (O (H mY)) Fu
lemma Fv:U su dx 4:=Z (O (F mY)) (Z (N (F mY)) Z5)
lemma Fk:U tc ep 7:=e9 (O (I oS)) a4 (G (I q3))
lemma Y6:U lq ep 7:=Z (N (I mZ)) Fk
lemma Q3:U ms ev 7:=Z (O (I mZ)) Y6
lemma Xg:U oi ev 7:=Z (N (G mZ)) Q3
lemma Xh:U oi eu 7:=Z (O (G mZ)) Fk
lemma Fl:U oj eu 7:=Z (N (H mZ)) Xh
lemma Q4:U ju ec 6:=e9 (N (G oS)) (J s1 a4) (H (I q3))
lemma Fm:U jg ec 6:=Z (N (F mZ)) Q4
lemma Y7:U sn ee 6:=Z (O (F mZ)) Fm
lemma E1:U jg dv 6:=Z (N (I mN)) Fm
lemma q1V:a5 np xq xj iz je 0x238e28a2 10 [] Wo ev=AC:=by decide +kernel
lemma K1:U kd dy 6:=Z (N (H mN)) E1
lemma Y8:U tf dy 6:=Z (O (H mN)) K1
lemma Xi:U 13110450 dx 6:=Z (N (F mN)) Y8
lemma Xj:U xl dx 6:=Z (O (F mN)) Xi
lemma Fn:U 1820 ee 4:=Z (N (G pK)) s0
lemma Xk:U 1690 ee 4:=Z (O (G pK)) Fn
set_option maxHeartbeats 0 in
lemma q1W:a5 td xo 302097994 gw je 0x258e38a3 10 [] Wq eu=AC:=by decide +kernel
lemma Fo:U td eu 10:=e9 (N (H oS)) (J (d5 qQ Xj) (J Fl (J (d5 qQ (Z (N (I pK)) K1)) (J (d5 qQ (Z (O (I pK)) K1)) (J (d5 pS Xk) a4))))) q1W
lemma Xl:U vo fd 11:=Z (N (F pK)) (e9 (O (H oS)) (J Fo a4) (I (G q3)))
lemma Xm:U 1430 ee 4:=Z (N (I nA)) (e9 (N (F oS)) a4 (H (G q3)))
lemma Q5:d6 lz 5:=C9 (O (F oS)) a4 (F (G q3))
set_option maxHeartbeats 0 in
lemma q1X:a5 np xq xj iz jl 0x259629658e2 10 [] Wv eu=AC:=by decide +kernel
lemma Xn:U np eu 10:=e9 (N (I oT)) (J Fl (J (d5 pS Y7) (J (d5 pS Fn) (J (d5 pS Xk) (J Xh (J (d5 qQ (Z (O (F pK)) Fn)) (J (d5 pS Xm) a4))))))) q1X
lemma Xo:U kh fp 10:=Z (O (I nA)) Xn
lemma Fp:U ol ec 4:=Z (O (G nA)) s1
lemma Xp:U wr ec 4:=Z (N (H nA)) Fp
lemma Fs:U xv dw 4:=Z (N (I q21)) Fp
lemma G3:U mj ef 7:=e9 (N (G oT)) (J (d5 q2p Fs) a4) (H (H q3))
lemma Vu:U mq es 7:=Z (N (G q21)) G3
lemma Fq:U lu dv 8:=j7 (c5 fw (O (G q21)) (b6 (O (G oT)) (J Vu a4) (F (H q3))) (c4 q2u (b6 (N (H oT)) (J (Z (N (F nA)) E1) (J (Z (O (F nA)) Y8) a4)) (I (F q3)))))
lemma Q6:U kg dx 8:=Z (O (H q21)) Fq
lemma Fr:U sv eg 8:=Z (N (F q21)) Q6
lemma Y9:U 83220 dz 4:=Z (O (F q21)) Xm
lemma Xq:U jg es 7:=Z (N (I nB)) G3
lemma Z0:U ml ei 7:=Z (O (I nB)) Q3
lemma Q7:U kt ek 7:=Z (N (G nB)) Z0
lemma Q8:U js ek 7:=Z (O (G nB)) Q7
lemma y6:U js ei 7:=Z (N (H nB)) Q8
lemma G4:U mm du 4:=Z (N (I mO)) E2
lemma Xr:U ni dv 6:=e9 (N (F oT)) a4 (H (I q4))
lemma Ft:U nj dv 6:=Z (O (I mO)) Xr
set_option maxHeartbeats 0 in
lemma q1Y:a5 ip ti s6 iz ji 0x8a48a4 9 [fv,fy,fw,ft] Xf dv=AC:=by decide +kernel
lemma Z1:U ip dv 9:=j7 (c5 fw (O (G q21)) (b6 (b5 qA (F (I kY))) (J Xq a4) (G (F q3))) (c4 q2u (c5 fv (N (F mO)) (b6 (b5 qA (I (G kY))) (J (Z (O (H nB)) (e9 (O (H oT)) (J y6 a4) (H (F q3)))) a4) (F (F q3))) (c4 (O (F mO)) (c5 fy (N (H mO)) (b6 (b5 qA (G (G kY))) (J (Z (N (F nB)) y6) a4) (I (I q4))) (c4 (O (H mO)) (c5 ft (N (G mO)) (b6 (b5 qA (H (G kY))) (J (Z (O (F nB)) y6) a4) (G (I q4))) (c4 (O (G mO)) (b6 (b5 qA (F (G kY))) (J Z4 (J E1 (J Fu (J Ft a4)))) q1Y)))))))))
lemma Q9:U jk ea 9:=Z (O (I oU)) (Z (N (I oU)) Z1)
lemma Z2:U jx eg 9:=Z (N (G oU)) Q9
lemma Xs:U wm du 4:=Z (O (G oU)) Y9
lemma Z3:U rv eb 4:=Z (N (F oU)) (Z (O (H oU)) Xp)
lemma V5:U ra eb 4:=Z (O (F oU)) Z3
lemma Sa:U vk eg 8:=Z (O (I nX)) Q6
lemma O9:d6 ju 5:=d9 (Z (N (H nX)) (c7 Q5))
lemma Fe:d6 15267267456 5:=d9 (Z (O (H nX)) (c7 O9))
lemma Vt:U ju es 7:=Z (O (I oV)) G3
lemma Sb:U it ec 8:=j7 (c5 4032 (N (I nY)) (b6 (b5 qB (I (H kY))) (J (d5 (N (F nX)) Q4) (J (d4 3581 Fe) a4)) (F (I q4))) (c4 (O (I nY)) (c5 gi (N (F oV)) (b6 (b5 qB (G (H kY))) (J (Z (O (F nX)) Fk) a4) (I (G q4))) (c4 (O (F oV)) (c5 fz (N (H oV)) (b6 (b5 qB (H (H kY))) (J (Z (N (I oV)) Z0) a4) (G (G q4))) (c4 (O (H oV)) (c5 ga (N (G oV)) (b6 (b5 qB (F (H kY))) (J Vt a4) (H (G q4))) (c4 (O (G oV)) (b6 (b5 qB (I (F kY))) (J Q4 (J (d4 3583 Fe) a4)) (F (G q4)))))))))))
lemma J0:U kf dv 8:=Z (N (G nY)) Sb
lemma Cv:U ko dv 8:=Z (O (G nY)) J0
lemma Sc:U lv dx 8:=Z (N (H nY)) Cv
lemma Cw:U ky dx 8:=Z (O (H nY)) Sc
lemma V6:U ta dy 8:=Z (N (F nY)) Cw
lemma Cx:U sq eg 8:=Z (N (I nC)) Cw
lemma Sd:U nv eg 9:=Z (O (I nC)) Z2
lemma V7:d6 pv 4:=d9 (Z (O (G nC)) (c7 (d9 (Z (N (G nC)) (c7 (C9 (O (F oT)) a4 (I (H q4))))))))
lemma Se:d6 wv 4:=d9 (Z (N (H nC)) (c7 V7))
lemma Sh:U wi dv 4:=e9 (N (I oW)) a4 (G (H q4))
lemma V9:U ts dy 4:=e9 (O (I oW)) a4 (H (H q4))
lemma O0:U kp dv 4:=Z (O (H nC)) V9
lemma W1:U ly dv 6:=e9 (N (G oW)) (J Sh (J O0 a4)) (F (H q4))
lemma Df:U lf dy 6:=Z (N (F nC)) W1
lemma O7:U lf dw 6:=Z (O (F nC)) Df
lemma X4:U jy ea 6:=Z (N (I oG)) O7
lemma Uq:U sr ea 7:=e9 (O (G oW)) (J X4 a4) (I (F q4))
set_option maxHeartbeats 0 in
lemma fP:a5 ik ry pa gj 0x20820820820820820 0x228e39678e59e28e7 12 [fx,fw,gl,ft] Iu eg=AC:=by decide +kernel
lemma V8:U ik eg 12:=j7 (c5 fw (O (I iB)) (b6 (b5 pT (I (I kY))) (J (Z (O (G mN)) (e9 (O (G oS)) (J Q3 (J Xg (J (Z (O (H mZ)) Fl) (J (d5 (O (I mN)) Y7) (J (d5 (N (G mN)) E1) a4))))) q1V)) a4) (F (I q3))) (c4 q2u (c5 gl (O (F oG)) (b6 (b5 pT (G (I kY))) (J Xl a4) (G (G q3))) (c4 (N (I iB)) (c5 fx (O (H oG)) (b6 (b5 pT (H (I kY))) (J (Z (N (G nA)) (e9 (O (I oT)) (J Xo a4) (I (H q3)))) a4) (G (H q3))) (c4 (N (F oG)) (c5 ft (O (G oG)) (b6 (b5 pT (G (F kY))) (J (d5 kV Fr) (J (d5 kV Z2) (J (d5 kV Sa) (J (d5 kV Cx) (J (d5 kV Sd) (J (d5 (N (G oG)) Uq) a4)))))) (G (F q4))) (c4 (N (H oG)) (b6 (b5 pT (H (F kY))) (J (Z (O (H nA)) Xp) (J Fr (J Z2 (J (Z (N (H oU)) Xs) (J (Z (N (I nX)) K1) (J Sa (J (Z (N (G nX)) i7) (J (Z (O (G nX)) Q4) (J (Z (O (F nY)) V6) (J Cx (J Sd a4))))))))))) fP)))))))))
lemma Sf:U rh ez 10:=Z (O (G iB)) Fo
lemma J1:U rf dz 4:=Z (O (H iB)) O0
lemma O1:U ke dz 4:=Z (N (F iB)) J1
lemma Sg:U ke dv 4:=Z (O (F iB)) O1
lemma Cy:U ku ea 4:=Z (N (I iC)) Sg
lemma O2:U ku dw 4:=Z (O (I iC)) Cy
lemma Cz:U 20805 dw 4:=Z (N (G iC)) O2
lemma O3:U oa du 4:=Z (O (G iC)) Cz
lemma Da:U ku du 4:=Z (N (H iC)) Sh
lemma Db:U rq dz 4:=Z (O (H iC)) Da
lemma Dc:U ke ea 4:=Z (N (F iC)) Db
lemma O4:U tu dw 4:=Z (O (F iC)) Dc
lemma O5:U tw du 4:=Z (N (I q2s)) Z5
lemma Dd:U um dw 4:=Z (O (I q2s)) O2
lemma De:U jy ef 6:=e9 (N (H oW)) (J (d5 q2p Dd) (J (d5 mC O1) a4)) (H (F q4))
lemma O6:U mz ef 7:=e9 (O (H oW)) (J (d5 q2p O2) (J (d5 q2p O4) a4)) (F (F q4))
lemma Si:U mz eh 7:=Z (N (H q2s)) O6
lemma W8:U kp du 4:=Z (O (H q2s)) O0
lemma F9:U nd du 4:=Z (N (F q2s)) W8
set_option maxHeartbeats 0 in
lemma jD:a5 lj 9457953 395332 gx jl 0x24862924924 9 [] Kt eh=AC:=by decide +kernel
lemma W0:U lj eh 9:=e9 (N (F oW)) (J (d5 mD O3) (J (d5 pM O2) (J (d5 pM Cz) (J (d5 mD O5) (J (Z (O (G q2s)) De) (J Si (J (d5 mD F9) a4))))))) jD
lemma Sj:U lj et 9:=Z (O (I lR)) W0
lemma Sk:U s3 dx 6:=Z (O (G lR)) O7
lemma Sl:U wn dx 7:=e9 (O (F oW)) (J Sk a4) (I (I q5))
lemma Dg:U ul dv 7:=Z (N (H lR)) Sl
lemma Dh:d6 ut 5:=d9 (Z (N (F lR)) (c7 Q5))
lemma Di:d6 ur 5:=d9 (Z (O (F lR)) (c7 Dh))
lemma W2:d6 me 5:=C9 (N (I oX)) a4 (G (I q5))
lemma Sm:d6 ld 5:=d9 (Z (N (I iD)) (c7 W2))
lemma Dj:d6 jv 5:=d9 (Z (O (I iD)) (c7 Sm))
lemma Sn:d6 ly 5:=d9 (Z (N (G iD)) (c7 Dj))
set_option maxHeartbeats 0 in
lemma jE:a5 oh 151015697 335644236 gb jq 0x228a2 10 [] Kx ev=AC:=by decide +kernel
lemma So:U oh ev 10:=e9 (O (I oX)) (J Xg (J Q3 (J (d5 (N (G mN)) (Z (O (H lR)) Dg)) a4))) jE
lemma Dk:U gm fo 10:=Z (O (G iD)) So
lemma Sp:U gu em 10:=Z (N (H iD)) Dk
lemma Sq:U jp ex 9:=Z (O (F iD)) W0
lemma J2:d6 kk 5:=d9 (Z (O (I nD)) (c7 Q5))
lemma W3:d6 pp 5:=d9 (Z (N (G nD)) (c7 J2))
lemma y3:d6 nt 5:=d9 (Z (O (G nD)) (c7 W3))
lemma W4:U tz ee 4:=Z (N (H nD)) O4
lemma O8:U rf ee 4:=Z (O (H nD)) W4
lemma Dl:U uo ee 6:=Z (O (F nD)) Ft
lemma Dm:U tv en 8:=e9 (N (G oX)) (J (d5 nZ Y7) (J (d4 3067 y3) (J (d5 nZ O8) a4))) (G (G q5))
lemma Sr:U tq ek 7:=e9 (O (G oX)) a4 (H (G q5))
set_option maxHeartbeats 0 in
lemma jF:a5 195567 20897 174670 0x3fffffffffffff 2080 2145 9 [] Ld ek=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jG:a5 lg 151015825 369206862 gf iy 0x8629239a5 11 [] Le en=AC:=by decide +kernel
lemma Dn:U lg en 11:=e9 (O (H oX)) (J (d4 3067 y3) (J (d5 nZ O8) (J (Z (N (F nD)) Q3) (J (d5 nZ Dl) (J Dm (J (Z (N (G lF)) (e9 (N (H oX)) (J Sr (J (Z (O (I lF)) Sr) a4)) jF)) a4)))))) jG
lemma P0:d6 lx 5:=d9 (Z (N (H lF)) (c7 O9))
lemma Do:d6 nm 5:=d9 (Z (O (H lF)) (c7 P0))
lemma W5:U ip ea 9:=Z (N (F lF)) Z1
lemma Ss:U rq ea 4:=Z (O (F lF)) Cy
lemma W6:d6 ty 5:=d9 (Z (N (I mP)) (c7 Dj))
lemma Dp:d6 xu 5:=d9 (Z (O (I mP)) (c7 W6))
lemma J3:d6 kz 6:=C9 (N (F oX)) (J W2 a4) (G (H q5))
lemma Dq:U uw ei 7:=Z (O (G mP)) (e9 (O (F oX)) (J (d5 (N (G mP)) J1) (J (d5 (N (G mP)) Y9) a4)) (H (H q5)))
lemma Su:U jn dv 9:=e9 (O (I oY)) (J J0 a4) (G (F q5))
lemma Sv:U gk ea 9:=Z (O (H mP)) Su
lemma W7:U kc ef 8:=e9 (N (G oY)) (J (d5 q2p O4) (J (d5 mC O1) (J (d5 q2p O7) (J De a4)))) (H (F q5))
lemma Dr:d6 so 5:=d9 (Z (O (I nE)) (c7 W3))
lemma P1:U 29120 du 4:=Z (N (G nE)) V9
lemma P2:d6 ro 5:=d9 (Z (O (G nE)) (c7 P0))
lemma Sw:d6 jg 5:=d9 (Z (N (H nE)) (c7 P2))
lemma J4:d6 nq 7:=C9 (O (G oY)) (J Q5 (J W2 (J Sw (J Sn a4)))) (G (I q6))
lemma Ds:d6 tv 7:=d9 (Z (O (H nE)) (c7 J4))
lemma Dt:d6 sh 7:=d9 (Z (N (F nE)) (c7 Ds))
lemma P3:U ou du 4:=Z (O (F nE)) G4
lemma Sx:U s3 ea 6:=Z (N (I q1Z)) Sk
lemma Sy:U wl du 6:=Z (O (I q1Z)) Sx
lemma Du:U gk du 9:=j7 (c5 fv oH (b6 (b5 oZ (I (G kZ))) (J (Z (N (H mP)) (e9 (N (I oY)) (J Dq a4) (F (H q5)))) a4) (I (F q5))) (c4 qR (c5 ft mE (w9 [fv] (d5 (N (F mP)) Sv)) (c4 (O (F q1Z)) (c5 fy mF (b6 (b5 oZ (G (G kZ))) (J (Z (O (F mP)) W7) a4) (F (F q5))) (c4 pI (c5 fx pU (b6 (b5 oZ (H (G kZ))) (J (Z (N (I nE)) W7) a4) (I (I q6))) (c4 qC (b6 (b5 oZ (F (G kZ))) (J P1 (J O3 (J (d4 4091 Dt) (J P3 (J Sy a4))))) (H (I q6)))))))))))
lemma Dv:U jn dy 9:=Z (N (G pL)) Du
lemma Sz:U jn ea 9:=Z (O (G pL)) Dv
lemma Ta:U nd dy 4:=Z (N (H pL)) F9
lemma Tb:U jp dy 8:=e9 (N (H oY)) (J Ta (J (Z (O (H pL)) Df) (J Df a4))) (F (I q6))
lemma Tc:U gp dz 9:=Z (N (F pL)) (e9 (b5 pN (I (H kZ))) (J Y8 (J K1 (J Tb a4))) (I (G q6)))
lemma Td:U kq ef 8:=e9 (O (H oY)) (J O6 a4) (G (G q6))
lemma Te:U ru fe 7:=Z (O (I nF)) Q8
lemma W9:d6 wf 5:=d9 (Z (N (G nF)) (c7 y3))
lemma Dw:U ld dw 6:=Z (O (G nF)) O7
lemma Tf:U me dw 6:=Z (N (H nF)) Dw
lemma Tg:U vp dw 6:=Z (O (H nF)) Tf
lemma Tu:d6 mj 5:=d9 (Z (O (F nF)) (c7 (d9 (Z (N (F nF)) (c7 y3)))))
lemma Th:V gp dw 9 []:=c5 63 (N (F kR)) (w9 [] (d5 mC Tc)) (c4 mQ (c5 gh (N (H kR)) (b6 (b5 pA (G (H kZ))) (J (Z (O (F pL)) Td) a4) (H (G q6))) (c4 (O (H kR)) (c5 4032 (N (G kR)) (b6 (b5 pA (H (H kZ))) (J (Z (N (I nF)) (e9 (N (F oY)) (J Q8 a4) (F (G q6)))) a4) (I (H q6))) (c4 (O (G kR)) (c5 fz (N (I kR)) (b6 (b5 pA (F (H kZ))) (J Te a4) (G (H q6))) (c4 (O (I kR)) (b6 (b5 pA (I (F kZ))) (J (d4 4031 W9) (J Fs (J Tg a4))) (H (H q6))))))))))
lemma Dx:U gp ea 9:=Z (N (I mG)) (j7 Th)
lemma X0:U oa dz 4:=Z (O (I mG)) J1
lemma Dy:U wh dz 6:=Z (N (G mG)) W1
lemma Ti:U mh dz 6:=Z (O (G mG)) Dy
set_option maxHeartbeats 0 in
lemma fU:a5 jo 9457713 4653060 gx ji 0x8638e3 8 [fx] Jm dz=AC:=by decide +kernel
lemma J5:U jo dz 8:=j7 (c5 fx (N (H mG)) (b6 (b5 qD (G (F kZ))) (J O6 a4) (F (H q6))) (c4 (O (H mG)) (b6 (b5 qD (H (F kZ))) (J J1 (J X0 (J Db (J Ti a4)))) fU)))
lemma Dz:U lj ed 8:=Z (N (F mG)) J5
lemma Tj:U gp ed 9:=e9 (b5 pA (F (F kZ))) (J Dz a4) (I (F q6))
lemma Ea:U rt eb 8:=Z (O (F mG)) J0
lemma Tk:U gp eb 9:=e9 (b5 pA (I (I lA))) (J Ea a4) (G (F q6))
lemma Tl:U mi ef 8:=e9 (O (F oY)) (J O6 a4) (H (F q6))
lemma X1:d6 s4 5:=d9 (Z (O (G mR)) (c7 Dr))
lemma Eb:d6 ob 5:=d9 (Z (N (H mR)) (c7 X1))
lemma X2:d6 s5 7:=d9 (Z (O (H mR)) (c7 J4))
lemma Ec:d6 kc 7:=d9 (Z (N (F mR)) (c7 X2))
lemma Tq:d6 mz 5:=C9 (N (I pB)) a4 (H (I q7))
lemma X5:d6 kq 6:=C9 (O (I pB)) (J Tq a4) (F (I q7))
lemma Kb:d6 mi 6:=d9 (Z (O (F mR)) (c7 X5))
set_option maxHeartbeats 0 in
lemma jH:a5 gy oo oe ig iy 0x8a1924923 9 [fx,fy,fw,ft] Mf dz=AC:=by decide +kernel
lemma Ed:U gp du 9:=Z (N (F nG)) (j7 (c5 fw (O (H nG)) (w9 [] (d5 (O (I mR)) (Z (N (I mR)) Tk))) (c4 q2u (c5 fx (N (H mG)) (b6 (b5 pN (G (I lA))) (J Tl a4) (F (F q6))) (c4 (N (H nG)) (c5 ft (N (G nG)) (b6 (b5 pN (H (I lA))) (J (Z (N (G mR)) Tl) a4) (I (I q7))) (c4 (O (G nG)) (c5 fy (N (I nG)) (b6 (b5 pN (F (I lA))) (J y6 a4) (G (I q7))) (c4 (O (I nG)) (b6 (b5 pN (I (G lA))) (J (d4 4094 Eb) (J Db (J O1 (J X0 (J (d4 4094 Ec) (J (d4 4094 Kb) a4)))))) jH))))))))))
lemma Tm:U gp dy 9:=Z (O (F nG)) Ed
lemma X3:U jv dv 6:=Z (N (I nH)) W1
lemma Tn:U jy dv 6:=Z (O (I nH)) X4
lemma To:U gy dv 9:=e9 (b5 pN (G (G lA))) (J O0 (J Sg (J X3 (J Tn (J Fq a4))))) (I (G q7))
lemma Tp:U gp dx 9:=Z (N (G nH)) To
lemma P4:d6 sy 7:=d9 (Z (O (G nH)) (c7 Ds))
lemma Tr:d6 10226151 7:=d9 (Z (N (H nH)) (c7 P4))
lemma Ee:d6 si 5:=d9 (Z (O (H nH)) (c7 y3))
lemma Ts:d6 vg 5:=d9 (Z (N (F nH)) (c7 O9))
lemma Tt:d6 158118 5:=d9 (Z (O (F nH)) (c7 Ts))
set_option maxHeartbeats 0 in
lemma fM:a5 gp rr tm ig jf 0x9249249228e1 9 [63,4032,fz,fx,fv,fy,ft] Iq du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fN:a5 gp rr tm ig jf 0x8a38e38638e1 9 [63,4032,gh,fz,fx,fv,fy,ft] Ir a3=AC:=by decide +kernel
lemma P5:d6 gp 9:=d9 (j7 (c5 fx iH Th (c4 (O (H mG)) (c5 fy mH (w9 [fx] Tj) (c4 (O (H q2v)) (c5 ft lL (w9 [fx,fy] Dx) (c4 (O (G q2v)) (c5 fv mI (w9 [fx,fy,ft] Tk) (c4 (O (I q2v)) (c5 63 mX (w9 [fx,fv,fy,ft] Tc) (c4 (O (F q20)) (c5 fz lM (w9 [63,fx,fv,fy,ft] Tm) (c4 (O (H q20)) (c5 4032 lN (w9 [63,fz,fx,fv,fy,ft] Tp) (c4 (O (G q20)) (c5 gh mJ (b6 (b5 pA (H (G lA))) (J (d4 4091 Dt) (J (d4 4091 Ee) (J (d4 4091 X5) (J O3 (J Da (J O5 (J P1 (J F9 a4)))))))) fM) (c4 (O (I q20)) (b6 (b5 pA (F (G lA))) (J (c7 Dt) (J (c7 Dp) (J (c7 Tq) (J (c7 Tr) (J (c7 Ee) (J (c7 Tt) (J (c7 Tu) (J (c7 X5) a4)))))))) fN))))))))))))))))))
lemma P6:d6 gy 9:=d9 (Z (O (F q2v)) (c7 P5))
lemma Ef:U kx dz 9:=Z (N (I lT)) Dv
lemma Tv:U kx ea 9:=Z (O (I lT)) Ef
set_option maxHeartbeats 0 in
lemma jI:a5 jb rm rk il 0x820820820820820 0x8a78a28a29a78a6 12 [63,4032,gh,fz,ga] Mj ea=AC:=by decide +kernel
lemma Tw:d6 nx 5:=d9 (Z (N (F lB)) (c7 J2))
lemma Tx:U vs en 7:=Z (O (F lB)) Q7
set_option maxHeartbeats 0 in
lemma jJ:a5 ks 2147504529 22548653126 gb je 0x22862924 10 [] Mk en=AC:=by decide +kernel
lemma Ty:U 5768598 eo 7:=Z (O (F nI)) G3
lemma Tz:U sn eo 7:=Z (N (I oI)) Ty
lemma P7:U nl du 7:=e9 (N (H pB)) (J G4 (J E2 a4)) (H (G q7))
lemma Eg:U ll ed 7:=Z (O (I oI)) P7
lemma Ua:U rt dz 7:=Z (N (G oI)) Eg
lemma Ub:U kg dz 7:=Z (O (G oI)) Ua
lemma Eh:U jk dy 9:=Z (N (F oI)) Q9
lemma Uc:U wp ey 8:=Z (O (F oI)) (e9 (O (H pB)) (J (d5 q2f J1) (J (d5 q2f Y9) (J (d5 q2f Dy) a4))) (I (H q7)))
lemma P8:U jr ef 8:=e9 (N (F pB)) (J (d5 mC O1) (J (d5 mC X0) a4)) (H (H q7))
lemma Ud:U ru er 7:=Z (N (G nJ)) y6
lemma X6:d6 lm 5:=d9 (Z (O (G nJ)) (c7 J2))
set_option maxHeartbeats 0 in
lemma jK:a5 gu se ph gb ji 0x8a4923 9 [fx,fv,fy,ft] Mu dy=AC:=by decide +kernel
lemma Ue:U gu du 9:=Z (O (H lG)) (j7 (c5 ft (O (G lG)) (b6 (b5 pV (H (H lA))) (J (Z (N (I nJ)) Uc) a4) (G (H q7))) (c4 oA (c5 fy (O (I lG)) (b6 (b5 pV (F (H lA))) (J (Z (O (I nJ)) P8) a4) (F (H q7))) (c4 (N (G lG)) (c5 fv (O (F nJ)) (b6 (b5 pV (I (F lA))) (J Ud a4) (I (F q7))) (c4 (N (I lG)) (c5 fx (N (F nJ)) (b6 (b5 pV (G (F lA))) (J Te a4) (G (F q7))) (c4 qC (b6 (b5 pV (H (F lA))) (J (d4 4087 X6) (J Ta (J V9 (J (Z (O (H nJ)) (Z (N (H nJ)) Sy)) a4)))) jK))))))))))
lemma X7:U gm dx 9:=Z (N (F lG)) Ue
lemma Uf:U ni dx 6:=Z (O (I nK)) Xr
lemma Ug:U uj dx 9:=e9 (O (F pB)) (J Q6 (J Xi (J Xj (J Uf a4)))) (G (I q8))
lemma Uh:U ru em 7:=Z (O (G nK)) Q7
lemma Ui:U ru ej 7:=Z (N (H nK)) Q8
lemma P9:U rj dv 8:=Z (N (F nK)) Fq
lemma Uj:U ko ec 8:=Z (O (F nK)) P9
lemma G0:U kf dw 8:=Z (N (I mK)) Uj
lemma Uk:U gm dw 9:=e9 (b5 lU (H (G lC))) (J G0 (J (Z (O (I mK)) Fs) (J Dw (J Tf a4)))) (H (G q8))
lemma Ei:d6 od 6:=d9 (Z (N (G mK)) (c7 J3))
lemma Ej:U 798912 du 4:=Z (O (G mK)) E2
set_option maxHeartbeats 0 in
lemma jL:a5 gm mg lc gb iy 0x922924922 9 [fx,fv,fy,ft] Nf du=AC:=by decide +kernel
lemma Ul:U gm du 9:=j7 (c5 ft mE (b6 (b5 lU (F (I lC))) (J Uh a4) (F (I q8))) (c4 oA (c5 fv oH (b6 (b5 lU (I (G lC))) (J Ui a4) (I (G q8))) (c4 qE (c5 fy mF (b6 (b5 lU (G (G lC))) (J (Z (O (H nK)) P8) a4) (G (G q8))) (c4 pI (c5 fx pU (w9 [fv,fy,ft] (d5 pM Uk)) (c4 qC (b6 (b5 lU (F (G lC))) (J (d4 4091 J3) (J O5 (J P1 (J F9 (J (d4 4091 Ei) (J Ej a4)))))) jL)))))))))
lemma Ek:U ia dv 9:=Z (N (I mL)) X7
lemma Um:U ky dw 7:=Z (O (G mL)) (Z (N (G mL)) Eg)
lemma Un:U wx dw 5:=Z (N (H mL)) (e9 (O (G pB)) a4 (G (G q7)))
set_option maxHeartbeats 0 in
lemma jM:a5 ia md s8 gb ji 0x8e3864 9 [63,4032,gh,ga] Nn dw=AC:=by decide +kernel
lemma X8:U ia dw 9:=j7 (c5 63 (N (F kR)) (b6 (b5 qF (I (F lC))) (J P8 a4) (F (H q8))) (c4 mQ (c5 4032 (N (G kR)) (w9 [63] (d5 (N (F mK)) (e9 (b5 qF (G (F lC))) (J Cw a4) (I (F q8))))) (c4 (O (I nL)) (c5 gh (N (H kR)) (b6 (b5 qF (H (F lC))) (J (Z (O (F mK)) P8) a4) (G (F q8))) (c4 (N (I nL)) (c5 ga (N (F mL)) (w9 [63,4032,gh] (d5 qG Ek)) (c4 (O (F mL)) (b6 (b5 qF (F (F lC))) (J Cz (J Um (J (Z (O (H mL)) Un) (J Un a4)))) jM)))))))))
lemma Uo:U gm ed 9:=Z (N (G nL)) X8
lemma Up:U lx dv 6:=Z (N (H nL)) Y8
lemma El:d6 gm 8:=d9 (j7 (c5 4032 lN (b6 (b5 lU (G (I lD))) (J (Z (O (G nL)) Sl) a4) (F (F q8))) (c4 (O (I nY)) (c5 ga mS (b6 (b5 lU (H (I lD))) (J Up (J (d4 4079 P2) a4)) (I (I q9))) (c4 (N (G kQ)) (c5 gh mJ (b6 (b5 lU (F (I lD))) (J Ej (J O5 (J F9 (J P1 (J (d4 4091 J3) (J (d4 4091 Ei) a4)))))) (G (I q9))) (c4 (N (I kQ)) (c5 fx iH (b6 (b5 lU (I (G lD))) (J Dw a4) (H (I q9))) (c4 (O (F nL)) (c5 fz lM (b6 (b5 lU (G (G lD))) (J (Z (O (H nL)) Uq) a4) (F (I q9))) (c4 (N (F nL)) (b6 (b5 lU (H (G lD))) (J (c7 Sm) (J (c7 W2) (J (c7 P2) (J (c7 P0) (J (c7 Se) a4))))) (I (G q9))))))))))))))
lemma X9:d6 lh 8:=d9 (j7 (c5 fw oB (b6 (N (I pC)) (J (d4 3583 J4) (J Q4 a4)) (G (G q9))) (c4 q2u (b6 (O (I pC)) (J (c7 P2) (J (c7 O9) (J (c7 Dj) (J (c7 J4) a4)))) (H (G q9))))))
lemma Y0:d6 kd 5:=d9 (Z (N (H kQ)) (c7 Q5))
set_option maxHeartbeats 0 in
lemma jN:a5 gq li la gf kl 0x8648e58a2861924923 10 [4032,gh,fz,ga,fx,fv,fy,fw,ft] Nw a3=AC:=by decide +kernel
lemma Em:d6 gq 10:=d9 (j7 (c5 fz lM (b6 (b5 lV (F (F lA))) (J Eh (J (Z (O (F lG)) X7) a4)) (H (F q7))) (c4 (O (F nM)) (c5 4032 lN (b6 (b5 lV (I (I lC))) (J (Z (N (I nK)) Eh) (J X7 a4)) (F (F q7))) (c4 (N (F nM)) (c5 ga mS (b6 (b5 lV (G (I lC))) (J J0 (J Cv a4)) (I (I q8))) (c4 (O (H nM)) (c5 fw oB (b6 (b5 lV (H (I lC))) (J (Z (N (G nK)) Ug) a4) (H (I q8))) (c4 (N (H nM)) (c5 gh mJ (b6 (b5 lV (I (H lC))) (J Ul a4) (F (G q8))) (c4 (O (G nM)) (c5 ft lL (b6 (b5 lV (G (H lC))) (J Q9 a4) (I (H q8))) (c4 (N (G nM)) (c5 fv mI (b6 (b5 lV (H (H lC))) (J (Z (O (H mK)) Q9) a4) (G (H q8))) (c4 (O (I nM)) (c5 fx iH (b6 (b5 lV (F (H lC))) (J G0 a4) (H (H q8))) (c4 (N (I nM)) (c5 fy mH (b6 (b5 lV (I (I lD))) (J Uo a4) (H (F q8))) (c4 (O (F kQ)) (b6 (b5 lV (F (G lD))) (J (c7 Ei) (J (c7 Sw) (J (c7 P0) (J (c7 O9) (J (c7 El) (J (c7 X9) (J (c7 J4) (J (c7 X2) (J (c7 Se) (J (c7 J3) (J (c7 Y0) (J (c7 (d9 (Z (N (F kQ)) (c7 X9)))) a4)))))))))))) jN))))))))))))))))))))
lemma En:U mx ee 8:=Z (N (I nN)) Sb
lemma Eo:d6 mh 5:=d9 (Z (O (G nN)) (c7 W6))
lemma Q0:U jo ee 7:=e9 (b5 qD (I (H lD))) (J (d4 3071 Eo) (J W4 (J O8 a4))) (F (G q9))
lemma Ur:U lk ea 8:=e9 (N (G pC)) (J Dc (J (Z (N (H nN)) O4) a4)) (I (H q9))
lemma Us:U vf ej 7:=Z (O (I lH)) y6
lemma Y1:U pl du 4:=Z (N (G lH)) Fv
lemma Ut:U xe du 4:=Z (N (H lH)) Fu
lemma Y2:U px du 4:=Z (N (F lH)) E2
set_option maxHeartbeats 0 in
lemma jO:a5 ie sd pe nf jf 0x924924924924 9 [fv,fw,ft] Oc el=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jP:a5 ie sd pe nf je 0x24924924 9 [fv,fy,fw,ft] Od du=AC:=by decide +kernel
lemma Ep:U ie du 9:=j7 (c5 fw qH (b6 (b5 qI (G (H lD))) (J Q8 a4) (G (H q9))) (c4 q2u (c5 ft mE (b6 (b5 qI (H (H lD))) (J (Z (N (I lH)) y6) a4) (H (H q9))) (c4 qJ (c5 fv oH (b6 (b5 qI (F (H lD))) (J Us a4) (F (H q9))) (c4 (N (G kS)) (c5 fy mF (b6 (b5 qI (I (F lD))) (J (d5 oC P3) (J (d5 oC G4) (J (d5 qK Z5) (J (d5 oC Y1) (J (d5 qK (Z (O (G lH)) Z5)) (J (d5 oC Ut) (J (d5 qK (Z (O (H lH)) Fp)) (J (d5 oC Y2) a4)))))))) jO) (c4 (O (I kS)) (b6 (b5 qI (G (F lD))) (J Y1 (J P3 (J G4 (J Ut (J Y2 a4))))) jP)))))))))
lemma Eq:U mw ee 9:=Z (O (H kS)) Ep
lemma Er:U kv dx 9:=Z (N (F kS)) W5
set_option maxHeartbeats 0 in
lemma jQ:a5 gr mb lr gj 2080 2276 10 [fw,ft] Oi en=AC:=by decide +kernel
lemma Uu:U uq dv 7:=e9 (O (F pC)) (J E1 a4) (H (G r3))
lemma J6:d6 oc 6:=d9 (Z (N (I oD)) (c7 J3))
lemma E0:d6 ii 8:=d9 (j7 (c5 fv mI (b6 (b5 pO (G (G lE))) (J (Z (O (F oE)) Uu) a4) (F (G r3))) (c4 qR (c5 fw oB (b6 (b5 pO (H (G lE))) (J (d4 3583 Dh) (J (d4 3583 J6) (J (Z (O (I oD)) s0) a4))) (I (H r3))) (c4 (O (F oD)) (c5 fx iH (b6 (b5 pO (F (G lE))) (J (Z (N (G oD)) Um) a4) (G (H r3))) (c4 (N (F oD)) (c5 63 mX (b6 (b5 pO (I (H lE))) (J Ub a4) (H (H r3))) (c4 (O (H oD)) (c5 4032 lN (b6 (b5 pO (G (H lE))) (J (d4 4093 W9) a4) (F (H r3))) (c4 (N (H oD)) (c5 ft lL (b6 (b5 pO (H (H lE))) (J (e9 (N (I pD)) (J X4 a4) (I (F r3))) a4) (G (F r3))) (c4 (O (G oD)) (b6 (b5 pO (F (H lE))) (J (c7 Dh) (J (c7 W9) (J (c7 J6) a4))) (H (F r3))))))))))))))))
lemma Uz:U 13581555 dx 9:=Z (N (I pE)) Ug
lemma We:U kv dv 9:=Z (O (I pE)) Er
lemma Uv:d6 gr 10:=d9 (j7 (c5 gh mJ (c5 fw qH (b6 (b5 mM (H (F lD))) (J (d5 (N (I oE)) (Z (O (F kS)) Er)) a4) (H (F q9))) (c4 q2u (c5 ft mE (b6 (b5 mM (F (F lD))) (J Uh a4) (F (F q9))) (c4 qJ (c5 gl (O (H oE)) (b6 (b5 mM (I (I lE))) (J (d4 3067 y3) (J (d5 nZ Dl) a4)) jQ) (c4 (N (F oE)) (c5 fx pU (b6 (b5 mM (G (I lE))) (J (Z (N (G oE)) (e9 (N (F pC)) (J (Z (O (I oE)) (e9 (O (H pC)) (J (d5 q2f J1) a4) (I (I r3)))) a4) (G (I r3)))) a4) (H (I r3))) (c4 (N (H oE)) (c5 fv oH (b6 (b5 mM (H (I lE))) (J Ui a4) (F (I r3))) (c4 (O (G oE)) (b6 (b5 mM (F (I lE))) a4 (I (G r3))))))))))))) (c4 (O (H pE)) (c5 fz lM (b6 (b5 mM (I (G lE))) (J Eh a4) (G (G r3))) (c4 (N (H pE)) (c5 4032 lN (b6 (b5 mM (I (F lE))) (J Uz a4) (F (F r3))) (c4 (O (G pE)) (c5 ga mS (b6 (b5 mM (G (F lE))) (J We a4) (I (I r4))) (c4 (N (G pE)) (b6 (b5 mM (H (F lE))) (J (c7 E0) (J (c7 y3) (J (c7 X1) a4))) (G (I r4))))))))))))
lemma Es:d6 uk 8:=d9 (Z (O (F pE)) (c7 E0))
lemma Et:d6 tr 8:=d9 (Z (N (I pF)) (c7 Es))
lemma Uw:d6 uz 8:=d9 (Z (O (I pF)) (c7 Et))
lemma Ux:d6 vr 8:=d9 (Z (O (G pF)) (c7 (d9 (Z (N (G pF)) (c7 E0)))))
set_option maxHeartbeats 0 in
lemma jR:a5 iv sf pb gf jl 0x25964864862 10 [63,gh,fz,gi] Pd ee=AC:=by decide +kernel
lemma Uy:d6 6125015 8:=d9 (Z (O (H lJ)) (c7 X9))
set_option maxHeartbeats 0 in
lemma fS:a5 im oy pc gc je 0x258a18e2 10 [63] Iz ep=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fT:a5 im oy pc gc jl 0x228e4864922 10 [63,4032,gh,fz] Jd ee=AC:=by decide +kernel
lemma Eu:U jt dv 9:=Z (N (F mT)) Ek
lemma Ev:d6 ia 8:=d9 (Z (O (F mT)) (c7 El))
lemma Va:d6 wo 8:=d9 (Z (O (I nO)) (c7 Et))
lemma Vb:d6 xg 6:=d9 (Z (N (G nO)) (c7 J3))
set_option maxHeartbeats 0 in
lemma fQ:a5 iq rn re gc iy 0x8a58e4861 10 [63,gh,fz,ga] Iv ee=AC:=by decide +kernel
lemma Kc:d6 vi 6:=d9 (Z (N (I nP)) (c7 (d9 (Z (O (F nO)) (c7 J6)))))
lemma Ka:d6 vb 8:=d9 (Z (N (F nP)) (c7 E0))
lemma Kd:d6 vz 6:=d9 (Z (O (F nP)) (c7 J6))
lemma Wj:d6 gu 8:=d9 (Z (N (H nQ)) (c7 El))
abbrev Ke:=m3 b7 io Pk ee
abbrev iU:=B2 b7 io ja fu ib
abbrev Ct:List g4:=[⟨0,CE sk (f7 Ke),Ke⟩]
abbrev o9:=Ct.flatMap (fun s=>p4 b7 fu ib 13 (AC,s))
abbrev q0:=V2 b7 io ja fu ib 13
abbrev By:=V2 b7 io ja fu ib 12
set_option maxHeartbeats 0 in
lemma eU:(o9.take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eV:((o9.drop 1).take 1).all (q0)=AC:=by decide +kernel
abbrev Bn:=((o9.drop 2).take 1).flatMap (p4 b7 fu ib 12)
set_option maxHeartbeats 0 in
lemma cI:(Bn.take 25).all (By)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cJ:(Bn.drop 25).all (By)=AC:=by decide +kernel
lemma cV:Bn.all (By)=AC:=G5 cI cJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:((o9.drop 2).take 1).all (q0)=AC:=G8 b7 io ja fu ib 10 ((o9.drop 2).take 1) (by decide +kernel) cV
set_option maxHeartbeats 0 in
lemma eX:((o9.drop 3).take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eY:((o9.drop 4).take 2).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eZ:((o9.drop 6).take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fB:((o9.drop 7).take 4).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fC:((o9.drop 11).take 4).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fD:((o9.drop 15).take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fE:((o9.drop 16).take 4).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eL:((o9.drop 20).take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eM:((o9.drop 21).take 2).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eN:((o9.drop 23).take 1).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eO:((o9.drop 24).take 9).all (q0)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eP:(o9.drop 33).all (q0)=AC:=by decide +kernel
lemma fW:o9.all (q0)=AC:=G5 eU (k9 eV (k9 eW (k9 eX (k9 eY (k9 eZ (k9 fB (k9 fC (k9 fD (k9 fE (k9 eL (k9 eM (k9 eN (k9 eO eP)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jS:Ct.all (iU 14)=AC:=Gm b7 io ja fu ib 11 Ct (by decide +kernel) fW
lemma Vc:U wk eb 4:=Z (O (F nQ)) Z3
lemma Vd:U vl eb 4:=Z (O (G oJ)) Z3
lemma Ve:U vy eb 4:=Z (N (H oJ)) V5
lemma Ez:U tn eb 6:=Z (O (H oJ)) E1
set_option maxHeartbeats 0 in
lemma jT:a5 ir rx pd gn jf 0x9269a68e38e6 11 [] Pl fc=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jU:a5 jk 159387776 573483584 iz ji 0x8a28a3 10 [] Pm er=AC:=by decide +kernel
lemma Ew:U jk er 10:=e9 (O (I pD)) (J (d5 (O (I lW)) K1) (J (Z (O (F oJ)) y6) (J Ud (J (Z (N (I lW)) y6) a4)))) jU
lemma Vf:U vx eb 7:=Z (O (H lW)) Uu
lemma Vg:U kh fb 10:=Z (N (I nR)) Ew
lemma Ex:U sx eb 8:=Z (O (I nR)) P9
lemma Ey:U my eb 8:=Z (N (G nR)) Ex
lemma Vh:U ll eb 8:=Z (N (H nR)) G0
lemma Vi:U jx eb 9:=Z (O (H nR)) Z2
set_option maxHeartbeats 0 in
lemma jV:a5 ir rx pd gn kl 0x8618a49a69a68e29a6 11 [gh,fz,ga,gi] Pq eb=AC:=by decide +kernel
lemma Vj:U ir eb 11:=j7 (c5 gi (N (H mU)) (b6 (b5 qL (F (I gU))) (J (d5 kX Vc) (J (Z (N (I oJ)) G3) (J (Z (O (I oJ)) G3) (J (Z (N (G oJ)) G3) (J (d5 kX Vd) (J (d5 kX Ve) (J (d5 kX V5) (J (d5 kX Ez) a4)))))))) jT) (c4 qM (c5 fz (O (G mU)) (b6 (b5 qL (I (G gU))) (J (Z (N (G lW)) Ew) a4) (G (I r5))) (c4 (O (I lJ)) (c5 gh (O (I mU)) (b6 (b5 qL (G (G gU))) (J (d5 (N qN) E2) (J (d5 (N qN) G4) (J (Z (O (G lW)) Z0) (J (Z (N (H lW)) Q7) (J (d5 (O qN) Vf) (J (d5 (O qN) Ez) a4)))))) (H (I r5))) (c4 (N (G mU)) (c5 ga (O (F nR)) (b6 (b5 qL (H (G gU))) (J Vg a4) (F (I r5))) (c4 (N (I mU)) (b6 (b5 qL (F (G gU))) (J Ve (J Vd (J Ey (J Vf (J V5 (J (Z (O (G nR)) V5) (J Vc (J Z3 (J Ez (J Vh (J Vi (J (Z (N (F nR)) Z1) a4)))))))))))) jV)))))))))
lemma Q1:U ov ec 11:=Z (O (H mU)) Vj
lemma Vk:U ia ei 10:=e9 (b5 qF (I (H gU))) (J (Z (N (I nS)) y6) (J Dq (J y6 a4))) (I (G r5))
lemma Vl:U ia ff 10:=Z (O (I nS)) Vk
lemma Vm:U gu ej 10:=Z (O (G nS)) Vl
set_option maxHeartbeats 0 in
lemma jW:a5 jp tx wz gx iy 0x924921922 9 [] Pu ef=AC:=by decide +kernel
lemma Vn:U jp ef 9:=e9 (N (G pD)) (J (d5 q2p O7) (J (d5 mC X0) (J O6 (J (d5 q2p Dd) (J (d5 q2p O2) (J (d5 q2p O4) a4)))))) jW
lemma Vo:U mu el 10:=Z (N (H nS)) (e9 (O (G pD)) (J Vn a4) (F (G r5)))
lemma Fa:U tp du 7:=Z (O (H nS)) P7
lemma Vp:U ko ed 7:=Z (N (G nT)) Eg
set_option maxHeartbeats 0 in
lemma jX:a5 jm uv ui jw jq 0x218a4 9 [63,fz,ga] Qc ea=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jY:a5 iw sg pk gb iy 0x9219238a4 9 [fx,fv,fy,ft] Qh du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jZ:a5 gv ns mv gc we wd 11 [fx,fv,fy,ft] Qi du=AC:=by decide +kernel
lemma Vq:U gv du 11:=j7 (c5 ft mE (b6 (b5 pP (G (H gU))) (J Sp a4) (G (G r5))) (c4 oA (c5 fv oH (b6 (b5 pP (H (H gU))) (J Vm a4) (H (G r5))) (c4 qE (c5 fy mF (b6 (b5 pP (F (H gU))) (J Vo a4) (I (H r5))) (c4 pI (c5 fx pU (b6 (b5 pP (I (F gU))) (J (e9 (N (H pD)) (J W0 a4) (G (H r5))) a4) (H (H r5))) (c4 qC (b6 (b5 pP (N (H lY))) (J Ej (J O5 (J F9 (J Da (J O3 (J E2 (J P3 (J Y1 (J Fa (J Ed (J Du (J P1 (J (d4 4091 Ee) (J (d4 4091 X6) (J Xs (J Ue (J (Z (O (F nT)) (j7 (c5 ga (N (G lT)) (b6 (b5 qS (G (F gU))) (J (d5 (O (F nS)) (Z (N (F nS)) V6)) a4) (F (H r5))) (c4 (N (F nT)) (c5 fz (N (I lB)) (b6 (b5 qS (H (F gU))) (J (Z (N (I nT)) Uc) a4) (I (F r5))) (c4 (O (H nT)) (c5 63 (N (G lB)) (b6 (b5 qS (F (F gU))) (J (Z (O (I nT)) W7) a4) (G (F r5))) (c4 (N (H nT)) (b6 (b5 qS (N (I lY))) (J Dc (J X4 (J (Z (O (G nT)) Vp) a4))) jX))))))))) (J (j7 (c5 fv oH (b6 (b5 nV (N (O (I lY)))) (J Us a4) (H (F r5))) (c4 qR (c5 fy mF (b6 (b5 nV (O (O (I lY)))) (J (Z (I oF) Td) a4) (F (F r5))) (c4 (O (H oF)) (c5 fx pU (b6 (b5 nV (N (G lY))) (J Si a4) (I (I q1))) (c4 (N (H oF)) (c5 ft mE (b6 (b5 nV (N (O (G lY)))) (J (Z (N (G oF)) Y6) a4) (G (I q1))) (c4 (O (G oF)) (b6 (b5 nV (O (O (G lY)))) (J Y1 (J (d4 4091 X5) (J (d4 4091 X6) (J O3 (J Fa (J F9 a4)))))) jY)))))))))) a4)))))))))))))))))) jZ)))))))))
lemma Fb:U gv dy 11:=Z (N (F oF)) Vq
lemma Fc:U jp dw 8:=Z (O (G pG)) Dz
lemma kA:a5 gy oo oe ig iy 0x863963921 10 [] Qj ey=AC:=by decide +kernel
lemma Vr:U gy ey 10:=e9 (b5 pN (N (O (H lY)))) (J (d5 (O (H pG)) Fc) (J (d4 4015 Y0) (J (d5 qG Tn) (J (d5 (O (H pG)) Dd) (J (d5 qG X3) (J (Z (N (H pG)) P8) a4)))))) kA
lemma Vs:U gk ed 9:=Z (N (H pQ)) Du
abbrev Kf:=m3 b7 io Qk ed
abbrev iV:=B2 b7 io ja fu mf
abbrev kK:List g4:=[⟨0,CE 0x28a249259a7924 (f7 Kf),Kf⟩]
set_option maxHeartbeats 0 in
lemma kB:kK.all (iV 14)=AC:=by decide +kernel
lemma Wf:U nm dv 6:=Z (N (H pW)) E1
set_option maxHeartbeats 0 in
lemma kC:a5 gq li la gf mf 0x248e39248e69a6 11 [] Ql es=AC:=by decide +kernel
lemma Vv:U mt dx 7:=Z (O (H oK)) Ub
set_option maxHeartbeats 0 in
lemma kD:a5 gk mo ln gb ji 0x8628a4 9 [fx,fv,fy] Qq dx=AC:=by decide +kernel
lemma Q2:U gk dx 9:=j7 (c5 fv (I oL) (b6 (b5 oZ (G (F lY))) (J (Z (O (F oM)) Tz) a4) (F (I q1))) (c4 qR (c5 fy (O (F oK)) (b6 (b5 oZ (H (F lY))) (J (Z (I oK) W7) a4) (I (G q1))) (c4 (O (H oF)) (c5 fx (N (F oK)) (b6 (b5 oZ (F (F lY))) (J (Z (N (G oK)) Dq) a4) (G (G q1))) (c4 (N (H oF)) (b6 (b5 oZ (N (I lP))) (J Fv (J (Z (O (G oK)) Tg) (J (Z (N (H oK)) E1) (J Vv a4)))) kD)))))))
lemma Vw:U jn ed 9:=Z (N (G oL)) Q2
lemma Vx:U jn dz 9:=Z (O (G oL)) Vw
lemma Y3:U ky ed 8:=Z (O (H oL)) P9
lemma Vy:U lv eb 8:=Z (N (F oL)) Y3
lemma Vz:d6 ww 7:=d9 (Z (O (F oL)) (c7 Ec))
set_option maxHeartbeats 0 in
lemma fR:a5 gz ma lw gf kl 0x8a4924862921924922 10 [63,4032,fz,ga,fx,fv,fy,fw,ft] Iy a3=AC:=by decide +kernel
lemma Fd:d6 ss 10:=d9 (Z (O (F nU)) (c7 (d9 (j7 (c5 63 mX (b6 (b5 q2r (N (O (I lP)))) (J Ef (J Vx a4)) (H (G q1))) (c4 mQ (c5 fz lM (b6 (b5 q2r (O (O (I lP)))) (J Dv (J (Z (N (H oL)) Vx) a4)) (F (G q1))) (c4 pR (c5 ga mS (b6 (b5 q2r (I (G lP))) (J J0 (J P9 a4)) (I (H q1))) (c4 (N (F nU)) (c5 fy mH (b6 (b5 q2r (G (G lP))) (J Y3 a4) (G (H q1))) (c4 (O (H nU)) (c5 fx iH (b6 (b5 q2r (H (G lP))) (J G0 a4) (H (H q1))) (c4 (N (H nU)) (c5 fv mI (b6 (b5 q2r (F (G lP))) (J Vy a4) (F (H q1))) (c4 (O (G nU)) (c5 fw oB (b6 (b5 q2r (N (H lP))) (J Uj a4) (I (F q1))) (c4 (N (G nU)) (c5 4032 lN (b6 (b5 q2r (N (O (H lP)))) (J Q6 a4) (G (F q1))) (c4 (O (I nU)) (c5 ft lL (b6 (b5 q2r (O (O (H lP)))) (J Tv a4) (H (F q1))) (c4 (N (I nU)) (b6 (b5 q2r (I (F lP))) (J (c7 Tr) (J (c7 P2) (J (c7 Tu) (J (c7 Dp) (J (c7 E0) (J (c7 W9) (J (c7 Vz) (J (c7 Es) (J (c7 Di) (J (c7 Do) (J (c7 Eb) (J (c7 Ec) a4)))))))))))) fR)))))))))))))))))))))))
abbrev Kg:=m3 b7 io Qz eb
abbrev iW:=B2 b7 io ja fu jl
abbrev kL:List g4:=[⟨0,CE 0x24925965963 (f7 Kg),Kg⟩]
lemma kE:kL.all (iW 14)=AC:=by decide +kernel
lemma Wa:U vv dw 9:=Z (N (F oN)) Q2
lemma Wb:U gk dw 9:=Z (O (F oN)) Q2
set_option maxHeartbeats 0 in
lemma kF:a5 ix rz pw gn jf 0x862962965964 10 [fx,fv,fy,fw] Ri du=AC:=by decide +kernel
lemma Wc:U wt dz 10:=Z (I oO) (j7 (c5 fw qH (b6 (b5 qO (H (F lP))) (J Q7 a4) (F (F q1))) (c4 q2u (c5 fv oH (b6 (b5 qO (F (F lP))) (J (d5 (O qN) Ey) a4) (I (I q2))) (c4 (O (F mO)) (c5 fx pU (b6 (b5 qO (N (I lZ))) (J (e9 (N (F pD)) (J (d5 mD W8) (J (Z (I mV) De) (J (d5 mD E2) (J (d5 mD P7) (J (d5 pM (Z (N (G mV)) P7)) a4))))) (G (I q2))) a4) (H (I q2))) (c4 (N (F oD)) (c5 fy mF (b6 (b5 qO (N (O (I lZ)))) (J (e9 (I J9) (J (Z (N (F mV)) (e9 (O (F pD)) (J (d5 (N (H mV)) V9) (J (d5 (O (H mV)) Ss) (J (d5 (N (H mV)) (Z (O (G mV)) Z4)) (J (d5 (O (H mV)) Sx) a4)))) (F (I q2)))) a4) (I (G q2))) a4) (G (G q2))) (c4 (O (F mV)) (b6 (b5 qO (O (O (I lZ)))) (J (d4 4091 J2) (J G4 (J P3 (J Y2 (J P7 (J W8 (J Fa (J (e9 (N (G J9)) (J W8 (J Y2 (J G4 (J (d4 4091 J2) a4)))) (H (G q2))) a4)))))))) kF))))))))))
abbrev Kh:=m3 b7 io Rj dw
abbrev iX:=B2 b7 io ja fu iy
abbrev kM:List g4:=[⟨0,CE 0x8e5924924 (f7 Kh),Kh⟩]
lemma kG:kM.all (iX 14)=AC:=by decide +kernel
lemma Wd:U mt dz 8:=Z (O (H oO)) Q6
abbrev Ki:=m3 b7 io Rl dv
abbrev iY:=B2 b7 io ja fu mf
abbrev kN:List g4:=[⟨0,CE 0x28924925965924 (f7 Ki),Ki⟩]
lemma kH:kN.all (iY 14)=AC:=by decide +kernel
abbrev Kj:=m3 b7 io Rn dx
abbrev iZ:=B2 b7 io ja fu jf
abbrev kO:List g4:=[⟨0,CE 0x9249659268e4 (f7 Kj),Kj⟩]
set_option maxHeartbeats 0 in
lemma kI:kO.all (iZ 14)=AC:=by decide +kernel
abbrev Kk:=m3 b7 io Ro dz
abbrev jA:=B2 b7 io ja fu jl
abbrev kP:List g4:=[⟨0,CE 0x239659a5924 (f7 Kk),Kk⟩]
lemma kJ:kP.all (jA 14)=AC:=by decide +kernel
lemma Wg:d6 wj 7:=d9 (Z (O (F oP)) (c7 J4))
lemma Wh:d6 ot 7:=d9 (Z (I gP) (c7 Wg))
lemma Wi:d6 vj 6:=d9 (Z (N (G gP)) (c7 J6))
lemma Wk:d6 vd 4:=d9 (Z (N (H oQ)) (c7 V7))
lemma Wl:d6 rg 10:=d9 (Z (O (H oQ)) (c7 Em))
lemma Jz:d6 wc 6:=d9 (Z (O (I gQ)) (c7 J6))
set_option maxHeartbeats 0 in
lemma fV:a5 jh md sp gn jf 0x8228a3864923 9 [fx,fy,ft] Jy a3=AC:=by decide +kernel
abbrev Io:=m3 b7 io Ip (B 4095)
abbrev fJ:=B2 b7 io ja fu gg
abbrev Ci:List g4:=[⟨0,CE nh (f7 Io),Io⟩]
abbrev l6:=Ci.flatMap (fun s=>p4 b7 fu gg 13 (AC,s))
abbrev o2:=V2 b7 io ja fu gg 13
abbrev w3:=V2 b7 io ja fu gg 12
set_option maxHeartbeats 0 in
lemma eB:(l6.take 2).all (o2)=AC:=by decide +kernel
abbrev Bg:=((l6.drop 2).take 1).flatMap (p4 b7 fu gg 12)
set_option maxHeartbeats 0 in
lemma bU:(Bg.take 23).all (w3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bV:(Bg.drop 23).all (w3)=AC:=by decide +kernel
lemma cG:Bg.all (w3)=AC:=G5 bU bV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eC:((l6.drop 2).take 1).all (o2)=AC:=G8 b7 io ja fu gg 10 ((l6.drop 2).take 1) (by decide +kernel) cG
set_option maxHeartbeats 0 in
lemma eD:((l6.drop 3).take 1).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eE:((l6.drop 4).take 4).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eF:((l6.drop 8).take 1).all (o2)=AC:=by decide +kernel
abbrev Bh:=((l6.drop 9).take 1).flatMap (p4 b7 fu gg 12)
set_option maxHeartbeats 0 in
lemma bW:(Bh.take 19).all (w3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bX:(Bh.drop 19).all (w3)=AC:=by decide +kernel
lemma cH:Bh.all (w3)=AC:=G5 bW bX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:((l6.drop 9).take 1).all (o2)=AC:=G8 b7 io ja fu gg 10 ((l6.drop 9).take 1) (by decide +kernel) cH
set_option maxHeartbeats 0 in
lemma eH:((l6.drop 10).take 5).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eI:((l6.drop 15).take 4).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eJ:((l6.drop 19).take 3).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eK:((l6.drop 22).take 3).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dK:((l6.drop 25).take 1).all (o2)=AC:=by decide +kernel
abbrev Bb:=((l6.drop 26).take 1).flatMap (p4 b7 fu gg 12)
set_option maxHeartbeats 0 in
lemma bI:(Bb.take 21).all (w3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bJ:(Bb.drop 21).all (w3)=AC:=by decide +kernel
lemma bS:Bb.all (w3)=AC:=G5 bI bJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:((l6.drop 26).take 1).all (o2)=AC:=G8 b7 io ja fu gg 10 ((l6.drop 26).take 1) (by decide +kernel) bS
set_option maxHeartbeats 0 in
lemma dM:((l6.drop 27).take 1).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dN:((l6.drop 28).take 5).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dP:((l6.drop 33).take 2).all (o2)=AC:=by decide +kernel
abbrev Bc:=((l6.drop 35).take 1).flatMap (p4 b7 fu gg 12)
set_option maxHeartbeats 0 in
lemma bK:(Bc.take 23).all (w3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bM:(Bc.drop 23).all (w3)=AC:=by decide +kernel
lemma bT:Bc.all (w3)=AC:=G5 bK bM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:((l6.drop 35).take 1).all (o2)=AC:=G8 b7 io ja fu gg 10 ((l6.drop 35).take 1) (by decide +kernel) bT
set_option maxHeartbeats 0 in
lemma dR:((l6.drop 36).take 13).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dS:((l6.drop 49).take 4).all (o2)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dT:(l6.drop 53).all (o2)=AC:=by decide +kernel
lemma fG:l6.all (o2)=AC:=G5 eB (k9 eC (k9 eD (k9 eE (k9 eF (k9 eG (k9 eH (k9 eI (k9 eJ (k9 eK (k9 dK (k9 dL (k9 dM (k9 dN (k9 dP (k9 dQ (k9 dR (k9 dS dT)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:Ci.all (fJ 14)=AC:=Gm b7 io ja fu gg 11 Ci (by decide +kernel) fG
abbrev dB:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dF:e4 b7 g7 ja fu 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bO:(x9 fu 0 0 14 [] b7 (m3 b7 g7 [] a3)).all (fun s=>dB.any (fun m=>s.ws.map E.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bZ:d6 b7 14:=bQ dF i3 bO (J (i5 i3 i6 (N (G iB)) (d5 kV V8)) (J (i5 i3 i6 (N (H iB)) Sf) (J (i5 i3 i6 (N (G lR)) Sj) (J (i5 i3 i6 (O (H iD)) Sp) (J (i5 i3 i6 (N (F iD)) Dk) (J (i5 i3 i6 (N (I nD)) Sq) (J (i5 i3 i6 (O (G lB)) (j7 (c5 63 (N (G lB)) (b6 (b5 pX (F (F kY))) (J Sq a4) (H (I q5))) (c4 mQ (c5 fz (N (I lB)) (b6 (b5 pX (I (I kZ))) (J Sj a4) (F (I q5))) (c4 pR (c5 4032 (N (F lT)) (b6 (b5 pX (G (I kZ))) (J Dk a4) (I (G q5))) (c4 (O (F lT)) (c5 gh (N (H lT)) (b6 (b5 pX (H (I kZ))) (J (Z (O (G lF)) Dn) a4) (F (G q5))) (c4 (O (H lT)) (c5 ga (N (G lT)) (b6 (b5 pX (F (I kZ))) (J Sf a4) (I (H q5))) (c4 (O (G lT)) (b6 (b5 pX (I (H lA))) (J (d4 2047 Do) (J W5 (J Ss (J (d4 2047 Dp) (J Q9 (J Sz (J Dx (J (d4 2047 P6) (J Cy (J Tv a4)))))))))) jI))))))))))))) (J (i5 i3 i6 (N (H lB)) Xl) (J (i5 i3 i6 (O (H lB)) So) (J (i5 i3 i6 (O (G nI)) (Z (N (G nI)) (e9 (N (G pB)) (J (d4 3067 y3) (J (d4 3067 Tw) (J Tx (J Dm (J (d5 (O (I nI)) (Z (N (I nI)) Dg)) a4))))) jJ))) (J (i5 i3 i6 (N (H nI)) Dn) (J (i5 i3 i6 (O (H nI)) Fo) (J (i5 i3 i6 (O (H oI)) (e9 (b5 mW (G (H lA))) (J (d5 q2f (Z (N (F nI)) Fv)) (J (d5 q2f Y9) (J (d5 q2f J5) (J (d5 q2f Dy) (J Tz (J Ty (J (d4 3070 W6) a4))))))) (F (G q7)))) (J (C6 (b5 pH (H (I gU))) (J (d4 3071 Em) (J (Z (O (I nN)) En) (J En (J (Z (N (G nN)) W5) (J Q0 (J (Z (O (H nN)) Ur) (J (d4 3071 (d9 (Z (O (F nN)) (c7 (d9 (Z (N (F nN)) (c7 X9))))))) (J (e9 (O (G pC)) (J Eq a4) (I (F q9))) (J (e9 (N (H pC)) (J Eq a4) (G (F q9))) (J (d4 3071 Uv) (J (j7 (c5 gi (N (G lJ)) (b6 (b5 qP (F (F lE))) (J (Z (N (F pE)) Y6) a4) (H (I r4))) (c4 qM (c5 fz (N (I lJ)) (b6 (b5 qP (I (I gV))) (J Y6 a4) (F (I r4))) (c4 (O (I lJ)) (c5 63 (N (F pF)) (b6 (b5 qP (G (I gV))) (J (d5 q2f J5) a4) (I (G r4))) (c4 (O (F pF)) (c5 gh (N (H pF)) (b6 (b5 qP (H (I gV))) (J Tx a4) (G (G r4))) (c4 (O (H pF)) (b6 (b5 qP (F (I gV))) (J Q0 (J (d4 3071 Uw) (J (d4 3071 Tw) (J (d4 3071 Ux) (J (d4 3071 Dr) (J W4 (J O8 a4))))))) jR)))))))))) (J (d4 3071 (d9 (j7 (c5 63 mX (b6 (b5 mW (I (G gV))) (J (d4 4094 P5) (J J5 a4)) (H (G r4))) (c4 mQ (c5 fz lM (c5 gl (N (I mT)) (b6 (b5 mW (G (G gV))) (J (d4 3063 P4) (J (d5 (N (F lJ)) (Z (N (H lJ)) Uf)) (J (d4 3063 Uy) (J (d5 (O (F lJ)) Q0) (J (d5 (O (F lJ)) W4) a4))))) fS) (c4 (O (I mT)) (b6 (b5 mW (H (G gV))) (J Tm a4) (F (G r4))))) (c4 pR (c5 4032 lN (b6 (b5 mW (F (G gV))) (J Tp (J Uz a4)) (I (H r4))) (c4 (O (F lT)) (c5 gh mJ (c5 gl (O (H oE)) (b6 (b5 mW (I (H gV))) (J Dm a4) (G (H r4))) (c4 (N (G mT)) (b6 (b5 mW (G (H gV))) (J Ed a4) (H (H r4))))) (c4 (O (H lT)) (c5 gl (O (G mT)) (b6 (b5 mW (H (H gV))) (J (d4 3071 P4) (J (d4 3071 Eo) (J (d4 3071 W6) (J (d4 3071 Uy) (J (d4 3071 y3) (J Y7 (J Q0 a4))))))) fT) (c4 (N (H mT)) (b6 (b5 mW (F (H gV))) (J (c7 P5) a4) (F (H r4)))))))))))))))) (J (d4 3071 (d9 (j7 (c5 63 mX (b6 (b5 pY (I (F gV))) (J J5 (J (d4 4094 P6) a4)) (I (F r4))) (c4 mQ (c5 fz lM (b6 (b5 pY (G (F gV))) (J Tb (J V6 a4)) (G (F r4))) (c4 pR (c5 gh mJ (b6 (b5 pY (H (F gV))) (J (d4 4091 P6) (J (Z (O (H mT)) Ul) a4)) (H (F r4))) (c4 (O (H nO)) (c5 ga mS (b6 (b5 pY (F (F gV))) (J Eu (J To a4)) (F (F r4))) (c4 (N (H nO)) (c5 gl (O (G mT)) (b6 (b5 pY (I (I gU))) (J (d4 3071 (d9 (Z (N (I nO)) (c7 Ev)))) (J (d4 3071 Va) (J (d4 3071 X1) (J (d4 3071 Vb) (J O8 (J Q0 a4)))))) fQ) (c4 (O (G nO)) (b6 (b5 pY (G (I gU))) (J (c7 P6) a4) (I (I r5)))))))))))))))) (J (d4 3071 y3) (J (d4 3071 (d9 (Z (N (F nO)) (c7 Uv)))) (J (d4 3071 (d9 (Z (O (I nP)) (c7 Kc)))) (J (d4 3071 Vb) (J (Z (N (H nP)) (Z (O (G nP)) (Z (N (G nP)) Ft))) (J (d4 3071 (d9 (Z (O (H nP)) (c7 Kc)))) (J (d4 3071 Ka) (J (d4 3071 (d9 (Z (N (G nQ)) (c7 (d9 (Z (O (I nQ)) (c7 (d9 (Z (N (I nQ)) (c7 Kd)))))))))) (J (d4 3071 W3) (J (d4 3071 (d9 (Z (O (G nQ)) (c7 Kd)))) (J (d4 3071 Wj) (J Dl a4))))))))))))))))))))))))) jS) (J (i5 i3 i6 (O (H nQ)) (d5 (N (F nQ)) V8)) (J (i5 i3 i6 (N (F mU)) (d5 (O (F mU)) Q1)) (J (i5 i3 i6 (N (I nW)) (d5 (O (I nW)) Q1)) (J (i5 i3 i6 (O (G nW)) (Z (N (G nW)) Dn)) (J (i5 i3 i6 (N (H nW)) (d5 (N (F nX)) Q1)) (J (i5 i3 i6 (O (H nW)) (d5 (O (I mR)) Q1)) (J (i5 i3 i6 (N (F nW)) Q1) (J (i5 i3 i6 (O (F nW)) Xo) (J (i5 i3 i6 (N (G nS)) Vl) (J (i5 i3 i6 (O (F oF)) (d5 (I pG) Fb)) (J (i5 i3 i6 (N (G pG)) Vo) (J (i5 i3 i6 (O (F pG)) (Z (N (F pG)) Vr)) (J (i5 i3 i6 (I pQ) Vk) (J (C6 (b5 pH (O (O (H lY)))) (J (Z (N (G pQ)) Uk) (J Uo (J (Z (O (G pQ)) Ti) (J Vp (J Dz (J (Z (O (H pQ)) Vs) (J (Z (N (F pQ)) Ep) (J (d4 3839 (d9 (Z (O (H kQ)) (c7 P0)))) (J (d4 3839 Sn) a4))))))))) kB) (J (i5 i3 i6 (O (F pQ)) (d5 kX Vj)) (J (i5 i3 i6 (I pW) Vg) (J (i5 i3 i6 (N (G pW)) Ew) (J (i5 i3 i6 (O (G pW)) Vm) (J (i5 i3 i6 (O (F pW)) (Z (N (F pW)) (e9 (b5 lV (I (F lY))) (J (d5 mA O0) (J (d5 mA Z4) (J (d5 (O (F mU)) s1) (J Vt (J (d5 mA W1) (J (d5 mA X3) (J Xq (J Vu (J (d5 mA Wf) a4))))))))) kC))) (J (i5 i3 i6 (N (F oM)) (e9 (O (H pD)) (J (d5 (N (H oM)) (Z (I oM) G0)) (J (Z (N (G oM)) Z0) (J (d5 (O (H oM)) (Z (O (G oM)) Fm)) a4))) (H (I q1)))) (J (C6 (b5 pH (G (F lP))) (J (d4 3967 Fd) (J (Z (I oR) Ex) (J Ea (J Vh (J Ex (J (Z (N (G oR)) Eq) (J Vi a4))))))) kE) (J (i5 i3 i6 (O (G oR)) (d5 (N (H oR)) V8)) (J (i5 i3 i6 (O (H oR)) Vr) (J (i5 i3 i6 (N (F oR)) (d5 (O (F oR)) Fb)) (J (i5 i3 i6 (I oN) W0) (J (i5 i3 i6 (O (G oN)) (Z (N (G oN)) Xn)) (J (i5 i3 i6 (N (H oN)) Vn) (J (C6 (b5 pH (N (G lZ))) (J (Z (O (H oN)) X8) (J X8 (J Wa (J Wb (J Fc (J (Z (N (G oO)) Wc) a4)))))) kG) (J (i5 i3 i6 (O (G oO)) V8) (J (C6 (b5 pH (N (O (G lZ)))) (J Eu (J (Z (N (H oO)) Ep) (J Cv (J (Z (N (F oO)) Wd) (J P9 (J We (J Ek (J (e9 (O (G J9)) (J (d4 4079 X2) (J Wf (J X3 (J Up (J Dg a4))))) (F (G q2))) (J (d4 4079 Y0) a4))))))))) kH) (J (i5 i3 i6 (O (F oO)) (e9 (H J9) (J Fb a4) (I (H q2)))) (J (i5 i3 i6 (I oP) Vq) (J (C6 (b5 pH (O (O (G lZ)))) (J X7 (J (d4 4093 Fd) (J Vv (J Q2 (J Sc (J (Z (N (G oP)) V6) (J (Z (O (G oP)) Q2) (J Er a4)))))))) kI) (J (C6 (b5 pH (N (H lZ))) (J Ef (J (Z (N (H oP)) Eu) (J J5 (J Ua (J (Z (O (H oP)) G0) (J Wd (J Wc a4))))))) kJ) (J (C6 (b5 pH (F (F lQ))) (J (d4 4095 Eo) (J (d4 4095 X6) (J (d4 4095 (d9 (Z (N (F oP)) (c7 Ts)))) (J (d4 4095 Dr) (J (d4 4095 J2) (J (d4 4095 Fe) (J (d4 4095 W3) (J (d4 4095 X2) (J (d4 4095 Vz) (J (d4 4095 Ds) (J (d4 4095 P4) (J (d4 4095 Wh) (J (d4 4095 Wg) (J (d4 4095 Et) (J (d4 4095 Va) (J (d4 4095 Es) (J (d4 4095 E0) (J (d4 4095 Uw) (J (d4 4095 (d9 (j7 (c5 gi (N (H gP)) (b6 (b5 pP (N (O (H lZ)))) (J (d4 4063 Wh) (J (d4 4063 Wi) (J (d4 4063 (d9 (Z (O (G gP)) (c7 P4)))) (J (d4 4063 Wj) (J Fr a4))))) (G (H q2))) (c4 qM (b6 (b5 pP (O (O (H lZ)))) (J (c7 P5) a4) (H (H q2)))))))) (J (d4 4095 Fd) (J (d4 4095 (d9 (j7 (c5 ft lL (b6 (b5 pZ (I (F lZ))) (J Dx (J Sz a4)) (F (H q2))) (c4 oA (c5 fv mI (b6 (b5 pZ (G (F lZ))) (J (Z (O (H gP)) J0) (J Ea a4)) (I (F q2))) (c4 qE (c5 fy mH (b6 (b5 pZ (H (F lZ))) (J Tj (J Vw a4)) (G (F q2))) (c4 pI (c5 fx iH (b6 (b5 pZ (F (F lZ))) (J G0 (J Fc a4)) (H (F q2))) (c4 qC (c5 ga mS (b6 (b5 pZ (N (I lQ))) (J Su a4) (F (F q2))) (c4 (O (F gP)) (b6 (b5 pZ (N (O (I lQ)))) (J (c7 P5) a4) (N (I v0)))))))))))))))) (J (d4 4095 P6) (J (d4 4095 (d9 (j7 (c5 fw oB (b6 (b5 lO (O (O (I lQ)))) (J (Z (I oQ) En) (J (Z (O (G oQ)) (e9 (N (F J9)) (J (Z (N (G oQ)) Z1) a4) (N (O (I v0))))) a4)) (O (O (I v0)))) (c4 q2u (c5 ft lL (b6 (b5 lO (I (G lQ))) (J Sv (J W5 a4)) (N (G v0))) (c4 qJ (c5 fv mI (b6 (b5 lO (G (G lQ))) (J Ey (J Vy a4)) (N (O (G v0)))) (c4 (N (G kS)) (c5 fy mH (b6 (b5 lO (H (G lQ))) (J Y3 (J Vs a4)) (O (O (G v0)))) (c4 (O (I kS)) (c5 fx iH (b6 (b5 lO (F (G lQ))) (J Wa (J Wb a4)) (N (H v0))) (c4 (O (F oQ)) (c5 gi (N (H gP)) (b6 (b5 lO (N (H lQ))) (J Cx a4) (O (O (H v0)))) (c4 (N (F oQ)) (b6 (b5 lO (N (O (H lQ)))) (J (c7 Wl) a4) (I (F v0)))))))))))))))))) (J (d4 4095 (d9 (Z (N (I gQ)) (c7 Wl)))) (J (d4 4095 Em) (J (d4 4095 (d9 (Z (N (H gQ)) (c7 Jz)))) (J (d4 4095 Eb) (J (d4 4095 (d9 (j7 (c5 ft lL (b6 (b5 pJ (O (O (H lQ)))) (J (d4 2047 Ev) (J Ur a4)) (G (F v0))) (c4 oA (c5 fx iH (b6 (b5 pJ (I (F lQ))) (J X8 a4) (H (F v0))) (c4 (O (G gQ)) (c5 fy mH (b6 (b5 pJ (G (F lQ))) (J Y3 a4) (F (F v0))) (c4 (N (G gQ)) (b6 (b5 pJ (H (F lQ))) (J (c7 Di) (J (c7 V7) (J (c7 Wk) (J (c7 (C9 (O (F J9)) (J Wk (J V7 a4)) (N (O (H v0))))) (J (c7 (d9 (Z (N (F gP)) (c7 Di)))) (J (c7 Wi) (J (c7 Jz) (J (c7 Ev) a4)))))))) fV)))))))))) (J (d4 4095 (d9 (Z (O (H gQ)) (c7 E0)))) (J (d4 4095 X1) (J (d4 4095 Ka) (J (d4 4095 Y0) (J (d4 4095 (d9 (Z (N (F gQ)) (c7 Kb)))) (J (d4 4095 Do) (J (d4 4095 (d9 (Z (O (F gQ)) (c7 E0)))) (J (d4 4095 Ux) (J (d4 4095 Tt) (J (d4 4095 y3) a4)))))))))))))))))))))))))))))))))))))) fL) a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bz g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(2307936689:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k7 b7 (Ff b7) (g9 B1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp dH i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g9 B1 i=0
      . exact Or.inl hx0
      . by_cases hx1:g9 B1 i=b7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (cD Ik (Nat.le_of_not_lt h))
 have hfin:g9 (M7 C.gates B1) C.output=g7:=by
  rw [← dG,g9,cM,List.map_map]
  congr 1;unfold B1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=T8 (nu2:=1) (cN C.gates hF K6.1 K6.2.1 12 B1 (Ff b7) Ik eT hinv C.output hfin) hs (by rw [Ye];exact hN)
 rw [← K6.2.2] at hb
 exact bZ hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem fK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (2307936689:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124699__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cb:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,6]⟩,⟨.or,[0,8]⟩,⟨.or,[2,11]⟩,⟨.or,[1,9]⟩,⟨.or,[10,14]⟩,⟨.or,[4,13]⟩,⟨.or,[4,7]⟩,⟨.or,[5,15]⟩,⟨.or,[1,16]⟩,⟨.and,[13,20]⟩,⟨.or,[14,17]⟩,⟨.and,[18,19]⟩,⟨.or,[21,23]⟩,⟨.and,[12,22]⟩,⟨.or,[24,25]⟩],26⟩
theorem fI:PEqualNP.MetaComplexity.FanInTwo Cb:=by
 intro g hg
 simp only [Cb,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124699__k15_aux
open PEqualNP.Outside.V_meta_124699__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124699__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2307936689 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2307936689 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cb, fI, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => fK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
