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
namespace PEqualNP.Outside.V_meta_124930__k15_aux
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
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def n4:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def Hg (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q7 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Hg bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q7 bop uop AB s z s'/\i8 nu zs s') \/
   (0 < nu/\q7 bop uop AC s z s'/\i8 (nu - 1) zs s')
variable {bop uop goal}
lemma F5 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma L8 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=F5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma I0 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Z8 {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Fv {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using F5 (I0 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Fg {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Fi {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Fj {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Fe {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:q7 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Z8 (Fi hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Z8 (Fj hr ha hz) (ce z e)
lemma Ff {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i8 bop uop goal d zs s) (g:d<=nu2) :
  i8 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ft {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i8 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BX e,t,sub,Ff i (by omega)⟩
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
lemma Ex {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact de goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,I0 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,I0 hb f⟩)
lemma p3 {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Tn (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma To (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def L6 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Hg bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def o2:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L6 bop uop AB ls s z s'/\o2 nu z zs s') \/
   (0 < nu/\L6 bop uop AC ls s z s'/\o2 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:o2 bop uop goal nu ls zs s) :
  i8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Tv {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:o2 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  o2 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p3 (o6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Vc {k j:ac} {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:q7 bop uop k s0 z1 s1) (h2:q7 bop uop j s1 z2 s2)
  (v:¬ L6 bop uop j z1 s1 z2 s2) :
  (∃ s' ⊆ s0,q7 bop uop k s' z1 s2) \/
  (z2 < z1/\∃ sm,q7 bop uop j s0 z2 sm/\q7 bop uop k sm z1 s2):=by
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
def J0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J0 xs ys)
 | _,_=>False
lemma Tu (d:W ℕ) {xs ys:W ℕ} (h:J0 xs ys) :
  J0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Vp:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ J0 ys xs:=by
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
def r8 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q7 bop uop AB s0 z sm/\r8 bop uop un zs sm s) \/
   (0 < un/\q7 bop uop AC s0 z sm/\r8 bop uop (un - 1) zs sm s)
lemma Uk {u1 u2:ℕ} {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:r8 bop uop u2 q s1 s2) :
  r8 bop uop (u1+u2) (p++q) s0 s2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Vd {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:r8 bop uop un p s0 s1) (h2:q7 bop uop isU s1 z s2) :
  r8 bop uop (un+isU.toNat) (p++[z]) s0 s2:=by
 apply Uk h1
 cases isU with
 | false=>exact ⟨s2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨s2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Tc {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:i8 bop uop goal u2 q s1) :
  i8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Tr {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r8 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 s2:ad ℕ),
   n4 bop uop u un0 e s1->r8 bop uop un1 p s1 s2 ->
   n4 bop uop (u+p.length) (un0+un1) e s2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 s2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Fe hr i;have d:=ih (u+1) un0 un1 sm s2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Fe hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm s2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Ti:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r8 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r8 bop uop d L f e/\q7 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AB,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AC,0,f,by simp only[BR];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AG _,l,by simpa using i⟩⟩,k⟩
lemma Ui {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i8 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i8 bop uop goal m ys s')->¬ J0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r8 bop uop h l s0 s ->
   i8 bop uop goal f k s ->
   o2 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q7 bop uop n s z2 d ->
    i8 bop uop goal i k d ->
    L6 bop uop n (l.getLastD 0) s z2 d /\
    o2 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:L6 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg BU zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Ti prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Vc zu p zx with ⟨s',hs'sub,o⟩ | ⟨qa,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Z8 (Tr hs0 u) hs'sub
       have w:i8 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BR];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ex w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        F5 (Fv zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ft zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i8 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i8 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BR];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BR];omega,zc,by simpa using h1⟩⟩
       have zh:i8 bop uop goal m ys s0 :=
        Ff (Tc u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:J0 ys g:=by
        have qb:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[qb];exact Tu prev_rev.reverse (inl qa)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r8 bop uop (h+n.toNat) (l++[z2]) s0 d:=Vd x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Vf {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,o2 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ft h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i8 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Vp t (fun xs=>∃ s ⊆ g,i8 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Ui hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma Xy {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma Yo {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma y8 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC :=
 Xy L f c h1 h2
lemma j8 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC :=
 Yo L f s c h1 h2
lemma a8 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Ya {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma S4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Gz {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i5 (a b:ℕ):land a b=a&&&b:=rfl
lemma i0 (a b:ℕ):lor a b=a|||b:=rfl
lemma u7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i1 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by
 cases c<;>rfl
def b7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma U7 (x l:ℕ):b7 x l=(x/64^l) % 64:=by
 unfold b7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p7 (x:ℕ):b7 x 0=x % 64:=by rw[U7];simp
lemma p6 (x l:ℕ):b7 x (l+1)=b7 (x/64) l:=by
 rw[U7,U7,Nat.div_div_eq_div_mul,cn,co]
lemma v5 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p8 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,au,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ab:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l+b7 y l < 64) ->
  x+y < 64^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p7] using d 0 (AG L)
  have e:∀ l < L,b7 (x/64) l+b7 (y/64) l < 64:=fun l hl=>by
   simpa[p6] using d (l+1) (BB hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p7,p7,p7,g]
    | succ l=>rw[p6,p6,p6,h];exact f l (dd hl)
lemma m3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 y l<=b7 x l) ->
  x - y < 64^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p7] using g 0 (AG L)
  have d:∀ l < L,b7 (y/64) l<=b7 (x/64) l:=fun l hl=>by
   simpa[p6] using g (l+1) (BB hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b7 b l<=b7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p7] using h 0 (AG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p6] using h (l+1) (BB hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p7,p7,p7,f]
  | succ l=>rw[p6,p6,p6,i];exact e l (dd hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def k9 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k9 K rest
lemma v3:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32<=b7 x l):=by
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
  rw[e];unfold f7;have hm:(32+64*f7 L) % 64=32:=by omega
  have hd:(32+64*f7 L)/64=f7 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p7];exact h0
    | succ l=>rw[p6];exact i l (dd hl)
  . intro h;exact ⟨by simpa[p7] using h 0 (AG L),
     fun l hl=>by simpa[p6] using h (l+1) (BB hl)⟩
lemma S6 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  k9 K d < 64^d.length /\
  ∀ l < d.length,b7 (k9 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k9;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p7];simp only[BC];omega
    | succ l =>
     rw[p6];have g:((32+K - p.2)+64*k9 K e)/64=k9 K e:=by omega
     rw[g];simpa[BD] using f l (dd hl)
lemma v0 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bl {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma V3 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Vw {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Ut {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Ve {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Vx {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Wf {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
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
lemma K7 (L l:ℕ) (hl:l < L):b7 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o5
  cases l with
  | zero=>rw[p7];omega
  | succ l =>
   rw[p6];have d:(1+64*o5 L)/64=o5 L:=by omega
   rw[d];exact ih l (dd hl)
lemma Th (L:ℕ):f7 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f7 o5;rw[ih];omega
lemma Ux (L:ℕ):shiftRight (f7 L) 5=o5 L:=by
 change (f7 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,Th];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma M1 (x y l:ℕ):b7 (x^^^y) l=b7 x l^^^b7 y l:=by
 unfold b7;apply aw;intro r;simp only[ar,ay,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Gf {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Fo:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l=b7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p7] using d 0 (AG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p6] using d (l+1) (BB hl))
  omega
lemma Wg {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Wp {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma H9 (a b:ℕ):a<=a|||b:=by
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
lemma K9 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact H9 (a&&&b) a
lemma Ag (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact K9 b a
lemma Bc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have d:a|||b=b:=by
  apply aw;intro r;rw[au]
  cases ha:a.testBit r
  . simp
  . simp[h r ha]
 rw[<- d];exact H9 a b
end BitPacked
section MaskOps
def f0 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k5 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Gw (M a b:ℕ):f0 M a b=f0 M b a:=by
 simp[f0,bo,bl,Finset.pair_comm]
lemma r7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L7 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma D7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Fk {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k5 M' av (a&&&M')) (hb:k5 M' av (b&&&M'))
  (hz:z ∈ f0 M a b) :
  k5 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f0 M' a' b'):=by
 simp only[f0,bi,bh,bj] at hz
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
     . rw[t9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BZ];exact hb
       . rw[ha1,bl,D7 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,ct];exact inr (inr e)
         . rw[hb1,D7 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Fl {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k5 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  k5 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[L7 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨de _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v4 (M' w:ℕ):g2 M' w=AC<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Ev {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (f0 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,k5 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AC)).card<=zs.length /\
    k7 (f0 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AB:=by
   cases h:g2 M' f
   . rfl
   . rcases (v4 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[v4] at j l ⊢;simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AC\/g2 M' b=AC\/g2 M' z=AC
    . have i:k5 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v4 M' a).mp j with h0 | h1
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t9,h0,BZ];exact p
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bo,bn,cm];exact p
           . rw[t9,h1,bl,D7 (by rw[bn,cm])];right;left;rfl
       . rcases (v4 M' b).mp l with h0 | h1
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t9,h0,ct];exact k
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bn,cm];exact k
           . rw[t9,h1,D7 (by rw[bn,cm])];right;left;rfl
       . rcases (v4 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AB:=dg.mpr j;have hfb':g2 M' b=AB:=dg.mpr l;have hfz':g2 M' z=AB:=dg.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Fk av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k5 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,v4,v4,L7 z2];constructor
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
    . have i:k5 M' av (z&&&M'):=by
       rcases (v4 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,F5 hb' (by omega)⟩
    . rcases Fl z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k5 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,F5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k5 M' (insert (z&&&M') av) (w&&&M'):=by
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
def y0:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*y0 l
lemma Az (l:W ac) (i:ℕ):(y0 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y0]
 | cons b l ih =>
  cases i with
  | zero=>simp only[y0,Nat.testBit_zero,BC];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BD,<- ih i];congr 1;simp only[y0];cases b
   . simp
   . simp;omega
lemma W0 (w p:ℕ):beq (land w (CF 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r3 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CF 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CF 2 pq.2)) 0)) d
lemma bQ (d:W (ℕ×ℕ)) (w:ℕ):r3 d w=y0 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (r3 tl w))) (CC 2 (r3 tl w)) (beq (land w (CF 2 pq.1)) 0)=_;rw[W0,ih,bL,y0];cases w.testBit pq.1<;>simp
lemma bP (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=y0 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (q9 tl w))) (CC 2 (q9 tl w)) (beq (land w (CF 2 pq.2)) 0)=_;rw[W0,ih,bL,y0];cases w.testBit pq.2<;>simp
lemma Gd {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by
 simp only[cx,CA];by_cases h:r < l.length<;>simp[h]
lemma t8 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r3 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AB:=by
 rw[bQ,Az,Gd]
lemma t7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AB:=by
 rw[bP,Az,Gd]
lemma Yw (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a&&&b)=r3 d a&&&r3 d b:=by
 apply aw;intro r;rw[ar,t8,t8,t8];split_ifs<;>simp
lemma Zy (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a|||b)=r3 d a|||r3 d b:=by
 apply aw;intro r;rw[au,t8,t8,t8];split_ifs<;>simp
lemma Yu (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t7,t7,t7];split_ifs<;>simp
lemma Zc (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t7,t7,t7];split_ifs<;>simp
lemma Yx {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AC) (a:ℕ) :
  r3 d (M^^^a)=(2^d.length - 1)^^^r3 d a:=by
 apply aw;intro r;rw[ay,ax,t8,t8]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma Yv {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AC) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t7,t7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def M5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bd (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bd (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bd (p,q)).map fun q=>(p,q))
lemma Am (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u6 M d cells<->pq ∈ M5 M d cells:=by
 simp only[u6,M5,bp,BL,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bd (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Au (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u6 M d cells,
   M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=by
 intro pq e;rw[Am] at e;simp only[M5,BL,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure g0 where
 ls:ℕ
 pz:ℕ
 ws:W E
 deriving DecidableEq
inductive f3 where
 | nil:f3
 | cons:E->ℕ->ℕ->f3->f3
inductive f8 where
 | nil:f8
 | cons:E->ℕ->ℕ->ℕ->f8->f8
inductive d7 where
 | nil:d7
 | cons:E->ac->ℕ->ℕ->d7->d7
section FastEval
def y9 (n:ℕ) (f:ℕ->ac):ac:=f n
def R6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma i9 (n:ℕ) (f:ℕ->ac):y9 n f=f n:=rfl
lemma Cf {α:Type} (n:ℕ) (f:ℕ->α):R6 n f=f n:=rfl
lemma e7 (x y:ac):AA y AC x=(x||y):=by cases x<;>rfl
lemma G4 (x y:ac):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:ac} (h:AA AB t c=AC) :
 c=AC/\t=AC:=by cases c<;>simp_all
lemma f6 {c t:ac} (hc:c=AC) (ht:t=AC) :
 AA AB t c=AC:=by rw[hc];exact ht
def i4 (ls a b s:ℕ):ac:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def E5 (ls a s:ℕ):ac:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma Yy (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=AC:=by
 unfold i4;simp only[i1];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma Yj (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):E5 ls a s=AC:=by
 unfold E5;simp only[i1];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o7 (ls a b s:ℕ):i4 ls a b s=AC<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i4;simp only[i1]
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
def c7 (d:ac) (w:E):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def a6 (d:ac) (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (c7 d w) ih) ws
lemma x0 (d:ac):a6 d []=0:=rfl
lemma n0 (d:ac) (w:E) (ws:W E):a6 d (w::ws)=(c7 d w)|||a6 d ws:=rfl
lemma B0 (d:ac) (l1 l2:W E):a6 d (l1++l2)=a6 d l1|||a6 d l2:=by
 induction l1 with
 | nil=>simp[x0]
 | cons x xs ih=>simp[n0,ih,bk]
lemma z5 (d:ac) (l:W E):a6 d l.reverse=a6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,B0,ih,n0,n0,x0,ct,bl]
lemma l8 (d:ac) (ws:W E) (r:ℕ) :
  (a6 d ws).testBit r=ws.any (fun w=>(c7 d w).testBit r):=by
 induction ws with
 | nil=>simp[x0]
 | cons w ws ih=>simp[n0,ih]
def a5 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b6 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def J3 (d:ac):W E->W ℕ
 | []=>[]
 | _::tl =>
  let e:=J3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,s2::_=>lor (c7 d w2) s2::e
  | _,[]=>[0]
lemma Xc (d:ac):∀ ws:W E,
  J3 d ws=match ws with | []=>[] | _::tl=>a6 d tl::J3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J3
   simp only[ih];rfl
lemma g8 (ws:W E):a5 ws=a6 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a5 ws)=lor w.s0 (a6 AB ws);rw[ih]
lemma j0 (ws:W E):b6 ws=a6 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b6 ws)=lor w.s1 (a6 AC ws);rw[ih]
def i6:W E->ℕ
 | []=>0
 | w::tl=>lor w.tt (i6 tl)
lemma S0 {w:E} {ws:W E} (hm:w ∈ ws) {r:ℕ} (ht:w.tt.testBit r=AC) :
  (i6 ws).testBit r=AC:=by
 induction ws with
 | nil=>cases hm
 | cons x tl ih =>
  simp only[i6,i0,au,af];rcases aN.mp hm with rfl | d
  . exact inl ht
  . exact inr (ih d)
lemma Fy {w:E} {ws:W E} (hm:w ∈ ws):w.tt<=i6 ws :=
 Bc (fun _ ht=>S0 hm ht)
lemma Vg {x:ℕ} {w:E} {ws:W E} (hm:w ∈ ws):lor x w.tt<=lor x (i6 ws) :=
 Bc fun r h=>by
  simp only[i0,au,af] at h ⊢
  rcases h with hx | hw
  . exact inl hx
  . exact inr (S0 hm hw)
lemma Vh {a b:E} {ws:W E} (ha:a ∈ ws) (hb:b ∈ ws):lor a.tt b.tt<=i6 ws :=
 Bc fun r h=>by
  simp only[i0,au,af] at h
  rcases h with h1 | h2
  . exact S0 ha h1
  . exact S0 hb h2
def e5:W E->W E
 | []=>[]
 | a::tl=>a::tl.reverse
lemma I2 (ws:W E):AW (e5 ws) ws:=by
 cases ws with
 | nil=>exact List.Perm.refl _
 | cons a tl=>exact List.Perm.cons a (AO tl)
lemma Vy (d:ac) (ws:W E):a6 d (e5 ws)=a6 d ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e5,n0,z5]
lemma F6 (ws:W E):a5 (e5 ws)=a5 ws:=by
 rw[g8,g8,Vy]
def h8:W E->f3
 | []=>.nil
 | w::tl=>.cons w (a5 tl) (lor w.tt (i6 tl)) (h8 tl)
def d5:W E->f8
 | []=>.nil
 | w::tl=>.cons w (b6 tl) (a5 tl) (lor w.tt (i6 tl)) (d5 tl)
def e4 (ck:E->ac):W E->d7
 | []=>.nil
 | w::tl=>.cons w (ck w) (b6 tl) (lor w.tt (i6 tl)) (e4 ck tl)
def M9 (l:f3):W E:=f3.rec (motive:=fun _=>W E) [] (fun w _ _ _ ih=>w::ih) l
def j9 (l:f8):W E:=f8.rec (motive:=fun _=>W E) [] (fun w _ _ _ _ ih=>w::ih) l
def l5 (l:d7):W E:=d7.rec (motive:=fun _=>W E) [] (fun w _ _ _ _ ih=>w::ih) l
lemma Al (ws:W E):M9 (h8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::M9 (h8 tl)=w::tl;rw[ih]
lemma g5 (ws:W E):j9 (d5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::j9 (d5 tl)=w::tl;rw[ih]
lemma m4 (ck:E->ac) (ws:W E):l5 (e4 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l5 (e4 ck tl)=w::tl;rw[ih]
def U9 (ws:W E) (s0 tt:ℕ) (sl:f3) (k:ℕ->ℕ->f3->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->f3->ac) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def V0 (ws:W E) (s0 s1 tt:ℕ) (sl:f8) (k:ℕ->ℕ->ℕ->f8->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f8->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def T8 (ws:W E) (s0 s1 tt:ℕ) (sl:d7) (k:ℕ->ℕ->ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d7->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def S7 (ws:W E) (s0 s1 dup tt:ℕ) (sl:d7) (k:ℕ->ℕ->ℕ->ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->d7->ac) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def M2 (pz d:ℕ) (ws:W E) (s0 s1 tt:ℕ) (sl:d7) (k:ℕ->ℕ->ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d7->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Ce (ws:W E) (k:ℕ->f8->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>V0 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Cb (pz d:ℕ) (ws:W E) (k:ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>M2 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Gu (ws:W E) (k:ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>T8 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Gg (ws:W E) (k:ℕ->ℕ->d7->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 0 .nil)
  (fun a tl _=>S7 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Cd (ws:W E) (k:ℕ->f3->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>U9 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma Vz (ws:W E):∀ d k,
  U9 ws (a5 d) (i6 d) (h8 d) k =
   k (a5 (ws.reverse++d)) (i6 (ws.reverse++d)) (h8 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change U9 tl (a5 (w::d)) (i6 (w::d)) (h8 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma Wa (ws:W E):∀ d k,
  V0 ws (a5 d) (b6 d) (i6 d) (d5 d) k =
   k (a5 (ws.reverse++d)) (b6 (ws.reverse++d)) (i6 (ws.reverse++d)) (d5 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change V0 tl (a5 (w::d)) (b6 (w::d)) (i6 (w::d)) (d5 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma Uq (ws:W E):∀ d k,
  T8 ws (a5 d) (b6 d) (i6 d) (e4 (fun _=>AB) d) k =
   k (a5 (ws.reverse++d)) (b6 (ws.reverse++d)) (i6 (ws.reverse++d)) (e4 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change T8 tl (a5 (w::d)) (b6 (w::d)) (i6 (w::d)) (e4 (fun _=>AB) (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma Vr (pz d:ℕ) (ws:W E):∀ e k,
  M2 pz d ws (a5 e) (b6 e) (i6 e) (e4 (fun w=>beq (land (sub pz w.c) d) d) e) k =
   k (a5 (ws.reverse++e)) (b6 (ws.reverse++e)) (i6 (ws.reverse++e)) (e4 (fun w=>beq (land (sub pz w.c) d) d) (ws.reverse++e)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro e k
  have h1:∀ (b:ac),beq (land (sub pz w.c) d) d=b ->
    e4 (fun w=>beq (land (sub pz w.c) d) d) (w::e) =
     .cons w b (b6 e) (lor w.tt (i6 e)) (e4 (fun w=>beq (land (sub pz w.c) d) d) e):=fun b hb=>by
   simp only[e4,hb]
  change AA (motive:=fun _=>ac)
   (M2 pz d tl (a5 (w::e)) (b6 (w::e)) (i6 (w::e)) (.cons w AB (b6 e) (lor w.tt (i6 e)) (e4 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (M2 pz d tl (a5 (w::e)) (b6 (w::e)) (i6 (w::e)) (.cons w AC (b6 e) (lor w.tt (i6 e)) (e4 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (beq (land (sub pz w.c) d) d)=_
  cases hc:beq (land (sub pz w.c) d) d <;>
  . rw[<- h1 _ hc,ih];simp only[be,bd,AF]
lemma V5 (ws:W E) (k:ℕ->f3->ac) :
  Cd ws k=k (a5 ws) (h8 (e5 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change U9 tl (a5 []) (i6 []) (h8 []) _=_;rw[Vz];simp only[AN,e5,h8];congr 1;change lor a.s0 (a5 tl.reverse)=lor a.s0 (a5 tl);rw[g8,g8,z5]
lemma V6 (ws:W E) (k:ℕ->f8->ac) :
  Ce ws k=k (a5 ws) (d5 (e5 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change V0 tl (a5 []) (b6 []) (i6 []) (d5 []) _=_;rw[Wa];simp only[AN,e5,d5];congr 1;change lor a.s0 (a5 tl.reverse)=lor a.s0 (a5 tl);rw[g8,g8,z5]
lemma U8 (pz d:ℕ) (ws:W E) (k:ℕ->d7->ac) :
  Cb pz d ws k=k (a5 ws) (e4 (fun w=>beq (land (sub pz w.c) d) d) (e5 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change M2 pz d tl (a5 []) (b6 []) (i6 []) (e4 (fun w=>beq (land (sub pz w.c) d) d) []) _=_;rw[Vr];simp only[AN,e5,e4];congr 1;change lor a.s0 (a5 tl.reverse)=lor a.s0 (a5 tl);rw[g8,g8,z5]
lemma Gh (ws:W E) (k:ℕ->d7->ac) :
  Gu ws k=k (a5 ws) (e4 (fun _=>AB) (e5 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change T8 tl (a5 []) (b6 []) (i6 []) (e4 (fun _=>AB) []) _=_;rw[Uq];simp only[AN,e5,e4];congr 1;change lor a.s0 (a5 tl.reverse)=lor a.s0 (a5 tl);rw[g8,g8,z5]
def e9:W E->ℕ
 | []=>0
 | w::tl=>w.s1|||e9 tl
def c8:W E->ℕ
 | []=>0
 | w::tl=>(w.s1&&&e9 tl)|||c8 tl
lemma M0 (l1 l2:W E):e9 (l1++l2)=e9 l1|||e9 l2:=by
 induction l1 with
 | nil=>simp[e9]
 | cons w tl ih=>simp[e9,ih,bk]
lemma U5 (l1 l2:W E):c8 (l1++l2)=(e9 l1&&&e9 l2)|||c8 l1|||c8 l2:=by
 induction l1 with
 | nil=>simp[e9,c8]
 | cons w tl ih =>
  simp only[ci,c8,e9,M0,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (e9 tl).testBit r<;>cases (e9 l2).testBit r<;>cases (c8 tl).testBit r<;>cases (c8 l2).testBit r<;>rfl
lemma I1 (l:W E):e9 l.reverse=e9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,M0,ih];simp[e9,bl]
lemma Fx (ws:W E):e9 ws=b6 ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w.s1|||e9 tl=lor w.s1 (b6 tl);rw[ih];rfl
lemma L5 (l:W E):c8 l.reverse=c8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,U5,I1,ih];simp only[e9,c8,ct,Nat.and_zero];rw[bo,bl]
lemma Aw (ws:W E):c8 (e5 ws)=c8 ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e5,c8,I1,L5]
lemma Tp (ws:W E):∀ d k,
  S7 ws (a5 d) (b6 d) (c8 d) (i6 d) (e4 (fun _=>AB) d) k =
   k (a5 (ws.reverse++d)) (b6 (ws.reverse++d)) (c8 (ws.reverse++d)) (i6 (ws.reverse++d)) (e4 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k
  have hd:lor (c8 d) (land w.s1 (b6 d))=c8 (w::d):=by
   rw[<- Fx];change c8 d|||(w.s1&&&e9 d)=(w.s1&&&e9 d)|||c8 d;exact bl _ _
  change S7 tl (a5 (w::d)) (b6 (w::d)) (lor (c8 d) (land w.s1 (b6 d))) (i6 (w::d)) (e4 (fun _=>AB) (w::d)) k=_;rw[hd,ih];simp only[be,bd,AF]
lemma Fp (ws:W E) (k:ℕ->ℕ->d7->ac) :
  Gg ws k=k (a5 ws) (c8 ws) (e4 (fun _=>AB) (e5 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change S7 tl (a5 []) (b6 []) (c8 []) (i6 []) (e4 (fun _=>AB) []) _=_;rw[Tp];simp only[AN,e5,e4]
  have hs0:lor a.s0 (a5 tl.reverse)=a5 (a::tl):=by
   change lor a.s0 (a5 tl.reverse)=lor a.s0 (a5 tl);rw[g8,g8,z5]
  have d:lor (c8 tl.reverse) (land a.s1 (b6 tl.reverse))=c8 (a::tl):=by
   rw[<- Fx,I1,L5];change c8 tl|||(a.s1&&&e9 tl)=(a.s1&&&e9 tl)|||c8 tl;exact bl _ _
  rw[hs0,d]
lemma Ax (ws:W E) (r:ℕ) :
  (e9 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[e9]
 | cons w tl ih=>simp[e9,ih]
lemma H4 (ws:W E) (r:ℕ) :
  (c8 ws).testBit r=AB ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AC->w2.s1.testBit r=AC->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[c8,au,ar,BQ,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(e9 tl).testBit r=AC:=by
     rw[Ax,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(e9 tl).testBit r=AC:=by
     rw[Ax,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v8 (ws:W E) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z6 (ws:W E):∀ s d k,
  v8 ws s d k=k (s|||e9 ws) (d|||(s&&&e9 ws)|||c8 ws):=by
 induction ws with
 | nil=>intro s d k;simp[v8,e9,c8]
 | cons w tl ih =>
  intro s d k;change v8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[e9,i0,bk]
  . simp only[e9,c8,i0,i5];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (e9 tl).testBit r<;>cases (c8 tl).testBit r<;>rfl
def Gx (ws:f8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=f8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Wj (ws:f8):∀ s d k,Gx ws s d k=v8 (j9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def j3 (d:ℕ) (w:E):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z9 (d:ℕ) (w:E):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m7 (d:ℕ):W E->ℕ
 | []=>0
 | w::tl=>z9 d w|||m7 d tl
lemma T6 (d:ℕ) (l1 l2:W E) :
  m7 d (l1++l2)=m7 d l1|||m7 d l2:=by
 induction l1 with
 | nil=>simp[m7]
 | cons w tl ih=>simp[m7,ih,bk]
lemma Ak (d:ℕ) (l:W E):m7 d l.reverse=m7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,T6,ih];simp[m7,bl]
lemma Vk (d:ℕ) (ws:W E) (r:ℕ) :
  (m7 d ws).testBit r=ws.any (fun w=>(z9 d w).testBit r):=by
 induction ws with
 | nil=>simp[m7]
 | cons w tl ih=>simp[m7,ih]
def o8 (d:ℕ) (ws:W E) (e:ℕ) (k:ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma U4 (d:ℕ) (ws:W E):∀ e k,
  o8 d ws e k=(ws.all (j3 d)&&k (e|||m7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,m7]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[i1,ih,all_cons,j3,z9,m7,i0,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def M8 (d:ℕ) (ws:f8) (e:ℕ) (k:ℕ->ac):ac:=f8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Wi (d:ℕ) (ws:f8):∀ e k,M8 d ws e k=o8 d (j9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (M8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (M8 d tl (lor e w.a0) k) (M8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def j4 (f:ℕ) (ws:W E):ac:=v8 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma G0 (d:ℕ) (ws:W E) :
  j4 d ws=(ws.all (j3 (d^^^c8 ws))&&beq (m7 (d^^^c8 ws) ws) d):=by
 unfold j4;rw[z6,U4];simp
def Ap (k h g f:ℕ) (i j:W E) (e:f8):ac :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun s2 d2 =>
 Gx e s2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    M8 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A3 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def e6 (e f d:W E):W E:=e.reverse++(f.reverse++d)
lemma S5 (g:ℕ) (nw:E) (e f:W E) (d:f8) :
  Ap g nw.s0 nw.s1 nw.a0 e f d =
   j4 g (nw::e6 e f (j9 d)):=by
 unfold Ap;rw[z6,z6,Wj,z6,G0]
 have i :
   ((((0|||(nw.s1&&&e9 e)|||c8 e) |||
    ((nw.s1|||e9 e)&&&e9 f)|||c8 f) |||
    (((nw.s1|||e9 e)|||e9 f)&&&e9 (j9 d))|||c8 (j9 d))) =
   c8 (nw::e6 e f (j9 d)):=by
  simp only[e6,c8,U5,M0,L5,I1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (e9 e).testBit r<;>cases (c8 e).testBit r <;>
  cases (e9 f).testBit r<;>cases (c8 f).testBit r <;>
  cases (e9 (j9 d)).testBit r<;>cases (c8 (j9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^c8 (nw::e6 e f (j9 d)) from congrArg (g^^^·) i]
 set h:=g^^^c8 (nw::e6 e f (j9 d))
 simp only[i1,Wi,U4,e6,all_cons,all_append,all_reverse,
  j3,z9,m7,T6,Ak,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ba (ws:d7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Gb (ws:d7):∀ s d k,Ba ws s d k=v8 (l5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def E0 (d:ℕ) (ws:d7) (e:ℕ) (k:ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ga (d:ℕ) (ws:d7):∀ e k,E0 d ws e k=o8 d (l5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (E0 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (E0 d tl (lor e w.a0) k) (E0 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def S2 (j m k l:ℕ) (e:E) (h i:W E) (f:d7):ac :=
 v8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v8 i s1 d1 fun s2 d2 =>
 Ba f s2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AB
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      E0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      E0 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      E0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma D1 (i:ℕ) (nw d:E) (f g:W E) (e:d7) :
  S2 i nw.s0 nw.s1 nw.a0 d f g e =
   j4 i (nw::d::e6 f g (l5 e)):=by
 unfold S2;rw[z6,z6,Gb,z6,G0]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&e9 f)|||c8 f) |||
    ((lor nw.s1 d.s1|||e9 f)&&&e9 g)|||c8 g) |||
    (((lor nw.s1 d.s1|||e9 f)|||e9 g)&&&e9 (l5 e))|||c8 (l5 e))) =
   c8 (nw::d::e6 f g (l5 e)):=by
  simp only[e6,c8,e9,U5,M0,L5,I1,i5,i0];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (e9 f).testBit r <;>
  cases (c8 f).testBit r<;>cases (e9 g).testBit r<;>cases (c8 g).testBit r <;>
  cases (e9 (l5 e)).testBit r<;>cases (c8 (l5 e)).testBit r<;>rfl
 rw[show xor i _=i^^^c8 (nw::d::e6 f g (l5 e)) from congrArg (i^^^·) j]
 set h:=i^^^c8 (nw::d::e6 f g (l5 e))
 simp only[i1,Ga,U4,e6,all_cons,all_append,all_reverse,
  j3,z9,m7,T6,Ak,i0,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def S1 (k h g f:ℕ) (i j:W E) (e:d7):ac :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun s2 d2 =>
 Ba e s2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   E0 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma R7 (g:ℕ) (nw:E) (e f:W E) (d:d7) :
  S1 g nw.s0 nw.s1 nw.a0 e f d =
   j4 g (nw::e6 e f (l5 d)):=by
 unfold S1;rw[z6,z6,Gb,z6,G0]
 have i :
   ((((0|||(nw.s1&&&e9 e)|||c8 e) |||
    ((nw.s1|||e9 e)&&&e9 f)|||c8 f) |||
    (((nw.s1|||e9 e)|||e9 f)&&&e9 (l5 d))|||c8 (l5 d))) =
   c8 (nw::e6 e f (l5 d)):=by
  simp only[e6,c8,U5,M0,L5,I1];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (e9 e).testBit r<;>cases (c8 e).testBit r <;>
  cases (e9 f).testBit r<;>cases (c8 f).testBit r <;>
  cases (e9 (l5 d)).testBit r<;>cases (c8 (l5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^c8 (nw::e6 e f (l5 d)) from congrArg (g^^^·) i]
 set h:=g^^^c8 (nw::e6 e f (l5 d))
 simp only[i1,Ga,U4,e6,all_cons,all_append,all_reverse,
  j3,z9,m7,T6,Ak,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Bv (d:ℕ) (ws:W E)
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
lemma Gi (d:ℕ) (ws:W E) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Bv d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!j3 d w) with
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
   match f++l.filter (fun w=>!j3 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BM];have g:(!j3 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,i1,↓reduceIte] using this
       . simp only[ci,Nat.beq,i1];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Bv;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Gr (d:ℕ) (ws:d7)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 d7.rec (motive:=fun _=>ℕ->ℕ->ac)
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
lemma Fz (d:ℕ) (ws:d7) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Gr d ws k0 k1 k2 k3=Bv d (l5 ws) k0 k1 k2 k3:=by
 have go:∀ (l:d7) (v1 v2:ℕ),
   d7.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ _ _ _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    (l5 l) v1 v2:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl ih =>
   intro v1 v2;dsimp only[l5];rw[ih v1 (succ w.tt),ih (succ w.tt) 0,ih v1 v2];rfl
 exact go ws 0 0
def G5 (z:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma Zz (z:ℕ) (ws:W E):G5 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (G5 z xs) AC (beq z x.tt)=_;rw[i1,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def u5 (d z:ℕ) (ws:W E):ac:=AA (AA (AA AC AB (G5 z ws)) AB (beq z d)) AB (beq z 0)
def m9 (z:ℕ) (ws:W E):ac:=AA (AA AC AB (G5 z ws)) AB (beq z 0)
def n1 (d z:ℕ) (ws:W E):ac:=AA (AA AC AB (G5 z ws)) AB (beq z d)
lemma Ge {d z:ℕ} {ws:W E} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map E.tt) :
  u5 d z ws=AC:=by
 unfold u5;simp only[i1,Zz]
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
lemma Ts {d z:ℕ} {ws:W E} (h:u5 d z ws=AC) :
  m9 z ws=AC:=by
 unfold u5 at h;unfold m9;simp only[i1] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G5 z ws<;>simp_all
lemma Uc {d z:ℕ} {ws:W E} (h:u5 d z ws=AC) :
  n1 d z ws=AC:=by
 unfold u5 at h;unfold n1;simp only[i1] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G5 z ws<;>simp_all
def Cz (xs d:W E) (k:W E->ac):ac:=AD (motive:=fun _=>W E->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Hf (xs:W E):∀ d k,Cz xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change Cz xs (x::d) k=_;rw[ih];simp
def Cg (xs ys:W E) (k:W E->ac):ac :=
 AD (motive:=fun _=>(W E->ac)->ac) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Hb (xs ys:W E):∀ k,Cg xs ys k=k (xs++ys):=by
 induction xs with
 | nil=>intro _;rfl
 | cons x tl ih=>intro k;change Cg tl ys (fun r=>k (x::r))=_;rw[ih];rfl
def Bq (l:f3) (d:W E) (k:W E->ac):ac :=
 f3.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Br (l:f8) (d:W E) (k:W E->ac):ac :=
 f8.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Bh (l:d7) (d:W E) (k:W E->ac):ac :=
 d7.rec (motive:=fun _=>W E->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Gn (l:f3):∀ d k,Bq l d k=k ((M9 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>intro d k;change Bq tl (w::d) k=_;rw[ih];simp[M9]
lemma Go (l:f8):∀ d k,Br l d k=k ((j9 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Br tl (w::d) k=_;rw[ih];simp[j9]
lemma Gm (l:d7):∀ d k,Bh l d k=k ((l5 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Bh tl (w::d) k=_;rw[ih];simp[l5]
def q6:W E->Option (E×W E)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match q6 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Ao (xs:W E) (h:E):q6 (xs++[h])=some (h,xs):=by
 induction xs with
 | nil=>rfl
 | cons x tl ih =>
  cases tl with
  | nil=>rfl
  | cons y ys=>change (match q6 ((y::ys)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[ih]
def n6 (f e d:W E):W E :=
 match q6 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma Wn (initP:W E) (h:E) (e d:W E) :
  n6 (initP++[h]) e d=h::(d.reverse++(e++initP)):=by
 simp[n6,Ao]
lemma B1 (f e d:W E):AW (n6 f e d) (e6 f e d):=by
 unfold n6 e6
 cases f with
 | nil =>
  simp only[q6,BN,cq];exact (List.perm_append_comm.trans ((AO e).symm.append (AO d)))
 | cons x xs =>
  have g:∃ initP h,x::xs=initP++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::xs) (by simp);exact ⟨(x::xs).dropLast,(x::xs).getLast (by simp),this.symm⟩
  rcases g with ⟨initP,h,i⟩;rw[i,Ao,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AO d).append ((AO e).symm.append (AO initP).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right d List.perm_append_comm).trans
     (by rw[bd];exact List.Perm.refl _)))
def L3 (d e:W E) (k:ac->E->W E->ac):ac :=
 AD (motive:=fun _=>(ac->E->W E->ac)->ac)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>ac)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Cg e initP fun m=>k hasH h m)
lemma Aj (e f:W E) (k:ac->E->W E->ac) :
  L3 e f k =
   match q6 e with
   | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ f
   | some (h,initP)=>k AC h (f++initP):=by
 have go:∀ (l:W E) (c:ac->E->W E->ac),
   AD (motive:=fun _=>(ac->E->W E->ac)->ac)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x tl ih c=>AD (motive:=fun _=>ac) (c AC x []) (fun _ _ _=>ih fun d h tail=>c d h (x::tail)) tl)
    l c =
   match q6 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x tl ih =>
   intro c
   cases tl with
   | nil=>rfl
   | cons y ys =>
    have i:∃ h' t',q6 (y::ys)=some (h',t'):=by
     have g:=(List.dropLast_append_getLast (l:=y::ys) (by simp)).symm;exact ⟨(y::ys).getLast (by simp),(y::ys).dropLast,(congrArg q6 g).trans (Ao _ _)⟩
    obtain ⟨h',t',j⟩:=i;exact (ih (fun d h tail=>c d h (x::tail))).trans (by simp[q6,j])
 unfold L3;rw[go]
 cases q6 e with
 | none=>simp[Hb]
 | some p=>simp[Hb]
def J1 (e f:W E) (d:f3) (k:W E->ac):ac :=
 L3 e f fun hasH h m=>Bq d m fun r0=>AA (k r0) (k (h::r0)) hasH
def E4 (e f:W E) (d:f8) (k:W E->ac):ac :=
 L3 e f fun hasH h m=>Br d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z8 (e f:W E) (d:d7) (k:W E->ac):ac :=
 L3 e f fun hasH h m=>Bh d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma Bb (e f:W E) (d:f3) (k:W E->ac) :
  J1 e f d k=k (n6 e f (M9 d)):=by
 unfold J1 n6;rw[Aj]
 cases q6 e with
 | none=>simp[Gn]
 | some p=>simp[Gn]
lemma r9 (e f:W E) (d:f8) (k:W E->ac) :
  E4 e f d k=k (n6 e f (j9 d)):=by
 unfold E4 n6;rw[Aj]
 cases q6 e with
 | none=>simp[Go]
 | some p=>simp[Go]
lemma z7 (e f:W E) (d:d7) (k:W E->ac) :
  z8 e f d k=k (n6 e f (l5 d)):=by
 unfold z8 n6;rw[Aj]
 cases q6 e with
 | none=>simp[Gm]
 | some p=>simp[Gm]
lemma Yd {l1 l2:W E} (h:AW l1 l2):e9 l1=e9 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[e9,ih]
 | swap x y l=>simp[e9,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Yc {l1 l2:W E} (h:AW l1 l2):c8 l1=c8 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih =>
  have hs:=Yd ‹_›;simp[c8,hs,ih]
 | swap x y l =>
  simp only[c8,e9];apply aw;intro r;simp only[au,ar]
  cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (e9 l).testBit r<;>cases (c8 l).testBit r<;>rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Wh (d:ℕ) {l1 l2:W E} (h:AW l1 l2):m7 d l1=m7 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[m7,ih]
 | swap x y l=>simp[m7,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Gc (d:ℕ) {l1 l2:W E} (h:AW l1 l2):j4 d l1=j4 d l2:=by
 rw[G0,G0,Yc h,Wh _ h]
 have e:l1.all (j3 (d^^^c8 l2))=l2.all (j3 (d^^^c8 l2)):=by
  cases ha:l1.all (j3 (d^^^c8 l2))<;>cases hb:l2.all (j3 (d^^^c8 l2))
  . rfl
  . exfalso;rw[bt] at hb;have:l1.all (j3 (d^^^c8 l2))=AC:=bt.mpr (fun x hx=>hb x (h.subset hx));rw[this] at ha;cases ha
  . exfalso;rw[bt] at ha;have:l2.all (j3 (d^^^c8 l2))=AC:=bt.mpr (fun x hx=>ha x (h.symm.subset hx));rw[this] at hb;cases hb
  . rfl
 rw[e]
lemma D4 (g:ℕ) (nw:E) (e f d:W E) :
  j4 g (nw::n6 e f d)=j4 g (nw::e6 e f d) :=
 Gc g (List.Perm.cons nw (B1 e f d))
lemma z3 (h:ℕ) (nw d:E) (f g e:W E) :
  j4 h (nw::d::n6 f g e)=j4 h (nw::d::e6 f g e) :=
 Gc h (List.Perm.cons nw (List.Perm.cons d (B1 f g e)))
lemma I5 (d:ac) {l1 l2:W E} (h:AW l1 l2):a6 d l1=a6 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n0,ih]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
def w3 (d:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Gs (d:ℕ) (ws:W E):w3 d ws=(ws.map E.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w3];rfl
  | cons _ _=>simp[w3]
def w5 (nb:ac) (d e:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B7 (nb:ac) (f d e:ℕ) (ws:W E):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def i2 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma x6 (ws:W E):i2 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change i2 _+1=_+1;rw[ih]
def j1 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j2 (d tt g h f e i:ℕ) (a b:E) (k:E->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Bw (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (l j:W E):ac :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (a5 l) (a5 j)) a.a0;
      AE (motive:=fun _=>ac) AB (fun tt _ =>
      AE (motive:=fun _=>ac) AB (fun m _ =>
      AE (motive:=fun _=>ac) AB (fun n _ =>
       Cz l j fun r =>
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
     (u5 k tt ws))
    (beq (land f d) d))
  (E5 ls a.tt tt)
def s3 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W E->ac) (ws:W E):W E->W E->ac:=fun l f=>AD (motive:=fun _=>W E->ac) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Bw k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev y7:=E->E->ℕ->ℕ->W E->W E->f3->ℕ->ac
abbrev q5:=E->E->ℕ->ℕ->ℕ->ℕ->W E->W E->f8->ℕ->ac
abbrev t5:=E->ac->E->ac->ℕ->ℕ->W E->W E->d7->ℕ->ac
abbrev K3:=E->E->W E->W E->f3->ℕ->ℕ->ℕ->ℕ->ℕ->ac
abbrev K4:=E->E->W E->W E->d7->ℕ->ac
def S8 (e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (n o:W E) (i:f3) (tt k l h g:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j1 d tt k l h g m a b fun nw =>
     J1 n o i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (m9 tt ws))
  (beq (land f e) e)
def T3 (k e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (o p:W E) (i:f3) (tt l m h g:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j2 d tt l m h g n a b fun nw =>
     J1 o p i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n1 k tt ws))
  (beq (land f e) e)
def F7 (p f d pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (n j:ℕ) (m o:W E) (k:f3) (tt:ℕ):ac :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (S8 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def F8 (m q f d pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (o j:ℕ) (n p:W E) (k:f3) (tt:ℕ):ac :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (T3 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def H0 (h j:y7) (a:E) (i:W E) (k:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s0)) AC (j a b f d i g e (lor a.tt b.tt))) AC (h a b f d i g e (land a.tt b.tt)))
  k m0 p0
def Ed (ls:ℕ) (j h:y7) (a:E) (i:W E) (k:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a b f d i g e tt) AB (ble tt ls))
     (AA (h a b f d i g e (lor a.tt b.tt)) AC (j a b f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p0
def Ec (ls:ℕ) (f j:y7) (a:E) (i:W E) (k:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s0)) AC (j a b g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a b g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a b g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p0
def O2 (ls:ℕ) (h:y7) (a:E) (j:W E) (i:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (h a b f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p0
def N2 (h:y7) (a:E) (j:W E) (i:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (h a b f d j g e (lor a.tt b.tt)))
  i m0 p0
def O1 (ls:ℕ) (j h:y7) (a:E) (i:W E) (k:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a b f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (N2 h a i d (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p0
def O3 (e h:y7) (l1:f3) (d:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih g d=>AA (ih (a::g) (lor d a.s0)) AC (H0 e h a g f [] d))
  l1 d p0
def Cu (ls:ℕ) (e g:y7) (l1:f3) (d:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih h d =>
   AA (ih (a::h) (lor d a.s0)) AC (AA
     (AA (Ec ls e g a h f [] d) (Ed ls e g a h f [] d) (ble a.tt ls))
     (H0 e g a h f [] d) (beq a.tt ls)))
  l1 d p0
def O4 (ls:ℕ) (h f:y7) (l1:f3) (d:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih g d =>
   AA
    (AA (ih (a2::g) (lor d a2.s0)) AC
     (AA (O1 ls h f a2 g e [] d) (O2 ls f a2 g e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def G3 (ls:ℕ) (d e:y7) (l1:f3):ac :=
 AA
  (f3.rec (motive:=fun _=>ac) AB
   (fun a _ _ f _ =>
    AA (Cu ls d e l1 [] 0)
     (AA (O4 ls d e f [a] a.s0) AC (H0 d e a [] f [] 0))
     (beq a.tt ls))
   l1)
  (O3 d e l1 [] 0)
  (beq ls 0)
def Y9 (m:ℕ) (dA dO:K3) (a:E) (zt zl zh:ℕ) (l:W E) (n:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Cm (n ls:ℕ) (dO:K3) (a:E) (zt zl zh:ℕ) (m:W E) (l:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
def By (n:ℕ) (dO:K3) (a:E) (zt zl zh:ℕ) (m:W E) (l:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Cl (m ls:ℕ) (dA dO:K3) (a:E) (zt zl zh:ℕ) (l:W E) (n:f3) (m0:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
    (AA (By m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Co (g ls:ℕ) (dA dO:K3) (l1:f3) (d:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Cl g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Cm g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Cn (g:ℕ) (dA dO:K3) (l1:f3) (d:W E) (p0:ℕ):ac :=
 f3.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Y9 g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F9 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E)
  (j:f3) (_pre:W E) (_pre0:ℕ):ac :=
 let dA:=S8 e d pz f ws
 let dO:=T3 i e d pz f ws
 AA
  (f3.rec (motive:=fun _=>ac) AB
   (fun a _ _ h _ =>
    AA
     (G3 ls (F7 g e d pz f ws) (F8 i g e d pz f ws) j)
     (AA (Co g ls dA dO h [a] a.s0) AC (Y9 g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   j)
  (Cn g dA dO j [] 0)
  (beq ls 0)
def E2 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (t:ac) (a b:E) (z1 y:ℕ) (v z:W E) (s:f3) (tt i n u:ℕ):ac :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:E->W E->ac):ac :=
  AA AB
   (let x:=xor l m
    AA
     (j1 e tt n u m l x a b fun nw=>J1 v z s fun r=>k nw r)
     (j2 e tt n u m l x a b fun nw=>J1 v z s fun r=>k nw r)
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
def M3 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (p:f3) (_pre:W E) (_pre0:ℕ):ac :=
 G3 ls
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (E2 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (E2 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  p
def y4 (j m:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def C9 (ls:ℕ) (m j:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def C8 (ls:ℕ) (g m:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def C4 (ls:ℕ) (j:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def B6 (j:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def C3 (ls:ℕ) (m j:q5) (a:E) (k:W E) (l:f8) (m0:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (B6 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def C5 (f i:q5) (l2:f8) (d:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (y4 f i a h g [] e d))
  l2 d p1 p0
def C6 (ls:ℕ) (e h:q5) (l2:f8) (d:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (C8 ls e h a i g [] f d) (C9 ls e h a i g [] f d) (ble a.tt ls))
     (y4 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def C7 (ls:ℕ) (i g:q5) (l2:f8) (d:W E) (p1 p0:ℕ):ac :=
 f8.rec (motive:=fun _=>W E->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (C3 ls i g a2 h e [] f d) (C4 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def v6 (ls:ℕ) (d e:q5) (l2:f8):ac :=
 AA
  (f8.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ f _ =>
    AA (C6 ls d e l2 [] 0 0)
     (AA (C7 ls d e f [a] a.s1 a.s0) AC (y4 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (C5 d e l2 [] 0 0)
  (beq ls 0)
def H1 (h j:t5) (a:E) (ka:ac) (i:W E) (k:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Ef (ls:ℕ) (j h:t5) (a:E) (ka:ac) (i:W E) (k:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Ee (ls:ℕ) (f j:t5) (a:E) (ka:ac) (i:W E) (k:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def O6 (ls:ℕ) (h:t5) (a:E) (ka:ac) (j:W E) (i:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def N3 (h:t5) (a:E) (ka:ac) (j:W E) (i:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def O5 (ls:ℕ) (j h:t5) (a:E) (ka:ac) (i:W E) (k:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (N3 h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def O7 (e i:t5) (l1:d7) (g:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (H1 e i a ka h f [] d))
  l1 g p1
def Cv (ls:ℕ) (d g:t5) (l1:d7) (i:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Ee ls d g a ka h f [] e) (Ef ls d g a ka h f [] e) (ble a.tt ls))
     (H1 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def O8 (ls:ℕ) (h f:t5) (l1:d7) (i:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (O5 ls h f a2 ka2 g d [] e) (O6 ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def u0 (ls:ℕ) (d e:t5) (l1:d7):ac :=
 AA
  (d7.rec (motive:=fun _=>ac) AB
   (fun a ka _ _ f _ =>
    AA (Cv ls d e l1 [] 0)
     (AA (O8 ls d e f [a] a.s1) AC (H1 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (O7 d e l1 [] 0)
  (beq ls 0)
def M4 (d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (m n:W E) (j:d7) (tt g:ℕ):ac :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j1 d tt f i h e l a b fun nw=>z8 m n j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (m9 tt ws)
def M7 (l d:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (n o:W E) (j:d7) (tt g:ℕ):ac :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j2 d tt f i h e m a b fun nw=>z8 n o j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 l tt ws)
def G1 (q f e:ℕ) (o:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (n p:W E) (k:d7) (tt t m s g:ℕ):ac :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j1 e tt m s h g l a b fun nw=>z8 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (m9 tt ws)) (S2 q h g l d n p k)) (A3 q j h l d.s0 d.a0)) (beq (land i f) f)
def G2 (s q f e:ℕ) (o:ℕ->ℕ->W E->ac) (ws:W E) (a b d:E) (j:ℕ) (n p:W E) (k:d7) (tt u m t g:ℕ):ac :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j2 e tt m t h g l a b fun nw=>z8 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n1 s tt ws)) (S2 q h g l d n p k)) (A3 q j h l d.s0 d.a0)) (beq (land i f) f)
def Av (m f e:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j q:W E) (k:d7) (tt p i n g:ℕ):ac :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j1 e tt i n h g o a b fun nw=>z8 j q k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (m9 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Ay (n m f e:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j s:W E) (k:d7) (tt q i o g:ℕ):ac :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j2 e tt i o h g p a b fun nw=>z8 j s k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n1 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def U0 (e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (i j:W E) (g:d7) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB (M4 d h ws a b i j g tt f) (beq (land f e) e)
def U1 (i e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (j k:W E) (g:d7) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB (M7 i d h ws a b j k g tt f) (beq (land f e) e)
def D5 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (j f:ℕ) (i k:W E) (g:d7) (tt:ℕ):ac:=AA AB (U0 e d pz h ws a b i k g tt) (beq (lor (lor j f) (xor (land a.lo b.lo) (land a.hi b.hi))) l)
def D6 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E) (a b:E) (k f:ℕ) (j l:W E) (g:d7) (tt:ℕ):ac:=AA AB (U1 i e d pz h ws a b j l g tt) (beq (lor (lor k f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m)
def T1 (l e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (s p:ℕ) (q r:W E) (i:d7) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (G1 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (M4 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def T5 (k m e d pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (a b g:E) (t q:ℕ) (r s:W E) (i:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (G2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (M7 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p4 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (s r:ℕ) (p q:W E) (h:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Av j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (G1 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (G1 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (M4 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p5 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W E->ac) (ws:W E) (a:E) (ka:ac) (b:E) (kb:ac) (t s:ℕ) (q r:W E) (h:d7) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Ay j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (G2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (G2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (M7 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def N1 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (D5 l e d pz h ws a b j f i k g tt)
       (T1 l e d pz h ws a b b j f i k g tt) kb)
  (AA (T1 l e d pz h ws a b a j f i k g tt)
       (p4 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def N5 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (D6 i m e d pz h ws a b k f j l g tt)
       (T5 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (T5 i m e d pz h ws a b a k f j l g tt)
       (p5 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Z0 (i:ℕ) (dA dO:K4) (a:E) (zt zl zh:ℕ) (h:W E) (j:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g e (lor zt b.tt))
      (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    AC
    (AA AB (dA a b h g e (land zt b.tt))
     (beq (lor (lor f d) (xor (land zl b.lo) (land zh b.hi))) i)))
  j m0 p1
def Cq (j ls:ℕ) (dO:K4) (a:E) (zt zl zh:ℕ) (i:W E) (h:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
def Bz (j:ℕ) (dO:K4) (a:E) (zt zl zh:ℕ) (i:W E) (h:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC
    (AA AB (dO a b i g e (lor zt b.tt))
     (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) j)))
  h m0 p1
def Cp (i ls:ℕ) (dA dO:K4) (a:E) (zt zl zh:ℕ) (h:W E) (j:d7) (m0:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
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
    (AA (Bz i dO a zt zl zh h d (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g d (lor zt b.tt))
      (beq (lor (lor f e) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    (ble q ls))
  j m0 p1
def Cs (h ls:ℕ) (dA dO:K4) (l1:d7) (g:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (lor e a2.s1)) AC
     (AA (Cp h ls dA dO a2 a2.tt a2.lo a2.hi f d [] e)
      (Cq h ls dO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 g p1
def Cr (h:ℕ) (dA dO:K4) (l1:d7) (f:W E) (p1:ℕ):ac :=
 d7.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ _ e ih g d =>
   AA (ih (a::g) (lor d a.s1)) AC (Z0 h dA dO a a.tt a.lo a.hi g e [] d))
  l1 f p1
def T9 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (l1:d7):ac :=
 let dA:=U0 e d pz f ws
 let dO:=U1 i e d pz f ws
 AA
  (d7.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ h _ =>
    AA
     (u0 ls (fun a _ b _=>D5 g e d pz f ws a b)
             (fun a _ b _=>D6 i g e d pz f ws a b) l1)
     (AA (Cs g ls dA dO h [a] a.s1) AC (Z0 g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   l1)
  (Cr g dA dO l1 [] 0)
  (beq ls 0)
def Bs (h g e d ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E):ac :=
 Cb pz e ws fun _ i =>
  u0 ls (N1 g e d pz f ws) (N5 h g e d pz f ws) i
def Bt (m l e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d7) (v1:ℕ):ac :=
 let ck (w:E):=beq (land (sub pz w.c) e) e
 let drA:=D5 l e d pz k ws
 let drO:=D6 m l e d pz k ws
 let doA:=N1 l e d pz k ws
 let doO:=N5 m l e d pz k ws
 u0 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Bu (m l e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d7) (v1 v2:ℕ):ac :=
 let ck (w:E):=beq (land (sub pz w.c) e) e
 let drA:=D5 l e d pz k ws
 let drO:=D6 m l e d pz k ws
 let doA:=N1 l e d pz k ws
 let doO:=N5 m l e d pz k ws
 u0 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def J4 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W E->ac) (ws:W E) (l1d:d7):ac :=
 AA
  (Gr (xor i dup) l1d
   (AA (s3 g i e h ls pz AC j ws ws []) AC (Bs g i e d ls pz f ws))
   (fun v1=>AA (s3 g i e h ls pz AC j ws ws []) AC (Bt g i e d ls pz f ws l1d v1))
   (Bu g i e d ls pz f ws l1d)
   (T9 g i e d ls pz f ws l1d))
  (AA (s3 g i e h ls pz AC j ws ws []) AC
   (Cb pz e ws fun _ k =>
    u0 ls (p4 i e d pz AC f ws) (p5 g i e d pz AC f ws) k))
  (beq h i)
def L0 (j g e pz:ℕ) (q:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (t o:ℕ) (p s:W E) (k:d7) (tt:ℕ):ac :=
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
       (j1 e tt l n h f m a b fun nw =>
        z8 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (m9 tt ws))
      (S1 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def L2 (t j g e pz:ℕ) (q:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (u o:ℕ) (p s:W E) (k:d7) (tt:ℕ):ac :=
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
       (j2 e tt l n h f m a b fun nw =>
        z8 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n1 t tt ws))
      (S1 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bk (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W E->ac) (ws:W E) (l2:f8):ac :=
 let bOneG (z:ac) (a b:E) (s l t m:ℕ) (n o:W E) (f:f8) (tt e w z0:ℕ):ac :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:E->W E->ac):ac :=
   AA AB
    (AA
     (j1 g tt w z0 j i p a b fun nw=>E4 n o f fun r=>k nw r)
     (j2 g tt w z0 j i p a b fun nw=>E4 n o f fun r=>k nw r)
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
 let z2 (a b:E) (s l t m:ℕ) (n o:W E) (f:f8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:E) (s l t m:ℕ) (n o:W E) (f:f8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 v6 ls z2 za l2
def N8 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W E->ac) (ws:W E) (j:d7):ac :=
 AA
  (u0 ls (fun a _ b _=>L0 h e d pz f ws a b)
          (fun a _ b _=>L2 i h e d pz f ws a b) j)
  (Ce ws fun _ l2=>Bk i h e d ls pz f ws l2)
  (beq g h)
def N9 (za u d g ls pz:ℕ) (y:ac) (j:ℕ->ℕ->W E->ac) (ws:W E) (l2:f8):ac :=
 let bOneG (v:ac) (a b:E) (s i:ℕ) (m o:W E) (f:f8) (tt e h l:ℕ):ac :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:E->W E->ac):ac :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j1 g tt h l w p z a b fun nw=>E4 m o f fun r=>k nw r)
      (j2 g tt h l w p z a b fun nw=>E4 m o f fun r=>k nw r)
      v)
    (AA (m9 tt ws) (n1 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (j4 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:E) (s i _ _:ℕ) (m o:W E) (f:f8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:E) (s i _ _:ℕ) (m o:W E) (f:f8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 v6 ls x z2 l2
def V1 (j i k g e nk:ℕ) (f:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=i2 ws;let d:=succ nk;AA (AA AB (Cd ws fun h l0=>AA AB (AA (M3 j k g e d sz ls pz f ws l0 [] 0) (F9 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AC (w3 i ws)
def V7 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W E->ac) (ls pz:ℕ) (ws:W E):ac:=let sz:=i2 ws;let e:=succ nk;AA (AA AB (AA (AA (AA (Ce ws fun d l2=>AA (s3 h k g d ls pz AC i ws ws []) AC (N9 h k g f ls pz (beq (succ (succ sz)) e) j ws l2)) (Gg ws fun d dup l1d=>J4 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e)) (Gu ws fun d m=>AA (s3 h k g d ls pz AB i ws ws []) AC (N8 h k g f d ls pz j ws m)) (beq sz e)) (Cd ws fun d l0=>AA AB (F9 h k g f ls pz i ws l0 [] 0) (beq d k)) (beq sz (succ e))) (ble sz (succ e))) AC (w3 l ws)
def w9 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>w3 d ws,fun _ _ ws=>w3 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>w5 AB d f ws,fun _ _ ws=>w5 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun _ _ ws=>B7 AB h d f ws,fun _ _ ws=>B7 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W E->ac)×(ℕ->ℕ->W E->ac)) (fun ih0 ih1=>(V1 h d i g e (succ (succ k2)) ih0,V7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k6 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W E):ac:=if nb then (w9 g d e h f k).2 ls pz ws else (w9 g d e h f k).1 ls pz ws
lemma S9 (f e g h d k:ℕ) :
  w9 f e g h d (k+3) =
   (V1 f e h d (shiftRight d 5) (k+2)
    (w9 f e g h d (k+2)).1,
    V7 f e h d (shiftRight d 5) (k+2)
    (w9 f e g h d (k+2)).1
    (w9 f e g h d (k+2)).2):=by
 rfl
def w4 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E):W g0:=if chkT then (if beq (a6 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def n9 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E)
  (a b:E) (sa sb pmCut:ℕ) (r u:W E) (h:ac):W g0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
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
 let other:=lor pmCut (a6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w4 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n a.s0 a.a0)
  then w4 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n b.s0 b.a0)
  then w4 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w4 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def E1 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E) (a:E) (sa:ℕ) (j:W E) :
  W E->W E->ℕ->W g0
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=c7 d b
  let r:=e6 j k g
  n9 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  n9 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  E1 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W g0
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=c7 d a
  E1 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def I7 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W E) (a:E) (f:ℕ) (r k:W E):W g0 :=
 let tt:=xor h a.tt
 if !E5 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !u5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:E:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (a6 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W g0
 | [],_,_=>[]
 | a::post,h,d =>
  I7 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w6 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def n5 (f g e nk:ℕ) (p:ac×g0):W (ac×g0) :=
 let sz:=i2 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (a6 AB p.2.ws) g then
   (k4 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k4 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma m5 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AC then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W E) (f:g0->ac) :
  (w4 d chkT chkS ls pz c).any f =
   if chkT then (beq (a6 AB c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (j4 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold w4;cases chkT<;>cases chkS<;>cases beq (a6 AB c) d<;>cases j4 d c<;>simp
lemma Uf (nw a b:E) (e f d:W E) :
  a6 AB (nw::a::b::e6 e f d) =
   lor (a5 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e6,g8,n0,B0,z5,c7,i0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a6 AB e).testBit r<;>cases (a6 AB f).testBit r<;>cases (a6 AB d).testBit r<;>rfl
lemma Um (nw a:E) (e f d:W E) :
  a6 AB (nw::a::e6 e f d) =
   lor (lor (lor (lor (a5 e) (a5 f)) (a5 d)) nw.s0) a.s0:=by
 simp only[e6,g8,n0,B0,z5,c7,i0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a6 AB e).testBit r<;>cases (a6 AB f).testBit r<;>cases (a6 AB d).testBit r<;>rfl
def j5 (w g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E)
  (a b:E) (sa sb pmCut:ℕ) (v z p:W E) (h:ac):W g0 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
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
 let r:=n6 v z p
 let other:=lor pmCut (a6 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then w4 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n a.s0 a.a0)
  then w4 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n b.s0 b.a0)
  then w4 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then w4 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma Te (j k h:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W E)
  (a b:E) (f e:W E) (i:ac) (P:g0->ac) :
  (j5 j k h d g sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d []) (a6 d f)) [] f e i).any P =
  (n9 j k h d g sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d []) (a6 d e)) (e6 [] e f) f i).any P:=by
 have l:lor (lor (a6 d []) (a6 d f)) (a6 d e)=lor (lor (a6 d []) (a6 d e)) (a6 d f):=by
  simp only[x0,i0,BZ];exact bl _ _
 have hr:n6 [] f e=e6 [] e f:=by simp[n6,e6,q6]
 unfold j5 n9;simp only[l,hr,List.isEmpty_nil]
lemma Ta (k n i:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W E)
  (h a b:E) (initP g f:W E) (e:ac) (P:g0->ac) :
  (j5 k n i d j sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d (initP++[h])) (a6 d g)) (initP++[h]) g f e).any P =
  (n9 k n i d j sz ls pz ws b a (c7 d b) (c7 d a) (lor (a6 d (f++[h])) (a6 d g.reverse)) (e6 (f++[h]) g.reverse initP) initP e).any P:=by
 have s:lor (lor (a6 d (initP++[h])) (a6 d g)) (a6 d f) =
   lor (lor (a6 d (f++[h])) (a6 d g.reverse)) (a6 d initP):=by
  simp only[B0,n0,x0,z5,i0,ct];apply aw;intro r;simp only[au]
  cases (a6 d initP).testBit r<;>cases (c7 d h).testBit r<;>cases (a6 d g).testBit r<;>cases (a6 d f).testBit r<;>rfl
 have hr:n6 (initP++[h]) g f=e6 (f++[h]) g.reverse initP:=by
  simp[Wn,e6]
 have v:(initP++[h]).isEmpty=AB:=by cases initP<;>rfl
 have o:(if e then lor a.tt b.tt else land a.tt b.tt)=(if e then lor b.tt a.tt else land b.tt a.tt):=by
  cases e<;>simp[bo,bl]
 have q:i4 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt) =
   i4 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt):=by
  rw[o];cases h1:i4 ls a.tt b.tt _<;>cases h2:i4 ls b.tt a.tt _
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
 unfold j5 n9;dsimp only;rw[q];simp only[s,hr,v,o,p,u,t,hlo,hhi,m]
 cases i4 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ai,ae,↓reduceIte]
   cases beq (land (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ai,ae,↓reduceIte]
     cases (if e then n1 k (if e then lor b.tt a.tt else land b.tt a.tt) ws else m9 (if e then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ai,ae,↓reduceIte,aq];exact l _ _ _ _
lemma r6 {x:E} {tl m r:W E} (h:x::tl=m.reverse++r) :
  (m=[]/\x::tl=r)\/∃ m',m=m'++[x]/\tl=m'.reverse++r:=by
 cases hm:m.reverse with
 | nil =>
  left;have h0:m=[]:=by simpa using congrArg BU hm
  exact ⟨h0,by simpa[h0] using h⟩
 | cons y ys =>
  rw[hm] at h;simp only[ci,cs] at h;exact inr ⟨ys.reverse,by have:=congrArg BU hm;simpa[be,h.1] using this,by simpa using h.2⟩
lemma z4 {ls a b z:ℕ} (h:i4 ls a b z=AC) (h0:ls≠0) (ha:a≠ls) (hb:b≠ls):ls < z:=by
 rcases (o7 ..).mp h with rfl | rfl | rfl | hlt
 . exact absurd rfl h0
 . exact absurd rfl ha
 . exact absurd rfl hb
 . exact hlt
lemma Td (k m j:ℕ) (d:ac) (i sz ls pz:ℕ) (ws:W E)
  (a:E) (g:W E) (P:g0->ac) :
  ∀ l e,
   (E1 k m j d i sz ls pz ws a (c7 d a) g l e (lor (a6 d g) (a6 d e))).any P=AC <->
   ∃ m1 b f,l=m1.reverse++b::f /\
    ((n9 k m j d i sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d g) (a6 d (m1++e))) (e6 g (m1++e) f) f AB).any P=AC \/
     (n9 k m j d i sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d g) (a6 d (m1++e))) (e6 g (m1++e) f) f AC).any P=AC):=by
 have p:∀ (g e:W E) (b:E),lor (lor (a6 d g) (a6 d e)) (c7 d b)=lor (a6 d g) (a6 d (b::e)):=fun g e b=>by
  change (a6 d g|||a6 d e)|||c7 d b=a6 d g|||(c7 d b|||a6 d e);rw[bk,bl (a6 d e) (c7 d b)]
 intro l;induction l with
 | nil =>
  intro e;simp only[E1,bc,ae,false_iff,not_exists,not_and];intro m1 b f h;cases m1.reverse<;>simp at h
 | cons b f ih =>
  intro e;simp only[E1,aq,af,p,ih (b::e)];constructor
  . rintro ((h1 | h2) | ⟨m1,b',post',o,h3⟩)
    . exact ⟨[],b,f,rfl,inl (by simpa using h1)⟩
    . exact ⟨[],b,f,rfl,inr (by simpa using h2)⟩
    . exact ⟨m1++[b],b',post',by simpa[AL,bd] using o,by simpa[bd] using h3⟩
  . rintro ⟨m1,b',post',o,h3⟩;rcases r6 o with ⟨rfl,h0⟩ | ⟨m',rfl,n⟩
    . simp only[cs] at h0;rcases h0 with ⟨rfl,rfl⟩;rcases h3 with h1 | h2
      . exact inl (inl (by simpa using h1))
      . exact inl (inr (by simpa using h2))
    . exact inr ⟨m',b',post',n,by simpa[bd] using h3⟩
lemma Tf (l n k:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W E) (P:g0->ac) :
  ∀ m f,
   (k4 l n k d j sz ls pz ws m f (a6 d f)).any P=AC <->
   ∃ p1 a i b e,m=p1.reverse++a::(i.reverse++b::e) /\
    ((n9 l n k d j sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d (p1++f)) (a6 d i)) (e6 (p1++f) i e) e AB).any P=AC \/
     (n9 l n k d j sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d (p1++f)) (a6 d i)) (e6 (p1++f) i e) e AC).any P=AC):=by
 have o:∀ (x:E) (xs:W E),lor (a6 d xs) (c7 d x)=a6 d (x::xs):=fun x xs=>by
  change a6 d xs|||c7 d x=c7 d x|||a6 d xs;exact bl _ _
 have h0:∀ f:W E,a6 d f=lor (a6 d f) (a6 d []):=fun f=>by
  change a6 d f=a6 d f|||0;simp
 intro m;induction m with
 | nil =>
  intro f;simp only[k4,bc,ae,false_iff,not_exists,not_and];intro p1 a i b e h;cases p1.reverse<;>simp at h
 | cons a rest ih =>
  intro f;simp only[k4,aq,af,o,ih (a::f)];rw[h0 f,Td];constructor
  . rintro (⟨i,b,e,g,h1⟩ | ⟨p1,a',i,b,e,g,h2⟩)
    . exact ⟨[],a,i,b,e,by simpa using congrArg (a::·) g,by simpa using h1⟩
    . exact ⟨p1++[a],a',i,b,e,by simpa[AL,bd] using congrArg (a::·) g,by simpa[bd] using h2⟩
  . rintro ⟨p1,a',i,b,e,p,h1⟩;rcases r6 p with ⟨rfl,h0'⟩ | ⟨p',rfl,g⟩
    . simp only[cs] at h0';rcases h0' with ⟨rfl,g⟩;exact inl ⟨i,b,e,g,by simpa using h1⟩
    . exact inr ⟨p',a',i,b,e,g,by simpa[bd] using h1⟩
lemma Er (k l j:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W E) (P:g0->ac) :
  (k4 k l j d e sz ls pz ws ws [] 0).any P=AC <->
  ∃ i a g b f,e5 ws=i.reverse++a::(g.reverse++b::f) /\
   ((j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AB).any P=AC \/
    (j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AC).any P=AC):=by
 have m:=Tf k l j d e sz ls pz ws P ws [];simp only[x0,AN] at m;rw[m]
 have n:∀ (h:E) (tl:W E) (dir:ac),
   (∃ i a g b f,h::tl=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (n9 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) (e6 i g f) f AB).any P=AC \/
     (n9 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) (e6 i g f) f AC).any P=AC
     else
     (j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AB).any P=AC \/
     (j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AC).any P=AC)) ->
   (∃ i a g b f,h::tl.reverse=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AB).any P=AC \/
     (j5 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) i g f AC).any P=AC
     else
     (n9 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) (e6 i g f) f AB).any P=AC \/
     (n9 k l j d e sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d i) (a6 d g)) (e6 i g f) f AC).any P=AC)):=by
  rintro h tl dir ⟨i,a,g,b,f,q,o⟩;rcases r6 q with ⟨rfl,h0⟩ | ⟨p',rfl,p⟩
  . simp only[cs] at h0;rcases h0 with ⟨rfl,p⟩;refine ⟨[],h,f,b,g,?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simpa using this
    . cases dir<;>simpa only[↓reduceIte,ae,Te] using o
  . refine ⟨f++[h],b,g.reverse,a,p',?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simp only[AL,List.reverse_singleton,AF,AQ];exact congrArg (h::·) this
    . cases dir<;>simpa only[↓reduceIte,ae,Ta,AQ] using o
 cases ws with
 | nil =>
  simp only[e5];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h tl =>
  simp only[e5];constructor
  . exact fun hx=>by simpa only[↓reduceIte] using n h tl AC (by simpa only[↓reduceIte] using hx)
  . exact fun hx=>by simpa only[ae,↓reduceIte,AQ] using n h tl.reverse AB (by simpa only[ae,↓reduceIte] using hx)
lemma C2 (x:E) (xs:W E):lor (b6 xs) x.s1=b6 (x::xs):=bl _ _
lemma C0 (x:E) (xs:W E):lor (a5 xs) x.s0=a5 (x::xs):=bl _ _
lemma o4 (p m:W E) (x:E):lor (lor (b6 p) (b6 m)) x.s1=lor (b6 p) (b6 (x::m)):=by
 change (b6 p|||b6 m)|||x.s1=b6 p|||(x.s1|||b6 m);rw[bk,bl (b6 m) x.s1]
lemma o3 (p m:W E) (x:E):lor (lor (a5 p) (a5 m)) x.s0=lor (a5 p) (a5 (x::m)):=by
 change (a5 p|||a5 m)|||x.s0=a5 p|||(x.s0|||a5 m);rw[bk,bl (a5 m) x.s0]
lemma C1 (p:W E):b6 p=lor (b6 p) (b6 []):=by change b6 p=b6 p|||0;simp
lemma B9 (p:W E):a5 p=lor (a5 p) (a5 []):=by change a5 p=a5 p|||0;simp
lemma Cj (a:E):a.s1=b6 [a]:=by change a.s1=a.s1|||0;simp
lemma Ci (a:E):a.s0=a5 [a]:=by change a.s0=a.s0|||0;simp
lemma I8 {x y:ℕ} (h:ble x y=AB):y < x:=by
 by_contra d;have:=ble_eq.mpr (cz d);rw[this] at h;cases h
lemma v9 {x y:ℕ} (h:y < x):ble x y=AB:=by
 cases hb:ble x y with | false=>rfl | true=>have:=ble_eq.mp hb;omega
lemma Tx (ls:ℕ) (ws':W E) (k l:q5) :
  v6 ls k l (d5 ws')=AC ->
   ∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
    ((i4 ls a.tt b.tt (land a.tt b.tt)=AC /\
     k a b (lor (b6 d) (b6 e)) (b6 f) (lor (a5 d) (a5 e)) (a5 f) d e (d5 f) (land a.tt b.tt)=AC) \/
     (i4 ls a.tt b.tt (lor a.tt b.tt)=AC /\
     l a b (lor (b6 d) (b6 e)) (b6 f) (lor (a5 d) (a5 e)) (a5 f) d e (d5 f) (lor a.tt b.tt)=AC)):=by
 let Goal:=∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
  ((i4 ls a.tt b.tt (land a.tt b.tt)=AC /\
   k a b (lor (b6 d) (b6 e)) (b6 f) (lor (a5 d) (a5 e)) (a5 f) d e (d5 f) (land a.tt b.tt)=AC) \/
   (i4 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   l a b (lor (b6 d) (b6 e)) (b6 f) (lor (a5 d) (a5 e)) (a5 f) d e (d5 f) (lor a.tt b.tt)=AC))
 have u:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->(ls=0\/a.tt=ls) ->
   y4 k l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i z h;unfold y4 at h;simp only[d5] at h;rw[e7,e7,af,af] at h;rcases h with h1 | h2 | h3
   . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (by tauto),h1⟩⟩
   . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (by tauto),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) z h3
 have zb:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C9 ls k l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C9 at h;simp only[d5] at h;rw[e7,af] at h;rcases h with h1 | h2
   . simp only[i1,G4] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte,af] at h1;have za:b.tt=ls:=beq_eq.mp r;rcases h1 with ze | zd
       . exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl za))),ze⟩⟩
       . exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inl za))),zd⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases j:ble (lor a.tt b.tt) ls
       . rw[j] at h1;simp only[ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (I8 j)))),h1⟩⟩
       . rw[j] at h1;simp at h1
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
 have zc:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C8 ls k l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C8 at h;simp only[d5] at h;rw[e7,e7,af,af] at h;rcases h with h1 | h2 | h3
   . simp only[i1] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inl (beq_eq.mp r)))),h1⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (I8 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H9 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
   . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
 have z1:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C4 ls l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C4 at h;simp only[d5] at h
   cases o:ble (lor a.tt (lor b.tt (i6 f))) ls
   . simp only[o] at h;rw[e7,af] at h;rcases h with h1 | h2
     . simp only[i1] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr (I8 j)))),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
     . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
   . simp only[o,i1,ae] at h
 have w:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   B6 l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold B6 at h;simp only[d5] at h;rw[e7,af] at h;rcases h with h1 | h2
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H9 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
   . rw[o4,o3] at h2;exact ih (b::e) (by simpa[be,bd] using i) n h2
 have z2:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C3 ls k l a d (d5 g) e (lor (b6 d) (b6 e)) (lor (a5 d) (a5 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C3 at h;simp only[d5] at h
   cases o:ble (lor b.tt (i6 f)) ls
   . simp only[o] at h;rw[e7,e7,af,af] at h;rcases h with h1 | h2 | h3
     . simp only[i1] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(o7 ..).mpr (inr (inr (inr (I8 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H9 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h2⟩⟩
     . rw[o4,o3] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
   . simp only[o] at h;rw[e7,af] at h;rcases h with h1 | h2
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (H9 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(o7 ..).mpr (inr (inr (inr q))),h1⟩⟩
     . rw[o4,o3] at h2;exact w a d f (b::e) (by simpa[be,bd] using i) n h2
 have v:∀ g d,ws'=d.reverse++g->ls=0 ->
   C5 k l (d5 g) d (b6 d) (a5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a m ih =>
   intro d i z h;unfold C5 at h;simp only[d5] at h;rw[e7,af] at h;rcases h with h1 | h2
   . rw[C1 d,B9 d] at h1;exact u a d m [] (by simpa using i) (inl z) h1
   . rw[C2,C0] at h2;exact ih (a::d) (by simpa[be,bd] using i) z h2
 have y:∀ g d,ws'=d.reverse++g ->
   C6 ls k l (d5 g) d (b6 d) (a5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a m ih =>
   intro d i h;unfold C6 at h;simp only[d5] at h;rw[e7,af] at h;rcases h with h1 | h2
   . rw[C1 d,B9 d,i1] at h1
     by_cases s:beq a.tt ls=AC
     . simp only[s,↓reduceIte] at h1;exact u a d m [] (by simpa using i) (inr (beq_eq.mp s)) h1
     . simp only[s,ae,↓reduceIte] at h1
       cases j:ble a.tt ls
       . rw[j] at h1;exact zc a d m [] (by simpa using i) (I8 j) h1
       . rw[j] at h1;exact zb a d m [] (by simpa using i) h1
   . rw[C2,C0] at h2;exact ih (a::d) (by simpa[be,bd] using i) h2
 have z0:∀ g d,ws'=d.reverse++g ->
   C7 ls k l (d5 g) d (b6 d) (a5 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 p ih =>
   intro d i h;unfold C7 at h;simp only[d5] at h
   cases o:ble (lor a2.tt (i6 p)) ls
   . simp only[o] at h;rw[e7,af] at h;rcases h with h1 | h2
     . rw[C1 d,B9 d] at h1
       cases j:ble a2.tt ls
       . rw[j] at h1;exact z2 a2 d p [] (by simpa using i) (I8 j) h1
       . rw[j] at h1;exact z1 a2 d p [] (by simpa using i) h1
     . rw[C2,C0] at h2;exact ih (a2::d) (by simpa[be,bd] using i) h2
   . simp only[o,i1,ae] at h
 intro h;unfold v6 at h;rw[i1] at h
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte] at h;exact v ws' [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws' with
   | nil=>cases h
   | cons a m =>
    simp only[d5] at h;rw[i1] at h
    by_cases s:beq a.tt ls=AC
    . simp only[s,↓reduceIte] at h;rw[e7,af] at h;rcases h with h1 | h2
      . exact u a [] m [] rfl (inr (beq_eq.mp s)) h1
      . rw[Cj,Ci] at h2;exact z0 m [a] rfl h2
    . simp only[s,ae,↓reduceIte] at h;exact y (a::m) [] rfl h
lemma Ug (ls:ℕ) (ws':W E) (zo:(ws'.map E.tt).Nodup) (o m:q5)
  {e k j:W E} {a b:E} (zh:ws'=e.reverse++a::(k.reverse++b::j))
  (n:(i4 ls a.tt b.tt (land a.tt b.tt)=AC /\
       o a b (lor (b6 e) (b6 k)) (b6 j) (lor (a5 e) (a5 k)) (a5 j) e k (d5 j) (land a.tt b.tt)=AC) \/
       (i4 ls a.tt b.tt (lor a.tt b.tt)=AC /\
       m a b (lor (b6 e) (b6 k)) (b6 j) (lor (a5 e) (a5 k)) (a5 j) e k (d5 j) (lor a.tt b.tt)=AC)) :
  v6 ls o m (d5 ws')=AC:=by
 have z0:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   y4 o m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩;unfold y4;simp only[d5];rw[e7,e7,af,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
     . exact inl h1
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩))
 have zp:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C9 ls o m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t ⟨m1,hr,hm⟩;unfold C9;simp only[d5];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;left;simp only[i1,G4]
     by_cases v:beq x.tt ls=AC
     . simp only[v,↓reduceIte,af];rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
       . exact inl h1
       . exact inr h2
     . simp only[v,ae,↓reduceIte];have p:x.tt≠ls:=fun he=>v (beq_eq.mpr he);rcases n with ⟨l,_⟩ | ⟨l,h2⟩
       . exact absurd (z4 l f i p) (Nat.not_lt.mpr (le_trans (K9 a.tt x.tt) t))
       . simp only[v9 (z4 l f i p),ae,↓reduceIte,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t ⟨m',g,by simpa[bd] using hm⟩)
 have zq:∀ d m0,ls≠0->a.tt≠ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C8 ls o m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i ⟨m1,hr,hm⟩;unfold C8;simp only[d5];rw[e7,e7,af,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
     . left;simp only[i1]
       by_cases v:beq x.tt ls=AC
       . simp only[v,↓reduceIte,h1]
       . simp only[v,ae,↓reduceIte];have zd:=z4 l f i (fun he=>v (beq_eq.mpr he));simp only[v9 (lt_of_lt_of_le zd (Ag a.tt x.tt)),v9 zd,ae,↓reduceIte,h1]
     . exact inr (inl h2)
   . rw[o4,o3];exact inr (inr (ih (x::m0) f i ⟨m',g,by simpa[bd] using hm⟩))
 have zk:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C4 ls m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q
   have z2:ls < lor a.tt b.tt:=by
    rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact absurd (z4 l f i p) (Nat.not_lt.mpr (le_trans (K9 a.tt b.tt) t))
    . exact z4 l f i p
   have r:ble (lor a.tt (lor x.tt (i6 tl))) ls=AB :=
    v9 (lt_of_lt_of_le z2 (Vg (ws:=x::tl) q))
   unfold C4;simp only[d5,r];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,_⟩ | ⟨_,h2⟩
     . exact absurd (z4 l f i p) (Nat.not_lt.mpr (le_trans (K9 a.tt x.tt) t))
     . left;simp only[v9 z2,h2]
   . rw[o4,o3];exact inr (ih (x::m0) f i t (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩)
 have zb:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   (m a b (lor (b6 e) (b6 k)) (b6 j) (lor (a5 e) (a5 k)) (a5 j) e k (d5 j) (lor a.tt b.tt)=AC) ->
   B6 m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩ _;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩ ze;unfold B6;simp only[d5];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
   . rw[o4,o3];exact inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have zl:∀ d m0,ls≠0->a.tt≠ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C3 ls o m a e (d5 d) m0 (lor (b6 e) (b6 m0)) (lor (a5 e) (a5 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q;unfold C3;simp only[d5]
   cases zn:ble (lor x.tt (i6 tl)) ls
   . rw[e7,e7,af,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
       . left;simp only[i1];have zd:=z4 l f i p;simp only[v9 (lt_of_lt_of_le zd (Ag a.tt x.tt)),v9 zd,ae,↓reduceIte,h1]
       . exact inr (inl h2)
     . rw[o4,o3];exact inr (inr (ih (x::m0) f i (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩))
   . have zi:b.tt<=ls:=le_trans (Fy (ws:=x::tl) q) (ble_eq.mp zn)
     have ze:m a b (lor (b6 e) (b6 k)) (b6 j) (lor (a5 e) (a5 k)) (a5 j) e k (d5 j) (lor a.tt b.tt)=AC:=by
      rcases n with ⟨l,_⟩ | ⟨_,h2⟩
      . exact absurd (z4 l f i p) (Nat.not_lt.mpr (le_trans (Ag a.tt b.tt) zi))
      . exact h2
     rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
     . rw[o4,o3];exact inr (zb tl (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have za:∀ d p0,
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C5 o m (d5 d) p0 (b6 p0) (a5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 ⟨p1,hr,hp⟩;unfold C5;simp only[d5];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C1 e,B9 e];exact z0 tl [] ⟨k,g,by simp⟩
   . rw[C2,C0];exact inr (ih (x::p0) ⟨p',g,by simpa[bd] using hp⟩)
 have zg:∀ d p0,ls≠0 ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C6 ls o m (d5 d) p0 (b6 p0) (a5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f ⟨p1,hr,hp⟩;unfold C6;simp only[d5];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C1 e,B9 e,i1]
     by_cases w:beq x.tt ls=AC
     . simp only[w,↓reduceIte];exact z0 tl [] ⟨k,g,by simp⟩
     . simp only[w,ae,↓reduceIte];have i:x.tt≠ls:=fun he=>w (beq_eq.mpr he)
       cases zf:ble x.tt ls
       . exact zq tl [] f i ⟨k,g,by simp⟩
       . exact zp tl [] f i (ble_eq.mp zf) ⟨k,g,by simp⟩
   . rw[C2,C0];exact inr (ih (x::p0) f ⟨p',g,by simpa[bd] using hp⟩)
 have zj:∀ d p0,ls≠0->(∀ z ∈ d,z.tt≠ls) ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C7 ls o m (d5 d) p0 (b6 p0) (a5 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f hne ⟨p1,hr,hp⟩;have y:a ∈ x::tl:=by rw[hr];simp
   have q:b ∈ x::tl:=by rw[hr];simp
   have i:a.tt≠ls:=hne a y;have p:b.tt≠ls:=hne b q
   have r:ble (lor x.tt (i6 tl)) ls=AB:=by
    apply v9;rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact lt_of_lt_of_le (z4 l f i p) (le_trans (K9 a.tt b.tt) (Fy (ws:=x::tl) y))
    . exact lt_of_lt_of_le (z4 l f i p) (Vh (ws:=x::tl) y q)
   unfold C7;simp only[d5,r];rw[e7,af];rcases r6 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C1 e,B9 e]
     cases zf:ble x.tt ls
     . exact zl tl [] f i (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
     . exact zk tl [] f i (ble_eq.mp zf) (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
   . rw[C2,C0];exact inr (ih (x::p0) f (fun z hz=>hne z (by simp[hz])) ⟨p',g,by simpa[bd] using hp⟩)
 unfold v6;rw[i1]
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte];exact za ws' [] ⟨e,zh,by simp⟩
 . simp only[h0,ae,↓reduceIte];have f:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws' with
   | nil=>cases e.reverse<;>simp at zh
   | cons hd z1 =>
    simp only[d5];rw[i1]
    by_cases w:beq hd.tt ls=AC
    . simp only[w,↓reduceIte];rw[e7,af];rcases r6 zh with ⟨rfl,h0'⟩ | ⟨p',rfl,u⟩
      . simp only[cs] at h0';rcases h0' with ⟨rfl,u⟩;left;exact z0 z1 [] ⟨k,u,by simp⟩
      . have zm:∀ z ∈ z1,z.tt≠ls:=fun z hz he =>
         (bf.mp zo).1 (az.mpr ⟨z,hz,he.trans (beq_eq.mp w).symm⟩)
        right;rw[Cj,Ci];exact zj z1 [hd] f zm ⟨p',u,rfl⟩
    . simp only[w,ae,↓reduceIte];exact zg (hd::z1) [] f ⟨e,zh,by simp⟩
lemma T4 (ls:ℕ) (i k:y7) (fAnd fOr:q5)
  (hA:∀ a b g d f h tt,
   i a b g (a5 h) d f (h8 h) tt =
   fAnd a b (lor (b6 d) (b6 f)) (b6 h) g (a5 h) d f (d5 h) tt)
  (hO:∀ a b g d f h tt,
   k a b g (a5 h) d f (h8 h) tt =
   fOr a b (lor (b6 d) (b6 f)) (b6 h) g (a5 h) d f (d5 h) tt)
  (ws:W E) :
  G3 ls i k (h8 ws)=v6 ls fAnd fOr (d5 ws):=by
 have n:∀ a d e f g,H0 i k a d (h8 e) f g=y4 fAnd fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H0,y4,h8,d5] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have t:∀ a d e f g,Ed ls i k a d (h8 e) f g=C9 ls fAnd fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Ed,C9,h8,d5] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have u:∀ a d e f g,Ec ls i k a d (h8 e) f g=C8 ls fAnd fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Ec,C8,h8,d5] at ih ⊢;rw[hA,hO,o4,ih (b::f) (lor g b.s0)]
 have r:∀ a d e f g,O2 ls k a d (h8 e) f g=C4 ls fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O2,C4,h8,d5] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have m:∀ a d e f g,N2 k a d (h8 e) f g=B6 fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N2,B6,h8,d5] at ih ⊢;rw[hO,o4,ih (b::f) (lor g b.s0)]
 have s:∀ a d e f g,O1 ls i k a d (h8 e) f g=C3 ls fAnd fOr a d (d5 e) f (lor (b6 d) (b6 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O1,C3,h8,d5] at ih ⊢;rw[hA,hO,o4,m,ih (b::f) (lor g b.s0)]
 have q:∀ e d j,O3 i k (h8 e) d j=C5 fAnd fOr (d5 e) d (b6 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[O3,C5,h8,d5] at ih ⊢;rw[C2,ih,C1 d,n]
 have p:∀ e d j,Cu ls i k (h8 e) d j=C6 ls fAnd fOr (d5 e) d (b6 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Cu,C6,h8,d5] at ih ⊢;rw[C2,ih,C1 d,u,t,n]
 have o:∀ e d j,O4 ls i k (h8 e) d j=C7 ls fAnd fOr (d5 e) d (b6 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[O4,C7,h8,d5] at ih ⊢;rw[C2,ih,C1 d,s,r]
 unfold G3 v6
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[h8,d5] at hg ⊢;rw[Cj a,hg,o l [a] a.s0,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma T0 (ck:E->ac) (ls:ℕ) (i k:t5) (fAnd fOr:q5)
  (hA:∀ a b g d f h tt,
   i a (ck a) b (ck b) g (b6 h) d f (e4 ck h) tt =
   fAnd a b g (b6 h) (lor (a5 d) (a5 f)) (a5 h) d f (d5 h) tt)
  (hO:∀ a b g d f h tt,
   k a (ck a) b (ck b) g (b6 h) d f (e4 ck h) tt =
   fOr a b g (b6 h) (lor (a5 d) (a5 f)) (a5 h) d f (d5 h) tt)
  (ws:W E) :
  u0 ls i k (e4 ck ws)=v6 ls fAnd fOr (d5 ws):=by
 have n:∀ a d e f g,H1 i k a (ck a) d (e4 ck e) f g=y4 fAnd fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H1,y4,e4,d5] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have t:∀ a d e f g,Ef ls i k a (ck a) d (e4 ck e) f g=C9 ls fAnd fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Ef,C9,e4,d5] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have u:∀ a d e f g,Ee ls i k a (ck a) d (e4 ck e) f g=C8 ls fAnd fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Ee,C8,e4,d5] at ih ⊢;rw[hA,hO,o3,ih (b::f) (lor g b.s1)]
 have r:∀ a d e f g,O6 ls k a (ck a) d (e4 ck e) f g=C4 ls fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O6,C4,e4,d5] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have m:∀ a d e f g,N3 k a (ck a) d (e4 ck e) f g=B6 fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[N3,B6,e4,d5] at ih ⊢;rw[hO,o3,ih (b::f) (lor g b.s1)]
 have s:∀ a d e f g,O5 ls i k a (ck a) d (e4 ck e) f g=C3 ls fAnd fOr a d (d5 e) f g (lor (a5 d) (a5 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O5,C3,e4,d5] at ih ⊢;rw[hA,hO,o3,m,ih (b::f) (lor g b.s1)]
 have q:∀ e d j,O7 i k (e4 ck e) d j=C5 fAnd fOr (d5 e) d j (a5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[O7,C5,e4,d5] at ih ⊢;rw[C0,ih,B9 d,n]
 have p:∀ e d j,Cv ls i k (e4 ck e) d j=C6 ls fAnd fOr (d5 e) d j (a5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Cv,C6,e4,d5] at ih ⊢;rw[C0,ih,B9 d,u,t,n]
 have o:∀ e d j,O8 ls i k (e4 ck e) d j=C7 ls fAnd fOr (d5 e) d j (a5 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[O8,C7,e4,d5] at ih ⊢;rw[C0,ih,B9 d,s,r]
 unfold u0 v6
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[e4,d5] at hg ⊢;rw[Ci a,hg,o l [a] a.s1,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma Eq (n k g d ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (l1:f3) :
  F9 n k g d ls pz j ws l1 [] 0 =
   G3 ls (F7 k g d pz j ws) (F8 n k g d pz j ws) l1:=by
 let dA:=S8 g d pz j ws;let dO:=T3 n g d pz j ws;let fA:=F7 k g d pz j ws;let fO:=F8 n k g d pz j ws
 have hF:∀ a f e i h,Y9 k dA dO a a.tt a.lo a.hi f e i h=H0 fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Y9,H0] at ih ⊢;rw[ih];rfl
 have t:∀ a f e i h,Cm k ls dO a a.tt a.lo a.hi f e i h=O2 ls fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Cm,O2] at ih ⊢;rw[ih];rfl
 have p:∀ a f e i h,By k dO a a.tt a.lo a.hi f e i h=N2 fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[By,N2] at ih ⊢;rw[ih];rfl
 have u:∀ a f e i h,Cl k ls dA dO a a.tt a.lo a.hi f e i h=O1 ls fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Cl,O1] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Cn k dA dO e f l=O3 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a m allTT q ih=>intro f l;dsimp only[Cn,O3] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Co k ls dA dO e f l=O4 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 m allTT rest2 ih=>intro f l;dsimp only[Co,O4] at ih ⊢;rw[ih,u,t]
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
lemma Fm (n k g d ls pz:ℕ) (j:ℕ->ℕ->W E->ac) (ws:W E) (l1:d7) :
  T9 n k g d ls pz j ws l1 =
  u0 ls (fun a _ b _=>D5 k g d pz j ws a b)
         (fun a _ b _=>D6 n k g d pz j ws a b) l1:=by
 let dA:=U0 g d pz j ws;let dO:=U1 n g d pz j ws;let fA:t5:=fun a _ b _=>D5 k g d pz j ws a b;let fO:t5:=fun a _ b _=>D6 n k g d pz j ws a b
 have hF:∀ a ka f e i h,Z0 k dA dO a a.tt a.lo a.hi f e i h=H1 fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Z0,H1] at ih ⊢;rw[ih];rfl
 have t:∀ a ka f e i h,Cq k ls dO a a.tt a.lo a.hi f e i h=O6 ls fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Cq,O6] at ih ⊢;rw[ih];rfl
 have p:∀ a ka f e i h,Bz k dO a a.tt a.lo a.hi f e i h=N3 fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Bz,N3] at ih ⊢;rw[ih];rfl
 have u:∀ a ka f e i h,Cp k ls dA dO a a.tt a.lo a.hi f e i h=O5 ls fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Cp,O5] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Cr k dA dO e f l=O7 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a ka m allTT q ih=>intro f l;dsimp only[Cr,O7] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Cs k ls dA dO e f l=O8 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 ka2 m allTT rest2 ih=>intro f l;dsimp only[Cs,O8] at ih ⊢;rw[ih,u,t]
 change T9 n k g d ls pz j ws l1=u0 ls fA fO l1;unfold T9 u0
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a ka m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma H5 (n o j:ℕ) (d:ac) (i sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (k m:q5)
  (r:∀ a b f g e,
   e5 ws=f.reverse++a::(g.reverse++b::e) ->
   i4 ls a.tt b.tt (land a.tt b.tt)=AC ->
   k a b (lor (b6 f) (b6 g)) (b6 e) (lor (a5 f) (a5 g)) (a5 e) f g (d5 e) (land a.tt b.tt)=AC ->
   (j5 n o j d i sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d f) (a6 d g)) f g e AB).any (fun s=>l s.ls s.pz s.ws)=AC)
  (t:∀ a b f g e,
   e5 ws=f.reverse++a::(g.reverse++b::e) ->
   i4 ls a.tt b.tt (lor a.tt b.tt)=AC ->
   m a b (lor (b6 f) (b6 g)) (b6 e) (lor (a5 f) (a5 g)) (a5 e) f g (d5 e) (lor a.tt b.tt)=AC ->
   (j5 n o j d i sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d f) (a6 d g)) f g e AC).any (fun s=>l s.ls s.pz s.ws)=AC) :
  v6 ls k m (d5 (e5 ws))=AC ->
   (k4 n o j d i sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC:=by
 intro h;obtain ⟨f,a,g,b,e,p,q⟩:=Tx ls (e5 ws) k m h;rw[Er];refine ⟨f,a,g,b,e,p,?_⟩;rcases q with ⟨hp,hd⟩ | ⟨hp,hd⟩
 . exact inl (r a b f g e p hp hd)
 . exact inr (t a b f g e p hp hd)
lemma H3 (n o i:ℕ) (d:ac) (h sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (t:(ws.map E.tt).Nodup) (j m:q5)
  (r:∀ a b f g e,
   e5 ws=f.reverse++a::(g.reverse++b::e) ->
   (j5 n o i d h sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d f) (a6 d g)) f g e AB).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i4 ls a.tt b.tt (land a.tt b.tt)=AC /\
   j a b (lor (b6 f) (b6 g)) (b6 e) (lor (a5 f) (a5 g)) (a5 e) f g (d5 e) (land a.tt b.tt)=AC)
  (u:∀ a b f g e,
   e5 ws=f.reverse++a::(g.reverse++b::e) ->
   (j5 n o i d h sz ls pz ws a b (c7 d a) (c7 d b) (lor (a6 d f) (a6 d g)) f g e AC).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i4 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   m a b (lor (b6 f) (b6 g)) (b6 e) (lor (a5 f) (a5 g)) (a5 e) f g (d5 e) (lor a.tt b.tt)=AC) :
  (k4 n o i d h sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC ->
   v6 ls j m (d5 (e5 ws))=AC:=by
 intro l;rw[Er] at l;obtain ⟨f,a,g,b,e,p,q⟩:=l;have hnd':((e5 ws).map E.tt).Nodup:=((I2 ws).map E.tt).nodup_iff.mpr t;apply Ug ls (e5 ws) hnd' j m p;rcases q with h1 | h2
 . exact inl (r a b f g e p h1)
 . exact inr (u a b f g e p h2)
lemma Ey (n k e d ls pz:ℕ) (i:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (j:ℕ) (l m f:W E) :
  (AA AB
   (F7 k e (shiftRight e 5) pz i ws a b j (a5 f) l m (h8 f) (land a.tt b.tt))
   (i4 ls a.tt b.tt (land a.tt b.tt))) =
  (j5 n k e AB d (succ d) ls pz ws a b a.s0 b.s0 j l m f AB).any
   (fun s=>i s.ls s.pz s.ws):=by
 unfold F7 S8 j1 j5;simp only[i1,Bb,Al,g8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have h:ble (succ d) d=AB:=v9 (by omega);have g:ble (succ (succ d)) d=AB:=v9 (by omega)
 cases i4 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor j (a6 AB f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) k
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e<;>cases m9 (land a.tt b.tt) ws<;>simp[h,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m9 (land a.tt b.tt) ws<;>simp[h,g,m6]
lemma Fd (g l e d ls pz:ℕ) (j:ℕ->ℕ->W E->ac)
  (ws:W E) (a b:E) (k:ℕ) (m n f:W E) :
  (AA AB
   (F8 g l e (shiftRight e 5) pz j ws a b k (a5 f) m n (h8 f) (lor a.tt b.tt))
   (i4 ls a.tt b.tt (lor a.tt b.tt))) =
  (j5 g l e AB d (succ d) ls pz ws a b a.s0 b.s0 k m n f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold F8 T3 j2 j5;simp only[i1,Bb,Al,g8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have i:ble (succ d) d=AB:=v9 (by omega);have h:ble (succ (succ d)) d=AB:=v9 (by omega)
 cases i4 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (a6 AB f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e<;>cases n1 g (lor a.tt b.tt) ws<;>simp[i,h]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 g (lor a.tt b.tt) ws<;>simp[i,h,m6]
lemma Fs (i l d e ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E) :
  F9 i l d (shiftRight d 5) ls pz g ws (h8 (e5 ws)) [] 0=AC ->
   (k4 i l d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;rw[Eq] at h
 rw[T4 ls _ _
  (fun a b _ _ q m j k f tt=>F7 l d (shiftRight d 5) pz g ws a b q m j k (h8 (j9 f)) tt)
  (fun a b _ _ q m j k f tt=>F8 i l d (shiftRight d 5) pz g ws a b q m j k (h8 (j9 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)] at h
 refine H5 i l d AB e (succ e) ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ n p;simp only[g5] at p;have o:=Ey i l d e ls pz g ws a b (lor (a5 j) (a5 k)) j k f;simp only[c7,g8] at o ⊢;rw[<- o];exact f6 n p
 . intro a b j k f _ n p;simp only[g5] at p;have o:=Fd i l d e ls pz g ws a b (lor (a5 j) (a5 k)) j k f;simp only[c7,g8] at o ⊢;rw[<- o];exact f6 n p
lemma Ez (h k d e ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (p:(ws.map E.tt).Nodup) :
  (k4 h k d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   F9 h k d (shiftRight d 5) ls pz g ws (h8 (e5 ws)) [] 0=AC:=by
 intro o;rw[Eq]
 rw[T4 ls _ _
  (fun a b _ _ n l i j f tt=>F7 k d (shiftRight d 5) pz g ws a b n l i j (h8 (j9 f)) tt)
  (fun a b _ _ n l i j f tt=>F8 h k d (shiftRight d 5) pz g ws a b n l i j (h8 (j9 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)]
 refine H3 h k d AB e (succ e) ls pz g ws p _ _ ?_ ?_ o
 . intro a b i j f _ hk;have m:=Ey h k d e ls pz g ws a b (lor (a5 i) (a5 j)) i j f;simp only[c7,g8] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f5 hk;exact ⟨hp,by simpa only[g5,g8] using hd⟩
 . intro a b i j f _ hk;have m:=Fd h k d e ls pz g ws a b (lor (a5 i) (a5 j)) i j f;simp only[c7,g8] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f5 hk;exact ⟨hp,by simpa only[g5,g8] using hd⟩
lemma T2 (i t e d sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (u:sz<=d) (f:ac) (a b:E) (q:ℕ) (p r g:W E) :
  (AA AB
   (let o:=sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (E2 i t e (shiftRight e 5) d sz pz k ws f a b q (a5 g) p r (h8 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) o
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land o e) e))
   (i4 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (j5 i t e AB d sz ls pz ws a b a.s0 b.s0 q p r g f).any (fun s=>k s.ls s.pz s.ws):=by
 have n:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have m:ble sz d=AC:=ble_eq.mpr u;have h:∀ c:ac,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:ac,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c1&&c2)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have j:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c2&&c1)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have l:∀ x1 x2 x3 x4:ac,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold E2 j1 j2 j5
 simp only[i1,G4,Bb,Al,g8,n,m,
  al,ak,aj,an,ao,ap]
 cases f
 . simp only[ae,↓reduceIte]
   cases i4 ls a.tt b.tt (land a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases m9 (land a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m5,m6];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
 . simp only[↓reduceIte]
   cases i4 ls a.tt b.tt (lor a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 i (lor a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m5,m6];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
lemma Vm (i l d e sz ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (t:sz<=e) :
  M3 i l d (shiftRight d 5) e sz ls pz g ws (h8 (e5 ws)) [] 0=AC ->
   (k4 i l d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;unfold M3 at h
 rw[T4 ls _ _
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E2 i l d (shiftRight d 5) e sz pz g ws AB a b r m j k (h8 (j9 f)) tt n (land a.lo b.lo) (land a.hi b.hi)) (beq (land n d) d))
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E2 i l d (shiftRight d 5) e sz pz g ws AC a b r m j k (h8 (j9 f)) tt n (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land n d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)] at h
 refine H5 i l d AB e sz ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ o q;simp only[g5] at q;have p:=T2 i l d e sz ls pz g ws t AB a b (lor (a5 j) (a5 k)) j k f;simp only[ae,↓reduceIte,c7,g8] at p ⊢;rw[<- p];exact f6 o q
 . intro a b j k f _ o q;simp only[g5] at q;have p:=T2 i l d e sz ls pz g ws t AC a b (lor (a5 j) (a5 k)) j k f;simp only[↓reduceIte,c7,g8] at p ⊢;rw[<- p];exact f6 o q
lemma Tz (h k d e sz ls pz:ℕ) (g:ℕ->ℕ->W E->ac) (ws:W E)
  (q:(ws.map E.tt).Nodup) (p:sz<=e) :
  (k4 h k d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   M3 h k d (shiftRight d 5) e sz ls pz g ws (h8 (e5 ws)) [] 0=AC:=by
 intro hkids;unfold M3
 rw[T4 ls _ _
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E2 h k d (shiftRight d 5) e sz pz g ws AB a b o l i j (h8 (j9 f)) tt m (land a.lo b.lo) (land a.hi b.hi)) (beq (land m d) d))
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E2 h k d (shiftRight d 5) e sz pz g ws AC a b o l i j (h8 (j9 f)) tt m (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land m d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g5])
  (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)]
 refine H3 h k d AB e sz ls pz g ws q _ _ ?_ ?_ hkids
 . intro a b i j f _ hk;have n:=T2 h k d e sz ls pz g ws p AB a b (lor (a5 i) (a5 j)) i j f;simp only[ae,↓reduceIte,c7,g8] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f5 hk;exact ⟨hp,by simpa only[g5,g8] using hd⟩
 . intro a b i j f _ hk;have n:=T2 h k d e sz ls pz g ws p AC a b (lor (a5 i) (a5 j)) i j f;simp only[↓reduceIte,c7,g8] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f5 hk;exact ⟨hp,by simpa only[g5,g8] using hd⟩
lemma At (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W E->ac) (ws:W E)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   s3 i l e j ls pz d k ws o g=AC ->
    (w6 i l e f sz ls pz ws o g (a5 g)).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have p:ble sz f=AC:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (s3 i l e j ls pz d k ws m (a::g)) AC _=AC at h;rw[e7,af] at h;simp only[w6,aq,af];rcases h with h1 | h2
  . left;unfold I7;simp only[Bw,i1,Hf,g8] at h1
    by_cases hw:beq (lor j a.s1) l=AC
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:E5 ls a.tt (xor i a.tt)=AC
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AC
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:u5 i (xor i a.tt) ws=AC
          . simp only[hf,↓reduceIte,G4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m5,List.any_cons,bc,bq,p,ak,
             <- u,g8,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (a6 AB g) (a6 AB m)) a.a0) l=AC
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AC
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AC
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (a6 AB g) (a6 AB m)) a.a0) a.s0) l=AC
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a5 (a::g)=lor (a5 g) a.s0:=by
     change a.s0|||a5 g=a5 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
lemma F0 (j e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (i f:ℕ) (k l:W E) (g:d7) (tt:ℕ) :
  D5 j e d pz h ws a b i f k l g tt =
  p4 j e d pz AB h ws a AB b AB i f k l g tt:=by
 unfold D5 U0 p4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[i1]
lemma F3 (i k e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a b:E) (j f:ℕ) (l m:W E) (g:d7) (tt:ℕ) :
  D6 i k e d pz h ws a b j f l m g tt =
  p5 i k e d pz AB h ws a AB b AB j f l m g tt:=by
 unfold D6 U1 p5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[i1]
lemma I3 (l e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (j f:ℕ) (i k:W E) (g:d7) (tt:ℕ) :
  N1 l e d pz h ws a ka b kb j f i k g tt =
  p4 l e d pz AB h ws a ka b kb j f i k g tt:=by
 unfold N1
 cases ka<;>cases kb
 . exact F0 ..
 . simp[T1,p4,i1]
 . simp[T1,p4,i1]
 . rfl
lemma I6 (i m e d pz:ℕ) (h:ℕ->ℕ->W E->ac) (ws:W E)
  (a:E) (ka:ac) (b:E) (kb:ac) (k f:ℕ) (j l:W E) (g:d7) (tt:ℕ) :
  N5 i m e d pz h ws a ka b kb k f j l g tt =
  p5 i m e d pz AB h ws a ka b kb k f j l g tt:=by
 unfold N5
 cases ka<;>cases kb
 . exact F3 ..
 . simp[T5,p5,i1]
 . simp[T5,p5,i1]
 . rfl
lemma Z9 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {k f:ℕ} {j l:W E} {g:d7} {tt:ℕ} :
  p4 m e d pz w0 i ws a AB b AB k f j l g tt=AC ->
  p4 m e d pz w0 i ws a ka b kb k f j l g tt=AC:=by
 unfold p4;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i1]<;>tauto
lemma Aa {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W E->ac} {ws:W E}
  {a:E} {ka:ac} {b:E} {kb:ac} {l f:ℕ} {k m:W E} {g:d7} {tt:ℕ} :
  p5 j n e d pz w0 i ws a AB b AB l f k m g tt=AC ->
  p5 j n e d pz w0 i ws a ka b kb l f k m g tt=AC:=by
 unfold p5;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i1]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:E):E :=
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
abbrev D9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W E->ac) (ws:W E) (isOr:ac) (a b:E) (pre mid post:W E):ac :=
 y9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (y9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    y9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    y9 (xor zlo zhi) fun zs1 =>
    y9 (lor (lor (lor (b6 pre) (b6 mid)) (b6 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:E->W E->ac):ac :=
      AA AB (y9 (land zlo zs1) fun zs0=>y9 (xor zs1 zs0) fun za0=>AA (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>E4 pre mid (d5 post) fun r=>k nw r) (j2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>E4 pre mid (d5 post) fun r=>k nw r) isOr) (AA (m9 tt ws) (n1 cell tt ws) isOr)
     AA (AA (AA (y9 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (j4 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (y9 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (y9 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma R8 (nw a b:E) (e f d:W E) :
  a6 AB (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty) =
   lor (a5 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 have hp:AW (AA (nw::b::a::n6 e f d) (nw::a::b::n6 e f d) e.isEmpty)
   (nw::a::b::e6 e f d):=by
  cases e.isEmpty
  . exact (List.Perm.cons nw (List.Perm.swap a b _)).trans (List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (B1 e f d))))
  . exact List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (B1 e f d)))
 rw[I5 AB hp];exact Uf nw a b e f d
lemma D2 (nw a:E) (e f d:W E) :
  a6 AB (nw::a::n6 e f d) =
   lor (lor (lor (lor (a5 e) (a5 f)) (a5 d)) nw.s0) a.s0:=by
 rw[I5 AB (List.Perm.cons nw (List.Perm.cons a (B1 e f d)))];exact Um nw a e f d
lemma Yl (m j d e sz ls pz:ℕ) (u k:ℕ->ℕ->W E->ac) (ws:W E)
  (zl:succ sz=e) :
  J4 m j d (shiftRight d 5) (a5 ws) (c8 ws) ls pz u k ws (e4 (fun _=>AB) (e5 ws))=AC ->
   (k4 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC \/
   s3 m j d (a5 ws) ls pz AC u ws ws []=AC:=by
 have zc:ble (sub sz 1) e=AC:=ble_eq.mpr (by change sz - 1<=e;omega);have zb:ble sz e=AC:=ble_eq.mpr (by omega);have za:ble (succ sz) e=AC:=ble_eq.mpr (by omega);have zf:beq sz e=AB:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have ze:beq (succ sz) e=AC:=beq_eq.mpr zl;have zd:beq (succ (succ sz)) e=AB:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:∀ (ck':E->ac) (q:ac) a b g i f,
   e5 ws=g.reverse++a::(i.reverse++b::f) ->
   i4 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if q then p5 m j d (shiftRight d 5) pz (beq (a5 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b6 g) (b6 i)) (b6 f) g i (e4 ck' f) (lor a.tt b.tt)
    else p4 j d (shiftRight d 5) pz (beq (a5 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b6 g) (b6 i)) (b6 f) g i (e4 ck' f) (land a.tt b.tt))=AC ->
   (j5 m j d AC e sz ls pz ws a b a.s1 b.s1 (lor (b6 g) (b6 i)) g i f q).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p4,p5,ae,↓reduceIte] at o h;obtain ⟨zm,h⟩:=f5 h;rw[e7,e7,e7,af,af,af] at h;unfold j5
   simp only[ae,↓reduceIte,o,zm,ai,zc,zb,za,zf,ze,zd,
    aj,ak,an,ao,ap,j0]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1
     first | unfold M4 at h1 | unfold M7 at h1
     obtain ⟨hf,h1⟩:=f5 h1;simp only[j0] at hb
     (first | unfold j1 at h1 | unfold j2 at h1);simp only[z7,m4] at h1
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f5 h2;obtain ⟨hb,h2⟩:=f5 h2;simp only[j0] at hb
     first | unfold G1 at h2 | unfold G2 at h2
     obtain ⟨zi,h2⟩:=f5 h2;obtain ⟨v,h2⟩:=f5 h2;simp only[j0] at v;obtain ⟨r,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
     (first | unfold j1 at h2 | unfold j2 at h2);simp only[z7,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=D1 j (e0 d AB a b) a g i (e4 ck' f);simp only[m4,<- z3,e0,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=D1 j (e0 d AC a b) a g i (e4 ck' f);simp only[m4,<- z3,e0,↓reduceIte] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zi,hb⟩,v⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f5 h3;obtain ⟨hb,h3⟩:=f5 h3;simp only[j0] at hb
     first | unfold G1 at h3 | unfold G2 at h3
     obtain ⟨zh,h3⟩:=f5 h3;obtain ⟨v,h3⟩:=f5 h3;simp only[j0] at v;obtain ⟨r,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
     (first | unfold j1 at h3 | unfold j2 at h3);simp only[z7,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=D1 j (e0 d AB a b) b g i (e4 ck' f);simp only[m4,<- z3,e0,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=D1 j (e0 d AC a b) b g i (e4 ck' f);simp only[m4,<- z3,e0,↓reduceIte] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,v⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zg,h4⟩:=f5 h4;have z2:a5 (e5 ws)=j:=by rw[F6];exact beq_eq.mp zg
     first | unfold Av at h4 | unfold Ay at h4
     obtain ⟨z1,h4⟩:=f5 h4;obtain ⟨z,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at z=>arg 1;arg 1;rw[<- z2]
     (first | unfold j1 at h4 | unfold j2 at h4);simp only[z7,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hc:=(R8 (e0 d AB a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     | (have hc:=(R8 (e0 d AC a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     right;exact ag.mpr ⟨z1,ag.mpr ⟨z,h4⟩⟩)
 let ck (w:E):=beq (land (sub pz w.c) d) d
 have y:∀ (ck':E->ac) (fA fO:t5),
   (∀ a b p l g i f tt,fA a (ck' a) b (ck' b) p l g i f tt=AC->p4 j d (shiftRight d 5) pz (beq (a5 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   (∀ a b p l g i f tt,fO a (ck' a) b (ck' b) p l g i f tt=AC->p5 m j d (shiftRight d 5) pz (beq (a5 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   u0 ls fA fO (e4 ck' (e5 ws))=AC ->
    (k4 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' fA fO zo zn z0
  rw[T0 ck' ls fA fO
   (fun a b p l _ _ g i f tt=>fA a (ck' a) b (ck' b) p l g i (e4 ck' (j9 f)) tt)
   (fun a b p l _ _ g i f tt=>fO a (ck' a) b (ck' b) p l g i (e4 ck' (j9 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g5])
   (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)] at z0
  exact H5 m j d AC e sz ls pz k ws _ _
   (fun a b g i f t o h=>by simpa only[c7,j0] using x ck' AB a b g i f t o (by simpa only[g5,ae,↓reduceIte] using zo a b _ _ g i _ _ h))
   (fun a b g i f t o h=>by simpa only[c7,j0] using x ck' AC a b g i f t o (by simpa only[g5,↓reduceIte] using zn a b _ _ g i _ _ h)) z0
 unfold J4
 cases n:beq (a5 ws) j
 . rw[Fz,m4,Gi]
   cases (e5 ws).filter (fun w=>!j3 (xor j (c8 ws)) w) with
   | nil =>
    rw[e7,af];rintro (hb | hu)
    . left;unfold Bs at hb;rw[U8] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,I3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,I6];exact id) hb
    . exact inr hu
   | cons u1 zk =>
    cases zk with
    | nil =>
     rw[e7,af];rintro (hb | hu)
     . left;unfold Bt at hb
       exact y (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I3] at h;exact h) | (rw[F0] at h;exact Z9 h))
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I6] at h;exact h) | (rw[F3] at h;exact Aa h)) hb
     . exact inr hu
    | cons u2 zj =>
     cases zj with
     | nil =>
      intro hb;left;unfold Bu at hb
      exact y (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I3] at h;exact h) | (rw[F0] at h;exact Z9 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I6] at h;exact h) | (rw[F3] at h;exact Aa h)) hb
     | cons u3 tl3 =>
      intro hb;left;rw[Fm] at hb;exact y (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F0] at h;exact Z9 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F3] at h;exact Aa h) hb
 . rw[e7,af];rintro (hb | hu)
   . left;rw[U8] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) hb
   . exact inr hu
lemma Yk (l j e d ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E) :
  N8 l j e (shiftRight e 5) (a5 ws) ls pz k ws (e4 (fun _=>AB) (e5 ws))=AC ->
   (k4 l j e AC d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AC:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AC:=beq_eq.mpr rfl;have v:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold N8
 cases beq (a5 ws) j
 . intro x
   rw[T0 (fun _=>AB) ls _ _
    (fun a b y p _ _ g i f tt=>L0 j e (shiftRight e 5) pz k ws a b y p g i (e4 (fun _=>AB) (j9 f)) tt)
    (fun a b y p _ _ g i f tt=>L2 l j e (shiftRight e 5) pz k ws a b y p g i (e4 (fun _=>AB) (j9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g5])
    (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)] at x
   refine H5 l j e AC d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[L0,L2] at h;simp only[g5] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨z,h⟩:=f5 h;obtain ⟨m,h⟩:=f5 h;obtain ⟨n,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[j0] at hb m;rw[e7] at m
    (first | unfold j1 at h | unfold j2 at h);simp only[z7,m4] at h
    unfold j5
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     aq,bc,m5,m6,af,bq,c7]
    first
    | (have hd:=R7 j (e0 e AB a b) g i (e4 (fun _=>AB) f);simp only[m4,<- D4,e0,ae,↓reduceIte] at hd;rw[hd] at n)
    | (have hd:=R7 j (e0 e AC a b) g i (e4 (fun _=>AB) f);simp only[m4,<- D4,e0,↓reduceIte] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[V6];unfold Bk;refine H5 l j e AC d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f5 h;rw[e7,af] at h;unfold j5
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,c7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f5 h1;simp only[j0] at hb;obtain ⟨m,h1⟩:=f5 h1;simp only[j0] at m;obtain ⟨n,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1
      (first | unfold j1 at h1 | unfold j2 at h1);simp only[r9,g5] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
      first
      | (have hd:=S5 j (e0 e AB a b) g i (d5 f);simp only[g5,<- D4,e0,ae,↓reduceIte] at hd;rw[hd] at n)
      | (have hd:=S5 j (e0 e AC a b) g i (d5 f);simp only[g5,<- D4,e0,↓reduceIte] at hd;rw[hd] at n)
      rw[e7] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e7,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f5 h2;obtain ⟨z1,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold j1 at h2 | unfold j2 at h2);simp only[r9,g5] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(D2 (e0 e AB a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D2 (e0 e AC a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f5 h3;obtain ⟨z0,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold j1 at h3 | unfold j2 at h3);simp only[r9,g5] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(D2 (e0 e AB a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D2 (e0 e AC a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma Ym (m n e d sz ls pz:ℕ) (k:ℕ->ℕ->W E->ac) (ws:W E)
  (hsz:succ sz < d) :
  N9 m n e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) k ws (d5 (e5 ws))=AC ->
   (k4 m n e AC d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have w:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j f,
   e5 ws=i.reverse++a::(j.reverse++b::f) ->
   i4 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   D9 m n e d sz pz k ws l a b i j f=AC ->
   (j5 m n e AC d sz ls pz ws a b a.s1 b.s1 (lor (b6 i) (b6 j)) i j f l).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro l a b i j f _ g h
  cases l<;>(
   simp only[D9,ae,↓reduceIte] at g h;rw[i9] at h;obtain ⟨z,h⟩:=f5 h;rw[i9,i9,i9,i9,e7,e7,e7,af,af,af] at h;unfold j5
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,j0]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f5 h1;obtain ⟨hf,h1⟩:=f5 h1;simp only[j0] at hb;rw[i9,i9] at h1;(first | unfold j1 at h1 | unfold j2 at h1);simp only[r9,g5] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f5 h2;simp only[j0] at hb;rw[i9] at h2;obtain ⟨y,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2;rw[i9,i9] at h2;(first | unfold j1 at h2 | unfold j2 at h2);simp only[r9,g5] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f5 h3;simp only[j0] at hb;rw[i9] at h3;obtain ⟨x,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3;rw[i9,i9] at h3;(first | unfold j1 at h3 | unfold j2 at h3);simp only[r9,g5] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[i9] at h4;obtain ⟨q,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4;rw[i9,i9] at h4;(first | unfold j1 at h4 | unfold j2 at h4);simp only[r9,g5] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f5 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold N9
 exact H5 m n e AC d sz ls pz k ws _ _
  (fun a b i j f p g h=>by simpa only[c7,j0] using o AB a b i j f p g (by simpa only[D9,i9,ae,↓reduceIte] using h))
  (fun a b i j f p g h=>by simpa only[c7,j0] using o AC a b i j f p g (by simpa only[D9,i9,↓reduceIte] using h))
lemma Xv (f i m g e k2:ℕ) (p:ac×g0) :
  k6 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AC ->
   (w3 i p.2.ws||(n5 f g e (succ (succ k2)) p).any
    (fun q=>k6 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases s:p.1
 . unfold k6 n5;simp only[s,ae,↓reduceIte,aj,an,S9];unfold V1;simp only[e7,V5,g8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f5 d;obtain ⟨o,d⟩:=f5 d;simp only[o,↓reduceIte,AV,bs]
     cases n:beq (i2 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:i2 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r;have hne:i2 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at n;cases n
        omega
       exact Vm f g e (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz _ p.2.ws w d
     . rw[n] at d;rw[beq_eq.mp n];exact Fs f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
 . unfold k6 n5;simp only[s,↓reduceIte,ai,ao,S9];unfold V7;simp only[e7,V5,V6,Gh,Fp,g8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f5 d;have hle_all:i2 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (i2 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AV,bs,af];have hneT:i2 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at j;cases j
       cases l:beq (i2 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d;have hne0:i2 p.2.ws≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (i2 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d;have hne1:succ (i2 p.2.ws)≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at k;cases k
           have v:succ (i2 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact Ym f g e (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact At f g e (a6 AB p.2.ws) (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;have t:succ (i2 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases Yl f g e (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws t (by simpa[g8] using d) with hb | hu
           . exact inl hb
           . exact inr (At f g e (a6 AB p.2.ws) (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g8] using hu))
       . rw[l] at d;rw[af] at d;have u:i2 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact Yk f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[g8] using hb)
         . right
           have y:AB=ble (succ (i2 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (i2 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact At f g e (a6 AB p.2.ws) (succ (succ (succ k2))) (i2 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f5 d;simp only[o,↓reduceIte,AV,bs];rw[beq_eq.mp j];exact Fs f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
lemma A8 (f d g i e k2:ℕ) (ps:W (ac×g0))
  (k:ps.all (fun p=>!w3 d p.2.ws)=AC)
  (j:(ps.flatMap (n5 f i e (succ (succ k2)))).all
   (fun q=>!k6 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  ps.all (fun p=>!k6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w3 d p.2.ws=AB:=by simpa using k p hp
 rw[cj]
 cases h:k6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Xv f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (n5 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Ac (g d f h e k2:ℕ) (rs:W g0)
  (j:rs.all (fun s=>!w3 d s.ws)=AC)
  (i:(rs.flatMap (fun s=>n5 g h e (succ (succ k2)) (AC,s))).all
   (fun q=>!k6 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  rs.all (fun s=>!k6 g d f h e (succ (succ (succ k2))) AC s.ls s.pz s.ws)=AC:=by
 have h1:=A8 g d f h e k2 (rs.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f4 (ws:W E):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A0 (f d e k:ℕ) (l:W E):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f4 l)) d) d&&beq (a6 (!beq l.length (k+1)) l) f&&(if beq l.length k then j4 f l else AC)
end FastEval
section Soundness
def N0 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b7 x l<=1/\(b7 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r3 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:N0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:N0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma n8 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (hw:d9 M e d w) :
  N0 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨hw.hc ▸ t6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bl i g;refine ⟨h1,fun he=>(v4 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t8,t7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t8,t7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma w7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AB:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t8,t7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma We {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Za {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Yw]
 . rw[ha.hhi,hb.hhi,Yu]
 . refine ⟨t6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bl u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v0 ha.hb.1,fun l hl=>?_⟩;rw[v5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=V3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7,uP (h2 he).1,vP (h2 he).2,cm]
lemma aA {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o5 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,Zy]
 . rw[ha.hhi,hb.hhi,Zc]
 . refine ⟨v0 ha.ha.1,fun l hl=>?_⟩;rw[v5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=V3 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bl u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9];rcases h2 he with h | h
   . rw[uP h,bl,D7 (by rw[bn,cm])]
   . rw[vP h,D7 (by rw[bn,cm])]
lemma Zb {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:E}
  (j:∀ pq ∈ d,M.testBit pq.1=AC/\M.testBit pq.2=AC)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Yx (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Yv (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t8,t7]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[L7 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[L7 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Xa {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=b7 pz l)
  (v:∀ l < e.length,b7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:E),d9 M o e w->∀ l < e.length,¬(b7 w.a l=1/\b7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cx,cy hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Gf (An _) (n8 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Gf (An _) (n8 hb).1;have x:a.c < 64^e.length:=(n8 ha).1;have hbc_lt:b.c < 64^e.length:=(n8 hb).1
 have j:=Ab e.length pz (a.c&&&b.c) m (v0 x) (fun l hl=>by
  rw[v5];have:=v l hl;have:=((n8 ha).2 l hl).1;have:=((n8 hb).2 l hl).1;have:=(V3 (by omega:b7 a.c l<=1) (by omega:b7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i5,i0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t6 (v0 ha.ha.1) (v0 hb.ha.1);have k:zc < 64^e.length:=t6 (t6 ha.ha.1 hb.ha.1) (v0 ha.hb.1)
   have f:∀ l < e.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Wg h1 h2 h3 h4 h5 h6
    have t:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw[ha.hnc,ha.hc,M1,K7 _ _ hl,p8]
    have s:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw[hb.hnc,hb.hc,M1,K7 _ _ hl,p8]
    have z:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw[ha.hc,p8]
    have y:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw[hb.hc,p8]
    simpa[d,zc,p8,v5,t,s,z,y] using u
   have i:=m3 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m3 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fo e.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t6 (v0 ha.hb.1) (v0 hb.hb.1);have k:zc < 64^e.length:=t6 (v0 ha.ha.1) (t6 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Wp h1 h2 h3 h4 h5 h6
    have t:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw[ha.hnc,ha.hc,M1,K7 _ _ hl,p8]
    have s:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw[hb.hnc,hb.hc,M1,K7 _ _ hl,p8]
    have z:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw[ha.hc,p8]
    have y:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw[hb.hc,p8]
    simpa[d,zc,p8,v5,t,s,z,y] using u
   have i:=m3 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m3 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fo e.length _ _ i.1 h.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Ua {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l<=b7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v5,p8]
 . exact Ut h1 h2 h3 h4
 . exact Ve h1 h2 h3 h4
lemma Yq (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yz (M p q:ℕ) (hp:M.testBit p=AC) (hq:M.testBit q=AC)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma I9 (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Yb (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H6 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AC/\f.testBit pq.1=AC /\
            M.testBit pq.2=AC/\f.testBit pq.2=AB)
  {nu:ℕ} {zs:W ℕ} {ws:W E} (k:∀ w ∈ ws,d9 M e i w)
  (h:i8 (f0 M) (g3 M) f nu zs (ws.map E.tt).toFinset) :
  a6 AC ws=2^e.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Tn (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (Yq M e[r].1 e[r].2) (Yz M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AC;rw[n2 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AC at j;rw[n2 (k w hw)] at j;simp[hr] at j
lemma Ah {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {zs:W ℕ} {ws:W E} (i:∀ w ∈ ws,d9 M d f w)
  (h:i8 (f0 M) (g3 M) e 0 zs (ws.map E.tt).toFinset) :
  a6 AB ws=2^d.length - 1:=by
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=To (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    k (I9 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AC at g;rw[n7 (i w hw)] at g;simp[hr] at g
lemma F4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (n:(ws.map E.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:i8 (f0 M) (g3 M) e nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a6 AB ws=2^d.length - 1:=by
 have f:=p3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l8,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Af (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    o (I9 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AC at i;rw[n7 (l w hw)] at i;simp[hr] at i
lemma Z6 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i8 (f0 M) (g3 M) j nu zs s->s.card=zs.length ->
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
       ⟨o.2.1,o.2.2.2⟩ (I9 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases I9 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases I9 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases Yb M d[r].1 d[r].2 a b w hz z1 with h1 | h2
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
     ⟨o.2.1,o.2.2.2⟩ (I9 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,de _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Fh {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W E) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map E.tt).toFinset) (hS:S ⊆ (ws.map E.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AC/\u.testBit e[r].2=AB) \/
   (∃ u ∈ S,u.testBit e[r].1=AB/\u.testBit e[r].2=AC)) :
  j4 (2^e.length - 1) ws=AC:=by
 rw[G0,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^c8 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AB:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i5,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n7 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,l.1,l.2]
  have k:(c8 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(c8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AB:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i5,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[w7 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AC:=by rw[n2 (h w hw)];simp[hr,m.1,m.2]
  have k:(c8 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(c8 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=H4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold j3;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact da.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Vk,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact da.mp q hu (x w hw o))
       unfold z9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AC
       . simp only[t,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n7 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold z9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AC
       . simp only[s,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[w7 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(z9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold z9 at n;split_ifs at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
       . rw[w7 (h w hw)] at n;simp[hr] at n
       . rw[n7 (h w hw)] at n;simp[hr] at n
lemma Ad {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
            M.testBit pq.2=AC/\d.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W E} (m:(ws.map E.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:i8 (f0 M) (g3 M) d nu zs (ws.map E.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  j4 (2^f.length - 1) ws=AC:=by
 have g:=p3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=F4 hp m j h (Nat.le_refl _) (by omega);refine Fh ws j (ws.map E.tt).toFinset ∅ (df _) (BE _) (AM _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l8,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AC at e;rw[n7 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Z6 hp zs nu (ws.map E.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Fh ws j R S hR hS n q
lemma Vl {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw:E} {r:W E} (z0:((nw::r).map E.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:i8 (f0 M) (g3 M) j nu zs ((nw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a6 AC r) nw.s0) (2^d.length - 1) ||
   beq (lor (a6 AC r) nw.a0) (2^d.length - 1))=AC:=by
 have o:=p3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map E.tt).toFinset/\S ⊆ ((nw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have z2:=F4 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map E.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l8,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AC at n;rw[n7 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Z6 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(a6 AC r).testBit i=AB:=fun i hi=>by
  rw[l8];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n7 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (da.mp z1 v)
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[n7 e];simp[hi]
 . right;apply aw;intro i;rw[i0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[w7 e];simp[hi,m,l]
       . left;rw[l8,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[w7 e];simp[hi]
lemma Fw {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw kw:E} {r:W E} (z2:((nw::kw::r).map E.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:i8 (f0 M) (g3 M) j nu zs ((nw::kw::r).map E.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A3 (2^d.length - 1) (a6 AC r) nw.s0 nw.a0 kw.s0 kw.a0=AC:=by
 have q:=p3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map E.tt).toFinset/\S ⊆ ((nw::kw::r).map E.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have za:=F4 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map E.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l8,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AC at m;rw[n7 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Z6 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(a6 AC r).testBit i=AB:=fun i hi=>by
  rw[l8];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n2 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AC->nw.tt ∉ S)->(b1=AB->nw.tt ∉ R) ->
   (b2=AC->kw.tt ∉ S)->(b2=AB->kw.tt ∉ R) ->
   lor (lor (a6 AC r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i0,i0,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n7 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n7 f];simp[hi,p,o]
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[w7 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[w7 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l8,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n2 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cz hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[w7 e,w7 f];simp[hi]
    . rw[w7 e,n7 f];simp[hi]
    . rw[n7 e,w7 f];simp[hi]
    . rw[n7 e,n7 f];simp[hi]
 unfold A3;simp only[e7,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AC AC (fun _=>da.mp l z0) (by simp) (fun _=>da.mp l z1) (by simp)
 . right;left;exact g AC AB (fun _=>da.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AB AC (by simp) (fun _=>z0) (fun _=>da.mp l z1) (by simp)
 . right;right;right;exact g AB AB (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Ai {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (j:(ws.map E.tt).Nodup)
  (h:i8 (f0 M) (g3 M) d nb.toNat zs (ws.map E.tt).toFinset) (s:zs.length<=1) :
  w5 nb d (M^^^d) ws=AC:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=S4 j h;simp[w5,ha]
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
     simp only[f0,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w5,e7,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w5,e7,af,beq_eq,i5];left;rw[h1,h2,bo,<- he]
       . simp only[w5,e7,af,beq_eq,i0];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=S4 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- CB] using this.symm
     simp[w5,e7,hx,t]
lemma Fq {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (qf:(ws.map E.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (qd:e≠0) (qc:e≠M)
  (h:i8 (f0 M) (g3 M) e nb.toNat zs (ws.map E.tt).toFinset) (hle:zs.length<=2) :
  B7 nb M e (M^^^e) ws=AC:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Ai qf h h1
   cases ws with
   | nil=>simp[w5] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[B7,w5] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w5,e7,af,beq_eq] at zw;simp only[B7,e7,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w5] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p3 h;rw[bR qf,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have qx:∃ za o s1 s2,
      za.toNat+o.toNat<=nb.toNat /\
      q7 (f0 M) (g3 M) za (ws.map E.tt).toFinset z1 s1 /\
      q7 (f0 M) (g3 M) o s1 z2 s2/\s2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨s2,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩ | ⟨qy,hs1,⟨s2,⟨zj,zd⟩ | ⟨qw,zj,zd⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,s2,by simp,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,s2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,s2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AC,s1,s2,by cases nb<;>simp at qy qw,hs1,zj,zd⟩
    obtain ⟨za,o,s1,s2,zh,⟨A1,d,z,qm,hs0,rfl⟩,⟨A2,zr,s,ql,hs1,rfl⟩,zd⟩:=qx;have qt:z2 ∉ zr:=fun hm=>ql (hs1 ▸ bw _ hm)
    have qv:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv qt,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qv;have hz2g:z2=e:=AZ (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>qm (hs0 ▸ bw _ hm)
    have qb:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BT a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BT a)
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
       have zb:=j a (qu ▸ zu x (by simp));simp only[f0,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[f0,bi,bh,bj] at zc;rcases qh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[f0,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[B7,e7,af,beq_eq,i5,i0];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
         have h1:=bj.mp (bi.mp l).1;rw[<- qk] at h1;have:=congrArg (M^^^·) h1;simpa[<- CB] using this.symm
        simp only[B7,e7,af,beq_eq,i5,i0,u7];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[f0,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[B7,e7,af,beq_eq,i5,i0,u7];rcases qr with rfl | rfl<;>rcases hw with rfl | rfl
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
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=cu a {b};simp at h2;omega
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
        rw[qi];ext q;simp only[BA,bh,bj];tauto
       have qs:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=cu a {b};simp at this;omega
       have qq:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=cu a {b};simp at this;omega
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
       simp only[f0,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[B7,e7,af,beq_eq,i5,i0]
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
def i3 (ws:W E) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma Uj {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (k:(ws.map E.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i3 ws l<=((ws.map E.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC)).card:=by
 induction ws with
 | nil=>simp[i3]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n8 g).2 l hl;simp only[i3,bL,db,AH,AY]
  have j:w.tt ∉ (f.map E.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AC
  . simp only[hf,↓reduceIte,bv j];unfold i3 at iht;omega
  . have n:b7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q8 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W E):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (f0 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,k5 e av (w.tt&&&e)) /\
   b7 pz l+lb_l+i3 ws l=32+u+k
lemma Uw {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W E}
  (h:q8 d e k nu2 pz ws) (hle:f<=nu2) :
  q8 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma H7 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W E}
  (z2:(ws.map E.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q8 avM_fn d k nu pz ws)
  (z0:i8 (f0 M) (g3 M) e nu zs (ws.map E.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f7 d.length=f7 d.length:=by
 rw[v3 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cx,cy hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map E.tt).toFinset,k5 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ev f q o zs nu (ws.map E.tt).toFinset av z0 i;have g:=Fv r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (L8 g (by omega) z)
 have hfc:=Uj z2 y hl;omega
lemma Ud {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W E} {a b:E} :
  ∀ (l1 j:W E) (e:ℕ) (f:W E) (c:g0),
   (c ∈ n9 k m i d g sz ls pz ws a b (c7 d a) (c7 d b)
      (lor e (a6 d l1)) (e6 l (l1.reverse++j) f) f AB \/
    c ∈ n9 k m i d g sz ls pz ws a b (c7 d a) (c7 d b)
      (lor e (a6 d l1)) (e6 l (l1.reverse++j) f) f AC) ->
   c ∈ E1 k m i d g sz ls pz ws a (c7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,E1,bp,BN,x0,i0,ct] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,E1,bp];right;apply ih (y::j) (lor e (c7 d y)) f c;simpa[be,bd,n0,i0,bk] using hc
lemma Ue {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W E} {a b:E} :
  ∀ (l0 i:W E) (e:ℕ) (l1 f:W E) (c:g0),
   (c ∈ n9 j k h d g sz ls pz ws a b (c7 d a) (c7 d b)
      (lor (lor e (a6 d l0)) (a6 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AB \/
    c ∈ n9 j k h d g sz ls pz ws a b (c7 d a) (c7 d b)
      (lor (lor e (a6 d l0)) (a6 d l1)) (e6 (l0.reverse++i) l1.reverse f) f AC) ->
   c ∈ k4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,k4,bp,BN,x0,i0,ct] at hc ⊢;left;exact Ud l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,k4,bp];right;apply ih (y::i) (lor e (c7 d y)) l1 f c;simpa[be,bd,n0,i0,bk] using hc
lemma Vq {i j g:ℕ} {f sz ls pz:ℕ} {ws:W E} {a:E} :
  ∀ (l0 h:W E) (d:ℕ) (e:W E) (c:g0),
   c ∈ I7 i j g f sz ls pz ws a (lor d (a6 AB l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w6 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w6,bp,BN,x0,i0,ct] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w6,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n0,c7,i0,bk] using hc
lemma Gj {l1 l2:W E} (hp:l1.Perm l2) (l:ℕ):i3 l1 l=i3 l2 l :=
 (hp.map _).sum_eq
lemma Tm {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W E} {a b nw:E} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f0 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q8 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=b7 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,AB=>z0
   | true,AB=>z0 - a.c
   | false,AC=>z0 - b.c
   | true,AC=>(z0 - a.c) - b.c
  let qd:=match z2,z1 with
   | false,AB=>nw::r
   | true,AB=>nw::a::r
   | false,AC=>nw::b::r
   | true,AC=>nw::a::b::r
  q8 y e k nu pz' qd /\
  (z0 < 64^e.length/\∀ l < e.length,b7 z0 l<=62 /\
   b7 z0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have g:=n8 j;have h:=n8 n;have zn:a.c&&&b.c < 64^e.length:=v0 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t6 (t6 j.ha.1 n.ha.1) (v0 j.hb.1)
  . exact t6 (v0 j.ha.1) (t6 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v5,p8]
  . exact Vx h1 h2 h3 h4
  . exact Wf h1 h2 h3 h4
 have zg:∀ l < e.length,b7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v5];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (V3 h1 h2).1
 have zm:=Ab e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m3 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qc:=Ua j n m
 have d:∀ l < e.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b7 (a.c&&&b.c) l<=b7 nw.c l:=by rw[zd];exact qc l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (f0 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k5 zo av' (w.tt&&&zo)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i3 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i3 ws l=b7 a.c l+b7 b.c l+i3 r l:=by
   rw[Gj v l];simp only[i3,bL,db];omega
  have hsum_nwr:i3 (nw::r) l=b7 nw.c l+i3 r l:=by
   simp only[i3,bL,db]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b7 a.c l=0/\b7 b.c l=0
  . rcases Fk av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Fg zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have qa:b7 (a.c&&&b.c) l=0:=by rw[v5,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Fi zc ha' hb' hab' hz',?_,?_⟩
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
      . have qa:b7 (a.c&&&b.c) l=0:=by rw[v5,t.1,t.2];rfl
        omega
  . have zs:b7 a.c l=1\/b7 b.c l=1:=by omega
    have za:k5 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v4 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t9,h0,BZ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bo,bn,cm];exact f b p
         . rw[t9,h1,bl,D7 (by rw[bn,cm])];right;left;rfl
     . rcases (v4 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t9,h0,ct];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bn,cm];exact f a q
         . rw[t9,h1,D7 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Vw zz zy).2 zs;rw[v5] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i3 (nw::b::r) l=b7 b.c l+i3 (nw::r) l:=by
    simp only[i3,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i3 (nw::a::r) l=b7 a.c l+i3 (nw::r) l:=by
    simp only[i3,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m3 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have qb:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i3 (nw::a::b::r) l=b7 a.c l+b7 b.c l+i3 (nw::r) l:=by
    simp only[i3,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Tt {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W E} {a nw:E}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:q8 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=b7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q8 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,b7 z l<=62/\b7 z l=b7 pz l - b7 a.c l):=by
 have g:=n8 zd
 have e:=m3 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (f0 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k5 z1 av' (w.tt&&&z1)) /\
    b7 (pz - a.c) l+lb_l+i3 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cx,cy hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i3 ws l=b7 a.c l+i3 r l:=by
   rw[Gj v l];simp only[i3,bL,db]
  have hsum_nwr:i3 (nw::r) l=b7 a.c l+i3 r l:=by
   simp only[i3,bL,db,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Fl (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Fg t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Fj t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
  . have hca1':b7 a.c l=1:=by omega
    have q:k5 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,L7 (y _ zb)];rcases (v4 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m3 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i3 (nw::a::r) l=b7 a.c l+i3 (nw::r) l:=by
    simp only[i3,bL,db];omega
   rw[e.2 l hl] at heq';omega
lemma Ae {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w6 M (2^d.length - 1) i g sz ls pz ws n f (a5 f)).any (fun s=>l s.ls s.pz s.ws)=AC ->
    s3 M (2^d.length - 1) i (a5 ws) ls pz e l ws n f=AC:=by
 have z:ble sz g=AC:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w6,aq,af] at h;change AA (motive:=fun _=>ac) (s3 M (2^d.length - 1) i (a5 ws) ls pz e l ws m (a::f)) AC _=AC;rw[e7,af];rcases h with h1 | h2
  . left;unfold I7 at h1
    cases hp':E5 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':u5 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m5,List.any_cons,bc,bq,z,ak,<- ze,g8,af] at h1;simp only[Bw,i1,G4,Hf,g8]
    have p:beq (lor (a6 AB ws) a.s1) (2^d.length - 1)=AC:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(a6 AB ws|||a.s1).testBit r=AB:=fun r hr=>by
      rw[au,l8,n2 o]
      have h1:ws.any (fun w=>(c7 AB w).testBit r)=AB:=by
       simp only[AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (a6 AB f) (a6 AB m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (a6 AB ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i0,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AC:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i0,v,ax];simp[hr]
        rw[<- hx] at t
        have q:a6 AB ws|||a.s1=((a6 AB f|||a6 AB m)|||a.a0)|||a.s0:=by
         rw[y,B0,z5,n0,<- We o];apply aw;intro j;simp only[au,c7]
         cases (a6 AB f).testBit j<;>cases (a6 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cz hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a5 (a::f)=lor (a5 f) a.s0:=by
     change a.s0|||a5 f=a5 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma R9 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=b7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,b7 c l<=1)
  (h1:beq (land (sub pz δ) (f7 L)) (f7 L)=AC)
  (h2:beq (land (sub (sub pz δ) c) (f7 L)) (f7 L)=AC) :
  beq (land (sub pz c) (f7 L)) (f7 L)=AC:=by
 have d:=m3 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=b7 (pz - δ) l :=
  (v3 L (pz - δ) d.1).mp (by simpa[i5,beq_eq] using h1)
 have f:=m3 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=b7 (pz - δ - c) l :=
  (v3 L (pz - δ - c) f.1).mp (by simpa[i5,beq_eq] using h2)
 have e:=m3 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v3 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Fn {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,b7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,b7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,b7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,b7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BY]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i0,i5,p8,v5];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma V2 {M:ℕ} {e d:W (ℕ×ℕ)} {w:E} (hw:d9 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,b7 w.nc l<=1:=by
 have hc:=n8 hw;have h1:o5 d.length < 64^d.length:=An d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BY]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[M1,K7 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b7 w.c l<;>decide
lemma Fc {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W E} {a b:E} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a5 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a5 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i0,i5,u7,au,ar,ay] at g;rw[<- g]
 cases d:(a5 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AB:=by
    by_contra h1;have ht:a.s0.testBit r=AC:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a5 ws).testBit r=AC:=by
     rw[g8,l8,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AB:=by
    by_contra h1;have ht:b.s0.testBit r=AC:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a5 ws).testBit r=AC:=by
     rw[g8,l8,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i5,i0,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Vu {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i5,i0,u7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Vv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i5,i0,u7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma T7 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e6 e f d):w ∈ ws:=by
 rw[g];unfold e6 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma S3 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W E} {a b k:E} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:a6 AB (e0 guard isOr a b::k::e6 i j h)=2^d.length - 1) :
  a5 ws=2^d.length - 1:=by
 rw[g8];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l8]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(a6 AB (e0 guard isOr a b::k::e6 i j h)).testBit r=AC:=by
    rw[o,ax];simp[hr]
   rw[l8,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Vu ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,T7 g p,e⟩
 . simp only[hr,decide_false,AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n7 (l w hw)];simp[hr]
lemma Tg (ws:W E) (r:ℕ) :
  (c8 ws).testBit r=AC <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction ws with
 | nil =>
  simp only[c8,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[c8,au,ar,af,ah,Ax,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BG f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,cs] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma H2 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W E} {a b i w:E} {p:ac}
  (zt:(ws.map E.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e6 k l d)
  (v:j3 ((2^e.length - 1)^^^c8 ws) w=AB) :
  j4 (2^e.length - 1) (e0 n p a b::i::e6 k l d)=AB:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=T7 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e6 k l d).map E.tt |>.Nodup:=by
  have hp:AW (a::b::e6 k l d) ws:=by
   rw[z];unfold e6;have h1:AW (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BO
   have h2:AW (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map E.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e6 k l d).map E.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e6 k l d
 have za:∀ r,w.s1.testBit r=AC->(c8 ws).testBit r=AB->(c8 g).testBit r=AB:=by
  intro r z2 zi;by_contra htrue;have ht:(c8 g).testBit r=AC:=by cases h:(c8 g).testBit r<;>simp_all
  rw[Tg] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu zq=>H4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg E.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=AB:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Vv ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AB:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,cs] at y;have z0:e6 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (T7 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (T7 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,BF,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j3 (o^^^c8 g) w=AB:=by
  unfold j3 at v ⊢;simp only[BQ] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (o^^^c8 ws) f) 0=AB->beq (land (o^^^c8 g) f) 0=AB:=by
   intro f zu zm;have zs:land (o^^^c8 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^c8 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^c8 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i5,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n2 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AC:=by simp[o,zv]
     have h0':((o^^^c8 g)&&&f).testBit r=AB:=by rw[<- i5,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(c8 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G0]
 have zf:g.all (j3 (o^^^c8 g))=AB:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma H8 {ws e f d:W E} {a b w:E}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e6 e f d:=by
 rw[g] at hw;unfold e6;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ew {ws:W E} (d:(ws.map E.tt).Nodup)
  {x y:E} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Uv {ws l n j:W E} {a b u1 u2:E}
  (g:(ws.map E.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:E->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e6 l n j,P w=AC:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H8 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H8 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map E.tt).Nodup:=g.sublist (List.filter_sublist.map E.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BW] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[BF,bL,BF,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AC:=by rw[<- Ew g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AC:=by rw[<- Ew g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BM,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Uu {ws k l i:W E} {a b u1 u2 u3:E} {us:W E}
  (m:(ws.map E.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:E->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e6 k l i,P w=AC:=by
 have d:((ws.filter P).map E.tt).Nodup:=m.sublist (List.filter_sublist.map E.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H8 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H8 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,H8 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Gv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t8,t7];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Sz {M:ℕ} {d y:W (ℕ×ℕ)} {zi za ls pz:ℕ} {f:ac}
  {v:ℕ->ℕ->W E->ac} {ws:W E} {u1 u2:E}
  (zd:∀ w ∈ ws,d9 M d y w)
  (h1:u1 ∈ ws) (h2:u2 ∈ ws) (zo:u1≠u2)
  (zk:j3 ((2^d.length - 1)^^^c8 ws) u1=AB)
  (zj:j3 ((2^d.length - 1)^^^c8 ws) u2=AB) :
  ∀ n o,(∀ a ∈ n,a ∈ ws)->s3 zi (2^d.length - 1) za (a5 ws) ls pz f v ws n o=AB:=by
 set e:=2^d.length - 1
 have m:∀ u ∈ ws,j3 (e^^^c8 ws) u=AB ->
   ∃ r,e.testBit r=AC/\(a5 ws).testBit r=AB/\∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold j3 at hv;simp only[BQ] at hv;have zn:land (e^^^c8 ws) u.a0≠0:=fun hz=>by rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  have zr:∃ r,(land (e^^^c8 ws) u.a0).testBit r=AC:=by
   by_contra t;push Not at t;apply zn;apply aw;intro r;rw[cp];cases h:(land (e^^^c8 ws) u.a0).testBit r
   . rfl
   . exact absurd h (t r)
  rcases zr with ⟨r,hr⟩;rw[i5,ar,ah,ay] at hr;have j:=zd u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ay] at h2'
   have hs0sub:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>by
    rw[j.hs0,ar,ah] at h0;exact h0.2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have l:(c8 ws).testBit r=AB:=by
   cases hd:(c8 ws).testBit r
   . rfl
   . exfalso;have h1':=hr.1;rw[hd] at h1';have ze:e.testBit r=AB:=by cases hm:e.testBit r<;>simp_all
     have z0:r < d.length:=by
      by_contra zq;rw[Gv j r (cz zq)] at g;cases g.1
     have z:e.testBit r=AC:=by
      change (2^d.length - 1).testBit r=AC;rw[ax];exact decide_eq_true z0
     rw[z] at ze;cases ze
  have p:e.testBit r=AC:=by
   have h1':=hr.1;rw[l] at h1';cases hm:e.testBit r<;>simp_all
  have i:∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=fun a ha zh=>by
   cases zg:a.s1.testBit r
   . rfl
   . exact absurd (H4 ws r l a ha u hu zg g.1) zh
  refine ⟨r,p,?_,i⟩;rw[g8,l8];cases h:ws.any (fun w=>(c7 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,z2⟩:=bz.mp h
    by_cases zf:a=u
    . subst zf;exact absurd z2 (by simp[c7,g.2])
    . have zc:=zd a ha;rw[c7,zc.hs0,ar,ah] at z2;exact absurd z2.2 (by simp[i a ha zf])
 obtain ⟨r1,z,zt,zm⟩:=m u1 h1 zk;obtain ⟨r2,zp,zs,zl⟩:=m u2 h2 zj
 have k:∀ a ∈ ws,beq (lor (a5 ws) a.s1) e=AB:=by
  intro a ha;cases h:beq (lor (a5 ws) a.s1) e
  . rfl
  . exfalso;have z1:=beq_eq.mp h
    by_cases s:a=u1
    . rw[s] at z1;have h':=congrArg (·.testBit r2) z1;rw[i0,au,zs,zl u1 h1 zo,zp] at h';cases h'
    . have h':=congrArg (·.testBit r1) z1;rw[i0,au,zt,zm a ha s,z] at h';cases h'
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a zb ih =>
  intro o q
  change AA (motive:=fun _=>ac) (s3 _ _ _ _ _ _ _ _ _ zb (a::o)) AC
   (AA AB _ (beq (lor (a5 ws) a.s1) e))=AB
  rw[k a (q a (by simp))];exact ih (a::o) (fun x hx=>q x (by simp[hx]))
lemma Wc {M:ℕ} {z n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (zd o:ℕ->ℕ->W E->ac) (ws:W E)
  (qq:(ws.map E.tt).Nodup) (qo:∀ w ∈ ws,d9 M z n w)
  (z1:pz < 64^n.length) (ze:∀ l < n.length,32<=b7 pz l)
  (qw:succ sz=j) :
  ((k4 M (2^z.length - 1) (f7 n.length) AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC \/
   s3 M (2^z.length - 1) (f7 n.length) (a5 ws) ls pz AC zd ws ws []=AC) ->
   J4 M (2^z.length - 1) (f7 n.length) (shiftRight (f7 n.length) 5) (a5 ws) (c8 ws) ls pz zd o ws (e4 (fun _=>AB) (e5 ws))=AC:=by
 let e:=f7 n.length;let k:=2^z.length - 1;let ck (w:E):=beq (land (sub pz w.c) e) e;have hnd':((e5 ws).map E.tt).Nodup:=((I2 ws).map E.tt).nodup_iff.mpr qq;have hwf':∀ w ∈ e5 ws,d9 M z n w:=fun w hw=>qo w ((I2 ws).subset hw);have qg:ble (sub sz 1) j=AC:=ble_eq.mpr (by change sz - 1<=j;omega);have qf:ble sz j=AC:=ble_eq.mpr (by omega);have qe:ble (succ sz) j=AC:=ble_eq.mpr (by omega);have qj:beq sz j=AB:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have qi:beq (succ sz) j=AC:=beq_eq.mpr qw;have qh:beq (succ (succ sz)) j=AB:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':E->ac) (m:ac) (f:E->E->ac) a b g i d,
   e5 ws=g.reverse++a::(i.reverse++b::d) ->
   ((j4 k (e0 e m a b::a::e6 g i d)=AC \/
    j4 k (e0 e m a b::b::e6 g i d)=AC)->f a b=AC) ->
   (j5 M k e AC j sz ls pz ws a b a.s1 b.s1 (lor (b6 g) (b6 i)) g i d m).any (fun s=>o s.ls s.pz s.ws)=AC ->
   i4 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if m then p5 M k e (shiftRight e 5) pz (beq (a5 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b6 g) (b6 i)) (b6 d) g i (e4 ck' d) (lor a.tt b.tt)
    else p4 k e (shiftRight e 5) pz (beq (a5 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b6 g) (b6 i)) (b6 d) g i (e4 ck' d) (land a.tt b.tt))=AC:=by
  intro ck' m f a b g i d p zk h;have zn:a ∈ e5 ws:=p ▸ by simp
  have zm:b ∈ e5 ws:=p ▸ by simp
  have u:=hwf' a zn;have t:=hwf' b zm;have za:a.c < 64^n.length/\∀ l < n.length,b7 a.c l<=1:=⟨(n8 u).1,fun l hl=>((n8 u).2 l hl).1⟩;have z2:b.c < 64^n.length/\∀ l < n.length,b7 b.c l<=1:=⟨(n8 t).1,fun l hl=>((n8 t).2 l hl).1⟩;have hδ_and:=Fn ⟨u.ha.1,fun l hl=>(u.ha.2 l hl).1⟩ (V2 t) ⟨t.ha.1,fun l hl=>(t.ha.2 l hl).1⟩ (V2 u);have hδ_or:=Fn ⟨u.hb.1,fun l hl=>(u.hb.2 l hl).1⟩ (V2 t) ⟨t.hb.1,fun l hl=>(t.hb.2 l hl).1⟩ (V2 u)
  cases m<;>(
   unfold j5 at h
   simp only[ae,↓reduceIte,qg,qf,qe,qj,qi,qh,
    aj,ak,an,ao,ap,j0] at h
   first
   | (cases x:i4 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (cases x:i4 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨x,?_⟩;simp only[p4,p5,ae,↓reduceIte];apply f6 z0;rw[e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j0] at hb;apply f6 hb
     first | unfold M4 | unfold M7
     apply f6 hf;(first | unfold j1 | unfold j2);simp only[z7,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have qn:f a b=AC:=zk (inl (by rw[<- z3];simpa[e0] using zf))
     have qy:ck a=AC:=by
      first
      | exact R9 z1 ze hδ_and.1 hδ_and.2 za.1 za.2 z0 zx
      | exact R9 z1 ze hδ_or.1 hδ_or.2 za.1 za.2 z0 zx
     apply f6 (by simp[qn,qy]);simp only[<- j0] at hb;apply f6 hb
     first | unfold G1 | unfold G2
     apply f6 zx;simp only[<- j0] at zq;apply f6 zq
     first
     | (have hd:=D1 k (e0 e AB a b) a g i (e4 ck' d);simp only[m4,<- z3,e0,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=D1 k (e0 e AC a b) a g i (e4 ck' d);simp only[m4,<- z3,e0,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f6 zf;apply f6 hf;(first | unfold j1 | unfold j2);simp only[z7,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have qn:f a b=AC:=zk (inr (by rw[<- z3];simpa[e0] using zf))
     have qx:ck b=AC:=by
      first
      | exact R9 z1 ze hδ_and.1 hδ_and.2 z2.1 z2.2 z0 zv
      | exact R9 z1 ze hδ_or.1 hδ_or.2 z2.1 z2.2 z0 zv
     apply f6 (by simp[qn,qx]);simp only[<- j0] at hb;apply f6 hb
     first | unfold G1 | unfold G2
     apply f6 zv;simp only[<- j0] at zq;apply f6 zq
     first
     | (have hd:=D1 k (e0 e AB a b) b g i (e4 ck' d);simp only[m4,<- z3,e0,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=D1 k (e0 e AC a b) b g i (e4 ck' d);simp only[m4,<- z3,e0,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f6 zf;apply f6 hf;(first | unfold j1 | unfold j2);simp only[z7,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(R8 (e0 e AB a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Fc AB hwf' zn zm (beq_eq.mp zl);rw[F6] at r;have zo:beq (a5 ws) k=AC:=beq_eq.mpr r;apply f6 zo;unfold Av;apply f6 zw;rw[F6,r] at zl;apply f6 zl)
     | (have hc:=(R8 (e0 e AC a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Fc AC hwf' zn zm (beq_eq.mp zl);rw[F6] at r;have zo:beq (a5 ws) k=AC:=beq_eq.mpr r;apply f6 zo;unfold Ay;apply f6 zw;rw[F6,r] at zl;apply f6 zl)
     apply f6 hf;(first | unfold j1 | unfold j2);simp only[z7,m4];exact hn)
 have v:∀ (ck':E->ac) (f:E->E->ac)
   (fA fO:E->ac->E->ac->ℕ->ℕ->W E->W E->d7->ℕ->ac),
   (∀ m a b g i d,e5 ws=g.reverse++a::(i.reverse++b::d) ->
    (j4 k (e0 e m a b::a::e6 g i d)=AC \/
     j4 k (e0 e m a b::b::e6 g i d)=AC)->f a b=AC) ->
   (∀ a b zc y g i d tt,p4 k e (shiftRight e 5) pz (beq (a5 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fA a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (∀ a b zc y g i d tt,p5 M k e (shiftRight e 5) pz (beq (a5 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fO a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (k4 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC ->
   u0 ls fA fO (e4 ck' (e5 ws))=AC:=by
  intro ck' f fA fO zk x1 qz q
  rw[T0 ck' ls fA fO
   (fun a b zc y _ _ g i d tt=>fA a (ck' a) b (ck' b) zc y g i (e4 ck' (j9 d)) tt)
   (fun a b zc y _ _ g i d tt=>fO a (ck' a) b (ck' b) zc y g i (e4 ck' (j9 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g5])
   (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)]
  exact H3 M k e AC j sz ls pz o ws qq _ _
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d p (zk AB a b g i d p) (by simpa only[c7,j0] using h);exact ⟨hp,by simpa only[g5,ae,↓reduceIte] using x1 a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d p (zk AC a b g i d p) (by simpa only[c7,j0] using h);exact ⟨hp,by simpa only[g5,↓reduceIte] using qz a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) q
 intro zg;change J4 M k e (shiftRight e 5) (a5 ws) (c8 ws) ls pz zd o ws (e4 (fun _=>AB) (e5 ws))=AC;unfold J4
 cases zb:beq (a5 ws) k
 . rw[Fz,m4,Gi];have zz:xor k (c8 ws)=k^^^c8 (e5 ws):=by rw[Aw];rfl
   rw[zz]
   cases hf:(e5 ws).filter (fun w=>!j3 (k^^^c8 (e5 ws)) w) with
   | nil =>
    rw[e7,af];rcases zg with q | hu
    . left;unfold Bs;rw[U8];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I6];exact id) q
    . exact inr hu
   | cons u1 qt =>
    cases qt with
    | nil =>
     rw[e7,af];rcases zg with q | hu
     . left;unfold Bt
       have qm:∀ m a b g i d,e5 ws=g.reverse++a::(i.reverse++b::d) ->
         (j4 k (e0 e m a b::a::e6 g i d)=AC \/
          j4 k (e0 e m a b::b::e6 g i d)=AC)->(beq a.tt u1.tt||beq b.tt u1.tt)=AC:=by
        intro m a b g i d p hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ (e5 ws).filter (fun w=>!j3 (k^^^c8 (e5 ws)) w):=by rw[hf];simp
        have zs:=H8 p (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:j3 (k^^^c8 (e5 ws)) u1=AB:=by simpa using (ca.mp zt).2
        rcases hd with hda | zj
        . rw[H2 hnd' hwf' p (inl rfl) zs zr] at hda;cases hda
        . rw[H2 hnd' hwf' p (inr rfl) zs zr] at zj;cases zj
       exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ qm
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I3,F0];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I6,F3];all_goals exact id) q
     . exact inr hu
    | cons u2 qa =>
     have qc:s3 M k e (a5 ws) ls pz AC zd ws ws []=AB:=by
      have qd:((u1::u2::qa).map E.tt).Nodup:=by
       rw[<- hf];exact hnd'.sublist (List.filter_sublist.map E.tt)
      have qb:u1.tt≠u2.tt:=fun he=>(bf.mp qd).1 (by simp[he]);have zy:u1≠u2:=fun he=>qb (congrArg E.tt he);have qs:=ca.mp (hf ▸ (by simp:u1 ∈ u1::u2::qa));have qr:=ca.mp (hf ▸ (by simp:u2 ∈ u1::u2::qa));have x3:u1 ∈ ws:=(I2 ws).subset qs.1;have x2:u2 ∈ ws:=(I2 ws).subset qr.1;have qv:j3 (k^^^c8 ws) u1=AB:=by rw[<- Aw];simpa using qs.2
      have qu:j3 (k^^^c8 ws) u2=AB:=by rw[<- Aw];simpa using qr.2
      exact Sz qo x3 x2 zy qv qu ws [] (fun _ hx=>hx)
     have q:(k4 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC:=by
      rcases zg with hk | hu
      . exact hk
      . rw[qc] at hu;cases hu
     cases qa with
     | nil =>
      unfold Bu
      have ql:∀ m a b g i d,e5 ws=g.reverse++a::(i.reverse++b::d) ->
        (j4 k (e0 e m a b::a::e6 g i d)=AC \/
         j4 k (e0 e m a b::b::e6 g i d)=AC)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AC:=by
       intro m a b g i d p hd;rw[ah,beq_eq,beq_eq];by_contra qp;obtain ⟨w,zi,zp⟩:=Uv hnd' p (fun w=>!j3 (k^^^c8 (e5 ws)) w) hf qp;have zh:j3 (k^^^c8 (e5 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H2 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H2 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ ql
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I3,F0];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I6,F3];all_goals exact id) q
     | cons u3 tl3 =>
      have qk:∀ m a b g i d,e5 ws=g.reverse++a::(i.reverse++b::d) ->
        (j4 k (e0 e m a b::a::e6 g i d)=AC \/
         j4 k (e0 e m a b::b::e6 g i d)=AC)->AB=AC:=by
       intro m a b g i d p hd;obtain ⟨w,zi,zp⟩:=Uu hnd' p (fun w=>!j3 (k^^^c8 (e5 ws)) w) hf;have zh:j3 (k^^^c8 (e5 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H2 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H2 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      rw[Fm];exact v (fun _=>AB) (fun _ _=>AB) _ _ qk (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F3];exact id) q
 . rw[e7,af];rcases zg with q | hu
   . left;rw[U8];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) q
   . exact inr hu
lemma Wb {M:ℕ} {l r:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (n:ℕ->ℕ->W E->ac) (ws:W E)
  (zd:(ws.map E.tt).Nodup) (ze:∀ w ∈ ws,d9 M l r w) :
  (k4 M (2^l.length - 1) guard AC d d ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=AC ->
   N8 M (2^l.length - 1) guard (shiftRight guard 5) (a5 ws) ls pz n ws (e4 (fun _=>AB) (e5 ws))=AC:=by
 set m:=2^l.length - 1
 have hwf':∀ w ∈ e5 ws,d9 M l r w:=fun w hw=>ze w ((I2 ws).subset hw);have y:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have x:ble d d=AC:=ble_eq.mpr (le_refl _);have v:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq d d=AC:=beq_eq.mpr rfl;have z:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro t;unfold N8
 cases z2:beq (a5 ws) m
 . rw[T0 (fun _=>AB) ls _ _
    (fun a b za q _ _ g i f tt=>L0 m guard (shiftRight guard 5) pz n ws a b za q g i (e4 (fun _=>AB) (j9 f)) tt)
    (fun a b za q _ _ g i f tt=>L2 M m guard (shiftRight guard 5) pz n ws a b za q g i (e4 (fun _=>AB) (j9 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g5])
    (fun _ _ _ _ _ _ _=>by simp only[g5]) (e5 ws)]
   refine H3 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f z1 h;unfold j5 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c7] at h
    first
    | (cases e:i4 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (cases e:i4 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold L0 | unfold L2
    simp only[g5];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j0] at hb;apply f6 hb;apply f6 j;simp only[<- j0] at o;rw[<- e7] at o;apply f6 o
      first
      | (have hd:=R7 m (e0 guard AB a b) g i (e4 (fun _=>AB) f);simp only[m4,<- D4,e0,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=R7 m (e0 guard AC a b) g i (e4 (fun _=>AB) f);simp only[m4,<- D4,e0,↓reduceIte] at hd;rw[<- hd] at p)
      apply f6 p;apply f6 hf;(first | unfold j1 | unfold j2);simp only[z7,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have u:a5 (e5 ws)=m:=by
       first
       | exact S3 hwf' z1 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons a (B1 g i f)))];exact beq_eq.mp (by simpa[e0] using k))
       | exact S3 hwf' z1 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons a (B1 g i f)))];exact beq_eq.mp (by simpa[e0] using k))
      rw[F6] at u;rw[beq_eq.mpr u] at z2;cases z2
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have u:a5 (e5 ws)=m:=by
       first
       | exact S3 hwf' z1 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons b (B1 g i f)))];exact beq_eq.mp (by simpa[e0] using k))
       | exact S3 hwf' z1 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- I5 AB (List.Perm.cons _ (List.Perm.cons b (B1 g i f)))];exact beq_eq.mp (by simpa[e0] using k))
      rw[F6] at u;rw[beq_eq.mpr u] at z2;cases z2)
 . rw[V6];unfold Bk;refine H3 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f _ h;unfold j5 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c7] at h
    first
    | (cases e:i4 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (cases e:i4 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n1 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f6 j;rw[e7,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j0] at hb;apply f6 hb;simp only[<- j0] at o;rw[<- e7] at o;apply f6 o
      first
      | (have hd:=S5 m (e0 guard AB a b) g i (d5 f);simp only[g5,<- D4,e0,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=S5 m (e0 guard AC a b) g i (d5 f);simp only[g5,<- D4,e0,↓reduceIte] at hd;rw[<- hd] at p)
      apply f6 p;apply f6 hf;(first | unfold j1 | unfold j2);simp only[r9,g5];exact hn
    . right;rw[e7,af];left;obtain ⟨zc,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D2 (e0 guard AB a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D2 (e0 guard AC a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply f6 k;apply f6 zc;apply f6 hf;(first | unfold j1 | unfold j2);simp only[r9,g5];exact hn
    . right;rw[e7,af];right;obtain ⟨zb,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D2 (e0 guard AB a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D2 (e0 guard AC a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply f6 k;apply f6 zb;apply f6 hf;(first | unfold j1 | unfold j2);simp only[r9,g5];exact hn)
lemma Wd (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W E->ac) (ws:W E)
  (z0:(ws.map E.tt).Nodup) (hsz:succ sz < d) :
  (k4 i o e AC d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC ->
   N9 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (d5 (e5 ws))=AC:=by
 have v:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AC:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have x:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   e5 ws=j.reverse++a::(k.reverse++b::g) ->
   (j5 i o e AC d sz ls pz ws a b a.s1 b.s1 (lor (b6 j) (b6 k)) j k g m).any (fun s=>l s.ls s.pz s.ws)=AC ->
   i4 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   D9 i o e d sz pz l ws m a b j k g=AC:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j5 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j0] at h
   first
   | (cases f:i4 ls a.tt b.tt (land a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:m9 (land a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (cases f:i4 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n1 i (lor a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨f,?_⟩;simp only[D9,ae,↓reduceIte];rw[i9];apply f6 n;rw[i9,i9,i9,i9,e7,e7,e7,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j0] at hb;apply f6 hb;apply f6 hf;rw[i9,i9]
     (first | unfold j1 | unfold j2);simp only[r9,g5];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j0] at hb;apply f6 hb;rw[i9];apply f6 z;apply f6 hf;rw[i9,i9]
     (first | unfold j1 | unfold j2);simp only[r9,g5];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j0] at hb;apply f6 hb;rw[i9];apply f6 y;apply f6 hf;rw[i9,i9]
     (first | unfold j1 | unfold j2);simp only[r9,g5];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[i9];apply f6 r;apply f6 hf;rw[i9,i9]
     (first | unfold j1 | unfold j2);simp only[r9,g5]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f6 z1 hn)
 unfold N9
 exact H3 i o e AC d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q (by simpa only[c7,j0] using h);exact ⟨hp,by simpa only[D9,i9,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q (by simpa only[c7,j0] using h);exact ⟨hp,by simpa only[D9,i9,↓reduceIte] using hd⟩)
lemma Vt {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:ac) (st0:g0)
  (f:(st0.ws.map E.tt).Nodup) (i:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (o:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=b7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w3 target st0.ws||(n5 M (2^pairs.length - 1) (f7 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k6 M target g (2^pairs.length - 1) (f7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC ->
   k6 M target g (2^pairs.length - 1) (f7 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AC:=by
 have p:ble (i2 st0.ws) (succ (succ (k+2)))=AC:=by rw[x6];exact ble_eq.mpr t
 cases nb
 . unfold k6 n5;simp only[ae,↓reduceIte,aj,an,S9];unfold V1;simp only[i1,G4,V5,g8,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (a6 AB st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢
       cases n:beq (i2 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:i2 st0.ws<=succ (k+2):=by
          rw[x6] at n ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at n;cases n
          omega
         exact Tz M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (i2 st0.ws) st0.ls st0.pz _ st0.ws f y d
       . simp only[↓reduceIte];rw[beq_eq.mp n] at d;exact Ez M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
 . unfold k6 n5;simp only[↓reduceIte,ai,ao,S9];unfold V7;simp only[i1,G4,V5,V6,Gh,Fp,g8,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (i2 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AV,bs,af] at d ⊢;have s:i2 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[x6] at s
       cases m:beq (i2 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[x6,beq_eq.mpr he] at m;cases m
         cases j:beq (succ (i2 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[x6,beq_eq.mpr he] at j;cases j
           have x:succ (i2 st0.ws) < succ (k+2):=by rw[x6];omega
           rcases d with hb | hu
           . left;exact Wd M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (i2 st0.ws) st0.ls st0.pz _ st0.ws f x hb
           . right;rw[<- g8];exact Ae (f7 lanes.length) (succ (k+2)) (i2 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[x6];omega) (ble_eq.mpr (by rw[x6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte];have u:succ (i2 st0.ws)=succ (k+2):=beq_eq.mp j;rw[<- g8];apply Wc (succ (k+2)) (i2 st0.ws) st0.ls st0.pz _ _ st0.ws f i o r u;rcases d with hb | hu
           . exact inl hb
           . exact inr (Ae (f7 lanes.length) (succ (k+2)) (i2 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[x6];omega) (ble_eq.mpr (by rw[x6];omega)).symm st0.ws [] rfl hu)
       . simp only[↓reduceIte,af];have v:i2 st0.ws=succ (k+2):=beq_eq.mp m;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- g8];exact Wb (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f i hb
         . right
           have z0:AB=ble (succ (i2 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (i2 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- g8];exact Ae (f7 lanes.length) (succ (k+2)) (i2 st0.ws) st0.ls st0.pz AB _ st0.ws i (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (a6 AB st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;exact Ez M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
lemma Xd {M y:ℕ} {qj:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AC/\y.testBit pq.1=AC /\
            M.testBit pq.2=AC/\y.testBit pq.2=AB)
  (qp:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (qj p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W E}
  (xf:(ws.map E.tt).Nodup) (xb:∀ w ∈ ws,d9 M n f w)
  (qz:q8 qj f (k+3) nb.toNat pz ws)
  (yf:o2 (f0 M) (g3 M) y nb.toNat ls zs (ws.map E.tt).toFinset)
  (ua:zs.length<=k+3) (ul:ws.map E.tt≠[y]) :
  ∃ (c:g0) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     a6 AB ws=2^n.length - 1/\nb'=AB /\
     c ∈ k4 M (2^n.length - 1) (f7 f.length) AB (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AC/\c ∈ k4 M (2^n.length - 1) (f7 f.length) AC (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AB/\c ∈ w6 M (2^n.length - 1) (f7 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q8 qj f (k+2) nb'.toNat c.pz c.ws /\
    o2 (f0 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map E.tt).toFinset:=by
 have u1:=o6 yf
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=S4 xf yf;exact absurd (by simp[hx]) ul
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f7 f.length
  have qx:∀ l < f.length,32<=b7 pz l :=
   (v3 f.length pz qz.1).mp (H7 qp xf xb qz u1 ua)
  have hle':zs'.length<=k+2:=by simp only[bg] at ua;omega
  have qb:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i8 (f0 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W E),
    (m.map E.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map E.tt).toFinset=insert z g ->
    (chkT=AC->m.length=k+3)->(chkS=AC->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ w4 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold w4;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Ad hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=F4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases yf with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,yu,rfl,hz⟩,x3,qq,hs,rfl⟩,zl⟩ |
            ⟨ui,⟨A,g,⟨a_tt,rfl,hz⟩,x3,qq,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=p3 zx;rw[bv qt] at ql;have xa:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));have yt:b_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,xo,rfl⟩:=az.mp xa;obtain ⟨wb,xn,rfl⟩:=az.mp yt;have yw:wa≠wb:=fun he=>yu (congrArg E.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:E} {l0 l1 t:W E},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f0 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      o2 (f0 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W E,(m.map E.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map E.tt).toFinset=insert z g->a6 d m=z0) ->
      ∃ c ∈ k4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q8 qj f (k+2) nu_out c.pz c.ws /\
        o2 (f0 M) (g3 M) y nu_out c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d nu_out a b l0 l1 t yp qk yb hz' ye qh ys;have q:=o6 qh;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[qk];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BO
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BO (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have qi:((a::b::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp xf;have qo:a.tt ∉ r.map E.tt:=fun hm=>(bf.mp qi).1 (ch _ hm);have xl:b.tt ∉ r.map E.tt:=(bf.mp (bf.mp qi).2).1;have qf:(r.map E.tt).Nodup:=(bf.mp (bf.mp qi).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp qi).1 (by simp[he]);have ym:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=xb a (ze.mem_iff.mpr (by simp));have qe:d9 M n f b:=xb b (ze.mem_iff.mpr (by simp));have qd:∀ w ∈ r,d9 M n f w:=fun w hw=>xb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have yr:u5 M z ws=AC :=
      Ge z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yo:i4 ls a.tt b.tt z=AC:=Yy ls a.tt b.tt z ye
     have yy:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AB,h⟩
      . exact ⟨AC,h⟩
     obtain ⟨e,zw⟩:=yy;let xs:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xe:=xs^^^xx;let xr:=xs&&&xe;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let ud:=xe^^^xr;let znc:=o5 f.length^^^zc;let nw:E:=⟨z,xs,xx,xr,xe,ud,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw xs xx xe xr za zb zc nw ⊢
      . subst zw;exact Za zg qe
      . subst zw;exact aA zg qe
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xk:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- xk,<- yb]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qo (h ▸ hv);have h2:v≠b.tt:=fun h=>xl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xg:=Tm (nw:=nw) e zg qe zw rfl hz' ze (Uw qz yp) qx o zu;have zm:=xg.1;have zn:=xg.2.1
     have xm:∃ m zi,
       m=(match o,zu with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r) /\
       zi=(match o,zu with | false,AB=>zd | true,AB=>zd - a.c | false,AC=>zd - b.c | true,AC=>(zd - a.c) - b.c) /\
       (m.map E.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
       (m.map E.tt).toFinset=insert z g/\m.length<=k+3:=by
      have qc:z ∉ r.map E.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (yb ▸ by simp[he])
      have y1:z≠b.tt:=fun he=>qq (yb ▸ by simp[he])
      cases qa:o<;>cases xu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xu
        have z1:((nw::r).map E.tt).Nodup:=bf.mpr ⟨qc,qf⟩
        have zp:((nw::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xu
        have z1:((nw::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,y1,qc],bf.mpr ⟨xl,qf⟩⟩
        have zp:((nw::b::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∉ g:=by simpa[zu] using xu
        have z1:((nw::a::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
        have zp:((nw::a::r).map E.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        have hb':b.tt ∈ g:=by simpa[zu] using xu
        have z1:((nw::a::b::r).map E.tt).Nodup :=
         bf.mpr ⟨by simp[nw,x1,y1,qc],bf.mpr ⟨by simp[hab',qo],bf.mpr ⟨xl,qf⟩⟩⟩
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
         rw[<- cb E.tt,<- bR z1,zp,bv qt];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact qe;exact qd w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=xm;have hstep_inv':q8 qj f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=H7 qp hnc u hstep_inv' (zh ▸ q) hle'
     have qv:zd&&&gd=gd:=by
      rw[v3 f.length zd zn];intro l hl;have xq:=(v3 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b7 zi l<=b7 zd l:=by
       rw[zq];have zt:=n8 zg;have qs:=n8 qe
       have yv:∀ j < f.length,31<=b7 zd j:=by
        intro j hj;have hq:b7 zd j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(xg.2.2 j hj).2;have:=qx j hj;have:=(n8 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m3 f.length zd b.c zn qs.1 (fun j hj=>by
          have:=yv j hj;have:=(qs.2 j hj).1;omega)).2 l hl];omega
       . rw[(m3 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yv j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have yc:=m3 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=yv j hj;have:=(zt.2 j hj).1;omega)
         have ug:=m3 f.length (zd - a.c) b.c yc.1 qs.1 (fun j hj=>by
          rw[yc.2 j hj];have:=yv j hj;have:=(zt.2 j hj).1;have:=(qs.2 j hj).1;omega)
         rw[ug.2 l hl,yc.2 l hl];omega
      omega
     have yi:a6 d m=z0:=ys m hnc u zh
     have zz:lor (lor (lor 0 (a6 d l0)) (a6 d l1)) (a6 d t)=a6 d r:=by
      simp[r,B0,bk]
     have yx:⟨z,zi,m⟩ ∈ n9 M z0 gd d (k+3) ws.length ls pz ws a b (c7 d a) (c7 d b)
       (lor (lor 0 (a6 d l0)) (a6 d l1)) r t e:=by
      unfold n9
      have hpor':i4 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i5,i0,<- zw] using yo
      have hfr':(if e then n1 M z ws else m9 z ws)=AC:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ts yr
       . exact Uc yr
      have uc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qp p hp).2.1 (by rw[h0,Nat.and_zero])
      have yd:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Xa uc zg qe qz.1 qx (fun l hl=>(qz.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xj:beq (land zd gd) gd=AC:=beq_eq.mpr qv;simp only[hpor',yd,xj,ai,ae,↓reduceIte]
      have qn:lor (lor (lor (lor 0 (a6 d l0)) (a6 d l1)) (a6 d t)) (if d then xe else xr) =
        c7 d nw|||a6 d r:=by
       rw[zz,i0,bl];cases d<;>rfl
      have x4:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:E)=nw:=by
       have uf:gd>>>5=o5 f.length:=Ux f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,xs,xx,xe,xr,ud,za,zb,zc,znc,uf]
      have yz:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have xy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have xz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xw:lor (lor (lor (lor 0 (a6 d l0)) (a6 d l1)) (a6 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        c7 d nw|||a6 d r:=by
       cases e<;>simpa[xs,xx,xe,xr,i5,i0,u7] using qn
      rw[x4,yz,xw,zz,xz,xy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases qa:o<;>cases xu:zu<;>simp only[qa,xu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AC:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (c7 d nw|||a6 d r) z0=AC:=by simpa[beq_eq,n0] using yi
        have ue:(!(d&&beq ws.length (k+3))||(beq (lor (a6 d r) nw.s0) z0||beq (lor (a6 d r) nw.a0) z0))=AC:=by
         cases yj:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,u3⟩:=ag.mp yj;have hlen0':=beq_eq.mp u3;exact Vl hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ue,BP,↓reduceIte]
        exact qb nu_out g q AB (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd b.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c7 d nw|||a6 d r) (c7 d b)) z0=AC:=by
         rw[beq_eq,i0,<- yi,n0,n0];apply aw;intro i;simp only[au]
         cases (c7 d nw).testBit i<;>cases (a6 d r).testBit i<;>cases (c7 d b).testBit i<;>rfl
        have y2:(!(d&&beq (succ ws.length) (k+3))||A3 z0 (a6 d r) nw.s0 nw.a0 b.s0 b.a0)=AC:=by
         cases yj:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xh⟩:=ag.mp yj;have hlen1':=beq_eq.mp xh;exact Fw hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,y2,CD,BP,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub zd a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c7 d nw|||a6 d r) (c7 d a)) z0=AC:=by
         rw[beq_eq,i0,<- yi,n0,n0];apply aw;intro i;simp only[au]
         cases (c7 d nw).testBit i<;>cases (a6 d r).testBit i<;>cases (c7 d a).testBit i<;>rfl
        have y2:(!(d&&beq (succ ws.length) (k+3))||A3 z0 (a6 d r) nw.s0 nw.a0 a.s0 a.a0)=AC:=by
         cases yj:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xh⟩:=ag.mp yj;have hlen1':=beq_eq.mp xh;exact Fw hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,qg,zj,y2,CD,BP,↓reduceIte]
        exact qb nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub zd a.c) b.c) gd) gd=AC:=beq_eq.mpr zf;simp only[zo,qg,BP,↓reduceIte]
        exact qb nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xt:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ya:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Ue l0 [] 0 l1 t ⟨z,zi,m⟩;have uh:e6 (l0.reverse++[]) l1.reverse t=r:=by simp[e6,r]
       rw[uh]
       cases e
       . exact inl yx
       . exact inr yx
      rwa [<- qk] at ya
     exact ⟨⟨z,zi,m⟩,xt,zs',hle',hnc,u,hstep_inv',zh ▸ qh⟩
    have qw:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases x3 with h0 | hm | u2
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr u2))
    by_cases qm:(!nb||beq ws.length (k+4))=AC
    . have xd:a6 AB ws=z0:=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>exact Ah hp xb u1
         | true=>simp at hnb0
       . exact F4 hp xf xb u1 ua (beq_eq.mp x2)
      have zk:o2 (f0 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp qm with hnb0 | x2
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp x2
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb E.tt,<- bR xf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=cu wa.tt {wb.tt};simp at h2;omega
         have ub:(insert z g).card=zs'.length+1:=by
          rw[bv qt];omega
         exact Tv zl ub
      have qr:∀ (m:W E),(m.map E.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map E.tt).toFinset=insert z g->a6 AB m=z0:=fun m _ u zh =>
       Ah hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,qk | qk⟩:=Gz xo xn yw
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) qk hs hz qw zk qr;exact ⟨c,AB,by simp[qm,xd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) qk (by rw[hs,Finset.pair_comm]) (Gw M wa.tt wb.tt ▸ hz) (by tauto) zk qr;exact ⟨c,AB,by simp[qm,xd,hc,z0,gd],rest_ex⟩
    . have uj:nb=AC:=by
       cases nb with
       | false=>simp at qm
       | true=>rfl
      subst uj
      have xc:beq ws.length (k+4)=AB:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qm (by simp[hb])
      obtain ⟨l0,l1,t,qk | qk⟩:=Gz xo xn yw
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) qk hs hz qw zl (fun _ _ u zh=>H6 hp u (zh ▸ zx));exact ⟨c,AC,by simp[xc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) qk (by rw[hs,Finset.pair_comm]) (Gw M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>H6 hp u (zh ▸ zx));exact ⟨c,AC,by simp[xc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ui
    | true =>
     have zk:o2 (f0 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have qu:=o6 zk;have qt:z ∉ g:=fun hm=>qq (hs ▸ bw _ hm);have ql:=p3 qu;rw[bv qt] at ql;have xa:a_tt ∈ ws.map E.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,yk,rfl⟩:=az.mp xa;have z2:=bi.mp hz;have qy:z=M^^^a.tt:=bj.mp z2.1
     have yl:ws.length<=k+3:=by
      rw[<- cb E.tt,<- bR xf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have yr:u5 M z ws=AC :=
      Ge z2.2.1 z2.2.2 (fun hm=>qq (aF.mpr hm))
     have yn:E5 ls a.tt z=AC:=Yj ls a.tt z (by
      rcases x3 with h0 | hm | u2
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr u2))
     obtain ⟨l0,t,qk⟩:=BG yk;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[qk];exact BO
     have xp:((a::r).map E.tt).Nodup:=(ze.map E.tt).nodup_iff.mp xf;have qo:a.tt ∉ r.map E.tt:=(bf.mp xp).1;have qf:(r.map E.tt).Nodup:=(bf.mp xp).2;have ym:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=xb a yk;have qd:∀ w ∈ r,d9 M n f w:=fun w hw=>xb w (ze.mem_iff.mpr (by simp[hw]));let nw:E:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst qy;exact Zb (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qp p h).1) zg
     have zy:∀ v,v ∈ r.map E.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have xk:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
       ext x;simp[(ze.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- xk,<- hs]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have yq:v≠a.tt:=fun h=>qo (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 yq
        . exact ⟨hr,yq⟩
      . rintro ⟨hv,yq⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 yq
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have xg:=Tt (nw:=nw) (fun p h=>(qp p h).1) zg qy rfl hz ze qz qx o;have zm:=xg.1;have zn:=xg.2.1;have qc:z ∉ r.map E.tt:=fun hm=>qt (zy z |>.mp hm).1;have x1:z≠a.tt:=fun he=>qq (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map E.tt).Nodup:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . exact bf.mpr ⟨qc,qf⟩
      . exact bf.mpr ⟨by simp[nw,x1,qc],bf.mpr ⟨qo,qf⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact qd w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact qd w hw
     have zh:(m.map E.tt).toFinset=insert z g:=by
      cases qa:o<;>simp only[m,qa,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using qa
        ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using qa
        ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb E.tt,<- bR z1,zh,bv qt];omega
     have zf:zi&&&gd=gd:=H7 qp z1 u zm (zh ▸ qu) hle'
     have qv:(pz - a.c)&&&gd=gd:=by
      rw[v3 f.length (pz - a.c) zn];intro l hl;have xq:=(v3 f.length zi zm.1).mp zf l hl
      cases qa:o<;>simp only[zi,qa,↓reduceIte,ae] at xq
      . exact xq
      . have zt:=n8 zg
        have yc:=m3 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(xg.2.2 j hj).2];have:=qx j hj;have:=(zt.2 j hj).1;omega)
        rw[yc.2 l hl] at xq;omega
     have xi:a6 AB m=z0:=Ah hp u (zh ▸ qu)
     have zz:lor (lor 0 (a6 AB l0)) (a6 AB t)=a6 AB r:=by
      simp[r,B0]
     have uk:⟨z,zi,m⟩ ∈ I7 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (a6 AB l0)) r t:=by
      unfold I7;have hpor':E5 ls a.tt (xor M a.tt)=AC:=by simpa[u7,<- qy] using yn
      have hpz0':beq (land (sub pz a.c) gd) gd=AC:=beq_eq.mpr qv;have hfr':u5 M (xor M a.tt) ws=AC:=by simpa[u7,<- qy] using yr
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have x4:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
       simp[nw,qy]
      have qn:lor (lor (lor 0 (a6 AB l0)) (a6 AB t)) a.a0 =
        c7 AB nw|||a6 AB r:=by
       rw[zz,i0,bl];rfl
      rw[x4,qn,show xor M a.tt=z from qy.symm]
      cases qa:o<;>simp only[m,zi,qa,↓reduceIte,ae] at z1 u zh s zf xi ⊢
      . left;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr yl;have zj:beq (c7 AB nw|||a6 AB r) z0=AC:=by simpa[beq_eq,n0] using xi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have qg:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c7 AB nw|||a6 AB r) a.s0) z0=AC:=by
         rw[beq_eq,i0,<- xi,n0,n0];apply aw;intro i;simp only[au]
         change ((c7 AB nw).testBit i||(a6 AB r).testBit i||(c7 AB a).testBit i) =
             ((c7 AB nw).testBit i||((c7 AB a).testBit i||(a6 AB r).testBit i))
         cases (c7 AB nw).testBit i<;>cases (a6 AB r).testBit i<;>cases (c7 AB a).testBit i<;>rfl
        simp only[zo,qg,zj,BP,↓reduceIte,BW];rfl
     have yh:⟨z,zi,m⟩ ∈ w6 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ya:⟨z,zi,m⟩ ∈ w6 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Vq l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using uk
      rwa [<- qk] at ya
     have yg:beq ws.length (k+4)=AB:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AB,by simp[yg,yh,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Fu {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC /\
            M.testBit pq.2=AC/\target.testBit pq.2=AB)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   q8 avM_fn lanes k nb.toNat pz ws ->
   o2 (f0 M) (g3 M) target nb.toNat ls zs (ws.map E.tt).toFinset ->
   zs.length<=k ->
   k6 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=AC:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AJ (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=S4 e d
  cases nb<;>simp[k6,w9,Gs,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k6 w9;simp only[ae,↓reduceIte];exact Ai e (o6 d) f
   . unfold k6 w9;simp only[↓reduceIte];exact Ai e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k6 w9;simp only[ae,↓reduceIte];exact Fq e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold k6 w9;simp only[↓reduceIte];exact Fq e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p3 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=b7 pz l :=
     (v3 lanes.length pz j.1).mp (H7 t e m j (o6 d) f)
    apply Vt (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map E.tt=[target]
    . left;simp[Gs,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Xd hp t e m j d f hg;unfold n5;simp only[x6]
      by_cases r:(!nb||beq ws.length (k+4))=AC
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (a6 AB ws) (2^pairs.length - 1)=AC:=beq_eq.mpr s;simp only[u,↓reduceIte,AV,bs,bz];exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AV,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
def B3 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B3 tt rest
def B4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B4 tt rest
lemma Un (tt:ℕ) (d:W (ℕ×ℕ)) :
  N0 (B3 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[B3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B3;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p7];simp only[BC]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*B3 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i5] using he
    | succ l =>
     rw[p6]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*B3 tt e)/64 =
       B3 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma Uo (tt:ℕ) (d:W (ℕ×ℕ)) :
  N0 (B4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[B4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B4;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p7];simp only[BC]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*B4 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i5] using he
    | succ l =>
     rw[p6]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*B4 tt e)/64 =
       B4 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma M6 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=63) :
  f4 ws < 64^d.length /\
  ∀ l < d.length,b7 (f4 ws) l=i3 ws l/\i3 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f4,i3,U7],by simp[i3]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n8 k
  have j:=Ab d.length w.c (f4 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b7 (w.c+f4 e) l=b7 w.c l+i3 e l /\
   b7 w.c l+i3 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i7:ℕ:=36
def b4:ℕ:=68719476735
def h7:ℕ:=15737490517
lemma Ye:b4=2^i7 - 1:=by decide +kernel
lemma D8 (r:ℕ):b4.testBit r=decide (r < i7):=by
 rw[Ye,ax]
def Ha:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def aV (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def B8:W (W ac):=Ha.map aV
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Eb (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ k7 (f0 M) (g3 M) (h7&&&M) k 1 (Eb M)
def J2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:E):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r3 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B3 w.tt d)&&beq w.b (B4 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def K5 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=r3 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B3 w d
 let b:=B4 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v7:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v7 xs d else v7 xs (x::d)
lemma U6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (h:J2 M e d w=AC):d9 M e d w:=by
 unfold J2 at h;simp only[ah,cj,beq_eq,i5,i0,u7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Un w.tt d
 . rw[hb];exact Uo w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h9 (E:W (W ac)) (i:ℕ):ℕ:=y0 (E.map fun w=>w.getD i AB)
lemma Wk (E:W (W ac)) (i r:ℕ) :
  (E.map fun w=>w.getD i AB).getD r AB=(E.getD r []).getD i AB:=by
 simp only[cx,CA];cases E[r]?<;>simp
lemma w8 (E:W (W ac)) (i r:ℕ) :
  (h9 E i).testBit r=(E.getD r []).getD i AB:=by
 rw[h9,Az,Wk]
lemma Bj {E:W (W ac)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only[cx,cy h,Option.getD_some];exact cc h
lemma Bi {E:W (W ac)} {r:ℕ} (h:E.length<=r):E.getD r []=[]:=by
 simp[BJ h]
lemma Wm {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AB=w.getD i AB:=by
 simp only[step,cx];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma Wl {w:W ac} {g:Gate} :
  (step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by
 simp[step]
lemma Gp (E:W (W ac)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>step w g)).getD r []=if r < E.length then step (E.getD r []) g else []:=by
 simp only[cx,CA]
 by_cases h:r < E.length
 . simp[h]
 . simp[h]
lemma Bx {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):h9 (E.map (fun w=>step w g)) i=h9 E i:=by
 apply aw;intro r;rw[w8,w8,Gp]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];rw[Wm (by rw[hl _ (Bj h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Bi (cz h)]
lemma Xf {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L<=i):h9 E i=0:=by
 apply aw;intro r;rw[w8,cp]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Bj h)];exact hi)
 . rw[Bi (cz h)];rfl
lemma Yp {E:W (W ac)} (hN:E.length=i7) (i r:ℕ) (hr:i7<=r) :
  (h9 E i).testBit r=AB:=by
 rw[w8,Bi (by omega)];rfl
lemma Gy {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=AB):x&&&b4=x:=by
 apply aw;intro r;rw[ar,D8]
 by_cases h:r < i7<;>simp[h];exact hx r (cz h)
lemma Hc {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=AB):x|||b4=b4:=by
 apply aw;intro r;rw[au,D8]
 by_cases h:r < i7<;>simp[h];exact hx r (cz h)
def Ca (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B5 {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i AB)) /\
   (i7<=r->z.testBit r=AB)) :
  h9 (E.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w8,Gp]
 by_cases h:r < E.length
 . simp only[h,↓reduceIte];have:=Wl (w:=E.getD r []) (g:=g);rw[hl _ (Bj h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def He:GateOp->ac
 | GateOp.not=>AC
 | _=>AB
def x5 (gs:W Gate):ℕ:=(gs.filter fun g=>He g.op).length
lemma Tj (C:Circuit):x5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold x5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Xh {E:W (W ac)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=i7) (av:ad ℕ) (d:∀ i,k5 b4 av (h9 E i))
  (g:Gate) (hg:Ca g) :
  ∃ z,(k5 b4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f0 b4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 b4 a)) /\
   h9 (E.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Yp hN;have m:∀ r,i7<=r->b4.testBit r=AB:=fun r hr=>by rw[D8];simp;omega
 have hmk':∀ r,r < i7->b4.testBit r=AC:=fun r hr=>by rw[D8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨b4,inl (inr (inl rfl)),B5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),B5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b4,inl (inr (inl rfl)),B5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨h9 E i,inl (d i),B5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w8,GateOp.eval],hi i r⟩
  . refine ⟨h9 E i,inl (d i),B5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w8,GateOp.eval],hi i r⟩
  . refine ⟨b4^^^h9 E i,?_,B5 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b4^^^h9 E i=0
        . exact inl (inl f)
        . by_cases e:b4^^^h9 E i=b4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,h9 E i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨h9 E i&&&h9 E j,?_,B5 hl hN _ _ ?_⟩
    . by_cases f:h9 E i&&&h9 E j=0
      . exact inl (inl f)
      . by_cases e:h9 E i&&&h9 E j=b4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Gy (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Gy (hi i)];exact d i
            . by_cases he:h9 E i=h9 E j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w8,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨h9 E i|||h9 E j,?_,B5 hl hN _ _ ?_⟩
    . by_cases f:h9 E i|||h9 E j=0
      . exact inl (inl f)
      . by_cases e:h9 E i|||h9 E j=b4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BZ];exact d j
          . rw[hi1,bl,Hc (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,ct];exact d i
            . rw[hj1,Hc (hi i)] at e;exact absurd rfl e
            . by_cases he:h9 E i=h9 E j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w8,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨b4^^^h9 E i,?_,B5 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:b4^^^h9 E i=0
        . exact inl (inl f)
        . by_cases e:b4^^^h9 E i=b4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,h9 E i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w8,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def N4 (gs:W Gate) (E:W (W ac)):W (W ac):=gs.foldl (fun E g=>E.map (fun w=>step w g)) E
lemma Xw (gs:W Gate) :
  ∀ E,N4 gs E=E.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro E;simp[N4]
 | cons g gs ih=>intro E;show N4 gs (E.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma Xx (gs:W Gate) (hg:∀ g ∈ gs,Ca g)
  (m:h7≠0) (l:h7≠b4) :
  ∀ (L:ℕ) (E:W (W ac)) (av:ad ℕ),(∀ w ∈ E,w.length=L)->E.length=i7 ->
   (∀ i,k5 b4 av (h9 E i))->∀ o,h9 (N4 gs E) o=h7 ->
   k7 (f0 b4) (g3 b4) h7 gs.length (x5 gs) av:=by
 induction gs with
 | nil =>
  intro L E av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN d o ho;obtain ⟨z,hz,f⟩:=Xh hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(E.map (fun w=>step w g)).length=i7:=by simp[hN]
  have e:x5 gs<=x5 (g::gs):=by
   unfold x5;rw[BM];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k5 b4 av (h9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Bx hl g hi];exact d i
    exact inl (F5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k5 b4 (insert z av) (h9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     F5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k5 b4 (insert z av) (h9 (E.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    have hnc_succ:x5 (g::gs)=x5 gs+1:=by
     unfold x5;rw[BM,ite_eq_left (by simp[He,j])];simp
    have h:x5 (g::gs) - 1=x5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma aB:B8.length=i7:=by decide +kernel
lemma Hd:∀ w ∈ B8,w.length=12:=by decide +kernel
lemma L1:h7≠0/\h7≠b4/\h7&&&b4=h7:=by decide +kernel
lemma Yt:(AI 12).all (fun i =>
 let x:=h9 B8 i
 beq x 0||beq x b4||(a3.map (fun u=>land u b4)).contains x)=AC:=by decide +kernel
lemma Ys:y0 (Ha.map (fun p=>(15737490517:ℕ).testBit (6*p.1.val+p.2.val)))=h7:=by decide +kernel
def U3 (i j w:Nat):Nat:=R6 (CF 2 i) fun pi=>R6 (CF 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma vM (i j w:Nat):U3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold U3;rw[Cf,Cf,W0,W0];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Vb (i j w k:Nat) :
  (U3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[vM]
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
 | (i,j)::xs,w=>U3 i j (n3 xs w)
def As:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (As xs)
lemma K8 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (As xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Vb i j _ k).trans (ih _)
lemma Uz (xs:W (Nat×Nat)):Function.Injective (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(As xs).surjective k;simpa only[K8] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Uy (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[K8,ar]
lemma Vi (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[K8,au]
lemma Va (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[K8,ay]
lemma Up (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[K8]
lemma Tw (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (f0 m) (g3 m) g k nu s ->
  k7 (f0 (n3 xs m)) (g3 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:Function.Injective f:=Uz xs;have z0:f 0=0:=Up xs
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
      . exact bh.mpr (inl (Uy xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Vi xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AU f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Va xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l4 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (f0 M) (g3 M) (h7&&&M) k 1 (l4 M A)
def E3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E3 xs (am/2) else E3 xs (am/2)
def B (am:ℕ):W ℕ:=E3 a3 am
lemma Us {M k:ℕ} (h:d4 M k):V M a3 k:=h
lemma Fr {M k:ℕ} (h:V M a3 k):d4 M k:=h
lemma Xz {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l4 M A ⊆ l4 M A':=by
 intro x hx;simp only[l4,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Fb {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (I0 hb (Xz h))
lemma Uh {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC)
  (h':V M A' k):V M A k :=
 Fb (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma U2 (L:W ℕ):∀ (am a:ℕ),a ∈ E3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[E3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[E3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Tl (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k :=
 Fb (fun a ha=>U2 a3 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ o2 (f0 M) (g3 M) (h7&&&M) 1 0 zs S
lemma Z5 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Vf hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Vs (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AC)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l4,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def N7 (M:ℕ) (d:W ℕ) (l:W E):ac:=d.all (fun r=>(l.map E.tt).contains (land r M))
def k8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W E :=
 let e:=u6 M d (AI i7)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v7 raw []).map (K5 e f)
def B2 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W E)
  (A:W ℕ):ac :=
 let g:=u6 M d (AI i7)
 beq (land M b4) M &&
 beq d (land h7 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f7 e.length) &&
 beq j (k9 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h7 p.1) 0&&!beq (land h7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map E.tt).Nodup &&
 f.all (J2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map E.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u6 M d (AI i7)
 beq (land M b4) M &&
 beq d (land h7 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f7 e.length) &&
 beq i (k9 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h7 p.1) 0&&!beq (land h7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m8 (M d f g:ℕ):ac :=
 let e:=u6 M d (AI i7)
 beq (land M b4) M &&
 beq d (land h7 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b9 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f7 d.length) &&
 beq f (k9 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h7 p.1) 0&&!beq (land h7 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c4 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m8 M d e i=AC)
  (hl:b9 M g h K f=AC) :
  e8 M d e i g h K f=AC:=by
 unfold e8;unfold m8 at hb;unfold b9 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Vn (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W E)
  (A:W ℕ) :
  B2 M d g j h i K f e A =
   (e8 M d g j h i K f &&
   decide (e.map E.tt).Nodup &&
   e.all (J2 M (u6 M d (AI i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map E.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Gl:∀ (xs d:W ℕ) (y:ℕ),y ∈ v7 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v7]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AC
  . have hx:x ∈ d:=bu.mp hc;rw[v7,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v7,ite_eq_right hc,ih,aN,aN];tauto
lemma Vo:∀ (xs d:W ℕ),d.Nodup->(v7 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AC
  . rw[v7,ite_eq_left hc];exact ih d h
  . rw[v7,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma aU (d e:W (ℕ×ℕ)) (w:ℕ):(K5 d e w).tt=w:=rfl
lemma Xu (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (K5 d e)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,aU]
lemma Gt (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (k8 M d e A).map E.tt =
   v7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Xu _ _ _
lemma Xg {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AB) (h1:beq y M=AB) :
  J2 M d e (K5 d e y)=AC:=by
 unfold J2 K5;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Gq {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:E}
  (hw:w ∈ k8 M d e A) :
  ∃ x ∈ A,w=K5 (u6 M d (AI i7)) e (land x M) /\
   beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[k8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Gl _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ar {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:e8 M d f j g i K e=AC) :
  B2 M d f j g i K e (k8 M d e A) A=AC:=by
 rw[Vn,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Gt];exact Vo _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Gq hw;exact Xg (by rw[i5,i5,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k8 M d e A).map E.tt).contains (land x M))=AC
   rw[Gt]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Gl _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Gq hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Ya ha hl
lemma Tq {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (L8 hb d (le_refl 1))
lemma Ur {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AC) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Tb {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (I0 (L8 (Ex (o6 d)) f (le_refl 1)) hS)
lemma Gk {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W E}
  {A zu:W ℕ}
  (zr:B2 M d qg zv m o K e z A=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>N7 M zu l&&A0 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ o2 (f0 M) (g3 M) d 1 0 zs (l.map E.tt).toFinset) :
  U M A K zu:=by
 unfold B2 at zr
 simp only[ah,cj,beq_eq,ble_eq,i5,u7,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xa:d≠0:=fun he=>by simp[he] at qk
 have x4:d≠M:=fun he=>by simp[he] at qj
 let i:=u6 M d (AI i7)
 have v:∀ pq ∈ i,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Au M d (AI i7)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=h7&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map E.tt).Nodup:=by
  have ql:(l.map E.tt).Sublist (z.map E.tt):=List.Sublist.map E.tt List.filter_sublist;exact zk.sublist ql
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  U6 (zj w (ca.mp hw).1)
 have zq:(l.map E.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[l4,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':o2 (f0 M) (g3 M) d 1 0 zs (l.map E.tt).toFinset:=zq ▸ qe;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p3 htr';rw[bR za,cb] at this;omega
 have qp:=S6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=M6 j (by omega)
 have zb:=m3 e.length (k9 K e) (f4 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q8 (fun M'=>l4 M' A) e K 1 (o - f4 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have xi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l4 (e.getD g (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bn,bo M _,xi.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - f4 l)&&&m=m:=by
  rw[qa];exact H7 (avM_fn:=fun M'=>l4 M' A) z1 za j zz htr' t
 have xh:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=H6 v j htr';rw[hl,x0] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i7,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply xa;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=AC
        . exact dg.mpr (zc b hb' z0)
        . have qn:M.testBit b=AB:=dg.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have qw:∃ b < i7,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply x4;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=AC
        . have x3:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[x3,z0]
        . have qn:M.testBit b=AB:=dg.mpr z0;rw[k,ar,qn,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,qm,xf,xe⟩:=qv;obtain ⟨q,xd,xc,xb⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,Am,M5,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qm,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xg:A0 zv m o K l=AC:=by
  unfold A0;simp only[xh,aj,ak,ah,ble_eq,beq_eq,i5];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:beq l.length (K+1)
    . simp only[aj];exact H6 v j htr'
    . simp only[ai];exact F4 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact Ad v za j htr' t h
    . rfl
 have zw:N7 M zu l=AC:=by
  simp only[N7,bt,i5,bu];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact aF.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>N7 M zu l&&A0 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,xg]⟩
 exact qd l zp zs t hpor'
lemma Ty {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W E}
  {A:W ℕ}
  (zt:B2 M d ze zn o j K e f A=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:A0 zn o j K f=AC ->
   !k6 M d ze zn o K AC 0 (sub j (f4 f)) f=AC) :
  U M A K A:=by
 unfold B2 at zt
 simp only[ah,cj,beq_eq,ble_eq,i5,u7,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,qd⟩,qc⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have qo:d≠0:=fun he=>by simp[he] at qd
 have qn:d≠M:=fun he=>by simp[he] at qc
 let s:=u6 M d (AI i7)
 have r:∀ pq ∈ s,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Au M d (AI i7)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,qm⟩,ql⟩,qe⟩,_⟩:=zl p hp
  have zb:d&&&p.1=h7&&&p.1:=by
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
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>U6 (zm w hw)
 have qg:(f.map E.tt).toFinset=S:=by
  rw[<- qh];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qk;have zo:=zz qk;simp only[l4,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,qv,qu⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qb,zp⟩:=az.mp y;exact ⟨w,⟨qb,zp.symm ▸ qk⟩,zp⟩
 have hpor':o2 (f0 M) (g3 M) d 1 0 zs (f.map E.tt).toFinset:=qg ▸ qa;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p3 htr';rw[bR g,cb] at this;omega
 have qj:=S6 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=M6 m (by omega)
 have zc:=m3 e.length (k9 K e) (f4 f) qj.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have:=z0 _ y;rw[qj.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q8 (fun M'=>l4 M' A) e K 1 (j - f4 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have xc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,qj.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l4 (e.getD k (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have qw:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,xc.1]
  rw[qw]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have qi:(j - f4 f)&&&o=o:=by
  rw[zj];exact H7 (avM_fn:=fun M'=>l4 M' A) v g m zi htr' z
 have xb:f.isEmpty=AB:=by
  cases hl:f
  . exfalso;have h1:=H6 r m htr';rw[hl,x0] at h1
    have zw:0 < s.length:=by
     have qr:∃ b < i7,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply qo;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases za:M.testBit b=AC
        . exact dg.mpr (zd b hb' za)
        . have qf:M.testBit b=AB:=dg.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have qs:∃ b < i7,M.testBit b=AC/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply qn;apply aw;intro b
      by_cases hb':b < i7
      . by_cases za:M.testBit b=AC
        . have qy:d.testBit b=AC:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[qy,za]
        . have qf:M.testBit b=AB:=dg.mpr za;rw[t,ar,qf,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,qe,x4,x3⟩:=qr;obtain ⟨q,x2,x1,qz⟩:=qs
     have y:(p,q) ∈ s:=by
      simp only[s,Am,M5,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨qe,x4,x3⟩,q,⟨x2,x1,qz⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have xa:A0 zn o j K f=AC:=by
  unfold A0;simp only[xb,aj,ak,ah,ble_eq,beq_eq,i5];refine ⟨⟨⟨zu,qi⟩,?_⟩,?_⟩
  . rw[zr]
    cases qt:beq f.length (K+1)
    . simp only[aj];exact H6 r m htr'
    . simp only[ai];exact F4 r g m htr' z (beq_eq.mp qt)
  . split_ifs with h
    . rw[zr];exact Ad r g m htr' z h
    . rfl
 have h1:=Fu (avM_fn:=fun M'=>l4 M' A) qo qn r v K AC 0
  (j - f4 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv xa;change !k6 M d ze zn o K AC 0 (j - f4 f) f=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma D3 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e8 M d f j g h K e=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f4 (k8 M d e A)),k8 M d e A⟩]:W g0).all
   (fun s=>!k6 M d f j g K AC s.ls s.pz s.ws)=AC) :
  U M A K A :=
 Ty (Ar k) hL (fun _=>by simpa using i)
lemma Ub {K m:ℕ}
  (d:a3.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=AC)
  (h:U b4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ o2 (f0 b4) (g3 b4) h7 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=bt.mp d x (U2 a3 m x hx);simpa[ah,i5,and_assoc] using hp
 have ht:h7&&&b4=h7:=L1.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a9 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC) (h':V M A' k):V M A k:=Uh h h'
lemma d6 (am:ℕ) {M k:ℕ} (h:d4 M k):V M (B am) k:=Tl am h
lemma Su {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Tq d h
lemma b8 {M k:ℕ} (h:d4 M k):V M a3 k:=h
lemma d8 {M k:ℕ} (h:V M a3 k):d4 M k:=h
lemma d0 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AC) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Vs w hA h1 h2
lemma c9 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AC) (h:U M A K req'):U M A K d:=Ur e h
lemma E7 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Tb d h
lemma m2 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=Z5 h
lemma O {a b:ac} (h:(a&&b)=AC):a=AC:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=AC):b=AC:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def V9 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Eu {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ V9 M A<->x ∈ l4 M A:=by
 simp only[V9,l4,ca,az,bi,aF,
  ah,cj,i5]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,dg.mpr (fun h=>h0 (beq_eq.mp h)),dg.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land h7 M)) (land h7 M')&&(V9 M A).all (fun x=>(V9 M' A').contains (n3 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AC)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i5,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Tw xs M (h7&&&M) k 1 (l4 M A) hb;rw[hM,hT] at hb';apply h;apply I0 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Eu.mp (e x (Eu.mpr hx))
lemma Aq:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(E3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold E3
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (U2 xs (m/2) x e),Aq xs (m/2) d.2⟩
  . exact Aq xs (m/2) d.2
def f9 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub b4) M_sub&&!beq (land h7 M_sub) 0&&!beq (land h7 M_sub) M_sub&&ble K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma g4 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=AC)
  (z1:a3.Nodup)
  (d:f9 M_sub K_sub K (B m)=AC)
  (hL:V M_sub (B m) K_sub) :
  U b4 (B m) K (B m):=by
 unfold f9 at d;simp only[ah,cj,beq_eq,ble_eq,i5] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:h7&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:h7&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:h7&&&b4=h7:=L1.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=bt.mp p x (U2 a3 m x hx);simpa[ah,i5,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l4,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k5 M_sub (l4 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ev j z0 z zs 1 (B m).toFinset (l4 M_sub (B m)) y g;have q:(B m).Nodup:=Aq a3 m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (L8 z2 e (le_refl 1))
def I4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W E->W ℕ->ℕ->ℕ->ℕ->W E->W g0
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g0) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g0) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j4 e l) (beq len K))
       (beq (a6 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g0) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g0)
       (AA (motive:=fun _=>W g0) []
        (I4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g0) []
       (R6 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g0) []
         (R6 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g0) []
           (I4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W E):W g0:=I4 h e K g M d (J3 AC d) 0 f 0 []
lemma Xe (l1 l2:W E):f4 (l1++l2)=f4 l1+f4 l2:=by
 induction l1 with
 | nil=>simp[f4]
 | cons w ws ih=>change w.c+f4 (ws++l2)=(w.c+f4 ws)+f4 l2;omega
lemma Z7 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W E} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (a6 d ws).testBit r=AB:=by
 rw[l8];simp only[AX];intro w hw;have h1:=Gv (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AC);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AC);rw[h1];decide
lemma Fa {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W E} (g:∀ w ∈ ws,d9 M d f w) (h:a6 AB ws=2^d.length - 1) :
  a6 AC ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l8,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l8,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Z7 g r i,ax];simp[hr]
lemma Es {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W E} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:a6 AC (l1++l2)=2^d.length - 1) :
  lor (a6 AC l1) (a6 AC ws)=2^d.length - 1:=by
 apply aw;intro r;change ((a6 AC l1)|||(a6 AC ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,B0,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l8,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a6 AC ws).testBit r=AC:=by
      rw[l8,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,CD]
 . have j:d.length<=r:=by omega
   rw[Z7 h r j,Z7 g r j,ax];simp[hr]
lemma Ul {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W E} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k9 K d - f4 (p++q))&&&f7 d.length=f7 d.length) :
  (k9 K d - f4 p)&&&f7 d.length=f7 d.length:=by
 have u:=S6 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=M6 n (by omega);have j:=M6 m (by simp at t;omega)
 have i:=m3 d.length (k9 K d) (f4 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m3 d.length (k9 K d) (f4 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v3 d.length _ i.1] at hg;rw[v3 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i3 p f<=i3 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i3]
  | cons w ws ih=>simp only[ci,i3];exact Nat.add_le_add_left ih _
 omega
lemma Et {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W E),
   l2.Sublist ws ->
   ((d.reverse++ws).map E.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   N7 M zb (d.reverse++l2)=AC ->
   A0 (2^e.length - 1) (f7 lanes.length) (k9 K lanes) K (d.reverse++l2)=AC ->
   (⟨0,k9 K lanes - f4 (d.reverse++l2),d.reverse++l2⟩:g0) ∈
    I4 (2^e.length - 1) (f7 lanes.length) K zb M ws (J3 AC ws)
     d.length (k9 K lanes - f4 d.reverse) (a6 AC d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[AN] at o q ⊢;unfold A0 at q;simp only[ah,cj,ble_eq,beq_eq,i5] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AC:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:a6 AC d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fa o hnc
  unfold I4
  have zi:(!d.isEmpty&&beq (a6 AC d.reverse) (2^e.length - 1))=AC:=by
   simp[z2,zq]
  have zh:AA
    (AA AC (j4 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (a6 AB d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AC:=by
   cases h1:d.length.beq (K+1)
   . simp only[i1]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k9 K lanes - f4 d.reverse,d.reverse⟩:g0) ∈
   AA (motive:=fun _=>W g0) [] [⟨0,k9 K lanes - f4 d.reverse,d.reverse⟩]
    (AA
     (AA AC (j4 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (a6 AB d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (BK _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (BK _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BK _ (t.subset hl))
  have i:=q;unfold A0 at i;simp only[ah,cj,ble_eq,beq_eq,i5] at i
  have l:a6 AC (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fa zm hnc
  rw[Xc AC (w::ws)];unfold I4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[BF,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[BF,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map E.tt hsub').subset za)
   have k:lor (a6 AC d.reverse) (a6 AC ws)=2^e.length - 1 :=
    Es hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map E.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map E.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e lanes x:=fun x hx=>by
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
   have zd:f4 (w::d).reverse=f4 d.reverse+w.c:=by
    rw[be,Xe];change f4 d.reverse+(w.c+0)=_;omega
   have zf:sub (k9 K lanes - f4 d.reverse) w.c =
     k9 K lanes - f4 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,BW] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k9 K lanes - f4 (w::d).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Ul zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (a6 AC d.reverse) w.s1=a6 AC (w::d).reverse:=by
    rw[be,B0];change (a6 AC d.reverse)|||w.s1=(a6 AC d.reverse)|||(w.s1|||0);simp
   have k:lor (a6 AC (w::d).reverse) (a6 AC ws)=2^e.length - 1:=by
    apply Es hsub' m j;rw[n];exact l
   simp only[s,i1,↓reduceIte,Cf,zf,i5,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map E.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Vj {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W E}
  {A zr:W ℕ}
  (zc:B2 M e z1 zf k g K d m A=AC)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(u4 zf k g K zr M m).all
   (fun s=>!k6 M e z1 zf k K AC s.ls s.pz s.ws)=AC) :
  U M A K zr:=by
 have zz:=zc;unfold B2 at zc
 simp only[ah,cj,beq_eq,ble_eq,i5,u7,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,qd⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have qg:e≠0:=fun he=>by simp[he] at zx
 have qf:e≠M:=fun he=>by simp[he] at zw
 let z0:=u6 M e (AI i7)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
   M.testBit pq.2=AC/\e.testBit pq.2=AB:=Au M e (AI i7)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (f0 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,qc⟩,qb⟩,qh⟩,_⟩:=v p hp
  have q:e&&&p.1=h7&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,qh,?_⟩
  . rw[q];intro he;simp[he] at qc
  . rw[q];intro he;simp[he] at qb
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>U6 (zd w hw);apply Gk zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f4 l,l⟩:g0) ∈ u4 zf k g K zr M m:=by
  unfold u4;rw[zi,r,t]
  have h1:=Et qd i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f4,a6] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map E.tt).Nodup:=n.sublist (j.map E.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p3 htr';rw[bR zj,cb] at this;omega
 have qa:=S6 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=M6 zg (by omega)
 have y:=m3 d.length (k9 K d) (f4 l) qa.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have:=i _ zb;rw[qa.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q8 (fun M'=>l4 M' A) d K 1 (g - f4 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have qi:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,qa.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l4 (d.getD h (0,0)).1 A,by omega,df _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have qe:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,qi.1]
  rw[qe]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Fu (avM_fn:=fun M'=>l4 M' A) qg qf zn o K AC 0
  (g - f4 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f4 l,l⟩ ze;change !k6 M e z1 zf k K AC 0 (g - f4 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma c5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:e8 M d g j f h K e=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u4 j f h K k M (k8 M d e A)).all
   (fun s=>!k6 M d g j f K AC s.ls s.pz s.ws)=AC) :
  U M A K k :=
 Vj (Ar l) hL i
lemma g6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:e8 M d g j f h K e=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(u4 j f h K [] M (k8 M d e A)).all
   (fun s=>!k6 M d g j f K AC s.ls s.pz s.ws)=AC) :
  V M A K :=
 Z5 (c5 k hL i)
lemma A9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:e8 M d g j f h K e=AC)
  (hL:∀ p ∈ e,d4 p.1 (p.2 - 1))
  (i:(u4 j f h K [] M (k8 M d e a3)).all
   (fun s=>!k6 M d g j f K AC s.ls s.pz s.ws)=AC) :
  d4 M K :=
 Fr (g6 k (fun p hp=>Us (hL p hp)) i)
lemma Tk {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W E}
  (hI:g=k8 M d e A)
  (l:e8 M d f k h i K e=AC)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f4 g),g⟩]:W g0).all
   (fun s=>!k6 M d f k h K AC s.ls s.pz s.ws)=AC) :
  U M A K A:=by
 subst hI;exact D3 l hL j
abbrev x7 (cell target ngoal m60 guard k:ℕ) (s:g0):ac :=
 !k6 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev V8 (cell target ngoal m60 guard k:ℕ) (q:ac×g0):ac :=
 !k6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev b3 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (u4 M60 GD BI K req M (k8 M T L A)).all (x7 M T NG M60 GD K)
lemma Wq {K u t:ℕ} {masks:W ℕ}
  (z1:e8 b4 h7 t u 0 0 K []=AC)
  (v:a3.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=AC)
  (z0:(u4 u 0 0 K [] b4 (k8 b4 h7 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map E.tt==B m))=AC)
  (every:∀ m ∈ masks,U b4 (B m) K (B m)) :
  d4 b4 K:=by
 have d:=Ar (A:=a3) z1;have z:=d;unfold B2 at d
 simp only[ah,cj,beq_eq,ble_eq,i5,u7,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u6 b4 h7 (AI i7)
 have k:∀ w ∈ k8 b4 h7 [] a3,d9 b4 r [] w :=
  fun w hw=>U6 (g w hw)
 apply Fr;apply Z5;apply Gk z a8;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (k8 b4 h7 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f4 l,l⟩:g0) ∈
   u4 u 0 0 K [] b4 (k8 b4 h7 [] a3):=by
  unfold u4
  have h1:=Et (lanes:=[]) z2 (fun _ h=>by cases h)
   (k8 b4 h7 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f7,k9] using y)
  rw[q];simpa[f4,a6,f7,k9] using h1
 have h:=bt.mp z0 ⟨0,0 - f4 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Ub v (every m hm) zs hz hp
abbrev dh:=[(39728601445,9)]
abbrev di:=[(7635468295,9)]
abbrev dj:=[(56908533813,9)]
abbrev dk:=[(56706993460,9)]
abbrev dl:=[(22554169344,8)]
abbrev dm:=B 3967
abbrev dn:=B 4094
abbrev dp:=B 4087
abbrev dq:=B 3839
abbrev dr:=B 4031
abbrev ds:=B 4091
abbrev dt:=B 3959
abbrev du:=B 3583
abbrev dv:=B 3067
abbrev dw:=B 3071
abbrev dx:=B 4063
abbrev dy:=B 3966
abbrev dz:=B 3838
abbrev ea:=B 2047
abbrev eb:=B 4027
abbrev ec:=B 4079
abbrev ed:=B 3831
abbrev ee:=B 4093
abbrev ef:=B 4030
abbrev eg:=B 3551
abbrev eh:=B 3951
abbrev ei:=B 3807
abbrev ej:=B 3055
abbrev ek:=B 3965
abbrev el:=B 3999
abbrev em:=B 2046
abbrev en:=B 3935
abbrev eo:=B 4023
abbrev ep:=B 3835
abbrev er:=B 4029
abbrev es:=B 3582
abbrev et:=B 3063
abbrev eu:=B 2039
abbrev ev:=B 3823
abbrev ew:=B 3575
abbrev ex:=B 3070
abbrev ey:=B 4015
abbrev ez:=B 3837
abbrev fa:=B 3579
abbrev fb:=B 3069
abbrev fc:=B 3039
abbrev fd:=B 2043
abbrev fe:=B 3581
abbrev ff:=B 3453
abbrev fg:=B 3454
abbrev fh:=B 3451
abbrev fj:=B 3447
abbrev fk:=B 3439
abbrev fl:=B 3423
abbrev fm:=B 3455
abbrev fo:=1090785345
abbrev fp:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fq:=4363141380
abbrev fr:=67645734912
abbrev fs:=34905131040
abbrev ft:=1056964608
abbrev fu:=2181570690
abbrev fv:=17452565520
abbrev fw:=0xffffffffffffffffffffffff
abbrev fx:=0x7fffffffffffffff
abbrev fy:=0x20820820820820820820820820820820820820
abbrev fz:=57797729653
abbrev ga:=58888031670
abbrev gb:=25088061463
abbrev gc:=24702185495
abbrev gf:=0xfffffffffffffffffffffffff
abbrev gg:=16515072
abbrev gh:=0x7ffffffffffffffffffffffff
abbrev gi:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gj:=0x820820820820820820
abbrev gk:=258048
abbrev gl:=42540625959
abbrev gm:=0xfffffffffffffff
abbrev gn:=0x20820820
abbrev gp:=59993190455
abbrev gq:=41886314535
abbrev gr:=25088061440
abbrev gu:=42540466215
abbrev gv:=15737490517
abbrev gw:=0xffffffffffffffff
abbrev gx:=56908537205
abbrev gy:=56922427445
abbrev gz:=25087968727
abbrev ia:=42540466176
abbrev ib:=41876093415
abbrev ic:=25088062935
abbrev ie:=664694823
abbrev ig:=52981986218
abbrev ii:=0x820820820
abbrev ij:=392000983
abbrev ik:=0xfffffffffffffffffffffffffffffffffff
abbrev il:=0x820820
abbrev im:=52965691680
abbrev io:=7635468288
abbrev ip:=0x5d35941411022c72888cd88e7d181078c84f75971a
abbrev iq:=24702092759
abbrev ir:=53687094450
abbrev it:=0x7ffffffff
abbrev iu:=4832037973
abbrev iv:=664537575
abbrev iw:=7518027783
abbrev ix:=54774414579
abbrev iy:=41439725990
abbrev iz:=20406075411
abbrev ja:=18611728386
abbrev jb:=0xfffffffff
abbrev jc:=587345955
abbrev jd:=56706993460
abbrev je:=39728601445
abbrev jf:=6476333077
abbrev jg:=37590282240
abbrev jh:=153957
abbrev ji:=3222024192
abbrev jj:=119275527
abbrev jk:=53687296050
abbrev jl:=39728599077
abbrev jm:=23991508992
abbrev jn:=22554084672
abbrev jo:=20406153235
abbrev jp:=0x820820820820
abbrev jq:=889412981
abbrev jr:=855846963
abbrev js:=0x20820
abbrev jt:=57982062006
abbrev ju:=55834787892
abbrev jv:=55630052544
abbrev jw:=54774205683
abbrev jx:=41876090919
abbrev jy:=9850917
abbrev jz:=906190902
abbrev kc:=117440967
abbrev kd:=49073359725
abbrev ke:=42530402343
abbrev kf:=40358903845
abbrev kg:=25082032151
abbrev kh:=23991509014
abbrev kk:=14180155405
abbrev kl:=7635468295
abbrev km:=7633633287
abbrev kn:=5370019845
abbrev ko:=637536678
abbrev kp:=0x7fffffffffffff
abbrev kq:=54774411315
abbrev kr:=42540625920
abbrev ks:=42530245095
abbrev kt:=35527356450
abbrev ku:=30541873180
abbrev kv:=620759397
abbrev kx:=323825683
abbrev ky:=323825664
abbrev kz:=0xfffff
abbrev la:=0x7d37d40571d63526558c18c22c444074388788840670978d78e60f85f66076372261e6e16da
abbrev lc:=7633633735
abbrev ld:=7013335061
abbrev lf:=7013269509
abbrev lg:=65446874940
abbrev lh:=65431146300
abbrev li:=61218459705
abbrev lj:=59056025655
abbrev lk:=57811619840
abbrev ll:=54525955200
abbrev lm:=52979855394
abbrev ln:=41886157287
abbrev lp:=39738298405
abbrev lq:=38177484800
abbrev lr:=23991418902
abbrev lu:=22554169365
abbrev lv:=0x1cd29024f2d118c20e
abbrev lw:=369188886
abbrev lx:=0xffffffffffffff
abbrev ly:=0x5d44963414423853044003c334738844b40a3063c97cd8ce81179088c84f75a61c
abbrev lz:=0x2436e12c27608da14844e5d41418df7592c744d5d32847222c075e8d814644c5d2
abbrev ma:=637689894
abbrev mb:=58888249398
abbrev md:=41875933671
abbrev me:=40349206885
abbrev mf:=38177487040
abbrev mg:=37581109440
abbrev mh:=35443470370
abbrev mi:=323747859
abbrev mj:=318844947
abbrev ml:=25087967255
abbrev mm:=18259406850
abbrev mo:=0x51359459708110210520728828b80d88e7d18d078c84f89f8e069971a71d
abbrev mq:=0x3533944573164123d500418a7a261c
abbrev mr:=0x18a00461c4903167a24cd5d154f50e
abbrev ms:=0x1411021432c72882c978c8cd88e7cf8108515d35945d575971a75b85f8e1
abbrev mt:=7518056455
abbrev mu:=6543114246
abbrev mv:=6442844165
abbrev mw:=6442778645
abbrev mx:=369100182
abbrev my:=318846144
abbrev mz:=0xffffffff
abbrev nd:=0x20820820820
abbrev nf:=65431388220
abbrev ng:=58888031616
abbrev nh:=58888028214
abbrev ni:=57797729600
abbrev nj:=56707203124
abbrev nl:=55616683200
abbrev nm:=54526156800
abbrev nn:=51875152290
abbrev np:=40358903808
abbrev nq:=38177341440
abbrev nr:=37590141120
abbrev ns:=31138633565
abbrev nt:=23991420310
abbrev nv:=22548665664
abbrev nx:=20406076608
abbrev ny:=18611728384
abbrev nz:=18611700098
abbrev oa:=937390135
abbrev ob:=835129393
abbrev oc:=7012879380
abbrev od:=6476333056
abbrev oe:=6476268629
abbrev og:=3272343552
abbrev oh:=58902187446
abbrev oi:=57797726261
abbrev oj:=56908533813
abbrev ol:=55630049331
abbrev oo:=53435633713
abbrev oq:=52627001376
abbrev os:=52613370144
abbrev ot:=44722031168
abbrev ou:=42530404839
abbrev ov:=40802344998
abbrev ow:=37581109475
abbrev ox:=35433509282
abbrev oy:=22554084693
abbrev oz:=21474918420
abbrev pa:=20406154432
abbrev pb:=20401173696
abbrev pc:=20401172499
abbrev pd:=18611728770
abbrev pe:=0x820820820820820
abbrev pf:=0x6540571d63527d57422c44408c370840688960e78f6e0
abbrev pg:=0x1538d42d67524557c21c464034388870640984e6cc69e
abbrev ph:=905973174
abbrev pk:=630456357
abbrev pl:=596520960
abbrev pm:=587204835
abbrev pn:=570818565
abbrev po:=51130368
abbrev pp:=0x5d41c12c22052841802437cd8ce81189078c84f75a
abbrev pt:=7516221895
abbrev pu:=7516193223
abbrev pv:=6476334165
abbrev pw:=6442584133
abbrev px:=4295426069
abbrev py:=4295167061
abbrev qa:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev qb:=0x28a28a28a238a38e49259659a69a69a69a69a6
abbrev qc:=0x1041041041041001000040000041000041041
abbrev qd:=0x1041000040000000001001000000000041000
abbrev qe:=0x1040000040001001040041001001040041041
abbrev qf:=0x1001041000000001040000041001001000041
abbrev qg:=0x1000041000000040001040000041001000000
abbrev qh:=0x1000000000000001000000001000040040040
abbrev qi:=93876258
abbrev qj:=54761041971
abbrev qk:=53687094400
abbrev ql:=37590138880
abbrev qm:=35527327778
abbrev qn:=35442266112
abbrev qo:=31625170973
abbrev qp:=22554170688
abbrev qq:=20406153216
abbrev qr:=18259378562
abbrev qs:=13555993620
abbrev qt:=0x64d68e75171060c6cf65f6a076372261e6e1
abbrev qu:=8788032
abbrev qv:=839065650
abbrev qw:=822284337
abbrev qx:=570689605
abbrev qy:=391999511
abbrev qz:=385971671
abbrev ra:=358117762
abbrev rb:=323826880
abbrev rc:=323749056
abbrev rd:=117440960
abbrev re:=0x41040000000000040000040001001001001
abbrev rf:=0x41000041000040041001041040041001040
abbrev rg:=0x40041000001000000000001040000000001
abbrev rh:=0xc12473cd5536d985f
abbrev ri:=0x1041040000000000040000000041000000
abbrev rj:=7633633728
abbrev rk:=7013138437
abbrev rl:=6442714197
abbrev rm:=213044
abbrev rn:=0x1040040000000001040000000000000
abbrev ro:=93847970
abbrev rp:=33883221
abbrev rq:=0x39435361c31600449018a7a23d5457
abbrev rr:=0x20e1cd61c49600419030a7a224f2d1
abbrev rt:=654473703
abbrev ru:=391906775
abbrev rv:=369100160
abbrev rx:=323747840
abbrev ry:=162279
abbrev rz:=133189
abbrev sc:=102236166
abbrev sd:=0x1000040001000040040040040000
abbrev se:=59070447095
abbrev sf:=55834578228
abbrev sg:=55630049280
abbrev sh:=55629840435
abbrev si:=54525955250
abbrev sj:=54525952050
abbrev sk:=53687091250
abbrev sn:=52911681664
abbrev so:=52626469026
abbrev sp:=52613378082
abbrev sq:=51890881320
abbrev sr:=47994374956
abbrev ss:=47994374912
abbrev su:=47994372140
abbrev sv:=41886154791
abbrev sw:=40802191782
abbrev sx:=39738149184
abbrev sy:=38168166435
abbrev s4:=37077786624
abbrev s5:=37077649536
abbrev s6:=35527327744
abbrev s7:=35443442082
abbrev s8:=31146116957
abbrev s9:=31138631709
abbrev ta:=30541874944
abbrev tb:=30534647808
abbrev tc:=25082033600
abbrev td:=24696156183
abbrev te:=23622321558
abbrev tf:=22554169344
abbrev tg:=22548665685
abbrev th:=20406075392
abbrev ti:=18258874368
abbrev tj:=0x9618628a2
abbrev tk:=0x279e79e78a18a39248e4965963
abbrev tm:=0x20820820820820820820820820
abbrev tn:=7013138432
abbrev tp:=6442715205
abbrev tq:=6442647573
abbrev tr:=5368709445
abbrev ts:=50344128
abbrev tu:=4295294997
abbrev tv:=2718370880
abbrev tw:=2147945553
abbrev tx:=10383399
abbrev ty:=0x238a28a2
abbrev tz:=0x218a28a2
abbrev ua:=971476992
abbrev ub:=889195893
abbrev uc:=869216307
abbrev ud:=855850227
abbrev ue:=839065600
abbrev uf:=698781696
abbrev ug:=654313959
abbrev uh:=647498150
abbrev ui:=596379840
abbrev uj:=587348195
abbrev uk:=537070677
abbrev ul:=469763868
abbrev um:=369188864
abbrev uo:=352342304
abbrev uq:=0x8a18a38e59679e79e19a3
abbrev ur:=0x820820820820820820820
abbrev ut:=5059776
abbrev uu:=(gc,10)
abbrev uv:=(kn,5)
abbrev uw:=(jj,6)
abbrev ux:=(jy,6)
abbrev uy:=(jl,6)
lemma g1:a3.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=AC:=by decide +kernel
lemma g7:a3.Nodup:=by decide +kernel
abbrev Sv:List (ℕ×ℕ):=[]
abbrev Sw:List (ℕ×ℕ):=[]
abbrev Rj:=[(sf,6),(te,6),(ir,6),(sw,6)]
abbrev Rk:List (ℕ×ℕ):=[]
abbrev Rl:=[(um,5)]
abbrev Rm:List (ℕ×ℕ):=[]
abbrev Rn:List (ℕ×ℕ):=[]
abbrev Ro:=[(2405,5)]
abbrev Rp:=[(um,5)]
abbrev Rx:List (ℕ×ℕ):=[]
abbrev Rq:=[(ng,8),(nt,8),(ir,8),(iy,9),(nh,9),(qk,5)]
abbrev Rr:=[(si,8),(nh,8),(mx,8),(iy,9),(ng,9),(s5,5)]
abbrev Rs:=[(rd,5)]
abbrev Rt:List (ℕ×ℕ):=[]
abbrev Ru:=[(200753,5),(jc,6)]
abbrev Rv:=[(ph,8),(ir,7),(lr,8),(iy,9),(jt,9)]
abbrev Rw:=[(jt,8),(nt,8),(ph,9),(ll,8),(iy,9),(qk,5)]
abbrev Ry:=[(ko,6),(iy,8),(rv,5),(mu,5),(s5,5),(sk,5),(23622320150,5),(838864000,5),(lr,7),(mx,7),(ir,7),(ll,7)]
abbrev Ho:=[(20401172480,5)]
abbrev Hp:=dj
abbrev Hq:=[(oz,5),uv]
abbrev Hr:=[(lu,9)]
abbrev Hs:=[(ql,5),(ji,5)]
abbrev Ht:=dl
abbrev Nn:=dl
abbrev No:=[ux,uy,uv,(oz,5),(ju,7)]
abbrev Hu:=[(pu,6)]
abbrev Hv:=[uv,(oz,5),(mt,7),(23628177430,7)]
abbrev Hw:=[(pc,7),(iz,7)]
abbrev Hx:=[(iz,7)]
abbrev Hy:List (ℕ×ℕ):=[]
abbrev Hz:=[(iz,6),(mt,7),(5058579,5)]
abbrev Ia:=[(ko,7)]
abbrev Ib:=[(tx,8),uy]
abbrev Ic:List (ℕ×ℕ):=[]
abbrev Id:=[(iw,6),ux,(jx,8)]
abbrev Ie:=[(ql,5),(ov,6),(mt,7)]
abbrev If:=[(mt,7)]
abbrev Ig:=[(jl,7)]
abbrev Ih:=[(iw,7)]
abbrev Ii:=[(iw,6),(ov,6),ux,uy,(mt,7)]
abbrev Ij:=[(qn,5),(ji,5),(po,5),(pl,7),(nq,7)]
abbrev Ik:=[(ma,7),(38168309795,9),uy,(km,7)]
abbrev Il:=[(np,8)]
abbrev Im:=[(np,8)]
abbrev In:=[(io,7),(nq,7)]
abbrev Io:=[(ia,9)]
abbrev Ip:=[(gu,10),(kr,10)]
abbrev Iq:=[(kf,9),(jx,9)]
abbrev Ir:=[(jx,9)]
abbrev Is:=dh
abbrev It:=[(md,9)]
abbrev Iu:=[(jh,7)]
abbrev Ns:=[(ow,9)]
abbrev Nt:=[(jh,7),uy,(ov,6),(md,8),(2405,5)]
abbrev Iv:=[(kf,9)]
abbrev Iw:=[(km,8)]
abbrev Nq:=[(sy,7),(kf,8),uw,(iw,7)]
abbrev Nr:=[(km,7),(sc,5),(sy,7),(kf,8),uw]
abbrev Ix:=[(gu,10),(ke,10)]
abbrev Iy:=[(ke,10),(gu,10)]
abbrev Iz:=[(kf,9)]
abbrev Ja:=[(lp,9)]
abbrev Jb:=[(ke,10)]
abbrev Jc:=[(lq,9)]
abbrev Jd:=[(ov,6),(gq,9),uy,(pk,6),(jc,6),(km,6),(io,6),uw,(41439723558,6),(kl,8),(41439879206,8),(kr,9)]
abbrev Je:=[(io,8)]
abbrev Jf:=[(ky,8)]
abbrev Jg:=[(qq,8)]
abbrev Jh:=dl
abbrev Ji:=[(og,5),(po,5),(ji,5),(io,7)]
abbrev Jj:=[(jh,6)]
abbrev Nw:=[(md,8),(nr,7)]
abbrev Nx:=[(md,8),(iw,6),(sx,6),(sv,7)]
abbrev Jk:=[(pk,6),uw,ux,(pl,7)]
abbrev Jl:=[uw,ux,(903303221,9),(pk,6),(869216256,9),(ie,9)]
abbrev Jm:=[(ir,6),(jd,8),(nt,8),(jt,8),(sw,6),(ko,6),(sj,6),(nh,8),(ng,8),(ph,8),(iy,8),(si,8)]
abbrev Nj:=[(gq,9),(mi,6),(ol,11),(po,5),(4526097,5),uv,(qn,5),(nq,7),(pl,7),(ia,9),(kq,9),(lk,10),(oa,11),uu]
abbrev Nz:=[(gq,9),ux,(gr,10),(oa,11),(gy,10),(np,8)]
abbrev Oe:=[(iz,6),(kq,9),(lk,10),(59992965175,11),uu,(ky,8)]
abbrev Kc:=[(ky,8),(jj,7),(rx,5),(po,5),(lw,7),(mi,7)]
abbrev Oj:=[(qy,11)]
abbrev Ok:=[(ol,11),(qn,5),(ia,9),(lk,10),(oa,11),(gy,9),(sv,7),(tx,8)]
abbrev Ol:=[(gc,9),(gq,9),(ol,11),(4526097,5),uv,(nq,7),(pl,7),(ia,9),(kq,9),(lk,10),(gr,10),(oa,11)]
abbrev Jn:List (ℕ×ℕ):=[]
abbrev Jo:=[ux]
abbrev Jp:List (ℕ×ℕ):=[]
abbrev Jq:=[(47982840620,8),(ss,7),(su,7)]
abbrev Jr:=[(ta,7),(61083746360,7),(ss,7),(ul,7),(ku,8),(sr,9),(60129545784,7),(61083749888,8),(954207800,7),(lh,11),(30072112924,7),(su,7)]
abbrev Js:=[(pb,7),(mg,7),(my,7),(ll,7),(nm,7)]
abbrev Jt:=[(ko,7),(kv,7),(jc,7),(ry,8),(ma,7)]
abbrev Ls:=[(ts,5),(137313,5),(pm,7)]
abbrev Nu:=dj
abbrev Nv:=[(jx,9)]
abbrev Jy:=[(ky,8),(ql,5),(rx,5),(jg,8)]
abbrev Nl:=[(sg,11)]
abbrev Nm:=[(rb,9),(s4,5),(ue,5),(my,7),(pb,7),(mg,7),(nm,7),(pa,9),(nl,10),(55629843648,10),(mf,10),(ll,7)]
abbrev Ju:=[(26850099225,8),(26850100800,8),(13958644557,7),(30064772892,7)]
abbrev Jv:=[(nf,11),(kd,11),(oh,12),(jv,12),(ns,11)]
abbrev Jw:=[(iz,7),(nr,7),(ir,7),(nx,6)]
abbrev Ni:=[(qy,11)]
abbrev Ny:=[(rb,9),(kc,7),(mx,8),(mj,8),(mi,7)]
abbrev Od:=[(rv,5),(ut,5),(rb,9),(qz,10),(ru,10),(my,7),(rc,7),(mx,7),(kc,7),(ts,5)]
abbrev Oh:=[(kx,9),(qz,10),(ru,10),(jj,7),(lw,7),(sc,5)]
abbrev Oi:=[(rv,5),(rb,9),(kx,9),(qz,10),(ru,10),(mj,7),(mi,7),(jj,7),(lw,7),(mx,7),(kc,7)]
abbrev Jx:=[(kd,11),(oh,12),(ij,12),(jv,12),(nf,11),(mj,8),(mi,7)]
abbrev Jz:=[(qq,8),(ky,8),(io,7),(rx,5),(og,5),(po,5),(ji,5),(th,5)]
abbrev Ka:=[(jg,8),(th,5),(qq,8),(iz,7),(jk,7)]
abbrev Kb:=[(po,5),(ji,5),(og,5),(pl,7),(nq,7),(jg,8),(ui,6),(nr,7)]
abbrev Kk:=[(jc,8)]
abbrev Kl:=[(jc,7),(ma,7),(tx,8),(pk,6)]
abbrev Km:=[(jc,7),(ma,7),(jj,7)]
abbrev Kn:=[(ma,8)]
abbrev Ko:=[(pk,6),(sc,5),(jc,7),(ma,7)]
abbrev Kd:=[(31632773120,11),(li,11),(mf,11),(494260253,11),(oh,12),(jw,10),(sh,10)]
abbrev Ke:=[(qv,8),(ky,8),(ob,9)]
abbrev Kf:=[(ij,12),(jv,12),(mb,11),(48330362925,11),(62159818809,11)]
abbrev Nk:=[(kq,11)]
abbrev Oa:=[(pa,9),(jo,9),(pc,7),(ow,9),(ir,8)]
abbrev Ob:=[(qk,5),(pb,7),(ir,7),(jk,7),(jw,10),(pa,9),(jo,9),(pc,7),(ow,9)]
abbrev Kg:=[(30534533148,8),(14176747533,8),(419532825,7)]
abbrev Kh:=[(kd,11),(ll,8),(ow,9),(ij,12),(ix,12),(ga,11),(62174531136,11),(pb,7)]
abbrev Ki:=[(ks,11)]
abbrev Kj:=[(ix,12),(oh,12),(ou,12),(ij,12),(kg,11)]
abbrev Kp:=[(ix,12)]
abbrev Kq:=[(lh,11),(jo,9),(qj,9),(426088000,9),(sh,10),(nf,11),(jw,10),(qz,10),(kd,11),(62174764608,12),(se,13),(ij,12),(pc,7),(my,7),(ir,7),(kc,7),(iz,7)]
abbrev Kr:List (ℕ×ℕ):=[]
abbrev Np:=[(jn,7),uv]
abbrev Oc:=[(iz,7),(nx,6)]
abbrev Of:=[(nx,6),(pu,6),(oy,7),(iw,7)]
abbrev Og:=[(te,6),(nx,6),(iz,6),(iw,6),(oy,7)]
abbrev Ks:=[(me,9)]
abbrev Kt:=dh
abbrev Ku:=dh
abbrev Kv:=dh
abbrev Kw:=dh
abbrev Kx:=[uy,(200753,5),(je,8),(tr,5),(me,8),(oi,9)]
abbrev Ky:=dk
abbrev Kz:=dk
abbrev La:=[(nj,9)]
abbrev Lb:=dk
abbrev Lc:=dk
abbrev Ld:=[(je,8),(sf,6),(ju,6),(nv,6),(tg,7)]
abbrev Le:=[(3380,5)]
abbrev Lf:=[(3380,5),(ub,7)]
abbrev Lg:=[(jd,8),(gx,9),(jq,9),(nj,8)]
abbrev Lh:=[(jh,7),(3380,5),(rm,5)]
abbrev Li:=[(872418612,7),(qw,7),(kv,7),(220533,8)]
abbrev Lj:=[(jq,10),(oi,10)]
abbrev Lk:=[(mj,7),(my,7),(qv,7),(pm,7),(838864050,6)]
abbrev Ll:=[(ni,10),(gx,10)]
abbrev Lm:=[(jq,10)]
abbrev Ln:=[(ni,10)]
abbrev Lo:=[(nv,6),(jd,8),(me,8),(je,8),(jq,9)]
abbrev Lp:=dh
abbrev Lq:=[(26843648025,8)]
abbrev Lr:=dj
abbrev Lt:=dj
abbrev Lu:=[(jl,7),(rm,5),(ju,7)]
abbrev Lv:=[(gx,10)]
abbrev Lw:=[(nv,6),(jd,8),(je,8),(me,8),(nj,8),(ju,6),(qw,6),(kv,6),(oo,7),(tg,7)]
abbrev Lx:=[uu,(25087968704,10)]
abbrev Ly:=[(tc,10),uu]
abbrev Lz:=di
abbrev Ma:=[(lc,9)]
abbrev Mb:=di
abbrev Mc:=[(jn,8)]
abbrev Md:=di
abbrev Me:=[(jn,7),(io,6),(lc,8),(kl,8),uv,(nt,8)]
abbrev Mf:=[(qp,9),(gz,11)]
abbrev Mg:=[(kx,9),(pa,9)]
abbrev Mh:=[(pm,7),uw,(kc,6),(2405,5),(kv,7)]
abbrev Mi:=[(kv,8)]
abbrev Mj:=[(jj,7),(ko,7),(kc,7)]
abbrev Mk:=[(ko,8)]
abbrev Ml:=[uw,(kc,6),(2405,5),(kv,7),(ko,7)]
abbrev Mm:=[uu,(ml,10)]
abbrev Mn:=di
abbrev Mo:=[(kh,9)]
abbrev Mp:=di
abbrev Mq:=dl
abbrev Mr:=di
abbrev Ms:=[uv,(io,6),(oz,5),(kl,8),(mu,5),(kh,8),(gc,9)]
abbrev Mt:=[uu,(kg,10)]
abbrev Mu:=[(kx,9),(jo,9)]
abbrev Mv:=[(kx,9)]
abbrev Mw:=[(jo,9)]
abbrev Mx:=[(gr,10)]
abbrev My:=[(gr,10)]
abbrev Mz:=[(lu,9)]
abbrev Na:=[(jo,9)]
abbrev Nb:List (ℕ×ℕ):=[]
abbrev Nc:=[(jo,8),(lu,8)]
abbrev Nd:=[uu]
abbrev Nf:=[uw,(io,6),(gc,9),(kh,8),(mt,7),(iz,6),(kl,8),(5058579,5),(lw,6),(mi,6),(kg,9),(ml,9)]
abbrev Ng:=[(nv,6),(nx,6),(nt,8),(iq,9),(kc,6),(lc,8),(gb,11),(ut,5)]
abbrev Nh:=[(ug,8),(jd,8),(je,8),(57982279734,8),(ot,8),(65431388160,8),(38168168675,8),(ob,8),(1006636860,8),(kk,8),(ns,9),(nl,9),(li,9),(kd,10),(ga,10),(62174761017,11),(922975735,11),(ic,12),(57811619893,11),(nv,6),(rc,6),(ui,6),(sx,6),(jh,6),(ir,6)]
lemma a4:(((((((((((X (Y ly) ju jh a3 a3)&&(X (Y 0x2902d124f20e1cd18c) sf ju a3 a3))&&((X (Y 0x5d35d44978c17c27858848008437878c880b88a7c684980d78e7d18908cc84f75975a61d) pu jh a3 a3)&&(X (Y 0x10028640c59271889e10328940f59571b8a1) te pu a3 a3)))&&((X (Y 0x51a0a00885dc1627564508ca2c449b02161530f7891832e314b19e0064d905f047) jy tb a3 a3)&&(X (Y 0x931540570161120d52012c21c518428024318a80d8ce7d179088c84f8df8e069975a61c) ir jy a3 a3)))&&((X (Y 0x8007817c28438848c53863073483c940a44b34c38d7d28137948558968d77987d981a85b89c8dd81e81f) sw jy a3 a3)&&(X (Y 0x5135976816427057446006c320728b64d68e75171060c6cf81f8a369971d) ng jt a3 a3)))&&(((((X (Y 0x4531547578d67522d538168580468020334738864b7ca44634930d68e61179074c60f79f72371e7216196dd) kh jt a3 a3)&&(X (Y 0x20e1cd29018c24f2d1) nt kh a3 a3))&&((X (Y 0x10040628c59271889e34738810328940f59571b8a140a44b) um rd dw dr)&&(dv.all (fun a=>dw.contains a))))&&((X (Y 0x5935d44014423853443003c370774868b64a6066c988d8ce8117d078c84f65f6a076372261e6e171975a) ir jm en dv)&&(X (Y 0x49600418a3107a261c) 2405 3380 dn dn)))&&((X (Y 0x29311471789689241520168580480038318780860b78a88630988d80e6517d078c88f79f6e38626196dc6d8) iy jz en dv)&&(X (Y 0x5935d47017426856446006c32872c888d8ce8117d078c84f) nh jz en dv))))&&(((((X (Y 0x3533540571d67d26553813423452048006833077c880b18a7866093cd64e69161084c6cf69f6606e36626de76161975a6dc) 53687296000 og dm dp)&&(X (Y lv) qk 53687296000 dm dm))&&((en.all (fun a=>dm.contains a))&&(X (Y 0x5138143976960922158017c23456448001c33878c844b74a34644968d88e41171064c74f7a06636226a16dc) s4 3380 dm dn)))&&((X (Y rr) lc kh a3 a3)&&(X (Y 0x48648c0c154724d3d36d985f50850e3c954f58a5905cb5d1) kk lc a3 a3)))&&((X (Y 0x8562625506c40dc3ca2553e17d21de4cc6400583461d335f8d42e05ce74215a4482d7463) si kk a3 a3)&&(X (Y 0x5d65225504c45dc48a1550a10cf0434db00975269e4cc6405d85c645339f04d1594478d408e8da8c82d7151) nh kk a3 a3))))&&(((((X (Y 0x5934013824453443003c38878088cb7ca78684970d68e75165060c6cf71f6a076366261e6e1719) mx jm eh dv)&&(X (Y 0x1132948977167124151412c28c574488044388718878b60a7063098cd88e7d165074c8cf7608636e265e71a) iy jz eh dv))&&((X (Y 0x5938818028c57c47808437c78088cb88a78684970d68e75165060c6cf65f6a076372261e6e1719) ng jz eh dv)&&(X (Y lv) s5 s4 dm dm)))&&((eh.all (fun a=>dm.contains a))&&(X (Y 0x860cc11205815e6876cd71375f24e2942e04154615e2) ug lc a3 a3)))&&((X (Y 0x10010328628940c40f59259571871b89e8a1) ph ug a3 a3)&&(X (Y 0x54048658c5d25184de8414c788d8d38196c250870e75454910f1551445ca5d02d675c8e25d1) io rj dp dr))))&&((((((((X (Y 0x2130973968126951c12021c53447c06432c744a8c674974d68e6513d084c6cf8df8626216dc) jn io dq dp)&&(X (Y 0x65a0544c21ce3487e075c1565c42d044a8e27585d214044c2c68de75b1555c32cf4498e1) jk jn dm dq))&&((X (Y lv) ir jk dm dm)&&(X (Y 0x8002013835046857c63494ca64b78c7cd80e78f4906118527d38147957966d78987d981a85b79c79d8de8a1) mu 2405 dq dn)))&&((X (Y 0x6136947577166526d57818028c58847c084364768874b70a6066c960d68e75171064c6cf) km iw dy el)&&(X (Y 0x59259759540c41140f28628b28989e8a38a171871d71b100105103) lr km dy dy)))&&((X (Y 0x4931943177960126150011c23457c464378728840b88a7c670930d40e8d074f8a06a161971a) 200753 qu dr dp)&&(X (Y 0x7406816426c37046052c620760c64d68e6cf7107517526936546d57166178de81f) jc jy a3 a3)))&&(((((eb.all (fun a=>dr.contains a))&&(X (Y 0x29359471789611241520188268580488038318780860b78a88630988d78e6517d080c88f81f6e386261971a6dc6d8) iy jr dy eb))&&((X (Y 0x5d34945974968c17828858047c084344730840b38a3463c988d7ce8117908cc84f75f6207236a265e6e1) jt jr dy eb)&&(dy.all (fun a=>dm.contains a))))&&((X (Y 0x5134945976816027057446406c338730840b44a3463c930d30e81f7a08a361961a) ph jr ek eb)&&(X (Y 0x8938d48177967d28557017426856046406c37878088cb7ca88684960d68e75165070c6cf8e075a) ll iw ek el)))&&((X (Y 0x1135948977162924151418828c57442c04432c728878b60a3098cd74e7d165078c8cf6608636e26d971a6dd) iy jr ek eb)&&(ek.all (fun a=>dm.contains a)))))&&(((((X (Y 0x1001011442862872ca70c60d68e6cf7506517527136946d565661765875975c89e89f8e2) lw jy a3 a3)&&(X (Y rr) kc lw a3 a3))&&((X (Y 0x7402c644c5d21588de68120738d51309981f1432c944f5d575b8e17442ca4505d615c8e2) ko kc a3 a3)&&(X (Y 0x6406017426836c47051c62c82c92ca60c64d70e74f6906d17d27938d48158568976586da71b75c8a08e1) sj jy a3 a3)))&&((X (Y 0x29629070421582150f68309b3892d28de5cc74015844639381f20d0816995076824572d1) iy kk a3 a3)&&(X (Y 0x2c044614c5d28d875e1c13477d94421482ce5d475a8e01432c944f5d58db7612c444a1505d675c8e244544b8dd) mg kc a3 a3)))&&((X (Y 0x50048654c5924d85de8015c784d8937d98df3825483ce41485a4603c340911545b16158a5dc2e28dd) ji rd dp dr)&&(X (Y 0x1d32142d72961922551c12022c528418024365f6a076372261e6e1) ts ji ee dp))))&&(((((X (Y 0x3486464ca04b7c968c51009180f69461261665301779571811d89b1008c389e) rv ts dm ee)&&(X (Y 0x5a4d464234e1c87e011c0180db15d) mu mu dm dq))&&((X (Y 0x530541d73567d26550812053848006838077c818b30a7866097cd80e7917908cc74f81f7a272169961d61c) sk ji dm dp)&&(X (Y 0x1d40573567d26552c24448c074338a80668988c70f621) 23622320150 qu dm dp)))&&((X (Y 0x543571d66527d538520468080334738844b44a7468c941170c88f65f6a072376261e6216d8) ue qu dm dp)&&(X (Y lv) 838864000 ue dm dm)))&&((X (Y 0x6407c21c34c43457463478c82c95ca44b70c4cd88e5cf5905916126537947556167176987d981a8db79c89d8de860) nm jh dm dn)&&(X (Y 0x7d94c135389c58441685b5433d581d5056a339709120b69838081e09250c20681a) lr nm dm dm)))))&&((((((((X (Y 0x7d91c11cd89c28429085b24324f81d2056a351709138b69838081e51220c08681a) mx jk dm dm)&&(X (Y lv) ll nm dm dm))&&((X (Y 0x7406016426836c47052c62c72c82c92ca70c74d60e64f6906d16d27137546156566976986d971a75b8de8df8e08e18e2) 838864050 jh a3 a3)&&(dm.all (fun a=>a==4032||ek.contains a))))&&(([63,4032,ft,fr].all (fun r=>(4032::[63,ft,fr]).contains r))&&(dm.all (fun a=>a==63||dy.contains a))))&&(([63,ft,fr].all (fun r=>(63::[ft,fr]).contains r))&&(dm.all (fun a=>a==ft||eh.contains a))))&&((((([ft,fr].all (fun r=>(ft::[fr]).contains r))&&(dm.all (fun a=>a==fr||en.contains a)))&&(([fr].all (fun r=>(fr::[]).contains r))&&(X (Y 0x7936140171963158c17422c444388770840984d6ce660) ga ga dx dm)))&&((f9 ga 10 14 (B 2015))&&((B 2015).all (fun a=>dx.contains a))))&&((X (Y 0x61379419701631568180220580478038370788828b80a7864096cd84e41185065f6607236a261e6e175971a) ga ga ec dm)&&(f9 ga 10 14 (B 2031)))))&&((((((B 2031).all (fun a=>ec.contains a))&&(X (Y 0x34738844b40a3063c9) 57982279734 jt a3 a3))&&((X (Y 0x8935941172964127158012822852043806838c728b44674978d40e41160f8a08a366171a71d) 20401172480 ji dw dp)&&(X (Y ip) oj td ei dv)))&&((X (Y 0x39a39480241971388158d28711f59c4163183127803db3d584345d4578c5) oz mu dq dq)&&(X (Y 0x1d47d705635265534118278500430060380b18a3866897cd80e8d17908cc74f8a372171d61c) tr 3380 dr dn)))&&((X (Y 0x8080620c39269851e7c77cd7d350880e84984f85588a8908968cb8d18d7) kn tr dq dr)&&(dz.all (fun a=>dq.contains a)))))&&(((((X (Y 0x4c161c4847a201631018a61b0037a149530f1895c5480502) ql sk dm dm)&&(dt.all (fun a=>dm.contains a)))&&((dt.all (fun a=>dp.contains a))&&(X (Y 0x51359708110520728b38d41181f8a369971d) tf jg ed dt)))&&((X (Y 0x7d37948d78968128550027c78088cb88a78684930e7a061a) jl jy a3 a3)&&(X (Y 0x7d43571d60526557c180238520480068388840b8867098ce8cc74f7a062161a) ju jh dq dn)))&&((X (Y 0x3933543174564123d508100500420718b18a41131081f7a37a269961d61c) tf jg ep dt)&&(dq.all (fun a=>a==gk||ep.contains a))))))&&(((((((([63,gk,gg,fr].all (fun r=>(gk::[63,gg,fr]).contains r))&&(dq.all (fun a=>a==gg||ed.contains a)))&&(([63,gg,fr].all (fun r=>(gg::[63,fr]).contains r))&&(dq.all (fun a=>a==63||dz.contains a))))&&(([63,fr].all (fun r=>(63::[fr]).contains r))&&(dq.all (fun a=>a==fr||ei.contains a))))&&((X (Y ip) gc gy dw dq)&&(X (Y mr) gc gc dr dw)))&&(((((X (Y 0x4864c750854958a5cb) mt pt a3 a3)&&(X (Y 0x8604c0d211815e3873d341945f25429a2e059b5e1762) ry pt a3 a3))&&((X (Y 0x51309469739621281538110270540428088368770874b44a7468c940d65168c7cf71f6606236a275e7616dd) 851971250 ry a3 a3)&&(X (Y 0x64a7c41dc0504d636260678078c3417cd74b8c58d16c984384f68880280e) 54539062400 851971250 a3 a3)))&&((X (Y 0x8b04714610a0080c96a365f75e7226206e101104d08c11014e0cf51751261d698) 23997186070 54539062400 a3 a3)&&(X (Y 0x39a80241959388170d28711f3187803db84345d8c5) 23628177430 23997186070 a3 a3)))&&((X (Y 0x3414043c361d3057a349701118b382) pc jk dm dm)&&(X (Y 0x65a4d43421ce0487e01c11cd40429030018c3c324f4452d1) iz jn dm dq))))&&(((((X (Y 0x7938948178d67d28551812822052c41c024330740838b44a3463c960d70e69175064c6cf65f7206a376261e6e1) iz io dx dp)&&(X (Y mo) iz jy a3 a3))&&((X (Y 0x533540571d67d26551014021c52848807038873087cb18a78660940d41131080c68f89f7a376171971d61c) ut 13634868 a3 a3)&&(X (Y 0x10a00604714b0c9088) 5058579 ut a3 a3)))&&((a3.all (fun a=>a==fv||dw.contains a))&&([fr,fo,fu,fq,fv].all (fun r=>(fv::[fr,fo,fu,fq]).contains r))))&&((a3.all (fun a=>a==fr||dx.contains a))&&([fr,fo,fu,fq].all (fun r=>(fr::[fo,fu,fq]).contains r)))))&&(((((a3.all (fun a=>a==fu||dm.contains a))&&([fo,fu,fq].all (fun r=>(fu::[fo,fq]).contains r)))&&((a3.all (fun a=>a==fq||dq.contains a))&&([fo,fq].all (fun r=>(fq::[fo]).contains r))))&&((a3.all (fun a=>a==fo||dr.contains a))&&([fo].all (fun r=>(fo::[]).contains r))))&&((X (Y 0x1530540971160120d50811422c72c88cd7ce81189078c84f75f6606a372261e6e1) jc io dn dp)&&(X (Y 0x803863473083c940a44b51269881e) ko jc dn dn)))))=AC:=by decide +kernel
abbrev wM:=F (F a4)
abbrev vQ:=H a4
abbrev vR:=G (G a4)
abbrev vW:=I a4
abbrev vZ:=N (I (F vQ))
abbrev wA:=F a4
abbrev wH:=O (G (F vQ))
abbrev dN:=G a4
abbrev dP:=N (G vR)
abbrev dQ:=N (H wM)
abbrev dR:=N (F vR)
abbrev dW:=O (G (H vW))
abbrev eC:=I wA
abbrev eD:=H wA
abbrev eG:=O (H (F vW))
abbrev eH:=O (H wM)
abbrev eI:=O (G wM)
abbrev eJ:=O (I wM)
abbrev eR:=I vQ
abbrev eS:=H vQ
abbrev eV:=G vW
abbrev eW:=G vQ
abbrev fT:=I vW
abbrev fV:=I dN
abbrev fW:=H dN
abbrev fX:=F dN
abbrev uJ:=G wA
abbrev gT:=H vW
abbrev gU:=F vW
abbrev gV:=N (F eS)
abbrev gW:=F vQ
abbrev gY:=O (F eD)
abbrev gZ:=O (H eD)
abbrev iN:=N (G eV)
abbrev tT:=N (H eC)
abbrev vC:=N (G eC)
abbrev vI:=N (I eC)
abbrev tP:=N (G wM)
lemma a7:(((((((((((X (Y 0x2c05c14427438c420650738868980a44b68c54d3ce6cf8507515125546557d66d879c81e860) tx uh ea dn)&&(X (Y 0x48648c4c74cd50850e54954f58a5905cb5d1) iw pu a3 a3))&&((X (Y 0xcb12301115709d0458498a178f11581b7c378641e01239834010a5a235005651c4c40474df219808520094) lp ua dn ea)&&(X (Y 0x543571d67d265538520480068340b8867098cc74f621) jx lp dq dn)))&&((X (Y 0x5d35d41411422c72c88cd7ce81189078c84f81f8e075975a) qn ji dp dp)&&(X (Y 0x1130541570160920d58817c28c57848008438077888cb7ca88684940d40e31071971a61c) ov jy a3 a3)))&&((X (Y 0x49600418a64d68e75161070c6cf65f6a076372261e6e161c) 872418612 jh dn dn)&&(X (Y 0x4403013423c34043852c62c72c88cc78d7ce84f8908115d25d35d47d88198da85b89c79d) jl jc ds dn)))&&(((((X (Y 0x18148230360478548620750838968a80b48c50d4ce50f6507d15546d68576996da89d81f860) iw jh dr dn)&&([gk,fr,fo,fu,fq,fs].all (fun r=>(fo::[gk,fr,fu,fq,fs]).contains r)))&&((a3.all (fun a=>a==gk||ds.contains a))&&([gk,fr,fu,fq,fs].all (fun r=>(gk::[fr,fu,fq,fs]).contains r))))&&(([fr,fu,fq,fs].all (fun r=>(fr::[fu,fq,fs]).contains r))&&([fu,fq,fs].all (fun r=>(fu::[fq,fs]).contains r))))&&(([fq,fs].all (fun r=>(fq::[fs]).contains r))&&(a3.all (fun a=>a==fs||ea.contains a)))))&&((((([fs].all (fun r=>(fs::[]).contains r))&&(X (Y 0x71a41410258e2888a035361c31600449018a7a23123d5457) mi lw a3 a3))&&((X (Y 0x60c64d68e6cf710751) pk jy a3 a3)&&(X (Y 0x8020638c51269881e) ma jc dn dn)))&&((X (Y 0x65f6a076372261e6e1) po ji dp dp)&&(X (Y 0x4804c15025435845c54864c750854958a5cb) pl jc dp dn)))&&((X (Y 0x5d41422c844e65f7606a372261e6e1) nq io dp dp)&&(X (Y 0x530941571160120d5) 38168309795 lq dn dp))))&&(((((X (Y 0x5d34941410028c77887cb88a80684974d60e65171068c6cf) km jh dn dn)&&(X (Y 0x8931147172962924157810026051842803038473086cb24a4063c98cd60e7516d070c74f81f7606a37226de6217596da61c) gu ke dr dn))&&((X (Y 0x6130147971963157011028852841804036c740884b24a3063c968d3ce81175f8a086271a6dc) ia lq dr dp)&&(eo.all (fun a=>dr.contains a))))&&((X (Y 0x5d35d41411422c72c88cd7ce81189078c84f75f6606a372261e6e1) np jg eu dt)&&(X (Y 0x51308120768d64e75171060c6cf81f) np jg ed dt)))&&((dp.all (fun a=>a==fq||ed.contains a))&&([fo,fq,fs].all (fun r=>(fq::[fo,fs]).contains r)))))&&((((((((dp.all (fun a=>a==fs||eu.contains a))&&([fo,fs].all (fun r=>(fs::[fo]).contains r)))&&((dp.all (fun a=>a==fo||eo.contains a))&&(X (Y 0x6133147970161957014028852836c73c884b68d81175f) kr kr dr dp)))&&((X (Y pg) kf ia ea dp)&&(X (Y 0x530543571d67d26550813852048006836876483cb24a8466c938d3d08cc74f81f8626216dc) qj lq dm dp)))&&((X (Y 0x75914145f5d38cd2c769c0843a251681020a69b08382151538f20931e3a0) jx qj ea dm)&&(em.all (fun a=>ea.contains a))))&&(((((X (Y 0x3537d41d70563526553818022058047c068340788828b80a38670930d78e7917d060f61f8607236a265e6e171a6dd) je jz ef dv)&&(X (Y 0x5d35d44974968c17c278580488084344734830b38a4063c978d8ce8917d080c84f75f6606236a271e6e1) md jz dz dv))&&((X (Y 0x49600418a3107a261c) md jt a3 a3)&&(X (Y 0x3933543174164523d53413824454043003c320718b68d64e61171074c6cf81f7a3) jx ia ds dp)))&&((X (Y 0x30118248360478538750968a80b4cf6507d16d685789d) ow jx dm ds)&&(dn.all (fun a=>a==fu||dy.contains a))))&&(([fo,fu,fq,fs].all (fun r=>(fu::[fo,fq,fs]).contains r))&&(dn.all (fun a=>a==fq||dz.contains a)))))&&(((((dn.all (fun a=>a==fo||ef.contains a))&&([fo,fs].all (fun r=>(fo::[fs]).contains r)))&&((dn.all (fun a=>a==fs||em.contains a))&&(X (Y 0x59311471729689241510168520480038328764b7c634970d68e7516508cc74f89f6236216dd) gu ib dq dn)))&&((X (Y 0x531541170160920d51c12c228518420024334744840b30a3863c965f76072362269e6e171a61d) sc ji dn dp)&&(X (Y 0x531540971160120d52c844e65f7606a372261e6e1) sy io dn dp)))&&((X (Y 0x64d68e75171060c6cf) kf lp dn dn)&&(X (Y rq) jj lw a3 a3))))&&(((((ef.all (fun a=>dn.contains a))&&(ef.all (fun a=>dr.contains a)))&&(([fo,fu,fq,fs].all (fun r=>(fo::[fu,fq,fs]).contains r))&&(X (Y pg) gu gu dm dn)))&&((X (Y 0x7402c65cc4521588de68120750d39309981f6c354f704590) ke gu dq dm)&&(X (Y 0x5a3546424ce1c87e011c4161584527405cc2c68de0db3d5) ke gu dm dq)))&&((X (Y 0x3933543174164523d52011c21852842c024368764860b70a7466c981f7a369961d) lp lq ds dp)&&(X (Y 0x68e60c71064d7516cf) kf lp ec ds)))))&&((((((((X (Y 0x5d35944961411020048c78887cb78a80684974d70e65161068c6cf7a07a261a61c) lr jh a3 a3)&&(X (Y 0x61c49600431018a7a2) km lr a3 a3))&&((X (Y 0x7d94c179c48462201631018a61b0037a149530f18981d5056a309739120b798480) io sj a3 a3)&&(X (Y 0x5935d44967017426856046406c38878c880b78a7c684960d68e75165070c6cf79f7a275a) 41439723558 jh a3 a3)))&&((X (Y 0x4d57e134f04365b1c9) kl kk a3 a3)&&(X (Y 0x41670439582150f68309b2094528de5cc7401582c651381f38d081699207394682) 41439879206 kk a3 a3)))&&((X (Y 0x3933543174164523d56816426057047406c364768874b70a6066c981f7a369961d) kr gq a3 a3)&&(a3.all (fun a=>a==gg||dp.contains a))))&&((((([63,gk,gg,ft,fo,fu,fq,fs].all (fun r=>(gg::[63,gk,ft,fo,fu,fq,fs]).contains r))&&(a3.all (fun a=>a==63||dn.contains a)))&&(([63,gk,ft,fo,fu,fq,fs].all (fun r=>(63::[gk,ft,fo,fu,fq,fs]).contains r))&&([gk,ft,fo,fu,fq,fs].all (fun r=>(gk::[ft,fo,fu,fq,fs]).contains r))))&&((a3.all (fun a=>a==ft||ec.contains a))&&([ft,fo,fu,fq,fs].all (fun r=>(ft::[fo,fu,fq,fs]).contains r))))&&((X (Y 0x71a59410288e2884207595d31418cd2c745f78c84f) ol gl a3 a3)&&(X (Y 0x5971c12022852c41802434118a371d) 4526097 qu dp dp))))&&(((((X (Y pp) kn qu dp dp)&&(X (Y ms) li gq a3 a3))&&((X (Y 0x4d57e134f04365b1c9) kq li a3 a3)&&(X (Y 0x530941570161120d51c12022c518428024334738844b30a4063c97a261c) io jm eo dv)))&&((X (Y 0x59359710110528728b70d68e65175060c6cf75f6a072366261e6e1) ky jg et dt)&&(X (Y 0x59710528b4118a371d) qq jg dt dt)))&&(([fo,fu,fq,fv].all (fun r=>(fq::[fo,fu,fv]).contains r))&&(dp.all (fun a=>a==fu||dt.contains a)))))&&((((([fo,fu,fv].all (fun r=>(fu::[fo,fv]).contains r))&&(dp.all (fun a=>a==fv||et.contains a)))&&(([fo,fv].all (fun r=>(fv::[fo]).contains r))&&(X (Y ip) lk gr dp dp)))&&((X (Y 0x5433c45452416c284058f59128d70e88c50970a6cb2076888065d56d37548d26e172276369f66069e75b61a) ku 187245 a3 a3)&&(X (Y pp) sx jy a3 a3)))&&((X (Y 0x8007c68cc8528985014c75cd55359985f50814e0d411a5492cf29b1445ca4502d645c8e2751) sv pt a3 a3)&&(X (Y 0x4c11cd61c4847a201619030a61b0037a149530f1895c52d148018c50220e) nr jk dm dm)))))&&(((((((([fu].all (fun r=>(fu::[]).contains r))&&(X (Y 0x71389459729611241568180288520480038360778878b18a80630974d8ce81179088c80f65f66072362269e7616d975a61c) ml ln a3 a3))&&((X (Y 0x71a59410228e8884207595d31412cd8c745f89088a18c78675b5d51438cf4492e1) 903303221 ml a3 a3)&&(X (Y 0x5d35d45971411421052c72c828b8cd7ce89181078c84f75f6607236a261e6e169971a71d) 869216256 ia dp dp)))&&((X (Y ip) 59992965175 oa dp dp)&&(X (Y 0x5563e28500c46dc24a5d54618cf14375b2c931e35f5d44608ce14275a2c8) ob kk a3 a3)))&&((X (Y 0x30838640a34744b3c97948128967d38d785561a002) jd ob a3 a3)&&(eo.all (fun a=>dp.contains a))))&&(((((ed.all (fun a=>dp.contains a))&&(ed.all (fun a=>dq.contains a)))&&((et.all (fun a=>dp.contains a))&&(et.all (fun a=>dw.contains a))))&&((X (Y 0x59710528b41165f6a072376261e6e1) ky jg dt dt)&&(X (Y 0x35a4d41c27ce04866041959328188d10771f28431818078c3db24384f45d2c58d1) jj jn dm dq)))&&((X (Y 0x541d73566527d520538468080344a7468c970c88f65f6a076372261e6216d8) rx ji dm dp)&&(X (Y 0x7d934189c40485b3c381d3856a351709120b69808081e51238c20681a382) lw jk dm dm))))&&(((((X (Y 0x35a4d41c27ce0486607d97cd41c28489031818078c3db24384f45d2c58d1) mi jn dm dq)&&(X (Y ms) gy gc a3 a3))&&((eu.all (fun a=>dp.contains a))&&(eu.all (fun a=>ea.contains a))))&&(([fo,fu,fq,fv,fs].all (fun r=>(fs::[fo,fu,fq,fv]).contains r))&&([fo,fu,fq,fv].all (fun r=>(fu::[fo,fq,fv]).contains r))))&&(([fo,fq,fv].all (fun r=>(fv::[fo,fq]).contains r))&&(f9 gp 12 14 eu))))&&(((((X (Y 0x5534965520c10040c024718a2463cd3103cc85f7a285e6d961c6d8) kd ga du dm)&&(X (Y 0x44b3c940689e28c592718100347388) nf kd du du))&&((X (Y 0x38380468520150034f7d06511cd20e4cc1c984a6cb5464d57966177e172365b) mb nf ds du)&&(f9 mb 10 14 fd)))&&((fd.all (fun a=>ds.contains a))&&(X (Y 0x1936140177963151c16421c57c418034320768864b80a60638938d6ce6d185065f7606a36a261e6e175971a) ga ga ee dm)))&&((f9 ga 10 14 (B 2045))&&((B 2045).all (fun a=>ee.contains a))))))=AC:=by decide +kernel
abbrev vO:=G a7
abbrev vT:=F a7
abbrev vU:=I a7
abbrev vY:=H a7
abbrev wL:=N (F (I vT))
abbrev dT:=I vO
abbrev dU:=G vO
abbrev dY:=H vT
abbrev iP:=G vU
abbrev iQ:=H vO
abbrev iR:=I (F vO)
abbrev eE:=F vU
abbrev eP:=F vY
abbrev eQ:=G vT
abbrev eT:=G vY
abbrev eX:=H vU
abbrev fE:=N (I dT)
abbrev fF:=O (I iQ)
abbrev fG:=N (F dU)
abbrev fH:=N (H dU)
abbrev fI:=I vY
abbrev fK:=H vY
abbrev fL:=O (G dY)
abbrev uK:=I vU
abbrev gA:=F vT
abbrev hE:=O (G iP)
abbrev hH:=F eE
abbrev hJ:=O (G iQ)
abbrev hQ:=N (F dT)
abbrev hU:=O (G eP)
abbrev hV:=I vT
abbrev hW:=N (H dY)
abbrev iF:=F vO
abbrev vK:=N (F iP)
abbrev vL:=O (I eX)
abbrev vJ:=O (G dT)
abbrev tU:=O iR
abbrev tV:=N (I eT)
abbrev iS:=O (I eQ)
abbrev iT:=O (G eQ)
lemma b5:(((((((((((X (Y 0x5d35d45978c17c28858047808438878c880b7ca78684944d44e41175f6607236a261e6e1) ga ga ea dm)&&(f9 ga 10 14 em))&&((f9 ga 10 14 ea)&&(f9 ga 10 14 fc)))&&((fc.all (fun a=>dx.contains a))&&(f9 ga 10 14 ej)))&&((ej.all (fun a=>ec.contains a))&&(f9 gp 12 14 et)))&&(((((f9 mb 10 14 dv)&&(dv.all (fun a=>ds.contains a)))&&((f9 ga 10 14 fb)&&(fb.all (fun a=>ee.contains a))))&&((X (Y 0x5938818028c57c478084370768874b64a6066c940d) ga ga dw dm)&&(f9 ga 10 14 ex)))&&((ex.all (fun a=>dw.contains a))&&(f9 ga 10 14 dw))))&&(((((X (Y 0x5433c45452418426c058f59128d88e70c4c94cb7c86465d58d47528e169e75b) 61083746360 11980845 du dn)&&(X (Y 0x8c37612db14944f5d57422e015a8c844e5d47c165f1d92c41628dc74a4505d61408de7582c644c5d28c57632dd) ss ku a3 a3))&&((X (Y 0x6d20d72552543d385668c09120f24e24d81060600b6096c868778a75e1630210e009f16271811d11b01a0d915c0c0045102) ul uf du dp)&&(X (Y 0x4408c17422c35c440688770828958a5cb78d60e40f4907927d36548957d68d781971b81c85f) oo ry ea dn)))&&((X (Y 0x24b5638513d76dd0c53e154f28659e88c41271810020a52281039669c08420781f38d51369908152050e) ku oo du ea)&&(X (Y 0x7222846e124361e18065f1c15d476044e2c28da148) ot kk a3 a3)))&&((X (Y 0x84b2633d10d76dd54580621e38c09269850020a82239051669c08480721f38d093699501) 47982840620 ot a3 a3)&&(X (Y 0xda8605543ce2486c215c8e25d64502ca744018059) su ku a3 a3))))&&(((((X (Y lz) 60129545784 ul du du)&&(X (Y lz) 61083749888 ku du du))&&((X (Y 0x15a2e05d48ce4487420dc2625568503ca6c43e124f4632d101819e18c0591df1cd) 954207800 ku a3 a3)&&(X (Y 0x28689e40c592718100) lh kd du du)))&&((X (Y 0x71a76061470e6486c289c8e27967507ca84475b4613158cf3498c379d5e34976114cb3057d84de19264c1c63407d9353047) 62159818752 ku a3 a3)&&(X (Y 0x14b0e311101709d0450c988f79581b7c300658c5184c004a7e20504d621c1c404d39908808e) 30072112924 62159818752 a3 a3)))&&((X (Y 0x1c97e134f4d565b0431c67de34c4d2658040) oh lg dm du)&&(X (Y 0x541d73567d265520538480068344a8c674988c70f621) th ji dm dp))))&&((((((((X (Y 0x1c84c664a3477cb04934e50c69081108f7d45d27568138d715505a1586dc09985d0db8028c01447c17858c385e8e2) qp jx dq ds)&&(X (Y 0x1da4d47c234e0486600597c729c88488a19878078625b8438492dd8c58cb) kx qp dm dq))&&((X (Y 0x1c11df2842a22432612c52e318019e202220) rb kx dm dm)&&(X (Y 0x4da3540427ce1c86603597d349c31600479018a62231879255b3d584f5dd4578d1) my jn dm dq)))&&((X (Y 0x3413531cd4044162903c33d524f61d3057a301719148b18031238239420e) pb jk dm dm)&&(X (Y 0x3413531cd75c4448e21562d05ca75b2c38e14555cf14961d3057a301719148b38239420e) mg jk dm dm)))&&((X (Y 0x65a4d404234e1c87e0) pa qp dm dq)&&(X (Y qt) kv jh dn dn)))&&(((((X (Y 0x6404c17c24c33441c57465c78c85c944a70c58d88e58f6925138147d58968d769979a79b860) 55629843648 rt dm dn)&&(X (Y ly) ju jh ds dn))&&((X (Y 0x34738844b40a3063c9) rm 3380 dn dn)&&(X (Y 0x3c340438534144230020b51782369d) rm rm ds dn)))&&((X (Y 0x4831843057810026005cf2d08cd30e74c54954a5cb8474886c65958936d47128a17a065e61a) 137313 rm dr dn)&&(X (Y 0x19978101f49360d30731c0047a249619060a61b78302149530f1892dd8c52d119818c21a80220e) pm nm dr dm)))&&((er.all (fun a=>ee.contains a))&&(er.all (fun a=>dr.contains a)))))&&(((((X (Y la) oj uj dv er)&&(ds.all (fun a=>a==fv||dv.contains a)))&&(([fv].all (fun r=>(fv::[]).contains r))&&(X (Y 0x4405c12c21437448c53865072c968a80b34c4cd50e5cf6507d15d25538148d56d68576586d975b89d8de85f) mf lj dm ds)))&&((dm.all (fun a=>a==gg||dt.contains a))&&([gg].all (fun r=>(gg::[]).contains r))))&&((X (Y 0x1932941d72562122d53014023453c438044360770864b6ca68674978d88e7d185080c8cf89f8e085e71975a6d8) 26850099225 jm eg dv)&&(X (Y 0x131140570d60921553014023453c438044360770864b6ca68674978d88e7d185080c8cf69f6e062376271e661) 26850100800 jm eg dv))))&&(((((X (Y 0x8838c47857c184280028f2d01911cd24e20c8c978a80b7c78888468158568977d37948d271b75c61d61a) 13958644557 jh dx dn)&&(X (Y 0x8108518cf88e7cd78c88a8cb8498087c77868228630840c551655769c6dd) 30064772892 ju dx ds))&&((eg.all (fun a=>dx.contains a))&&(X (Y mq) ns s8 eg eg)))&&((fl.all (fun a=>du.contains a))&&(fl.all (fun a=>dm.contains a))))&&((fl.all (fun a=>eg.contains a))&&(X (Y 0x7938d48178967d285500114230744838b40a3463c960d74e69171064c6cf61f7606a372265e6e161975a) nr io dx dp)))))&&((((((((X (Y 0x8938d48177967d28557818028c57c488084340744838b30a3463c970d74e69161064c6cf65f7606a372261e6e1) ir io dx dp)&&(X (Y 0x18b2867a389e4914cd58c5d050e54f59759261d718005100) nx mg a3 a3))&&((X (Y 0x8d34541562d275588140228070378730860980d68f661) jw jw dm dx)&&(X (Y 0x7d91c135379c18462231649000a85b2433d581d2056a339751108b) qz jw dm dm)))&&((X (Y 0x7d91c189c28485b24381d2056a351739108b798180) ru jw dm dm)&&(X (Y 0x5a4d43427ce1c86603597c111c40489001830078c0db3c384f15d4458d1) rc jn dm dq)))&&((X (Y 0x7d934189c40485b3c379d30562349701118b81a382) mj jk dm dm)&&(X (Y 0x3406464cc7d21d805e4c17cd38268850e8143c36c954f85540470a59089644574b5d18d7) kc rj dm dr)))&&(((((X (Y 0x5934944972811822051c42c024388778880b7ca8c684970d60e69165074c6cf89f75a61d) mj jm eh dv)&&(ek.all (fun a=>ee.contains a)))&&((dy.all (fun a=>dn.contains a))&&([63,4032,gg,ft].all (fun r=>(63::[4032,gg,ft]).contains r))))&&(([4032,gg,ft].all (fun r=>(4032::[gg,ft]).contains r))&&([gg,ft].all (fun r=>(ft::[gg]).contains r))))&&((fk.all (fun a=>du.contains a))&&(fk.all (fun a=>dm.contains a)))))&&(((((fk.all (fun a=>eh.contains a))&&(X (Y rh) 31632773120 gr ew dt))&&((X (Y 0x6d90c185f5533cd247) li kq ew dt)&&(X (Y 0x7406816426c37046052c62075cc50d4ce54f5904916126536946d57167578de81f) ui jh a3 a3)))&&((X (Y rh) 494260253 qy ew dt)&&(X (Y 0x5d35d44962c11c22051842802438c77c880b78a8868497cd80e8d179088c84f75f6606a362271e6e169975a61c) jc jm ef dv)))&&((em.all (fun a=>dn.contains a))&&(X (Y 0x5d35d45972c11c22852041802438c77c888b80a78684980d88e7d18d078c84f75f6607236a261e6e175975a71d) ma jm dz dv))))&&((((([fo,fu,fq,fs].all (fun r=>(fq::[fo,fu,fs]).contains r))&&([fo,fu,fs].all (fun r=>(fu::[fo,fs]).contains r)))&&((X (Y 0x6404c17c21c33444c568650780880938a7cb70c58d88e88f5917525d38d47d575979a79b860) sh ie dm dn)&&(fj.all (fun a=>ew.contains a))))&&((fj.all (fun a=>dt.contains a))&&(fj.all (fun a=>dm.contains a))))&&((X (Y 0x71a7606d460e64870211c1620d601004a01b4613d530f34960361d5e33174914cb00501831e7c60594df353) 48330362925 li fa ew)&&(X (Y 0x531540970161120d53414423853044003c334744838b30a4063c965f7606a362271e6e1) qv iw ej el)))))&&((((((((X (Y 0x7136946177566526d510100500428718b18a74d68e65161070c6cf61f6a072366275e6e1) ky jg ej dt)&&(X (Y 0x1d40573566527d52c24447408c338a68680970c88f6de) ob jr ej eb))&&((X (Y 0x64b7c704634a7c84c96a381f09e3a252175168d14c75064e5cf6170930121560540156dd0590d80dc09a01b0c5100) 62159818809 uc fa ej)&&(fh.all (fun a=>dm.contains a))))&&((fh.all (fun a=>ds.contains a))&&(fh.all (fun a=>fa.contains a))))&&((X (Y 0x7d989c85b8dd79881a) jo kx dm dm)&&([gg,fr].all (fun r=>(fr::[gg]).contains r))))&&(((((X (Y 0x59259759559340c41140f40d28628b28928789e8a38a189f71871d71b719100105103101) 30534533148 km es dy)&&(X (Y 0x6136946577566d27157818027c58c48408836c768860b64a70674970d68e6d161074c64f85f7a386285e75971d6dc6d8) 14176747533 iw es el))&&((X (Y 0x8593c16df5530cd24789c40479d30562349701118b81a382) 419532825 jk du dm)&&(es.all (fun a=>du.contains a))))&&((X (Y 0x531540970161120d51c12c220518428024334744838b30a4063c965f7606a362271e6e1) 62174531136 qo fe es)&&(ff.all (fun a=>du.contains a))))&&((ff.all (fun a=>ek.contains a))&&(ff.all (fun a=>dm.contains a)))))&&(((((ff.all (fun a=>fe.contains a))&&(X (Y 0x1138942977167124157c21c56446403438c874a74644984e6d06cc6a269e61c) ks ga dn dm))&&((X (Y rh) kg qo dy es)&&(fg.all (fun a=>dm.contains a))))&&((fg.all (fun a=>dn.contains a))&&(fg.all (fun a=>dy.contains a))))&&((X (Y 0x6d92410df5533cd8472842a28432612c52e318019e202220) 426088000 kx du dm)&&(X (Y 0x6133147974961920157014028851842801837474488cb78a8c688968d81131080c80f6df8637a26dd61c6d8) tc ie dw dn))))&&(((((X (Y 0x6d95530c13cd24785f) 62174764608 jv du dm)&&(fm.all (fun a=>du.contains a)))&&((fm.all (fun a=>dm.contains a))&&(f9 lh 10 14 eg)))&&((eg.all (fun a=>du.contains a))&&(f9 lh 10 14 (B 3567))))&&(((B 3567).all (fun a=>du.contains a))&&(f9 li 10 14 ew)))))=AC:=by decide +kernel
abbrev wD:=F b5
abbrev vV:=H b5
abbrev vX:=G b5
abbrev wC:=O (G (F wD))
abbrev wE:=I b5
abbrev sS:=G vV
abbrev eF:=F vV
abbrev eL:=H vX
abbrev eM:=G wD
abbrev eN:=N (I (F wD))
abbrev eU:=F vX
abbrev eY:=G vX
abbrev eZ:=I wD
abbrev fB:=H wD
abbrev fM:=G wE
abbrev fN:=H vV
abbrev fR:=N (F eM)
abbrev gB:=I wE
abbrev gC:=H wE
abbrev gD:=F wE
abbrev gE:=I vX
abbrev gF:=I vV
abbrev hY:=O (G sS)
abbrev iD:=N (F sS)
abbrev uQ:=H eL
abbrev iM:=F wD
abbrev iU:=N (F eY)
abbrev iY:=N (G eF)
abbrev iZ:=N (H eF)
abbrev jA:=N (G fB)
lemma c6:(((((((((((f9 nf 10 14 fa)&&(fa.all (fun a=>du.contains a)))&&((f9 lh 10 14 fe)&&(fe.all (fun a=>du.contains a))))&&((f9 lh 10 14 es)&&(f9 lh 10 14 du)))&&((f9 ga 10 14 ei)&&(ei.all (fun a=>dx.contains a))))&&(((((f9 ga 10 14 ev)&&(ev.all (fun a=>ec.contains a)))&&((f9 gp 12 14 ed)&&(f9 mb 10 14 ep)))&&((ep.all (fun a=>ds.contains a))&&(f9 ga 10 14 ez)))&&((ez.all (fun a=>ee.contains a))&&(X (Y 0x5135976816427057446006c320728b38d41181f8a3) ga ga dq dm))))&&(((((f9 ga 10 14 dz)&&(f9 ga 10 14 dq))&&((f9 ga 10 14 en)&&(f9 ga 10 14 eh)))&&((f9 mf 10 14 dt)&&(f9 mb 10 14 (B 3963))))&&(((B 3963).all (fun a=>ds.contains a))&&(f9 ga 10 14 ek))))&&(((((f9 ga 10 14 dy)&&(f9 ga 10 14 dm))&&((X (Y 0x4934967818028c57c488084360768874b64a7066c930d31089f7a271961c) ks ga dr dm)&&(f9 ks 10 14 el)))&&((el.all (fun a=>dr.contains a))&&(f9 ks 10 14 ey)))&&((ey.all (fun a=>dr.contains a))&&(f9 gp 12 14 eo))))&&((((((((X (Y 0x3136140177961953416423457c43001c33c76c83cb84a38d68e65181060c6cf65f7606a36a261e6e175971a) lk gr eb dt)&&(f9 lk 10 14 eb))&&((f9 ks 10 14 er)&&(f9 ks 10 14 ef)))&&((f9 ks 10 14 dr)&&(f9 ga 10 14 dx)))&&((f9 ga 10 14 ec)&&(f9 gp 12 14 dp)))&&(((((f9 mb 10 14 ds)&&(f9 ga 10 14 ee))&&((f9 ou 11 14 dn)&&(X (Y 0x4523173953d43534162c62098de82115801d09b0da05911c) je ot a3 a3)))&&((X (Y 0x5624905c451c4ca78f8c381b7c94403983465d38df44d1410991477427482c5) 65431388160 kk a3 a3)&&(X (Y 0x1571c97e134f05565b4c30121ca7e23504d665c044053094) 38168168675 ot a3 a3)))&&((X (Y 0x10008610c0520d815e7016870cd6536d975f28228e69425a2e040328910f41511b4615847105e25c55d1757) 1006636860 lc a3 a3)&&([fo,fu,fq].all (fun r=>(fo::[fu,fq]).contains r)))))&&((((([fu,fq].all (fun r=>(fu::[fq]).contains r))&&([fq].all (fun r=>(fq::[]).contains r)))&&((X (Y 0x3d33943573164124550c10c500424724b18a44d3d185f8637a26d96dd61c) ns iq a3 a3)&&(X (Y 0x19001178f60e48d10b8897085875a20637e16604df49e0437425c14d56d465b) nl ns a3 a3)))&&((X (Y 0x5134945575562011822452c41c02836876086cb74a64670938d30e3d13d065f6a076372261e6e169961a6dd6dc) kd ga a3 a3)&&(X (Y 0x6d90c185f5533cd247) 62174761017 ol a3 a3)))&&((X (Y 0x7d37d40571d66523558c18c22c474044388788870640978d64e75171060c60f85f7a07637226de6216d961a) me jr ey eb)&&(X (Y 0x3533541d70567d265538134220534480068340738828b34a88670930d7ce89181078c60f61f6607236a285e6e16996dd61c) je jr el eb))))&&(((((X (Y la) je jr eb eb)&&(X (Y 0x7d33540571d67d26558c14422c48c074388740888670978d30e8d18907cc60f85f62076372265e6e16196da) je jz er dv))&&((X (Y 0x40838630a34744b3c930e40c8948127967d38d785571a7181021007a089e) me ob a3 a3)&&(X (Y rq) kg ml a3 a3)))&&((X (Y 0x78c1412c78cd5d375945f10228888e59471a4201432c944f5d575b8e18d1) oi kg a3 a3)&&(dr.all (fun a=>a==63||ef.contains a))))&&(([63,4032,gk,ft,fr].all (fun r=>(63::[4032,gk,ft,fr]).contains r))&&(dr.all (fun a=>a==4032||er.contains a))))))&&(((((((([4032,gk,ft,fr].all (fun r=>(4032::[gk,ft,fr]).contains r))&&(dr.all (fun a=>a==gk||eb.contains a)))&&(([gk,ft,fr].all (fun r=>(gk::[ft,fr]).contains r))&&(dr.all (fun a=>a==fr||el.contains a))))&&(([ft,fr].all (fun r=>(fr::[ft]).contains r))&&(dr.all (fun a=>a==ft||ey.contains a))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(X (Y 0x7d37d40571d66523558c18c22c474044378764874b18a60630988d78e75161070c60f85f8a07637226de62171961a) jd jr ej eb)))&&(((((X (Y 0x6536541d70567d23556816422056448003836077c818b80a78630970d68e81165088c64f6df7208a36a285e66175961a6dc) jd jr fc eb)&&(X (Y 0x7d36540573567d21d58c17424448c02c37876088cb30a7c67c988d70e88c88f85f6e06d96d8) nj jz dv dv))&&((X (Y 0x7d36540571d67d23558c17422c48c04437876088cb18a7c630988d70e8d17d078c7cf85f6e07a26d961c6d8) jd jz fb dv)&&(X (Y 0x6537d41d70566523556818022058047c038360778818b7ca64630970d88e7d181068c80f6df8606a371e759) jd jz ex dv)))&&((X (Y 0x28b2078a381f41138d59751371d699105081) nv mg a3 a3)&&(X (Y mq) tg oy a3 a3)))&&((X (Y 0x2902d124f20e1cd18c) 3380 rm ee ds)&&(X (Y pf) jq jq dw ee))))&&(((((X (Y 0x71a59410288e2884207595d31418cd2c745f7585d214044c2c68de75b5d51438cf2c9461) nj kh a3 a3)&&(dw.all (fun a=>a==63||ex.contains a)))&&(([63,4032,gk,ft,fr,fo].all (fun r=>(63::[4032,gk,ft,fr,fo]).contains r))&&(dw.all (fun a=>a==4032||fb.contains a))))&&(([4032,gk,ft,fr,fo].all (fun r=>(4032::[gk,ft,fr,fo]).contains r))&&(dw.all (fun a=>a==gk||dv.contains a))))&&(([gk,ft,fr,fo].all (fun r=>(gk::[ft,fr,fo]).contains r))&&(dw.all (fun a=>a==fr||fc.contains a)))))&&((((([ft,fr,fo].all (fun r=>(fr::[ft,fo]).contains r))&&(dw.all (fun a=>a==ft||ej.contains a)))&&(([ft,fo].all (fun r=>(ft::[fo]).contains r))&&(X (Y 0x1001021034063473083893ca44b70c64d60e68f6d07516926536d471561675789e8a08a1) qw jh dn dn)))&&((X (Y pf) jq jq ea dn)&&(X (Y 0x7d36540577d63521d58c17428c44402c38877088cb7ca4067c978d60e79078f85f6e06d96dc) oi rt ea dn)))&&((X (Y 0x6936546177167526d53813423054044403c320718b64d68e75171060c6cf81f7a3) ni jw dx dx)&&(X (Y 0x5c774644a8c814951f69e3a20a158d70c10f65205501b) ni ni dq dx)))))&&((((((((X (Y 0x6406016826c37447051c62ca34c4504d25d67de8e2) mj jc ec dn)&&(X (Y 0x6406016826c37447056066476886c970a74b34c4504d25d665875c7de8e2) my jc ec dn))&&((X (Y 0x5135974966816427056047406c338734840b30a4463c964d68e61175070c6cf65f6a072362275e6e169961d61c) qv jh ec dn)&&(X (Y 0x5134976816426057047406c320718b64d68e75171060c6cf69f66062372275e6e1) pm jh ec dn)))&&((X (Y 0x10b88740658870906335e4e066101148e60f0d76536127165546d509d6da0c2) gx ud dq ec)&&(X (Y 0x31a79460248e18802041989370158d28711f49c01630479018a6223d88526c054c2460de45d8d74458d1) 26843648025 io eg eo)))&&((X (Y 0x5945571020c528824b7cd88e85181078c8cf71a6dd) oj s9 fd eg)&&(ep.all (fun a=>dq.contains a))))&&((((([fo,fq,fv,fs].all (fun r=>(fv::[fo,fq,fs]).contains r))&&(ds.all (fun a=>a==fq||ep.contains a)))&&((ds.all (fun a=>a==fs||fd.contains a))&&(ds.all (fun a=>a==fo||eb.contains a))))&&((X (Y 0x49449600200434730844b38a4063c964d60e75169070c6cf65f6a076372261e6e161a61c) qw jh a3 a3)&&(X (Y qt) kv jh a3 a3)))&&((X (Y 0x8c32c45c174244078f19048d60e8895877088558968d78536d47927e166065b) oo 187245 a3 a3)&&([63,4032,gk,fr,fo,fq,fv,fs].all (fun r=>(gk::[63,4032,fr,fo,fq,fv,fs]).contains r)))))&&(((((a3.all (fun a=>a==4032||ee.contains a))&&([63,4032,fr,fo,fq,fv,fs].all (fun r=>(4032::[63,fr,fo,fq,fv,fs]).contains r)))&&(([63,fr,fo,fq,fv,fs].all (fun r=>(fr::[63,fo,fq,fv,fs]).contains r))&&([63,fo,fq,fv,fs].all (fun r=>(63::[fo,fq,fv,fs]).contains r))))&&(([fo,fq,fv,fs].all (fun r=>(fq::[fo,fv,fs]).contains r))&&([fo,fv,fs].all (fun r=>(fs::[fo,fv]).contains r))))&&((X (Y 0x3d20d76d485325601160e78d19010b70888706366009d) 922975735 fz a3 a3)&&(X (Y mr) 25087968704 tc dr dw))))&&(((((X (Y 0x5d32d41578d67524551411c27c46403438c72887cb88a7064097cd88e8d181068c88f8df8626de75971a6dc) kl jr ev eb)&&(X (Y 0x7535d48d71562d24556012c278500418030370778888b18a40968d8ce81189078c8cf6df8637a275a6dd61c) lc jr ez eb))&&((X (Y 0x4537541578d61522d53416423457c44401c330760844b78a34634938d68e65181074c60f61f6e076386265e6a16d971a61d) kh jz ei dv)&&(X (Y 0x51a39480249931378160d18701f31c61600449018a7a278055b3d58435dd4578c5) kl kh dz ei)))&&((X (Y 0x131140570961520d53014023453844403c360770864b68a7466c978d88e7d18108cc84f75f6a062372265e6e1) jn jm ei dv)&&(X (Y 0x7532d48d71568d24556011827850048c030370728888b8ca78640968d8ce81179088c8cf6df7a086371a6dd61c6d8) kl jr ed eb)))&&(([63,4032,gg,ft,fr].all (fun r=>(gg::[63,4032,ft,fr]).contains r))&&([63,4032,ft,fr].all (fun r=>(fr::[63,4032,ft]).contains r))))))=AC:=by decide +kernel
abbrev wB:=H c6
abbrev wF:=I c6
abbrev wG:=G c6
abbrev tM:=F c6
abbrev fC:=F wB
abbrev fQ:=I wB
abbrev gG:=G wF
abbrev uH:=F wF
abbrev uI:=G wG
abbrev gH:=H wG
abbrev gI:=F wG
abbrev gJ:=G wB
abbrev gK:=H wB
abbrev gL:=I tM
abbrev gM:=H tM
abbrev gN:=G tM
abbrev gO:=F tM
abbrev gQ:=I wF
abbrev gR:=H wF
abbrev gS:=I wG
lemma l6:((((((([63,4032,ft].all (fun r=>(63::[4032,ft]).contains r))&&((dq.all (fun a=>a==4032||ez.contains a))&&([4032,ft].all (fun r=>(4032::[ft]).contains r))))&&(dq.all (fun a=>a==ft||ev.contains a)))&&((X (Y 0x6936146577167526d52011821c52842c024360774868b70a6466c938d30e31165f6a076372261e6e169961a61d) kv iw em el)&&(X (Y 0x5d35d45974413424053843003c38c77c888b80a78684940d44e75f6607236a261e6e169971a71d) ko jm dz dv)))&&((((X (Y 0x61331479749601219570140288500428368738880b30a40638974d44e8d179088c80f6df8637a275a6dd61c) kg iv dw dn)&&((X (Y mr) ml kg dr dw)&&([63,gk,gg,ft,fr,fo].all (fun r=>(gg::[63,gk,ft,fr,fo]).contains r))))&&([63,gk,ft,fr,fo].all (fun r=>(gk::[63,ft,fr,fo]).contains r)))&&(([63,ft,fr,fo].all (fun r=>(63::[ft,fr,fo]).contains r))&&(X (Y 0x6d97016df75360d6870dc0e215601008a85b8d578f8098dd49150b79838681a) kx qj ec dm))))&&((((X (Y 0x8938147978d67d28552812021852c41c024370768860b74a6466c98cd80e7d179088c84f79f8a37a261971d61c) jo lq dx dp)&&((X (Y mq) gr gr ds dp)&&(X (Y mo) jo lp dn dn)))&&([fo,fq,fv].all (fun r=>(fq::[fo,fv]).contains r)))&&((dn.all (fun a=>a==fv||ex.contains a))&&([63,gk,gg,ft,fr,fo,fu,fq,fv].all (fun r=>(63::[gk,gg,ft,fr,fo,fu,fq,fv]).contains r)))))&&(((([gk,gg,ft,fr,fo,fu,fq,fv].all (fun r=>(gg::[gk,ft,fr,fo,fu,fq,fv]).contains r))&&(([gk,ft,fr,fo,fu,fq,fv].all (fun r=>(gk::[ft,fr,fo,fu,fq,fv]).contains r))&&([ft,fr,fo,fu,fq,fv].all (fun r=>(fr::[ft,fo,fu,fq,fv]).contains r))))&&([ft,fo,fu,fq,fv].all (fun r=>(ft::[fo,fu,fq,fv]).contains r)))&&((X (Y ip) 57811619893 gb a3 a3)&&(X (Y 0x1802012822432c41c52872c860c68d70e6cf7506515135945d671975a81f8a08e2) rc jy a3 a3))))=AC:=by decide +kernel
abbrev iB:=I l6
abbrev iC:=H l6
abbrev iJ:=G l6
abbrev iK:=F l6
lemma j7:((((((((e8 jh rz 20768 kz 0 0 5 Sv)&&(e8 tb 13019185152 17515462656 kz 0 0 5 Sw))&&((e8 jt 6442454036 51539607970 jb il 0x861861 7 Rj)&&(e8 rd 33554496 83886464 255 0 0 4 Rk)))&&((e8 jm 6476070912 17515438080 kz 32 34 7 Rl)&&(e8 qu 395328 8392704 255 0 0 4 Rm)))&&((e8 3380 3092 288 255 0 0 4 Rn)&&(e8 jh rz 20768 kz 32 33 6 Ro)))&&(((((e8 jz 570621972 335568930 jb 32 35 8 Rp)&&(e8 og 2181300224 1091043328 511 0 0 4 Rx))&&((e8 rj 6476005440 1157628288 kz 32 33 6 Rs)&&(e8 iw 6442713093 1075314690 kz 0 0 7 Rt)))&&((e8 jr 570621969 285224994 jb 2080 2211 8 Ru)&&(e8 td 6442516501 18253639682 jb 32 35 8 Ho)))&&((e8 lu tu ti jb 2080 2275 8 Hq)&&(e8 jg 2147876864 35442405376 0x3ffff 2080 2210 7 Hs))))&&(((((e8 pt 6442451013 1073770882 it 32 32 6 Hu)&&(e8 13634868 3092 13631776 kz 0 0 4 Hy))&&((e8 uh 570427396 77070754 mz 32 32 7 Ia)&&(e8 ua 671547392 299929600 it 0 0 7 Ic)))&&((e8 lq 2718302208 35459182592 it gn 0x218638e3 8 Ij)&&(e8 ke 7013007365 35517394978 fx il 0x8a3822 9 Ik)))&&((e8 kr 7013269504 35527356416 gm 32 32 9 Io)&&(e8 ry rz 29090 it 32 32 7 Iu))))&&(((((e8 187245 rz 54056 it 32 32 6 Jj)&&(e8 ln tp s7 fx 2080 2144 8 Nw))&&((e8 ln tp s7 fx il 0x8628a0 8 Nx)&&(e8 oa 570884117 366506018 fw ii 0x861921924 10 Jl)))&&((e8 qy 33882133 358117378 gm ii 0x8e39658e2 10 Kc)&&(e8 ta 13019120640 17522754304 mz 0 0 6 Jn)))&&((e8 11980845 393221 11587624 mz 32 32 6 Jo)&&(e8 uf 671481856 27299840 kz 0 0 6 Jp))))=AC:=by decide +kernel
abbrev fS:=I j7
abbrev fU:=G j7
abbrev fY:=H j7
abbrev fZ:=F j7
lemma l7:(((((((e8 sr 13555992580 34438382376 0x3fffffffffffff js 0x21860 8 Jq)&&((e8 lg qs sq fw gj 0x9248248e48a3924924 11 Jr)&&(e8 nl 2718108736 52898574464 gw gn 0x228a28a2 9 Js)))&&(e8 rt 570558533 83915170 fx gn 0x228628a2 9 Jt))&&((e8 uj 570558529 16789666 jb js 0x218e3 8 Ls)&&(e8 lj tq sp lx 32 32 9 Nu)))&&((((e8 lj tq sp lx 32 32 9 Nv)&&((e8 sg 2718367744 52911681536 gm il 0x8a5962 10 Jy)&&(e8 jv tv sn gh 32 32 11 Nl)))&&((e8 jv tv sn gh gj 0x9218618a49249269a2 11 Nm)&&(e8 s8 12885165141 18260951816 gw il 0x8e38a2 10 Ju)))&&((e8 jw 2147748945 52626456738 fx il 0x8e28a2 9 Jw)&&(e8 kq 2147942417 52626468898 gm gn 0x238e2962 10 Ka))))&&((((e8 mf 2718304320 35459182720 lx jp 0x8e48a38e5965 10 Kb)&&((e8 uc 570884113 298332194 fx js 0x218a2 10 Ke)&&(e8 qo 13019185173 18605985800 fx js 0x238a2 10 Kg)))&&(e8 ou 7013009477 35517395362 gh 32 32 11 Ki))&&((e8 se 6442912853 52627534242 qa 32 32 12 Kp)&&(e8 oy 4295230549 18258854144 it 0 0 6 Kr))))&&((((e8 ub 536874069 352321824 it 32 33 6 Le)&&((e8 jq uk uo fx 2080 2147 8 Lf)&&(e8 220533 199765 20768 mz js 0x228a0 7 Lh)))&&((e8 jq uk uo fx il 0x8628a2 9 Li)&&(e8 ud 570625105 285225122 fx gn ty 9 Lk)))&&((e8 s9 12884967445 18253664264 jb 32 32 8 Lq)&&(e8 lu tu ti jb 0 0 7 Nb))))=AC:=by decide +kernel
abbrev hX:=G l7
abbrev iA:=F l7
abbrev uO:=I l7
abbrev uR:=H l7
lemma c0:(((((((m8 ga oc nn gw)&&(m8 gy px oq fx))&&(m8 gc mw mm fx))&&((m8 gq mv mh gm)&&(m8 ia tn s6 it)))&&((((m8 gl lf kt fw)&&(m8 ib pw ox fx))&&(m8 gu rk qm fx))&&((m8 gr od ny kp)&&(m8 ie pn qi gm))))&&((((m8 gp ld lm gi)&&(m8 b4 gv ig fp))&&(m8 ij rp ra fw))&&((m8 ix tw so gh)&&(m8 iq rl qr gw))))&&((((m8 fz iu im gf)&&((m8 gx py os fx)&&(m8 ic pv pd ik)))&&(m8 gz oe nz gh))&&((m8 iv qx ro fx)&&(m8 gb jf ja fw))))=AC:=by decide +kernel
abbrev vS:=F c0
abbrev wI:=G c0
abbrev wJ:=N (F vS)
abbrev wK:=I c0
abbrev dM:=H c0
abbrev dS:=I vS
abbrev eK:=O (F wK)
abbrev eO:=F wI
abbrev fD:=G vS
abbrev fJ:=I wI
abbrev fP:=O (F vS)
abbrev gP:=G dM
abbrev gX:=H wK
abbrev hZ:=F dM
abbrev iE:=I wK
abbrev iG:=O eO
abbrev iH:=N eO
abbrev iI:=I dM
abbrev iL:=H vS
abbrev uU:=G wK
abbrev vD:=N (F wK)
abbrev uV:=G wI
abbrev iV:=H dM
abbrev iW:=O fD
abbrev iX:=N fD
lemma f1:((((((((((b9 ga ii tj 10 Rq)&&(b9 ga ii tj 10 Rr))&&(b9 ga gn 0x218628e2 10 Rv))&&(b9 ga ii 0x9618a18a2 10 Rw))&&((((b9 ga gj 0x8e38e39659659658a4 10 Ry)&&(b9 gy 32 32 9 Hp))&&(b9 gy 32 32 9 Hr))&&(b9 gy 32 33 9 Ht)))&&((((b9 gy 32 33 9 Nn)&&(b9 gy gn 0x229248e3 9 No))&&(b9 gc il 0x8618e3 8 Hv))&&(b9 gc 2080 2145 8 Hw)))&&((((b9 gc 32 33 8 Hx)&&(b9 gc js 0x23862 8 Hz))&&(b9 gq 2080 2208 8 Ib))&&(b9 gq js 0x208a2 8 Id)))&&(((((((b9 gq js 0x218a3 8 Ie)&&(b9 gq 32 33 8 If))&&(b9 gq 32 33 8 Ig))&&(b9 gq 32 33 8 Ih))&&((((b9 gq gn tz 8 Ii)&&(b9 ia 32 32 8 Il))&&(b9 ia 32 32 8 Im))&&(b9 ia 2080 2145 8 In)))&&((((b9 gl 2080 2080 10 Ip)&&(b9 gl 2080 2145 10 Iq))&&(b9 ib 32 32 9 Ir))&&(b9 ib 32 32 9 Is)))&&((((b9 ib 32 32 9 It)&&(b9 ib 32 32 9 Ns))&&(b9 ib gn 0x248638e2 9 Nt))&&(b9 gu 32 32 9 Iv))))&&(((((((b9 gu 32 33 9 Iw)&&(b9 gu il 0x8a3862 9 Nq))&&(b9 gu gn 0x23862922 9 Nr))&&(b9 gl 2080 2080 10 Ix))&&((((b9 gl 2080 2080 10 Iy)&&(b9 gl 32 33 10 Iz))&&(b9 gl 32 33 10 Ja))&&(b9 gl 32 32 10 Jb)))&&((((b9 gl 32 33 10 Jc)&&(b9 gl gj 0x8628a4924924924864 10 Jd))&&(b9 gr 32 33 9 Je))&&(b9 gr 32 33 9 Jf)))&&((((b9 gr 32 33 9 Jg)&&(b9 gr 32 33 9 Jh))&&(b9 gr il 0x8a4924 9 Ji))&&(b9 ie il 0x8628a2 8 Jk))))&&(((((((b9 ga gj 0x8618618638e3861863 9 Jm)&&(b9 gp ur uq 12 Nj))&&(b9 gp ii 0x9228629a3 12 Nz))&&(b9 gp ii 0x9228628e6 12 Oe))&&((((b9 gp 32 33 12 Oj)&&(b9 gp jp 0x9258e18a39e1 12 Ok))&&(b9 gp gj 0x8628a38e59679e18e3 12 Ol))&&(b9 b4 gn 0x238a28e3 14 Jv)))&&((((b9 ij 32 32 11 Ni)&&(b9 ij gn 0x248e3922 11 Ny))&&(b9 ij pe 0x9a49249218629a6 11 Od))&&(b9 ij ii 0x9a4921862 11 Oh)))&&((((b9 ij 0x20820820820820820 0x249249249218628a6 11 Oi)&&(b9 b4 nd 0x279a38a28a3 14 Jx))&&(b9 gr jp 0x9659659638a2 10 Jz))&&(b9 ie 32 33 9 Kk))))=AC:=by decide +kernel
abbrev dV:=I f1
abbrev uC:=G f1
abbrev uD:=H f1
abbrev dX:=F f1
lemma f2:((((((((((b9 ie il 0x8e18a2 9 Kl)&&(b9 ie js 0x228a2 9 Km))&&(b9 ie 32 33 9 Kn))&&(b9 ie il 0x8a2923 9 Ko))&&((((b9 b4 nd 0x249228e38e3 14 Kd)&&(b9 b4 gn 0x238e38a2 14 Kf))&&(b9 ix 32 32 11 Nk))&&(b9 ix gn 0x238a48a2 11 Oa)))&&((((b9 ix 0x20820820820820 0x229228a1924926 11 Ob)&&(b9 b4 jp 0x9e38e28a59a3 14 Kh))&&(b9 b4 gn ty 14 Kj))&&(b9 b4 tm tk 14 Kq)))&&((((b9 iq 2080 2273 8 Np)&&(b9 iq 2080 2209 8 Oc))&&(b9 iq il 0x8618a2 8 Of))&&(b9 iq gn tz 8 Og)))&&(((((((b9 fz 32 33 10 Ks)&&(b9 fz 32 33 10 Kt))&&(b9 fz 32 33 10 Ku))&&(b9 fz 32 33 10 Kv))&&((((b9 fz 32 33 10 Kw)&&(b9 fz ii 0x862962964 10 Kx))&&(b9 fz 32 33 10 Ky))&&(b9 fz 32 33 10 Kz)))&&((((b9 fz 32 33 10 La)&&(b9 fz 32 33 10 Lb))&&(b9 fz 32 33 10 Lc))&&(b9 gx gn 0x218a28a0 8 Ld)))&&((((b9 fz il 0x8a1862 10 Lg)&&(b9 fz 2080 2080 10 Lj))&&(b9 fz 2080 2080 10 Ll))&&(b9 fz 32 32 10 Lm))))&&(((((((b9 fz 32 32 10 Ln)&&(b9 fz gn 0x218a28a4 10 Lo))&&(b9 gx 32 32 9 Lp))&&(b9 gx 32 32 9 Lr))&&((((b9 gx 32 32 9 Lt)&&(b9 gx js 0x22922 9 Lu))&&(b9 fz 32 32 10 Lv))&&(b9 fz pe 0x8e39249228a28a4 10 Lw)))&&((((b9 ic 2080 2145 11 Lx)&&(b9 ic 2080 2145 11 Ly))&&(b9 gz 32 33 10 Lz))&&(b9 gz 32 33 10 Ma)))&&((((b9 gz 32 33 10 Mb)&&(b9 gz 32 34 10 Mc))&&(b9 gz 32 33 10 Md))&&(b9 gz ii 0x8a58a2923 10 Me))))&&(((((((b9 ic 2080 2082 11 Mf)&&(b9 ic 2080 2210 11 Mg))&&(b9 iv gn 0x229238e2 9 Mh))&&(b9 iv 32 33 9 Mi))&&((((b9 iv js 0x228a2 9 Mj)&&(b9 iv 32 33 9 Mk))&&(b9 iv gn 0x228a48e3 9 Ml))&&(b9 gb 2080 2080 10 Mm)))&&((((b9 gb 32 33 10 Mn)&&(b9 gb 32 33 10 Mo))&&(b9 gb 32 33 10 Mp))&&(b9 gb 32 34 10 Mq)))&&((((b9 gb 32 33 10 Mr)&&(b9 gb nd 0x218a58a5925 10 Ms))&&(b9 gb 2080 2080 10 Mt))&&(b9 gb 2080 2145 10 Mu))))=AC:=by decide +kernel
abbrev dZ:=I f2
abbrev eA:=G f2
abbrev eB:=H f2
abbrev iO:=F f2
lemma x8:(((((b9 gb 32 33 10 Mv)&&(b9 gb 32 33 10 Mw))&&((b9 gb 32 32 10 Mx)&&((b9 gb 32 32 10 My)&&(b9 gc 32 32 9 Mz))))&&((b9 gc 32 32 9 Na)&&((b9 gc 2080 2145 9 Nc)&&(b9 gb 32 32 10 Nd))))&&((b9 gb gj 0x8619249629238a1924 10 Nf)&&((b9 ic jp 0x9a08e58a3965 11 Ng)&&(b9 b4 fy qb 14 Nh))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((b3 jh rz 20768 kz 0 0 5 [] Sv a3)&&((b3 tb 13019185152 17515462656 kz 0 0 5 [] Sw a3)&&(b3 jt 6442454036 51539607970 jb il 0x861861 7 [] Rj a3)))&&((((b3 rd 33554496 83886464 255 0 0 4 [] Rk dr)&&(b3 jm 6476070912 17515438080 kz 32 34 7 [] Rl dv))&&(b3 qu 395328 8392704 255 0 0 4 [] Rm dp))&&(b3 3380 3092 288 255 0 0 4 [] Rn dn)))&&((((b3 jh rz 20768 kz 32 33 6 [] Ro dn)&&(b3 jz 570621972 335568930 jb 32 35 8 [] Rp dv))&&(b3 og 2181300224 1091043328 511 0 0 4 [] Rx dp))&&(b3 ga oc nn gw ii tj 10 [] Rq en)))&&((((b3 ga oc nn gw ii tj 10 [fr] Rr eh)&&(b3 rj 6476005440 1157628288 kz 32 33 6 [] Rs dr))&&(b3 iw 6442713093 1075314690 kz 0 0 7 [] Rt el))&&(b3 jr 570621969 285224994 jb 2080 2211 8 [] Ru eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((b3 ga oc nn gw gn 0x218628e2 10 [ft,fr] Rv dy)&&((b3 ga oc nn gw ii 0x9618a18a2 10 [63,ft,fr] Rw ek)&&(b3 td 6442516501 18253639682 jb 32 35 8 [] Ho dv)))&&((((b3 gy px oq fx 32 32 9 [] Hp ei)&&(b3 lu tu ti jb 2080 2275 8 [] Hq dz))&&(b3 gy px oq fx 32 32 9 [fr] Hr dz))&&(b3 jg 2147876864 35442405376 0x3ffff 2080 2210 7 [] Hs dt)))&&((b3 gy px oq fx 32 33 9 [63,fr] Ht ed)&&((b3 gy px oq fx 32 33 9 [63,gg,fr] Nn ep)&&(b3 pt 6442451013 1073770882 it 32 32 6 [] Hu a3))))&&((((b3 gc mw mm fx il 0x8618e3 8 [fo] Hv dq)&&(b3 gc mw mm fx 2080 2145 8 [fo,fq] Hw dm))&&(b3 gc mw mm fx 32 33 8 [fo,fu,fq] Hx dx))&&(b3 13634868 3092 13631776 kz 0 0 4 [] Hy a3)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma y3:(((((b3 gc mw mm fx js 0x23862 8 [fr,fo,fu,fq,fv] Hz a3)&&(b3 uh 570427396 77070754 mz 32 32 7 [] Ia dn))&&((b3 gq mv mh gm 2080 2208 8 [] Ib ea)&&((b3 ua 671547392 299929600 it 0 0 7 [] Ic ea)&&(b3 gq mv mh gm js 0x208a2 8 [fs] Id dq))))&&((b3 gq mv mh gm js 0x218a3 8 [fq,fs] Ie dm)&&((b3 gq mv mh gm 32 33 8 [fu,fq,fs] If dx)&&(b3 gq mv mh gm 32 33 8 [fr,fu,fq,fs] Ig ds))))&&((b3 gq mv mh gm 32 33 8 [gk,fr,fu,fq,fs] Ih dr)&&((b3 gq mv mh gm gn tz 8 [gk,fr,fo,fu,fq,fs] Ii a3)&&(b3 lq 2718302208 35459182592 it gn 0x218638e3 8 [] Ij dp))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((b3 ke 7013007365 35517394978 fx il 0x8a3822 9 [] Ik dn)&&(b3 ia tn s6 it 32 32 8 [fo] Il eu))&&(b3 ia tn s6 it 32 32 8 [fo,fs] Im ed))&&(b3 ia tn s6 it 2080 2145 8 [fo,fq,fs] In dp))&&((((b3 kr 7013269504 35527356416 gm 32 32 9 [] Io dp)&&(b3 gl lf kt fw 2080 2080 10 [] Ip dr))&&(b3 gl lf kt fw 2080 2145 10 [fo] Iq ea))&&(b3 ib pw ox fx 32 32 9 [] Ir em)))&&((((b3 ib pw ox fx 32 32 9 [fs] Is ef)&&(b3 ib pw ox fx 32 32 9 [fo,fs] It dz))&&(b3 ry rz 29090 it 32 32 7 [] Iu dn))&&(b3 ib pw ox fx 32 32 9 [fo,fq,fs] Ns dy)))&&((((b3 ib pw ox fx gn 0x248638e2 9 [fo,fu,fq,fs] Nt dn)&&(b3 gu rk qm fx 32 32 9 [] Iv em))&&(b3 gu rk qm fx 32 33 9 [fq,fs] Iw dy))&&(b3 gu rk qm fx il 0x8a3862 9 [fu,fq,fs] Nq ef)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((b3 gu rk qm fx gn 0x23862922 9 [fo,fu,fq,fs] Nr dn)&&(b3 gl lf kt fw 2080 2080 10 [fo,fs] Ix dq))&&(b3 gl lf kt fw 2080 2080 10 [fo,fq,fs] Iy dm))&&(b3 gl lf kt fw 32 33 10 [fo,fu,fq,fs] Iz ec))&&((((b3 gl lf kt fw 32 33 10 [ft,fo,fu,fq,fs] Ja ds)&&(b3 gl lf kt fw 32 32 10 [gk,ft,fo,fu,fq,fs] Jb dn))&&(b3 gl lf kt fw 32 33 10 [63,gk,ft,fo,fu,fq,fs] Jc dp))&&(b3 gr od ny kp 32 33 9 [] Je eo)))&&((((b3 gr od ny kp 32 33 9 [fo] Jf et)&&(b3 gr od ny kp 32 33 9 [fo,fv] Jg dt))&&(b3 gr od ny kp 32 33 9 [fo,fu,fv] Jh ed))&&(b3 187245 rz 54056 it 32 32 6 [] Jj a3)))&&((((b3 ln tp s7 fx 2080 2144 8 [] Nw dm)&&(b3 ln tp s7 fx il 0x8628a0 8 [fu] Nx a3))&&(b3 ie pn qi gm il 0x8628a2 8 [] Jk dp))&&(b3 ga oc nn gw gj 0x8618618638e3861863 9 [] Jm a3)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((b3 gp ld lm gi ur uq 12 [] Nj eo)&&((b3 gp ld lm gi 32 33 12 [fo,fq,fv] Oj dt)&&(b3 ta 13019120640 17522754304 mz 0 0 6 [] Jn du)))&&((((b3 11980845 393221 11587624 mz 32 32 6 [] Jo dn)&&(b3 uf 671481856 27299840 kz 0 0 6 [] Jp dp))&&(b3 sr 13555992580 34438382376 0x3fffffffffffff js 0x21860 8 [] Jq du))&&(b3 nl 2718108736 52898574464 gw gn 0x228a28a2 9 [] Js dm)))&&((b3 rt 570558533 83915170 fx gn 0x228628a2 9 [] Jt dn)&&((b3 uj 570558529 16789666 jb js 0x218e3 8 [] Ls er)&&(b3 lj tq sp lx 32 32 9 [] Nu dv))))&&((((b3 lj tq sp lx 32 32 9 [fv] Nv ds)&&(b3 sg 2718367744 52911681536 gm il 0x8a5962 10 [] Jy dt))&&(b3 jv tv sn gh 32 32 11 [] Nl dt))&&(b3 s8 12885165141 18260951816 gw il 0x8e38a2 10 [] Ju eg)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((b3 jw 2147748945 52626456738 fx il 0x8e28a2 9 [] Jw dx)&&(b3 ij rp ra fw 32 32 11 [] Ni dt))&&(b3 ij rp ra fw gn 0x248e3922 11 [gg] Ny eh))&&(b3 ie pn qi gm 32 33 9 [] Kk ef))&&((((b3 ie pn qi gm il 0x8e18a2 9 [fo] Kl em)&&(b3 ie pn qi gm js 0x228a2 9 [fo,fs] Km dy))&&(b3 ie pn qi gm 32 33 9 [fo,fu,fs] Kn dz))&&(b3 uc 570884113 298332194 fx js 0x218a2 10 [] Ke ej)))&&((((b3 ix tw so gh 32 32 11 [] Nk dt)&&(b3 ix tw so gh gn 0x238a48a2 11 [gg] Oa en))&&(b3 qo 13019185173 18605985800 fx js 0x238a2 10 [] Kg es))&&(b3 ou 7013009477 35517395362 gh 32 32 11 [] Ki dn)))&&((((b3 se 6442912853 52627534242 qa 32 32 12 [] Kp dm)&&(b3 oy 4295230549 18258854144 it 0 0 6 [] Kr a3))&&(b3 iq rl qr gw 2080 2273 8 [] Np dq))&&(b3 iq rl qr gw 2080 2209 8 [fq] Oc dm)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((b3 iq rl qr gw il 0x8618a2 8 [fu,fq] Of dr)&&(b3 iq rl qr gw gn tz 8 [fo,fu,fq] Og a3))&&(b3 fz iu im gf 32 33 10 [] Ks ey))&&(b3 fz iu im gf 32 33 10 [ft] Kt el))&&((((b3 fz iu im gf 32 33 10 [ft,fr] Ku eb)&&(b3 fz iu im gf 32 33 10 [gk,ft,fr] Kv er))&&(b3 fz iu im gf 32 33 10 [4032,gk,ft,fr] Kw ef))&&(b3 fz iu im gf 32 33 10 [fo] Ky ej)))&&((((b3 fz iu im gf 32 33 10 [ft,fo] Kz fc)&&(b3 fz iu im gf 32 33 10 [ft,fr,fo] La dv))&&(b3 fz iu im gf 32 33 10 [gk,ft,fr,fo] Lb fb))&&(b3 fz iu im gf 32 33 10 [4032,gk,ft,fr,fo] Lc ex)))&&((((b3 gx py os fx gn 0x218a28a0 8 [] Ld a3)&&(b3 ub 536874069 352321824 it 32 33 6 [] Le ee))&&(b3 220533 199765 20768 mz js 0x228a0 7 [] Lh dn))&&(b3 jq uk uo fx il 0x8628a2 9 [] Li dn)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((b3 fz iu im gf 2080 2080 10 [fo,fv] Lj ea)&&(b3 ud 570625105 285225122 fx gn ty 9 [] Lk ec))&&(b3 fz iu im gf 2080 2080 10 [fo,fv,fs] Ll dq))&&(b3 fz iu im gf 32 32 10 [fo,fq,fv,fs] Lm dn))&&((((b3 fz iu im gf 32 32 10 [63,fo,fq,fv,fs] Ln dx)&&(b3 gx py os fx 32 32 9 [] Lp eb))&&(b3 s9 12884967445 18253664264 jb 32 32 8 [] Lq eg))&&(b3 gx py os fx 32 32 9 [fo] Lr fd)))&&((((b3 gx py os fx 32 32 9 [fo,fq,fs] Lt dv)&&(b3 fz iu im gf 32 32 10 [63,4032,fr,fo,fq,fv,fs] Lv ds))&&(b3 ic pv pd ik 2080 2145 11 [] Lx dr))&&(b3 ic pv pd ik 2080 2145 11 [fo] Ly dw)))&&((((b3 gz oe nz gh 32 33 10 [] Lz ev)&&(b3 gz oe nz gh 32 33 10 [ft] Ma ez))&&(b3 gz oe nz gh 32 33 10 [4032,ft] Mb dz))&&(b3 gz oe nz gh 32 34 10 [63,4032,ft] Mc ei)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((b3 gz oe nz gh 32 33 10 [63,4032,ft,fr] Md ed)&&(b3 gz oe nz gh ii 0x8a58a2923 10 [63,4032,gg,ft,fr] Me dq))&&(b3 ic pv pd ik 2080 2082 11 [fo,fv] Mf dq))&&(b3 ic pv pd ik 2080 2210 11 [fo,fq,fv] Mg dm))&&((((b3 iv qx ro fx gn 0x229238e2 9 [] Mh ef)&&(b3 iv qx ro fx 32 33 9 [fo] Mi em))&&(b3 iv qx ro fx js 0x228a2 9 [fo,fs] Mj dy))&&(b3 iv qx ro fx 32 33 9 [fo,fu,fs] Mk dz)))&&((((b3 gb jf ja fw 2080 2080 10 [] Mm dr)&&(b3 gb jf ja fw 32 33 10 [fo] Mn ev))&&(b3 gb jf ja fw 32 33 10 [ft,fo] Mo ei))&&(b3 gb jf ja fw 32 33 10 [ft,fr,fo] Mp dz)))&&((((b3 gb jf ja fw 32 34 10 [63,ft,fr,fo] Mq ep)&&(b3 gb jf ja fw 32 33 10 [63,gk,ft,fr,fo] Mr ed))&&(b3 gb jf ja fw 2080 2080 10 [fo,fq] Mt dw))&&(b3 gb jf ja fw 2080 2145 10 [fo,fq,fv] Mu dm)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma E6:(((((b3 gb jf ja fw 32 33 10 [fo,fu,fq,fv] Mv ec)&&(b3 gb jf ja fw 32 33 10 [ft,fo,fu,fq,fv] Mw dx))&&((b3 gb jf ja fw 32 32 10 [ft,fr,fo,fu,fq,fv] Mx ds)&&(b3 gb jf ja fw 32 32 10 [gk,ft,fr,fo,fu,fq,fv] My dp)))&&((b3 gc mw mm fx 32 32 9 [fo,fv] Mz dz)&&(b3 gc mw mm fx 32 32 9 [] Na dm)))&&((b3 lu tu ti jb 0 0 7 [] Nb dn)&&(b3 gb jf ja fw 32 32 10 [gk,gg,ft,fr,fo,fu,fq,fv] Nd dn)))=AC:=by decide +kernel
lemma A7:d4 jh 5:=A9 (O (I fS)) a8 (O (I r5))
lemma Ep:d4 ju 5:=d8 (Z (O (I fT)) (b8 A7))
lemma Sx:d4 sf 5:=d8 (Z (N (I fT)) (b8 Ep))
lemma Z4:d4 pu 5:=d8 (Z (O (G fT)) (b8 A7))
lemma Sy:d4 te 5:=d8 (Z (N (G fT)) (b8 Z4))
lemma o9:d4 jy 5:=d8 (Z (O (H fT)) (b8 (A9 (N (I fS)) a8 (O (N (I r5))))))
lemma Eg:d4 ir 5:=d8 (Z (N (H fT)) (b8 o9))
lemma Rz:d4 sw 5:=d8 (Z (O (F fT)) (b8 o9))
lemma K6:d4 jt 7:=A9 (O (G fS)) (J Sx (J Sy (J Eg (J Rz a8)))) (N (N (I r5)))
lemma Sa:d4 ng 7:=d8 (Z (N (F fT)) (b8 K6))
lemma Q7:d4 kh 7:=d8 (Z (O (I eV)) (b8 K6))
lemma Q8:d4 nt 7:=d8 (Z (N (I eV)) (b8 Q7))
lemma Eh:V rd dr 4:=g6 (N (G fS)) a8 (I (G r5))
lemma Sb:V um dw 4:=Z (O (G eV)) Eh
lemma A5:V jm dv 7:=g6 (O (H fS)) (J (a9 iN Sb) a8) (G (G r5))
lemma Sc:V ir en 7:=Z (O (H eV)) A5
lemma Q9:V qu dp 4:=g6 (N (H fS)) a8 (H (G r5))
lemma R0:V 3380 dn 4:=g6 (O (F fS)) a8 (F (G r5))
lemma R1:V 2405 dn 4:=Z (N (H eV)) R0
lemma t4:V jh dn 6:=g6 (N (F fS)) (J R1 a8) (I (H r5))
lemma y5:V jz dv 8:=g6 (O (I fU)) (J (a9 iN Sb) a8) (G (H r5))
lemma Z3:V og dp 4:=g6 (N (I fU)) a8 (H (H r5))
lemma Em:V qk dm 4:=Z (N (I gT)) (Z (O (I gT)) Z3)
lemma Sd:V s4 dm 4:=Z (N (G gT)) R0
lemma R2:d4 lc 7:=d8 (Z (O (H gT)) (b8 Q7))
lemma D0:d4 kk 7:=d8 (Z (N (H gT)) (b8 R2))
lemma Se:d4 si 7:=d8 (Z (O (F gT)) (b8 D0))
lemma Sf:d4 nh 7:=d8 (Z (N (F gT)) (b8 D0))
lemma Sg:V mx eh 7:=Z (O (I gU)) A5
lemma Sq:V s5 dm 4:=Z (N (G gU)) Sd
lemma Sh:d4 ug 7:=d8 (Z (N (H gU)) (b8 R2))
lemma Si:d4 ph 7:=d8 (Z (O (F gU)) (b8 Sh))
lemma Sj:V rj dr 6:=g6 (O (G fU)) (J Eh a8) (G (F r5))
lemma A6:V io dp 6:=Z (N (F gU)) Sj
lemma E9:V jn dq 6:=Z (O (I fV)) A6
lemma y6:V jk dm 6:=Z (N (I fV)) E9
lemma Z1:V ir dm 6:=Z (O (G fV)) y6
lemma Ei:V mu dq 4:=Z (N (G fV)) R1
lemma R3:V iw el 7:=g6 (N (G fU)) a8 (H (F r5))
lemma Ej:V km dy 7:=Z (O (H fV)) R3
lemma Sk:V 200753 dr 4:=Z (O (F fV)) Q9
lemma Pg:d4 jc 5:=d8 (Z (N (F fV)) (b8 o9))
lemma u8:V jr eb 8:=g6 (O (H fU)) (J (a9 (O (I vR)) Sk) (J (d6 4027 Pg) a8)) (F (F r5))
lemma Sl:V ll ek 7:=Z (N (H vR)) R3
lemma Z2:d4 lw 5:=d8 (Z (O (I fW)) (b8 o9))
lemma R4:d4 kc 5:=d8 (Z (N (I fW)) (b8 Z2))
lemma Sm:d4 ko 5:=d8 (Z (O (G fW)) (b8 R4))
lemma Sn:d4 sj 5:=d8 (Z (N (G fW)) (b8 o9))
lemma So:d4 iy 7:=d8 (Z (O (H fW)) (b8 D0))
lemma Sp:d4 mg 5:=d8 (Z (N (H fW)) (b8 R4))
lemma u9:V ji dp 4:=Z (O (F fW)) Eh
lemma Ek:V ts ee 4:=Z (N (F fW)) u9
lemma El:V rv dm 4:=Z (O (I fX)) Ek
lemma Sr:V sk dm 4:=Z (O (G fX)) u9
lemma Ss:V ue dm 4:=Z (O (H fX)) Q9
lemma R5:V nm dm 6:=Z (O (F fX)) t4
lemma En:V mx dm 6:=Z (O (I eR)) y6
lemma Eo:V ll dm 6:=Z (N (I eR)) R5
set_option maxHeartbeats 0 in
lemma vN:b3 ga oc nn gw gj 0x8e38e39659659658a4 10 [63,4032,ft,fr] Ry dm=AC:=by decide +kernel
lemma r4:V ga dm 10:=m2 (d0 fr (N (I eW)) (c5 (c4 iE (I (I dV))) (J (d6 3935 Sa) (J (d6 3935 Q8) (J Sc (J (Z (O (F eV)) y5) (J (Z (N (F eV)) y5) (J (a9 dW Em) a8)))))) (F (H r5))) (c9 (O (G eW)) (d0 ft (N (F eR)) (c5 (c4 iE (G (I dV))) (J (d6 3951 Se) (J (d6 3951 Sf) (J Sg (J (Z (N (I gU)) y5) (J (Z (O (G gU)) y5) (J (a9 eG Sq) a8)))))) (I (F r5))) (c9 (O (I eW)) (d0 63 (N (H eR)) (c5 (c4 iE (H (I dV))) (J (d6 3966 Si) (J (a9 dP Z1) (J (Z (N (H fV)) Ej) (J (Z (N (I vR)) u8) (J (Z (O (G vR)) u8) a8))))) (O (I t0))) (c9 (O (F eR)) (d0 4032 (N (G eR)) (c5 (c4 iE (F (I dV))) (J (d6 3965 K6) (J (d6 3965 Q8) (J (Z (O (H vR)) u8) (J Sl (J (Z (O (F vR)) u8) (J (a9 dR Em) a8)))))) (O (N (I t0)))) (c9 (O (H eR)) (c5 (c4 iE (I (G dV))) (J (d6 3967 Sm) (J (d6 3967 So) (J El (J (Z (N (I fX)) Ei) (J Sq (J Sr (J (Z (N (G fX)) Q9) (J (Z (N (H fX)) Ss) (J (Z (N (F fX)) R5) (J En (J Z1 (J Eo a8)))))))))))) vN)))))))))
lemma W1:V ga dx 10:=Z (N (G eW)) r4
lemma W2:V ga ec 10:=Z (O (F eW)) r4
lemma W3:V oz dq 4:=Z (O (H eS)) Ei
lemma Om:V tr dr 4:=Z (N (H eS)) R0
lemma J5:V kn dq 4:=Z (O (F eS)) Om
lemma On:V lu dz 8:=g6 (O (F fU)) (J (a9 gV W3) (J (a9 gV J5) a8)) (G (G t0))
lemma Da:V ql dm 4:=Z (O (I gW)) Sr
lemma x9:V jg dt 7:=g6 (N (F fU)) (J (a9 vZ Da) (J (a9 wH u9) a8)) (F (G t0))
lemma Oo:V tf ed 7:=Z (N (G gW)) x9
lemma G6:d4 jl 5:=d8 (Z (O (H gW)) (b8 o9))
lemma Rg:V tf ep 7:=Z (O (F gW)) x9
set_option maxHeartbeats 0 in
lemma cV:b3 gy px oq fx gn 0x229248e3 9 [63,gk,gg,fr] No dq=AC:=by decide +kernel
lemma Op:V gy dq 9:=m2 (d0 fr tT (c5 (c4 uU (G (G dV))) (J (Z (N (G eS)) (g6 (N (H fU)) (J (a9 iN (Z (O (G eS)) u9)) a8) (N (N (I t0))))) a8) (I (G t0))) (c9 (O (G eW)) (d0 63 vC (c5 (c4 uU (H (G dV))) (J On a8) (H (G t0))) (c9 (O (H eC)) (d0 gg vI (c5 (c4 uU (F (G dV))) (J Oo a8) (O (H t0))) (c9 (O (G eC)) (d0 gk (N (F gW)) (c5 (c4 uU (I (H dV))) (J Rg a8) (O (N (H t0)))) (c9 (O (I eC)) (c5 (c4 uU (G (H dV))) (J (d6 3839 o9) (J (d6 3839 G6) (J J5 (J W3 (J (Z (N (H gW)) t4) a8))))) cV)))))))))
lemma J6:V gc dw 9:=Z (O (F eC)) Op
lemma O9:V gc dr 9:=Z (N (F eC)) J6
lemma Db:d4 pt 6:=A9 (O (I fY)) (J Z4 a8) (N (N (H t0)))
lemma J7:d4 mt 6:=d8 (Z (O (I uJ)) (b8 Db))
lemma W4:V pc dm 6:=Z (O (F uJ)) y6
lemma W5:V iz dm 6:=Z (N (F uJ)) E9
lemma Oq:V iz dx 6:=Z (O (I eD)) A6
lemma W6:d4 iz 5:=d8 (Z (N (I eD)) (b8 o9))
lemma Dc:d4 ut 4:=d8 (Z (O (G eD)) (b8 (A9 (N (I fY)) a8 (F (F t0)))))
lemma Os:d4 5058579 4:=d8 (Z (N (G eD)) (b8 Dc))
lemma W7:d4 gc 8:=d8 (m2 (d0 fo eH (E7 [] (Su (by decide) (O9))) (c9 dQ (d0 fq eI (c5 (c4 gX (H (H dV))) (J J5 (J W3 (J (d6 3839 J7) (J (d6 3839 (d8 (Z (N (H uJ)) (b8 (d8 (Z (O (H uJ)) (b8 (d8 (Z (N (G uJ)) (b8 (d8 (Z (O (G uJ)) (b8 (d8 (Z (N (I uJ)) (b8 Db)))))))))))))))) a8)))) (I (F t0))) (c9 tP (d0 fu eJ (c5 (c4 gX (F (H dV))) (J W4 (J W5 a8)) (G (F t0))) (c9 (N (I wM)) (d0 fr gY (c5 (c4 gX (I (F dV))) (J Oq a8) (H (F t0))) (c9 (N (F eD)) (d0 fv gZ (E7 [fr,fo,fu,fq] (Su (by decide) (J6))) (c9 (N (H eD)) (c5 (c4 gX (G (F dV))) (J (b8 W6) (J (b8 J7) (J (b8 Os) a8))) (O (I y3))))))))))))))
lemma A4:V jc dn 6:=Z (O (F wM)) A6
lemma W8:V ko dn 6:=Z (N (F wM)) A4
lemma Dd:V tx ea 7:=Z (O (I uK)) (g6 (O (G fY)) (J W8 a8) (N (I y3)))
lemma W9:d4 iw 5:=d8 (Z (N (I uK)) (b8 Z4))
lemma De:V lp dn 7:=Z (O (G uK)) (g6 (N (G fY)) a8 (O (N (G y3))))
lemma Df:V qn dp 4:=Z (O (H uK)) u9
lemma X0:d4 ov 5:=d8 (Z (N (H uK)) (b8 o9))
lemma Ot:V jl ds 6:=Z (N (F uK)) A4
lemma Dg:V iw dr 6:=Z (O (I iP)) t4
lemma J8:d4 gq 8:=d8 (m2 (d0 fs vK (c5 (c4 eK (H (F dV))) (J Dd (J (d6 2047 G6) a8)) (O (G y3))) (c9 vL (d0 fq eI (c5 (c4 eK (F (F dV))) (J (d6 3839 W9) (J (d6 3839 o9) (J (Z (N (G uK)) De) a8))) (N (N (G y3)))) (c9 (O (F iP)) (d0 fu eJ (c5 (c4 eK (I (I uC))) (J Da (J (d6 3967 X0) (J (d6 3967 J7) a8))) (O (H y3))) (c9 (N (H iP)) (d0 fr gY (c5 (c4 eK (G (I uC))) (J (d6 4063 J7) a8) (O (N (H y3)))) (c9 (O (H iP)) (d0 gk hE (c5 (c4 eK (H (I uC))) (J Ot a8) (N (N (H y3)))) (c9 (N (G iP)) (d0 fo eH (c5 (c4 eK (F (I uC))) (J Dg a8) (O (F y3))) (c9 (N (I iP)) (c5 (c4 eK (I (G uC))) (J (b8 W9) (J (b8 X0) (J (b8 o9) (J (b8 G6) (J (b8 J7) a8))))) (O (N (F y3)))))))))))))))))
lemma Ou:d4 mi 5:=d8 (Z (N (I eX)) (b8 Z2))
lemma P0:d4 pk 5:=d8 (Z (O (G eX)) (b8 o9))
lemma P1:V ma dn 6:=Z (N (G eX)) A4
lemma J9:V po dp 4:=Z (O (H eX)) u9
lemma P2:V pl dp 6:=Z (N (H eX)) A4
lemma P3:V nq dp 6:=Z (O (F eX)) A6
lemma K0:V lq dp 8:=g6 (O (H fY)) (J Df (J u9 (J J9 (J P2 (J P3 a8))))) (N (N (F y3)))
lemma Ov:V km dn 6:=Z (O (I eE)) t4
lemma Ow:V ke dn 9:=g6 (N (H fY)) (J P1 (J (Z (N (F eX)) K0) (J (d6 4094 G6) (J Ov a8)))) (I (I p9))
lemma Ox:V np ed 7:=Z (N (H eE)) x9
lemma G7:V ia dp 8:=m2 (d0 fo vJ (E7 [] (a9 (N (G eE)) (Z (O (G eE)) K0))) (c9 dQ (d0 fs (O (I dT)) (c5 (c4 vD (G (G uC))) (J (Z (O (H eE)) x9) a8) (G (I p9))) (c9 fE (d0 fq (O hH) (c5 (c4 vD (H (G uC))) (J Ox a8) (H (I p9))) (c9 (N hH) (c5 (c4 vD (F (G uC))) (J A6 (J P3 a8)) (F (I p9)))))))))
lemma Oy:V kf ea 8:=Z (O (H dT)) G7
lemma Dh:V qj dm 8:=Z (N (H dT)) K0
lemma Oz:V jx ea 8:=Z (O (F dT)) Dh
lemma Pa:V je ef 8:=Z (O (I dU)) y5
lemma Pb:V ry dn 7:=g6 (N (F fY)) (J t4 a8) (H (H p9))
lemma Di:d4 md 7:=d8 (Z (O (G dU)) (b8 K6))
lemma Dp:V jx ds 8:=Z (N (G dU)) G7
lemma Y7:V ow dm 8:=Z (O (H dU)) Dp
lemma Dj:V gu dq 9:=Z (N (G iQ)) (m2 (d0 fs hJ (c5 (c4 uV (H (H uC))) (J (a9 hQ Oz) a8) (F (G p9))) (c9 vL (d0 fo fF (c5 (c4 uV (F (H uC))) (J Pa a8) (I (H p9))) (c9 (N (I iQ)) (d0 fq fG (c5 (c4 uV (I (F uC))) (J (Z (N (I dU)) y5) a8) (G (H p9))) (c9 (N hH) (d0 fu fH (c5 (c4 uV (G (F uC))) (J (a9 dP Y7) a8) (F (H p9))) (c9 (O (F dU)) (c5 (c4 uV (H (F uC))) (J t4 (J (d6 4094 G6) (J (d6 4094 X0) (J (d6 4094 Di) (J R1 a8))))) (I (F p9))))))))))))
lemma Dk:V sc dn 4:=Z (O (H iQ)) u9
lemma Pc:V sy dn 6:=Z (N (H iQ)) A6
lemma Pd:V kf dn 7:=Z (O (F iQ)) De
lemma E8:d4 jj 5:=d8 (Z (N (F iQ)) (b8 Z2))
lemma Pe:V gu dm 9:=Z (N (G iF)) (m2 (d0 fs hJ (c5 (c4 (H wI) (F (F uC))) (J (a9 hQ Oy) a8) (G (F p9))) (c9 vL (d0 fq fG (E7 [fs] (a9 gV Dj)) (c9 (O (F iP)) (d0 fu fH (c5 (c4 (H wI) (I (I uD))) (J Ej a8) (H (F p9))) (c9 (N (H iP)) (d0 fo fF (c5 (c4 (H wI) (G (I uD))) (J (a9 tU Pc) (J (a9 tU Pd) (J (d6 4030 E8) (J (a9 (N iR) Dg) a8)))) (F (F p9))) (c9 (O (G iF)) (c5 (c4 (H wI) (H (I uD))) (J Ov (J Dk (J Pc (J Pd (J (d6 4094 E8) a8))))) (I (I q0))))))))))))
lemma Pf:V lp ds 8:=Z (O (F iF)) K0
lemma X1:d4 io 5:=d8 (Z (O (G fI)) (b8 Sn))
lemma X2:d4 kl 7:=d8 (Z (O (H fI)) (b8 D0))
set_option maxHeartbeats 0 in
lemma bS:b3 gl lf kt fw gj 0x8628a4924924924864 10 [63,gk,gg,ft,fo,fu,fq,fs] Jd a3=AC:=by decide +kernel
lemma X3:d4 ol 10:=d8 (Z (O (F eT)) (b8 (d8 (m2 (d0 fo eH (c5 (c4 fJ (I (H uC))) (J (Z (N (I eE)) Ow) (J (Z (N (G dT)) (g6 (O (F fY)) (J G7 a8) (I (G p9)))) a8)) (G (G p9))) (c9 dQ (d0 fs vK (c5 (c4 fJ (G (H uC))) (J Oy (J Oz a8)) (H (G p9))) (c9 fE (d0 fq eI (c5 (c4 fJ (F (I uD))) (J Dj (J (Z (O (H iF)) Pe) a8)) (G (I q0))) (c9 (N hH) (d0 fu eJ (c5 (c4 fJ (I (G uD))) (J (Z (N (H iF)) Dj) (J Pe a8)) (H (I q0))) (c9 (O (F dU)) (d0 ft (O (H eT)) (c5 (c4 fJ (G (G uD))) (J (Z (N (F iF)) Pf) a8) (F (I q0))) (c9 (N (H eT)) (d0 gk hE (c5 (c4 fJ (H (G uD))) (J Pf a8) (I (G q0))) (c9 (N (G eT)) (d0 63 tV (c5 (c4 fJ (F (G uD))) (J Ow a8) (G (G q0))) (c9 (O (G eT)) (d0 gg (N (F fI)) (c5 (c4 fJ (I (H uD))) (J K0 a8) (H (G q0))) (c9 (O (I eT)) (c5 (c4 fJ (G (H uD))) (J (b8 X0) (J (b8 J8) (J (b8 G6) (J (b8 P0) (J (b8 Pg) (J (b8 (d8 (Z (N (I fI)) (b8 (d8 (Z (O (I fI)) (b8 A7))))))) (J (b8 X1) (J (b8 E8) (J (b8 (d8 (Z (N (G fI)) (b8 A7)))) (J (b8 X2) (J (b8 (d8 (Z (N (H fI)) (b8 D0)))) (J (b8 (d8 (Z (O (F fI)) (b8 J8)))) a8)))))))))))) bS)))))))))))))))))))))
lemma Ph:V 4526097 dp 4:=Z (N (F eT)) Q9
lemma Pi:V kn dp 4:=Z (O (I fK)) Q9
lemma Pj:d4 li 8:=d8 (Z (N (I fK)) (b8 J8))
lemma Dl:d4 kq 8:=d8 (Z (O (G fK)) (b8 Pj))
lemma Pk:V io eo 7:=Z (N (G fK)) A5
lemma Pl:V ky et 7:=Z (O (H fK)) x9
lemma Dm:V qq dt 7:=Z (N (H fK)) x9
set_option maxHeartbeats 0 in
lemma bT:b3 gr od ny kp il 0x8a4924 9 [fo,fu,fq,fv] Ji dp=AC:=by decide +kernel
lemma P4:V gr dp 9:=m2 (d0 fo vJ (c5 (c4 iG (H (H uD))) (J Pk a8) (F (G q0))) (c9 dQ (d0 fv (N (I eP)) (c5 (c4 iG (F (H uD))) (J Pl a8) (I (H q0))) (c9 hU (d0 fu (N (F fK)) (c5 (c4 iG (I (F uD))) (J Dm a8) (G (H q0))) (c9 (O (I eP)) (d0 fq (O hH) (c5 (c4 iG (G (F uD))) (J Oo a8) (H (H q0))) (c9 (O (F fK)) (c5 (c4 iG (H (F uD))) (J Z3 (J J9 (J u9 (J A6 a8)))) bT)))))))))
lemma X4:V lk dp 9:=Z (N (G eP)) P4
lemma Pm:d4 187245 6:=A9 (O (I fZ)) (J A7 a8) (F (H q0))
lemma X5:d4 ku 6:=d8 (Z (O (H eP)) (b8 Pm))
lemma Pn:d4 sx 5:=d8 (Z (N (H eP)) (b8 o9))
lemma Po:d4 sv 6:=d8 (Z (O (F eP)) (b8 Db))
lemma Qf:V nr dm 6:=Z (N (F eP)) y6
lemma Dn:d4 ml 8:=d8 (Z (N (I hV)) (b8 (d8 (m2 (d0 fu eJ (c5 (N (I fZ)) (J (d6 3967 Di) (J Qf a8)) (I (F q0))) (c9 (O (I hV)) (c5 (O (G fZ)) (J (b8 Di) (J (b8 W9) (J (b8 Pn) (J (b8 Po) a8)))) (G (F q0)))))))))
set_option maxHeartbeats 0 in
lemma bU:b3 oa 570884117 366506018 fw ii 0x861921924 10 [] Jl dp=AC:=by decide +kernel
lemma P5:V oa dp 10:=g6 (N (G fZ)) (J (d6 4087 E8) (J (d6 4087 o9) (J (d6 4087 (d8 (Z (O (G hV)) (b8 Dn)))) (J (d6 4087 P0) (J (Z (N (G hV)) G7) (J (g6 (c4 iH (F (F uD))) (J (d6 4087 P0) (J (d6 4087 E8) (J (d6 4087 o9) (J P2 a8)))) (H (F q0))) a8)))))) bU
lemma Do:d4 ob 7:=d8 (Z (N (H hV)) (b8 D0))
lemma P6:d4 jd 7:=d8 (Z (O (F hV)) (b8 Do))
lemma Pp:d4 ga 9:=A9 (c4 iE (I (I dX))) (J Eg (J P6 (J Q8 (J K6 (J Rz (J Sm (J Sn (J Sf (J Sa (J Si (J So (J Se a8)))))))))))) (F (F q0))
lemma cW:b3 gp ld lm gi ii 0x9228629a3 12 [fo] Nz ed=AC:=by decide +kernel
lemma cZ:b3 gp ld lm gi ii 0x9228628e6 12 [fo,fq] Oe et=AC:=by decide +kernel
lemma Dv:V ky dt 7:=Z (O (H eQ)) x9
lemma Q0:V jj dm 6:=Z (N (H eQ)) E9
lemma Dr:V rx dm 4:=Z (O (F eQ)) u9
lemma Du:V lw dm 6:=Z (N (F eQ)) y6
lemma Y6:V mi dm 6:=Z (O (I dY)) E9
set_option maxHeartbeats 0 in
lemma cB:b3 qy 33882133 358117378 gm ii 0x8e39658e2 10 [] Kc dt=AC:=by decide +kernel
lemma Dx:V qy dt 10:=g6 (O (H fZ)) (J Dv (J (a9 vZ Q0) (J (a9 vZ Dr) (J (a9 wH J9) (J (a9 vZ Du) (J (a9 vZ Y6) a8)))))) cB
set_option maxHeartbeats 0 in
lemma dD:b3 gp ld lm gi jp 0x9258e18a39e1 12 [fo,fu,fq,fv] Ok eu=AC:=by decide +kernel
abbrev bD:=k8 gp ld Ol dp
abbrev bO:=x7 gp ld lm gi gj
abbrev Cy:=u4 gi gj 0x8628a38e59679e18e3 12 [fo,fu,fq,fv,fs] gp bD
abbrev Ct:=Cy.flatMap (fun s=>n5 gp gi gj 11 (AC,s))
abbrev Ch:=V8 gp ld lm gi gj 11
set_option maxHeartbeats 0 in
lemma aS:(Ct.take 18).all (Ch)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aT:(Ct.drop 18).all (Ch)=AC:=by decide +kernel
lemma bB:Ct.all (Ch)=AC:=y8 aS aT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:Cy.all (bO 12)=AC:=Ac gp ld lm gi gj 9 Cy (by decide +kernel) bB
lemma P7:V gp dp 12:=m2 (d0 fo vJ (c5 (c4 iI (G (I dX))) (J (d6 4023 J8) (J (d6 4023 Ou) (J (d6 4023 X3) (J (a9 wL J9) (J (a9 wL Ph) (J (a9 wL Pi) (J (a9 wL Df) (J (a9 wL P3) (J (a9 wL P2) (J (a9 wL G7) (J (d6 4023 Dl) (J (a9 wL X4) (J (a9 wL P5) (J (a9 (N (G eE)) O9) a8)))))))))))))) (O (I t1))) (c9 dQ (d0 fq (O hH) (c5 (c4 iI (H (I dX))) (J (d6 3831 J8) (J (d6 3831 o9) (J (a9 iS P4) (J (a9 iS P5) (J (a9 (N (I eQ)) Op) (J Ox a8)))))) cW) (c9 tP (d0 fv (N (I eP)) (c5 (c4 iI (F (I dX))) (J (d6 3063 W6) (J (d6 3063 Dl) (J (a9 iT X4) (J (a9 iT (Z (O (H hV)) P5)) (J (a9 (N (G eQ)) J6) (J Pl a8)))))) cZ) (c9 (O (F dY)) (d0 fu (N (F fK)) (c5 (c4 iI (I (G dX))) (J Dx a8) (O (N (I t1)))) (c9 hW (d0 fs (O (I dT)) (c5 (c4 iI (G (G dX))) (J (d6 2039 X3) (J (a9 fL Df) (J (a9 fL G7) (J (a9 fL X4) (J (a9 fL P5) (J (d6 2039 (d8 (Z (N (I dY)) (b8 W7)))) (J (d6 2039 Po) (J (a9 (N (G dY)) Dd) a8)))))))) dD) (c9 (O (H dY)) (c5 (c4 iI (H (G dX))) (J (d6 4087 W7) (J (d6 4087 J8) (J (d6 4087 X3) (J Ph (J Pi (J P3 (J P2 (J G7 (J (d6 4087 Dl) (J X4 (J P4 (J P5 a8)))))))))))) dE)))))))))))
lemma K1:V kd du 10:=Z (O (I gA)) r4
lemma P8:V nf du 10:=Z (N (I gA)) K1
lemma K2:V mb ds 10:=Z (O (G gA)) P8
lemma X6:V ga ee 10:=Z (N (H gA)) r4
lemma Pq:V ga ea 10:=Z (O (I gB)) r4
lemma Pr:V ga dw 10:=Z (O (H fM)) r4
lemma Ps:d4 ss 6:=d8 (Z (N (I gC)) (b8 X5))
lemma Pt:V ul du 6:=Z (O (G gC)) (g6 (N (F fZ)) a8 (G (G t1)))
lemma Pu:V ku du 7:=Z (O (H gC)) (Z (N (G gC)) Pb)
lemma X7:d4 ot 7:=d8 (Z (N (H gC)) (b8 D0))
lemma Ri:d4 su 6:=d8 (Z (N (F gC)) (b8 X5))
lemma G8:V lh du 10:=Z (N (G gD)) K1
abbrev bC:=k8 lg qs Jr du
abbrev bE:=x7 lg qs sq fw gj
abbrev Cw:=u4 fw gj 0x9248248e48a3924924 11 [] lg bC
abbrev O0:=Cw.flatMap (fun s=>n5 lg fw gj 10 (AC,s))
abbrev N6:=V8 lg qs sq fw gj 10
set_option maxHeartbeats 0 in
lemma aC:(O0.take 14).all (N6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aD:((O0.drop 14).take 8).all (N6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aE:((O0.drop 22).take 24).all (N6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aG:(O0.drop 46).all (N6)=AC:=by decide +kernel
lemma aZ:O0.all (N6)=AC:=y8 aC (j8 aD (j8 aE aG))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bV:Cw.all (bE 11)=AC:=Ac lg qs sq fw gj 8 Cw (by decide +kernel) aZ
lemma X8:V oh dm 11:=Z (O (F gD)) (g6 (O (G uO)) (J (g6 (N (H fZ)) a8 (N (N (I t1)))) (J (Z (O (I gC)) (g6 (O (F fZ)) (J (d6 4094 o9) a8) (I (G t1)))) (J (d6 3583 Ps) (J Pt (J Pu (J (g6 (I uO) (J (d6 3583 (d8 (Z (O (F gC)) (b8 X7)))) (J (d6 3583 Ps) (J (d6 3583 Ri) a8))) (H (G t1))) (J (Z (O (I gD)) Pt) (J (Z (N (I gD)) Pu) (J (d6 3583 (d8 (Z (O (G gD)) (b8 X5)))) (J G8 (J (d6 3583 (d8 (Z (N (H gD)) (b8 (d8 (Z (O (H gD)) (b8 X5))))))) (J (d6 3583 Ri) a8)))))))))))) bV)
lemma Pv:V th dm 4:=Z (N (F gD)) u9
lemma Dq:V qp dq 8:=Z (O (I gE)) Dp
lemma G9:V kx dm 8:=Z (N (I gE)) Dq
lemma X9:V rb dm 8:=Z (O (G gE)) G9
lemma Y0:V my dm 6:=Z (N (G gE)) E9
lemma Y1:V pb dm 6:=Z (O (H gE)) y6
lemma Pw:V mg dm 6:=Z (N (H gE)) y6
lemma Y2:V pa dm 8:=Z (O (F gE)) Dq
lemma Y3:V kv dn 6:=Z (N (F gE)) t4
lemma Px:V rt dn 9:=g6 (H uO) (J W8 (J Y3 (J A4 (J Pb (J P1 a8))))) (O (H t1))
lemma Py:V ju ds 6:=Z (N (I eY)) t4
lemma Ds:V rm dn 4:=Z (O (G eY)) R0
lemma Pz:V rm ds 4:=Z (N (G eY)) Ds
lemma Qy:V pm dr 6:=Z (N (H eY)) R5
lemma Qz:V oj dv 8:=Z (O (I eL)) (g6 (O (F uO)) (J (a9 (O (F eY)) Ek) (J (a9 iU (Z (O (H eY)) Ds)) (J (a9 iU Qy) a8))) (O (N (H t1))))
set_option maxHeartbeats 0 in
lemma cU:b3 jv tv sn gh gj 0x9218618a49249269a2 11 [gg] Nm dm=AC:=by decide +kernel
lemma Y4:V jv dm 11:=m2 (d0 gg (O uQ) (c5 (N (G hX)) (J (g6 (O (G hX)) (J Dv (J (a9 vZ Da) (J (a9 vZ Dr) (J x9 a8)))) (G (F t1))) a8) (H (F t1))) (c9 (N uQ) (c5 (O (H hX)) (J X9 (J Sd (J Ss (J Y0 (J Y1 (J Pw (J R5 (J Y2 (J (g6 (N (G uO)) (J Y1 (J Pw (J Y0 (J Eo (J R5 a8))))) (F (G t1))) (J (Z (O (I eY)) Px) (J (Z (N (G eL)) (m2 (d0 fv (N (I eL)) (c5 (N (F uO)) (J Qz a8) (N (N (H t1)))) (c9 (O (G eL)) (c5 (I hX) (J Dp a8) (I (F t1))))))) (J Eo a8)))))))))))) cU)))
abbrev Hh:=k8 b4 gv Jv fl
abbrev bF:=x7 b4 gv ig fp gn
abbrev dF:List g0:=[⟨0,CE 0x238a28e3 (f4 Hh),Hh⟩]
lemma bW:dF.all (bF 14)=AC:=by decide +kernel
lemma Q5:d4 nx 5:=d8 (Z (N (I gF)) (b8 Sp))
lemma Qa:V jw dx 9:=g6 (O (F hX)) (J Oq (J (Z (N (F eU)) A6) (J (Z (O (I gF)) A6) (J (d6 4063 Q5) a8)))) (I (I q1))
lemma P9:V jw dm 9:=Z (O (G gF)) Qa
lemma Y5:V qz dm 9:=Z (N (G gF)) P9
lemma Dt:V ru dm 9:=Z (O (H gF)) P9
lemma Q1:V kc dm 6:=Z (N (F gF)) Sj
lemma Qb:V mj eh 7:=Z (O (I sS)) A5
set_option maxHeartbeats 0 in
lemma cY:b3 ij rp ra fw pe 0x9a49249218629a6 11 [gg,ft] Od ek=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dB:b3 ij rp ra fw ii 0x9a4921862 11 [4032,gg,ft] Oh dy=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dC:b3 ij rp ra fw 0x20820820820820820 0x249249249218628a6 11 [63,4032,gg,ft] Oi dm=AC:=by decide +kernel
lemma Q2:V ij dm 11:=m2 (d0 gg (O uQ) (c5 (c4 iV (I (H dX))) (J Dx a8) (G (I q1))) (c9 (N uQ) (d0 ft (N (F eR)) (c5 (c4 iV (G (H dX))) (J (a9 eG X9) (J (a9 eG Q1) (J Sg (J Qb (J (a9 eG Y6) a8))))) (H (I q1))) (c9 (N (H sS)) (d0 4032 (N (G eR)) (c5 (c4 iV (H (H dX))) (J (a9 dR El) (J (d6 3965 Dc) (J (a9 dR X9) (J (a9 dR Y5) (J (a9 dR Dt) (J (a9 dR Y0) (J (a9 dR (Z (N (H gF)) E9)) (J (a9 dR En) (J (a9 dR Q1) (J (a9 (N (I sS)) Ek) a8)))))))))) cY) (c9 (O (H sS)) (d0 63 (N (H eR)) (c5 (c4 iV (F (H dX))) (J (a9 dP G9) (J (a9 dP Y5) (J (a9 dP Dt) (J (a9 dP Q0) (J (a9 dP Du) (J (a9 hY Dk) a8)))))) dB) (c9 (N (G sS)) (c5 (c4 iV (I (F dX))) (J El (J X9 (J G9 (J Y5 (J Dt (J (Z (O (F gF)) y6) (J Y6 (J Q0 (J Du (J En (J Q1 a8))))))))))) dC)))))))))
abbrev Hi:=k8 b4 gv Jx fk
abbrev bG:=x7 b4 gv ig fp nd
abbrev dG:List g0:=[⟨0,CE 0x279a38a28a3 (f4 Hi),Hi⟩]
lemma bX:dG.all (bG 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bY:b3 gr od ny kp jp 0x9659659638a2 10 [] Jz dt=AC:=by decide +kernel
lemma Qc:V gr dt 10:=g6 (c4 iG (H (F dX))) (J Dm (J Dv (J (a9 wH A6) (J (a9 vZ Dr) (J (a9 wH Z3) (J (a9 wH J9) (J (a9 wH u9) (J (a9 vZ Pv) a8)))))))) bY
set_option maxHeartbeats 0 in
lemma bZ:b3 kq 2147942417 52626468898 gm gn 0x238e2962 10 [] Ka dt=AC:=by decide +kernel
lemma Qd:V kq dt 10:=g6 (N (F hX)) (J x9 (J (a9 vZ Pv) (J Dm (J (a9 vZ W5) (J (a9 vZ y6) a8))))) bZ
lemma Dw:V li ew 10:=Z (O (G fN)) Qd
lemma Qe:d4 ui 5:=d8 (Z (N (G fN)) (b8 A7))
set_option maxHeartbeats 0 in
lemma cA:b3 mf 2718304320 35459182720 lx jp 0x8e48a38e5965 10 [] Kb dt=AC:=by decide +kernel
lemma Qg:V mf dt 10:=g6 (I uR) (J (a9 wH J9) (J (a9 wH u9) (J (a9 wH Z3) (J (a9 wH P2) (J (a9 wH P3) (J x9 (J (d6 3959 Qe) (J (a9 vZ Qf) a8)))))))) cA
lemma cG:b3 ie pn qi gm il 0x8a2923 9 [fo,fu,fq,fs] Ko dn=AC:=by decide +kernel
lemma Qk:V ie dn 9:=m2 (d0 fo fF (c5 (c4 iH (F (F dX))) (J (Z (N (H fN)) A5) a8) (F (I q1))) (c9 dQ (d0 fs hJ (c5 (c4 iH (I (I dZ))) (J (a9 (O (F fN)) A4) (J (a9 (O (F fN)) P1) (J (a9 hQ Dd) (J (d6 2046 P0) a8)))) (I (G q1))) (c9 fE (d0 fu fH (c5 (c4 iH (G (I dZ))) (J (a9 hY A4) (J (a9 hY P1) (J (a9 dP Q0) a8))) (G (G q1))) (c9 (N (I eF)) (d0 fq fG (c5 (c4 iH (H (I dZ))) (J (Z (N (F fN)) A5) a8) (H (G q1))) (c9 (O (I eF)) (c5 (c4 iH (F (I dZ))) (J (d6 4094 P0) (J Dk (J A4 (J P1 a8)))) cG)))))))))
lemma Ql:V sh dm 9:=Z (O (G eF)) Qk
abbrev Hj:=k8 b4 gv Kd fj
abbrev bH:=x7 b4 gv ig fp nd
abbrev dH:List g0:=[⟨0,CE 0x249228e38e3 (f4 Hj),Hj⟩]
lemma cC:dH.all (bH 14)=AC:=by decide +kernel
abbrev Hk:=k8 b4 gv Kf fh
abbrev bI:=x7 b4 gv ig fp gn
abbrev dI:List g0:=[⟨0,CE 0x238e38a2 (f4 Hk),Hk⟩]
lemma cD:dI.all (bI 14)=AC:=by decide +kernel
lemma Q3:V jo dm 8:=Z (O (F eZ)) G9
set_option maxHeartbeats 0 in
lemma cX:b3 ix tw so gh 0x20820820820820 0x229228a1924926 11 [gg,fr] Ob dm=AC:=by decide +kernel
lemma Dy:V ix dm 11:=m2 (d0 gg (O uQ) (c5 (c4 (O hZ) (H (G dZ))) (J Qd a8) (I (H q1))) (c9 (N uQ) (d0 fr (N (I eW)) (c5 (c4 (O hZ) (F (G dZ))) (J (a9 dW Y2) (J (a9 dW Q3) (J (a9 dW W4) (J (a9 dW Y7) (J Sc a8))))) (G (H q1))) (c9 (N (F eZ)) (c5 (c4 (O hZ) (I (H dZ))) (J Em (J Y1 (J Z1 (J y6 (J P9 (J Y2 (J Q3 (J W4 (J Y7 a8))))))))) cX)))))
lemma Qh:V qo es 10:=g6 (N (G uR)) (J (Z (O (I eM)) Ej) (J (Z (N (I eM)) R3) (J (a9 (N (G eM)) (Z (O (G eM)) y6)) a8))) (H (H q1))
abbrev Hl:=k8 b4 gv Kh ff
abbrev bJ:=x7 b4 gv ig fp jp
abbrev dJ:List g0:=[⟨0,CE 0x9e38e28a59a3 (f4 Hl),Hl⟩]
lemma cE:dJ.all (bJ 14)=AC:=by decide +kernel
lemma Qi:V ks dn 10:=Z (N (I fB)) r4
lemma Qj:V ou dn 11:=m2 (c5 (H uR) (J Qi a8) (F (H q1)))
abbrev Hm:=k8 b4 gv Kj fg
abbrev bK:=x7 b4 gv ig fp gn
abbrev dK:List g0:=[⟨0,CE ty (f4 Hm),Hm⟩]
lemma cF:dK.all (bK 14)=AC:=by decide +kernel
lemma Qm:V tc dw 9:=Z (N (F fB)) Qk
abbrev Hn:=k8 b4 gv Kq fm
abbrev bM:=x7 b4 gv ig fp tm
abbrev dL:List g0:=[⟨0,CE tk (f4 Hn),Hn⟩]
set_option maxHeartbeats 0 in
lemma cH:dL.all (bM 14)=AC:=by decide +kernel
lemma Qn:V ga dq 10:=Z (N (F gG)) r4
lemma Y8:V ks dr 10:=Z (O (G uH)) r4
lemma Q4:d4 je 7:=d8 (Z (N (G uI)) (b8 X7))
lemma Dz:d4 oy 6:=A9 (N (F uR)) a8 (G (F q1))
lemma Qo:d4 iq 8:=d8 (m2 (d0 fq eI (c5 (c4 (N hZ) (I (F dZ))) (J E9 (J J5 a8)) (H (F q1))) (c9 (N (I gH)) (d0 fu eJ (c5 (c4 (N hZ) (G (F dZ))) (J W5 (J (d6 3967 Q5) a8)) (F (F q1))) (c9 (O (I gH)) (d0 fo eH (c5 (c4 (N hZ) (H (F dZ))) (J (d6 4031 Q5) (J (d6 4031 Z4) (J (d6 4031 Dz) (J Dg a8)))) (I (I q2))) (c9 (N (F uI)) (c5 (c4 (N hZ) (F (F dZ))) (J (b8 Sy) (J (b8 Q5) (J (b8 W6) (J (b8 W9) (J (b8 Dz) a8))))) (G (I q2))))))))))
lemma Qp:d4 ns 8:=d8 (Z (O (G gH)) (b8 Qo))
lemma Qq:V je eb 8:=Z (O (I gI)) u8
lemma Ea:d4 me 7:=d8 (Z (O (G gI)) (b8 Do))
lemma Qr:d4 kg 8:=d8 (Z (N (G gI)) (b8 Dn))
set_option maxHeartbeats 0 in
lemma cI:b3 fz iu im gf ii 0x862962964 10 [63,4032,gk,ft,fr] Kx dr=AC:=by decide +kernel
lemma Q6:d4 nv 5:=d8 (Z (O (H gJ)) (b8 Sp))
lemma Qs:d4 tg 6:=d8 (Z (N (H gJ)) (b8 Dz))
lemma Qt:V 3380 ee 4:=Z (O (F gJ)) Pz
set_option maxHeartbeats 0 in
lemma cJ:b3 jq uk uo fx 2080 2147 8 [] Lf ee=AC:=by decide +kernel
lemma Qu:V jq ee 8:=g6 (O (G iA)) (J Qt (J (g6 (I iA) (J Qt a8) (G (F q2))) a8)) cJ
lemma Ra:d4 nj 7:=d8 (Z (O (I gK)) (b8 Q7))
set_option maxHeartbeats 0 in
lemma cK:b3 fz iu im gf il 0x8a1862 10 [63,4032,gk,ft,fr,fo] Lg dw=AC:=by decide +kernel
lemma Qv:V jq dn 9:=g6 (O (H iA)) (J (Z (O (F uK)) t4) (J (Z (N (G fC)) t4) (J Y3 (J (g6 (N (G iA)) (J t4 (J R0 (J Ds a8))) (H (F q2))) a8)))) (F (F q2))
lemma Qw:V ni dx 9:=Z (O (F fC)) Qa
lemma Qx:V gx dq 9:=Z (O (H gL)) (g6 (N (H iA)) (J (Z (O (I gL)) A4) (J (Z (N (I gL)) A4) (J (Z (O (G gL)) t4) (J (Z (N (G gL)) t4) (J (d6 4079 (d8 (Z (O (G eR)) (b8 A7)))) a8))))) (G (I q3)))
set_option maxHeartbeats 0 in
lemma cL:b3 fz iu im gf gn 0x218a28a4 10 [63,fr,fo,fq,fv,fs] Lo ee=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cM:b3 gx py os fx js 0x22922 9 [fo,fq,fv,fs] Lu ds=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cN:b3 fz iu im gf pe 0x8e39249228a28a4 10 [63,4032,gk,fr,fo,fq,fv,fs] Lw a3=AC:=by decide +kernel
lemma pX:U fz a3 10 [fo,fv,fs]:=d0 fq eI (c5 (c4 dS (H (F eA))) (J (Z (N (F fC)) Qw) (J Qx a8)) (H (I q3))) (c9 (O (H gM)) (d0 63 tV (c5 (c4 dS (F (F eA))) (J Qv a8) (F (I q3))) (c9 (N (G gM)) (d0 fr gY (c5 (c4 dS (I (I eB))) (J Qw a8) (I (G q3))) (c9 (O (G gM)) (d0 4032 (O (I gM)) (c5 (c4 dS (G (I eB))) (J (d6 4093 Q6) (J (d6 4093 P6) (J (d6 4093 Ea) (J (d6 4093 Q4) (J Qu a8))))) cL) (c9 (N (I gM)) (d0 gk hE (c5 (c4 dS (H (G eB))) (J (m2 (d0 fo (N (G gN)) (c5 (c4 iW (H (I eB))) (J Qq a8) (G (G q3))) (c9 dQ (d0 fs (O (G gN)) (c5 (c4 iW (F (I eB))) (J (Z (O (F gL)) (g6 (O (F iA)) (J (Z (N (H gL)) Pk) a8) (H (G q3)))) a8) (F (G q3))) (c9 fE (d0 fq (N (I gN)) (E7 [fo,fs] (a9 (N (F gL)) Qx)) (c9 (N hH) (d0 fv (N (I eL)) (c5 (c4 iW (I (G eB))) (J Qz a8) (I (H q3))) (c9 (O (I gN)) (c5 (c4 iW (G (G eB))) (J Ot (J Pz (J Py a8))) cM)))))))))) a8) (G (H q3))) (c9 (N (F gN)) (c5 (c4 dS (F (G eB))) (J (b8 Q6) (J (b8 P6) (J (b8 Q4) (J (b8 Ea) (J (b8 Ra) (J (b8 Ep) (J (b8 (d8 (Z (O (H gN)) (b8 A7)))) (J (b8 (d8 (Z (N (H gN)) (b8 A7)))) (J (b8 (d8 (Z (O (F gN)) (b8 Pm)))) (J (b8 Qs) a8)))))))))) cN))))))))))
lemma Rb:V kl ev 8:=Z (O (I gO)) u8
lemma Rc:V kh ei 8:=Z (O (G gO)) y5
lemma Rd:V kl dz 8:=Z (N (G gO)) Rc
lemma Re:V kl ed 8:=Z (N (H gO)) u8
lemma cO:b3 iv qx ro fx gn 0x228a48e3 9 [fo,fu,fq,fs] Ml dn=AC:=by decide +kernel
lemma Rf:V kg dw 9:=Z (I iJ) (m2 (d0 fo fF (c5 (c4 fP (H (I iO))) (J (a9 (N iR) Qy) (J (d6 4030 E8) (J (d6 4030 R4) (J (a9 tU R1) (J (a9 tU Y3) a8))))) (I (G q4))) (c9 dQ (d0 fs hJ (c5 (c4 fP (F (I iO))) (J (Z (O (F iB)) R3) a8) (G (G q4))) (c9 fE (d0 fu fH (c5 (c4 fP (I (G iO))) (J (a9 dP Q0) (J (a9 hY W8) (J (a9 dP Q1) a8))) (H (G q4))) (c9 (N (I eF)) (d0 fq fG (c5 (c4 fP (G (G iO))) (J (Z (N (F iB)) A5) a8) (F (G q4))) (c9 (O (I eF)) (c5 (c4 fP (H (G iO))) (J (d6 4094 E8) (J (d6 4094 R4) (J R1 (J Y3 (J W8 a8))))) cO))))))))))
set_option maxHeartbeats 0 in
lemma cP:b3 gb jf ja fw nd 0x218a58a5925 10 [63,gk,gg,ft,fr,fo] Ms dq=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cQ:b3 gc mw mm fx 2080 2145 9 [fo,fu,fq,fv] Nc dn=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cR:b3 gb jf ja fw gj 0x8619249629238a1924 10 [63,gk,gg,ft,fr,fo,fu,fq,fv] Nf a3=AC:=by decide +kernel
lemma sY:U gb a3 10 [fo,fu,fq,fv]:=d0 ft (O (H eT)) (c5 (c4 wJ (O (I x8))) (J (Z (N (F iJ)) Dh) a8) (O (I E6))) (c9 (H iK) (d0 fr gY (c5 (c4 wJ (N (I x8))) (J (Z (I iC) K0) a8) (N (I E6))) (c9 (N (G iK)) (d0 gk hE (c5 (c4 wJ (O (G x8))) (J (Z (O (G iC)) P4) a8) (O (G E6))) (c9 (O (G iK)) (d0 gg (N (F fI)) (c5 (c4 wJ (O (N (G x8)))) (J P4 a8) (N (G E6))) (c9 (I iK) (d0 63 tV (c5 (c4 wJ (N (N (H x8)))) (J (m2 (d0 fo fF (E7 [] (a9 (N iR) O9)) (c9 dQ (d0 fv (O (F iC)) (E7 [fo] (a9 (O (F fM)) J6)) (c9 hU (d0 fq fG (c5 (c4 gX (N (N (G x8)))) (J On a8) (O (H E6))) (c9 (H iC) (d0 fu fH (E7 [fo,fq,fv] (a9 dP (g6 (c4 gX (O (H x8))) (J Q3 a8) (N (H E6))))) (c9 hW (c5 (c4 gX (O (N (H x8)))) (J (Z (N (G iC)) De) (J (g6 (N (F iA)) a8 (O (F E6))) a8)) cQ)))))))))) a8) (N (F E6))) (c9 (N (F iC)) (c5 (c4 wJ (O (F x8))) (J (b8 E8) (J (b8 X1) (J (b8 W7) (J (b8 Q7) (J (b8 J7) (J (b8 W6) (J (b8 X2) (J (b8 Os) (J (b8 Z2) (J (b8 Ou) (J (b8 Qr) (J (b8 Dn) a8)))))))))))) cR))))))))))
lemma Rh:d4 gb 10:=d8 (m2 (d0 fo eH (c5 (c4 wJ (F (G iO))) (J O9 (J (Z (O (G iJ)) Rf) a8)) (I (H q4))) (c9 dQ (d0 fq eI (d0 ft (H iB) (c5 (c4 wJ (I (H iO))) (J Rb a8) (G (H q4))) (c9 (O (G fC)) (d0 fr tT (c5 (c4 wJ (G (H iO))) (J Rc a8) (H (H q4))) (c9 (O (I fC)) (d0 63 vC (c5 (c4 wJ (H (H iO))) (J Rd a8) (F (H q4))) (c9 (O (F iJ)) (d0 gk (N (F gW)) (c5 (c4 wJ (F (H iO))) (J Rg a8) (I (F q4))) (c9 (H iJ) (d0 gg vI (c5 (c4 wJ (I (F iO))) (J Re a8) (G (F q4))) (c9 (N (G iJ)) (c5 (c4 wJ (G (F iO))) (J J5 (J (d6 3839 X1) (J W3 (J (d6 3839 X2) (J Ei (J (d6 3839 Q7) (J (d6 3839 W7) a8))))))) cP))))))))))) (c9 tP (d0 fv gZ (c5 (c4 wJ (H (F iO))) (J J6 (J Rf a8)) (H (F q4))) (c9 (O (F dY)) (d0 fu eJ (c5 (c4 wJ (F (F iO))) (J G9 (J Q3 a8)) (F (F q4))) (c9 hW sY)))))))))
set_option maxHeartbeats 0 in
lemma cS:b3 ic pv pd ik jp 0x9a08e58a3965 11 [fo,fu,fq,fv] Ng a3=AC:=by decide +kernel
def Ck:List E:=[⟨63,0xfffffffffff000000000000000000007ffff,0x60038006000c003000c00e001800e000c003800700000000000020008204080010008000e1c7,0xfffffffffff0000000000000000000071e38,0x60038006000c003000c00e001800e000c0038007fffffffffff0200082040800100080071e38,0x60038006000c003000c00e001800e000c0038007000000000000200082040800100080000000,ri,0,ri,0x1040000001041041041001041041000041041⟩,⟨4032,0x1fffffffffff000000000000000000000000001ffff80000,0x1800c0018007000c003007000e007000000000000000e0018007040410008100000070e380200,0x1fffffffffff0000000000000000000000000018f1c00000,0x1800c0018007000c003007000e0071fffffffffff000e001800704041000810000018f1c00200,0x1800c0018007000c003007000e007000000000000000e00180070404100081000000000000200,sd,0,sd,0x1041041040041001040041001001001001041⟩,⟨0x3f000,0x1ffffffe00000000000000000000000000000000007ffe000000000,0xe007000e0078007001c0380000000000f003c003800f000e00380808200102009e1e000400408,0x1ffffffe000000000000000000000000000000000061e0000000000,0xe007000e0078007001c0381ffffffe00f003c003800f000e0038080820010200e1e0000400408,0xe007000e0078007001c0380000000000f003c003800f000e00380808200102008000000400408,qf,0,qf,0x40000041041040001041000040040041000⟩,⟨0xfc0000,0x3ffe0000000000000000000000000000000000000007f8000000000000,0xf007800f0078007801e000000f007800f003c007c00f000f007c010104042041f2020810010800,0x3ffe000000000000000000000000000000000000000608000000000000,0xf007800f0078007801e03ffe0f007800f003c007c00f000f007c0101040420460a020810010800,0xf007800f0078007801e000000f007800f003c007c00f000f007c01010404204002020810010800,qe,0,qe,0x1041001040040001000040040001000000⟩,⟨0x3f000000,0x1ffffffffffc00000000000000000000000000000000000007ffff800000000000000,0x7001800700000000000000c0070018007000c001800300030018000020039c38200040020821010,0x1ffffffffffc0000000000000000000000000000000000000463c7800000000000000,0x70018007001ffffffffffcc0070018007000c0018003000300180000200463c7a00040020821010,0x7001800700000000000000c0070018007000c001800300030018000020000000200040020821010,qd,0,qd,0x41001041041040040041041041000041⟩,⟨0xfc0000000,0x7fffffffffe0000000000000000000000000000000000000000000fffff80000000000000000000,0x18003800e003001800600180030006000c001c006000e1c3840000404081041040020,0x7fffffffffe00000000000000000000000000000000000000000001e3c780000000000000000000,0x7ffffffffff8003800e003001800600180030006000c001c0060001e3c7c0000404081041040020,0x18003800e003001800600180030006000c001c0060000000040000404081041040020,rg,0,rg,0x1001000041040041041041040001041041040⟩,⟨0x41041041,0x3ffe000000000000007fff00000007fff00000000007f8000001f8003f,0x1020810102080808102040000900280090114040000501050200002040808408608202001c00038,0x3ffe000000000000007fff00000007fff00000000001f0000000380007,0x1020810102080808102043ffe900280090114047fff50105027fff20408084081f0202000380007,0x1020810102080808102040000900280090114040000501050200002040808408000202000000000,qh,0,qh,0x41041041041040041041040041001001001⟩,⟨0x82082082,0x7ffe0000000fffc000000000000000000000000000000000003f8003f800000000000000,0x14a0a4800009140a50000092012809201240488049012201480490000780007810404102082041,0x7ffe0000000fffc000000000000000000000000000000000003800038000000000000000,0x14a0a4fffe09140a5fffc092012809201240488049012201480490003800038010404102082041,0x14a0a4800009140a50000092012809201240488049012201480490000000000010404102082041,rf,0,rf,0x1000041000041001000040000001000040001⟩,⟨0x104104104,0x1fff8000000000000000000000000000000000000001fff800001fc000000000000000001fc0,0x229000021481220148029052022411202240890089022440000892003c010810020808204101e00,0x1fff8000000000000000000000000000000000000001fff800001c00000000000000000001c0,0x2291fffa148122014802905202241120224089008902245fff889201c00108100208082041001c0,0x2290000214812201480290520224112022408900890224400008920000010810020808204100000,qg,0,qg,0x41000041041001040001041000040041041⟩,⟨0x208208208,0x7ffe00000000003fff000000000000000000000000000000000000fe00001fc0000000000000000,0x149029224480000524244049024404881210122048802901241e000003c0041010408204082,0x7ffe00000000003fff000000000000000000000000000000000000e000001c00000000000000000,0x7ffe1490292244bfff052424404902440488121012204880290124e000001c00041010408204082,0x149029224480000524244049024404881210122048802901240000000000041010408204082,qc,0,qc,0x40041001041000041000000⟩,⟨0x410410410,0x7ffe0003fff8000fffe000000000000000000000fe07e07e000,0x44012004401400120048018014800001480000032000000a40320040810210200800e0070070000,0x7ffe0003fff8000fffe0000000000000000000001e00e00e000,0x44012004401400120048018014807fff4803fffb200fffea403200408102102008001e00e00e000,0x44012004401400120048018014800001480000032000000a4032004081021020080000000000000,re,0,re,0x1000001041041041001041001040040040040⟩,⟨ii,0x1fffc0000000001fff8001fffc000000000000000000000007e000007f01f80000000,0x80440208040002402900a008000440800022024404880108044008102046000106101880008104,0x1fffc0000000001fff8001fffc0000000000000000000000038000001e00700000000,0x8044020805fffe402900a009fffc409fffe2024404880108044008102038000101e00700008104,0x80440208040002402900a008000440800022024404880108044008102000000100000000008104,rn,0,rn,0x1041040001001041041040001041041041041⟩]
set_option maxHeartbeats 0 in
lemma aX:Ck=k8 b4 gv Nh (B 4095):=by decide +kernel
abbrev bN:=x7 b4 gv ig fp fy
abbrev Cx:List g0:=[⟨0,CE qb (f4 Ck),Ck⟩]
abbrev g9:=Cx.flatMap (fun s=>n5 b4 fp fy 13 (AC,s))
abbrev j6:=V8 b4 gv ig fp fy 13
abbrev l9:=V8 b4 gv ig fp fy 12
abbrev Bm:=(g9.take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Xi:(Bm.take 15).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xj:(Bm.drop 15).all (l9)=AC:=by decide +kernel
lemma Yf:Bm.all (l9)=AC:=y8 Xi Xj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:(g9.take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 (g9.take 1) (by decide +kernel) Yf
abbrev Bn:=((g9.drop 1).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Xl:(Bn.take 29).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xm:(Bn.drop 29).all (l9)=AC:=by decide +kernel
lemma Yg:Bn.all (l9)=AC:=y8 Xl Xm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:((g9.drop 1).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 1).take 1) (by decide +kernel) Yg
abbrev Bo:=((g9.drop 2).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Xp:(Bo.take 18).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xq:(Bo.drop 18).all (l9)=AC:=by decide +kernel
lemma Yh:Bo.all (l9)=AC:=y8 Xp Xq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:((g9.drop 2).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 2).take 1) (by decide +kernel) Yh
set_option maxHeartbeats 0 in
lemma aK:((g9.drop 3).take 2).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aL:((g9.drop 5).take 2).all (j6)=AC:=by decide +kernel
abbrev Bp:=((g9.drop 7).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Xs:(Bp.take 22).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Xt:(Bp.drop 22).all (l9)=AC:=by decide +kernel
lemma Yi:Bp.all (l9)=AC:=y8 Xs Xt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:((g9.drop 7).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 7).take 1) (by decide +kernel) Yi
set_option maxHeartbeats 0 in
lemma aO:((g9.drop 8).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aP:((g9.drop 9).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aQ:((g9.drop 10).take 2).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma aR:((g9.drop 12).take 3).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zd:((g9.drop 15).take 4).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ze:((g9.drop 19).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zf:((g9.drop 20).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zg:((g9.drop 21).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zh:((g9.drop 22).take 4).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zi:((g9.drop 26).take 1).all (j6)=AC:=by decide +kernel
abbrev Be:=((g9.drop 27).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Wr:(Be.take 26).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ws:(Be.drop 26).all (l9)=AC:=by decide +kernel
lemma Xk:Be.all (l9)=AC:=y8 Wr Ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:((g9.drop 27).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 27).take 1) (by decide +kernel) Xk
set_option maxHeartbeats 0 in
lemma Zk:((g9.drop 28).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zl:((g9.drop 29).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zm:((g9.drop 30).take 3).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zn:((g9.drop 33).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zo:((g9.drop 34).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zp:((g9.drop 35).take 1).all (j6)=AC:=by decide +kernel
abbrev Bf:=((g9.drop 36).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Wt:(Bf.take 24).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wu:(Bf.drop 24).all (l9)=AC:=by decide +kernel
lemma Xn:Bf.all (l9)=AC:=y8 Wt Wu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:((g9.drop 36).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 36).take 1) (by decide +kernel) Xn
set_option maxHeartbeats 0 in
lemma Zr:((g9.drop 37).take 4).all (j6)=AC:=by decide +kernel
abbrev V4:=((g9.drop 41).take 1).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Wv:(V4.take 14).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ww:((V4.drop 14).take 9).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wx:(V4.drop 23).all (l9)=AC:=by decide +kernel
lemma Xo:V4.all (l9)=AC:=y8 Wv (j8 Ww Wx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:((g9.drop 41).take 1).all (j6)=AC:=A8 b4 gv ig fp fy 10 ((g9.drop 41).take 1) (by decide +kernel) Xo
set_option maxHeartbeats 0 in
lemma Zt:((g9.drop 42).take 1).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zu:((g9.drop 43).take 2).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zv:((g9.drop 45).take 2).all (j6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zw:((g9.drop 47).take 12).all (j6)=AC:=by decide +kernel
abbrev Bg:=(g9.drop 59).flatMap (n5 b4 fp fy 12)
set_option maxHeartbeats 0 in
lemma Wy:(Bg.take 15).all (l9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wz:(Bg.drop 15).all (l9)=AC:=by decide +kernel
lemma Xr:Bg.all (l9)=AC:=y8 Wy Wz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zx:(g9.drop 59).all (j6)=AC:=A8 b4 gv ig fp fy 10 (g9.drop 59) (by decide +kernel) Xr
lemma bA:g9.all (j6)=AC:=y8 aH (j8 aI (j8 aJ (j8 aK (j8 aL (j8 aM (j8 aO (j8 aP (j8 aQ (j8 aR (j8 Zd (j8 Ze (j8 Zf (j8 Zg (j8 Zh (j8 Zi (j8 Zj (j8 Zk (j8 Zl (j8 Zm (j8 Zn (j8 Zo (j8 Zp (j8 Zq (j8 Zr (j8 Zs (j8 Zt (j8 Zu (j8 Zv (j8 Zw Zx)))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cT:Cx.all (bN 14)=AC:=Ac b4 gv ig fp fy 11 Cx (by decide +kernel) bA
lemma tK:U b4 (B 4095) 14 (B 4095):=Tk aX (c4 gP (N (N (F x8)))) (J (d6 4095 Sh) (J (d6 4095 P6) (J (d6 4095 Q4) (J (d6 4095 (d8 (Z (N (I eS)) (b8 K6)))) (J (d6 4095 X7) (J (d6 4095 (d8 (Z (O (H uI)) (b8 D0)))) (J (d6 4095 (d8 (Z (N (H uI)) (b8 X7)))) (J (d6 4095 Do) (J (d6 4095 (d8 (Z (O (F uI)) (b8 R2)))) (J (d6 4095 D0) (J (d6 4095 Qp) (J (d6 4095 (d8 (Z (N (G gH)) (b8 Qp)))) (J (d6 4095 Pj) (J (d6 4095 (d8 (Z (O (H gH)) (b8 Pp)))) (J (d6 4095 Pp) (J (d6 4095 (d8 (Z (N (H gH)) (b8 X3)))) (J (d6 4095 (d8 (Z (O (F gM)) (b8 (d8 (m2 (d0 fo eH (d0 ft (N (H fQ)) (c5 (c4 dS (I (I eA))) (J (Z (O (F gH)) u8) a8) (H (I q2))) (c9 (O (F fQ)) (d0 fr (N (G fQ)) (c5 (c4 dS (G (I eA))) (J (Z (N (F gH)) u8) a8) (F (I q2))) (c9 (O (H fQ)) (d0 gk (N (I fQ)) (c5 (c4 dS (H (I eA))) (J Qq a8) (I (G q2))) (c9 (O (G fQ)) (d0 4032 (N (F gI)) (c5 (c4 dS (F (I eA))) (J (Z (N (I gI)) y5) a8) (G (G q2))) (c9 (O (I fQ)) (d0 63 (N (H gI)) (c5 (c4 dS (I (G eA))) (J Pa a8) (H (G q2))) (c9 (O (F gI)) (c5 (c4 dS (G (G eA))) (J (d6 4031 G6) (J Sk (J (d6 4031 Q4) (J Om (J (d6 4031 Ea) (J (d6 4031 (d8 (Z (O (H gI)) (b8 Qr)))) a8)))))) cI))))))))))) (c9 dQ (d0 fv gZ (d0 ft (N (I fC)) (c5 (c4 dS (H (G eA))) (J (Z (N (F fQ)) u8) a8) (F (G q2))) (c9 (O (G fC)) (d0 fr (N (F gK)) (c5 (c4 dS (F (G eA))) (J (Z (O (I gJ)) u8) a8) (I (H q2))) (c9 (O (I fC)) (d0 gk (N (H gK)) (c5 (c4 dS (I (H eA))) (J (Z (N (I gJ)) y5) a8) (G (H q2))) (c9 (O (F gK)) (d0 4032 (N (G gK)) (c5 (c4 dS (G (H eA))) (J (Z (O (G gJ)) y5) a8) (H (H q2))) (c9 (O (H gK)) (d0 63 (N (I gK)) (c5 (c4 dS (H (H eA))) (J (Z (N (G gJ)) y5) a8) (F (H q2))) (c9 (O (G gK)) (c5 (c4 dS (I (F eA))) (J (d6 3071 P6) (J (d6 3071 (A9 (c4 iW (F (H eA))) (J Q4 (J Sx (J Ep (J Q6 (J Qs a8))))) (I (F q2)))) (J (Z (N (F gJ)) Qu) (J (d6 3071 Ra) a8)))) cK))))))))))) (c9 hU (d0 fs vK (c5 (c4 dS (G (F eA))) (J (Z (O (H fC)) Qv) (J (Z (N (H fC)) Px) a8)) (I (I q3))) (c9 (N (H gM)) pX)))))))))))) (J (d6 4095 (d8 (m2 (d0 fo eH (c5 (c4 iX (I (H eB))) (J O9 (J (Z (N (F gM)) Qm) a8)) (H (H q3))) (c9 dQ (d0 fv gZ (c5 (c4 iX (G (H eB))) (J Qm (J J6 a8)) (F (H q3))) (c9 hU (d0 fq eI (c5 (c4 iX (I (I iO))) (J Dq (J (m2 (d0 ft (H iB) (c5 (c4 iL (H (H eB))) (J Rb a8) (I (F q3))) (c9 (O (F fQ)) (d0 4032 (O (G iB)) (c5 (c4 iL (F (H eB))) (J (Z (N (I gO)) u8) a8) (G (F q3))) (c9 (N (G iB)) (d0 63 vC (c5 (c4 iL (I (F eB))) (J Rd a8) (H (F q3))) (c9 (I iB) (d0 fr tT (c5 (c4 iL (G (F eB))) (J (Z (O (H gO)) A5) a8) (F (F q3))) (c9 (N (F gO)) (d0 gg vI (c5 (c4 iL (H (F eB))) (J Re a8) (I (I q4))) (c9 (O (F gO)) (c5 (c4 iL (F (F eB))) (J E9 (J (d6 3839 X1) (J (d6 3839 R2) (J (d6 3839 X2) (J J5 (J (d6 3839 Q8) a8)))))) (G (I q4)))))))))))))) a8)) (H (I q4))) (c9 (H iC) (d0 fu eJ (c5 (c4 iX (G (I iO))) (J G9 (J Y2 a8)) (F (I q4))) (c9 hW (c5 (c4 iX (O (N (F x8)))) (J (b8 Q6) (J (b8 Q5) (J (b8 Q8) (J (b8 Qo) (J (b8 R4) (J (b8 R2) (J (b8 Rh) (J (b8 Dc) a8)))))))) cS)))))))))))) (J (d6 4095 (d8 (Z (O (F iK)) (b8 Rh)))) (J (d6 4095 Q6) (J (d6 4095 (d8 (Z (N (F iK)) (b8 o9)))) (J (d6 4095 Qe) (J (d6 4095 Pn) (J (d6 4095 A7) (J (d6 4095 Eg) a8))))))))))))))))))))))))) cT
abbrev Yn:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3423,3439,3447,3451,3453,3454,3455,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yr:e8 b4 h7 ig fp 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wo:(u4 fp 0 0 14 [] b4 (k8 b4 h7 [] a3)).all (fun s=>Yn.any (fun m=>s.ws.map E.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xb:d4 b4 14:=Wq Yr g1 Wo (J (g4 g1 g7 (O (H eW)) (a9 (N (H eW)) W1)) (J (g4 g1 g7 (N (F eW)) (a9 (O (I eS)) W2)) (J (g4 g1 g7 (N (F dY)) (a9 fL P7)) (J (g4 g1 g7 (N (G gA)) (a9 (O (H gA)) K2)) (J (g4 g1 g7 (O (F gA)) (a9 (N (F gA)) X6)) (J (g4 g1 g7 (N (I gB)) (a9 hQ Pq)) (J (g4 g1 g7 (O (G gB)) Pq) (J (g4 g1 g7 (N (G gB)) (a9 (O (H gB)) W1)) (J (g4 g1 g7 (N (H gB)) (a9 (O (F gB)) W2)) (J (g4 g1 g7 (N (F gB)) (a9 iT P7)) (J (g4 g1 g7 (O (I fM)) (a9 (N (I fM)) K2)) (J (g4 g1 g7 (O (G fM)) (a9 (N (G fM)) X6)) (J (g4 g1 g7 (N (H fM)) (a9 (O (F fM)) Pr)) (J (g4 g1 g7 (N (F fM)) Pr) (J (D3 (c4 gP (F (G dX))) (J (a9 (O (H eU)) P8) (J (a9 (O (H eU)) K1) (J (a9 (N (H eU)) X8) (J (a9 (N (H eU)) Y4) (J (a9 (O (F eU)) (Z (N (G eU)) (g6 (N (H hX)) (J (Z (O (F eL)) A5) (J (Z (N (F eL)) A5) (J (a9 (O (G eU)) (Z (O (I eU)) t4)) (J (a9 (O (G eU)) (Z (N (I eU)) Py)) a8)))) (F (F t1))))) a8))))) bW) (J (D3 (c4 gP (G (F dX))) (J (a9 (O (F sS)) K1) (J (a9 iD X8) (J (a9 iD Q2) (J (a9 iD Y4) (J (a9 (O (F sS)) P8) (J (a9 (O (I fN)) Qb) (J (a9 iD Y6) a8))))))) bX) (J (D3 (c4 gP (I (G dZ))) (J (a9 iY (Z (N (I fN)) Qc)) (J (a9 iY Dw) (J (a9 (O (H eF)) Qg) (J (a9 iY (Z (O (H fN)) Dx)) (J (a9 iZ X8) (J (a9 iZ P9) (J (a9 iZ Ql) a8))))))) cC) (J (D3 (c4 gP (G (G dZ))) (J (a9 (N (G eZ)) Q2) (J (a9 (N (G eZ)) Y4) (J (a9 (O (H eZ)) K2) (J (a9 (N (H eZ)) (Z (O (F eF)) Dw)) (J (a9 (N (H eZ)) (Z (O (G eZ)) (g6 (O (G uR)) (J (Z (N (F eF)) R3) (J (Z (O (I eZ)) x9) (J (Z (N (I eZ)) u8) a8))) (F (G q1))))) a8))))) cD) (J (D3 (c4 gP (G (H dZ))) (J (a9 (N (H eM)) K1) (J (a9 (O (F eM)) Sl) (J (a9 fR Y7) (J (a9 fR Q2) (J (a9 fR Dy) (J (a9 fR r4) (J (a9 (O (I fB)) (Z (O (H eM)) Qh)) (J (a9 fR Y1) a8)))))))) cE) (J (D3 (c4 gP (H (H dZ))) (J (a9 jA Dy) (J (a9 jA X8) (J (a9 (O (H fB)) Qj) (J (a9 jA Q2) (J (a9 (N (H fB)) (Z (O (G fB)) Qh)) a8))))) cF) (J (D3 (c4 gP (F (H dZ))) (J (a9 eN G8) (J (a9 wC Q3) (J (a9 wC Dh) (J (a9 eN (Z (O (F fB)) G9)) (J (a9 wC Ql) (J (a9 eN P8) (J (a9 wC P9) (J (a9 wC Y5) (J (a9 eN K1) (J (a9 eN (Z (O (I iM)) Y4)) (J (a9 wC (g6 (O (F uR)) (J Dy a8) (I (F q1)))) (J (a9 wC Q2) (J (a9 wC W4) (J (a9 wC Y0) (J (a9 wC Z1) (J (a9 wC Q1) (J (a9 wC W5) a8))))))))))))))))) cH) (J (g4 g1 g7 (N (G iM)) (a9 (O (H iM)) G8)) (J (g4 g1 g7 (N (H iM)) (a9 (O (F iM)) G8)) (J (g4 g1 g7 (N (F iM)) Dw) (J (g4 g1 g7 (O (I gQ)) (a9 (N (I gQ)) P8)) (J (g4 g1 g7 (O (G gQ)) (a9 (N (G gQ)) G8)) (J (g4 g1 g7 (O (H gQ)) (a9 (N (G eM)) G8)) (J (g4 g1 g7 (N (H gQ)) G8) (J (g4 g1 g7 (O (F gQ)) (a9 (N (F gQ)) W1)) (J (g4 g1 g7 (O (I gG)) (a9 (N (I gG)) W2)) (J (g4 g1 g7 (O (G gG)) (a9 iS P7)) (J (g4 g1 g7 (N (G gG)) (a9 (O (H gG)) K2)) (J (g4 g1 g7 (N (H gG)) (a9 (O (F gG)) X6)) (J (g4 g1 g7 (O (I gR)) (a9 gV Qn)) (J (g4 g1 g7 (N (I gR)) Qn) (J (g4 g1 g7 (O (G gR)) (a9 dW r4)) (J (g4 g1 g7 (N (G gR)) (a9 eG r4)) (J (g4 g1 g7 (O (H gR)) Qg) (J (g4 g1 g7 (N (H gR)) (a9 (O (F gR)) K2)) (J (g4 g1 g7 (N (F gR)) (a9 dR r4)) (J (g4 g1 g7 (O (I uH)) (a9 dP r4)) (J (g4 g1 g7 (N (I uH)) r4) (J (g4 g1 g7 (N (G uH)) (a9 (O (H uH)) Y8)) (J (g4 g1 g7 (N (H uH)) (a9 (O (F uH)) Y8)) (J (g4 g1 g7 (N (F uH)) (a9 wL P7)) (J (g4 g1 g7 (N (I gS)) (Z (O (I gS)) Qc)) (J (g4 g1 g7 (O (G gS)) (a9 iU Y8)) (J (g4 g1 g7 (N (G gS)) (a9 tU Qi)) (J (g4 g1 g7 (O (H gS)) Y8) (J (g4 g1 g7 (N (H gS)) W1) (J (g4 g1 g7 (O (F gS)) W2) (J (g4 g1 g7 (N (F gS)) P7) (J (g4 g1 g7 (O (I uI)) K2) (J (g4 g1 g7 (N (I uI)) X6) (J (g4 g1 g7 (O (G uI)) Qj) (J tK a8))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ca g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(15737490517:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k5 b4 (Eb b4) (h9 B8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Yt i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h9 B8 i=0
      . exact Or.inl hx0
      . by_cases hx1:h9 B8 i=b4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Xf Hd (Nat.le_of_not_lt h))
 have hfin:h9 (N4 C.gates B8) C.output=h7:=by
  rw [← Ys,h9,Xw,List.map_map]
  congr 1;unfold B8;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=L8 (nu2:=1) (Xx C.gates hF L1.1 L1.2.1 12 B8 (Eb b4) Hd aB hinv C.output hfin) hs (by rw [Tj];exact hN)
 rw [← L1.2.2] at hb
 exact Xb hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aY (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (15737490517:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124930__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cc:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,7]⟩,⟨.or,[5,11]⟩,⟨.or,[4,13]⟩,⟨.or,[0,6]⟩,⟨.or,[10,14]⟩,⟨.or,[9,12]⟩,⟨.or,[14,17]⟩,⟨.not,[18]⟩,⟨.or,[4,8]⟩,⟨.and,[13,20]⟩,⟨.or,[17,21]⟩,⟨.or,[1,22]⟩,⟨.and,[15,19]⟩,⟨.and,[16,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem aW:PEqualNP.MetaComplexity.FanInTwo Cc:=by
 intro g hg
 simp only [Cc,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124930__k15_aux
open PEqualNP.Outside.V_meta_124930__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124930__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15737490517 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15737490517 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cc, aW, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => aY C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
