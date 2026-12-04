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
namespace PEqualNP.Outside.V_meta_124819__k15_aux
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
def l6:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l6 k (nu - 1) (insert z av))
def n7:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n7 u (un - 1) (insert z d) av)
def Jv (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Jv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t4 bop uop AB s z s'/\i9 nu zs s') \/
   (0 < nu/\t4 bop uop AC s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma G0 {k d nu2:ℕ} {av:ad α} (h:l6 bop uop goal k d av) (f:d<=nu2) :
  l6 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma V0 {k n d nu2:ℕ} {av:ad α} (h:l6 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l6 bop uop goal n nu2 av:=by
 have h1:l6 bop uop goal k nu2 av:=G0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma I6 {k nu:ℕ} {av1 av2:ad α} (h:l6 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l6 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Az {u un:ℕ} {d av1 av2:ad α}
  (h:n7 bop uop u un d av1) (f:av2 ⊆ av1):n7 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ik {u un m mn:ℕ} {d av:ad α}
  (hr:n7 bop uop u un d av) (hb:l6 bop uop goal m mn av) :
  l6 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using G0 (I6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Hu {u un:ℕ} {d av:ad α} (h:n7 bop uop u un d av) :
 n7 bop uop (u+1) un d av:=inl h
lemma Hw {u un:ℕ} {d av:ad α} (h:n7 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n7 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Hx {u un:ℕ} {d av:ad α} (h:n7 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n7 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AG un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Hs {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n7 bop uop u un h s) (hs:t4 bop uop isU s z s') :
  n7 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Az (Hw hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Az (Hx hr ha hz) (ce z e)
lemma Ht {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ii {k nu:ℕ} {av:ad α} (h:l6 bop uop goal k nu av) :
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
    . exact ⟨zs,BX e,t,sub,Ht i (by omega)⟩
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
lemma Hk {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  l6 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact de goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,I6 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,I6 hb f⟩)
lemma p9 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=cu a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Zh (D:α->Prop) (hd:D goal)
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
lemma Zi (D:α->Prop) (hd:D goal)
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
lemma Bf (D:α->Prop) (hd:D goal)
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
def M9 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Jv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def o4:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (M9 bop uop AB ls s z s'/\o4 nu z zs s') \/
   (0 < nu/\M9 bop uop AC ls s z s'/\o4 (nu - 1) z zs s')
variable {bop uop goal}
lemma p3 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:o4 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Zo {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:o4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  o4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p9 (p3 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=cu a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p9 (p3 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma aX {k j:ac} {s0 s1 g1:ad ℕ} {z1 z2:ℕ}
  (h1:t4 bop uop k s0 z1 s1) (h2:t4 bop uop j s1 z2 g1)
  (v:¬ M9 bop uop j z1 s1 z2 g1) :
  (∃ s' ⊆ s0,t4 bop uop k s' z1 g1) \/
  (z2 < z1/\∃ sm,t4 bop uop j s0 z2 sm/\t4 bop uop k sm z1 g1):=by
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
def J6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J6 xs ys)
 | _,_=>False
lemma Zn (d:W ℕ) {xs ys:W ℕ} (h:J6 xs ys) :
  J6 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma bK:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ J6 ys xs:=by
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
def u0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t4 bop uop AB s0 z sm/\u0 bop uop un zs sm s) \/
   (0 < un/\t4 bop uop AC s0 z sm/\u0 bop uop (un - 1) zs sm s)
lemma aD {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g1:ad ℕ}
  (h1:u0 bop uop u1 p s0 s1) (h2:u0 bop uop u2 q s1 g1) :
  u0 bop uop (u1+u2) (p++q) s0 g1:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma aY {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g1:ad ℕ} {z:ℕ}
  (h1:u0 bop uop un p s0 s1) (h2:t4 bop uop isU s1 z g1) :
  u0 bop uop (un+isU.toNat) (p++[z]) s0 g1:=by
 apply aD h1
 cases isU with
 | false=>exact ⟨g1,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g1,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Yw {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:u0 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zk {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:u0 bop uop un p s0 s) :
  n7 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g1:ad ℕ),
   n7 bop uop u un0 e s1->u0 bop uop un1 p s1 g1 ->
   n7 bop uop (u+p.length) (un0+un1) e g1:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g1 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g1 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Hs hr i;have d:=ih (u+1) un0 un1 sm g1 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Hs hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g1 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Zc:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  u0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\u0 bop uop d L f e/\t4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AB,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AC,0,f,by simp only[BR];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AG _,l,by simpa using i⟩⟩,k⟩
lemma aB {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ J6 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   u0 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   o4 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    t4 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    M9 bop uop n (l.getLastD 0) s z2 d /\
    o4 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:M9 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg BU zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Zc prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases aX zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n7 bop uop prev_rev.reverse.length zf ze s' :=
        Az (Zk hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BR];omega,o,by simpa using e⟩⟩
       have zr:l6 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Hk w
       have zi:l6 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        G0 (Ik zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ii zi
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
        Ht (Yw u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:J6 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Zn prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':u0 bop uop (h+n.toNat) (l++[z2]) s0 d:=aY x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma bA {k nu:ℕ} {g:ad ℕ} (h:l6 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,o4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ii h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  bK t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=aB hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma dD {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma dR {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma F5 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AC) (h2:(L.drop c).all f=AC):L.all f=AC :=
 dD L f c h1 h2
lemma t0 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC) :
  (L.drop s).all f=AC :=
 dR L f s c h1 h2
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma dF {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma T0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Jo {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i6 (a b:ℕ):land a b=a&&&b:=rfl
lemma i1 (a b:ℕ):lor a b=a|||b:=rfl
lemma v7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i2 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by
 cases c<;>rfl
def b9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma V4 (x l:ℕ):b9 x l=(x/64^l) % 64:=by
 unfold b9;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma q5 (x:ℕ):b9 x 0=x % 64:=by rw[V4];simp
lemma q4 (x l:ℕ):b9 x (l+1)=b9 (x/64) l:=by
 rw[V4,V4,Nat.div_div_eq_div_mul,cn,co]
lemma w6 (x y l:ℕ):b9 (x&&&y) l=b9 x l&&&b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma q6 (x y l:ℕ):b9 (x|||y) l=b9 x l|||b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,au,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Bc:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l+b9 y l < 64) ->
  x+y < 64^L/\∀ l < L,b9 (x+y) l=b9 x l+b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[q5] using d 0 (AG L)
  have e:∀ l < L,b9 (x/64) l+b9 (y/64) l < 64:=fun l hl=>by
   simpa[q4] using d (l+1) (BB hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[q5,q5,q5,g]
    | succ l=>rw[q4,q4,q4,h];exact f l (dd hl)
lemma m6:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 y l<=b9 x l) ->
  x - y < 64^L/\∀ l < L,b9 (x - y) l=b9 x l - b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[q5] using g 0 (AG L)
  have d:∀ l < L,b9 (y/64) l<=b9 (x/64) l:=fun l hl=>by
   simpa[q4] using g (l+1) (BB hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b9 b l<=b9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[q5] using h 0 (AG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[q4] using h (l+1) (BB hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[q5,q5,q5,f]
  | succ l=>rw[q4,q4,q4,i];exact e l (dd hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l8 K rest
lemma w4:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=b9 x l):=by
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
    | zero=>rw[q5];exact h0
    | succ l=>rw[q4];exact i l (dd hl)
  . intro h;exact ⟨by simpa[q5] using h 0 (AG L),
     fun l hl=>by simpa[q4] using h (l+1) (BB hl)⟩
lemma T2 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l8 K d < 64^d.length /\
  ∀ l < d.length,b9 (l8 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l8;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[q5];simp only[BC];omega
    | succ l =>
     rw[q4];have g:((32+K - p.2)+64*l8 K e)/64=l8 K e:=by omega
     rw[g];simpa[BD] using f l (dd hl)
lemma w3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ci {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma W0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma bT {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma bU {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma cC {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u8 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o8:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o8 n
lemma Bn (L:ℕ):o8 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o8;rw[cn,co];omega
lemma M1 (L l:ℕ) (hl:l < L):b9 (o8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o8
  cases l with
  | zero=>rw[q5];omega
  | succ l =>
   rw[q4];have d:(1+64*o8 L)/64=o8 L:=by omega
   rw[d];exact ih l (dd hl)
lemma Zb (L:ℕ):f8 L=32*o8 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 o8;rw[ih];omega
lemma aS (L:ℕ):shiftRight (f8 L) 5=o8 L:=by
 change (f8 L)>>>5=o8 L;rw[Nat.shiftRight_eq_div_pow,Zb];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma N2 (x y l:ℕ):b9 (x^^^y) l=b9 x l^^^b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,ay,BH]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Iu {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BY]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ic:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l=b9 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[q5] using d 0 (AG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[q4] using d (l+1) (BB hl))
  omega
lemma cD {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma cM {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases dc.mp h1 with rfl | rfl <;>
 rcases dc.mp h2 with rfl | rfl <;>
 rcases dc.mp h3 with rfl | rfl <;>
 rcases dc.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma I5 (a b:ℕ):a<=a|||b:=by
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
lemma M3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact I5 (a&&&b) a
lemma Bg (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact M3 b a
lemma Cc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have d:a|||b=b:=by
  apply aw;intro r;rw[au]
  cases ha:a.testBit r
  . simp
  . simp[h r ha]
 rw[<- d];exact I5 a b
end BitPacked
section MaskOps
def f2 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k8 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Jl (M a b:ℕ):f2 M a b=f2 M b a:=by
 simp[f2,bo,bl,Finset.pair_comm]
lemma t9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma v3 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N0 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma E2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Hy {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k8 M' av (a&&&M')) (hb:k8 M' av (b&&&M'))
  (hz:z ∈ f2 M a b) :
  k8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f2 M' a' b'):=by
 simp only[f2,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[v3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BZ];exact hb
       . rw[ha1,bl,E2 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,ct];exact inr (inr e)
         . rw[hb1,E2 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Hz {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k8 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  k8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[N0 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨de _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma w5 (M' w:ℕ):g2 M' w=AC<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Hi {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (f2 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,k8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AC)).card<=zs.length /\
    l6 (f2 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AB:=by
   cases h:g2 M' f
   . rfl
   . rcases (w5 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,k8 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[w5] at j l ⊢;simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[v3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AC\/g2 M' b=AC\/g2 M' z=AC
    . have i:k8 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (w5 M' a).mp j with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h0];left;simp
           . rw[v3,h0,BZ];exact p
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h1,bo,bn,cm];exact p
           . rw[v3,h1,bl,E2 (by rw[bn,cm])];right;left;rfl
       . rcases (w5 M' b).mp l with h0 | h1
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h0];left;simp
           . rw[v3,h0,ct];exact k
         . simp only[f2,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h1,bn,cm];exact k
           . rw[v3,h1,E2 (by rw[bn,cm])];right;left;rfl
       . rcases (w5 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AB:=dg.mpr j;have hfb':g2 M' b=AB:=dg.mpr l;have hfz':g2 M' z=AB:=dg.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Hy av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k8 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k8 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,w5,w5,N0 z2];constructor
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
    . have i:k8 M' av (z&&&M'):=by
       rcases (w5 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,G0 hb' (by omega)⟩
    . rcases Hz z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k8 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,G0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k8 M' (insert (z&&&M') av) (w&&&M'):=by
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
def z5:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*z5 l
lemma Bz (l:W ac) (i:ℕ):(z5 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[z5]
 | cons b l ih =>
  cases i with
  | zero=>simp only[z5,Nat.testBit_zero,BC];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BD,<- ih i];congr 1;simp only[z5];cases b
   . simp
   . simp;omega
lemma W7 (w p:ℕ):beq (land w (CE 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.1)) 0)) d
def t6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.2)) 0)) d
lemma gT (d:W (ℕ×ℕ)) (w:ℕ):t7 d w=z5 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t7 tl w))) (CC 2 (t7 tl w)) (beq (land w (CE 2 pq.1)) 0)=_;rw[W7,ih,bL,z5];cases w.testBit pq.1<;>simp
lemma gS (d:W (ℕ×ℕ)) (w:ℕ):t6 d w=z5 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t6 tl w))) (CC 2 (t6 tl w)) (beq (land w (CE 2 pq.2)) 0)=_;rw[W7,ih,bL,z5];cases w.testBit pq.2<;>simp
lemma Is {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by
 simp only[cx,CA];by_cases h:r < l.length<;>simp[h]
lemma v0 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AB:=by
 rw[gT,Bz,Is]
lemma u9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AB:=by
 rw[gS,Bz,Is]
lemma dZ (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a&&&b)=t7 d a&&&t7 d b:=by
 apply aw;intro r;rw[ar,v0,v0,v0];split_ifs<;>simp
lemma eN (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a|||b)=t7 d a|||t7 d b:=by
 apply aw;intro r;rw[au,v0,v0,v0];split_ifs<;>simp
lemma dX (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a&&&b)=t6 d a&&&t6 d b:=by
 apply aw;intro r;rw[ar,u9,u9,u9];split_ifs<;>simp
lemma eF (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a|||b)=t6 d a|||t6 d b:=by
 apply aw;intro r;rw[au,u9,u9,u9];split_ifs<;>simp
lemma eA {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AC) (a:ℕ) :
  t7 d (M^^^a)=(2^d.length - 1)^^^t7 d a:=by
 apply aw;intro r;rw[ay,ax,v0,v0]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma dY {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AC) (a:ℕ) :
  t6 d (M^^^a)=(2^d.length - 1)^^^t6 d a:=by
 apply aw;intro r;rw[ay,ax,u9,u9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def N6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Cd (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Cd (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Cd (p,q)).map fun q=>(p,q))
lemma Bm (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ v6 M d cells<->pq ∈ N6 M d cells:=by
 simp only[v6,N6,bp,BL,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Cd (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Bu (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ v6 M d cells,
   M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=by
 intro pq e;rw[Bm] at e;simp only[N6,BL,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure h8 where
 ls:ℕ
 pz:ℕ
 ws:W F
 deriving DecidableEq
inductive f5 where
 | nil:f5
 | cons:F->ℕ->ℕ->f5->f5
inductive f9 where
 | nil:f9
 | cons:F->ℕ->ℕ->ℕ->f9->f9
inductive d6 where
 | nil:d6
 | cons:F->ac->ℕ->ℕ->d6->d6
section FastEval
def z8 (n:ℕ) (f:ℕ->ac):ac:=f n
def S1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j0 (n:ℕ) (f:ℕ->ac):z8 n f=f n:=rfl
lemma Da {α:Type} (n:ℕ) (f:ℕ->α):S1 n f=f n:=rfl
lemma f0 (x y:ac):AA y AC x=(x||y):=by cases x<;>rfl
lemma G9 (x y:ac):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:ac} (h:AA AB t c=AC) :
 c=AC/\t=AC:=by cases c<;>simp_all
lemma f7 {c t:ac} (hc:c=AC) (ht:t=AC) :
 AA AB t c=AC:=by rw[hc];exact ht
def i5 (ls a b s:ℕ):ac:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def F3 (ls a s:ℕ):ac:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma eB (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i5 ls a b s=AC:=by
 unfold i5;simp only[i2];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma dL (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):F3 ls a s=AC:=by
 unfold F3;simp only[i2];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AB:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma p4 (ls a b s:ℕ):i5 ls a b s=AC<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i5;simp only[i2]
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
def c9 (d:ac) (w:F):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def a7 (d:ac) (ws:W F):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (c9 d w) ih) ws
lemma y8 (d:ac):a7 d []=0:=rfl
lemma n3 (d:ac) (w:F) (ws:W F):a7 d (w::ws)=(c9 d w)|||a7 d ws:=rfl
lemma B2 (d:ac) (l1 l2:W F):a7 d (l1++l2)=a7 d l1|||a7 d l2:=by
 induction l1 with
 | nil=>simp[y8]
 | cons x xs ih=>simp[n3,ih,bk]
lemma A3 (d:ac) (l:W F):a7 d l.reverse=a7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,B2,ih,n3,n3,y8,ct,bl]
lemma m3 (d:ac) (ws:W F) (r:ℕ) :
  (a7 d ws).testBit r=ws.any (fun w=>(c9 d w).testBit r):=by
 induction ws with
 | nil=>simp[y8]
 | cons w ws ih=>simp[n3,ih]
def a6 (ws:W F):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b7 (ws:W F):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def J9 (d:ac):W F->W ℕ
 | []=>[]
 | _::tl =>
  let e:=J9 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g1::_=>lor (c9 d w2) g1::e
  | _,[]=>[0]
lemma cQ (d:ac):∀ ws:W F,
  J9 d ws=match ws with | []=>[] | _::tl=>a7 d tl::J9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J9
   simp only[ih];rfl
lemma g5 (ws:W F):a6 ws=a7 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a6 ws)=lor w.s0 (a7 AB ws);rw[ih]
lemma j1 (ws:W F):b7 ws=a7 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b7 ws)=lor w.s1 (a7 AC ws);rw[ih]
def i7:W F->ℕ
 | []=>0
 | w::tl=>lor w.tt (i7 tl)
lemma S6 {w:F} {ws:W F} (hm:w ∈ ws) {r:ℕ} (ht:w.tt.testBit r=AC) :
  (i7 ws).testBit r=AC:=by
 induction ws with
 | nil=>cases hm
 | cons x tl ih =>
  simp only[i7,i1,au,af];rcases aN.mp hm with rfl | d
  . exact inl ht
  . exact inr (ih d)
lemma In {w:F} {ws:W F} (hm:w ∈ ws):w.tt<=i7 ws :=
 Cc (fun _ ht=>S6 hm ht)
lemma bB {x:ℕ} {w:F} {ws:W F} (hm:w ∈ ws):lor x w.tt<=lor x (i7 ws) :=
 Cc fun r h=>by
  simp only[i1,au,af] at h ⊢
  rcases h with hx | hw
  . exact inl hx
  . exact inr (S6 hm hw)
lemma bC {a b:F} {ws:W F} (ha:a ∈ ws) (hb:b ∈ ws):lor a.tt b.tt<=i7 ws :=
 Cc fun r h=>by
  simp only[i1,au,af] at h
  rcases h with h1 | h2
  . exact S6 ha h1
  . exact S6 hb h2
def e8:W F->W F
 | []=>[]
 | a::tl=>a::tl.reverse
lemma I8 (ws:W F):AW (e8 ws) ws:=by
 cases ws with
 | nil=>exact List.Perm.refl _
 | cons a tl=>exact List.Perm.cons a (AO tl)
lemma bV (d:ac) (ws:W F):a7 d (e8 ws)=a7 d ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,n3,A3]
lemma G1 (ws:W F):a6 (e8 ws)=a6 ws:=by
 rw[g5,g5,bV]
def g9:W F->f5
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (lor w.tt (i7 tl)) (g9 tl)
def d4:W F->f9
 | []=>.nil
 | w::tl=>.cons w (b7 tl) (a6 tl) (lor w.tt (i7 tl)) (d4 tl)
def e7 (ck:F->ac):W F->d6
 | []=>.nil
 | w::tl=>.cons w (ck w) (b7 tl) (lor w.tt (i7 tl)) (e7 ck tl)
def O0 (l:f5):W F:=f5.rec (motive:=fun _=>W F) [] (fun w _ _ _ ih=>w::ih) l
def k5 (l:f9):W F:=f9.rec (motive:=fun _=>W F) [] (fun w _ _ _ _ ih=>w::ih) l
def m2 (l:d6):W F:=d6.rec (motive:=fun _=>W F) [] (fun w _ _ _ _ ih=>w::ih) l
lemma Bl (ws:W F):O0 (g9 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::O0 (g9 tl)=w::tl;rw[ih]
lemma g4 (ws:W F):k5 (d4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k5 (d4 tl)=w::tl;rw[ih]
lemma m7 (ck:F->ac) (ws:W F):m2 (e7 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m2 (e7 ck tl)=w::tl;rw[ih]
def V6 (ws:W F) (s0 tt:ℕ) (sl:f5) (k:ℕ->ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->f5->ac) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def V7 (ws:W F) (s0 s1 tt:ℕ) (sl:f9) (k:ℕ->ℕ->ℕ->f9->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f9->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def U4 (ws:W F) (s0 s1 tt:ℕ) (sl:d6) (k:ℕ->ℕ->ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d6->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def T3 (ws:W F) (s0 s1 dup tt:ℕ) (sl:d6) (k:ℕ->ℕ->ℕ->ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->d6->ac) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def N3 (pz d:ℕ) (ws:W F) (s0 s1 tt:ℕ) (sl:d6) (k:ℕ->ℕ->ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->d6->ac) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Cz (ws:W F) (k:ℕ->f9->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>V7 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Cw (pz d:ℕ) (ws:W F) (k:ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>N3 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Jj (ws:W F) (k:ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>U4 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Iv (ws:W F) (k:ℕ->ℕ->d6->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 0 .nil)
  (fun a tl _=>T3 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Cy (ws:W F) (k:ℕ->f5->ac):ac :=
 AD (motive:=fun _=>ac) (k 0 .nil)
  (fun a tl _=>V6 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma bW (ws:W F):∀ d k,
  V6 ws (a6 d) (i7 d) (g9 d) k =
   k (a6 (ws.reverse++d)) (i7 (ws.reverse++d)) (g9 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change V6 tl (a6 (w::d)) (i7 (w::d)) (g9 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma bX (ws:W F):∀ d k,
  V7 ws (a6 d) (b7 d) (i7 d) (d4 d) k =
   k (a6 (ws.reverse++d)) (b7 (ws.reverse++d)) (i7 (ws.reverse++d)) (d4 (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change V7 tl (a6 (w::d)) (b7 (w::d)) (i7 (w::d)) (d4 (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma aK (ws:W F):∀ d k,
  U4 ws (a6 d) (b7 d) (i7 d) (e7 (fun _=>AB) d) k =
   k (a6 (ws.reverse++d)) (b7 (ws.reverse++d)) (i7 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k;change U4 tl (a6 (w::d)) (b7 (w::d)) (i7 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[ih];simp only[be,bd,AF]
lemma bN (pz d:ℕ) (ws:W F):∀ e k,
  N3 pz d ws (a6 e) (b7 e) (i7 e) (e7 (fun w=>beq (land (sub pz w.c) d) d) e) k =
   k (a6 (ws.reverse++e)) (b7 (ws.reverse++e)) (i7 (ws.reverse++e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) (ws.reverse++e)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro e k
  have h1:∀ (b:ac),beq (land (sub pz w.c) d) d=b ->
    e7 (fun w=>beq (land (sub pz w.c) d) d) (w::e) =
     .cons w b (b7 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e):=fun b hb=>by
   simp only[e7,hb]
  change AA (motive:=fun _=>ac)
   (N3 pz d tl (a6 (w::e)) (b7 (w::e)) (i7 (w::e)) (.cons w AB (b7 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (N3 pz d tl (a6 (w::e)) (b7 (w::e)) (i7 (w::e)) (.cons w AC (b7 e) (lor w.tt (i7 e)) (e7 (fun w=>beq (land (sub pz w.c) d) d) e)) k)
   (beq (land (sub pz w.c) d) d)=_
  cases hc:beq (land (sub pz w.c) d) d <;>
  . rw[<- h1 _ hc,ih];simp only[be,bd,AF]
lemma W1 (ws:W F) (k:ℕ->f5->ac) :
  Cy ws k=k (a6 ws) (g9 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change V6 tl (a6 []) (i7 []) (g9 []) _=_;rw[bW];simp only[AN,e8,g9];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g5,g5,A3]
lemma W2 (ws:W F) (k:ℕ->f9->ac) :
  Cz ws k=k (a6 ws) (d4 (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change V7 tl (a6 []) (b7 []) (i7 []) (d4 []) _=_;rw[bX];simp only[AN,e8,d4];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g5,g5,A3]
lemma V5 (pz d:ℕ) (ws:W F) (k:ℕ->d6->ac) :
  Cw pz d ws k=k (a6 ws) (e7 (fun w=>beq (land (sub pz w.c) d) d) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change N3 pz d tl (a6 []) (b7 []) (i7 []) (e7 (fun w=>beq (land (sub pz w.c) d) d) []) _=_;rw[bN];simp only[AN,e8,e7];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g5,g5,A3]
lemma Iw (ws:W F) (k:ℕ->d6->ac) :
  Jj ws k=k (a6 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change U4 tl (a6 []) (b7 []) (i7 []) (e7 (fun _=>AB) []) _=_;rw[aK];simp only[AN,e8,e7];congr 1;change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g5,g5,A3]
def f1:W F->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def d0:W F->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||d0 tl
lemma N1 (l1 l2:W F):f1 (l1++l2)=f1 l1|||f1 l2:=by
 induction l1 with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih,bk]
lemma V2 (l1 l2:W F):d0 (l1++l2)=(f1 l1&&&f1 l2)|||d0 l1|||d0 l2:=by
 induction l1 with
 | nil=>simp[f1,d0]
 | cons w tl ih =>
  simp only[ci,d0,f1,N1,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f1 tl).testBit r<;>cases (f1 l2).testBit r<;>cases (d0 tl).testBit r<;>cases (d0 l2).testBit r<;>rfl
lemma I7 (l:W F):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,N1,ih];simp[f1,bl]
lemma Im (ws:W F):f1 ws=b7 ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w.s1|||f1 tl=lor w.s1 (b7 tl);rw[ih];rfl
lemma M8 (l:W F):d0 l.reverse=d0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,V2,I7,ih];simp only[f1,d0,ct,Nat.and_zero];rw[bo,bl]
lemma Bw (ws:W F):d0 (e8 ws)=d0 ws:=by
 cases ws with
 | nil=>rfl
 | cons a tl=>simp[e8,d0,I7,M8]
lemma Zj (ws:W F):∀ d k,
  T3 ws (a6 d) (b7 d) (d0 d) (i7 d) (e7 (fun _=>AB) d) k =
   k (a6 (ws.reverse++d)) (b7 (ws.reverse++d)) (d0 (ws.reverse++d)) (i7 (ws.reverse++d)) (e7 (fun _=>AB) (ws.reverse++d)):=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w tl ih =>
  intro d k
  have hd:lor (d0 d) (land w.s1 (b7 d))=d0 (w::d):=by
   rw[<- Im];change d0 d|||(w.s1&&&f1 d)=(w.s1&&&f1 d)|||d0 d;exact bl _ _
  change T3 tl (a6 (w::d)) (b7 (w::d)) (lor (d0 d) (land w.s1 (b7 d))) (i7 (w::d)) (e7 (fun _=>AB) (w::d)) k=_;rw[hd,ih];simp only[be,bd,AF]
lemma Id (ws:W F) (k:ℕ->ℕ->d6->ac) :
  Iv ws k=k (a6 ws) (d0 ws) (e7 (fun _=>AB) (e8 ws)):=by
 cases ws with
 | nil=>rfl
 | cons a tl =>
  change T3 tl (a6 []) (b7 []) (d0 []) (i7 []) (e7 (fun _=>AB) []) _=_;rw[Zj];simp only[AN,e8,e7]
  have hs0:lor a.s0 (a6 tl.reverse)=a6 (a::tl):=by
   change lor a.s0 (a6 tl.reverse)=lor a.s0 (a6 tl);rw[g5,g5,A3]
  have d:lor (d0 tl.reverse) (land a.s1 (b7 tl.reverse))=d0 (a::tl):=by
   rw[<- Im,I7,M8];change d0 tl|||(a.s1&&&f1 tl)=(a.s1&&&f1 tl)|||d0 tl;exact bl _ _
  rw[hs0,d]
lemma Bx (ws:W F) (r:ℕ) :
  (f1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f1]
 | cons w tl ih=>simp[f1,ih]
lemma I0 (ws:W F) (r:ℕ) :
  (d0 ws).testBit r=AB ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AC->w2.s1.testBit r=AC->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d0,au,ar,BQ,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Bx,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f1 tl).testBit r=AC:=by
     rw[Bx,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def w9 (ws:W F) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma A4 (ws:W F):∀ s d k,
  w9 ws s d k=k (s|||f1 ws) (d|||(s&&&f1 ws)|||d0 ws):=by
 induction ws with
 | nil=>intro s d k;simp[w9,f1,d0]
 | cons w tl ih =>
  intro s d k;change w9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f1,i1,bk]
  . simp only[f1,d0,i1,i6];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 tl).testBit r<;>cases (d0 tl).testBit r<;>rfl
def Jm (ws:f9) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=f9.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma cG (ws:f9):∀ s d k,Jm ws s d k=w9 (k5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def j4 (d:ℕ) (w:F):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def A7 (d:ℕ) (w:F):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n0 (d:ℕ):W F->ℕ
 | []=>0
 | w::tl=>A7 d w|||n0 d tl
lemma U2 (d:ℕ) (l1 l2:W F) :
  n0 d (l1++l2)=n0 d l1|||n0 d l2:=by
 induction l1 with
 | nil=>simp[n0]
 | cons w tl ih=>simp[n0,ih,bk]
lemma Bk (d:ℕ) (l:W F):n0 d l.reverse=n0 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,U2,ih];simp[n0,bl]
lemma bF (d:ℕ) (ws:W F) (r:ℕ) :
  (n0 d ws).testBit r=ws.any (fun w=>(A7 d w).testBit r):=by
 induction ws with
 | nil=>simp[n0]
 | cons w tl ih=>simp[n0,ih]
def p5 (d:ℕ) (ws:W F) (e:ℕ) (k:ℕ->ac):ac:=AD (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma V1 (d:ℕ) (ws:W F):∀ e k,
  p5 d ws e k=(ws.all (j4 d)&&k (e|||n0 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[p5,n0]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (p5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (p5 d tl (lor e w.a0) k) (p5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[i2,ih,all_cons,j4,A7,n0,i1,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def N9 (d:ℕ) (ws:f9) (e:ℕ) (k:ℕ->ac):ac:=f9.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma cF (d:ℕ) (ws:f9):∀ e k,N9 d ws e k=p5 d (k5 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (N9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (N9 d tl (lor e w.a0) k) (N9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def j5 (f:ℕ) (ws:W F):ac:=w9 ws 0 0 fun _ d=>let e:=xor f d;p5 e ws 0 fun g=>beq g f
lemma G5 (d:ℕ) (ws:W F) :
  j5 d ws=(ws.all (j4 (d^^^d0 ws))&&beq (n0 (d^^^d0 ws) ws) d):=by
 unfold j5;rw[A4,V1];simp
def Bp (k h g f:ℕ) (i j:W F) (e:f9):ac :=
 w9 i g 0 fun s1 d1 =>
 w9 j s1 d1 fun g1 d2 =>
 Jm e g1 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    p5 d i l fun c1 =>
    p5 d j c1 fun c2 =>
    N9 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A9 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def e9 (e f d:W F):W F:=e.reverse++(f.reverse++d)
lemma T1 (g:ℕ) (nw:F) (e f:W F) (d:f9) :
  Bp g nw.s0 nw.s1 nw.a0 e f d =
   j5 g (nw::e9 e f (k5 d)):=by
 unfold Bp;rw[A4,A4,cG,A4,G5]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d0 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d0 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (k5 d))|||d0 (k5 d))) =
   d0 (nw::e9 e f (k5 d)):=by
  simp only[e9,d0,V2,N1,M8,I7];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d0 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d0 f).testBit r <;>
  cases (f1 (k5 d)).testBit r<;>cases (d0 (k5 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d0 (nw::e9 e f (k5 d)) from congrArg (g^^^·) i]
 set h:=g^^^d0 (nw::e9 e f (k5 d))
 simp only[i2,cF,V1,e9,all_cons,all_append,all_reverse,
  j4,A7,n0,U2,Bk,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ca (ws:d6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Iq (ws:d6):∀ s d k,Ca ws s d k=w9 (m2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl ih=>intro s d k;exact ih _ _ k
def E5 (d:ℕ) (ws:d6) (e:ℕ) (k:ℕ->ac):ac:=d6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ip (d:ℕ) (ws:d6):∀ e k,E5 d ws e k=p5 d (m2 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AB (E5 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (E5 d tl (lor e w.a0) k) (E5 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def S8 (j m k l:ℕ) (e:F) (h i:W F) (f:d6):ac :=
 w9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w9 i s1 d1 fun g1 d2 =>
 Ca f g1 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AB
     (p5 d h (lor g e.s0) fun c1 =>
      p5 d i c1 fun c2 =>
      E5 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (p5 d h (lor g e.a0) fun c1 =>
      p5 d i c1 fun c2 =>
      E5 d f c2 fun c3=>beq c3 j)
     (p5 d h (lor g e.s1) fun c1 =>
      p5 d i c1 fun c2 =>
      E5 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma D7 (i:ℕ) (nw d:F) (f g:W F) (e:d6) :
  S8 i nw.s0 nw.s1 nw.a0 d f g e =
   j5 i (nw::d::e9 f g (m2 e)):=by
 unfold S8;rw[A4,A4,Iq,A4,G5]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f1 f)|||d0 f) |||
    ((lor nw.s1 d.s1|||f1 f)&&&f1 g)|||d0 g) |||
    (((lor nw.s1 d.s1|||f1 f)|||f1 g)&&&f1 (m2 e))|||d0 (m2 e))) =
   d0 (nw::d::e9 f g (m2 e)):=by
  simp only[e9,d0,f1,V2,N1,M8,I7,i6,i1];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f1 f).testBit r <;>
  cases (d0 f).testBit r<;>cases (f1 g).testBit r<;>cases (d0 g).testBit r <;>
  cases (f1 (m2 e)).testBit r<;>cases (d0 (m2 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d0 (nw::d::e9 f g (m2 e)) from congrArg (i^^^·) j]
 set h:=i^^^d0 (nw::d::e9 f g (m2 e))
 simp only[i2,Ip,V1,e9,all_cons,all_append,all_reverse,
  j4,A7,n0,U2,Bk,i1,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def S7 (k h g f:ℕ) (i j:W F) (e:d6):ac :=
 w9 i g 0 fun s1 d1 =>
 w9 j s1 d1 fun g1 d2 =>
 Ca e g1 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   p5 d i l fun c1 =>
   p5 d j c1 fun c2 =>
   E5 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma S2 (g:ℕ) (nw:F) (e f:W F) (d:d6) :
  S7 g nw.s0 nw.s1 nw.a0 e f d =
   j5 g (nw::e9 e f (m2 d)):=by
 unfold S7;rw[A4,A4,Iq,A4,G5]
 have i :
   ((((0|||(nw.s1&&&f1 e)|||d0 e) |||
    ((nw.s1|||f1 e)&&&f1 f)|||d0 f) |||
    (((nw.s1|||f1 e)|||f1 f)&&&f1 (m2 d))|||d0 (m2 d))) =
   d0 (nw::e9 e f (m2 d)):=by
  simp only[e9,d0,V2,N1,M8,I7];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f1 e).testBit r<;>cases (d0 e).testBit r <;>
  cases (f1 f).testBit r<;>cases (d0 f).testBit r <;>
  cases (f1 (m2 d)).testBit r<;>cases (d0 (m2 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d0 (nw::e9 e f (m2 d)) from congrArg (g^^^·) i]
 set h:=g^^^d0 (nw::e9 e f (m2 d))
 simp only[i2,Ip,V1,e9,all_cons,all_append,all_reverse,
  j4,A7,n0,U2,Bk,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Cp (d:ℕ) (ws:W F)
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
lemma Ix (d:ℕ) (ws:W F) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Cp d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!j4 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W F) (f:W F) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (AP v1) (AP v2)) (k1 (AP v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!j4 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BM];have g:(!j4 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,i2,↓reduceIte] using this
       . simp only[ci,Nat.beq,i2];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Cp;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Jg (d:ℕ) (ws:d6)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 d6.rec (motive:=fun _=>ℕ->ℕ->ac)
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
lemma Io (d:ℕ) (ws:d6) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Jg d ws k0 k1 k2 k3=Cp d (m2 ws) k0 k1 k2 k3:=by
 have go:∀ (l:d6) (v1 v2:ℕ),
   d6.rec (motive:=fun _=>ℕ->ℕ->ac)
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
def H0 (z:ℕ) (ws:W F):ac:=AD (motive:=fun _=>ac) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma eO (z:ℕ) (ws:W F):H0 z ws=(ws.map F.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (H0 z xs) AC (beq z x.tt)=_;rw[i2,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def v5 (d z:ℕ) (ws:W F):ac:=AA (AA (AA AC AB (H0 z ws)) AB (beq z d)) AB (beq z 0)
def n2 (z:ℕ) (ws:W F):ac:=AA (AA AC AB (H0 z ws)) AB (beq z 0)
def n4 (d z:ℕ) (ws:W F):ac:=AA (AA AC AB (H0 z ws)) AB (beq z d)
lemma It {d z:ℕ} {ws:W F} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map F.tt) :
  v5 d z ws=AC:=by
 unfold v5;simp only[i2,eO]
 have b0:beq z 0=AB:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AB:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map F.tt).contains z=AB:=by
  cases h:(ws.map F.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Zl {d z:ℕ} {ws:W F} (h:v5 d z ws=AC) :
  n2 z ws=AC:=by
 unfold v5 at h;unfold n2;simp only[i2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:H0 z ws<;>simp_all
lemma Zv {d z:ℕ} {ws:W F} (h:v5 d z ws=AC) :
  n4 d z ws=AC:=by
 unfold v5 at h;unfold n4;simp only[i2] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:H0 z ws<;>simp_all
def Eh (xs d:W F) (k:W F->ac):ac:=AD (motive:=fun _=>W F->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Ju (xs:W F):∀ d k,Eh xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change Eh xs (x::d) k=_;rw[ih];simp
def Db (xs ys:W F) (k:W F->ac):ac :=
 AD (motive:=fun _=>(W F->ac)->ac) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Jq (xs ys:W F):∀ k,Db xs ys k=k (xs++ys):=by
 induction xs with
 | nil=>intro _;rfl
 | cons x tl ih=>intro k;change Db tl ys (fun r=>k (x::r))=_;rw[ih];rfl
def Ck (l:f5) (d:W F) (k:W F->ac):ac :=
 f5.rec (motive:=fun _=>W F->ac) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Cl (l:f9) (d:W F) (k:W F->ac):ac :=
 f9.rec (motive:=fun _=>W F->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Ce (l:d6) (d:W F) (k:W F->ac):ac :=
 d6.rec (motive:=fun _=>W F->ac) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Jc (l:f5):∀ d k,Ck l d k=k ((O0 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>intro d k;change Ck tl (w::d) k=_;rw[ih];simp[O0]
lemma Jd (l:f9):∀ d k,Cl l d k=k ((k5 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Cl tl (w::d) k=_;rw[ih];simp[k5]
lemma Jb (l:d6):∀ d k,Ce l d k=k ((m2 l).reverse++d):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ tl ih=>intro d k;change Ce tl (w::d) k=_;rw[ih];simp[m2]
def t1:W F->Option (F×W F)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t1 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Bo (xs:W F) (h:F):t1 (xs++[h])=some (h,xs):=by
 induction xs with
 | nil=>rfl
 | cons x tl ih =>
  cases tl with
  | nil=>rfl
  | cons y ys=>change (match t1 ((y::ys)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[ih]
def n8 (f e d:W F):W F :=
 match t1 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma cK (initP:W F) (h:F) (e d:W F) :
  n8 (initP++[h]) e d=h::(d.reverse++(e++initP)):=by
 simp[n8,Bo]
lemma B3 (f e d:W F):AW (n8 f e d) (e9 f e d):=by
 unfold n8 e9
 cases f with
 | nil =>
  simp only[t1,BN,cq];exact (List.perm_append_comm.trans ((AO e).symm.append (AO d)))
 | cons x xs =>
  have g:∃ initP h,x::xs=initP++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::xs) (by simp);exact ⟨(x::xs).dropLast,(x::xs).getLast (by simp),this.symm⟩
  rcases g with ⟨initP,h,i⟩;rw[i,Bo,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AO d).append ((AO e).symm.append (AO initP).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right d List.perm_append_comm).trans
     (by rw[bd];exact List.Perm.refl _)))
def M7 (d e:W F) (k:ac->F->W F->ac):ac :=
 AD (motive:=fun _=>(ac->F->W F->ac)->ac)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>ac)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Db e initP fun m=>k hasH h m)
lemma Bj (e f:W F) (k:ac->F->W F->ac) :
  M7 e f k =
   match t1 e with
   | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ f
   | some (h,initP)=>k AC h (f++initP):=by
 have go:∀ (l:W F) (c:ac->F->W F->ac),
   AD (motive:=fun _=>(ac->F->W F->ac)->ac)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x tl ih c=>AD (motive:=fun _=>ac) (c AC x []) (fun _ _ _=>ih fun d h tail=>c d h (x::tail)) tl)
    l c =
   match t1 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x tl ih =>
   intro c
   cases tl with
   | nil=>rfl
   | cons y ys =>
    have i:∃ h' t',t1 (y::ys)=some (h',t'):=by
     have g:=(List.dropLast_append_getLast (l:=y::ys) (by simp)).symm;exact ⟨(y::ys).getLast (by simp),(y::ys).dropLast,(congrArg t1 g).trans (Bo _ _)⟩
    obtain ⟨h',t',j⟩:=i;exact (ih (fun d h tail=>c d h (x::tail))).trans (by simp[t1,j])
 unfold M7;rw[go]
 cases t1 e with
 | none=>simp[Jq]
 | some p=>simp[Jq]
def J7 (e f:W F) (d:f5) (k:W F->ac):ac :=
 M7 e f fun hasH h m=>Ck d m fun r0=>AA (k r0) (k (h::r0)) hasH
def F0 (e f:W F) (d:f9) (k:W F->ac):ac :=
 M7 e f fun hasH h m=>Cl d m fun r0=>AA (k r0) (k (h::r0)) hasH
def A6 (e f:W F) (d:d6) (k:W F->ac):ac :=
 M7 e f fun hasH h m=>Ce d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma Cb (e f:W F) (d:f5) (k:W F->ac) :
  J7 e f d k=k (n8 e f (O0 d)):=by
 unfold J7 n8;rw[Bj]
 cases t1 e with
 | none=>simp[Jc]
 | some p=>simp[Jc]
lemma u4 (e f:W F) (d:f9) (k:W F->ac) :
  F0 e f d k=k (n8 e f (k5 d)):=by
 unfold F0 n8;rw[Bj]
 cases t1 e with
 | none=>simp[Jd]
 | some p=>simp[Jd]
lemma A5 (e f:W F) (d:d6) (k:W F->ac) :
  A6 e f d k=k (n8 e f (m2 d)):=by
 unfold A6 n8;rw[Bj]
 cases t1 e with
 | none=>simp[Jb]
 | some p=>simp[Jb]
lemma dI {l1 l2:W F} (h:AW l1 l2):f1 l1=f1 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[f1,ih]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma dH {l1 l2:W F} (h:AW l1 l2):d0 l1=d0 l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih =>
  have hs:=dI ‹_›;simp[d0,hs,ih]
 | swap x y l =>
  simp only[d0,f1];apply aw;intro r;simp only[au,ar]
  cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (d0 l).testBit r<;>rfl
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma cE (d:ℕ) {l1 l2:W F} (h:AW l1 l2):n0 d l1=n0 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n0,ih]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
lemma Ir (d:ℕ) {l1 l2:W F} (h:AW l1 l2):j5 d l1=j5 d l2:=by
 rw[G5,G5,dH h,cE _ h]
 have e:l1.all (j4 (d^^^d0 l2))=l2.all (j4 (d^^^d0 l2)):=by
  cases ha:l1.all (j4 (d^^^d0 l2))<;>cases hb:l2.all (j4 (d^^^d0 l2))
  . rfl
  . exfalso;rw[bt] at hb;have:l1.all (j4 (d^^^d0 l2))=AC:=bt.mpr (fun x hx=>hb x (h.subset hx));rw[this] at ha;cases ha
  . exfalso;rw[bt] at ha;have:l2.all (j4 (d^^^d0 l2))=AC:=bt.mpr (fun x hx=>ha x (h.symm.subset hx));rw[this] at hb;cases hb
  . rfl
 rw[e]
lemma D9 (g:ℕ) (nw:F) (e f d:W F) :
  j5 g (nw::n8 e f d)=j5 g (nw::e9 e f d) :=
 Ir g (List.Perm.cons nw (B3 e f d))
lemma z9 (h:ℕ) (nw d:F) (f g e:W F) :
  j5 h (nw::d::n8 f g e)=j5 h (nw::d::e9 f g e) :=
 Ir h (List.Perm.cons nw (List.Perm.cons d (B3 f g e)))
lemma J1 (d:ac) {l1 l2:W F} (h:AW l1 l2):a7 d l1=a7 d l2:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[n3,ih]
 | swap x y l=>simp[n3,Nat.or_left_comm]
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
def x5 (d:ℕ) (ws:W F):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Jh (d:ℕ) (ws:W F):x5 d ws=(ws.map F.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[x5];rfl
  | cons _ _=>simp[x5]
def x7 (nb:ac) (d e:ℕ) (ws:W F):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B9 (nb:ac) (f d e:ℕ) (ws:W F):ac:=AD (motive:=fun _=>ac) AB (fun a t _=>AD (motive:=fun _=>ac) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def i3 (ws:W F):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma z3 (ws:W F):i3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change i3 _+1=_+1;rw[ih]
def j2 (d tt g h f e i:ℕ) (a b:F) (k:F->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j3 (d tt g h f e i:ℕ) (a b:F) (k:F->ac):ac:=AE (motive:=fun _=>ac) AB (fun tt _=>AE (motive:=fun _=>ac) AB (fun g _=>AE (motive:=fun _=>ac) AB (fun h _=>AE (motive:=fun _=>ac) AB (fun f _=>AE (motive:=fun _=>ac) AB (fun e _=>AE (motive:=fun _=>ac) AB (fun i _=>AE (motive:=fun _=>ac) AB (fun x _=>AE (motive:=fun _=>ac) AB (fun y _=>AE (motive:=fun _=>ac) AB (fun zc _=>AE (motive:=fun _=>ac) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Cq (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (l j:W F):ac :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (a6 l) (a6 j)) a.a0;
      AE (motive:=fun _=>ac) AB (fun tt _ =>
      AE (motive:=fun _=>ac) AB (fun m _ =>
      AE (motive:=fun _=>ac) AB (fun n _ =>
       Eh l j fun r =>
        let nw:F:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (v5 k tt ws))
    (beq (land f d) d))
  (F3 ls a.tt tt)
def u5 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W F->ac) (ws:W F):W F->W F->ac:=fun l f=>AD (motive:=fun _=>W F->ac) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Cq k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev z7:=F->F->ℕ->ℕ->W F->W F->f5->ℕ->ac
abbrev r9:=F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->f9->ℕ->ac
abbrev u7:=F->ac->F->ac->ℕ->ℕ->W F->W F->d6->ℕ->ac
abbrev K9:=F->F->W F->W F->f5->ℕ->ℕ->ℕ->ℕ->ℕ->ac
abbrev L1:=F->F->W F->W F->d6->ℕ->ac
def T4 (e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (n o:W F) (i:f5) (tt k l h g:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j2 d tt k l h g m a b fun nw =>
     J7 n o i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n2 tt ws))
  (beq (land f e) e)
def T9 (k e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (o p:W F) (i:f5) (tt l m h g:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j3 d tt l m h g n a b fun nw =>
     J7 o p i fun r =>
      AE (motive:=fun _=>ac) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n4 k tt ws))
  (beq (land f e) e)
def G2 (p f d pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (n j:ℕ) (m o:W F) (k:f5) (tt:ℕ):ac :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (T4 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def G3 (m q f d pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (o j:ℕ) (n p:W F) (k:f5) (tt:ℕ):ac :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (T9 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def H2 (h j:z7) (a:F) (i:W F) (k:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s0)) AC (j a b f d i g e (lor a.tt b.tt))) AC (h a b f d i g e (land a.tt b.tt)))
  k m0 p0
def Gl (ls:ℕ) (j h:z7) (a:F) (i:W F) (k:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a b f d i g e tt) AB (ble tt ls))
     (AA (h a b f d i g e (lor a.tt b.tt)) AC (j a b f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p0
def Gk (ls:ℕ) (f j:z7) (a:F) (i:W F) (k:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s0)) AC (j a b g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a b g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a b g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p0
def P1 (ls:ℕ) (h:z7) (a:F) (j:W F) (i:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (h a b f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p0
def O3 (h:z7) (a:F) (j:W F) (i:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b d _ e ih g f =>
   AA (ih (b::g) (lor f b.s0)) AC (h a b f d j g e (lor a.tt b.tt)))
  i m0 p0
def P0 (ls:ℕ) (j h:z7) (a:F) (i:W F) (k:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a b f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (O3 h a i d (b::g) (lor f b.s0)) AC (h a b f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p0
def P2 (e h:z7) (l1:f5) (d:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih g d=>AA (ih (a::g) (lor d a.s0)) AC (H2 e h a g f [] d))
  l1 d p0
def Dy (ls:ℕ) (e g:z7) (l1:f5) (d:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ f ih h d =>
   AA (ih (a::h) (lor d a.s0)) AC (AA
     (AA (Gk ls e g a h f [] d) (Gl ls e g a h f [] d) (ble a.tt ls))
     (H2 e g a h f [] d) (beq a.tt ls)))
  l1 d p0
def P3 (ls:ℕ) (h f:z7) (l1:f5) (d:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih g d =>
   AA
    (AA (ih (a2::g) (lor d a2.s0)) AC
     (AA (P0 ls h f a2 g e [] d) (P1 ls f a2 g e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def G8 (ls:ℕ) (d e:z7) (l1:f5):ac :=
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ f _ =>
    AA (Dy ls d e l1 [] 0)
     (AA (P3 ls d e f [a] a.s0) AC (H2 d e a [] f [] 0))
     (beq a.tt ls))
   l1)
  (P2 d e l1 [] 0)
  (beq ls 0)
def Ag (m:ℕ) (dA dO:K9) (a:F) (zt zl zh:ℕ) (l:W F) (n:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Dl (n ls:ℕ) (dO:K9) (a:F) (zt zl zh:ℕ) (m:W F) (l:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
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
def Cs (n:ℕ) (dO:K9) (a:F) (zt zl zh:ℕ) (m:W F) (l:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Dk (m ls:ℕ) (dA dO:K9) (a:F) (zt zl zh:ℕ) (l:W F) (n:f5) (m0:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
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
    (AA (Cs m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Dn (g ls:ℕ) (dA dO:K9) (l1:f5) (d:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Dk g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Dl g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Dm (g:ℕ) (dA dO:K9) (l1:f5) (d:W F) (p0:ℕ):ac :=
 f5.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Ag g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def G4 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F)
  (j:f5) (_pre:W F) (_pre0:ℕ):ac :=
 let dA:=T4 e d pz f ws
 let dO:=T9 i e d pz f ws
 AA
  (f5.rec (motive:=fun _=>ac) AB
   (fun a _ _ h _ =>
    AA
     (G8 ls (G2 g e d pz f ws) (G3 i g e d pz f ws) j)
     (AA (Dn g ls dA dO h [a] a.s0) AC (Ag g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   j)
  (Dm g dA dO j [] 0)
  (beq ls 0)
def E7 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (t:ac) (a b:F) (z1 y:ℕ) (v z:W F) (s:f5) (tt i n u:ℕ):ac :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:F->W F->ac):ac :=
  AA AB
   (let x:=xor l m
    AA
     (j2 e tt n u m l x a b fun nw=>J7 v z s fun r=>k nw r)
     (j3 e tt n u m l x a b fun nw=>J7 v z s fun r=>k nw r)
     t)
   (AA (n2 tt ws) (n4 z0 tt ws) t)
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
def N4 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (p:f5) (_pre:W F) (_pre0:ℕ):ac :=
 G8 ls
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (E7 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (E7 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  p
def z6 (j m:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def D3 (ls:ℕ) (m j:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def D2 (ls:ℕ) (g m:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def C6 (ls:ℕ) (j:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def B8 (j:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def C5 (ls:ℕ) (m j:r9) (a:F) (k:W F) (l:f9) (m0:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (B8 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def C7 (f i:r9) (l2:f9) (d:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (z6 f i a h g [] e d))
  l2 d p1 p0
def C8 (ls:ℕ) (e h:r9) (l2:f9) (d:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (D2 ls e h a i g [] f d) (D3 ls e h a i g [] f d) (ble a.tt ls))
     (z6 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def C9 (ls:ℕ) (i g:r9) (l2:f9) (d:W F) (p1 p0:ℕ):ac :=
 f9.rec (motive:=fun _=>W F->ℕ->ℕ->ac) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (C5 ls i g a2 h e [] f d) (C6 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def w7 (ls:ℕ) (d e:r9) (l2:f9):ac :=
 AA
  (f9.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ f _ =>
    AA (C8 ls d e l2 [] 0 0)
     (AA (C9 ls d e f [a] a.s1 a.s0) AC (z6 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (C7 d e l2 [] 0 0)
  (beq ls 0)
def H3 (h j:u7) (a:F) (ka:ac) (i:W F) (k:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Gn (ls:ℕ) (j h:u7) (a:F) (ka:ac) (i:W F) (k:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Gm (ls:ℕ) (f j:u7) (a:F) (ka:ac) (i:W F) (k:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def P5 (ls:ℕ) (h:u7) (a:F) (ka:ac) (j:W F) (i:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def O4 (h:u7) (a:F) (ka:ac) (j:W F) (i:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def P4 (ls:ℕ) (j h:u7) (a:F) (ka:ac) (i:W F) (k:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (O4 h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def P6 (e i:u7) (l1:d6) (g:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (H3 e i a ka h f [] d))
  l1 g p1
def Dz (ls:ℕ) (d g:u7) (l1:d6) (i:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Gm ls d g a ka h f [] e) (Gn ls d g a ka h f [] e) (ble a.tt ls))
     (H3 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def P7 (ls:ℕ) (h f:u7) (l1:d6) (i:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (P4 ls h f a2 ka2 g d [] e) (P5 ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def v4 (ls:ℕ) (d e:u7) (l1:d6):ac :=
 AA
  (d6.rec (motive:=fun _=>ac) AB
   (fun a ka _ _ f _ =>
    AA (Dz ls d e l1 [] 0)
     (AA (P7 ls d e f [a] a.s1) AC (H3 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (P6 d e l1 [] 0)
  (beq ls 0)
def N5 (d:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (m n:W F) (j:d6) (tt g:ℕ):ac :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j2 d tt f i h e l a b fun nw=>A6 m n j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 tt ws)
def N8 (l d:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (n o:W F) (j:d6) (tt g:ℕ):ac :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j3 d tt f i h e m a b fun nw=>A6 n o j fun r=>AE (motive:=fun _=>ac) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n4 l tt ws)
def G6 (q f e:ℕ) (o:ℕ->ℕ->W F->ac) (ws:W F) (a b d:F) (j:ℕ) (n p:W F) (k:d6) (tt t m s g:ℕ):ac :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j2 e tt m s h g l a b fun nw=>A6 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n2 tt ws)) (S8 q h g l d n p k)) (A9 q j h l d.s0 d.a0)) (beq (land i f) f)
def G7 (s q f e:ℕ) (o:ℕ->ℕ->W F->ac) (ws:W F) (a b d:F) (j:ℕ) (n p:W F) (k:d6) (tt u m t g:ℕ):ac :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j3 e tt m t h g l a b fun nw=>A6 n p k fun r=>AE (motive:=fun _=>ac) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n4 s tt ws)) (S8 q h g l d n p k)) (A9 q j h l d.s0 d.a0)) (beq (land i f) f)
def Bv (m f e:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (j q:W F) (k:d6) (tt p i n g:ℕ):ac :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j2 e tt i n h g o a b fun nw=>A6 j q k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n2 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def By (n m f e:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (j s:W F) (k:d6) (tt q i o g:ℕ):ac :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j3 e tt i o h g p a b fun nw=>A6 j s k fun r=>AE (motive:=fun _=>ac) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n4 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def U6 (e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (i j:W F) (g:d6) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB (N5 d h ws a b i j g tt f) (beq (land f e) e)
def U7 (i e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (j k:W F) (g:d6) (tt:ℕ):ac :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB (N8 i d h ws a b j k g tt f) (beq (land f e) e)
def E0 (l e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (j f:ℕ) (i k:W F) (g:d6) (tt:ℕ):ac:=AA AB (U6 e d pz h ws a b i k g tt) (beq (lor (lor j f) (xor (land a.lo b.lo) (land a.hi b.hi))) l)
def E1 (i m e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F) (a b:F) (k f:ℕ) (j l:W F) (g:d6) (tt:ℕ):ac:=AA AB (U7 i e d pz h ws a b j l g tt) (beq (lor (lor k f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) m)
def T7 (l e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (a b g:F) (s p:ℕ) (q r:W F) (i:d6) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (G6 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (N5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def U1 (k m e d pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (a b g:F) (t q:ℕ) (r s:W F) (i:d6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (G7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (N8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def q2 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W F->ac) (ws:W F) (a:F) (ka:ac) (b:F) (kb:ac) (s r:ℕ) (p q:W F) (h:d6) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Bv j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (G6 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (G6 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (N5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def q3 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W F->ac) (ws:W F) (a:F) (ka:ac) (b:F) (kb:ac) (t s:ℕ) (q r:W F) (h:d6) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (By j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (G7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (G7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (N8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def O2 (l e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (j f:ℕ) (i k:W F) (g:d6) (tt:ℕ):ac :=
 AA
  (AA (E0 l e d pz h ws a b j f i k g tt)
       (T7 l e d pz h ws a b b j f i k g tt) kb)
  (AA (T7 l e d pz h ws a b a j f i k g tt)
       (q2 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def O6 (i m e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (k f:ℕ) (j l:W F) (g:d6) (tt:ℕ):ac :=
 AA
  (AA (E1 i m e d pz h ws a b k f j l g tt)
       (U1 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (U1 i m e d pz h ws a b a k f j l g tt)
       (q3 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Ah (i:ℕ) (dA dO:L1) (a:F) (zt zl zh:ℕ) (h:W F) (j:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g e (lor zt b.tt))
      (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    AC
    (AA AB (dA a b h g e (land zt b.tt))
     (beq (lor (lor f d) (xor (land zl b.lo) (land zh b.hi))) i)))
  j m0 p1
def Dp (j ls:ℕ) (dO:L1) (a:F) (zt zl zh:ℕ) (i:W F) (h:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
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
def Ct (j:ℕ) (dO:L1) (a:F) (zt zl zh:ℕ) (i:W F) (h:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun b _ d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC
    (AA AB (dO a b i g e (lor zt b.tt))
     (beq (lor (lor f d) (xor (lor zl b.lo) (lor zh b.hi))) j)))
  h m0 p1
def Do (i ls:ℕ) (dA dO:L1) (a:F) (zt zl zh:ℕ) (h:W F) (j:d6) (m0:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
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
    (AA (Ct i dO a zt zl zh h d (b::g) (lor f b.s1)) AC
     (AA AB (dO a b h g d (lor zt b.tt))
      (beq (lor (lor f e) (xor (lor zl b.lo) (lor zh b.hi))) i)))
    (ble q ls))
  j m0 p1
def Dr (h ls:ℕ) (dA dO:L1) (l1:d6) (g:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a2 _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (lor e a2.s1)) AC
     (AA (Do h ls dA dO a2 a2.tt a2.lo a2.hi f d [] e)
      (Dp h ls dO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 g p1
def Dq (h:ℕ) (dA dO:L1) (l1:d6) (f:W F) (p1:ℕ):ac :=
 d6.rec (motive:=fun _=>W F->ℕ->ac) (fun _ _=>AB)
  (fun a _ _ _ e ih g d =>
   AA (ih (a::g) (lor d a.s1)) AC (Ah h dA dO a a.tt a.lo a.hi g e [] d))
  l1 f p1
def U5 (i g e d ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F) (l1:d6):ac :=
 let dA:=U6 e d pz f ws
 let dO:=U7 i e d pz f ws
 AA
  (d6.rec (motive:=fun _=>ac) AB
   (fun a _ _ _ h _ =>
    AA
     (v4 ls (fun a _ b _=>E0 g e d pz f ws a b)
             (fun a _ b _=>E1 i g e d pz f ws a b) l1)
     (AA (Dr g ls dA dO h [a] a.s1) AC (Ah g dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   l1)
  (Dq g dA dO l1 [] 0)
  (beq ls 0)
def Cm (h g e d ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F):ac :=
 Cw pz e ws fun _ i =>
  v4 ls (O2 g e d pz f ws) (O6 h g e d pz f ws) i
def Cn (m l e d ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (l1d:d6) (v1:ℕ):ac :=
 let ck (w:F):=beq (land (sub pz w.c) e) e
 let drA:=E0 l e d pz k ws
 let drO:=E1 m l e d pz k ws
 let doA:=O2 l e d pz k ws
 let doO:=O6 m l e d pz k ws
 v4 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Co (m l e d ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) (l1d:d6) (v1 v2:ℕ):ac :=
 let ck (w:F):=beq (land (sub pz w.c) e) e
 let drA:=E0 l e d pz k ws
 let drO:=E1 m l e d pz k ws
 let doA:=O2 l e d pz k ws
 let doO:=O6 m l e d pz k ws
 v4 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def K0 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W F->ac) (ws:W F) (l1d:d6):ac :=
 AA
  (Jg (xor i dup) l1d
   (AA (u5 g i e h ls pz AC j ws ws []) AC (Cm g i e d ls pz f ws))
   (fun v1=>AA (u5 g i e h ls pz AC j ws ws []) AC (Cn g i e d ls pz f ws l1d v1))
   (Co g i e d ls pz f ws l1d)
   (U5 g i e d ls pz f ws l1d))
  (AA (u5 g i e h ls pz AC j ws ws []) AC
   (Cw pz e ws fun _ k =>
    v4 ls (q2 i e d pz AC f ws) (q3 g i e d pz AC f ws) k))
  (beq h i)
def M4 (j g e pz:ℕ) (q:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (t o:ℕ) (p s:W F) (k:d6) (tt:ℕ):ac :=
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
        A6 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n2 tt ws))
      (S7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def M6 (t j g e pz:ℕ) (q:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (u o:ℕ) (p s:W F) (k:d6) (tt:ℕ):ac :=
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
       (j3 e tt l n h f m a b fun nw =>
        A6 p s k fun r =>
         AE (motive:=fun _=>ac) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n4 t tt ws))
      (S7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ch (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W F->ac) (ws:W F) (l2:f9):ac :=
 let bOneG (z:ac) (a b:F) (s l t m:ℕ) (n o:W F) (f:f9) (tt e w z0:ℕ):ac :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:F->W F->ac):ac :=
   AA AB
    (AA
     (j2 g tt w z0 j i p a b fun nw=>F0 n o f fun r=>k nw r)
     (j3 g tt w z0 j i p a b fun nw=>F0 n o f fun r=>k nw r)
     z)
    (AA (n2 tt ws) (n4 zb tt ws) z)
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
       (Bp q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:F) (s l t m:ℕ) (n o:W F) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:F) (s l t m:ℕ) (n o:W F) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 w7 ls z2 za l2
def O8 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W F->ac) (ws:W F) (j:d6):ac :=
 AA
  (v4 ls (fun a _ b _=>M4 h e d pz f ws a b)
          (fun a _ b _=>M6 i h e d pz f ws a b) j)
  (Cz ws fun _ l2=>Ch i h e d ls pz f ws l2)
  (beq g h)
def O9 (za u d g ls pz:ℕ) (y:ac) (j:ℕ->ℕ->W F->ac) (ws:W F) (l2:f9):ac :=
 let bOneG (v:ac) (a b:F) (s i:ℕ) (m o:W F) (f:f9) (tt e h l:ℕ):ac :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:F->W F->ac):ac :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j2 g tt h l w p z a b fun nw=>F0 m o f fun r=>k nw r)
      (j3 g tt h l w p z a b fun nw=>F0 m o f fun r=>k nw r)
      v)
    (AA (n2 tt ws) (n4 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (j5 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:F) (s i _ _:ℕ) (m o:W F) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:F) (s i _ _:ℕ) (m o:W F) (f:f9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 w7 ls x z2 l2
def V8 (j i k g e nk:ℕ) (f:ℕ->ℕ->W F->ac) (ls pz:ℕ) (ws:W F):ac:=let sz:=i3 ws;let d:=succ nk;AA (AA AB (Cy ws fun h l0=>AA AB (AA (N4 j k g e d sz ls pz f ws l0 [] 0) (G4 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AC (x5 i ws)
def W3 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W F->ac) (ls pz:ℕ) (ws:W F):ac:=let sz:=i3 ws;let e:=succ nk;AA (AA AB (AA (AA (AA (Cz ws fun d l2=>AA (u5 h k g d ls pz AC i ws ws []) AC (O9 h k g f ls pz (beq (succ (succ sz)) e) j ws l2)) (Iv ws fun d dup l1d=>K0 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e)) (Jj ws fun d m=>AA (u5 h k g d ls pz AB i ws ws []) AC (O8 h k g f d ls pz j ws m)) (beq sz e)) (Cy ws fun d l0=>AA AB (G4 h k g f ls pz i ws l0 [] 0) (beq d k)) (beq sz (succ e))) (ble sz (succ e))) AC (x5 l ws)
def y7 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>x5 d ws,fun _ _ ws=>x5 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>x7 AB d f ws,fun _ _ ws=>x7 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun _ _ ws=>B9 AB h d f ws,fun _ _ ws=>B9 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W F->ac)×(ℕ->ℕ->W F->ac)) (fun ih0 ih1=>(V8 h d i g e (succ (succ k2)) ih0,W3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k9 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W F):ac:=if nb then (y7 g d e h f k).2 ls pz ws else (y7 g d e h f k).1 ls pz ws
lemma T5 (f e g h d k:ℕ) :
  y7 f e g h d (k+3) =
   (V8 f e h d (shiftRight d 5) (k+2)
    (y7 f e g h d (k+2)).1,
    W3 f e h d (shiftRight d 5) (k+2)
    (y7 f e g h d (k+2)).1
    (y7 f e g h d (k+2)).2):=by
 rfl
def x6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F):W h8:=if chkT then (if beq (a7 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if j5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def o3 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F)
  (a b:F) (sa sb pmCut:ℕ) (r u:W F) (h:ac):W h8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i5 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n4 v tt ws else n2 tt ws) then [] else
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
 let nw:F:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (a7 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then x6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A9 g other j n a.s0 a.a0)
  then x6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A9 g other j n b.s0 b.a0)
  then x6 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then x6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def E6 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F) (a:F) (sa:ℕ) (j:W F) :
  W F->W F->ℕ->W h8
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=c9 d b
  let r:=e9 j k g
  o3 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  o3 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  E6 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k7 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W h8
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=c9 d a
  E6 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k7 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J3 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W F) (a:F) (f:ℕ) (r k:W F):W h8 :=
 let tt:=xor h a.tt
 if !F3 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !v5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:F:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (a7 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def x8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W F):W F->W F->ℕ->W h8
 | [],_,_=>[]
 | a::post,h,d =>
  J3 g i f e sz ls pz ws a d (h.reverse++post) post ++
  x8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p6 (f g e nk:ℕ) (p:ac×h8):W (ac×h8) :=
 let sz:=i3 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (a7 AB p.2.ws) g then
   (k7 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k7 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (x8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma m8 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AC then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W F) (f:h8->ac) :
  (x6 d chkT chkS ls pz c).any f =
   if chkT then (beq (a7 AB c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (j5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold x6;cases chkT<;>cases chkS<;>cases beq (a7 AB c) d<;>cases j5 d c<;>simp
lemma Zy (nw a b:F) (e f d:W F) :
  a7 AB (nw::a::b::e9 e f d) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e9,g5,n3,B2,A3,c9,i1];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a7 AB e).testBit r<;>cases (a7 AB f).testBit r<;>cases (a7 AB d).testBit r<;>rfl
lemma aG (nw a:F) (e f d:W F) :
  a7 AB (nw::a::e9 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 simp only[e9,g5,n3,B2,A3,c9,i1];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a7 AB e).testBit r<;>cases (a7 AB f).testBit r<;>cases (a7 AB d).testBit r<;>rfl
def j6 (w g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F)
  (a b:F) (sa sb pmCut:ℕ) (v z p:W F) (h:ac):W h8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i5 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n4 w tt ws else n2 tt ws) then [] else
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
 let nw:F:=⟨tt,q,s,j,m,n,x,y,zc,znc⟩
 let r:=n8 v z p
 let other:=lor pmCut (a7 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then x6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A9 g other j n a.s0 a.a0)
  then x6 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A9 g other j n b.s0 b.a0)
  then x6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then x6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma Yy (j k h:ℕ) (d:ac) (g sz ls pz:ℕ) (ws:W F)
  (a b:F) (f e:W F) (i:ac) (P:h8->ac) :
  (j6 j k h d g sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d []) (a7 d f)) [] f e i).any P =
  (o3 j k h d g sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d []) (a7 d e)) (e9 [] e f) f i).any P:=by
 have l:lor (lor (a7 d []) (a7 d f)) (a7 d e)=lor (lor (a7 d []) (a7 d e)) (a7 d f):=by
  simp only[y8,i1,BZ];exact bl _ _
 have hr:n8 [] f e=e9 [] e f:=by simp[n8,e9,t1]
 unfold j6 o3;simp only[l,hr,List.isEmpty_nil]
lemma Yu (k n i:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W F)
  (h a b:F) (initP g f:W F) (e:ac) (P:h8->ac) :
  (j6 k n i d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (initP++[h])) (a7 d g)) (initP++[h]) g f e).any P =
  (o3 k n i d j sz ls pz ws b a (c9 d b) (c9 d a) (lor (a7 d (f++[h])) (a7 d g.reverse)) (e9 (f++[h]) g.reverse initP) initP e).any P:=by
 have s:lor (lor (a7 d (initP++[h])) (a7 d g)) (a7 d f) =
   lor (lor (a7 d (f++[h])) (a7 d g.reverse)) (a7 d initP):=by
  simp only[B2,n3,y8,A3,i1,ct];apply aw;intro r;simp only[au]
  cases (a7 d initP).testBit r<;>cases (c9 d h).testBit r<;>cases (a7 d g).testBit r<;>cases (a7 d f).testBit r<;>rfl
 have hr:n8 (initP++[h]) g f=e9 (f++[h]) g.reverse initP:=by
  simp[cK,e9]
 have v:(initP++[h]).isEmpty=AB:=by cases initP<;>rfl
 have o:(if e then lor a.tt b.tt else land a.tt b.tt)=(if e then lor b.tt a.tt else land b.tt a.tt):=by
  cases e<;>simp[bo,bl]
 have q:i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt) =
   i5 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt):=by
  rw[o];cases h1:i5 ls a.tt b.tt _<;>cases h2:i5 ls b.tt a.tt _
  . rfl
  . exfalso;rw[p4] at h2;have:=(p4 ls a.tt b.tt _).mpr (by tauto);rw[this] at h1;cases h1
  . exfalso;rw[p4] at h1;have:=(p4 ls b.tt a.tt _).mpr (by tauto);rw[this] at h2;cases h2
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
 unfold j6 o3;dsimp only;rw[q];simp only[s,hr,v,o,p,u,t,hlo,hhi,m]
 cases i5 ls b.tt a.tt (if e then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ai,ae,↓reduceIte]
   cases beq (land (if e then sub pz (lor (land b.b a.nc) (land a.b b.nc)) else sub pz (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ai,ae,↓reduceIte]
     cases (if e then n4 k (if e then lor b.tt a.tt else land b.tt a.tt) ws else n2 (if e then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ai,ae,↓reduceIte,aq];exact l _ _ _ _
lemma t8 {x:F} {tl m r:W F} (h:x::tl=m.reverse++r) :
  (m=[]/\x::tl=r)\/∃ m',m=m'++[x]/\tl=m'.reverse++r:=by
 cases hm:m.reverse with
 | nil =>
  left;have h0:m=[]:=by simpa using congrArg BU hm
  exact ⟨h0,by simpa[h0] using h⟩
 | cons y ys =>
  rw[hm] at h;simp only[ci,cs] at h;exact inr ⟨ys.reverse,by have:=congrArg BU hm;simpa[be,h.1] using this,by simpa using h.2⟩
lemma A0 {ls a b z:ℕ} (h:i5 ls a b z=AC) (h0:ls≠0) (ha:a≠ls) (hb:b≠ls):ls < z:=by
 rcases (p4 ..).mp h with rfl | rfl | rfl | hlt
 . exact absurd rfl h0
 . exact absurd rfl ha
 . exact absurd rfl hb
 . exact hlt
lemma Yx (k m j:ℕ) (d:ac) (i sz ls pz:ℕ) (ws:W F)
  (a:F) (g:W F) (P:h8->ac) :
  ∀ l e,
   (E6 k m j d i sz ls pz ws a (c9 d a) g l e (lor (a7 d g) (a7 d e))).any P=AC <->
   ∃ m1 b f,l=m1.reverse++b::f /\
    ((o3 k m j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d g) (a7 d (m1++e))) (e9 g (m1++e) f) f AB).any P=AC \/
     (o3 k m j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d g) (a7 d (m1++e))) (e9 g (m1++e) f) f AC).any P=AC):=by
 have p:∀ (g e:W F) (b:F),lor (lor (a7 d g) (a7 d e)) (c9 d b)=lor (a7 d g) (a7 d (b::e)):=fun g e b=>by
  change (a7 d g|||a7 d e)|||c9 d b=a7 d g|||(c9 d b|||a7 d e);rw[bk,bl (a7 d e) (c9 d b)]
 intro l;induction l with
 | nil =>
  intro e;simp only[E6,bc,ae,false_iff,not_exists,not_and];intro m1 b f h;cases m1.reverse<;>simp at h
 | cons b f ih =>
  intro e;simp only[E6,aq,af,p,ih (b::e)];constructor
  . rintro ((h1 | h2) | ⟨m1,b',post',o,h3⟩)
    . exact ⟨[],b,f,rfl,inl (by simpa using h1)⟩
    . exact ⟨[],b,f,rfl,inr (by simpa using h2)⟩
    . exact ⟨m1++[b],b',post',by simpa[AL,bd] using o,by simpa[bd] using h3⟩
  . rintro ⟨m1,b',post',o,h3⟩;rcases t8 o with ⟨rfl,h0⟩ | ⟨m',rfl,n⟩
    . simp only[cs] at h0;rcases h0 with ⟨rfl,rfl⟩;rcases h3 with h1 | h2
      . exact inl (inl (by simpa using h1))
      . exact inl (inr (by simpa using h2))
    . exact inr ⟨m',b',post',n,by simpa[bd] using h3⟩
lemma Yz (l n k:ℕ) (d:ac) (j sz ls pz:ℕ) (ws:W F) (P:h8->ac) :
  ∀ m f,
   (k7 l n k d j sz ls pz ws m f (a7 d f)).any P=AC <->
   ∃ p1 a i b e,m=p1.reverse++a::(i.reverse++b::e) /\
    ((o3 l n k d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (p1++f)) (a7 d i)) (e9 (p1++f) i e) e AB).any P=AC \/
     (o3 l n k d j sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d (p1++f)) (a7 d i)) (e9 (p1++f) i e) e AC).any P=AC):=by
 have o:∀ (x:F) (xs:W F),lor (a7 d xs) (c9 d x)=a7 d (x::xs):=fun x xs=>by
  change a7 d xs|||c9 d x=c9 d x|||a7 d xs;exact bl _ _
 have h0:∀ f:W F,a7 d f=lor (a7 d f) (a7 d []):=fun f=>by
  change a7 d f=a7 d f|||0;simp
 intro m;induction m with
 | nil =>
  intro f;simp only[k7,bc,ae,false_iff,not_exists,not_and];intro p1 a i b e h;cases p1.reverse<;>simp at h
 | cons a rest ih =>
  intro f;simp only[k7,aq,af,o,ih (a::f)];rw[h0 f,Yx];constructor
  . rintro (⟨i,b,e,g,h1⟩ | ⟨p1,a',i,b,e,g,h2⟩)
    . exact ⟨[],a,i,b,e,by simpa using congrArg (a::·) g,by simpa using h1⟩
    . exact ⟨p1++[a],a',i,b,e,by simpa[AL,bd] using congrArg (a::·) g,by simpa[bd] using h2⟩
  . rintro ⟨p1,a',i,b,e,p,h1⟩;rcases t8 p with ⟨rfl,h0'⟩ | ⟨p',rfl,g⟩
    . simp only[cs] at h0';rcases h0' with ⟨rfl,g⟩;exact inl ⟨i,b,e,g,by simpa using h1⟩
    . exact inr ⟨p',a',i,b,e,g,by simpa[bd] using h1⟩
lemma He (k l j:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W F) (P:h8->ac) :
  (k7 k l j d e sz ls pz ws ws [] 0).any P=AC <->
  ∃ i a g b f,e8 ws=i.reverse++a::(g.reverse++b::f) /\
   ((j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
    (j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC):=by
 have m:=Yz k l j d e sz ls pz ws P ws [];simp only[y8,AN] at m;rw[m]
 have n:∀ (h:F) (tl:W F) (dir:ac),
   (∃ i a g b f,h::tl=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (o3 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e9 i g f) f AB).any P=AC \/
     (o3 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e9 i g f) f AC).any P=AC
     else
     (j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
     (j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC)) ->
   (∃ i a g b f,h::tl.reverse=i.reverse++a::(g.reverse++b::f) /\
    (if dir then
     (j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AB).any P=AC \/
     (j6 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) i g f AC).any P=AC
     else
     (o3 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e9 i g f) f AB).any P=AC \/
     (o3 k l j d e sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d i) (a7 d g)) (e9 i g f) f AC).any P=AC)):=by
  rintro h tl dir ⟨i,a,g,b,f,q,o⟩;rcases t8 q with ⟨rfl,h0⟩ | ⟨p',rfl,p⟩
  . simp only[cs] at h0;rcases h0 with ⟨rfl,p⟩;refine ⟨[],h,f,b,g,?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simpa using this
    . cases dir<;>simpa only[↓reduceIte,ae,Yy] using o
  . refine ⟨f++[h],b,g.reverse,a,p',?_,?_⟩
    . have:=congrArg BU p;simp only[AL,be,AQ,bd,ci,cq] at this;simp only[AL,List.reverse_singleton,AF,AQ];exact congrArg (h::·) this
    . cases dir<;>simpa only[↓reduceIte,ae,Yu,AQ] using o
 cases ws with
 | nil =>
  simp only[e8];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h tl =>
  simp only[e8];constructor
  . exact fun hx=>by simpa only[↓reduceIte] using n h tl AC (by simpa only[↓reduceIte] using hx)
  . exact fun hx=>by simpa only[ae,↓reduceIte,AQ] using n h tl.reverse AB (by simpa only[ae,↓reduceIte] using hx)
lemma C4 (x:F) (xs:W F):lor (b7 xs) x.s1=b7 (x::xs):=bl _ _
lemma C2 (x:F) (xs:W F):lor (a6 xs) x.s0=a6 (x::xs):=bl _ _
lemma o6 (p m:W F) (x:F):lor (lor (b7 p) (b7 m)) x.s1=lor (b7 p) (b7 (x::m)):=by
 change (b7 p|||b7 m)|||x.s1=b7 p|||(x.s1|||b7 m);rw[bk,bl (b7 m) x.s1]
lemma o5 (p m:W F) (x:F):lor (lor (a6 p) (a6 m)) x.s0=lor (a6 p) (a6 (x::m)):=by
 change (a6 p|||a6 m)|||x.s0=a6 p|||(x.s0|||a6 m);rw[bk,bl (a6 m) x.s0]
lemma C3 (p:W F):b7 p=lor (b7 p) (b7 []):=by change b7 p=b7 p|||0;simp
lemma C1 (p:W F):a6 p=lor (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma Di (a:F):a.s1=b7 [a]:=by change a.s1=a.s1|||0;simp
lemma Dh (a:F):a.s0=a6 [a]:=by change a.s0=a.s0|||0;simp
lemma J4 {x y:ℕ} (h:ble x y=AB):y < x:=by
 by_contra d;have:=ble_eq.mpr (cz d);rw[this] at h;cases h
lemma x0 {x y:ℕ} (h:y < x):ble x y=AB:=by
 cases hb:ble x y with | false=>rfl | true=>have:=ble_eq.mp hb;omega
lemma Zq (ls:ℕ) (ws':W F) (k l:r9) :
  w7 ls k l (d4 ws')=AC ->
   ∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
    ((i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
     k a b (lor (b7 d) (b7 e)) (b7 f) (lor (a6 d) (a6 e)) (a6 f) d e (d4 f) (land a.tt b.tt)=AC) \/
     (i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
     l a b (lor (b7 d) (b7 e)) (b7 f) (lor (a6 d) (a6 e)) (a6 f) d e (d4 f) (lor a.tt b.tt)=AC)):=by
 let Goal:=∃ d a e b f,ws'=d.reverse++a::(e.reverse++b::f) /\
  ((i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
   k a b (lor (b7 d) (b7 e)) (b7 f) (lor (a6 d) (a6 e)) (a6 f) d e (d4 f) (land a.tt b.tt)=AC) \/
   (i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   l a b (lor (b7 d) (b7 e)) (b7 f) (lor (a6 d) (a6 e)) (a6 f) d e (d4 f) (lor a.tt b.tt)=AC))
 have u:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->(ls=0\/a.tt=ls) ->
   z6 k l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i z h;unfold z6 at h;simp only[d4] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . exact ⟨d,a,e,b,f,i,inl ⟨(p4 ..).mpr (by tauto),h1⟩⟩
   . exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (by tauto),h2⟩⟩
   . rw[o6,o5] at h3;exact ih (b::e) (by simpa[be,bd] using i) z h3
 have zb:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   D3 ls k l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold D3 at h;simp only[d4] at h;rw[f0,af] at h;rcases h with h1 | h2
   . simp only[i2,G9] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte,af] at h1;have za:b.tt=ls:=beq_eq.mp r;rcases h1 with ze | zd
       . exact ⟨d,a,e,b,f,i,inl ⟨(p4 ..).mpr (inr (inr (inl za))),ze⟩⟩
       . exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inl za))),zd⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases j:ble (lor a.tt b.tt) ls
       . rw[j] at h1;simp only[ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr (J4 j)))),h1⟩⟩
       . rw[j] at h1;simp at h1
   . rw[o6,o5] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
 have zc:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   D2 ls k l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold D2 at h;simp only[d4] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
   . simp only[i2] at h1
     by_cases r:beq b.tt ls=AC
     . simp only[r,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(p4 ..).mpr (inr (inr (inl (beq_eq.mp r)))),h1⟩⟩
     . simp only[r,ae,↓reduceIte] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(p4 ..).mpr (inr (inr (inr (J4 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I5 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr q))),h2⟩⟩
   . rw[o6,o5] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
 have z1:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g) ->
   C6 ls l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e i h;unfold C6 at h;simp only[d4] at h
   cases o:ble (lor a.tt (lor b.tt (i7 f))) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . simp only[i2] at h1
       cases j:ble (lor a.tt b.tt) ls
       . simp only[j,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr (J4 j)))),h1⟩⟩
       . simp only[j,↓reduceIte,ae] at h1
     . rw[o6,o5] at h2;exact ih (b::e) (by simpa[be,bd] using i) h2
   . simp only[o,i2,ae] at h
 have w:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   B8 l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold B8 at h;simp only[d4] at h;rw[f0,af] at h;rcases h with h1 | h2
   . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I5 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr q))),h1⟩⟩
   . rw[o6,o5] at h2;exact ih (b::e) (by simpa[be,bd] using i) n h2
 have z2:∀ a d g e,
   ws'=d.reverse++a::(e.reverse++g)->ls < a.tt ->
   C5 ls k l a d (d4 g) e (lor (b7 d) (b7 e)) (lor (a6 d) (a6 e))=AC->Goal:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e i n h;unfold C5 at h;simp only[d4] at h
   cases o:ble (lor b.tt (i7 f)) ls
   . simp only[o] at h;rw[f0,f0,af,af] at h;rcases h with h1 | h2 | h3
     . simp only[i2] at h1
       cases x:ble b.tt ls
       . simp only[x,ae,↓reduceIte] at h1
         cases t:ble (land a.tt b.tt) ls
         . simp only[t,ae,↓reduceIte] at h1;exact ⟨d,a,e,b,f,i,inl ⟨(p4 ..).mpr (inr (inr (inr (J4 t)))),h1⟩⟩
         . simp only[t,↓reduceIte,ae] at h1
       . simp only[x,↓reduceIte,ae] at h1
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I5 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr q))),h2⟩⟩
     . rw[o6,o5] at h3;exact ih (b::e) (by simpa[be,bd] using i) n h3
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . have q:ls < lor a.tt b.tt:=lt_of_lt_of_le n (I5 a.tt b.tt);exact ⟨d,a,e,b,f,i,inr ⟨(p4 ..).mpr (inr (inr (inr q))),h1⟩⟩
     . rw[o6,o5] at h2;exact w a d f (b::e) (by simpa[be,bd] using i) n h2
 have v:∀ g d,ws'=d.reverse++g->ls=0 ->
   C7 k l (d4 g) d (b7 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a m ih =>
   intro d i z h;unfold C7 at h;simp only[d4] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[C3 d,C1 d] at h1;exact u a d m [] (by simpa using i) (inl z) h1
   . rw[C4,C2] at h2;exact ih (a::d) (by simpa[be,bd] using i) z h2
 have y:∀ g d,ws'=d.reverse++g ->
   C8 ls k l (d4 g) d (b7 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a m ih =>
   intro d i h;unfold C8 at h;simp only[d4] at h;rw[f0,af] at h;rcases h with h1 | h2
   . rw[C3 d,C1 d,i2] at h1
     by_cases s:beq a.tt ls=AC
     . simp only[s,↓reduceIte] at h1;exact u a d m [] (by simpa using i) (inr (beq_eq.mp s)) h1
     . simp only[s,ae,↓reduceIte] at h1
       cases j:ble a.tt ls
       . rw[j] at h1;exact zc a d m [] (by simpa using i) (J4 j) h1
       . rw[j] at h1;exact zb a d m [] (by simpa using i) h1
   . rw[C4,C2] at h2;exact ih (a::d) (by simpa[be,bd] using i) h2
 have z0:∀ g d,ws'=d.reverse++g ->
   C9 ls k l (d4 g) d (b7 d) (a6 d)=AC->Goal:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 p ih =>
   intro d i h;unfold C9 at h;simp only[d4] at h
   cases o:ble (lor a2.tt (i7 p)) ls
   . simp only[o] at h;rw[f0,af] at h;rcases h with h1 | h2
     . rw[C3 d,C1 d] at h1
       cases j:ble a2.tt ls
       . rw[j] at h1;exact z2 a2 d p [] (by simpa using i) (J4 j) h1
       . rw[j] at h1;exact z1 a2 d p [] (by simpa using i) h1
     . rw[C4,C2] at h2;exact ih (a2::d) (by simpa[be,bd] using i) h2
   . simp only[o,i2,ae] at h
 intro h;unfold w7 at h;rw[i2] at h
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte] at h;exact v ws' [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws' with
   | nil=>cases h
   | cons a m =>
    simp only[d4] at h;rw[i2] at h
    by_cases s:beq a.tt ls=AC
    . simp only[s,↓reduceIte] at h;rw[f0,af] at h;rcases h with h1 | h2
      . exact u a [] m [] rfl (inr (beq_eq.mp s)) h1
      . rw[Di,Dh] at h2;exact z0 m [a] rfl h2
    . simp only[s,ae,↓reduceIte] at h;exact y (a::m) [] rfl h
lemma Zz (ls:ℕ) (ws':W F) (zo:(ws'.map F.tt).Nodup) (o m:r9)
  {e k j:W F} {a b:F} (zh:ws'=e.reverse++a::(k.reverse++b::j))
  (n:(i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
       o a b (lor (b7 e) (b7 k)) (b7 j) (lor (a6 e) (a6 k)) (a6 j) e k (d4 j) (land a.tt b.tt)=AC) \/
       (i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
       m a b (lor (b7 e) (b7 k)) (b7 j) (lor (a6 e) (a6 k)) (a6 j) e k (d4 j) (lor a.tt b.tt)=AC)) :
  w7 ls o m (d4 ws')=AC:=by
 have z0:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   z6 o m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩;unfold z6;simp only[d4];rw[f0,f0,af,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
     . exact inl h1
     . exact inr (inl h2)
   . rw[o6,o5];exact inr (inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩))
 have zp:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   D3 ls o m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t ⟨m1,hr,hm⟩;unfold D3;simp only[d4];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;left;simp only[i2,G9]
     by_cases v:beq x.tt ls=AC
     . simp only[v,↓reduceIte,af];rcases n with ⟨_,h1⟩ | ⟨_,h2⟩
       . exact inl h1
       . exact inr h2
     . simp only[v,ae,↓reduceIte];have p:x.tt≠ls:=fun he=>v (beq_eq.mpr he);rcases n with ⟨l,_⟩ | ⟨l,h2⟩
       . exact absurd (A0 l f i p) (Nat.not_lt.mpr (le_trans (M3 a.tt x.tt) t))
       . simp only[x0 (A0 l f i p),ae,↓reduceIte,h2]
   . rw[o6,o5];exact inr (ih (x::m0) f i t ⟨m',g,by simpa[bd] using hm⟩)
 have zq:∀ d m0,ls≠0->a.tt≠ls ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   D2 ls o m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i ⟨m1,hr,hm⟩;unfold D2;simp only[d4];rw[f0,f0,af,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
     . left;simp only[i2]
       by_cases v:beq x.tt ls=AC
       . simp only[v,↓reduceIte,h1]
       . simp only[v,ae,↓reduceIte];have zd:=A0 l f i (fun he=>v (beq_eq.mpr he));simp only[x0 (lt_of_lt_of_le zd (Bg a.tt x.tt)),x0 zd,ae,↓reduceIte,h1]
     . exact inr (inl h2)
   . rw[o6,o5];exact inr (inr (ih (x::m0) f i ⟨m',g,by simpa[bd] using hm⟩))
 have zk:∀ d m0,ls≠0->a.tt≠ls->a.tt<=ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C6 ls m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i t hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q
   have z2:ls < lor a.tt b.tt:=by
    rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact absurd (A0 l f i p) (Nat.not_lt.mpr (le_trans (M3 a.tt b.tt) t))
    . exact A0 l f i p
   have r:ble (lor a.tt (lor x.tt (i7 tl))) ls=AB :=
    x0 (lt_of_lt_of_le z2 (bB (ws:=x::tl) q))
   unfold C6;simp only[d4,r];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,_⟩ | ⟨_,h2⟩
     . exact absurd (A0 l f i p) (Nat.not_lt.mpr (le_trans (M3 a.tt x.tt) t))
     . left;simp only[x0 z2,h2]
   . rw[o6,o5];exact inr (ih (x::m0) f i t (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩)
 have zb:∀ d m0,
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   (m a b (lor (b7 e) (b7 k)) (b7 j) (lor (a6 e) (a6 k)) (a6 j) e k (d4 j) (lor a.tt b.tt)=AC) ->
   B8 m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨m1,h,_⟩ _;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 ⟨m1,hr,hm⟩ ze;unfold B8;simp only[d4];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
   . rw[o6,o5];exact inr (ih (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have zl:∀ d m0,ls≠0->a.tt≠ls->(∀ x ∈ d,x.tt≠ls) ->
   (∃ m1,d=m1.reverse++b::j/\k=m1++m0) ->
   C5 ls o m a e (d4 d) m0 (lor (b7 e) (b7 m0)) (lor (a6 e) (a6 m0))=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ _ ⟨m1,h,_⟩;cases m1.reverse<;>simp at h
  | cons x tl ih =>
   intro m0 f i hne ⟨m1,hr,hm⟩;have q:b ∈ x::tl:=by rw[hr];simp
   have p:b.tt≠ls:=hne b q;unfold C5;simp only[d4]
   cases zn:ble (lor x.tt (i7 tl)) ls
   . rw[f0,f0,af,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;rcases n with ⟨l,h1⟩ | ⟨_,h2⟩
       . left;simp only[i2];have zd:=A0 l f i p;simp only[x0 (lt_of_lt_of_le zd (Bg a.tt x.tt)),x0 zd,ae,↓reduceIte,h1]
       . exact inr (inl h2)
     . rw[o6,o5];exact inr (inr (ih (x::m0) f i (fun z hz=>hne z (by simp[hz])) ⟨m',g,by simpa[bd] using hm⟩))
   . have zi:b.tt<=ls:=le_trans (In (ws:=x::tl) q) (ble_eq.mp zn)
     have ze:m a b (lor (b7 e) (b7 k)) (b7 j) (lor (a6 e) (a6 k)) (a6 j) e k (d4 j) (lor a.tt b.tt)=AC:=by
      rcases n with ⟨l,_⟩ | ⟨_,h2⟩
      . exact absurd (A0 l f i p) (Nat.not_lt.mpr (le_trans (Bg a.tt b.tt) zi))
      . exact h2
     rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨m',rfl,g⟩
     . simp only[cs] at h0;rcases h0 with ⟨s,g⟩;subst s;subst g;simp only[cq] at hm;subst hm;exact inl ze
     . rw[o6,o5];exact inr (zb tl (x::m0) ⟨m',g,by simpa[bd] using hm⟩ ze)
 have za:∀ d p0,
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C7 o m (d4 d) p0 (b7 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 ⟨p1,hr,hp⟩;unfold C7;simp only[d4];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C3 e,C1 e];exact z0 tl [] ⟨k,g,by simp⟩
   . rw[C4,C2];exact inr (ih (x::p0) ⟨p',g,by simpa[bd] using hp⟩)
 have zg:∀ d p0,ls≠0 ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C8 ls o m (d4 d) p0 (b7 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f ⟨p1,hr,hp⟩;unfold C8;simp only[d4];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C3 e,C1 e,i2]
     by_cases w:beq x.tt ls=AC
     . simp only[w,↓reduceIte];exact z0 tl [] ⟨k,g,by simp⟩
     . simp only[w,ae,↓reduceIte];have i:x.tt≠ls:=fun he=>w (beq_eq.mpr he)
       cases zf:ble x.tt ls
       . exact zq tl [] f i ⟨k,g,by simp⟩
       . exact zp tl [] f i (ble_eq.mp zf) ⟨k,g,by simp⟩
   . rw[C4,C2];exact inr (ih (x::p0) f ⟨p',g,by simpa[bd] using hp⟩)
 have zj:∀ d p0,ls≠0->(∀ z ∈ d,z.tt≠ls) ->
   (∃ p1,d=p1.reverse++a::(k.reverse++b::j)/\e=p1++p0) ->
   C9 ls o m (d4 d) p0 (b7 p0) (a6 p0)=AC:=by
  intro d;induction d with
  | nil=>intro _ _ _ ⟨p1,h,_⟩;cases p1.reverse<;>simp at h
  | cons x tl ih =>
   intro p0 f hne ⟨p1,hr,hp⟩;have y:a ∈ x::tl:=by rw[hr];simp
   have q:b ∈ x::tl:=by rw[hr];simp
   have i:a.tt≠ls:=hne a y;have p:b.tt≠ls:=hne b q
   have r:ble (lor x.tt (i7 tl)) ls=AB:=by
    apply x0;rcases n with ⟨l,_⟩ | ⟨l,_⟩
    . exact lt_of_lt_of_le (A0 l f i p) (le_trans (M3 a.tt b.tt) (In (ws:=x::tl) y))
    . exact lt_of_lt_of_le (A0 l f i p) (bC (ws:=x::tl) y q)
   unfold C9;simp only[d4,r];rw[f0,af];rcases t8 hr with ⟨rfl,h0⟩ | ⟨p',rfl,g⟩
   . simp only[cs] at h0;rcases h0 with ⟨zc,g⟩;subst zc;simp only[cq] at hp;subst hp;left;rw[C3 e,C1 e]
     cases zf:ble x.tt ls
     . exact zl tl [] f i (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
     . exact zk tl [] f i (ble_eq.mp zf) (fun z hz=>hne z (by simp[hz])) ⟨k,g,by simp⟩
   . rw[C4,C2];exact inr (ih (x::p0) f (fun z hz=>hne z (by simp[hz])) ⟨p',g,by simpa[bd] using hp⟩)
 unfold w7;rw[i2]
 by_cases h0:beq ls 0=AC
 . simp only[h0,↓reduceIte];exact za ws' [] ⟨e,zh,by simp⟩
 . simp only[h0,ae,↓reduceIte];have f:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws' with
   | nil=>cases e.reverse<;>simp at zh
   | cons hd z1 =>
    simp only[d4];rw[i2]
    by_cases w:beq hd.tt ls=AC
    . simp only[w,↓reduceIte];rw[f0,af];rcases t8 zh with ⟨rfl,h0'⟩ | ⟨p',rfl,u⟩
      . simp only[cs] at h0';rcases h0' with ⟨rfl,u⟩;left;exact z0 z1 [] ⟨k,u,by simp⟩
      . have zm:∀ z ∈ z1,z.tt≠ls:=fun z hz he =>
         (bf.mp zo).1 (az.mpr ⟨z,hz,he.trans (beq_eq.mp w).symm⟩)
        right;rw[Di,Dh];exact zj z1 [hd] f zm ⟨p',u,rfl⟩
    . simp only[w,ae,↓reduceIte];exact zg (hd::z1) [] f ⟨e,zh,by simp⟩
lemma U0 (ls:ℕ) (i k:z7) (fAnd fOr:r9)
  (hA:∀ a b g d f h tt,
   i a b g (a6 h) d f (g9 h) tt =
   fAnd a b (lor (b7 d) (b7 f)) (b7 h) g (a6 h) d f (d4 h) tt)
  (hO:∀ a b g d f h tt,
   k a b g (a6 h) d f (g9 h) tt =
   fOr a b (lor (b7 d) (b7 f)) (b7 h) g (a6 h) d f (d4 h) tt)
  (ws:W F) :
  G8 ls i k (g9 ws)=w7 ls fAnd fOr (d4 ws):=by
 have n:∀ a d e f g,H2 i k a d (g9 e) f g=z6 fAnd fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H2,z6,g9,d4] at ih ⊢;rw[hA,hO,o6,ih (b::f) (lor g b.s0)]
 have t:∀ a d e f g,Gl ls i k a d (g9 e) f g=D3 ls fAnd fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gl,D3,g9,d4] at ih ⊢;rw[hA,hO,o6,ih (b::f) (lor g b.s0)]
 have u:∀ a d e f g,Gk ls i k a d (g9 e) f g=D2 ls fAnd fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gk,D2,g9,d4] at ih ⊢;rw[hA,hO,o6,ih (b::f) (lor g b.s0)]
 have r:∀ a d e f g,P1 ls k a d (g9 e) f g=C6 ls fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P1,C6,g9,d4] at ih ⊢;rw[hO,o6,ih (b::f) (lor g b.s0)]
 have m:∀ a d e f g,O3 k a d (g9 e) f g=B8 fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O3,B8,g9,d4] at ih ⊢;rw[hO,o6,ih (b::f) (lor g b.s0)]
 have s:∀ a d e f g,P0 ls i k a d (g9 e) f g=C5 ls fAnd fOr a d (d4 e) f (lor (b7 d) (b7 f)) g:=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P0,C5,g9,d4] at ih ⊢;rw[hA,hO,o6,m,ih (b::f) (lor g b.s0)]
 have q:∀ e d j,P2 i k (g9 e) d j=C7 fAnd fOr (d4 e) d (b7 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[P2,C7,g9,d4] at ih ⊢;rw[C4,ih,C3 d,n]
 have p:∀ e d j,Dy ls i k (g9 e) d j=C8 ls fAnd fOr (d4 e) d (b7 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Dy,C8,g9,d4] at ih ⊢;rw[C4,ih,C3 d,u,t,n]
 have o:∀ e d j,P3 ls i k (g9 e) d j=C9 ls fAnd fOr (d4 e) d (b7 d) j:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[P3,C9,g9,d4] at ih ⊢;rw[C4,ih,C3 d,s,r]
 unfold G8 w7
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[g9,d4] at hg ⊢;rw[Di a,hg,o l [a] a.s0,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma T6 (ck:F->ac) (ls:ℕ) (i k:u7) (fAnd fOr:r9)
  (hA:∀ a b g d f h tt,
   i a (ck a) b (ck b) g (b7 h) d f (e7 ck h) tt =
   fAnd a b g (b7 h) (lor (a6 d) (a6 f)) (a6 h) d f (d4 h) tt)
  (hO:∀ a b g d f h tt,
   k a (ck a) b (ck b) g (b7 h) d f (e7 ck h) tt =
   fOr a b g (b7 h) (lor (a6 d) (a6 f)) (a6 h) d f (d4 h) tt)
  (ws:W F) :
  v4 ls i k (e7 ck ws)=w7 ls fAnd fOr (d4 ws):=by
 have n:∀ a d e f g,H3 i k a (ck a) d (e7 ck e) f g=z6 fAnd fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[H3,z6,e7,d4] at ih ⊢;rw[hA,hO,o5,ih (b::f) (lor g b.s1)]
 have t:∀ a d e f g,Gn ls i k a (ck a) d (e7 ck e) f g=D3 ls fAnd fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gn,D3,e7,d4] at ih ⊢;rw[hA,hO,o5,ih (b::f) (lor g b.s1)]
 have u:∀ a d e f g,Gm ls i k a (ck a) d (e7 ck e) f g=D2 ls fAnd fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[Gm,D2,e7,d4] at ih ⊢;rw[hA,hO,o5,ih (b::f) (lor g b.s1)]
 have r:∀ a d e f g,P5 ls k a (ck a) d (e7 ck e) f g=C6 ls fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P5,C6,e7,d4] at ih ⊢;rw[hO,o5,ih (b::f) (lor g b.s1)]
 have m:∀ a d e f g,O4 k a (ck a) d (e7 ck e) f g=B8 fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[O4,B8,e7,d4] at ih ⊢;rw[hO,o5,ih (b::f) (lor g b.s1)]
 have s:∀ a d e f g,P4 ls i k a (ck a) d (e7 ck e) f g=C5 ls fAnd fOr a d (d4 e) f g (lor (a6 d) (a6 f)):=by
  intro a d e;induction e with | nil=>intro _ _;rfl | cons b h ih=>intro f g;dsimp only[P4,C5,e7,d4] at ih ⊢;rw[hA,hO,o5,m,ih (b::f) (lor g b.s1)]
 have q:∀ e d j,P6 i k (e7 ck e) d j=C7 fAnd fOr (d4 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[P6,C7,e7,d4] at ih ⊢;rw[C2,ih,C1 d,n]
 have p:∀ e d j,Dz ls i k (e7 ck e) d j=C8 ls fAnd fOr (d4 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a l ih=>intro d j;dsimp only[Dz,C8,e7,d4] at ih ⊢;rw[C2,ih,C1 d,u,t,n]
 have o:∀ e d j,P7 ls i k (e7 ck e) d j=C9 ls fAnd fOr (d4 e) d j (a6 d):=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro d j;dsimp only[P7,C9,e7,d4] at ih ⊢;rw[C2,ih,C1 d,s,r]
 unfold v4 w7
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>have hg:=p (a::l) [] 0;dsimp only[e7,d4] at hg ⊢;rw[Dh a,hg,o l [a] a.s1,n a [] l [] 0];rfl
 . exact q ws [] 0
lemma Hd (n k g d ls pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (l1:f5) :
  G4 n k g d ls pz j ws l1 [] 0 =
   G8 ls (G2 k g d pz j ws) (G3 n k g d pz j ws) l1:=by
 let dA:=T4 g d pz j ws;let dO:=T9 n g d pz j ws;let fA:=G2 k g d pz j ws;let fO:=G3 n k g d pz j ws
 have hF:∀ a f e i h,Ag k dA dO a a.tt a.lo a.hi f e i h=H2 fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Ag,H2] at ih ⊢;rw[ih];rfl
 have t:∀ a f e i h,Dl k ls dO a a.tt a.lo a.hi f e i h=P1 ls fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Dl,P1] at ih ⊢;rw[ih];rfl
 have p:∀ a f e i h,Cs k dO a a.tt a.lo a.hi f e i h=O3 fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Cs,O3] at ih ⊢;rw[ih];rfl
 have u:∀ a f e i h,Dk k ls dA dO a a.tt a.lo a.hi f e i h=P0 ls fA fO a f e i h:=by
  intro a f e;induction e with | nil=>intro _ _;rfl | cons b m allTT o ih=>intro i h;dsimp only[Dk,P0] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Dm k dA dO e f l=P2 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a m allTT q ih=>intro f l;dsimp only[Dm,P2] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Dn k ls dA dO e f l=P3 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 m allTT rest2 ih=>intro f l;dsimp only[Dn,P3] at ih ⊢;rw[ih,u,t]
 change G4 n k g d ls pz j ws l1 [] 0=G8 ls fA fO l1;unfold G4 G8
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma Ia (n k g d ls pz:ℕ) (j:ℕ->ℕ->W F->ac) (ws:W F) (l1:d6) :
  U5 n k g d ls pz j ws l1 =
  v4 ls (fun a _ b _=>E0 k g d pz j ws a b)
         (fun a _ b _=>E1 n k g d pz j ws a b) l1:=by
 let dA:=U6 g d pz j ws;let dO:=U7 n g d pz j ws;let fA:u7:=fun a _ b _=>E0 k g d pz j ws a b;let fO:u7:=fun a _ b _=>E1 n k g d pz j ws a b
 have hF:∀ a ka f e i h,Ah k dA dO a a.tt a.lo a.hi f e i h=H3 fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Ah,H3] at ih ⊢;rw[ih];rfl
 have t:∀ a ka f e i h,Dp k ls dO a a.tt a.lo a.hi f e i h=P5 ls fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Dp,P5] at ih ⊢;rw[ih];rfl
 have p:∀ a ka f e i h,Ct k dO a a.tt a.lo a.hi f e i h=O4 fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Ct,O4] at ih ⊢;rw[ih];rfl
 have u:∀ a ka f e i h,Do k ls dA dO a a.tt a.lo a.hi f e i h=P4 ls fA fO a ka f e i h:=by
  intro a ka f e;induction e with | nil=>intro _ _;rfl | cons b kb m allTT o ih=>intro i h;dsimp only[Do,P4] at ih ⊢;rw[ih,p];rfl
 have s:∀ e f l,Dq k dA dO e f l=P6 fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a ka m allTT q ih=>intro f l;dsimp only[Dq,P6] at ih ⊢;rw[ih,hF]
 have r:∀ e f l,Dr k ls dA dO e f l=P7 ls fA fO e f l:=by
  intro e;induction e with | nil=>intro _ _;rfl | cons a2 ka2 m allTT rest2 ih=>intro f l;dsimp only[Dr,P7] at ih ⊢;rw[ih,u,t]
 change U5 n k g d ls pz j ws l1=v4 ls fA fO l1;unfold U5 v4
 cases beq ls 0
 . cases l1 with
   | nil=>rfl
   | cons a ka m allTT q =>
    dsimp only
    cases hae:beq a.tt ls
    . rfl
    . dsimp only[dA,dO,fA,fO] at r hF ⊢;rw[r,hF]
 . exact s l1 [] 0
lemma I1 (n o j:ℕ) (d:ac) (i sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (k m:r9)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i5 ls a.tt b.tt (land a.tt b.tt)=AC ->
   k a b (lor (b7 f) (b7 g)) (b7 e) (lor (a6 f) (a6 g)) (a6 e) f g (d4 e) (land a.tt b.tt)=AC ->
   (j6 n o j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AB).any (fun s=>l s.ls s.pz s.ws)=AC)
  (t:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=AC ->
   m a b (lor (b7 f) (b7 g)) (b7 e) (lor (a6 f) (a6 g)) (a6 e) f g (d4 e) (lor a.tt b.tt)=AC ->
   (j6 n o j d i sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AC).any (fun s=>l s.ls s.pz s.ws)=AC) :
  w7 ls k m (d4 (e8 ws))=AC ->
   (k7 n o j d i sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC:=by
 intro h;obtain ⟨f,a,g,b,e,p,q⟩:=Zq ls (e8 ws) k m h;rw[He];refine ⟨f,a,g,b,e,p,?_⟩;rcases q with ⟨hp,hd⟩ | ⟨hp,hd⟩
 . exact inl (r a b f g e p hp hd)
 . exact inr (t a b f g e p hp hd)
lemma H9 (n o i:ℕ) (d:ac) (h sz ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F)
  (t:(ws.map F.tt).Nodup) (j m:r9)
  (r:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (j6 n o i d h sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AB).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (land a.tt b.tt)=AC /\
   j a b (lor (b7 f) (b7 g)) (b7 e) (lor (a6 f) (a6 g)) (a6 e) f g (d4 e) (land a.tt b.tt)=AC)
  (u:∀ a b f g e,
   e8 ws=f.reverse++a::(g.reverse++b::e) ->
   (j6 n o i d h sz ls pz ws a b (c9 d a) (c9 d b) (lor (a7 d f) (a7 d g)) f g e AC).any (fun s=>k s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=AC /\
   m a b (lor (b7 f) (b7 g)) (b7 e) (lor (a6 f) (a6 g)) (a6 e) f g (d4 e) (lor a.tt b.tt)=AC) :
  (k7 n o i d h sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC ->
   w7 ls j m (d4 (e8 ws))=AC:=by
 intro l;rw[He] at l;obtain ⟨f,a,g,b,e,p,q⟩:=l;have hnd':((e8 ws).map F.tt).Nodup:=((I8 ws).map F.tt).nodup_iff.mpr t;apply Zz ls (e8 ws) hnd' j m p;rcases q with h1 | h2
 . exact inl (r a b f g e p h1)
 . exact inr (u a b f g e p h2)
lemma Hl (n k e d ls pz:ℕ) (i:ℕ->ℕ->W F->ac)
  (ws:W F) (a b:F) (j:ℕ) (l m f:W F) :
  (AA AB
   (G2 k e (shiftRight e 5) pz i ws a b j (a6 f) l m (g9 f) (land a.tt b.tt))
   (i5 ls a.tt b.tt (land a.tt b.tt))) =
  (j6 n k e AB d (succ d) ls pz ws a b a.s0 b.s0 j l m f AB).any
   (fun s=>i s.ls s.pz s.ws):=by
 unfold G2 T4 j2 j6;simp only[i2,Cb,Bl,g5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have h:ble (succ d) d=AB:=x0 (by omega);have g:ble (succ (succ d)) d=AB:=x0 (by omega)
 cases i5 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor j (a7 AB f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) k
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e<;>cases n2 (land a.tt b.tt) ws<;>simp[h,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws<;>simp[h,g,m9]
lemma Hr (g l e d ls pz:ℕ) (j:ℕ->ℕ->W F->ac)
  (ws:W F) (a b:F) (k:ℕ) (m n f:W F) :
  (AA AB
   (G3 g l e (shiftRight e 5) pz j ws a b k (a6 f) m n (g9 f) (lor a.tt b.tt))
   (i5 ls a.tt b.tt (lor a.tt b.tt))) =
  (j6 g l e AB d (succ d) ls pz ws a b a.s0 b.s0 k m n f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G3 T9 j3 j6;simp only[i2,Cb,Bl,g5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AC:=ble_eq.mpr (by change d.succ - 1<=d;omega);have i:ble (succ d) d=AB:=x0 (by omega);have h:ble (succ (succ d)) d=AB:=x0 (by omega)
 cases i5 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (a7 AB f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e<;>cases n4 g (lor a.tt b.tt) ws<;>simp[i,h]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n4 g (lor a.tt b.tt) ws<;>simp[i,h,m9]
lemma Ih (i l d e ls pz:ℕ) (g:ℕ->ℕ->W F->ac) (ws:W F) :
  G4 i l d (shiftRight d 5) ls pz g ws (g9 (e8 ws)) [] 0=AC ->
   (k7 i l d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;rw[Hd] at h
 rw[U0 ls _ _
  (fun a b _ _ q m j k f tt=>G2 l d (shiftRight d 5) pz g ws a b q m j k (g9 (k5 f)) tt)
  (fun a b _ _ q m j k f tt=>G3 i l d (shiftRight d 5) pz g ws a b q m j k (g9 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g4])
  (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)] at h
 refine I1 i l d AB e (succ e) ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ n p;simp only[g4] at p;have o:=Hl i l d e ls pz g ws a b (lor (a6 j) (a6 k)) j k f;simp only[c9,g5] at o ⊢;rw[<- o];exact f7 n p
 . intro a b j k f _ n p;simp only[g4] at p;have o:=Hr i l d e ls pz g ws a b (lor (a6 j) (a6 k)) j k f;simp only[c9,g5] at o ⊢;rw[<- o];exact f7 n p
lemma Hm (h k d e ls pz:ℕ) (g:ℕ->ℕ->W F->ac) (ws:W F)
  (p:(ws.map F.tt).Nodup) :
  (k7 h k d AB e (succ e) ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   G4 h k d (shiftRight d 5) ls pz g ws (g9 (e8 ws)) [] 0=AC:=by
 intro o;rw[Hd]
 rw[U0 ls _ _
  (fun a b _ _ n l i j f tt=>G2 k d (shiftRight d 5) pz g ws a b n l i j (g9 (k5 f)) tt)
  (fun a b _ _ n l i j f tt=>G3 h k d (shiftRight d 5) pz g ws a b n l i j (g9 (k5 f)) tt)
  (fun _ _ _ _ _ _ _=>by simp only[g4])
  (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)]
 refine H9 h k d AB e (succ e) ls pz g ws p _ _ ?_ ?_ o
 . intro a b i j f _ hk;have m:=Hl h k d e ls pz g ws a b (lor (a6 i) (a6 j)) i j f;simp only[c9,g5] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g4,g5] using hd⟩
 . intro a b i j f _ hk;have m:=Hr h k d e ls pz g ws a b (lor (a6 i) (a6 j)) i j f;simp only[c9,g5] at m hk;rw[<- m] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g4,g5] using hd⟩
lemma T8 (i t e d sz ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F)
  (u:sz<=d) (f:ac) (a b:F) (q:ℕ) (p r g:W F) :
  (AA AB
   (let o:=sub pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (E7 i t e (shiftRight e 5) d sz pz k ws f a b q (a6 g) p r (g9 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) o
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land o e) e))
   (i5 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (j6 i t e AB d sz ls pz ws a b a.s0 b.s0 q p r g f).any (fun s=>k s.ls s.pz s.ws):=by
 have n:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have m:ble sz d=AC:=ble_eq.mpr u;have h:∀ c:ac,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:ac,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c1&&c2)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have j:∀ c1 c2 v:ac,(if c1=AC then if c2=AC then v else AB else AB)=((c2&&c1)&&v):=fun c1 c2 v=>by cases c1<;>cases c2<;>rfl
 have l:∀ x1 x2 x3 x4:ac,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold E7 j2 j3 j6
 simp only[i2,G9,Cb,Bl,g5,n,m,
  al,ak,aj,an,ao,ap]
 cases f
 . simp only[ae,↓reduceIte]
   cases i5 ls a.tt b.tt (land a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m8,m9];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
 . simp only[↓reduceIte]
   cases i5 ls a.tt b.tt (lor a.tt b.tt)
   . simp
   . simp only[↓reduceIte,ai,ae]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n4 i (lor a.tt b.tt) ws
       . simp only[aj,ae,↓reduceIte,h,bq,bc]
       . simp only[↓reduceIte,ai,ae,aq,m8,m9];rw[l];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (j _ _ _)) (j _ _ _)) (h2 _ _ _)
lemma bH (i l d e sz ls pz:ℕ) (g:ℕ->ℕ->W F->ac) (ws:W F)
  (t:sz<=e) :
  N4 i l d (shiftRight d 5) e sz ls pz g ws (g9 (e8 ws)) [] 0=AC ->
   (k7 i l d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC:=by
 intro h;unfold N4 at h
 rw[U0 ls _ _
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E7 i l d (shiftRight d 5) e sz pz g ws AB a b r m j k (g9 (k5 f)) tt n (land a.lo b.lo) (land a.hi b.hi)) (beq (land n d) d))
  (fun a b _ _ r m j k f tt=>let n:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E7 i l d (shiftRight d 5) e sz pz g ws AC a b r m j k (g9 (k5 f)) tt n (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land n d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g4])
  (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)] at h
 refine I1 i l d AB e sz ls pz g ws _ _ ?_ ?_ h
 . intro a b j k f _ o q;simp only[g4] at q;have p:=T8 i l d e sz ls pz g ws t AB a b (lor (a6 j) (a6 k)) j k f;simp only[ae,↓reduceIte,c9,g5] at p ⊢;rw[<- p];exact f7 o q
 . intro a b j k f _ o q;simp only[g4] at q;have p:=T8 i l d e sz ls pz g ws t AC a b (lor (a6 j) (a6 k)) j k f;simp only[↓reduceIte,c9,g5] at p ⊢;rw[<- p];exact f7 o q
lemma Zs (h k d e sz ls pz:ℕ) (g:ℕ->ℕ->W F->ac) (ws:W F)
  (q:(ws.map F.tt).Nodup) (p:sz<=e) :
  (k7 h k d AB e sz ls pz ws ws [] 0).any (fun s=>g s.ls s.pz s.ws)=AC ->
   N4 h k d (shiftRight d 5) e sz ls pz g ws (g9 (e8 ws)) [] 0=AC:=by
 intro hkids;unfold N4
 rw[U0 ls _ _
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (E7 h k d (shiftRight d 5) e sz pz g ws AB a b o l i j (g9 (k5 f)) tt m (land a.lo b.lo) (land a.hi b.hi)) (beq (land m d) d))
  (fun a b _ _ o l i j f tt=>let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (E7 h k d (shiftRight d 5) e sz pz g ws AC a b o l i j (g9 (k5 f)) tt m (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land m d) d))
  (fun _ _ _ _ _ _ _=>by simp only[g4])
  (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)]
 refine H9 h k d AB e sz ls pz g ws q _ _ ?_ ?_ hkids
 . intro a b i j f _ hk;have n:=T8 h k d e sz ls pz g ws p AB a b (lor (a6 i) (a6 j)) i j f;simp only[ae,↓reduceIte,c9,g5] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g4,g5] using hd⟩
 . intro a b i j f _ hk;have n:=T8 h k d e sz ls pz g ws p AC a b (lor (a6 i) (a6 j)) i j f;simp only[↓reduceIte,c9,g5] at n hk;rw[<- n] at hk;obtain ⟨hp,hd⟩:=f6 hk;exact ⟨hp,by simpa only[g4,g5] using hd⟩
lemma Bt (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W F->ac) (ws:W F)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   u5 i l e j ls pz d k ws o g=AC ->
    (x8 i l e f sz ls pz ws o g (a6 g)).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have p:ble sz f=AC:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (u5 i l e j ls pz d k ws m (a::g)) AC _=AC at h;rw[f0,af] at h;simp only[x8,aq,af];rcases h with h1 | h2
  . left;unfold J3;simp only[Cq,i2,Ju,g5] at h1
    by_cases hw:beq (lor j a.s1) l=AC
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:F3 ls a.tt (xor i a.tt)=AC
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AC
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:v5 i (xor i a.tt) ws=AC
          . simp only[hf,↓reduceIte,G9,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m8,List.any_cons,bc,bq,p,ak,
             <- u,g5,af]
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
lemma F7 (j e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (i f:ℕ) (k l:W F) (g:d6) (tt:ℕ) :
  E0 j e d pz h ws a b i f k l g tt =
  q2 j e d pz AB h ws a AB b AB i f k l g tt:=by
 unfold E0 U6 q2;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[i2]
lemma F8 (i k e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a b:F) (j f:ℕ) (l m:W F) (g:d6) (tt:ℕ) :
  E1 i k e d pz h ws a b j f l m g tt =
  q3 i k e d pz AB h ws a AB b AB j f l m g tt:=by
 unfold E1 U7 q3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[i2]
lemma I9 (l e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (j f:ℕ) (i k:W F) (g:d6) (tt:ℕ) :
  O2 l e d pz h ws a ka b kb j f i k g tt =
  q2 l e d pz AB h ws a ka b kb j f i k g tt:=by
 unfold O2
 cases ka<;>cases kb
 . exact F7 ..
 . simp[T7,q2,i2]
 . simp[T7,q2,i2]
 . rfl
lemma J2 (i m e d pz:ℕ) (h:ℕ->ℕ->W F->ac) (ws:W F)
  (a:F) (ka:ac) (b:F) (kb:ac) (k f:ℕ) (j l:W F) (g:d6) (tt:ℕ) :
  O6 i m e d pz h ws a ka b kb k f j l g tt =
  q3 i m e d pz AB h ws a ka b kb k f j l g tt:=by
 unfold O6
 cases ka<;>cases kb
 . exact F8 ..
 . simp[U1,q3,i2]
 . simp[U1,q3,i2]
 . rfl
lemma Ba {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W F->ac} {ws:W F}
  {a:F} {ka:ac} {b:F} {kb:ac} {k f:ℕ} {j l:W F} {g:d6} {tt:ℕ} :
  q2 m e d pz w0 i ws a AB b AB k f j l g tt=AC ->
  q2 m e d pz w0 i ws a ka b kb k f j l g tt=AC:=by
 unfold q2;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i2]<;>tauto
lemma Bb {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W F->ac} {ws:W F}
  {a:F} {ka:ac} {b:F} {kb:ac} {l f:ℕ} {k m:W F} {g:d6} {tt:ℕ} :
  q3 j n e d pz w0 i ws a AB b AB l f k m g tt=AC ->
  q3 j n e d pz w0 i ws a ka b kb l f k m g tt=AC:=by
 unfold q3;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[i2]<;>tauto
abbrev e6 (guard:ℕ) (isOr:ac) (a b:F):F :=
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
abbrev E4 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W F->ac) (ws:W F) (isOr:ac) (a b:F) (pre mid post:W F):ac :=
 z8 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (z8 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    z8 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    z8 (xor zlo zhi) fun zs1 =>
    z8 (lor (lor (lor (b7 pre) (b7 mid)) (b7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:F->W F->ac):ac :=
      AA AB (z8 (land zlo zs1) fun zs0=>z8 (xor zs1 zs0) fun za0=>AA (j2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>F0 pre mid (d4 post) fun r=>k nw r) (j3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>F0 pre mid (d4 post) fun r=>k nw r) isOr) (AA (n2 tt ws) (n4 cell tt ws) isOr)
     AA (AA (AA (z8 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (j5 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (z8 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (z8 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma S3 (nw a b:F) (e f d:W F) :
  a7 AB (AA (nw::b::a::n8 e f d) (nw::a::b::n8 e f d) e.isEmpty) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 have hp:AW (AA (nw::b::a::n8 e f d) (nw::a::b::n8 e f d) e.isEmpty)
   (nw::a::b::e9 e f d):=by
  cases e.isEmpty
  . exact (List.Perm.cons nw (List.Perm.swap a b _)).trans (List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (B3 e f d))))
  . exact List.Perm.cons nw (List.Perm.cons a (List.Perm.cons b (B3 e f d)))
 rw[J1 AB hp];exact Zy nw a b e f d
lemma D8 (nw a:F) (e f d:W F) :
  a7 AB (nw::a::n8 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 rw[J1 AB (List.Perm.cons nw (List.Perm.cons a (B3 e f d)))];exact aG nw a e f d
lemma dN (m j d e sz ls pz:ℕ) (u k:ℕ->ℕ->W F->ac) (ws:W F)
  (zl:succ sz=e) :
  K0 m j d (shiftRight d 5) (a6 ws) (d0 ws) ls pz u k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k7 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC \/
   u5 m j d (a6 ws) ls pz AC u ws ws []=AC:=by
 have zc:ble (sub sz 1) e=AC:=ble_eq.mpr (by change sz - 1<=e;omega);have zb:ble sz e=AC:=ble_eq.mpr (by omega);have za:ble (succ sz) e=AC:=ble_eq.mpr (by omega);have zf:beq sz e=AB:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have ze:beq (succ sz) e=AC:=beq_eq.mpr zl;have zd:beq (succ (succ sz)) e=AB:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have x:∀ (ck':F->ac) (q:ac) a b g i f,
   e8 ws=g.reverse++a::(i.reverse++b::f) ->
   i5 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if q then q3 m j d (shiftRight d 5) pz (beq (a6 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b7 g) (b7 i)) (b7 f) g i (e7 ck' f) (lor a.tt b.tt)
    else q2 j d (shiftRight d 5) pz (beq (a6 ws) j) k ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b7 g) (b7 i)) (b7 f) g i (e7 ck' f) (land a.tt b.tt))=AC ->
   (j6 m j d AC e sz ls pz ws a b a.s1 b.s1 (lor (b7 g) (b7 i)) g i f q).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[q2,q3,ae,↓reduceIte] at o h;obtain ⟨zm,h⟩:=f6 h;rw[f0,f0,f0,af,af,af] at h;unfold j6
   simp only[ae,↓reduceIte,o,zm,ai,zc,zb,za,zf,ze,zd,
    aj,ak,an,ao,ap,j1]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1
     first | unfold N5 at h1 | unfold N8 at h1
     obtain ⟨hf,h1⟩:=f6 h1;simp only[j1] at hb
     (first | unfold j2 at h1 | unfold j3 at h1);simp only[A5,m7] at h1
     simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f6 h2;obtain ⟨hb,h2⟩:=f6 h2;simp only[j1] at hb
     first | unfold G6 at h2 | unfold G7 at h2
     obtain ⟨zi,h2⟩:=f6 h2;obtain ⟨v,h2⟩:=f6 h2;simp only[j1] at v;obtain ⟨r,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
     (first | unfold j2 at h2 | unfold j3 at h2);simp only[A5,m7] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af]
     first
     | (have hd:=D7 j (e6 d AB a b) a g i (e7 ck' f);simp only[m7,<- z9,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=D7 j (e6 d AC a b) a g i (e7 ck' f);simp only[m7,<- z9,e6,↓reduceIte] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zi,hb⟩,v⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f6 h3;obtain ⟨hb,h3⟩:=f6 h3;simp only[j1] at hb
     first | unfold G6 at h3 | unfold G7 at h3
     obtain ⟨zh,h3⟩:=f6 h3;obtain ⟨v,h3⟩:=f6 h3;simp only[j1] at v;obtain ⟨r,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
     (first | unfold j2 at h3 | unfold j3 at h3);simp only[A5,m7] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af]
     first
     | (have hd:=D7 j (e6 d AB a b) b g i (e7 ck' f);simp only[m7,<- z9,e6,ae,↓reduceIte] at hd;rw[hd] at r)
     | (have hd:=D7 j (e6 d AC a b) b g i (e7 ck' f);simp only[m7,<- z9,e6,↓reduceIte] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,v⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zg,h4⟩:=f6 h4;have z2:a6 (e8 ws)=j:=by rw[G1];exact beq_eq.mp zg
     first | unfold Bv at h4 | unfold By at h4
     obtain ⟨z1,h4⟩:=f6 h4;obtain ⟨z,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at z=>arg 1;arg 1;rw[<- z2]
     (first | unfold j2 at h4 | unfold j3 at h4);simp only[A5,m7] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af]
     first
     | (have hc:=(S3 (e6 d AB a b) a b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     | (have hc:=(S3 (e6 d AC a b) a b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at z)
     right;exact ag.mpr ⟨z1,ag.mpr ⟨z,h4⟩⟩)
 let ck (w:F):=beq (land (sub pz w.c) d) d
 have y:∀ (ck':F->ac) (fA fO:u7),
   (∀ a b p l g i f tt,fA a (ck' a) b (ck' b) p l g i f tt=AC->q2 j d (shiftRight d 5) pz (beq (a6 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   (∀ a b p l g i f tt,fO a (ck' a) b (ck' b) p l g i f tt=AC->q3 m j d (shiftRight d 5) pz (beq (a6 ws) j) k ws a (ck a) b (ck b) p l g i f tt=AC) ->
   v4 ls fA fO (e7 ck' (e8 ws))=AC ->
    (k7 m j d AC e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro ck' fA fO zo zn z0
  rw[T6 ck' ls fA fO
   (fun a b p l _ _ g i f tt=>fA a (ck' a) b (ck' b) p l g i (e7 ck' (k5 f)) tt)
   (fun a b p l _ _ g i f tt=>fO a (ck' a) b (ck' b) p l g i (e7 ck' (k5 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g4])
   (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)] at z0
  exact I1 m j d AC e sz ls pz k ws _ _
   (fun a b g i f t o h=>by simpa only[c9,j1] using x ck' AB a b g i f t o (by simpa only[g4,ae,↓reduceIte] using zo a b _ _ g i _ _ h))
   (fun a b g i f t o h=>by simpa only[c9,j1] using x ck' AC a b g i f t o (by simpa only[g4,↓reduceIte] using zn a b _ _ g i _ _ h)) z0
 unfold K0
 cases n:beq (a6 ws) j
 . rw[Io,m7,Ix]
   cases (e8 ws).filter (fun w=>!j4 (xor j (d0 ws)) w) with
   | nil =>
    rw[f0,af];rintro (hb | hu)
    . left;unfold Cm at hb;rw[V5] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,I9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,J2];exact id) hb
    . exact inr hu
   | cons u1 zk =>
    cases zk with
    | nil =>
     rw[f0,af];rintro (hb | hu)
     . left;unfold Cn at hb
       exact y (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[I9] at h;exact h) | (rw[F7] at h;exact Ba h))
        (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h<;>first | (rw[J2] at h;exact h) | (rw[F8] at h;exact Bb h)) hb
     . exact inr hu
    | cons u2 zj =>
     cases zj with
     | nil =>
      intro hb;left;unfold Co at hb
      exact y (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[I9] at h;exact h) | (rw[F7] at h;exact Ba h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u2.tt<;>simp only[ha,hb'] at h<;>first | (rw[J2] at h;exact h) | (rw[F8] at h;exact Bb h)) hb
     | cons u3 tl3 =>
      intro hb;left;rw[Ia] at hb;exact y (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F7] at h;exact Ba h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[F8] at h;exact Bb h) hb
 . rw[f0,af];rintro (hb | hu)
   . left;rw[V5] at hb;exact y ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) hb
   . exact inr hu
lemma dM (l j e d ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F) :
  O8 l j e (shiftRight e 5) (a6 ws) ls pz k ws (e7 (fun _=>AB) (e8 ws))=AC ->
   (k7 l j e AC d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AC:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AC:=beq_eq.mpr rfl;have v:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold O8
 cases beq (a6 ws) j
 . intro x
   rw[T6 (fun _=>AB) ls _ _
    (fun a b y p _ _ g i f tt=>M4 j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun a b y p _ _ g i f tt=>M6 l j e (shiftRight e 5) pz k ws a b y p g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g4])
    (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)] at x
   refine I1 l j e AC d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[M4,M6] at h;simp only[g4] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨z,h⟩:=f6 h;obtain ⟨m,h⟩:=f6 h;obtain ⟨n,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[j1] at hb m;rw[f0] at m
    (first | unfold j2 at h | unfold j3 at h);simp only[A5,m7] at h
    unfold j6
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     aq,bc,m8,m9,af,bq,c9]
    first
    | (have hd:=S2 j (e6 e AB a b) g i (e7 (fun _=>AB) f);simp only[m7,<- D9,e6,ae,↓reduceIte] at hd;rw[hd] at n)
    | (have hd:=S2 j (e6 e AC a b) g i (e7 (fun _=>AB) f);simp only[m7,<- D9,e6,↓reduceIte] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[W2];unfold Ch;refine I1 l j e AC d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f6 h;rw[f0,af] at h;unfold j6
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,c9]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f6 h1;simp only[j1] at hb;obtain ⟨m,h1⟩:=f6 h1;simp only[j1] at m;obtain ⟨n,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1
      (first | unfold j2 at h1 | unfold j3 at h1);simp only[u4,g4] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq]
      first
      | (have hd:=T1 j (e6 e AB a b) g i (d4 f);simp only[g4,<- D9,e6,ae,↓reduceIte] at hd;rw[hd] at n)
      | (have hd:=T1 j (e6 e AC a b) g i (d4 f);simp only[g4,<- D9,e6,↓reduceIte] at hd;rw[hd] at n)
      rw[f0] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f0,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f6 h2;obtain ⟨z1,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j2 at h2 | unfold j3 at h2);simp only[u4,g4] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq]
        first
        | (have hc:=(D8 (e6 e AB a b) a g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D8 (e6 e AC a b) a g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f6 h3;obtain ⟨z0,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j2 at h3 | unfold j3 at h3);simp only[u4,g4] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq]
        first
        | (have hc:=(D8 (e6 e AB a b) b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(D8 (e6 e AC a b) b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma dP (m n e d sz ls pz:ℕ) (k:ℕ->ℕ->W F->ac) (ws:W F)
  (hsz:succ sz < d) :
  O9 m n e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) k ws (d4 (e8 ws))=AC ->
   (k7 m n e AC d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have u:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have w:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j f,
   e8 ws=i.reverse++a::(j.reverse++b::f) ->
   i5 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   E4 m n e d sz pz k ws l a b i j f=AC ->
   (j6 m n e AC d sz ls pz ws a b a.s1 b.s1 (lor (b7 i) (b7 j)) i j f l).any (fun s=>k s.ls s.pz s.ws)=AC:=by
  intro l a b i j f _ g h
  cases l<;>(
   simp only[E4,ae,↓reduceIte] at g h;rw[j0] at h;obtain ⟨z,h⟩:=f6 h;rw[j0,j0,j0,j0,f0,f0,f0,af,af,af] at h;unfold j6
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,j1]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f6 h1;obtain ⟨hf,h1⟩:=f6 h1;simp only[j1] at hb;rw[j0,j0] at h1;(first | unfold j2 at h1 | unfold j3 at h1);simp only[u4,g4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f6 h2;simp only[j1] at hb;rw[j0] at h2;obtain ⟨y,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2;rw[j0,j0] at h2;(first | unfold j2 at h2 | unfold j3 at h2);simp only[u4,g4] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f6 h3;simp only[j1] at hb;rw[j0] at h3;obtain ⟨x,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3;rw[j0,j0] at h3;(first | unfold j2 at h3 | unfold j3 at h3);simp only[u4,g4] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[j0] at h4;obtain ⟨q,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4;rw[j0,j0] at h4;(first | unfold j2 at h4 | unfold j3 at h4);simp only[u4,g4] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m8,m9,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f6 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold O9
 exact I1 m n e AC d sz ls pz k ws _ _
  (fun a b i j f p g h=>by simpa only[c9,j1] using o AB a b i j f p g (by simpa only[E4,j0,ae,↓reduceIte] using h))
  (fun a b i j f p g h=>by simpa only[c9,j1] using o AC a b i j f p g (by simpa only[E4,j0,↓reduceIte] using h))
lemma cZ (f i m g e k2:ℕ) (p:ac×h8) :
  k9 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AC ->
   (x5 i p.2.ws||(p6 f g e (succ (succ k2)) p).any
    (fun q=>k9 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases s:p.1
 . unfold k9 p6;simp only[s,ae,↓reduceIte,aj,an,T5];unfold V8;simp only[f0,W1,g5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs]
     cases n:beq (i3 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:i3 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r;have hne:i3 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at n;cases n
        omega
       exact bH f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ p.2.ws w d
     . rw[n] at d;rw[beq_eq.mp n];exact Ih f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
 . unfold k9 p6;simp only[s,↓reduceIte,ai,ao,T5];unfold W3;simp only[f0,W1,W2,Iw,Id,g5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f6 d;have hle_all:i3 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (i3 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AV,bs,af];have hneT:i3 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by rw[beq_eq.mpr he] at j;cases j
       cases l:beq (i3 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d;have hne0:i3 p.2.ws≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (i3 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d;have hne1:succ (i3 p.2.ws)≠succ (succ (succ k2)):=fun he=>by rw[beq_eq.mpr he] at k;cases k
           have v:succ (i3 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact dP f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Bt f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;have t:succ (i3 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases dN f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws t (by simpa[g5] using d) with hb | hu
           . exact inl hb
           . exact inr (Bt f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g5] using hu))
       . rw[l] at d;rw[af] at d;have u:i3 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact dM f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[g5] using hb)
         . right
           have y:AB=ble (succ (i3 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (i3 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Bt f g e (a7 AB p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f6 d;simp only[o,↓reduceIte,AV,bs];rw[beq_eq.mp j];exact Ih f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws d
lemma Ho (f d g i e k2:ℕ) (ps:W (ac×h8))
  (k:ps.all (fun p=>!x5 d p.2.ws)=AC)
  (j:(ps.flatMap (p6 f i e (succ (succ k2)))).all
   (fun q=>!k9 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  ps.all (fun p=>!k9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bt] at k j ⊢;intro p hp;have hg:x5 d p.2.ws=AB:=by simpa using k p hp
 rw[cj]
 cases h:k9 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=cZ f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p6 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma F6 (g d f h e k2:ℕ) (rs:W h8)
  (j:rs.all (fun s=>!x5 d s.ws)=AC)
  (i:(rs.flatMap (fun s=>p6 g h e (succ (succ k2)) (AC,s))).all
   (fun q=>!k9 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AC) :
  rs.all (fun s=>!k9 g d f h e (succ (succ (succ k2))) AC s.ls s.pz s.ws)=AC:=by
 have h1:=Ho g d f h e k2 (rs.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g0 (ws:W F):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A8 (f d e k:ℕ) (l:W F):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g0 l)) d) d&&beq (a7 (!beq l.length (k+1)) l) f&&(if beq l.length k then j5 f l else AC)
end FastEval
section Soundness
def O1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b9 x l<=1/\(b9 x l=1->P l)
structure e4 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t7 pairs w.tt
 hhi:w.hi=t6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o8 lanes.length^^^w.c
lemma o2 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (hw:e4 M e d w) :
  O1 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨hw.hc ▸ u8 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,q6];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ci i g;refine ⟨h1,fun he=>(w5 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:e4 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,v0,u9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:e4 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v0,u9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma y5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:e4 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AB:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,v0,u9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma cB {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:e4 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma eD {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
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
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o8 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,dZ]
 . rw[ha.hhi,hb.hhi,dX]
 . refine ⟨u8 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[q6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ci u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨w3 ha.hb.1,fun l hl=>?_⟩;rw[w6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9,uP (h2 he).1,vP (h2 he).2,cm]
lemma eP {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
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
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o8 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[v3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,eN]
 . rw[ha.hhi,hb.hhi,eF]
 . refine ⟨w3 ha.ha.1,fun l hl=>?_⟩;rw[w6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v3,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u8 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[q6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ci u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v3];rcases h2 he with h | h
   . rw[uP h,bl,E2 (by rw[bn,cm])]
   . rw[vP h,E2 (by rw[bn,cm])]
lemma eE {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:F}
  (j:∀ pq ∈ d,M.testBit pq.1=AC/\M.testBit pq.2=AC)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e4 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e4 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,eA (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,dY (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,v0,u9]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[N0 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cx,cy hl];exact cc hl
   dsimp only;rw[N0 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma cO {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:F} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e4 M o e a) (hb:e4 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=b9 pz l)
  (v:∀ l < e.length,b9 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:F),e4 M o e w->∀ l < e.length,¬(b9 w.a l=1/\b9 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cx,cy hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Iu (Bn _) (o2 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Iu (Bn _) (o2 hb).1;have x:a.c < 64^e.length:=(o2 ha).1;have hbc_lt:b.c < 64^e.length:=(o2 hb).1
 have j:=Bc e.length pz (a.c&&&b.c) m (w3 x) (fun l hl=>by
  rw[w6];have:=v l hl;have:=((o2 ha).2 l hl).1;have:=((o2 hb).2 l hl).1;have:=(W0 (by omega:b9 a.c l<=1) (by omega:b9 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i6,i1]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=u8 (w3 ha.ha.1) (w3 hb.ha.1);have k:zc < 64^e.length:=u8 (u8 ha.ha.1 hb.ha.1) (w3 ha.hb.1)
   have f:∀ l < e.length,b9 d l<=1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=cD h1 h2 h3 h4 h5 h6
    have t:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw[ha.hnc,ha.hc,N2,M1 _ _ hl,q6]
    have s:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw[hb.hnc,hb.hc,N2,M1 _ _ hl,q6]
    have z:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw[ha.hc,q6]
    have y:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw[hb.hc,q6]
    simpa[d,zc,q6,w6,t,s,z,y] using u
   have i:=m6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ic e.length _ _ i.1 h.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=u8 (w3 ha.hb.1) (w3 hb.hb.1);have k:zc < 64^e.length:=u8 (w3 ha.ha.1) (u8 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b9 d l<=1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=cM h1 h2 h3 h4 h5 h6
    have t:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw[ha.hnc,ha.hc,N2,M1 _ _ hl,q6]
    have s:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw[hb.hnc,hb.hc,N2,M1 _ _ hl,q6]
    have z:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw[ha.hc,q6]
    have y:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw[hb.hc,q6]
    simpa[d,zc,q6,w6,t,s,z,y] using u
   have i:=m6 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m6 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ic e.length _ _ i.1 h.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Zt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:F}
  (ha:e4 M e d a) (hb:e4 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b9 (a.c&&&b.c) l<=b9 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,w6,q6]
 . exact aO h1 h2 h3 h4
 . exact aZ h1 h2 h3 h4
lemma dT (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma eC (M p q:ℕ) (hp:M.testBit p=AC) (hq:M.testBit q=AC)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma J5 (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma dG (M p q a b z:ℕ) (hz:z ∈ f2 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f2,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma I2 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AC/\f.testBit pq.1=AC /\
            M.testBit pq.2=AC/\f.testBit pq.2=AB)
  {nu:ℕ} {zs:W ℕ} {ws:W F} (k:∀ w ∈ ws,e4 M e i w)
  (h:i9 (f2 M) (g3 M) f nu zs (ws.map F.tt).toFinset) :
  a7 AC ws=2^e.length - 1:=by
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Zh (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (dT M e[r].1 e[r].2) (eC M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AC;rw[n5 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AC at j;rw[n5 (k w hw)] at j;simp[hr] at j
lemma Bh {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {zs:W ℕ} {ws:W F} (i:∀ w ∈ ws,e4 M d f w)
  (h:i9 (f2 M) (g3 M) e 0 zs (ws.map F.tt).toFinset) :
  a7 AB ws=2^d.length - 1:=by
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Zi (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    k (J5 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AC at g;rw[n9 (i w hw)] at g;simp[hr] at g
lemma F9 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
            M.testBit pq.2=AC/\e.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W F} (n:(ws.map F.tt).Nodup)
  (l:∀ w ∈ ws,e4 M d g w)
  (h:i9 (f2 M) (g3 M) e nu zs (ws.map F.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  a7 AB ws=2^d.length - 1:=by
 have f:=p9 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m3,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AC/\e.testBit d[r].2=AB:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Bf (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
    o (J5 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC;rw[n9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c9 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AC at i;rw[n9 (l w hw)] at i;simp[hr] at i
lemma Ax {M j:ℕ} {d:W (ℕ×ℕ)}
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
      obtain ⟨w,hw,hd⟩:=Bf (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
       ⟨o.2.1,o.2.2.2⟩ (J5 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases J5 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases J5 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases dG M d[r].1 d[r].2 a b w hz z1 with h1 | h2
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
    obtain ⟨w,hw,hd⟩:=Bf (fun w=>w.testBit d[r].1=AC/\w.testBit d[r].2=AB)
     ⟨o.2.1,o.2.2.2⟩ (J5 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,de _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Hv {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W F) (h:∀ w ∈ ws,e4 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map F.tt).toFinset) (hS:S ⊆ (ws.map F.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AC/\u.testBit e[r].2=AB) \/
   (∃ u ∈ S,u.testBit e[r].1=AB/\u.testBit e[r].2=AC)) :
  j5 (2^e.length - 1) ws=AC:=by
 rw[G5,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d0 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AB:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i6,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AC:=by rw[n5 (h w hw)];simp[hr,l.1,l.2]
  have k:(d0 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n5 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n5 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AC:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AB:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i6,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[y5 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AC:=by rw[n5 (h w hw)];simp[hr,m.1,m.2]
  have k:(d0 ws).testBit r=AB:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d0 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n5 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AC:=by rw[n5 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold j4;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact da.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[bF,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact da.mp q hu (x w hw o))
       unfold A7;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AC
       . simp only[t,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AC:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold A7;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AC
       . simp only[s,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[y5 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(A7 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold A7 at n;split_ifs at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
       . rw[y5 (h w hw)] at n;simp[hr] at n
       . rw[n9 (h w hw)] at n;simp[hr] at n
lemma Bd {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
            M.testBit pq.2=AC/\d.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {ws:W F} (m:(ws.map F.tt).Nodup)
  (j:∀ w ∈ ws,e4 M f l w)
  (h:i9 (f2 M) (g3 M) d nu zs (ws.map F.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  j5 (2^f.length - 1) ws=AC:=by
 have g:=p9 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=F9 hp m j h (Nat.le_refl _) (by omega);refine Hv ws j (ws.map F.tt).toFinset ∅ (df _) (BE _) (AM _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m3,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AC at e;rw[n9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Ax hp zs nu (ws.map F.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Hv ws j R S hR hS n q
lemma bG {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw:F} {r:W F} (z0:((nw::r).map F.tt).Nodup)
  (s:∀ w ∈ nw::r,e4 M d p w)
  (h:i9 (f2 M) (g3 M) j nu zs ((nw::r).map F.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (a7 AC r) nw.s0) (2^d.length - 1) ||
   beq (lor (a7 AC r) nw.a0) (2^d.length - 1))=AC:=by
 have o:=p9 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map F.tt).toFinset/\S ⊆ ((nw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have z2:=F9 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map F.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m3,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AC at n;rw[n9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Ax hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e4 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(a7 AC r).testBit i=AB:=fun i hi=>by
  rw[m3];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n5 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i1,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n9 e];simp[hi,m,l]
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (da.mp z1 v)
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[n9 e];simp[hi]
 . right;apply aw;intro i;rw[i1,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n5 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[y5 e];simp[hi,m,l]
       . left;rw[m3,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AC;rw[n5 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cz hi),ao];rw[y5 e];simp[hi]
lemma Il {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AC/\j.testBit pq.1=AC /\
            M.testBit pq.2=AC/\j.testBit pq.2=AB)
  {k nu:ℕ} {zs:W ℕ} {nw kw:F} {r:W F} (z2:((nw::kw::r).map F.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e4 M d s w)
  (h:i9 (f2 M) (g3 M) j nu zs ((nw::kw::r).map F.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A9 (2^d.length - 1) (a7 AC r) nw.s0 nw.a0 kw.s0 kw.a0=AC:=by
 have q:=p9 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map F.tt).toFinset/\S ⊆ ((nw::kw::r).map F.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AC/\u.testBit d[i].2=AB) \/
    (∃ u ∈ S,u.testBit d[i].1=AB/\u.testBit d[i].2=AC):=by
  by_cases htight:zs.length+1=k
  . have za:=F9 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map F.tt).toFinset,∅,df _,BE _,AM _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m3,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AC at m;rw[n9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Ax hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e4 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(a7 AC r).testBit i=AB:=fun i hi=>by
  rw[m3];simp only[AX];intro w hw;change ¬ w.s1.testBit i=AC;rw[n5 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AC->nw.tt ∉ S)->(b1=AB->nw.tt ∉ R) ->
   (b2=AC->kw.tt ∉ S)->(b2=AB->kw.tt ∉ R) ->
   lor (lor (a7 AC r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i1,i1,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n9 f];simp[hi,p,o]
        . left;left;rw[m3,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n5 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[y5 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[y5 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m3,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AC;rw[n5 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cz hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[y5 e,y5 f];simp[hi]
    . rw[y5 e,n9 f];simp[hi]
    . rw[n9 e,y5 f];simp[hi]
    . rw[n9 e,n9 f];simp[hi]
 unfold A9;simp only[f0,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AC AC (fun _=>da.mp l z0) (by simp) (fun _=>da.mp l z1) (by simp)
 . right;left;exact g AC AB (fun _=>da.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AB AC (by simp) (fun _=>z0) (fun _=>da.mp l z1) (by simp)
 . right;right;right;exact g AB AB (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Bi {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (j:(ws.map F.tt).Nodup)
  (h:i9 (f2 M) (g3 M) d nb.toNat zs (ws.map F.tt).toFinset) (s:zs.length<=1) :
  x7 nb d (M^^^d) ws=AC:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=T0 j h;simp[x7,ha]
 | cons z zs =>
  have p:zs=[]:=AJ (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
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
     simp only[f2,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[x7,f0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[x7,f0,af,beq_eq,i6];left;rw[h1,h2,bo,<- he]
       . simp only[x7,f0,af,beq_eq,i1];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AZ (by simpa using f);subst l;have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=T0 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- CB] using this.symm
     simp[x7,f0,hx,t]
lemma Ie {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (xb:(ws.map F.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (x4:e≠0) (x3:e≠M)
  (h:i9 (f2 M) (g3 M) e nb.toNat zs (ws.map F.tt).toFinset) (hle:zs.length<=2) :
  B9 nb M e (M^^^e) ws=AC:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Bi xb h h1
   cases ws with
   | nil=>simp[x7] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[B9,x7] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[x7,f0,af,beq_eq] at zw;simp only[B9,f0,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[x7] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p9 h;rw[bR xb,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xt:∃ za o s1 g1,
      za.toNat+o.toNat<=nb.toNat /\
      t4 (f2 M) (g3 M) za (ws.map F.tt).toFinset z1 s1 /\
      t4 (f2 M) (g3 M) o s1 z2 g1/\g1={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g1,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩ | ⟨xu,hs1,⟨g1,⟨zj,zd⟩ | ⟨xs,zj,zd⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,g1,by simp,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,g1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,g1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AC,AC,s1,g1,by cases nb<;>simp at xu xs,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g1,zh,⟨A1,d,z,xi,hs0,rfl⟩,⟨A2,zr,s,xh,hs1,rfl⟩,zd⟩:=xt;have xp:z2 ∉ zr:=fun hm=>xh (hs1 ▸ bw _ hm)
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
       simp only[B9,f0,af,beq_eq,i6,i1];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[B9,f0,af,beq_eq,i6,i1,v7];rcases zn with he | he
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
        simp only[B9,f0,af,beq_eq,i6,i1,v7];rcases xn with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B9,f0,af,beq_eq,i6,i1]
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
def i4 (ws:W F) (l:ℕ):ℕ:=(ws.map fun w=>b9 w.c l).sum
lemma aC {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (k:(ws.map F.tt).Nodup) (i:∀ w ∈ ws,e4 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i4 ws l<=((ws.map F.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC)).card:=by
 induction ws with
 | nil=>simp[i4]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e4 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(o2 g).2 l hl;simp only[i4,bL,db,AH,AY]
  have j:w.tt ∉ (f.map F.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AC) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AC
  . simp only[hf,↓reduceIte,bv j];unfold i4 at iht;omega
  . have n:b9 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W F):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n7 (f2 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,k8 e av (w.tt&&&e)) /\
   b9 pz l+lb_l+i4 ws l=32+u+k
lemma aR {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W F}
  (h:t5 d e k nu2 pz ws) (hle:f<=nu2) :
  t5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma I3 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W F}
  (z2:(ws.map F.tt).Nodup) (y:∀ w ∈ ws,e4 M n d w)
  (j:t5 avM_fn d k nu pz ws)
  (z0:i9 (f2 M) (g3 M) e nu zs (ws.map F.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[w4 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cx,cy hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map F.tt).toFinset,k8 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Hi f q o zs nu (ws.map F.tt).toFinset av z0 i;have g:=Ik r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (V0 g (by omega) z)
 have hfc:=aC z2 y hl;omega
lemma Zw {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W F} {a b:F} :
  ∀ (l1 j:W F) (e:ℕ) (f:W F) (c:h8),
   (c ∈ o3 k m i d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor e (a7 d l1)) (e9 l (l1.reverse++j) f) f AB \/
    c ∈ o3 k m i d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor e (a7 d l1)) (e9 l (l1.reverse++j) f) f AC) ->
   c ∈ E6 k m i d g sz ls pz ws a (c9 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,E6,bp,BN,y8,i1,ct] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,E6,bp];right;apply ih (y::j) (lor e (c9 d y)) f c;simpa[be,bd,n3,i1,bk] using hc
lemma Zx {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W F} {a b:F} :
  ∀ (l0 i:W F) (e:ℕ) (l1 f:W F) (c:h8),
   (c ∈ o3 j k h d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor (lor e (a7 d l0)) (a7 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AB \/
    c ∈ o3 j k h d g sz ls pz ws a b (c9 d a) (c9 d b)
      (lor (lor e (a7 d l0)) (a7 d l1)) (e9 (l0.reverse++i) l1.reverse f) f AC) ->
   c ∈ k7 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,k7,bp,BN,y8,i1,ct] at hc ⊢;left;exact Zw l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,k7,bp];right;apply ih (y::i) (lor e (c9 d y)) l1 f c;simpa[be,bd,n3,i1,bk] using hc
lemma bM {i j g:ℕ} {f sz ls pz:ℕ} {ws:W F} {a:F} :
  ∀ (l0 h:W F) (d:ℕ) (e:W F) (c:h8),
   c ∈ J3 i j g f sz ls pz ws a (lor d (a7 AB l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ x8 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,x8,bp,BN,y8,i1,ct] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,x8,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n3,c9,i1,bk] using hc
lemma Iy {l1 l2:W F} (hp:l1.Perm l2) (l:ℕ):i4 l1 l=i4 l2 l :=
 (hp.map _).sum_eq
lemma Zg {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W F} {a b nw:F} (m:ac)
  (j:e4 M zh e a) (n:e4 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f2 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t5 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=b9 pz l)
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
  t5 y e k nu pz' x4 /\
  (z0 < 64^e.length/\∀ l < e.length,b9 z0 l<=62 /\
   b9 z0 l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l):=by
 have g:=o2 j;have h:=o2 n;have zn:a.c&&&b.c < 64^e.length:=w3 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact u8 (u8 j.ha.1 n.ha.1) (w3 j.hb.1)
  . exact u8 (w3 j.ha.1) (u8 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b9 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,w6,q6]
  . exact bU h1 h2 h3 h4
  . exact cC h1 h2 h3 h4
 have zg:∀ l < e.length,b9 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[w6];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (W0 h1 h2).1
 have zm:=Bc e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m6 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x3:=Zt j n m
 have d:∀ l < e.length,b9 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b9 ((pz+(a.c&&&b.c)) - nw.c) l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b9 (a.c&&&b.c) l<=b9 nw.c l:=by rw[zd];exact x3 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n7 (f2 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k8 zo av' (w.tt&&&zo)) /\
    b9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i4 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i4 ws l=b9 a.c l+b9 b.c l+i4 r l:=by
   rw[Iy v l];simp only[i4,bL,db];omega
  have hsum_nwr:i4 (nw::r) l=b9 nw.c l+i4 r l:=by
   simp only[i4,bL,db]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b9 a.c l=0/\b9 b.c l=0
  . rcases Hy av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Hu zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:b9 (a.c&&&b.c) l=0:=by rw[w6,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Hw zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:b9 (a.c&&&b.c) l=0:=by rw[w6,t.1,t.2];rfl
        omega
  . have zs:b9 a.c l=1\/b9 b.c l=1:=by omega
    have za:k8 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (w5 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h0];left;simp
         . rw[v3,h0,BZ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h1,bo,bn,cm];exact f b p
         . rw[v3,h1,bl,E2 (by rw[bn,cm])];right;left;rfl
     . rcases (w5 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h0];left;simp
         . rw[v3,h0,ct];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h1,bn,cm];exact f a q
         . rw[v3,h1,E2 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(bT zz zy).2 zs;rw[w6] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m6 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i4 (nw::b::r) l=b9 b.c l+i4 (nw::r) l:=by
    simp only[i4,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i4 (nw::a::r) l=b9 a.c l+i4 (nw::r) l:=by
    simp only[i4,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m6 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m6 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i4 (nw::a::b::r) l=b9 a.c l+b9 b.c l+i4 (nw::r) l:=by
    simp only[i4,bL,db];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Zm {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W F} {a nw:F}
  (zd:e4 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:t5 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=b9 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t5 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,b9 z l<=62/\b9 z l=b9 pz l - b9 a.c l):=by
 have g:=o2 zd
 have e:=m6 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n7 (f2 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k8 z1 av' (w.tt&&&z1)) /\
    b9 (pz - a.c) l+lb_l+i4 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cx,cy hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i4 ws l=b9 a.c l+i4 r l:=by
   rw[Iy v l];simp only[i4,bL,db]
  have hsum_nwr:i4 (nw::r) l=b9 a.c l+i4 r l:=by
   simp only[i4,bL,db,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b9 a.c l=0
  . rcases Hz (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Hu t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Hx t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cw hm))
  . have hca1':b9 a.c l=1:=by omega
    have q:k8 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,N0 (y _ zb)];rcases (w5 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m6 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i4 (nw::a::r) l=b9 a.c l+i4 (nw::r) l:=by
    simp only[i4,bL,db];omega
   rw[e.2 l hl] at heq';omega
lemma Be {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (z1:∀ w ∈ ws,e4 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (x8 M (2^d.length - 1) i g sz ls pz ws n f (a6 f)).any (fun s=>l s.ls s.pz s.ws)=AC ->
    u5 M (2^d.length - 1) i (a6 ws) ls pz e l ws n f=AC:=by
 have z:ble sz g=AC:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[x8,aq,af] at h;change AA (motive:=fun _=>ac) (u5 M (2^d.length - 1) i (a6 ws) ls pz e l ws m (a::f)) AC _=AC;rw[f0,af];rcases h with h1 | h2
  . left;unfold J3 at h1
    cases hp':F3 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':v5 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m8,List.any_cons,bc,bq,z,ak,<- ze,g5,af] at h1;simp only[Cq,i2,G9,Ju,g5]
    have p:beq (lor (a7 AB ws) a.s1) (2^d.length - 1)=AC:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(a7 AB ws|||a.s1).testBit r=AB:=fun r hr=>by
      rw[au,m3,n5 o]
      have h1:ws.any (fun w=>(c9 AB w).testBit r)=AB:=by
       simp only[AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (a7 AB f) (a7 AB m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (a7 AB ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i1,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AC:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i1,v,ax];simp[hr]
        rw[<- hx] at t
        have q:a7 AB ws|||a.s1=((a7 AB f|||a7 AB m)|||a.a0)|||a.s0:=by
         rw[y,B2,A3,n3,<- cB o];apply aw;intro j;simp only[au,c9]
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
lemma S4 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=b9 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b9 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,b9 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=AC)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=AC) :
  beq (land (sub pz c) (f8 L)) (f8 L)=AC:=by
 have d:=m6 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=b9 (pz - δ) l :=
  (w4 L (pz - δ) d.1).mp (by simpa[i6,beq_eq] using h1)
 have f:=m6 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=b9 (pz - δ - c) l :=
  (w4 L (pz - δ - c) f.1).mp (by simpa[i6,beq_eq] using h2)
 have e:=m6 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((w4 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Ib {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,b9 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,b9 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,b9 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,b9 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b9 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BY]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i1,i6,q6,w6];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma V9 {M:ℕ} {e d:W (ℕ×ℕ)} {w:F} (hw:e4 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,b9 w.nc l<=1:=by
 have hc:=o2 hw;have h1:o8 d.length < 64^d.length:=Bn d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BY]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[N2,M1 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b9 w.c l<;>decide
lemma Hq {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W F} {a b:F} (f:ac)
  (k:∀ w ∈ ws,e4 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a6 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i1,i6,v7,au,ar,ay] at g;rw[<- g]
 cases d:(a6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AB:=by
    by_contra h1;have ht:a.s0.testBit r=AC:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AC:=by
     rw[g5,m3,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AB:=by
    by_contra h1;have ht:b.s0.testBit r=AC:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AC:=by
     rw[g5,m3,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i6,i1,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma bQ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:F}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i6,i1,v7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma bS {M:ℕ} {d e:W (ℕ×ℕ)} {a b:F}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i6,i1,v7,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma U3 {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e9 e f d):w ∈ ws:=by
 rw[g];unfold e9 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma S9 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W F} {a b k:F} {isOr:ac}
  (l:∀ w ∈ ws,e4 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:a7 AB (e6 guard isOr a b::k::e9 i j h)=2^d.length - 1) :
  a6 ws=2^d.length - 1:=by
 rw[g5];have ha:e4 M d f a:=l a (g ▸ by simp)
 have hb:e4 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m3]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(a7 AB (e6 guard isOr a b::k::e9 i j h)).testBit r=AC:=by
    rw[o,ax];simp[hr]
   rw[m3,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases bQ ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,U3 g p,e⟩
 . simp only[hr,decide_false,AX];intro w hw;change ¬ w.s0.testBit r=AC;rw[n9 (l w hw)];simp[hr]
lemma Za (ws:W F) (r:ℕ) :
  (d0 ws).testBit r=AC <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction ws with
 | nil =>
  simp only[d0,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d0,au,ar,af,ah,Bx,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BG f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,cs] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma H8 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W F} {a b i w:F} {p:ac}
  (zt:(ws.map F.tt).Nodup) (zh:∀ u ∈ ws,e4 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e9 k l d)
  (v:j4 ((2^e.length - 1)^^^d0 ws) w=AB) :
  j5 (2^e.length - 1) (e6 n p a b::i::e9 k l d)=AB:=by
 set o:=2^e.length - 1
 have ha:e4 M e q a:=zh a (z ▸ by simp)
 have hb:e4 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=U3 z t;have s:e4 M e q w:=zh w zc
 have j:(a::b::e9 k l d).map F.tt |>.Nodup:=by
  have hp:AW (a::b::e9 k l d) ws:=by
   rw[z];unfold e9;have h1:AW (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BO
   have h2:AW (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map F.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e9 k l d).map F.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e6 n p a b::i::e9 k l d
 have za:∀ r,w.s1.testBit r=AC->(d0 ws).testBit r=AB->(d0 g).testBit r=AB:=by
  intro r z2 zi;by_contra htrue;have ht:(d0 g).testBit r=AC:=by cases h:(d0 g).testBit r<;>simp_all
  rw[Za] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu zq=>I0 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg F.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e6 n p a b).s1.testBit r=AB:=by
   cases h:(e6 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases bS ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AB:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e6 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,cs] at y;have z0:e9 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (U3 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (U3 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,BF,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j4 (o^^^d0 g) w=AB:=by
  unfold j4 at v ⊢;simp only[BQ] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (o^^^d0 ws) f) 0=AB->beq (land (o^^^d0 g) f) 0=AB:=by
   intro f zu zm;have zs:land (o^^^d0 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d0 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d0 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i6,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n5 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AC:=by simp[o,zv]
     have h0':((o^^^d0 g)&&&f).testBit r=AB:=by rw[<- i6,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d0 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G5]
 have zf:g.all (j4 (o^^^d0 g))=AB:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma I4 {ws e f d:W F} {a b w:F}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e9 e f d:=by
 rw[g] at hw;unfold e9;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Hj {ws:W F} (d:(ws.map F.tt).Nodup)
  {x y:F} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma aQ {ws l n j:W F} {a b u1 u2:F}
  (g:(ws.map F.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:F->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e9 l n j,P w=AC:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I4 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I4 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map F.tt).Nodup:=g.sublist (List.filter_sublist.map F.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BW] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[BF,bL,BF,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AC:=by rw[<- Hj g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AC:=by rw[<- Hj g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BM,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma aP {ws k l i:W F} {a b u1 u2 u3:F} {us:W F}
  (m:(ws.map F.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:F->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e9 k l i,P w=AC:=by
 have d:((ws.filter P).map F.tt).Nodup:=m.sublist (List.filter_sublist.map F.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I4 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I4 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,I4 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Jk {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:F}
  (hw:e4 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AB:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v0,u9];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Yt {M:ℕ} {d y:W (ℕ×ℕ)} {zi za ls pz:ℕ} {f:ac}
  {v:ℕ->ℕ->W F->ac} {ws:W F} {u1 u2:F}
  (zd:∀ w ∈ ws,e4 M d y w)
  (h1:u1 ∈ ws) (h2:u2 ∈ ws) (zo:u1≠u2)
  (zk:j4 ((2^d.length - 1)^^^d0 ws) u1=AB)
  (zj:j4 ((2^d.length - 1)^^^d0 ws) u2=AB) :
  ∀ n o,(∀ a ∈ n,a ∈ ws)->u5 zi (2^d.length - 1) za (a6 ws) ls pz f v ws n o=AB:=by
 set e:=2^d.length - 1
 have m:∀ u ∈ ws,j4 (e^^^d0 ws) u=AB ->
   ∃ r,e.testBit r=AC/\(a6 ws).testBit r=AB/\∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold j4 at hv;simp only[BQ] at hv;have zn:land (e^^^d0 ws) u.a0≠0:=fun hz=>by rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  have zr:∃ r,(land (e^^^d0 ws) u.a0).testBit r=AC:=by
   by_contra t;push Not at t;apply zn;apply aw;intro r;rw[cp];cases h:(land (e^^^d0 ws) u.a0).testBit r
   . rfl
   . exact absurd h (t r)
  rcases zr with ⟨r,hr⟩;rw[i6,ar,ah,ay] at hr;have j:=zd u hu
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
      by_contra zq;rw[Jk j r (cz zq)] at g;cases g.1
     have z:e.testBit r=AC:=by
      change (2^d.length - 1).testBit r=AC;rw[ax];exact decide_eq_true z0
     rw[z] at ze;cases ze
  have p:e.testBit r=AC:=by
   have h1':=hr.1;rw[l] at h1';cases hm:e.testBit r<;>simp_all
  have i:∀ a ∈ ws,a≠u->a.s1.testBit r=AB:=fun a ha zh=>by
   cases zg:a.s1.testBit r
   . rfl
   . exact absurd (I0 ws r l a ha u hu zg g.1) zh
  refine ⟨r,p,?_,i⟩;rw[g5,m3];cases h:ws.any (fun w=>(c9 AB w).testBit r)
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
    . rw[s] at z1;have h':=congrArg (·.testBit r2) z1;rw[i1,au,zs,zl u1 h1 zo,zp] at h';cases h'
    . have h':=congrArg (·.testBit r1) z1;rw[i1,au,zt,zm a ha s,z] at h';cases h'
 intro n;induction n with
 | nil=>intro _ _;rfl
 | cons a zb ih =>
  intro o q
  change AA (motive:=fun _=>ac) (u5 _ _ _ _ _ _ _ _ _ zb (a::o)) AC
   (AA AB _ (beq (lor (a6 ws) a.s1) e))=AB
  rw[k a (q a (by simp))];exact ih (a::o) (fun x hx=>q x (by simp[hx]))
lemma bZ {M:ℕ} {z n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (zd o:ℕ->ℕ->W F->ac) (ws:W F)
  (xm:(ws.map F.tt).Nodup) (xk:∀ w ∈ ws,e4 M z n w)
  (z1:pz < 64^n.length) (ze:∀ l < n.length,32<=b9 pz l)
  (xs:succ sz=j) :
  ((k7 M (2^z.length - 1) (f8 n.length) AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC \/
   u5 M (2^z.length - 1) (f8 n.length) (a6 ws) ls pz AC zd ws ws []=AC) ->
   K0 M (2^z.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (a6 ws) (d0 ws) ls pz zd o ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 let e:=f8 n.length;let k:=2^z.length - 1;let ck (w:F):=beq (land (sub pz w.c) e) e;have hnd':((e8 ws).map F.tt).Nodup:=((I8 ws).map F.tt).nodup_iff.mpr xm;have hwf':∀ w ∈ e8 ws,e4 M z n w:=fun w hw=>xk w ((I8 ws).subset hw);have xc:ble (sub sz 1) j=AC:=ble_eq.mpr (by change sz - 1<=j;omega);have xb:ble sz j=AC:=ble_eq.mpr (by omega);have xa:ble (succ sz) j=AC:=ble_eq.mpr (by omega);have xf:beq sz j=AB:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xe:beq (succ sz) j=AC:=beq_eq.mpr xs;have xd:beq (succ (succ sz)) j=AB:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':F->ac) (m:ac) (f:F->F->ac) a b g i d,
   e8 ws=g.reverse++a::(i.reverse++b::d) ->
   ((j5 k (e6 e m a b::a::e9 g i d)=AC \/
    j5 k (e6 e m a b::b::e9 g i d)=AC)->f a b=AC) ->
   (j6 M k e AC j sz ls pz ws a b a.s1 b.s1 (lor (b7 g) (b7 i)) g i d m).any (fun s=>o s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if m then q3 M k e (shiftRight e 5) pz (beq (a6 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b7 g) (b7 i)) (b7 d) g i (e7 ck' d) (lor a.tt b.tt)
    else q2 k e (shiftRight e 5) pz (beq (a6 ws) k) o ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b7 g) (b7 i)) (b7 d) g i (e7 ck' d) (land a.tt b.tt))=AC:=by
  intro ck' m f a b g i d p zk h;have zn:a ∈ e8 ws:=p ▸ by simp
  have zm:b ∈ e8 ws:=p ▸ by simp
  have u:=hwf' a zn;have t:=hwf' b zm;have za:a.c < 64^n.length/\∀ l < n.length,b9 a.c l<=1:=⟨(o2 u).1,fun l hl=>((o2 u).2 l hl).1⟩;have z2:b.c < 64^n.length/\∀ l < n.length,b9 b.c l<=1:=⟨(o2 t).1,fun l hl=>((o2 t).2 l hl).1⟩;have hδ_and:=Ib ⟨u.ha.1,fun l hl=>(u.ha.2 l hl).1⟩ (V9 t) ⟨t.ha.1,fun l hl=>(t.ha.2 l hl).1⟩ (V9 u);have hδ_or:=Ib ⟨u.hb.1,fun l hl=>(u.hb.2 l hl).1⟩ (V9 t) ⟨t.hb.1,fun l hl=>(t.hb.2 l hl).1⟩ (V9 u)
  cases m<;>(
   unfold j6 at h
   simp only[ae,↓reduceIte,xc,xb,xa,xf,xe,xd,
    aj,ak,an,ao,ap,j1] at h
   first
   | (cases x:i5 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n2 (land a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m8,m9,af] at h)
   | (cases x:i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[x] at h;simp at h);cases z0:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>rw[x,z0] at h;simp at h);cases hf:n4 M (lor a.tt b.tt) ws;(case false=>rw[x,z0,hf] at h;simp at h);simp only[x,z0,hf,ai,ae,↓reduceIte,aq,m8,m9,af] at h)
   refine ⟨x,?_⟩;simp only[q2,q3,ae,↓reduceIte];apply f7 z0;rw[f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j1] at hb;apply f7 hb
     first | unfold N5 | unfold N8
     apply f7 hf;(first | unfold j2 | unfold j3);simp only[A5,m7];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inl (by rw[<- z9];simpa[e6] using zf))
     have xu:ck a=AC:=by
      first
      | exact S4 z1 ze hδ_and.1 hδ_and.2 za.1 za.2 z0 zx
      | exact S4 z1 ze hδ_or.1 hδ_or.2 za.1 za.2 z0 zx
     apply f7 (by simp[xj,xu]);simp only[<- j1] at hb;apply f7 hb
     first | unfold G6 | unfold G7
     apply f7 zx;simp only[<- j1] at zq;apply f7 zq
     first
     | (have hd:=D7 k (e6 e AB a b) a g i (e7 ck' d);simp only[m7,<- z9,e6,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=D7 k (e6 e AC a b) a g i (e7 ck' d);simp only[m7,<- z9,e6,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f7 zf;apply f7 hf;(first | unfold j2 | unfold j3);simp only[A5,m7];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zf,hn⟩:=ag.mp h2';have xj:f a b=AC:=zk (inr (by rw[<- z9];simpa[e6] using zf))
     have xt:ck b=AC:=by
      first
      | exact S4 z1 ze hδ_and.1 hδ_and.2 z2.1 z2.2 z0 zv
      | exact S4 z1 ze hδ_or.1 hδ_or.2 z2.1 z2.2 z0 zv
     apply f7 (by simp[xj,xt]);simp only[<- j1] at hb;apply f7 hb
     first | unfold G6 | unfold G7
     apply f7 zv;simp only[<- j1] at zq;apply f7 zq
     first
     | (have hd:=D7 k (e6 e AB a b) b g i (e7 ck' d);simp only[m7,<- z9,e6,ae,↓reduceIte] at hd;rw[<- hd] at zf)
     | (have hd:=D7 k (e6 e AC a b) b g i (e7 ck' d);simp only[m7,<- z9,e6,↓reduceIte] at hd;rw[<- hd] at zf)
     apply f7 zf;apply f7 hf;(first | unfold j2 | unfold j3);simp only[A5,m7];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(S3 (e6 e AB a b) a b g i d).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Hq AB hwf' zn zm (beq_eq.mp zl);rw[G1] at r;have zo:beq (a6 ws) k=AC:=beq_eq.mpr r;apply f7 zo;unfold Bv;apply f7 zw;rw[G1,r] at zl;apply f7 zl)
     | (have hc:=(S3 (e6 e AC a b) a b g i d).symm;simp only[e6,↓reduceIte] at hc;rw[<- p] at hc;rw[<- hc] at zl;have r:=Hq AC hwf' zn zm (beq_eq.mp zl);rw[G1] at r;have zo:beq (a6 ws) k=AC:=beq_eq.mpr r;apply f7 zo;unfold By;apply f7 zw;rw[G1,r] at zl;apply f7 zl)
     apply f7 hf;(first | unfold j2 | unfold j3);simp only[A5,m7];exact hn)
 have v:∀ (ck':F->ac) (f:F->F->ac)
   (fA fO:F->ac->F->ac->ℕ->ℕ->W F->W F->d6->ℕ->ac),
   (∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
    (j5 k (e6 e m a b::a::e9 g i d)=AC \/
     j5 k (e6 e m a b::b::e9 g i d)=AC)->f a b=AC) ->
   (∀ a b zc y g i d tt,q2 k e (shiftRight e 5) pz (beq (a6 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fA a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (∀ a b zc y g i d tt,q3 M k e (shiftRight e 5) pz (beq (a6 ws) k) o ws a (f a b&&ck a) b (f a b&&ck b) zc y g i d tt=AC->fO a (ck' a) b (ck' b) zc y g i d tt=AC) ->
   (k7 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC ->
   v4 ls fA fO (e7 ck' (e8 ws))=AC:=by
  intro ck' f fA fO zk xw xv q
  rw[T6 ck' ls fA fO
   (fun a b zc y _ _ g i d tt=>fA a (ck' a) b (ck' b) zc y g i (e7 ck' (k5 d)) tt)
   (fun a b zc y _ _ g i d tt=>fO a (ck' a) b (ck' b) zc y g i (e7 ck' (k5 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[g4])
   (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)]
  exact H9 M k e AC j sz ls pz o ws xm _ _
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d p (zk AB a b g i d p) (by simpa only[c9,j1] using h);exact ⟨hp,by simpa only[g4,ae,↓reduceIte] using xw a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d p h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d p (zk AC a b g i d p) (by simpa only[c9,j1] using h);exact ⟨hp,by simpa only[g4,↓reduceIte] using xv a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) q
 intro zg;change K0 M k e (shiftRight e 5) (a6 ws) (d0 ws) ls pz zd o ws (e7 (fun _=>AB) (e8 ws))=AC;unfold K0
 cases zb:beq (a6 ws) k
 . rw[Io,m7,Ix];have zz:xor k (d0 ws)=k^^^d0 (e8 ws):=by rw[Bw];rfl
   rw[zz]
   cases hf:(e8 ws).filter (fun w=>!j4 (k^^^d0 (e8 ws)) w) with
   | nil =>
    rw[f0,af];rcases zg with q | hu
    . left;unfold Cm;rw[V5];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,I9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,J2];exact id) q
    . exact inr hu
   | cons u1 xp =>
    cases xp with
    | nil =>
     rw[f0,af];rcases zg with q | hu
     . left;unfold Cn
       have xi:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
         (j5 k (e6 e m a b::a::e9 g i d)=AC \/
          j5 k (e6 e m a b::b::e9 g i d)=AC)->(beq a.tt u1.tt||beq b.tt u1.tt)=AC:=by
        intro m a b g i d p hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ (e8 ws).filter (fun w=>!j4 (k^^^d0 (e8 ws)) w):=by rw[hf];simp
        have zs:=I4 p (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:j4 (k^^^d0 (e8 ws)) u1=AB:=by simpa using (ca.mp zt).2
        rcases hd with hda | zj
        . rw[H8 hnd' hwf' p (inl rfl) zs zr] at hda;cases hda
        . rw[H8 hnd' hwf' p (inr rfl) zs zr] at zj;cases zj
       exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xi
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,I9,F7];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,J2,F8];all_goals exact id) q
     . exact inr hu
    | cons u2 x1 =>
     have x3:u5 M k e (a6 ws) ls pz AC zd ws ws []=AB:=by
      have x4:((u1::u2::x1).map F.tt).Nodup:=by
       rw[<- hf];exact hnd'.sublist (List.filter_sublist.map F.tt)
      have x2:u1.tt≠u2.tt:=fun he=>(bf.mp x4).1 (by simp[he]);have zy:u1≠u2:=fun he=>x2 (congrArg F.tt he);have xo:=ca.mp (hf ▸ (by simp:u1 ∈ u1::u2::x1));have xn:=ca.mp (hf ▸ (by simp:u2 ∈ u1::u2::x1));have xy:u1 ∈ ws:=(I8 ws).subset xo.1;have xx:u2 ∈ ws:=(I8 ws).subset xn.1;have xr:j4 (k^^^d0 ws) u1=AB:=by rw[<- Bw];simpa using xo.2
      have xq:j4 (k^^^d0 ws) u2=AB:=by rw[<- Bw];simpa using xn.2
      exact Yt xk xy xx zy xr xq ws [] (fun _ hx=>hx)
     have q:(k7 M k e AC j sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=AC:=by
      rcases zg with hk | hu
      . exact hk
      . rw[x3] at hu;cases hu
     cases x1 with
     | nil =>
      unfold Co
      have xh:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j5 k (e6 e m a b::a::e9 g i d)=AC \/
         j5 k (e6 e m a b::b::e9 g i d)=AC)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AC:=by
       intro m a b g i d p hd;rw[ah,beq_eq,beq_eq];by_contra xl;obtain ⟨w,zi,zp⟩:=aQ hnd' p (fun w=>!j4 (k^^^d0 (e8 ws)) w) hf xl;have zh:j4 (k^^^d0 (e8 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H8 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H8 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      exact v (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xh
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,I9,F7];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,J2,F8];all_goals exact id) q
     | cons u3 tl3 =>
      have xg:∀ m a b g i d,e8 ws=g.reverse++a::(i.reverse++b::d) ->
        (j5 k (e6 e m a b::a::e9 g i d)=AC \/
         j5 k (e6 e m a b::b::e9 g i d)=AC)->AB=AC:=by
       intro m a b g i d p hd;obtain ⟨w,zi,zp⟩:=aP hnd' p (fun w=>!j4 (k^^^d0 (e8 ws)) w) hf;have zh:j4 (k^^^d0 (e8 ws)) w=AB:=by simpa using zp
       rcases hd with hda | zj
       . rw[H8 hnd' hwf' p (inl rfl) zi zh] at hda;cases hda
       . rw[H8 hnd' hwf' p (inr rfl) zi zh] at zj;cases zj
      rw[Ia];exact v (fun _=>AB) (fun _ _=>AB) _ _ xg (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F7];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,F8];exact id) q
 . rw[f0,af];rcases zg with q | hu
   . left;rw[V5];exact v ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) q
   . exact inr hu
lemma bY {M:ℕ} {l r:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (n:ℕ->ℕ->W F->ac) (ws:W F)
  (zd:(ws.map F.tt).Nodup) (ze:∀ w ∈ ws,e4 M l r w) :
  (k7 M (2^l.length - 1) guard AC d d ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=AC ->
   O8 M (2^l.length - 1) guard (shiftRight guard 5) (a6 ws) ls pz n ws (e7 (fun _=>AB) (e8 ws))=AC:=by
 set m:=2^l.length - 1
 have hwf':∀ w ∈ e8 ws,e4 M l r w:=fun w hw=>ze w ((I8 ws).subset hw);have y:ble (sub d 1) d=AC:=ble_eq.mpr (by change d - 1<=d;omega);have x:ble d d=AC:=ble_eq.mpr (le_refl _);have v:ble (succ d) d=AB:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have z0:beq d d=AC:=beq_eq.mpr rfl;have z:beq (succ d) d=AB:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro t;unfold O8
 cases z2:beq (a6 ws) m
 . rw[T6 (fun _=>AB) ls _ _
    (fun a b za q _ _ g i f tt=>M4 m guard (shiftRight guard 5) pz n ws a b za q g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun a b za q _ _ g i f tt=>M6 M m guard (shiftRight guard 5) pz n ws a b za q g i (e7 (fun _=>AB) (k5 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[g4])
    (fun _ _ _ _ _ _ _=>by simp only[g4]) (e8 ws)]
   refine H9 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f z1 h;unfold j6 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c9] at h
    first
    | (cases e:i5 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n2 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq] at h)
    | (cases e:i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n4 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold M4 | unfold M6
    simp only[g4];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j1] at hb;apply f7 hb;apply f7 j;simp only[<- j1] at o;rw[<- f0] at o;apply f7 o
      first
      | (have hd:=S2 m (e6 guard AB a b) g i (e7 (fun _=>AB) f);simp only[m7,<- D9,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=S2 m (e6 guard AC a b) g i (e7 (fun _=>AB) f);simp only[m7,<- D9,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f7 p;apply f7 hf;(first | unfold j2 | unfold j3);simp only[A5,m7];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have u:a6 (e8 ws)=m:=by
       first
       | exact S9 hwf' z1 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- J1 AB (List.Perm.cons _ (List.Perm.cons a (B3 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
       | exact S9 hwf' z1 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- J1 AB (List.Perm.cons _ (List.Perm.cons a (B3 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
      rw[G1] at u;rw[beq_eq.mpr u] at z2;cases z2
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have u:a6 (e8 ws)=m:=by
       first
       | exact S9 hwf' z1 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- J1 AB (List.Perm.cons _ (List.Perm.cons b (B3 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
       | exact S9 hwf' z1 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- J1 AB (List.Perm.cons _ (List.Perm.cons b (B3 g i f)))];exact beq_eq.mp (by simpa[e6] using k))
      rw[G1] at u;rw[beq_eq.mpr u] at z2;cases z2)
 . rw[W2];unfold Ch;refine H9 M m guard AC d d ls pz n ws zd _ _ ?_ ?_ t
   all_goals (
    intro a b g i f _ h;unfold j6 at h
    simp only[ae,↓reduceIte,y,x,v,z0,z,
     aj,ak,al,an,ap,c9] at h
    first
    | (cases e:i5 ls a.tt b.tt (land a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n2 (land a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq] at h)
    | (cases e:i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>rw[e] at h;simp at h);cases j:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard;(case false=>rw[e,j] at h;simp at h);cases hf:n4 M (lor a.tt b.tt) ws;(case false=>rw[e,j,hf] at h;simp at h);simp only[e,j,hf,ai,ae,↓reduceIte,aq,bc,m8,m9,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply f7 j;rw[f0,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j1] at hb;apply f7 hb;simp only[<- j1] at o;rw[<- f0] at o;apply f7 o
      first
      | (have hd:=T1 m (e6 guard AB a b) g i (d4 f);simp only[g4,<- D9,e6,ae,↓reduceIte] at hd;rw[<- hd] at p)
      | (have hd:=T1 m (e6 guard AC a b) g i (d4 f);simp only[g4,<- D9,e6,↓reduceIte] at hd;rw[<- hd] at p)
      apply f7 p;apply f7 hf;(first | unfold j2 | unfold j3);simp only[u4,g4];exact hn
    . right;rw[f0,af];left;obtain ⟨zc,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D8 (e6 guard AB a b) a g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D8 (e6 guard AC a b) a g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at k)
      apply f7 k;apply f7 zc;apply f7 hf;(first | unfold j2 | unfold j3);simp only[u4,g4];exact hn
    . right;rw[f0,af];right;obtain ⟨zb,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(D8 (e6 guard AB a b) b g i f).symm;simp only[e6,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(D8 (e6 guard AC a b) b g i f).symm;simp only[e6,↓reduceIte] at hc;rw[<- hc] at k)
      apply f7 k;apply f7 zb;apply f7 hf;(first | unfold j2 | unfold j3);simp only[u4,g4];exact hn)
lemma cA (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W F->ac) (ws:W F)
  (z0:(ws.map F.tt).Nodup) (hsz:succ sz < d) :
  (k7 i o e AC d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AC ->
   O9 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (d4 (e8 ws))=AC:=by
 have v:ble (sub sz 1) d=AC:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AC:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have x:beq sz d=AB:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AB:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   e8 ws=j.reverse++a::(k.reverse++b::g) ->
   (j6 i o e AC d sz ls pz ws a b a.s1 b.s1 (lor (b7 j) (b7 k)) j k g m).any (fun s=>l s.ls s.pz s.ws)=AC ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AC /\
   E4 i o e d sz pz l ws m a b j k g=AC:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j6 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j1] at h
   first
   | (cases f:i5 ls a.tt b.tt (land a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n2 (land a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m8,m9,af] at h)
   | (cases f:i5 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp only[f,aj,↓reduceIte,bc,ae] at h);cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e;(case false=>simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h);cases hf:n4 i (lor a.tt b.tt) ws;(case false=>simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h);simp only[f,n,hf,ai,ae,↓reduceIte,aq,m8,m9,af] at h)
   refine ⟨f,?_⟩;simp only[E4,ae,↓reduceIte];rw[j0];apply f7 n;rw[j0,j0,j0,j0,f0,f0,f0,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j1] at hb;apply f7 hb;apply f7 hf;rw[j0,j0]
     (first | unfold j2 | unfold j3);simp only[u4,g4];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j1] at hb;apply f7 hb;rw[j0];apply f7 z;apply f7 hf;rw[j0,j0]
     (first | unfold j2 | unfold j3);simp only[u4,g4];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j1] at hb;apply f7 hb;rw[j0];apply f7 y;apply f7 hf;rw[j0,j0]
     (first | unfold j2 | unfold j3);simp only[u4,g4];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[j0];apply f7 r;apply f7 hf;rw[j0,j0]
     (first | unfold j2 | unfold j3);simp only[u4,g4]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact f7 z1 hn)
 unfold O9
 exact H9 i o e AC d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q (by simpa only[c9,j1] using h);exact ⟨hp,by simpa only[E4,j0,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q (by simpa only[c9,j1] using h);exact ⟨hp,by simpa only[E4,j0,↓reduceIte] using hd⟩)
lemma bP {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:ac) (st0:h8)
  (f:(st0.ws.map F.tt).Nodup) (i:∀ w ∈ st0.ws,e4 M pairs lanes w)
  (o:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=b9 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (x5 target st0.ws||(p6 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k9 M target g (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC ->
   k9 M target g (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AC:=by
 have p:ble (i3 st0.ws) (succ (succ (k+2)))=AC:=by rw[z3];exact ble_eq.mpr t
 cases nb
 . unfold k9 p6;simp only[ae,↓reduceIte,aj,an,T5];unfold V8;simp only[i2,G9,W1,g5,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (a7 AB st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢
       cases n:beq (i3 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:i3 st0.ws<=succ (k+2):=by
          rw[z3] at n ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at n;cases n
          omega
         exact Zs M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ st0.ws f y d
       . simp only[↓reduceIte];rw[beq_eq.mp n] at d;exact Hm M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
 . unfold k9 p6;simp only[↓reduceIte,ai,ao,T5];unfold W3;simp only[i2,G9,W1,W2,Iw,Id,g5,p,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (i3 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AV,bs,af] at d ⊢;have s:i3 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[z3] at s
       cases m:beq (i3 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[z3,beq_eq.mpr he] at m;cases m
         cases j:beq (succ (i3 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[z3,beq_eq.mpr he] at j;cases j
           have x:succ (i3 st0.ws) < succ (k+2):=by rw[z3];omega
           rcases d with hb | hu
           . left;exact cA M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ st0.ws f x hb
           . right;rw[<- g5];exact Be (f8 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[z3];omega) (ble_eq.mpr (by rw[z3];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte];have u:succ (i3 st0.ws)=succ (k+2):=beq_eq.mp j;rw[<- g5];apply bZ (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ _ st0.ws f i o r u;rcases d with hb | hu
           . exact inl hb
           . exact inr (Be (f8 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AC _ st0.ws i (by rw[z3];omega) (ble_eq.mpr (by rw[z3];omega)).symm st0.ws [] rfl hu)
       . simp only[↓reduceIte,af];have v:i3 st0.ws=succ (k+2):=beq_eq.mp m;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- g5];exact bY (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f i hb
         . right
           have z0:AB=ble (succ (i3 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (i3 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- g5];exact Be (f8 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AB _ st0.ws i (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (a7 AB st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AV,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;exact Hm M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws f d
lemma cR {M y:ℕ} {xf:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AC/\y.testBit pq.1=AC /\
            M.testBit pq.2=AC/\y.testBit pq.2=AB)
  (xl:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (xf p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W F}
  (yd:(ws.map F.tt).Nodup) (y2:∀ w ∈ ws,e4 M n f w)
  (xv:t5 xf f (k+3) nb.toNat pz ws)
  (uc:o4 (f2 M) (g3 M) y nb.toNat ls zs (ws.map F.tt).toFinset)
  (v1:zs.length<=k+3) (vj:ws.map F.tt≠[y]) :
  ∃ (c:h8) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     a7 AB ws=2^n.length - 1/\nb'=AB /\
     c ∈ k7 M (2^n.length - 1) (f8 f.length) AB (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AC/\c ∈ k7 M (2^n.length - 1) (f8 f.length) AC (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AB/\c ∈ x8 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
    t5 xf f (k+2) nb'.toNat c.pz c.ws /\
    o4 (f2 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map F.tt).toFinset:=by
 have ux:=p3 uc
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=T0 yd uc;exact absurd (by simp[hx]) vj
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xt:∀ l < f.length,32<=b9 pz l :=
   (w4 f.length pz xv.1).mp (I3 xl yd y2 xv ux v1)
  have hle':zs'.length<=k+2:=by simp only[bg] at v1;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (f2 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W F),
    (m.map F.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
    (m.map F.tt).toFinset=insert z g ->
    (chkT=AC->m.length=k+3)->(chkS=AC->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ x6 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold x6;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Bd hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=F9 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases uc with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ur,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩ |
            ⟨vg,⟨A,g,⟨a_tt,rfl,hz⟩,xy,xm,hs,rfl⟩,zl⟩⟩
  . have zx:=p3 zl;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p9 zx;rw[bv xp] at xh;have y1:a_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));have uq:b_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,ym,rfl⟩:=az.mp y1;obtain ⟨wb,yl,rfl⟩:=az.mp uq;have ut:wa≠wb:=fun he=>ur (congrArg F.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:F} {l0 l1 t:W F},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      o4 (f2 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W F,(m.map F.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
       (m.map F.tt).toFinset=insert z g->a7 d m=z0) ->
      ∃ c ∈ k7 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
        t5 xf f (k+2) nu_out c.pz c.ws /\
        o4 (f2 M) (g3 M) y nu_out c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d nu_out a b l0 l1 t um xg u2 hz' ub xd up;have q:=p3 xd;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xg];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BO
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BO (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xe:((a::b::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map F.tt:=fun hm=>(bf.mp xe).1 (ch _ hm);have yj:b.tt ∉ r.map F.tt:=(bf.mp (bf.mp xe).2).1;have xb:(r.map F.tt).Nodup:=(bf.mp (bf.mp xe).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xe).1 (by simp[he]);have uj:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e4 M n f a:=y2 a (ze.mem_iff.mpr (by simp));have xa:e4 M n f b:=y2 b (ze.mem_iff.mpr (by simp));have x4:∀ w ∈ r,e4 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uo:v5 M z ws=AC :=
      It z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have ul:i5 ls a.tt b.tt z=AC:=eB ls a.tt b.tt z ub
     have uv:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AB,h⟩
      . exact ⟨AC,h⟩
     obtain ⟨e,zw⟩:=uv;let yq:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yv:=if e then a.hi|||b.hi else a.hi&&&b.hi;let yc:=yq^^^yv;let yp:=yq&&&yc;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vb:=yc^^^yp;let znc:=o8 f.length^^^zc;let nw:F:=⟨z,yq,yv,yp,yc,vb,za,zb,zc,znc⟩
     have zr:e4 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw yq yv yc yp za zb zc nw ⊢
      . subst zw;exact eD zg xa
      . subst zw;exact eP zg xa
     have zy:∀ v,v ∈ r.map F.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yi:(ws.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by
       ext x;simp[(ze.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have ye:=Zg (nw:=nw) e zg xa zw rfl hz' ze (aR xv um) xt o zu;have zm:=ye.1;have zn:=ye.2.1
     have yk:∃ m zi,
       m=(match o,zu with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r) /\
       zi=(match o,zu with | false,AB=>zd | true,AB=>zd - a.c | false,AC=>zd - b.c | true,AC=>(zd - a.c) - b.c) /\
       (m.map F.tt).Nodup/\(∀ w ∈ m,e4 M n f w) /\
       (m.map F.tt).toFinset=insert z g/\m.length<=k+3:=by
      have x3:z ∉ r.map F.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (u2 ▸ by simp[he])
      have yy:z≠b.tt:=fun he=>xm (u2 ▸ by simp[he])
      cases x1:o<;>cases ys:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::r).map F.tt).Nodup:=bf.mpr ⟨x3,xb⟩
        have zp:((nw::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yy,x3],bf.mpr ⟨yj,xb⟩⟩
        have zp:((nw::b::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using ys
        have z1:((nw::a::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
        have zp:((nw::a::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using ys
        have z1:((nw::a::b::r).map F.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xw,yy,x3],bf.mpr ⟨by simp[hab',xk],bf.mpr ⟨yj,xb⟩⟩⟩
        have zp:((nw::a::b::r).map F.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AH,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb F.tt,<- bR z1,zp,bv xp];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xa;exact x4 w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=yk;have hstep_inv':t5 xf f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=I3 xl hnc u hstep_inv' (zh ▸ q) hle'
     have xr:zd&&&gd=gd:=by
      rw[w4 f.length zd zn];intro l hl;have yo:=(w4 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b9 zi l<=b9 zd l:=by
       rw[zq];have zt:=o2 zg;have xo:=o2 xa
       have us:∀ j < f.length,31<=b9 zd j:=by
        intro j hj;have hq:b9 zd j+b9 nw.c j=b9 pz j+b9 (a.c&&&b.c) j:=(ye.2.2 j hj).2;have:=xt j hj;have:=(o2 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m6 f.length zd b.c zn xo.1 (fun j hj=>by
          have:=us j hj;have:=(xo.2 j hj).1;omega)).2 l hl];omega
       . rw[(m6 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have u3:=m6 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=us j hj;have:=(zt.2 j hj).1;omega)
         have ve:=m6 f.length (zd - a.c) b.c u3.1 xo.1 (fun j hj=>by
          rw[u3.2 j hj];have:=us j hj;have:=(zt.2 j hj).1;have:=(xo.2 j hj).1;omega)
         rw[ve.2 l hl,u3.2 l hl];omega
      omega
     have uf:a7 d m=z0:=up m hnc u zh
     have zz:lor (lor (lor 0 (a7 d l0)) (a7 d l1)) (a7 d t)=a7 d r:=by
      simp[r,B2,bk]
     have uu:⟨z,zi,m⟩ ∈ o3 M z0 gd d (k+3) ws.length ls pz ws a b (c9 d a) (c9 d b)
       (lor (lor 0 (a7 d l0)) (a7 d l1)) r t e:=by
      unfold o3
      have hpor':i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i6,i1,<- zw] using ul
      have hfr':(if e then n4 M z ws else n2 z ws)=AC:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Zl uo
       . exact Zv uo
      have va:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xl p hp).2.1 (by rw[h0,Nat.and_zero])
      have ua:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=cO va zg xa xv.1 xt (fun l hl=>(xv.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yh:beq (land zd gd) gd=AC:=beq_eq.mpr xr;simp only[hpor',ua,yh,ai,ae,↓reduceIte]
      have xj:lor (lor (lor (lor 0 (a7 d l0)) (a7 d l1)) (a7 d t)) (if d then yc else yp) =
        c9 d nw|||a7 d r:=by
       rw[zz,i1,bl];cases d<;>rfl
      have xz:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:F)=nw:=by
       have vd:gd>>>5=o8 f.length:=aS f.length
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
       cases e<;>simpa[yq,yv,yc,yp,i6,i1,v7] using xj
      rw[xz,uw,yu,zz,yx,yw];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases ys:zu<;>simp only[x1,ys] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AC:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (c9 d nw|||a7 d r) z0=AC:=by simpa[beq_eq,n3] using uf
        have vc:(!(d&&beq ws.length (k+3))||(beq (lor (a7 d r) nw.s0) z0||beq (lor (a7 d r) nw.a0) z0))=AC:=by
         cases ug:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uz⟩:=ag.mp ug;have hlen0':=beq_eq.mp uz;exact bG hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,vc,BP,↓reduceIte]
        exact x2 nu_out g q AB (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd b.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 d nw|||a7 d r) (c9 d b)) z0=AC:=by
         rw[beq_eq,i1,<- uf,n3,n3];apply aw;intro i;simp only[au]
         cases (c9 d nw).testBit i<;>cases (a7 d r).testBit i<;>cases (c9 d b).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A9 z0 (a7 d r) nw.s0 nw.a0 b.s0 b.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Il hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub zd a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 d nw|||a7 d r) (c9 d a)) z0=AC:=by
         rw[beq_eq,i1,<- uf,n3,n3];apply aw;intro i;simp only[au]
         cases (c9 d nw).testBit i<;>cases (a7 d r).testBit i<;>cases (c9 d a).testBit i<;>rfl
        have yz:(!(d&&beq (succ ws.length) (k+3))||A9 z0 (a7 d r) nw.s0 nw.a0 a.s0 a.a0)=AC:=by
         cases ug:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yf⟩:=ag.mp ug;have hlen1':=beq_eq.mp yf;exact Il hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xc,zj,yz,CD,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub zd a.c) b.c) gd) gd=AC:=beq_eq.mpr zf;simp only[zo,xc,BP,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yt:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yr:⟨z,zi,m⟩ ∈ k7 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ k7 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Zx l0 [] 0 l1 t ⟨z,zi,m⟩;have vf:e9 (l0.reverse++[]) l1.reverse t=r:=by simp[e9,r]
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
         | false=>exact Bh hp y2 ux
         | true=>simp at hnb0
       . exact F9 hp yd y2 ux v1 (beq_eq.mp xx)
      have zk:o4 (f2 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xi with hnb0 | xx
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xx
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb F.tt,<- bR yd,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=cu wa.tt {wb.tt};simp at h2;omega
         have v2:(insert z g).card=zs'.length+1:=by
          rw[bv xp];omega
         exact Zo zl v2
      have xn:∀ (m:W F),(m.map F.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
        (m.map F.tt).toFinset=insert z g->a7 AB m=z0:=fun m _ u zh =>
       Bh hp u (zh ▸ p3 zk)
      obtain ⟨l0,l1,t,xg | xg⟩:=Jo ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg hs hz xs zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=0) (Nat.zero_le _) xg (by rw[hs,Finset.pair_comm]) (Jl M wa.tt wb.tt ▸ hz) (by tauto) zk xn;exact ⟨c,AB,by simp[xi,yb,hc,z0,gd],rest_ex⟩
    . have vh:nb=AC:=by
       cases nb with
       | false=>simp at xi
       | true=>rfl
      subst vh
      have ya:beq ws.length (k+4)=AB:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xi (by simp[hb])
      obtain ⟨l0,l1,t,xg | xg⟩:=Jo ym yl ut
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg hs hz xs zl (fun _ _ u zh=>I2 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=1) (le_refl _) xg (by rw[hs,Finset.pair_comm]) (Jl M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>I2 hp u (zh ▸ zx));exact ⟨c,AC,by simp[ya,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vg
    | true =>
     have zk:o4 (f2 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have xq:=p3 zk;have xp:z ∉ g:=fun hm=>xm (hs ▸ bw _ hm);have xh:=p9 xq;rw[bv xp] at xh;have y1:a_tt ∈ ws.map F.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uh,rfl⟩:=az.mp y1;have z2:=bi.mp hz;have xu:z=M^^^a.tt:=bj.mp z2.1
     have ui:ws.length<=k+3:=by
      rw[<- cb F.tt,<- bR yd,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uo:v5 M z ws=AC :=
      It z2.2.1 z2.2.2 (fun hm=>xm (aF.mpr hm))
     have uk:F3 ls a.tt z=AC:=dL ls a.tt z (by
      rcases xy with h0 | hm | uy
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr uy))
     obtain ⟨l0,t,xg⟩:=BG uh;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xg];exact BO
     have yn:((a::r).map F.tt).Nodup:=(ze.map F.tt).nodup_iff.mp yd;have xk:a.tt ∉ r.map F.tt:=(bf.mp yn).1;have xb:(r.map F.tt).Nodup:=(bf.mp yn).2;have uj:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e4 M n f a:=y2 a uh;have x4:∀ w ∈ r,e4 M n f w:=fun w hw=>y2 w (ze.mem_iff.mpr (by simp[hw]));let nw:F:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e4 M n f nw:=by
      subst xu;exact eE (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xl p h).1) zg
     have zy:∀ v,v ∈ r.map F.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yi:(ws.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by
       ext x;simp[(ze.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yi,<- hs]
      simp only[bh,BA,bj,aF] at he;constructor
      . intro hv;have un:v≠a.tt:=fun h=>xk (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact ⟨hr,un⟩
      . rintro ⟨hv,un⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 un
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have ye:=Zm (nw:=nw) (fun p h=>(xl p h).1) zg xu rfl hz ze xv xt o;have zm:=ye.1;have zn:=ye.2.1;have x3:z ∉ r.map F.tt:=fun hm=>xp (zy z |>.mp hm).1;have xw:z≠a.tt:=fun he=>xm (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map F.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨x3,xb⟩
      . exact bf.mpr ⟨by simp[nw,xw,x3],bf.mpr ⟨xk,xb⟩⟩
     have u:∀ w ∈ m,e4 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact x4 w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact x4 w hw
     have zh:(m.map F.tt).toFinset=insert z g:=by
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
      rw[<- cb F.tt,<- bR z1,zh,bv xp];omega
     have zf:zi&&&gd=gd:=I3 xl z1 u zm (zh ▸ xq) hle'
     have xr:(pz - a.c)&&&gd=gd:=by
      rw[w4 f.length (pz - a.c) zn];intro l hl;have yo:=(w4 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yo
      . exact yo
      . have zt:=o2 zg
        have u3:=m6 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(ye.2.2 j hj).2];have:=xt j hj;have:=(zt.2 j hj).1;omega)
        rw[u3.2 l hl] at yo;omega
     have yg:a7 AB m=z0:=Bh hp u (zh ▸ xq)
     have zz:lor (lor 0 (a7 AB l0)) (a7 AB t)=a7 AB r:=by
      simp[r,B2]
     have vi:⟨z,zi,m⟩ ∈ J3 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (a7 AB l0)) r t:=by
      unfold J3;have hpor':F3 ls a.tt (xor M a.tt)=AC:=by simpa[v7,<- xu] using uk
      have hpz0':beq (land (sub pz a.c) gd) gd=AC:=beq_eq.mpr xr;have hfr':v5 M (xor M a.tt) ws=AC:=by simpa[v7,<- xu] using uo
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have xz:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw:=by
       simp[nw,xu]
      have xj:lor (lor (lor 0 (a7 AB l0)) (a7 AB t)) a.a0 =
        c9 AB nw|||a7 AB r:=by
       rw[zz,i1,bl];rfl
      rw[xz,xj,show xor M a.tt=z from xu.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yg ⊢
      . left;have zo:ble ws.length (k+3)=AC:=ble_eq.mpr ui;have zj:beq (c9 AB nw|||a7 AB r) z0=AC:=by simpa[beq_eq,n3] using yg
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AC:=ble_eq.mpr (by simp at s;omega);have xc:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr zf
        have zj:beq (lor (c9 AB nw|||a7 AB r) a.s0) z0=AC:=by
         rw[beq_eq,i1,<- yg,n3,n3];apply aw;intro i;simp only[au]
         change ((c9 AB nw).testBit i||(a7 AB r).testBit i||(c9 AB a).testBit i) =
             ((c9 AB nw).testBit i||((c9 AB a).testBit i||(a7 AB r).testBit i))
         cases (c9 AB nw).testBit i<;>cases (a7 AB r).testBit i<;>cases (c9 AB a).testBit i<;>rfl
        simp only[zo,xc,zj,BP,↓reduceIte,BW];rfl
     have ue:⟨z,zi,m⟩ ∈ x8 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u1:⟨z,zi,m⟩ ∈ x8 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply bM l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vi
      rwa [<- xg] at u1
     have ud:beq ws.length (k+4)=AB:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AB,by simp[ud,ue,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ij {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC /\
            M.testBit pq.2=AC/\target.testBit pq.2=AB)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,e4 M pairs lanes w) ->
   t5 avM_fn lanes k nb.toNat pz ws ->
   o4 (f2 M) (g3 M) target nb.toNat ls zs (ws.map F.tt).toFinset ->
   zs.length<=k ->
   k9 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=AC:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AJ (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=T0 e d
  cases nb<;>simp[k9,y7,Jh,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k9 y7;simp only[ae,↓reduceIte];exact Bi e (p3 d) f
   . unfold k9 y7;simp only[↓reduceIte];exact Bi e (p3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k9 y7;simp only[ae,↓reduceIte];exact Ie e (fun w hw=>(m w hw).sub) z y (p3 d) f
    . unfold k9 y7;simp only[↓reduceIte];exact Ie e (fun w hw=>(m w hw).sub) z y (p3 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p9 (p3 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=b9 pz l :=
     (w4 lanes.length pz j.1).mp (I3 t e m j (p3 d) f)
    apply bP (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map F.tt=[target]
    . left;simp[Jh,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=cR hp t e m j d f hg;unfold p6;simp only[z3]
      by_cases r:(!nb||beq ws.length (k+4))=AC
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (a7 AB ws) (2^pairs.length - 1)=AC:=beq_eq.mpr s;simp only[u,↓reduceIte,AV,bs,bz];exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AV,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
def B5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B5 tt rest
def B6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B6 tt rest
lemma aH (tt:ℕ) (d:W (ℕ×ℕ)) :
  O1 (B5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[B5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q5];simp only[BC]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*B5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i6] using he
    | succ l =>
     rw[q4]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*B5 tt e)/64 =
       B5 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma aI (tt:ℕ) (d:W (ℕ×ℕ)) :
  O1 (B6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[B6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q5];simp only[BC]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*B6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i6] using he
    | succ l =>
     rw[q4]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*B6 tt e)/64 =
       B6 tt e:=by omega
     rw[hd];simpa[BD] using ih.2 l (dd hl)
lemma N7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W F} (o:∀ w ∈ ws,e4 M h d w) (i:ws.length<=63) :
  g0 ws < 64^d.length /\
  ∀ l < d.length,b9 (g0 ws) l=i4 ws l/\i4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g0,i4,V4],by simp[i4]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e4 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=o2 k
  have j:=Bc d.length w.c (g0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b9 (w.c+g0 e) l=b9 w.c l+i4 e l /\
   b9 w.c l+i4 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c4:ℕ:=68719476735
def g8:ℕ:=6900478741
lemma dJ:c4=2^i8 - 1:=by decide +kernel
lemma E3 (r:ℕ):c4.testBit r=decide (r < i8):=by
 rw[dJ,ax]
def Jp:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def fR (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def C0:W (W ac):=Jp.map fR
def U:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Gj (M:ℕ):ad ℕ:=(U.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b3 (M k:ℕ):Prop:=¬ l6 (f2 M) (g3 M) (g8&&&M) k 1 (Gj M)
def J8 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:F):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t7 e w.tt)&&beq w.hi (t6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B5 w.tt d)&&beq w.b (B6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o8 d.length) w.c)
def L3 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=t7 e w
 let hi:=t6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B5 w d
 let b:=B6 w d
 let c:=lor a b
 let nc:=xor (o8 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w8 xs d else w8 xs (x::d)
lemma V3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:F}
  (h:J8 M e d w=AC):e4 M e d w:=by
 unfold J8 at h;simp only[ah,cj,beq_eq,i6,i1,v7] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact aH w.tt d
 . rw[hb];exact aI w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h7 (F:W (W ac)) (i:ℕ):ℕ:=z5 (F.map fun w=>w.getD i AB)
lemma cH (F:W (W ac)) (i r:ℕ) :
  (F.map fun w=>w.getD i AB).getD r AB=(F.getD r []).getD i AB:=by
 simp only[cx,CA];cases F[r]?<;>simp
lemma y6 (F:W (W ac)) (i r:ℕ) :
  (h7 F i).testBit r=(F.getD r []).getD i AB:=by
 rw[h7,Bz,cH]
lemma Cg {F:W (W ac)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only[cx,cy h,Option.getD_some];exact cc h
lemma Cf {F:W (W ac)} {r:ℕ} (h:F.length<=r):F.getD r []=[]:=by
 simp[BJ h]
lemma cJ {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AB=w.getD i AB:=by
 simp only[step,cx];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BJ (by simp;omega),BJ (by omega)]
lemma cI {w:W ac} {g:Gate} :
  (step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by
 simp[step]
lemma Je (F:W (W ac)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>step w g)).getD r []=if r < F.length then step (F.getD r []) g else []:=by
 simp only[cx,CA]
 by_cases h:r < F.length
 . simp[h]
 . simp[h]
lemma Cr {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):h7 (F.map (fun w=>step w g)) i=h7 F i:=by
 apply aw;intro r;rw[y6,y6,Je]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];rw[cJ (by rw[hl _ (Cg h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Cf (cz h)]
lemma cT {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L<=i):h7 F i=0:=by
 apply aw;intro r;rw[y6,cp]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Cg h)];exact hi)
 . rw[Cf (cz h)];rfl
lemma dS {F:W (W ac)} (hN:F.length=i8) (i r:ℕ) (hr:i8<=r) :
  (h7 F i).testBit r=AB:=by
 rw[y6,Cf (by omega)];rfl
lemma Jn {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AB):x&&&c4=x:=by
 apply aw;intro r;rw[ar,E3]
 by_cases h:r < i8<;>simp[h];exact hx r (cz h)
lemma Jr {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=AB):x|||c4=c4:=by
 apply aw;intro r;rw[au,E3]
 by_cases h:r < i8<;>simp[h];exact hx r (cz h)
def Cv (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B7 {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i AB)) /\
   (i8<=r->z.testBit r=AB)) :
  h7 (F.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[y6,Je]
 by_cases h:r < F.length
 . simp only[h,↓reduceIte];have:=cI (w:=F.getD r []) (g:=g);rw[hl _ (Cg h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Jt:GateOp->ac
 | GateOp.not=>AC
 | _=>AB
def y9 (gs:W Gate):ℕ:=(gs.filter fun g=>Jt g.op).length
lemma Zd (C:Circuit):y9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold y9 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma cV {F:W (W ac)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=i8) (av:ad ℕ) (d:∀ i,k8 c4 av (h7 F i))
  (g:Gate) (hg:Cv g) :
  ∃ z,(k8 c4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f2 c4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 c4 a)) /\
   h7 (F.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=dS hN;have m:∀ r,i8<=r->c4.testBit r=AB:=fun r hr=>by rw[E3];simp;omega
 have hmk':∀ r,r < i8->c4.testBit r=AC:=fun r hr=>by rw[E3];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c4,inl (inr (inl rfl)),B7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),B7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c4,inl (inr (inl rfl)),B7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨h7 F i,inl (d i),B7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y6,GateOp.eval],hi i r⟩
  . refine ⟨h7 F i,inl (d i),B7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y6,GateOp.eval],hi i r⟩
  . refine ⟨c4^^^h7 F i,?_,B7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^h7 F i=0
        . exact inl (inl f)
        . by_cases e:c4^^^h7 F i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,h7 F i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y6,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨h7 F i&&&h7 F j,?_,B7 hl hN _ _ ?_⟩
    . by_cases f:h7 F i&&&h7 F j=0
      . exact inl (inl f)
      . by_cases e:h7 F i&&&h7 F j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Jn (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Jn (hi i)];exact d i
            . by_cases he:h7 F i=h7 F j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y6,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨h7 F i|||h7 F j,?_,B7 hl hN _ _ ?_⟩
    . by_cases f:h7 F i|||h7 F j=0
      . exact inl (inl f)
      . by_cases e:h7 F i|||h7 F j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BZ];exact d j
          . rw[hi1,bl,Jr (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,ct];exact d i
            . rw[hj1,Jr (hi i)] at e;exact absurd rfl e
            . by_cases he:h7 F i=h7 F j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y6,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c4^^^h7 F i,?_,B7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^h7 F i=0
        . exact inl (inl f)
        . by_cases e:c4^^^h7 F i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,h7 F i,k,bi.mpr ⟨de _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y6,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def O5 (gs:W Gate) (F:W (W ac)):W (W ac):=gs.foldl (fun F g=>F.map (fun w=>step w g)) F
lemma dB (gs:W Gate) :
  ∀ F,O5 gs F=F.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro F;simp[O5]
 | cons g gs ih=>intro F;show O5 gs (F.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma dC (gs:W Gate) (hg:∀ g ∈ gs,Cv g)
  (m:g8≠0) (l:g8≠c4) :
  ∀ (L:ℕ) (F:W (W ac)) (av:ad ℕ),(∀ w ∈ F,w.length=L)->F.length=i8 ->
   (∀ i,k8 c4 av (h7 F i))->∀ o,h7 (O5 gs F) o=g8 ->
   l6 (f2 c4) (g3 c4) g8 gs.length (y9 gs) av:=by
 induction gs with
 | nil =>
  intro L F av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L F av hl hN d o ho;obtain ⟨z,hz,f⟩:=cV hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(F.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:y9 gs<=y9 (g::gs):=by
   unfold y9;rw[BM];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k8 c4 av (h7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Cr hl g hi];exact d i
    exact inl (G0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k8 c4 (insert z av) (h7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cr hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     G0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k8 c4 (insert z av) (h7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Cr hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cw hm))
    have hnc_succ:y9 (g::gs)=y9 gs+1:=by
     unfold y9;rw[BM,ite_eq_left (by simp[Jt,j])];simp
    have h:y9 (g::gs) - 1=y9 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma eQ:C0.length=i8:=by decide +kernel
lemma Js:∀ w ∈ C0,w.length=12:=by decide +kernel
lemma M5:g8≠0/\g8≠c4/\g8&&&c4=g8:=by decide +kernel
lemma dW:(AI 12).all (fun i =>
 let x:=h7 C0 i
 beq x 0||beq x c4||(U.map (fun u=>land u c4)).contains x)=AC:=by decide +kernel
lemma dV:z5 (Jp.map (fun p=>(6900478741:ℕ).testBit (6*p.1.val+p.2.val)))=g8:=by decide +kernel
def U9 (i j w:Nat):Nat:=S1 (CE 2 i) fun pi=>S1 (CE 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q11 (i j w:Nat):U9 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold U9;rw[Da,Da,W7,W7];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma aW (i j w k:Nat) :
  (U9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q11]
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
def n6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>U9 i j (n6 xs w)
def Bs:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bs xs)
lemma M2 (xs:W (Nat×Nat)) (w k:Nat) :
  (n6 xs w).testBit k=w.testBit (Bs xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (aW i j _ k).trans (ih _)
lemma aU (xs:W (Nat×Nat)):Function.Injective (n6 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Bs xs).surjective k;simpa only[M2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma aT (xs:W (Nat×Nat)) (a b:Nat) :
  n6 xs (a&&&b)=n6 xs a&&&n6 xs b:=by
 apply aw;intro j;simp only[M2,ar]
lemma bD (xs:W (Nat×Nat)) (a b:Nat) :
  n6 xs (a|||b)=n6 xs a|||n6 xs b:=by
 apply aw;intro j;simp only[M2,au]
lemma aV (xs:W (Nat×Nat)) (a b:Nat) :
  n6 xs (a^^^b)=n6 xs a^^^n6 xs b:=by
 apply aw;intro j;simp only[M2,ay]
lemma aJ (xs:W (Nat×Nat)):n6 xs 0=0:=by
 apply aw;intro j;simp[M2]
lemma Zp (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l6 (f2 m) (g3 m) g k nu s ->
  l6 (f2 (n6 xs m)) (g3 (n6 xs m))
   (n6 xs g) k nu (s.image (n6 xs)):=by
 let f:=n6 xs;have fi:Function.Injective f:=aU xs;have z0:f 0=0:=aJ xs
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
      . exact bh.mpr (inl (aT xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (bD xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AU f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (aV xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l9 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Z (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (f2 M) (g3 M) (g8&&&M) k 1 (l9 M A)
def E8:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E8 xs (am/2) else E8 xs (am/2)
def B (am:ℕ):W ℕ:=E8 U am
lemma aM {M k:ℕ} (h:b3 M k):Z M U k:=h
lemma If {M k:ℕ} (h:Z M U k):b3 M k:=h
lemma dE {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l9 M A ⊆ l9 M A':=by
 intro x hx;simp only[l9,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Hp {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Z M A' k):Z M A k :=
 fun hb=>h' (I6 hb (dE h))
lemma aA {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC)
  (h':Z M A' k):Z M A k :=
 Hp (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma U8 (L:W ℕ):∀ (am a:ℕ),a ∈ E8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[E8] at ha
 | cons x xs ih =>
  intro am a ha;simp only[E8] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Zf (am:ℕ) {M k:ℕ} (h:b3 M k):Z M (B am) k :=
 Hp (fun a ha=>U8 U am a ha) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ o4 (f2 M) (g3 M) (g8&&&M) 1 0 zs S
lemma Aw {M K:ℕ} {A:W ℕ} (h:a4 M A K []) :
  Z M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=bA hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma bO (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AC)
  (h1:a4 M A' K f) (h2:a4 M A K (w::f)):a4 M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l9,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def O7 (M:ℕ) (d:W ℕ) (l:W F):ac:=d.all (fun r=>(l.map F.tt).contains (land r M))
def l7 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W F :=
 let e:=v6 M d (AI i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w8 raw []).map (L3 e f)
def B4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W F)
  (A:W ℕ):ac :=
 let g:=v6 M d (AI i8)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map F.tt).Nodup &&
 f.all (J8 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map F.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=v6 M d (AI i8)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m4 (M d f g:ℕ):ac :=
 let e:=v6 M d (AI i8)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l8 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m4 M d e i=AC)
  (hl:c5 M g h K f=AC) :
  d5 M d e i g h K f=AC:=by
 unfold d5;unfold m4 at hb;unfold c5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma bI (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W F)
  (A:W ℕ) :
  B4 M d g j h i K f e A =
   (d5 M d g j h i K f &&
   decide (e.map F.tt).Nodup &&
   e.all (J8 M (v6 M d (AI i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map F.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ja:∀ (xs d:W ℕ) (y:ℕ),y ∈ w8 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[w8]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AC
  . have hx:x ∈ d:=bu.mp hc;rw[w8,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[w8,ite_eq_right hc,ih,aN,aN];tauto
lemma bJ:∀ (xs d:W ℕ),d.Nodup->(w8 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[w8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AC
  . rw[w8,ite_eq_left hc];exact ih d h
  . rw[w8,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma fQ (d e:W (ℕ×ℕ)) (w:ℕ):(L3 d e w).tt=w:=rfl
lemma cY (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (L3 d e)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,fQ]
lemma Ji (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l7 M d e A).map F.tt =
   w8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 cY _ _ _
lemma cU {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AB) (h1:beq y M=AB) :
  J8 M d e (L3 d e y)=AC:=by
 unfold J8 L3;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Jf {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:F}
  (hw:w ∈ l7 M d e A) :
  ∃ x ∈ A,w=L3 (v6 M d (AI i8)) e (land x M) /\
   beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l7,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ja _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Br {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d5 M d f j g i K e=AC) :
  B4 M d f j g i K e (l7 M d e A) A=AC:=by
 rw[bI,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ji];exact bJ _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Jf hw;exact cU (by rw[i6,i6,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l7 M d e A).map F.tt).contains (land x M))=AC
   rw[Ji]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ja _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Jf hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=dF ha hl
lemma aL {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AC) (h:a4 M A K req'):a4 M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Yv {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:Z M A K) :
  a4 M A K e:=by
 intro zs S f hS _ d;exact h (I6 (V0 (Hk (p3 d)) f (le_refl 1)) hS)
lemma Iz {M d xc zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W F}
  {A zu:W ℕ}
  (zr:B4 M d xc zv m o K e z A=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (x4:∀ l ∈ z.sublists.filter (fun l=>O7 M zu l&&A8 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ o4 (f2 M) (g3 M) d 1 0 zs (l.map F.tt).toFinset) :
  a4 M A K zu:=by
 unfold B4 at zr
 simp only[ah,cj,beq_eq,ble_eq,i6,v7,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have y1:d≠0:=fun he=>by simp[he] at xg
 have xz:d≠M:=fun he=>by simp[he] at xf
 let i:=v6 M d (AI i8)
 have v:∀ pq ∈ i,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Bu M d (AI i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xo⟩,xn⟩,xi⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g8&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xi,?_⟩
  . rw[z2];intro he;simp[he] at xo
  . rw[z2];intro he;simp[he] at xn
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t x3 xp xa;rw[<- k] at xa;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map F.tt).Nodup:=by
  have xh:(l.map F.tt).Sublist (z.map F.tt):=List.Sublist.map F.tt List.filter_sublist;exact zk.sublist xh
 have j:∀ w ∈ l,e4 M i e w:=fun w hw =>
  V3 (zj w (ca.mp hw).1)
 have zq:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zl:=x3 xm;simp only[l9,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xv,xu⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zm⟩:=az.mp s;exact ⟨w,⟨xd,zm.symm ▸ xm⟩,zm⟩
 have hpor':o4 (f2 M) (g3 M) d 1 0 zs (l.map F.tt).toFinset:=zq ▸ xa;have htr':=p3 hpor'
 have zt:l.length<=K+1:=by
  have:=p9 htr';rw[bR za,cb] at this;omega
 have xl:=T2 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=N7 j (by omega)
 have zb:=m6 e.length (l8 K e) (g0 l) xl.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cx,cy f];exact cc f
  have:=y _ s;rw[xl.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:t5 (fun M'=>l9 M' A) e K 1 (o - g0 l) l:=by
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
  rw[x1];exact I3 (avM_fn:=fun M'=>l9 M' A) z1 za j zz htr' t
 have yf:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=I2 v j htr';rw[hl,y8] at h1
    have zx:0 < i.length:=by
     have xr:∃ b < i8,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y1;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=AC
        . exact dg.mpr (zc b hb' z0)
        . have xj:M.testBit b=AB:=dg.mpr z0;rw[k,ar,xj,br]
      . have z0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,E3] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,E3] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xi,yd,yc⟩:=xr;obtain ⟨q,yb,ya,y2⟩:=xs
     have s:(p,q) ∈ i:=by
      simp only[i,Bm,N6,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xi,yd,yc⟩,q,⟨yb,ya,y2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have ye:A8 zv m o K l=AC:=by
  unfold A8;simp only[yf,aj,ak,ah,ble_eq,beq_eq,i6];refine ⟨⟨⟨zt,xk⟩,?_⟩,?_⟩
  . rw[xb]
    cases xt:beq l.length (K+1)
    . simp only[aj];exact I2 v j htr'
    . simp only[ai];exact F9 v za j htr' t (beq_eq.mp xt)
  . split_ifs with h
    . rw[xb];exact Bd v za j htr' t h
    . rfl
 have zw:O7 M zu l=AC:=by
  simp only[O7,bt,i6,bu];intro r hr;have xq:=xp r hr;rw[<- zq] at xq;exact aF.mp xq
 have zp:l ∈ z.sublists.filter (fun l=>O7 M zu l&&A8 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,ye]⟩
 exact x4 l zp zs t hpor'
lemma Zr {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W F}
  {A:W ℕ}
  (zt:B4 M d ze zn o j K e f A=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (zv:A8 zn o j K f=AC ->
   !k9 M d ze zn o K AC 0 (sub j (g0 f)) f=AC) :
  a4 M A K A:=by
 unfold B4 at zt
 simp only[ah,cj,beq_eq,ble_eq,i6,v7,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,x4⟩,x3⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xk:d≠0:=fun he=>by simp[he] at x4
 have xj:d≠M:=fun he=>by simp[he] at x3
 let s:=v6 M d (AI i8)
 have r:∀ pq ∈ s,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Bu M d (AI i8)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xi⟩,xh⟩,xa⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g8&&&p.1:=by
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
 have m:∀ w ∈ f,e4 M s e w:=fun w hw=>V3 (zm w hw)
 have xc:(f.map F.tt).toFinset=S:=by
  rw[<- xd];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xt⟩,rfl⟩;exact xt
  . intro xg;have zo:=zz xg;simp only[l9,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xr,xq⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xr
    . exact absurd h1 xq
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xg⟩,zp⟩
 have hpor':o4 (f2 M) (g3 M) d 1 0 zs (f.map F.tt).toFinset:=xc ▸ x1;have htr':=p3 hpor'
 have zu:f.length<=K+1:=by
  have:=p9 htr';rw[bR g,cb] at this;omega
 have xf:=T2 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=N7 m (by omega)
 have zc:=m6 e.length (l8 K e) (g0 f) xf.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cx,cy i];exact cc i
  have:=z0 _ y;rw[xf.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:t5 (fun M'=>l9 M' A) e K 1 (j - g0 f) f:=by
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
  rw[zj];exact I3 (avM_fn:=fun M'=>l9 M' A) v g m zi htr' z
 have y2:f.isEmpty=AB:=by
  cases hl:f
  . exfalso;have h1:=I2 r m htr';rw[hl,y8] at h1
    have zw:0 < s.length:=by
     have xn:∃ b < i8,M.testBit b=AC/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xk;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases za:M.testBit b=AC
        . exact dg.mpr (zd b hb' za)
        . have xb:M.testBit b=AB:=dg.mpr za;rw[t,ar,xb,br]
      . have za:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,E3] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,E3] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xa,xz,xy⟩:=xn;obtain ⟨q,xx,xw,xv⟩:=xo
     have y:(p,q) ∈ s:=by
      simp only[s,Bm,N6,BL,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xa,xz,xy⟩,q,⟨xx,xw,xv⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have y1:A8 zn o j K f=AC:=by
  unfold A8;simp only[y2,aj,ak,ah,ble_eq,beq_eq,i6];refine ⟨⟨⟨zu,xe⟩,?_⟩,?_⟩
  . rw[zr]
    cases xp:beq f.length (K+1)
    . simp only[aj];exact I2 r m htr'
    . simp only[ai];exact F9 r g m htr' z (beq_eq.mp xp)
  . split_ifs with h
    . rw[zr];exact Bd r g m htr' z h
    . rfl
 have h1:=Ij (avM_fn:=fun M'=>l9 M' A) xk xj r v K AC 0
  (j - g0 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv y1;change !k9 M d ze zn o K AC 0 (j - g0 f) f=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma S5 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d f j g h K e=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g0 (l7 M d e A)),l7 M d e A⟩]:W h8).all
   (fun s=>!k9 M d f j g K AC s.ls s.pz s.ws)=AC) :
  a4 M A K A :=
 Zr (Br k) hL (fun _=>by simpa using i)
lemma Zu {K m:ℕ}
  (d:U.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=AC)
  (h:a4 c4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ o4 (f2 c4) (g3 c4) g8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp d x (U8 U m x hx);simpa[ah,i6,and_assoc] using hp
 have ht:g8&&&c4=g8:=M5.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma c8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AC) (h':Z M A' k):Z M A k:=aA h h'
lemma a3 (am:ℕ) {M k:ℕ} (h:b3 M k):Z M (B am) k:=Zf am h
lemma a9 {M k:ℕ} (h:b3 M k):Z M U k:=h
lemma c0 {M k:ℕ} (h:Z M U k):b3 M k:=h
lemma e0 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AC) (h1:a4 M A' K d) (h2:a4 M A K (w::d)):a4 M A K d:=bO w hA h1 h2
lemma d9 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AC) (h:a4 M A K req'):a4 M A K d:=aL e h
lemma u6 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:Z M A K):a4 M A K d:=Yv d h
lemma o9 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):Z M A K:=Aw h
lemma N {a b:ac} (h:(a&&b)=AC):a=AC:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AC):b=AC:=(ah a b ▸ h).2
lemma J {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def W4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Hh {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ W4 M A<->x ∈ l9 M A:=by
 simp only[W4,l9,ca,az,bi,aF,
  ah,cj,i6]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,dg.mpr (fun h=>h0 (beq_eq.mp h)),dg.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Ig:Nat->Nat->W (Nat×Nat)
 | 0,_=>[]
 | k+1,n=>(n % 64,(n/64) % 64)::Ig k (n/4096)
def X (n:ℕ):W (ℕ×ℕ):=if n=0 then [] else Ig ((n.log2+12)/12) n
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n6 xs M) M'&&beq (n6 xs (land g8 M)) (land g8 M')&&(W4 M A).all (fun x=>(W4 M' A').contains (n6 xs x))
lemma Y {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:V xs M M' A A'=AC)
  (h:Z M' A' k):Z M A k:=by
 unfold V at d;simp only[ah,beq_eq,i6,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Zp xs M (g8&&&M) k 1 (l9 M A) hb;rw[hM,hT] at hb';apply h;apply I6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Hh.mp (e x (Hh.mpr hx))
lemma Bq:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(E8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold E8
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (U8 xs (m/2) x e),Bq xs (m/2) d.2⟩
  . exact Bq xs (m/2) d.2
def g6 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c4) M_sub&&!beq (land g8 M_sub) 0&&!beq (land g8 M_sub) M_sub&&ble K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma h9 {M_sub K_sub K m:ℕ}
  (p:U.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=AC)
  (z1:U.Nodup)
  (d:g6 M_sub K_sub K (B m)=AC)
  (hL:Z M_sub (B m) K_sub) :
  a4 c4 (B m) K (B m):=by
 unfold g6 at d;simp only[ah,cj,beq_eq,ble_eq,i6] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g8&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g8&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g8&&&c4=g8:=M5.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp p x (U8 U m x hx);simpa[ah,i6,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l9,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=p3 k
 have g:∀ t ∈ (B m).toFinset,k8 M_sub (l9 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Hi j z0 z zs 1 (B m).toFinset (l9 M_sub (B m)) y g;have q:(B m).Nodup:=Bq U m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AC)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (V0 z2 e (le_refl 1))
def J0 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W F->W ℕ->ℕ->ℕ->ℕ->W F->W h8
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W h8) []
    (let l:=f.reverse
     AA (motive:=fun _=>W h8) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (j5 e l) (beq len K))
       (beq (a7 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W h8) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W h8)
       (AA (motive:=fun _=>W h8) []
        (J0 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W h8) []
       (S1 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W h8) []
         (S1 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W h8) []
           (J0 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def q0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W F):W h8:=J0 h e K g M d (J9 AC d) 0 f 0 []
lemma cS (l1 l2:W F):g0 (l1++l2)=g0 l1+g0 l2:=by
 induction l1 with
 | nil=>simp[g0]
 | cons w ws ih=>change w.c+g0 (ws++l2)=(w.c+g0 ws)+g0 l2;omega
lemma Ay {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W F} (g:∀ w ∈ ws,e4 M e f w) (r:ℕ) (hr:e.length<=r) :
  (a7 d ws).testBit r=AB:=by
 rw[m3];simp only[AX];intro w hw;have h1:=Jk (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AC);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AC);rw[h1];decide
lemma Hn {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W F} (g:∀ w ∈ ws,e4 M d f w) (h:a7 AB ws=2^d.length - 1) :
  a7 AC ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m3,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m3,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AC at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Ay g r i,ax];simp[hr]
lemma Hf {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W F} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e4 M d e w) (g:∀ w ∈ ws,e4 M d e w)
  (f:a7 AC (l1++l2)=2^d.length - 1) :
  lor (a7 AC l1) (a7 AC ws)=2^d.length - 1:=by
 apply aw;intro r;change ((a7 AC l1)|||(a7 AC ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AC:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,B2,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m3,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(a7 AC ws).testBit r=AC:=by
      rw[m3,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,CD]
 . have j:d.length<=r:=by omega
   rw[Ay h r j,Ay g r j,ax];simp[hr]
lemma aE {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W F} (m:∀ w ∈ p,e4 M l d w) (o:∀ w ∈ q,e4 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l8 K d - g0 (p++q))&&&f8 d.length=f8 d.length) :
  (l8 K d - g0 p)&&&f8 d.length=f8 d.length:=by
 have u:=T2 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e4 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=N7 n (by omega);have j:=N7 m (by simp at t;omega)
 have i:=m6 d.length (l8 K d) (g0 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m6 d.length (l8 K d) (g0 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cx,cy e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[w4 d.length _ i.1] at hg;rw[w4 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i4 p f<=i4 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i4]
  | cons w ws ih=>simp only[ci,i4];exact Nat.add_le_add_left ih _
 omega
lemma Hg {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W F),
   l2.Sublist ws ->
   ((d.reverse++ws).map F.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e4 M e lanes w) ->
   O7 M zb (d.reverse++l2)=AC ->
   A8 (2^e.length - 1) (f8 lanes.length) (l8 K lanes) K (d.reverse++l2)=AC ->
   (⟨0,l8 K lanes - g0 (d.reverse++l2),d.reverse++l2⟩:h8) ∈
    J0 (2^e.length - 1) (f8 lanes.length) K zb M ws (J9 AC ws)
     d.length (l8 K lanes - g0 d.reverse) (a7 AC d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[AN] at o q ⊢;unfold A8 at q;simp only[ah,cj,ble_eq,beq_eq,i6] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AC:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:a7 AC d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hn o hnc
  unfold J0
  have zi:(!d.isEmpty&&beq (a7 AC d.reverse) (2^e.length - 1))=AC:=by
   simp[z2,zq]
  have zh:AA
    (AA AC (j5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (a7 AB d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AC:=by
   cases h1:d.length.beq (K+1)
   . simp only[i2]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l8 K lanes - g0 d.reverse,d.reverse⟩:h8) ∈
   AA (motive:=fun _=>W h8) [] [⟨0,l8 K lanes - g0 d.reverse,d.reverse⟩]
    (AA
     (AA AC (j5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (a7 AB d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e4 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e4 M e lanes w:=o w (BK _ (List.mem_cons_self));have j:∀ x ∈ ws,e4 M e lanes x:=fun x hx=>o x (BK _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e4 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BK _ (t.subset hl))
  have i:=q;unfold A8 at i;simp only[ah,cj,ble_eq,beq_eq,i6] at i
  have l:a7 AC (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Hn zm hnc
  rw[cQ AC (w::ws)];unfold J0;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[BF,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[BF,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map F.tt hsub').subset za)
   have k:lor (a7 AC d.reverse) (a7 AC ws)=2^e.length - 1 :=
    Hf hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map F.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map F.tt)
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
    rw[be,cS];change g0 d.reverse+(w.c+0)=_;omega
   have zf:sub (l8 K lanes - g0 d.reverse) w.c =
     l8 K lanes - g0 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e4 M e lanes x:=fun x hx=>by
    rw[be,bp,BW] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e4 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l8 K lanes - g0 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply aE zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (a7 AC d.reverse) w.s1=a7 AC (w::d).reverse:=by
    rw[be,B2];change (a7 AC d.reverse)|||w.s1=(a7 AC d.reverse)|||(w.s1|||0);simp
   have k:lor (a7 AC (w::d).reverse) (a7 AC ws)=2^e.length - 1:=by
    apply Hf hsub' m j;rw[n];exact l
   simp only[s,i2,↓reduceIte,Da,zf,i6,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map F.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e4 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma bE {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W F}
  {A zr:W ℕ}
  (zc:B4 M e z1 zf k g K d m A=AC)
  (hL:∀ p ∈ d,Z p.1 A (p.2 - 1))
  (zq:(q0 zf k g K zr M m).all
   (fun s=>!k9 M e z1 zf k K AC s.ls s.pz s.ws)=AC) :
  a4 M A K zr:=by
 have zz:=zc;unfold B4 at zc
 simp only[ah,cj,beq_eq,ble_eq,i6,v7,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,x4⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xc:e≠0:=fun he=>by simp[he] at zx
 have xb:e≠M:=fun he=>by simp[he] at zw
 let z0:=v6 M e (AI i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AC/\e.testBit pq.1=AC /\
   M.testBit pq.2=AC/\e.testBit pq.2=AB:=Bu M e (AI i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f2 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,x3⟩,x2⟩,xd⟩,_⟩:=v p hp
  have q:e&&&p.1=g8&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xd,?_⟩
  . rw[q];intro he;simp[he] at x3
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e4 M z0 d w:=fun w hw=>V3 (zd w hw);apply Iz zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g0 l,l⟩:h8) ∈ q0 zf k g K zr M m:=by
  unfold q0;rw[zi,r,t]
  have h1:=Hg x4 i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g0,a7] using h1
 have zg:∀ w ∈ l,e4 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map F.tt).Nodup:=n.sublist (j.map F.tt);have htr':=p3 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p9 htr';rw[bR zj,cb] at this;omega
 have x1:=T2 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=N7 zg (by omega)
 have y:=m6 d.length (l8 K d) (g0 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cx,cy f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:t5 (fun M'=>l9 M' A) d K 1 (g - g0 l) l:=by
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
 have h1:=Ij (avM_fn:=fun M'=>l9 M' A) xc xb zn o K AC 0
  (g - g0 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g0 l,l⟩ ze;change !k9 M e z1 zf k K AC 0 (g - g0 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d5 M d g j f h K e=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:(q0 j f h K k M (l7 M d e A)).all
   (fun s=>!k9 M d g j f K AC s.ls s.pz s.ws)=AC) :
  a4 M A K k :=
 bE (Br l) hL i
lemma d8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d g j f h K e=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:(q0 j f h K [] M (l7 M d e A)).all
   (fun s=>!k9 M d g j f K AC s.ls s.pz s.ws)=AC) :
  Z M A K :=
 Aw (d7 k hL i)
lemma k6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d5 M d g j f h K e=AC)
  (hL:∀ p ∈ e,b3 p.1 (p.2 - 1))
  (i:(q0 j f h K [] M (l7 M d e U)).all
   (fun s=>!k9 M d g j f K AC s.ls s.pz s.ws)=AC) :
  b3 M K :=
 If (d8 k (fun p hp=>aM (hL p hp)) i)
lemma Ze {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W F}
  (hI:g=l7 M d e A)
  (l:d5 M d f k h i K e=AC)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (j:([⟨0,sub i (g0 g),g⟩]:W h8).all
   (fun s=>!k9 M d f k h K AC s.ls s.pz s.ws)=AC) :
  a4 M A K A:=by
 subst hI;exact S5 l hL j
abbrev z4 (cell target ngoal m60 guard k:ℕ) (s:h8):ac :=
 !k9 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev E9 (cell target ngoal m60 guard k:ℕ) (q:ac×h8):ac :=
 !k9 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a8 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (q0 M60 GD BI K req M (l7 M T L A)).all (z4 M T NG M60 GD K)
lemma cN {K u t:ℕ} {masks:W ℕ}
  (z1:d5 c4 g8 t u 0 0 K []=AC)
  (v:U.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=AC)
  (z0:(q0 u 0 0 K [] c4 (l7 c4 g8 [] U)).all
   (fun s=>masks.any (fun m=>s.ws.map F.tt==B m))=AC)
  (every:∀ m ∈ masks,a4 c4 (B m) K (B m)) :
  b3 c4 K:=by
 have d:=Br (A:=U) z1;have z:=d;unfold B4 at d
 simp only[ah,cj,beq_eq,ble_eq,i6,v7,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=v6 c4 g8 (AI i8)
 have k:∀ w ∈ l7 c4 g8 [] U,e4 c4 r [] w :=
  fun w hw=>V3 (g w hw)
 apply If;apply Aw;apply Iz z a5;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l7 c4 g8 [] U):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g0 l,l⟩:h8) ∈
   q0 u 0 0 K [] c4 (l7 c4 g8 [] U):=by
  unfold q0
  have h1:=Hg (lanes:=[]) z2 (fun _ h=>by cases h)
   (l7 c4 g8 [] U) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l8] using y)
  rw[q];simpa[g0,a7,f8,l8] using h1
 have h:=bt.mp z0 ⟨0,0 - g0 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Zu v (every m hm) zs hz hp
abbrev dh:=[(16357786575,10)]
abbrev di:=[(7989150,10),(7722845,10)]
abbrev dj:=[(7989150,10)]
abbrev dk:=[(7722845,10)]
abbrev dl:=B 4094
abbrev dm:=B 4091
abbrev dn:=B 2047
abbrev dp:=B 4093
abbrev dq:=B 4031
abbrev dr:=B 3071
abbrev ds:=B 4063
abbrev dt:=B 4087
abbrev du:=B 2043
abbrev dv:=B 3583
abbrev dw:=B 3967
abbrev dx:=B 4029
abbrev dy:=B 3839
abbrev dz:=B 2039
abbrev ea:=B 4079
abbrev eb:=B 4027
abbrev ec:=B 2031
abbrev ed:=B 2045
abbrev ee:=B 2015
abbrev ef:=B 3999
abbrev eg:=B 3567
abbrev eh:=B 2046
abbrev ei:=B 3551
abbrev ej:=B 3067
abbrev ek:=B 3575
abbrev el:=B 3579
abbrev em:=B 3835
abbrev en:=B 3581
abbrev eo:=B 4030
abbrev ep:=B 3069
abbrev er:=B 3063
abbrev es:=B 3963
abbrev et:=B 3935
abbrev eu:=B 3807
abbrev ev:=B 3070
abbrev ew:=B 4023
abbrev ex:=B 4015
abbrev ey:=67645734912
abbrev ez:=4363141380
abbrev fa:=17452565520
abbrev fb:=8726282760
abbrev fc:=0xffffffffffffffffffffffff
abbrev fd:=1056964608
abbrev fe:=0x7ffffffffffffffffffffffff
abbrev ff:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fg:=2181570690
abbrev fh:=0x20820820820820820820820820820820820820820820820820820
abbrev fj:=258048
abbrev fk:=0x7fffffffffffffff
abbrev fl:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fm:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fo:=1090785345
abbrev fp:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fq:=16515072
abbrev fr:=16357786575
abbrev fs:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev ft:=51254397935
abbrev fu:=0x7ffffffff
abbrev fv:=0x20820820820820820820
abbrev fw:=0x820820820820820
abbrev fx:=8255455
abbrev fy:=31632775005
abbrev fz:=32723558430
abbrev ga:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gb:=0xfffffffffffffffffffffffffffffffffff
abbrev gc:=0x820820820820
abbrev gf:=28991141595
abbrev gg:=24702186967
abbrev gh:=33814345695
abbrev gi:=68702961663
abbrev gj:=64340868859
abbrev gk:=16110060495
abbrev gl:=0x820820
abbrev gm:=1023663997
abbrev gn:=16361718735
abbrev gp:=34905131040
abbrev gq:=0xfffffffffffffff
abbrev gr:=0x20820820820820
abbrev gu:=16361717775
abbrev gv:=63351013115
abbrev gw:=32220243870
abbrev gx:=104025
abbrev gy:=0x20820820820820820820820820820820820820820
abbrev gz:=0xffffffffffffffff
abbrev ia:=0xfffffffff
abbrev ib:=6900478741
abbrev ic:=7722845
abbrev ie:=0xfffffffffffffffffffffffff
abbrev ig:=20401173715
abbrev ii:=46171077355
abbrev ij:=11811160779
abbrev ik:=0xd44a529324a8a25292925922a52a495146891494a492aa35253235129482042211082085084081084
abbrev il:=7989150
abbrev im:=33294251999
abbrev io:=14377014
abbrev ip:=108186
abbrev iq:=237177
abbrev ir:=7987230
abbrev it:=11811205835
abbrev iu:=221512525
abbrev iv:=6627001093
abbrev iw:=79059
abbrev ix:=24702185495
abbrev iy:=0x20820820820
abbrev iz:=511305630
abbrev ja:=0x20820820820820820
abbrev jb:=67612438462
abbrev jc:=24702186944
abbrev jd:=145635
abbrev je:=0x20820820820820820820820
abbrev jf:=32220241950
abbrev jg:=0x820820820
abbrev jh:=486659933
abbrev ji:=2147529233
abbrev jj:=6125015
abbrev jk:=54774411315
abbrev jl:=44627396842
abbrev jm:=32220120990
abbrev jn:=28991141568
abbrev jo:=13962052416
abbrev jp:=6447460629
abbrev jq:=0x7ffffffffffffffffffffff
abbrev jr:=50163878784
abbrev js:=32723560320
abbrev jt:=27917393946
abbrev ju:=26913866824
abbrev jv:=0x4c05015825437d281389485535839941a3db89e59f120
abbrev jw:=37449
abbrev jx:=0xfffff
abbrev jy:=754977645
abbrev jz:=61818997994
abbrev kc:=59070447095
abbrev kd:=27917395610
abbrev ke:=26913866954
abbrev kf:=25840123914
abbrev kg:=5592384
abbrev kh:=5042965
abbrev kk:=4718908181
abbrev kl:=3408717
abbrev km:=3271557123
abbrev kn:=3212490
abbrev ko:=2929355
abbrev kp:=0x29a68a28a289e79a69a69a6922861a65a289e8a67a679a49228638e38e69a59628e39a69a39a18a6
abbrev kq:=419484437
abbrev kr:=0x20820
abbrev ks:=7518028231
abbrev kt:=6895498005
abbrev ku:=6883434516
abbrev kv:=61807463658
abbrev kx:=61740354794
abbrev ky:=59070443575
abbrev kz:=5370019845
abbrev la:=42530242599
abbrev lc:=32723435550
abbrev ld:=26843612362
abbrev lf:=2600514065
abbrev lg:=120669
abbrev lh:=973082298
abbrev li:=5858710
abbrev lj:=3933135
abbrev lk:=0xffffffffffffff
abbrev ll:=0x7fffffffffffff
abbrev lm:=0x3ffff
abbrev ln:=5452595205
abbrev lp:=3221237763
abbrev lq:=1006878780
abbrev lr:=1006636860
abbrev lu:=32220243840
abbrev lv:=30541987868
abbrev lw:=25082033623
abbrev lx:=18254726338
abbrev ly:=14180155392
abbrev lz:=14176748365
abbrev ma:=74898
abbrev mb:=7454748
abbrev md:=5857302
abbrev me:=124830
abbrev mf:=0x7c08818028434d259365871989e11f
abbrev mg:=0x3c08416c254324440688770858934c7cd64e4cf890652813694695716
abbrev mh:=9663676618
abbrev mi:=511182750
abbrev mj:=251659215
abbrev ml:=238551950
abbrev mm:=0xffffffff
abbrev mo:=66521915200
abbrev mq:=65431388160
abbrev mr:=59978772535
abbrev ms:=56922427392
abbrev mt:=44023585344
abbrev mu:=37581109440
abbrev mv:=32723437470
abbrev mw:=30072112896
abbrev mx:=26843649625
abbrev my:=25773016202
abbrev mz:=23628088726
abbrev nd:=16110060480
abbrev nf:=15267267470
abbrev ng:=15267266574
abbrev nh:=14176747533
abbrev ni:=11814088715
abbrev nj:=11814044352
abbrev nl:=10385895
abbrev nm:=0x249a59e69259a89e79e89279e88a48e38e38e39659659659a69a6
abbrev nn:=0x218e69a79e79e79e69a49249249249269a69e79e4924924921921
abbrev np:=0x1001040040040000000000040001040000000041040000000000
abbrev nq:=0x1001000000001001000001040000000000000040000000040000
abbrev nr:=0x1000001000040041041041041000000001000040001001040040
abbrev ns:=6817434
abbrev nt:=5858688
abbrev nv:=2884299
abbrev nx:=1835463
abbrev ny:=0x41000001040041000000001040000000000001000001000001
abbrev nz:=0x40041000001000041041000001000000000000000040001040
abbrev oa:=0x40040000001000001040000001000000040000000040001041
abbrev ob:=0x40001001000041000000001000000040000000000000000041
abbrev oc:=0x40000001001001041041041041041041041041041041041041
abbrev od:=503441310
abbrev oe:=255591375
abbrev og:=238551054
abbrev oh:=218104653
abbrev oi:=9666822346
abbrev oj:=7518028224
abbrev ol:=7516192775
abbrev oo:=6447227668
abbrev oq:=13312050
abbrev os:=0x41040000040041000041000000000000000041000000000
abbrev ot:=0x40001001040001000000000001000000001000040000000
abbrev ou:=7341852
abbrev ov:=63250345658
abbrev ow:=63250108032
abbrev ox:=63250104378
abbrev oy:=59070447040
abbrev oz:=54774414579
abbrev pa:=49073541165
abbrev pb:=47983017984
abbrev pc:=46892321515
abbrev pd:=46892318763
abbrev pe:=46171077312
abbrev pf:=45097331328
abbrev pg:=31632773120
abbrev ph:=30541874944
abbrev pk:=30072112924
abbrev pl:=23628178816
abbrev pm:=16361718720
abbrev pn:=14180156237
abbrev po:=13962105664
abbrev pp:=13962051584
abbrev pt:=11811205131
abbrev pu:=0x612653694716757
abbrev pv:=0x3404c20437c44065887c988a48e34f79049851a4db81c
abbrev pw:=0x40040000040001001000000000001000041001041000
abbrev px:=990101243
abbrev py:=906194304
abbrev ra:=889412928
abbrev rb:=755161965
abbrev rc:=604179560
abbrev rd:=494262080
abbrev re:=234881934
abbrev rf:=0x4804c25035847867c880988a34e34f49805a4db59c
abbrev rg:=0x238e39659a69a69659659659669a38e38e38e38e3
abbrev rh:=9733931210
abbrev ri:=7190235
abbrev rj:=6923904
abbrev rk:=6878716692
abbrev rl:=6657600
abbrev rm:=6627787525
abbrev rn:=6447460608
abbrev ro:=3222011907
abbrev rp:=3221225667
abbrev rq:=2147529217
abbrev rr:=102425
abbrev rt:=0x3ffffffffffff
abbrev ru:=67612184510
abbrev rv:=66521915261
abbrev rx:=64340865083
abbrev ry:=63250108090
abbrev rz:=61203483882
abbrev sc:=54774414528
abbrev sd:=46892321472
abbrev se:=46182349547
abbrev sf:=37590141120
abbrev sg:=32715696030
abbrev sh:=32715573150
abbrev si:=31625170973
abbrev sj:=30541987840
abbrev sk:=26846758090
abbrev sn:=23628088704
abbrev so:=16110121935
abbrev sp:=16110059535
abbrev sq:=14180155405
abbrev sr:=11814089408
abbrev ss:=11814044363
abbrev su:=11811205824
abbrev sv:=0x1816027836487c981b
abbrev sw:=906190902
abbrev sx:=7866270
abbrev sy:=771943342
abbrev s2:=771754926
abbrev s3:=738377772
abbrev s4:=721423083
abbrev s5:=687868521
abbrev s6:=654473703
abbrev s7:=620910912
abbrev s8:=5244180
abbrev s9:=469763868
abbrev ta:=0x3400437c41c54067c988a88b34f790791
abbrev tb:=9663677001
abbrev tc:=7633633728
abbrev td:=7633633287
abbrev te:=7518056903
abbrev tf:=7518056455
abbrev tg:=6543114246
abbrev th:=6447493909
abbrev ti:=6443238149
abbrev tj:=5453905920
abbrev tk:=1040445374
abbrev tm:=8253471
abbrev tn:=7188507
abbrev tp:=6922240
abbrev tq:=5592405
abbrev tr:=3670926
abbrev ts:=1864135
abbrev tu:=14646775
abbrev tv:=13048896
abbrev tw:=10226151
abbrev tx:=0x9659659a69a69a69a69a28e3921862
abbrev ty:=0x8a2861
abbrev tz:=0x820820820820820820820820820820
abbrev ua:=0x249659659a69a69a69a69a3861861
abbrev ub:=0x20820820820820820820820820820
abbrev uc:=973319866
abbrev ud:=822287424
abbrev ue:=469876764
abbrev uf:=440984340
abbrev ug:=436315802
abbrev uh:=369188886
abbrev ui:=234939278
abbrev uj:=218103821
abbrev uk:=203889
abbrev ul:=201327372
abbrev um:=187433675
abbrev uo:=114716
abbrev uq:=67612438400
abbrev ur:=65514495808
abbrev ut:=62159822457
abbrev uu:=62159588928
abbrev uv:=62159585337
abbrev uw:=60733721770
abbrev ux:=59978776055
abbrev uy:=54761045235
abbrev uz:=54761041971
abbrev va:=52622986466
abbrev vb:=50164067200
abbrev vc:=50163875886
abbrev vd:=49073359680
abbrev ve:=49073356845
abbrev vf:=46171074603
abbrev vg:=45801802368
abbrev vh:=45097328682
abbrev vi:=42530245056
abbrev vj:=41886316992
abbrev vk:=41886157248
abbrev vl:=38168168640
abbrev vm:=38168166435
abbrev vn:=37590138915
abbrev vo:=33294251968
abbrev vp:=32715694110
abbrev vq:=31146235712
abbrev vr:=30534534940
abbrev vs:=25769902104
abbrev vt:=25769870474
abbrev vu:=18254726336
abbrev vv:=16357785615
abbrev vw:=16110120975
abbrev vx:=15270937472
abbrev vy:=15270936590
abbrev vz:=14180156224
abbrev wc:=14176748352
abbrev wd:=13962104845
abbrev we:=11998593728
abbrev wf:=11811160075
abbrev wg:=0x8506cd3cc8ca747446804681380
abbrev wh:=0x84178380454748950a6cd60f690
abbrev wi:=0x54150358484780988a80d20f890
abbrev wj:=0x54150348484780978a80d20f190
abbrev wk:=0x4805035845c578680988a8cb38f
abbrev wl:=0x3401c17c44462c78ca3cc24d850
abbrev wm:=0x249239249249249238a18638a2
abbrev wn:=0x20820820820820820820820820
abbrev wo:=9177315
abbrev wp:=6923930
abbrev wq:=5857280
abbrev wr:=5768598
abbrev wt:=5591040
abbrev wu:=5009685
abbrev wv:=4743188
abbrev ww:=1311045
abbrev wx:=99864
abbrev wy:=9733931018
abbrev wz:=9730785482
abbrev xd:=90134
abbrev xe:=7633633735
abbrev xf:=7518056896
abbrev xg:=7518027783
abbrev xh:=70321290
abbrev xi:=6627786757
abbrev xj:=4299477760
abbrev xk:=2152476689
abbrev xl:=2147525136
abbrev xm:=2147495953
abbrev xn:=2147484161
abbrev xo:=14114112
abbrev xp:=13581555
abbrev xq:=13315200
abbrev xr:=116508
abbrev xt:=112347
abbrev xu:=10117158
abbrev xv:=0x4805034c42091ca48c08f050
abbrev xw:=0x20820820
abbrev xx:=0xc10845474c950a6cd64f690
abbrev xy:=0x41041041000000000041001
abbrev xz:=0x249249249238e48e38e38e2
abbrev ya:=95703
abbrev yc:=956534841
abbrev yd:=939527736
abbrev ye:=922975735
abbrev yf:=889409589
abbrev yg:=855850227
abbrev yh:=839065650
abbrev yi:=738380588
abbrev yj:=66754
abbrev yk:=66698
abbrev yl:=66632
abbrev ym:=654313959
abbrev yn:=620759397
abbrev yo:=511303710
abbrev yp:=477103900
abbrev yq:=45771
abbrev yr:=436265748
abbrev yu:=385971671
abbrev yv:=37393
abbrev yw:=238551936
abbrev yx:=170394240
abbrev yy:=150995529
abbrev yz:=117440967
abbrev zd:=117440519
abbrev ze:=0x9249249249248e38e28a1
abbrev zf:=0x820820820820820820820
abbrev zg:=7341824
abbrev zi:=5059795
abbrev zj:=199784
abbrev zk:=170601
abbrev zm:=0x279279e48218629248e4
abbrev zn:=0x269a49259658e38e38e1
abbrev zo:=0x24924924924924924862
abbrev zp:=0x249249249249249238e1
abbrev zq:=0x248e49659228a28a1860
abbrev zr:=0x239a28e59a69a69a69a2
abbrev zu:=(gx,6)
abbrev zv:=(1820,5)
abbrev zw:=(kg,6)
abbrev zx:=(jj,9)
abbrev zy:=(nt,6)
abbrev zz:=(jt,6)
abbrev F1:=(ip,6)
abbrev F2:=(ic,10)
abbrev L0:=(845,5)
abbrev L2:=(iw,5)
abbrev L5:=(ir,9)
abbrev L7:=(jm,10)
abbrev L8:=(gf,10)
abbrev St:=(rr,5)
abbrev aa0:=(ma,5)
abbrev aa1:=(li,9)
abbrev aa2:=(ig,7)
abbrev aa3:=(77843,5)
lemma g7:U.all (fun x=>(Nat.land x c4==x)&&(x != 0)&&(x != c4))=AC:=by decide +kernel
lemma i0:U.Nodup:=by decide +kernel
abbrev Yo:List (ℕ×ℕ):=[]
abbrev Yp:List (ℕ×ℕ):=[]
abbrev Yq:=[(lp,5),(rp,5),(tb,5),(jw,5)]
abbrev Yr:List (ℕ×ℕ):=[]
abbrev Ys:List (ℕ×ℕ):=[]
abbrev Wk:List (ℕ×ℕ):=[]
abbrev Wl:=[zu,(zk,5),(uk,4)]
abbrev Wm:=[aa2]
abbrev Wn:=[(ii,9)]
abbrev Wo:List (ℕ×ℕ):=[]
abbrev Wp:=[zu]
abbrev Wq:=[(ts,7),(xu,5),(9853248,5),(tw,7)]
abbrev Wr:=[aa2,(uk,4),(wo,4),(tv,4),(xq,4),(sf,4),(mu,4),(jd,4),(jk,8)]
abbrev Ws:List (ℕ×ℕ):=[]
abbrev Wt:=[F1]
abbrev Wu:=[(ko,7),(nv,6),(zk,5),(wo,4)]
abbrev Wv:=[L2]
abbrev Ww:=[L2,(oq,5),(tv,4),(wo,4)]
abbrev Wx:=[(wo,4)]
abbrev Wy:=[(s4,7),(iq,7),(178923,7),(uc,8),(yh,5),(s5,5),(yc,6),(yg,7),(ud,4),(822287473,5)]
abbrev Wz:=[(ii,9),(uy,8),(ov,10),(pd,7),(pe,7),(pc,9),(ut,9),(rx,10)]
abbrev Xa:List (ℕ×ℕ):=[]
abbrev Xb:=[(yd,6)]
abbrev Xc:=[(lh,8),(ox,8),(ow,8),(yd,6)]
abbrev Xd:=[(ry,10)]
abbrev Xe:=[(ii,10)]
abbrev Xf:List (ℕ×ℕ):=[]
abbrev Xg:=[(su,6),(pt,6),(yq,6)]
abbrev Xh:=[zz,F1,(vs,5),aa0]
abbrev Xi:List (ℕ×ℕ):=[]
abbrev Xj:=[(it,8),(kd,8),zz,(pt,6),(su,6),(yq,6),zu,F1,aa3,(vs,5)]
abbrev Xk:=[L8]
abbrev Xl:=[(gv,11)]
abbrev Xm:=[(px,10),(lh,7),(s4,7),(iq,7),(pe,7),(ov,10),(ii,9),(pc,9),(55616683251,9)]
abbrev Xn:=[aa0]
abbrev Xo:List (ℕ×ℕ):=[]
abbrev Xp:=[(ip,7),zz,aa0,(wx,5)]
abbrev Xq:=[St,(jw,5)]
abbrev Xr:=[(kd,9),(gx,7),(lp,5),(rp,5),(tb,5),St,(jw,5),aa0]
abbrev Xs:=[(gx,7)]
abbrev Xt:=[(rx,10),L8,(px,10),(ii,9),(kd,9),(iq,8),(pd,7),(lh,7)]
abbrev Jz:=[(sf,4),(mu,4),(xq,4),(tv,4)]
abbrev Ka:List (ℕ×ℕ):=[]
abbrev Kb:List (ℕ×ℕ):=[]
abbrev Kc:=[aa2,(mx,7),zz,zu]
abbrev Kd:=[(gf,9),(mx,7),(uz,7),(iq,7),zz,F1,(zk,5),(pf,5)]
abbrev Ke:=[(rx,10),(yg,7),(px,10),(uz,7),(pd,7),(pe,7),(lh,7),(s4,7),(iq,7),(jd,4),(uk,4),(ud,4),(s5,5),(yh,5),(939753528,5),(178923,7),(vf,7),(sd,7),(ox,7),(ow,7),(62159822400,7),(62159818809,7),(55616683200,7),(uv,5),(uu,5),(mt,4),(vl,4),(vh,4),(174762,4),(52613550129,4),(53435633664,4),(vg,5),(vm,5),(uc,8),(gv,10)]
abbrev Kf:=[(oq,6)]
abbrev Kg:List (ℕ×ℕ):=[]
abbrev Kh:=[L2]
abbrev Ki:=[(md,6),zw,(nx,6),(ya,6),(tq,7),(wr,6),zy,(ts,7),L2]
abbrev Kj:=[(md,6),(xu,5)]
abbrev Kk:=[zx,(14114165,8),(nl,8),(tw,7),(14159286,7),(xo,7),(io,7),L2,(jd,4),(uk,4),(oq,5),(ya,6),(xu,5)]
abbrev Kl:=[(vj,8),(xo,7),(vk,7),(ms,7),(9853248,5),(tv,4),(xq,4),(sf,4),(mu,4),(14380416,7)]
abbrev Km:=[(gx,7),L0,(uo,5),zv]
abbrev Kn:List (ℕ×ℕ):=[]
abbrev Ko:=[(gx,7),(lg,8),(469762076,5),(402751512,5),(402654744,5),(uj,5),(ul,5),(yy,5),(uo,5),St,zv,L0,(352322901,5)]
abbrev Kp:=[(iq,8),(jh,10),(jy,7),(lr,7),(lq,7)]
abbrev Kq:=[(lq,9)]
abbrev Kr:=[(lr,9)]
abbrev Ks:=[(s3,5)]
abbrev Kt:=[(jy,7),(yi,6),(zk,5),(s3,5)]
abbrev Ku:=[(rb,9),(lq,7),(lr,7),(jy,7),(iq,7),(ra,7),(s3,5),(s5,5),(yn,5),(yc,6),(yf,6),(uk,4),(ud,4)]
abbrev Kv:=[aa2,(14114165,8),(tw,7),(14159286,7),(oz,9),(tu,10),(oy,10),(ky,11),(xo,7),(uk,4),(jd,4),(vk,7),(mu,4)]
abbrev Kw:=[(iw,6)]
abbrev Kx:=[(gj,12),(la,9),(rv,12),(jr,9),(58888028214,9),(gv,10),(58888031616,8)]
abbrev Ky:=[(oq,6),(vn,6)]
abbrev Kz:=[(41886154791,9),(io,9),(ms,8),(jk,9),(vn,6),(oq,6)]
abbrev La:=[(mr,12)]
abbrev Lb:List (ℕ×ℕ):=[]
abbrev Lc:=[(mq,8),(ra,8),(49073544000,9),(pb,6),(s7,6),(mt,5)]
abbrev Ld:=[(sw,9),(ii,10),(mo,11),(50164064302,9),(pa,9),(sy,9),(s6,9)]
abbrev Le:=[(rv,12),(gj,12),(gm,11),(lr,9),(jr,9),(ux,12),(jy,9),(gv,10)]
abbrev Lf:=[(gm,12)]
abbrev Lg:=[(tw,7)]
abbrev Lh:=[(ui,7),(ug,7),(me,7),(re,6),(uh,6),(ue,6),F1,(503441280,7),(369190272,6),(s9,6)]
abbrev Li:=[(od,9),(uc,8),(sy,8),(lr,7),(lq,7),(s2,7),(py,7),(me,7)]
abbrev Lj:=[(vb,9),(mq,8),(py,8),(pf,6)]
abbrev Lk:=[(uq,11)]
abbrev Ll:=[(ng,6),(tg,5),(ul,5)]
abbrev Lm:=[(rp,5)]
abbrev Ln:=[(nf,8),(re,6),(ij,6),(ol,5),(rp,5),(tb,5),(yy,5),(tg,5),(ul,5),(zd,5),(uj,5),(km,5),L0]
abbrev Lo:=[(xd,5),(tp,5),(wq,5)]
abbrev Lp:=[(vv,9)]
abbrev Lq:=[(15267267456,6),(ng,6),(wc,6),(nh,6),(tc,6),(td,6),(re,6),(oh,6),(yz,6)]
abbrev Lr:=[(sh,10),(od,9),(vp,9),(32715696000,9),(ui,7),(ug,7),(me,7),zz,(uh,6),(ue,6)]
abbrev Ls:=[(sg,11)]
abbrev Lt:=[(la,9)]
abbrev Lu:=dh
abbrev Lv:=[(vv,9),(jy,7),(s2,7),(jr,7),(la,7),(vi,7),(vd,7)]
abbrev Lw:=[(jr,9)]
abbrev Lx:=dh
abbrev Ly:=[(jy,9)]
abbrev Lz:=dh
abbrev Ma:=[(jr,7),(vc,7),(vd,7),(ve,7),(vi,7),(la,7),(s2,7),(jy,7),(ym,7),(704645802,4),(vl,4),(yn,5),(s5,5),(738200364,5),(vm,5),(vg,5),(41439725952,5),(47982840576,5),(44711283264,4),(45801799722,4),(44711280681,4),(587204835,4),(40349204517,5),(41439723558,5),(pd,7),(s4,7),(sd,7)]
abbrev Mb:=dh
abbrev Mc:=[(ru,11)]
abbrev Md:=[(178923,7),(gm,11),(gj,12),(ra,7),(gv,10),(lq,7),(vf,7),(pe,7),(mo,10),(59978776000,10),(mr,11),(66521911296,8),(s6,8),(vc,7),(s2,7),(tk,10),(67612434494,10),(ye,10),(66521911357,10),(jb,12),(ft,11),(rb,9),(42530402343,9),(sw,7),F1,(mu,4),zz,(mt,4),L2,(yf,6),(26843648025,5),(s3,5),(pa,8),(vh,4),(rv,12),(ux,12),(ru,11),(vb,9),(me,7),(sd,7),(py,7),(mq,7),(ve,7),(ym,7),(ya,6),(31138631709,6),(872628276,5),(s7,5),(pb,5),(637692288,5),(469878528,5),(jd,4),(174762,4)]
abbrev Me:=[(tr,6),(og,6),(yx,5)]
abbrev Mf:List (ℕ×ℕ):=[]
abbrev Mg:List (ℕ×ℕ):=[]
abbrev Mh:=[(32220119070,9),(32220120960,9),(27917289114,8),(pk,7)]
abbrev Mi:=[(gk,11)]
abbrev Mj:List (ℕ×ℕ):=[]
abbrev Mk:=[(oh,8),(re,6)]
abbrev Ml:=[(xe,10)]
abbrev Mm:=[(vx,10)]
abbrev Mn:=[(pp,5),(ln,5),(kz,5),(tj,5),(ly,7)]
abbrev Mo:=[(nd,9),(sq,9),(jo,7),(tj,5),(ln,5),(kz,5),(km,5),(ij,8),(tc,6),(we,7),(lz,8)]
abbrev Mp:=[(kl,6),(nx,6),(tr,6),(nv,6)]
abbrev Mq:=[(sx,8),(ip,7),(wr,6),(tr,6),(mb,6),(ns,6),(6922266,6),(md,6),zv,aa0,(wx,5)]
abbrev Mr:=[(og,7)]
abbrev Ms:=[(vy,8),(og,7),(sp,7),(ng,6),(nh,6),(td,6),(ol,5),(tg,5),(zd,5),(uj,5),(km,5),(1835015,5),(ro,5),(6444023814,5)]
abbrev Mt:=[(nj,7),(nv,7),(ij,6)]
abbrev Mu:=[(ss,9)]
abbrev Mv:=[(ks,9)]
abbrev Mw:List (ℕ×ℕ):=[]
abbrev Mx:=[(lj,8),(jo,7),(nx,6),(nv,6),(nj,6),(pp,5),(wf,5),(kz,5),(845,4)]
abbrev My:=[(nd,8),(lj,8),(sp,7),(nx,6),(nv,6),(tr,6),(kl,6),(nj,6),(xg,6),(oj,6),(845,4),(jo,6)]
abbrev Mz:=[(pm,10),(gu,10),(fr,10),(gk,10),(lz,8),(13089374208,5),(13086229248,5),(10905191040,5),(ol,5),(tj,5),(ln,5),(kz,5),(km,5),(ro,5),(ng,6),(jo,6),(tc,6),(oj,6),(we,7)]
abbrev Na:=[(kl,7),(ww,5),L0,(221512512,7)]
abbrev Nb:=[aa1,(kg,7),(nx,7)]
abbrev Nc:=[(sn,7)]
abbrev Nd:=[(pl,8),(kg,7),(sn,7),(24702185472,8)]
abbrev Nf:=[(oj,6)]
abbrev Ng:=[(jj,10),aa1,(ix,10),(jc,10),(ks,9),(mz,9),(pl,8),(kg,7),(sn,7),(xf,8)]
abbrev Nh:=[L5,aa1,(sx,8),(rj,7),(ou,7),(ns,6),(zg,5)]
abbrev Ni:=[(il,11)]
abbrev Nj:=[(ww,5),L0]
abbrev Nk:=[F1]
abbrev Nl:=[zx,(6656000,5),(wq,5),(wt,5),(5324820,5),(4792338,5),(uo,5),(xd,5),(rj,6),(mb,8),(xt,9),aa0,(me,8)]
abbrev Nm:List (ℕ×ℕ):=[]
abbrev Nn:=[(15036056448,7),(27924104832,7),zy,(mw,6)]
abbrev No:=[(6555200,4),(li,8),(me,8),(zg,5),(s8,5),zv,(rj,6),zy,zw,(ou,8),(ri,10)]
abbrev Np:List (ℕ×ℕ):=[]
abbrev Nq:=[(ns,8),(s9,8),(yw,7)]
abbrev Nr:=[(il,11)]
abbrev Ns:=[(kl,7),(ou,7),zw,zu,(ww,5),L0,zv,(s8,5)]
abbrev Nt:=[L5,F2,(ri,10),(mb,7),(sx,8),(me,8),zx,(7454720,5),(zg,5),(tp,5),(5324820,5),(s8,5),(4792338,5),(uo,5),(xd,5),zv,(rl,6),zy,zw,zu]
abbrev Nu:=[(rl,8),(mw,7),(jo,7),(30072225792,7)]
abbrev Nv:=[(vq,11)]
abbrev Nw:=[L5,(tn,8),aa3,St,(6656000,5),(wt,5)]
abbrev Nx:=[(ou,7),(ns,7),(li,8),(s8,5),(2663040,5),(2622090,5),(1597824,5),zv,(tr,6),F1]
abbrev Ny:=[(yx,5)]
abbrev Nz:=[zu]
abbrev Oa:=[(tm,10),(il,10),F2,(tp,5),St,(ko,9),(xt,8),(7190208,8)]
abbrev Ob:=[(lg,8),(gx,7),(tq,7),(kl,6),(mb,6),St,zv,(jw,5),(wx,5),L0]
abbrev Oc:=[(iu,9),(jo,7),(nh,6),(wc,6),(ly,6),(pp,5),(ln,5),(kz,5)]
abbrev Od:=[(lv,10)]
abbrev Oe:=[(lv,10)]
abbrev Of:=[(yq,6)]
abbrev Og:=[(nh,6),(ly,6),(pp,5),(wf,5),(ln,5),(kz,5),(km,5),(255590415,8)]
abbrev Oh:=[(jf,10),(lc,10)]
abbrev Oi:=[(lc,10)]
abbrev Oj:=[(32715571230,9)]
abbrev Ok:=[(jf,10)]
abbrev Ol:=[L5]
abbrev Om:=[(jf,10)]
abbrev On:=[(sp,7),(ng,6),(nh,6),(td,6)]
abbrev Oo:=[(jf,9),(yo,9),(og,6),(uh,6),zz,(sj,8),(lc,9),(vp,9)]
abbrev Op:=[zz,F1,(10737459840,5),L2,(20401172499,7),(27917287450,5)]
abbrev Oq:=[L8]
abbrev Os:=[(ss,9),(sh,10),L7,(mi,10),(rd,10),(ph,8),(fz,11),F2,(oe,10),(gv,11)]
abbrev Ot:=[(jj,10),(sx,8),(lj,8),(rj,7),(kl,6),(mb,6),(6922266,6),zu]
abbrev Ou:=[(tm,10)]
abbrev Ov:=di
abbrev Ow:=di
abbrev Ox:=dj
abbrev Oy:=[aa1]
abbrev Oz:=dj
abbrev Pa:=dk
abbrev Pb:=[(iu,9),(lj,8),(yw,7),(nx,6),(nv,6),(re,6),(yz,6)]
abbrev Pc:=dj
abbrev Pd:=[(tq,7),(3461965,7),(lg,7),zw,(kl,6),(mb,6),(rl,6),zu,(6656025,5),(xr,5),(845,4)]
abbrev Pe:=[(wp,8),(lj,8),(ic,9),zx,L2,(mb,6),zw,zu,(sx,8)]
abbrev Pf:=[(vr,9),(js,11),(mz,9),(16357786560,9),(25082032151,10),(rd,10)]
abbrev Pg:=[(ft,11),(ru,11),(fz,11),(gv,11),(fx,11),(js,11),(gk,10),L7,(ix,10),(gu,10)]
abbrev Ph:=[(lp,5)]
abbrev Pi:=[(tf,8),(ts,7),(lp,5),(1331520,5)]
abbrev Pj:List (ℕ×ℕ):=[]
abbrev Pk:=[(pt,6)]
abbrev Pl:=[(tf,8),(wd,8),(ni,8),(pt,6)]
abbrev Pm:=[(te,10),(it,9),(vw,10),(po,9),(sr,8),(ko,8)]
abbrev Pn:=[(gn,12)]
abbrev Po:=[(lw,12)]
abbrev Pp:=[(gg,12)]
abbrev Pq:=[(so,12)]
abbrev Pr:=[zx,(ks,8),(ig,8),zw,(oj,6),(ww,5),(1331520,5)]
abbrev Ps:=[(ij,8)]
abbrev Pt:=[(it,9)]
abbrev Pu:=[(ij,8)]
abbrev Pv:=[(it,9)]
abbrev Pw:=[aa2,(mx,7),zu,(lp,5)]
abbrev Px:=[(js,12),(fx,11),(gg,11),L8,(fr,10),F2,(oe,10),(it,9),(ij,8),(ks,8)]
abbrev Py:=[(iu,10)]
abbrev Pz:=[(6555200,4),(rl,6),(nv,6),zu,(wp,8),(ko,7),(tn,7),(6656025,5)]
abbrev Qa:=[(lg,7),(ue,6),zu,St]
abbrev Qb:=[(fx,11),L8,(fr,10),(gk,10),F2,(gu,10),(iu,9),(221565773,10),(pm,10),(yu,9),(si,9),(pg,9),zx,(jh,9),(ix,9)]
abbrev Qc:=[(fx,12)]
abbrev Qd:=[(fx,12)]
abbrev Qe:=[(ir,10)]
abbrev Qf:=[zw,zy,(wq,5),(wt,5)]
abbrev Qg:=[(lu,9),(jc,9),(sr,8),(po,8),zw,zy,(su,6),(rj,6),(rl,6)]
abbrev Qh:=[(ix,9),(jc,9),zx,aa2,(tq,7),zy,aa3,(xd,5),aa0]
abbrev Qi:=[(ix,10),zx,(jc,9),(ig,8),(nx,6),(wr,6),zy,(oj,6)]
abbrev Qj:=[aa1]
abbrev Qk:=[(te,10)]
abbrev Ql:=[(ix,9),zx,(wq,5),(wt,5),(xd,5),aa3,(jc,9),(ts,7)]
abbrev Qm:=[L8,(tm,10),L5,(vo,11),(gg,11),F2,(lu,9),(tn,8),(wd,8),(sr,8),(it,8),(kd,8),(ko,8),(ni,8),(ix,9),(3728270,8),(15036112910,8)]
abbrev Qn:=[L5,(yp,9)]
abbrev Qo:=[(mi,10),(il,10)]
abbrev Qp:=[(503318430,9),aa1]
abbrev Qq:=[(od,9),(yo,9),(sx,8),(wp,8),(ml,8),(511305600,9),(ui,7),(ug,7),(wr,6),zy]
abbrev Qr:=[(sh,10),L7]
abbrev Qs:=[L7,L5]
abbrev Qt:=[(il,10),L7]
abbrev Qu:=[aa1,(mz,9)]
abbrev Qv:=[(jf,10),(il,10)]
abbrev Qw:=[L5]
abbrev Qx:=[L7]
abbrev Qy:=[(yp,9),(lv,10)]
abbrev Qz:=[(rd,10),(31625172829,11)]
abbrev Ra:=[(lv,10),(vr,9)]
abbrev Rb:=[F2,(pn,10)]
abbrev Rc:=[(pg,9),(lz,8),(ph,8),(sj,8),(ly,7),(ic,9),(mx,7),(pk,7),(mw,6)]
abbrev Rd:=[(lz,9)]
abbrev Re:=dk
abbrev Rf:=dk
abbrev Rg:=[(iu,9)]
abbrev Rh:=[(ic,9),(si,9),(pg,9),(ph,8),(sj,8),(vz,8),(tq,7),(mx,7),(pk,7),(3461965,7)]
abbrev Ri:=[(iq,7),(lg,7)]
abbrev Rj:=[(ph,8),(nd,8),(ml,8),(wp,8),(ic,9),(gu,9),zx,(yu,9),(si,9),(gf,9),(iz,11),(mv,11),(gw,11),(js,11),(fz,11),(sg,11),(fr,10),(fy,12),zw,aa2,(ko,7),(gk,10),(xg,6),(ts,7),(26850203200,7),(ms,7),(11998593035,6),(253821,8),(pg,9),(ye,10),(vj,8),(la,7),(ut,9),(vz,8),(gv,10)]
lemma b4:(((((((((((V (X 0x437867c934f) lp jw dl dl)&&(V (X 0x418a7cd790) rp ma dl dl))&&((V (X 0xc100484778a24d190) tb ma dl dl)&&(V (X 0x7c07818438c51c634c) ii ii ds dl)))&&((V (X 0x3001813044462c714a3cc24d0d0) zk iw U U)&&(V (X 0x30040144528710d) uk jd U U)))&&((V (X ta) ig iq U U)&&(V (X 0x7c08418838c58468871098cb64c6cd70f7516d271341575789e11f2a1) ov se ds dl)))&&(((((V (X 0x8467877c98ca6cc60d64f7500de01f061162) pd jn dn dr)&&(V (X 0x2ca4508e2) pe jn dn dr))&&((V (X 0x7c07818438c51c664c60d6cf751) pc ii ds dl)&&(V (X 0x48c4cd5d1) wo jd U U)))&&((V (X 0x30040144528748c58d5d1) tv jd U U)&&(V (X 0x3404014451c62874cc58d5d1) xq jd U U)))&&((V (X 0x7c07818c51c64cc48d5d1) sf jd U U)&&(V (X 0x7c07818c51c634c) mu jd U U))))&&(((((V (X 0x803825032040463484c91ca38c48f050) ts lg U U)&&(V (X 0x51038c5ca4461c54c4080340) xu iw U U))&&((V (X 0x3001814844462c75ca38c20d510) 9853248 iw U U)&&(V (X 0x4805034c45c52091ca48c08f0505d1) tw iq U U)))&&((V (X 0x3004013424457868877c88cb48c58d4ce5d1113414) jk nl U U)&&(V (X 0xc178684788a8cb3cd6126d371675725f) ut oz U U)))&&((V (X 0x1c62ca64c60d6cf75005e01f0e1162) s4 jn dn dr)&&(V (X 0x1c62ca34c45005e01f0e1162) 178923 jn dn dr))))&&(((((V (X 0xc13c25432445473484c954a00d30e48f190) ko me U U)&&(V (X 0x1c118324400918a4cd48f550) nv ip U U))&&((V (X 0x2401c12832c52861096cc64d70f751712653415757) uc 11451115 U U)&&(V (X 0x64034474614744a70c) yh iw U U)))&&((V (X 0x6001816047462c714a6cc24d0d0) s5 iw U U)&&(V (X 0x61258c70c44a7461c53443c40c14c06c0) yc zi dn dp)))&&((V (X 0x58c44a5c61c53444c0) oq iw U U)&&(V (X 0x6403441c574644a70c612653716757) yg xp dn dp))))&&((((((((V (X 0x30040144528760c70d751) ud jd U U)&&(V (X 0x6164cc4471855c5745285401480700100) 822287473 13372659 dn dp))&&((V (X 0xc17868477c988a8cb3cd6d9) rx px dn dn)&&(ee.all (fun a=>ds.contains a))))&&((ee.all (fun a=>dn.contains a))&&(V (X 0x6c00c12447461472ca70c24d2d0) yd iw ec dx)))&&((V (X 0xc18477c988a8cb6d9) ox lh ec ec)&&(V (X 0x2811c32442c58877c984a8cb71971b) ow lh ec ec)))&&(((((V (X 0x75170f6cd64c8c52c58837831c38412811817c0240100) ii ry du ec)&&(V (X 0x7c07818431c634c) su yq dm dm))&&((V (X 0xc17868477c93cd) pt yq dm dm)&&(V (X 0xc18477c988a3cd) jt ip U U)))&&((V (X 0x4013c488784a3cd0d0) vs ma dm dl)&&(V (X 0x401344287) ma ma dm dl)))&&((V (X 0x340302403046348109) 77843 845 dm dl)&&(dm.all (fun a=>a==gp||du.contains a)))))&&((((([gp].all (fun r=>(gp::[]).contains r))&&(du.all (fun a=>dm.contains a)))&&((V (X 0x460c710914a64c6cd70f7500de11f1612e2) lh jn dn dr)&&(V (X 0x2401c12832c52861096cc64d70f75171265341575785e8a1) ov se dp dl)))&&((V (X 0x2401811c32c58467877c98cb3cc3cd) ii ii dp dl)&&(V (X 0x2401811c32c58467877c98cb6cc60d64f751) pc ii dp dl)))&&((V (X 0x757716653612) 55616683251 oz U U)&&(ed.all (fun a=>dn.contains a)))))&&(((((ed.all (fun a=>dp.contains a))&&(V (X 0x1001024063083c9) rr 845 dl dl))&&((eh.all (fun a=>dn.contains a))&&(eh.all (fun a=>dl.contains a))))&&((V (X 0x437867c988a8cb34f) uz iq U U)&&(V (X 0x6c00c13c474614744a70c3cd) 939753528 iw U U)))&&((V (X 0x8467877c98ca3cc3cd4500de01f061162) vf jn dn dr)&&(V (X 0x2ca60c64d6cf7508e2) sd jn dn dr)))))&&((((((((V (X 0xc604710914a6cc64d70f75085e8a18e2) ox jn dn dr)&&(V (X 0x2862ca70c64d6cf75089e8e2) ow jn dn dr))&&((V (X 0x4467472ca8cb60d4507913d26d325685771f8e2) 62159822400 sc dn dp)&&(V (X 0x6c00c13c484574684744a8cb70c3cd8916126d3716797) 62159818809 xp dn dp)))&&((V (X 0x4467478ca60d7906126537d675771f) 55616683200 sc dn dp)&&(V (X 0x2401812c58467878cb3cc3cd) mt jd U U)))&&((V (X 0x7c07818c51c664c60d751) vl jd U U)&&(V (X 0x3cc34c2c58c51c31818417c0) vh jd U U)))&&(((((V (X 0x2401c12c50c63cc) 174762 jd U U)&&(V (X 0x3004014457868878cb10d) 52613550129 jd U U))&&((V (X 0x3004014457868878cb60c70d751) 53435633664 jd U U)&&(V (X 0x6401c17c47462c78ca6cc24d850) vg iw U U)))&&((V (X 0x6007816047468c714a64c7cd790) vm iw U U)&&(V (X 0x3c024484540688b791) mx iq U U)))&&((V (X wl) pf iw U U)&&(dn.all (fun a=>a==63||eh.contains a)))))&&((((([63,4032,fj,fd,ey].all (fun r=>(63::[4032,fj,fd,ey]).contains r))&&(dn.all (fun a=>a==4032||ed.contains a)))&&(([4032,fj,fd,ey].all (fun r=>(4032::[fj,fd,ey]).contains r))&&(dn.all (fun a=>a==fj||du.contains a))))&&(([fj,fd,ey].all (fun r=>(fj::[fd,ey]).contains r))&&(dn.all (fun a=>a==fd||ec.contains a))))&&(([fd,ey].all (fun r=>(fd::[ey]).contains r))&&(dn.all (fun a=>a==ey||ee.contains a)))))&&((((([ey].all (fun r=>(ey::[]).contains r))&&(V (X 0x58c44a5c61c53444c0) oq iw dz dx))&&((V (X 0x200464d60e6907517d37948168d7) la io ee dz)&&(V (X 0x30040138244528710d593) 14114165 nl U U)))&&((V (X 0x5805034c45c52862091ca4cc08f0505d1) 14159286 iq U U)&&(V (X 0x48050358420938f) kg gx U U)))&&((V (X xv) nx gx U U)&&(V (X 0x38050320440658948f) tq lg U U)))))&&((((((((V (X 0x5805034c42862091ca4cc08f050) wr gx U U)&&(V (X 0x4c05035841c620934c38f) nt gx U U))&&((V (X 0x4805035845c520938f) xo iq U U)&&(V (X 0x7c07818028c51c634c4d2) vj nl U U)))&&((V (X 0x4c05034845c51c62091ca7cc80f7908d1) vk iq U U)&&(V (X wk) ms iq U U)))&&((V (X 0x4c05035845c51c620934c38f) 14380416 iq U U)&&(V (X 0x3c9388406100) uo 845 dl dl)))&&(((((V (X 0x100286) 1820 845 dl dl)&&(V (X 0x6c9708686100080) 469762076 845 dl dl))&&((V (X 0x70c6c93c9406100) 402751512 jw dl dl)&&(V (X 0x10028670c6cf) 402654744 jw dl dl)))&&((V (X 0x806866086c9) uj 845 dl dl)&&(V (X 0x806866c920c6cf) ul jw dl dl)))&&((V (X 0x60c6cf) yy jw dl dl)&&(V (X 0x70f609286406683200100380) 352322901 xr U U))))&&(((((V (X 0x1812022442c500d20e0d02d16136946d6757) jy io U U)&&(V (X 0x6816c270474520d24e2902d16d30d4716757) lr io U U))&&((V (X 0x6816c270474538d3ce6d30d4716757) lq io U U)&&(V (X 0x6006c26837047452483ce) gm gm ea dl)))&&((ec.all (fun a=>ea.contains a))&&(V (X 0x6817026c474570d6ce0d07516d30d43d6757) lq io du dz)))&&((V (X 0x6817026c474570d6ce0d07512132942562d7) lr io ed dz)&&(V (X 0x38068108444674714a3cc6cd0d0) s3 iw U U))))&&(((((V (X 0x60068370474520938f) ra iq U U)&&(V (X 0x1816041462c774a08c20d690) yn iw U U))&&((V (X 0x8068138414674744a38c70d092613396) yf zi dn dp)&&([63,4032,fj,fd].all (fun r=>(63::[4032,fj,fd]).contains r))))&&(([4032,fj,fd].all (fun r=>(4032::[fj,fd]).contains r))&&([fj,fd].all (fun r=>(fj::[fd]).contains r))))&&(([fd].all (fun r=>(fd::[]).contains r))&&(V (X 0x4804c25035845c57867c880988a8cb34e34f49805a4db59c5dd) ky gm dn dn)))))=AC:=by decide +kernel
lemma b5:(((((((((((V (X 0xc178684780888a8cb3cd6126d369471675725f) rv kc dn dn)&&(V (X 0x1c12422042c564d6ce6907517d38548168d7) jr io ee dz))&&((V (X 0x10264d70e6907517d38948168d7) 58888028214 io ee dz)&&(V (X 0x8006812048c67472ca7cc64d75089e71f2e2) 58888031616 ig ee dx)))&&((V (X 0x7818027c48c500d80e7908d1493496) 41886154791 io dz dz)&&(V (X wk) ms iq dt dl)))&&((V (X 0x7cd4cc8c75c6285401781100480) vn iw dz dx)&&(dz.all (fun a=>dt.contains a))))&&(((((V (X pu) mr ky ec dz)&&(V (X 0x10264d70e690751653694716757) sw io du dz))&&((V (X 0x3806818044467478ca3cc6cd85085e71f) mq ig du dx)&&(V (X 0x7dc60d88a2ca747406786446204681380) ra ig du dx)))&&((V (X 0x81f89e85e48f4ce44b5cb3095893484067456046816c0) 49073544000 jk du dz)&&(V (X wg) pb iw du dx)))&&((V (X 0x69074a3482c7604441181380300) s7 iw du dx)&&(V (X 0x3498c72c77858414411813c0300) mt jd du dx))))&&(((((V (X 0x6406816c47457cc80d8508d18123933d68d769e09f0e2763) 50164064302 jk du dz)&&(V (X 0x8a181f58f4ce4455c57456c4403342681300480600) pa jk du dz))&&((V (X 0x6c068164474524c20d1d02d13d23932162d70de09f6a2763) sy jk du dz)&&(V (X 0x4ce8cb7c88877864455c5745644342582401681300480600) s6 jk du dz)))&&((V (X 0x6816426c474580d7ce8508d12131d42562d7) jr io ed dz)&&(V (X pu) ux kc dn dn)))&&((V (X 0x6816026c474560d00e0d07512131942562d7) jy io ed dz)&&(V (X 0x6006816c270474538d3ce6126d30d471675719e21f2602a22e3) gm ky eh dz))))&&(((((V (X 0x78684780888a8cb3cd6126d369471675725f) mo oy dn dn)&&(V (X pu) 59978776000 oy dn dn))&&((V (X 0x6006426837047457867c880988a8cb34e34f05a65b) mr gm dn dn)&&(V (X 0x3004013823c444578688780884a8cb6127136946d6757) 66521911296 14421495 dn dn)))&&((V (X 0x612653694757) s6 nl U U)&&(V (X 0x6406836c474504608968a74b7cc80f8508d1) vc iq U U)))&&((V (X 0x6c068364474568608904a74b08c20f1d0751) s2 iq U U)&&(V (X 0x2003826833841c634864904a64c3ce6cf690) ui lg U U))))&&((((((((V (X 0x2817024036483496ce) ug me U U)&&(V (X 0x6c068364468608904a08c20f1d0) re gx U U))&&((V (X 0x653694716) uh md U U)&&(V (X 0x6816c270438d3ce6d30d4716) ue md U U)))&&((V (X 0x6406c26837041c624834c3ce) 503441280 lg U U)&&(V (X 0x6406837041c620934c38f) 369190272 gx U U)))&&((V (X 0x6816c270420d24e2906d30d4716) s9 md U U)&&(V (X 0x2401c12022c50c63cc6d2653694757) sy nl U U)))&&(((((V (X 0x6406837047451c620934c38f) py iq U U)&&(V (X 0xc18478087c988a8cb3cd6d9) 67612434494 tk U U))&&((V (X pu) ye tu U U)&&(V (X 0xc178684780888a8cb3cd6126d3694716757) 66521911357 tu U U)))&&((V (X 0x7c08028438c51c634c658) vb rb dn dn)&&(V (X 0x3806812044467472ca34c64d75075e71f2e2) py ig du dx)))&&((V (X wl) pf iw du dx)&&(du.all (fun a=>dn.contains a)))))&&(((((V (X 0x6406836c404608968a7cc80f850) ng gx U U)&&(V (X 0x8004368664980c7cf) tg jw dl dl))&&((V (X 0x437868087c9) ol 845 dl dl)&&(V (X 0x80043686608649) zd 845 dl dl)))&&((V (X 0x437867c960c64f) km jw dl dl)&&(V (X 0x2408416c2787608819) fr fr dv dl)))&&((V (X 0x340382403046388109) xd 845 dm dl)&&(V (X 0x3c03424035464c8589) tp 845 dm dl))))&&(((((V (X 0x3803424035064c8589) wq 845 dm dl)&&(V (X 0x7817c284380460d64e6cf6900137948557d6) vv ir ea dm))&&((V (X sv) fr fr dy ea)&&(V (X 0x7c01c16421c37867876087c981881981b85e) fr fr dw dl)))&&((V (X sv) fr fr dq dl)&&(V (X 0x7c07818028431c6658) fr fr ds dl)))&&((V (X 0x2401812021c38467878087c96d86d9) fr fr dp dl)&&(V (X 0x1c12022447cd80e8506536946d6) 15267267456 md U U)))))&&((((((((V (X 0x6c068360484680978a80c20f850) wc gx U U)&&(V (X 0x6006836c478680984a60c08f690) nh gx U U))&&((V (X 0x6406836041c62091ca7cc80f790) tc gx U U)&&(V (X 0x7817c280460d64e6900137947d6) td md U U)))&&((V (X 0x18120224400d20e0d06136946d6) oh md U U)&&(V (X 0x6006836442091ca60c08f050) yz gx U U)))&&((U.all (fun a=>a==63||dl.contains a))&&([63,4032,ey,fo,fg,ez,fb].all (fun r=>(63::[4032,ey,fo,fg,ez,fb]).contains r))))&&(((((U.all (fun a=>a==4032||dp.contains a))&&([4032,ey,fo,fg,ez,fb].all (fun r=>(4032::[ey,fo,fg,ez,fb]).contains r)))&&((U.all (fun a=>a==ey||ds.contains a))&&([ey,fo,fg,ez,fb].all (fun r=>(ey::[fo,fg,ez,fb]).contains r))))&&((U.all (fun a=>a==fo||dq.contains a))&&([fo,fg,ez,fb].all (fun r=>(fo::[fg,ez,fb]).contains r))))&&((U.all (fun a=>a==fg||dw.contains a))&&([fg,ez,fb].all (fun r=>(fg::[ez,fb]).contains r)))))&&(((((U.all (fun a=>a==ez||dy.contains a))&&([ez,fb].all (fun r=>(ez::[fb]).contains r)))&&((U.all (fun a=>a==fb||dv.contains a))&&([fb].all (fun r=>(fb::[]).contains r))))&&((V (X 0x7c08418028838468878081096586d971b89e11f2a1) sh fr U U)&&(V (X 0xc18478087c988a3cd6d9) vp od U U)))&&((V (X 0x3401c16427c440628770888a3cc24d6ce8506d2713694816) 32715696000 jj U U)&&(ds.all (fun a=>a==gp||ee.contains a)))))&&(((((V (X 0x1c12022442c57cd80e8508d16536946d6757) jr io U U)&&(V (X 0x7817c28048c560d64e6907510137947d68d7) la io U U))&&((V (X 0x6406836047451c62091ca7cc80f7908d1) vi iq U U)&&(V (X 0x6c068360474584680978a8cb80c20f8508d1) vd iq U U)))&&((dp.all (fun a=>a==gp||ed.contains a))&&([fd,ey,gp].all (fun r=>(gp::[fd,ey]).contains r))))&&((V (X 0x1812422042c560d6ce6907510130d42562d7) jy io eh dz)&&(dl.all (fun a=>a==gp||eh.contains a))))))&&(((((((([4032,fd,ey,gp].all (fun r=>(gp::[4032,fd,ey]).contains r))&&(V (X 0x6006836c474578680984a8cb60c08f690751) ve iq U U))&&((V (X 0x6006836447452091ca60c08f050751) ym iq U U)&&(V (X 0x75164d6cc2c51831c1240) 704645802 jd U U)))&&((V (X 0x2006810842c674714a24c6cd0d0) 738200364 iw U U)&&(V (X 0x7c01c16448c62c774a80c20d690) 41439725952 iw U U)))&&((V (X 0x2006818042c67478ca24c6cd850) 47982840576 iw U U)&&(V (X 0x75160d6cc7878c52c5841181240) 44711283264 jd U U)))&&(((((V (X 0x7516cd64c2c58c51c31818417c0) 45801799722 jd U U)&&(V (X 0x7516cd60c8cb8477860c1) 44711280681 jd U U))&&((V (X 0x75164d60c) 587204835 jd U U)&&(V (X 0x7816041468c774a08c80d690) 40349204517 iw U U)))&&((V (X 0x69080c74a8c61c56443427c0) 41439723558 iw U U)&&(U.all (fun a=>a==gp||dn.contains a))))&&(([63,4032,fd,ey,gp].all (fun r=>(gp::[63,4032,fd,ey]).contains r))&&([63,4032,fd,ey].all (fun r=>(63::[4032,fd,ey]).contains r)))))&&((((([4032,fd,ey].all (fun r=>(4032::[fd,ey]).contains r))&&(U.all (fun a=>a==fd||ea.contains a)))&&((V (X 0x7c08418028838c58468878081098cb6586d971b89e11f2a1) ru ft U U)&&(U.all (fun a=>a==fj||dm.contains a))))&&(([fj].all (fun r=>(fj::[]).contains r))&&(V (X 0x6006426837457867c88098cb34e34f05a65b) 42530402343 rb dn dn)))&&((V (X 0x653694716757) sw io U U)&&(V (X 0xc178684788a3cd) 26843648025 iw U U))))&&(((((V (X 0xc17868478088cb3cd6126d3694757) pa nl U U)&&(V (X 0x38c3cc8cb88a8098467457046836c0) mq iq U U))&&((V (X 0x3cd88a8088477860c1) 31138631709 ya U U)&&(V (X 0x70d44a747185304384681080) 872628276 iw U U)))&&((V (X 0x3001816044462c774a38c20d690) s7 iw U U)&&(V (X wg) pb iw U U)))&&((V (X 0x69038c74a4466442c11c1200340) 637692288 iw U U)&&(V (X 0x3ce2487046836c2) 469878528 xr U U)))))=AC:=by decide +kernel
lemma b6:(((((((((((g6 gi 13 14 ee)&&(g6 mr 11 14 ec))&&((g6 ky 11 14 dz)&&(g6 gi 13 14 du)))&&((g6 gi 13 14 ed)&&(g6 gm 11 14 eh)))&&((g6 gi 13 14 dn)&&(V (X 0x1020c54cd58e5105517d3894816857) 32220119070 io ei dz)))&&(((((V (X 0x3c84c41c3403503242342281541) tr ip U U)&&(V (X xx) og ip U U))&&((V (X 0x2406c25431c66484c9) yx 845 dv dl)&&(ek.all (fun a=>dv.contains a))))&&((V (X 0x2815828834c87c97d35548557d985a81b) 32220120960 ml ei ek)&&(V (X 0x2402811c38468877c989e11f2a1) 27917289114 ij ei dx)))&&((V (X 0x418a4967a2) gk jm ei ei)&&(V (X sv) xe mj eu eg))))&&(((((V (X 0x6c05412428436865078096584d951a7db) vx mj et eg)&&(V (X 0x54124284350780949319479549919a7db) nd ml ef ek))&&((V (X 0x51080d54a847484781) pp ma dq dl)&&(V (X 0x600602783686608809) ln 845 dq dl)))&&((V (X 0x480482783506488809) kz 845 dq dl)&&(V (X 0x78380448950a60f690) tj wx ds dl)))&&((V (X wh) ly ip ds dl)&&(ef.all (fun a=>dq.contains a)))))&&(((((ef.all (fun a=>ds.contains a))&&(V (X 0x78118348484754a80d20f510) jo ip dq dl))&&((V (X 0x80078350648908c80f) kz jw ds dl)&&(V (X 0x6027830466487c9) km 845 dq dl)))&&((V (X 0xc17868477c9) ij ij ef dx)&&(V (X 0x8416c254324478760848918a7cd64e4cf790) we me U U)))&&((V (X 0x78180284318761901f) lz nf ds dl)&&(V (X 0x20018324450648954a08c20f510) kl gx U U))))&&((((((((V (X 0x100286592) sx lj U U)&&(V (X 0x3804033c450658954a08c) mb gx U U))&&((V (X 0x1c12832444cd58f550) ns ip U U)&&(V (X 0x3404033c40463c940a4cc58f550) 6922266 gx U U)))&&((V (X 0x8417c27838045474c848950a6cd64e60f690493554195496) pm il ds dl)&&(V (X xx) og ip dl dl)))&&((V (X 0x7817c280484548d4ce5105510137947d60d7) sp io U U)&&(V (X 0x800435064884c9) 1835015 845 dl dl)))&&(((((V (X 0x437867c948c4cf) ro jw dl dl)&&(V (X 0x800435064c980c7cf) 6444023814 jw dl dl))&&((V (X 0x7c07818028434d2658) gu gu ds dl)&&(V (X 0x84154324478748918a7cd4cf790) nj ip dv dl)))&&((V (X 0xc15432445474c954a00d48f190) nv ip dv dl)&&(V (X 0x787841240) ij ij dv dl)))&&((V (X 0x78100218348480d00e20f5107d37941d57d6) ks ir dy dm)&&(V (X 0x5504cf48d84a7c42447831c3181) nj ip U U))))&&(((((V (X 0x7810048470ca7cd790) wf ma dq dl)&&(V (X 0x7c07818028431c64d2) gk gk dw dq))&&((V (X 0x7c07818028431c64d2) nd lj U U)&&(V (X 0x7817c280448d4ce5100137947d6) xg md U U)))&&((V (X 0x4c05034841c62091ca7cc80f790) oj gx U U)&&(V (X wj) jo ip U U)))&&((V (X 0x84180454750a6cd690) 13089374208 ma ds dl)&&(V (X 0x8008436866c920c6cf) 13086229248 jw ds dl))))&&(((((V (X 0x7c08431c664c6cf) 10905191040 jw ds dl)&&(V (X 0x7832028021812407c0) ol 845 ds dl))&&((V (X 0x80078368660908c80f) ln jw ds dl)&&(V (X 0x7c07830467c964c60f) km jw ds dl)))&&((V (X 0x7c07830467c94cc48f) ro jw ds dl)&&(ds.all (fun a=>a==fo||ef.contains a))))&&((ds.all (fun a=>a==fg||et.contains a))&&(ds.all (fun a=>a==ez||eu.contains a))))))&&((((((((ds.all (fun a=>a==fb||ei.contains a))&&(V (X 0x10028659271889e) mv gn ds ds))&&((g6 mv 11 14 (B 3039))&&((B 3039).all (fun a=>ds.contains a))))&&((V (X 0x54a4842444035031833023c0200) kl gx dp dl)&&(V (X 0x4895031833023c0200) ww jw dp dl)))&&((V (X 0x183202240) 845 845 dp dl)&&(V (X 0x69060f6cc50a204543183480240) 221512512 gx dp dl)))&&(((((V (X 0x54a5894884c81c65066c4403602342681380) li iu dt dp)&&(V (X 0x48050358420938f) kg gx dt dl))&&((V (X xv) nx gx dt dl)&&(V (X rf) ix jh dt dl)))&&((V (X 0x89080f7cc2481c65845034c0) sn gx dt dl)&&(V (X 0x4804c25035847867c880988a34e34f) 24702185472 lg dt dl)))&&((V (X 0x800435064884c91d581879a7db) ks iu dt dp)&&(V (X 0x8007c28835064c85894d21d42957d805a11b) mz iu dt dp))))&&(((((V (X 0x612653694716) lw gg ea dt)&&(g6 lw 11 14 (B 3055)))&&(((B 3055).all (fun a=>ea.contains a))&&(V (X 0x3404c20434065881093d255405539805a4db) ir iu dr dp)))&&((V (X 0x4c05435841c634c) rj gx dt dl)&&(V (X 0x10028358428654a08c20f510) ou gx dr dl)))&&((V (X 0x28358420950a20f550) zg wx dr dl)&&(er.all (fun a=>dr.contains a)))))&&(((((er.all (fun a=>dt.contains a))&&(g6 il 10 14 er))&&((V (X 0x3c0302403546488589) 6656000 845 dm dl)&&(V (X 0x380302403506488589) wt 845 dm dl)))&&((V (X 0x580102403506108389) 5324820 845 dr dl)&&(V (X 0x1005824030464c8349) 4792338 845 dr dl)))&&((V (X 0x1004034063c908c38f) uo jw dr dl)&&(V (X 0x4c05435841c634c) rj gx U U)))))&&((((((((dx.all (fun a=>dp.contains a))&&(V (X 0x1004063883c9592) mb kl ej dx))&&((V (X 0x3003021833520541d53d819a25b41e1202a1) xt sq ej ef)&&(ej.all (fun a=>dm.contains a))))&&((ej.all (fun a=>dr.contains a))&&(V (X 0x480543584) 6555200 1625 U U)))&&((V (X 0x1c12022831094d951a59b35f3a0421) li nf dp dl)&&(V (X 0x20028350658908c10f) s8 jw dp dl)))&&(((((V (X 0x240202283286109) 1820 845 dp dl)&&(V (X 0x100286592) ou kl ep dx))&&((V (X 0x2001c32445064c954a80c7cf850) 15036056448 gx dp dl)&&(V (X 0x2811c32448877c984a58d4cf550) 27924104832 ip dp dl)))&&((V (X wi) mw ip U U)&&(V (X 0x40758810930d48e00f1900135540d511631f0200611a2) ri lu dr dp)))&&((ep.all (fun a=>dp.contains a))&&(ep.all (fun a=>dr.contains a)))))&&(((((V (X 0x801026867086c971829a) s9 oh en eg)&&(V (X 0x2401c32045464c950a6cc64f690) yw gx dp dl))&&((en.all (fun a=>dp.contains a))&&(V (X 0x1c14c21c334428758834940a3535544153d63d941a35b39c) il mi ev en)))&&((V (X 0x20028324450658954a08c58f550) ou gx dp dl)&&(V (X 0x38050320440658948f) ic ic dr dp)))&&((V (X 0x1004035844063c954a08c38f510) mb gx dr dl)&&(V (X 0x40358438950a550) 7454720 wx dr dl))))&&(((((V (X 0x5804035463c94cc34f) tp jw dr dl)&&(V (X 0x580102283506108109) s8 845 dr dl))&&((V (X 0x10040304634908c38f) xd jw dr dl)&&(V (X 0x10028328608c20f) 1820 jw dr dl)))&&((V (X 0x480543584) rl gx U U)&&(dr.all (fun a=>a==63||ev.contains a))))&&(([63,4032,fj,fq].all (fun r=>(63::[4032,fj,fq]).contains r))&&(dr.all (fun a=>a==4032||ep.contains a))))))=AC:=by decide +kernel
lemma b8:((((((((((([4032,fj,fq].all (fun r=>(4032::[fj,fq]).contains r))&&(dr.all (fun a=>a==fj||ej.contains a)))&&(([fj,fq].all (fun r=>(fj::[fq]).contains r))&&(dr.all (fun a=>a==fq||er.contains a))))&&(([fq].all (fun r=>(fq::[]).contains r))&&(g6 fx 11 14 ej)))&&((g6 fx 11 14 ep)&&(g6 il 10 14 ev)))&&(((((g6 fx 11 14 dr)&&(g6 gk 10 14 ei))&&((g6 mj 9 14 eg)&&(V (X 0x3c0302403546488589592554295) rl kl ek dx)))&&((V (X wi) mw ip dt dl)&&(V (X wj) jo ip dt dl)))&&((V (X 0x54150358484780988a3cd38f) 30072225792 ip dt dl)&&(ek.all (fun a=>dt.contains a)))))&&(((((g6 ur 11 14 ek)&&(V (X 0x3403024033c40463483c940a4cc48e58f550) tn lg dm dl))&&((V (X 0x3c03024034063c8109) rr 845 dm dl)&&(V (X 0x1c12832444cd58f550) ns ip dp dl)))&&((V (X 0x34c3cc5461c34c0240) 2663040 jw dp dl)&&(V (X 0x5504cd2442831c1) 2622090 ma dp dl)))&&((V (X 0x3cd38c4c95061c3200) 1597824 jw dp dl)&&(V (X 0x3421c34c43c854a510) il il dv dp))))&&(((((V (X 0x3021834843c854a510) ic ic dv dp)&&(eg.all (fun a=>dv.contains a)))&&((V (X 0x3183593db) ko um el eg)&&(V (X 0x40758830d48e1903d355425631f3e01a2) 7190208 pl dv dt)))&&((el.all (fun a=>dm.contains a))&&(el.all (fun a=>dv.contains a))))&&((g6 fx 11 14 el)&&(g6 mi 10 14 en))))&&((((((((V (X 0x7c07818028431c64d2658) gn gn dl ds)&&(g6 gn 11 14 (B 3582)))&&(((B 3582).all (fun a=>dl.contains a))&&(V (X 0x7c08818028431c62874d259389e11f) jm gk U U)))&&((V (X 0xc16c25432445476484c954a4cd70e58f5506d3694695656) mi il dv dl)&&(V (X 0x3c06c254324440670858960e48f612694695716) rd ic dv dl)))&&((V (X 0x6c0541242843686507809712593294895) ph lj U U)&&(V (X 0x68150320460d00e48f1906d3256) iu ir dq dm)))&&(((((V (X wh) ly ip U U)&&(V (X 0x1004063883c959271889e) lv pn dr dq))&&((V (X 0x801026867086c981289485539841a3db89e5a0) lv pn dy dq)&&(V (X 0x6c054168650708960c48d6cf652) 255590415 ko dq dm)))&&((V (X jv) jf gu dw dq)&&(V (X mf) lc gu dw dq)))&&((V (X mf) lc gu ds dl)&&(V (X 0x10264d70e6cf6907d3894855816) 32715571230 ir ea dm))))&&(((((V (X jv) jf gu dt dl)&&(V (X 0x801028127d389485539835941a3db89e5a0) jf gu dl dl))&&((V (X jv) jf gu U U)&&(V (X 0xc11025475884c950a6cd70e64f690) yo od U U)))&&((V (X 0x6c05413c2843686507388809712593414895) sj lj U U)&&(V (X mf) lc gu U U)))&&(([63,fj,fq,fd,ey,fg,ez,fa].all (fun r=>(63::[fj,fq,fd,ey,fg,ez,fa]).contains r))&&([fj,fq,fd,ey,fg,ez,fa].all (fun r=>(fj::[fq,fd,ey,fg,ez,fa]).contains r)))))&&(((((U.all (fun a=>a==fq||dt.contains a))&&([fq,fd,ey,fg,ez,fa].all (fun r=>(fq::[fd,ey,fg,ez,fa]).contains r)))&&(([fd,ey,fg,ez,fa].all (fun r=>(fd::[ey,fg,ez,fa]).contains r))&&([ey,fg,ez,fa].all (fun r=>(ey::[fg,ez,fa]).contains r))))&&(([fg,ez,fa].all (fun r=>(fg::[ez,fa]).contains r))&&([ez,fa].all (fun r=>(ez::[fa]).contains r))))&&((U.all (fun a=>a==fa||dr.contains a))&&([fa].all (fun r=>(fa::[]).contains r))))))&&((((((((V (X 0xc16c25432445476484c954a00d60e48f1906d3694695656) oe il dv dl)&&(V (X 0x7c03421c38463c8) 10737459840 845 dw dl))&&((V (X 0x3400437c44067c988a34f790) 20401172499 gx dw dl)&&(V (X 0x7c40c784a7cd890) 27917287450 ma dw dl)))&&((V (X 0xc17868477c988a8cb3cd) gv gv dv dw)&&(g6 xe 9 14 eu)))&&((g6 lw 11 14 (B 3823))&&((B 3823).all (fun a=>ea.contains a))))&&(((((g6 gg 11 14 (B 3831))&&((B 3831).all (fun a=>dt.contains a)))&&((V (X 0x4c05415825035465071085893583d941a39b) ir mj em eg)&&(g6 ir 9 14 em)))&&((V (X mg) js fx dp dr)&&(g6 js 11 14 (B 3837))))&&(((B 3837).all (fun a=>dp.contains a))&&(g6 gn 11 14 (B 3838)))))&&((((((B 3838).all (fun a=>dl.contains a))&&(V (X 0xc12428436c424d20e80f6906d3294895716) vr ir dy dm))&&((V (X 0x3421c34c420f510295) li ir dy dm)&&(V (X 0x3421c34c43c854a510) il il dw dl)))&&((V (X 0x3021834843c854a510) ic ic dq dl)&&(V (X 0x3401c14c21c34062875881093d211355429539859929a11b) il oe dr dp)))&&((V (X 0x4c03421c35463c8592113414295) wp lj U U)&&(V (X 0x51054a3c8484183302) 3461965 lg U U))))&&(((((V (X 0x3024033c40083c940a48e58f550) 6656025 xr U U)&&([63,4032,fj,fq,fo,fg,ez,fb,fa].all (fun r=>(fa::[63,4032,fj,fq,fo,fg,ez,fb]).contains r)))&&(([63,4032,fj,fq,fo,fg,ez,fb].all (fun r=>(fo::[63,4032,fj,fq,fg,ez,fb]).contains r))&&([63,4032,fj,fq,fg,ez,fb].all (fun r=>(fg::[63,4032,fj,fq,ez,fb]).contains r))))&&(([63,4032,fj,fq,ez,fb].all (fun r=>(ez::[63,4032,fj,fq,fb]).contains r))&&([63,4032,fj,fq,fb].all (fun r=>(fb::[63,4032,fj,fq]).contains r))))&&((V (X mg) js fx U U)&&(V (X 0x7c21c34c47cd80e20f510894295) mz ir dy dm)))))&&((((((((V (X 0x6407c21c36868088096127946956d885a81b) 16357786560 iu dy dp)&&(V (X 0x38068380440680870988a60f79035805a65b7dc) 25082032151 jh dy dl))&&((V (X 0x60030218348468638838950a6cc3ce550712554) rd ic dy dp)&&(g6 vx 9 14 et)))&&((g6 lw 11 14 (B 3951))&&((B 3951).all (fun a=>ea.contains a))))&&((g6 gg 11 14 (B 3959))&&((B 3959).all (fun a=>dt.contains a))))&&(((((V (X 0x800c11025065475884c93983d941a35b) ir mj es eg)&&(g6 ir 9 14 es))&&((g6 js 11 14 (B 3965))&&((B 3965).all (fun a=>dp.contains a))))&&((g6 gn 11 14 (B 3966))&&((B 3966).all (fun a=>dl.contains a))))&&((V (X pv) ix jh dw dl)&&(V (X 0x7c07818028434d2658) gu gu dw dq))))&&(((((g6 gn 11 14 ef)&&(g6 lw 11 14 ex))&&((ex.all (fun a=>ea.contains a))&&(g6 gg 11 14 ew)))&&((ew.all (fun a=>dt.contains a))&&(V (X 0x3027830463487c9) lp 845 dq dl)))&&((eb.all (fun a=>dq.contains a))&&(V (X 0x480302183506388389) 1331520 845 dq dl))))&&(((((V (X 0x48050154338d09381f) wd ni dm dm)&&(eb.all (fun a=>dm.contains a)))&&((V (X 0x8008417835065474892122135153983d931b) po um eb eg)&&(V (X 0x7c07818431c634c4d2) sr ko dm dm)))&&((g6 so 11 14 eb)&&(V (X 0x1812021c37878087c949951a4db01f1a1) ks nf dp dl)))&&((dx.all (fun a=>dq.contains a))&&(eo.all (fun a=>dl.contains a))))))=AC:=by decide +kernel
lemma e5:((((((((((dq.all (fun a=>a==63||eo.contains a))&&([63,4032,fj,ey].all (fun r=>(63::[4032,fj,ey]).contains r)))&&(dq.all (fun a=>a==4032||dx.contains a)))&&([4032,fj,ey].all (fun r=>(4032::[fj,ey]).contains r)))&&((((dq.all (fun a=>a==fj||eb.contains a))&&([fj,ey].all (fun r=>(fj::[ey]).contains r)))&&(dq.all (fun a=>a==ey||ef.contains a)))&&(V (X 0x6c0541242686507499) iu mj eo eg)))&&((((V (X 0x38068150320460d48f1906d3256) 221565773 tm dq dm)&&(V (X 0x8416c254324478760848918a7cd64e4cf790813694695616) pm il dq dp))&&(V (X 0x612653694716) yu jj U U))&&(V (X 0xc178684780888a3cd6126d3694716) si jj U U)))&&((((V (X 0x48e2445843c42835434034c2302181200340) tn lg U U)&&(V (X 0x48054150358478684780988a3cd38f6126d3695716) pg ri U U))&&(V (X 0x38068320440670960f) jh jh dq dm))&&((V (X pv) ix jh dq dm)&&([63,4032,fj,fq,fd,ey].all (fun r=>(63::[4032,fj,fq,fd,ey]).contains r)))))&&((((((([4032,fj,fq,fd,ey].all (fun r=>(4032::[fj,fq,fd,ey]).contains r))&&([fj,fq,fd,ey].all (fun r=>(fj::[fq,fd,ey]).contains r)))&&(dq.all (fun a=>a==fq||ew.contains a)))&&([fq,fd,ey].all (fun r=>(fq::[fd,ey]).contains r)))&&((((dq.all (fun a=>a==fd||ex.contains a))&&(g6 gh 13 14 dx))&&(g6 iu 9 14 eo))&&(g6 gh 13 14 dq)))&&((((g6 gn 11 14 ds)&&(g6 lw 11 14 ea))&&(g6 gg 11 14 dt))&&(V (X 0x3c084154324440688758934c7cd4cf890392813515216) lu ri U U)))&&((((V (X 0x80084178350654748938c3cd38f212213515) po ko dm dm)&&(V (X rf) ix jh dm dm))&&(V (X 0x8124ce7cc588407886) jc jc dw dm))&&((V (X ta) ig iq dw dl)&&(es.all (fun a=>dw.contains a))))))&&(((((((em.all (fun a=>dy.contains a))&&(dm.all (fun a=>a==fo||eb.contains a)))&&([fo,fg,ez,fa].all (fun r=>(fo::[fg,ez,fa]).contains r)))&&(dm.all (fun a=>a==ez||em.contains a)))&&(((([fg,ez,fa].all (fun r=>(ez::[fg,fa]).contains r))&&(dm.all (fun a=>a==fg||es.contains a)))&&([fg,fa].all (fun r=>(fg::[fa]).contains r)))&&(dm.all (fun a=>a==fa||ej.contains a))))&&((((V (X 0x3803024033c450648858954a) ic ic dm dl)&&(V (X 0x800c15065474c938c3cd212) 3728270 ko dm dm))&&(V (X 0x4c050154334c38d7d281385551e09f) 15036112910 ni dm dm))&&([ez,fb,fa].all (fun r=>(ez::[fb,fa]).contains r))))&&((((dm.all (fun a=>a==fb||el.contains a))&&([fb,fa].all (fun r=>(fb::[fa]).contains r)))&&(g6 im 12 14 dm))&&((g6 js 11 14 dp)&&(g6 gn 11 14 dl)))))&&(((((((V (X 0x2400c16c25431c65476484c96526d3694695) ml lj U U)&&(V (X 0x68150320470d20e58f2906d3256) yp ir dr dm))&&(V (X 0x6c02426866521d405571829a11b) 503318430 iu dy dp))&&(V (X 0x6406c26837041c624834c3ce4d2554) 511305600 ic U U))&&(((([fj,fg,ez,fb,fa].all (fun r=>(fj::[fg,ez,fb,fa]).contains r))&&([fg,ez,fb,fa].all (fun r=>(fg::[ez,fb,fa]).contains r)))&&(V (X 0xc178684780888a3cd6126d369471625f) 31625172829 gg dv dw))&&(V (X 0x806866086c9812794855) lz iu ea dp)))&&((((V (X 0x2408416c2543787608489612813694695) vz lj U U)&&([63,4032,fj,fd,ey,fo,ez,fb,fa].all (fun r=>(4032::[63,fj,fd,ey,fo,ez,fb,fa]).contains r)))&&([63,fj,fd,ey,fo,ez,fb,fa].all (fun r=>(63::[fj,fd,ey,fo,ez,fb,fa]).contains r)))&&([fj,fd,ey,fo,ez,fb,fa].all (fun r=>(fj::[fd,ey,fo,ez,fb,fa]).contains r))))&&(((([fd,ey,fo,ez,fb,fa].all (fun r=>(fd::[ey,fo,ez,fb,fa]).contains r))&&([ey,fo,ez,fb,fa].all (fun r=>(ey::[fo,ez,fb,fa]).contains r)))&&([fo,ez,fb,fa].all (fun r=>(fo::[ez,fb,fa]).contains r)))&&((V (X 0x3c054324484540658988b48f791) 26850203200 iq U U)&&(V (X 0x4807816024845468476c80ca4cc7cd64e790) 11998593035 ya U U)))))=AC:=by decide +kernel
lemma j7:((((((((d5 jw 37377 72 255 0 0 4 Yo)&&(d5 ma 8208 66690 255 0 0 4 Yp))&&((d5 ii rq 44023548138 gq gl 0x8e38e3 8 Yq)&&(d5 gx yv yl jx 0 0 5 Yr)))&&((d5 iw 12305 yj jx 0 0 4 Ys)&&(d5 jd 12289 133346 lm 0 0 3 Wk)))&&((d5 iq yv zj fu kr 0x22860 6 Wl)&&(d5 uy xm 52613549282 ll 32 32 7 Wm)))&&(((((d5 se 2148315649 44034033898 fc 32 32 9 Wn)&&(d5 jn 2147529216 26843612352 fu 0 0 6 Wo))&&((d5 lg 54037 yl mm 32 32 6 Wp)&&(d5 nl 815365 9570530 gz gl 0x8228a0 7 Wq)))&&((d5 oz xk 52621937890 fc gr 0x20924924924921 8 Wr)&&(d5 ip 41488 yk jx 0 0 5 Ws)))&&((d5 me 58132 yk fu 32 32 6 Wt)&&(d5 11451115 832001 10619114 fk gl 0x8e2860 7 Wu))))&&(((((d5 zi 4993041 yj fu 32 32 5 Wv)&&(d5 xp 4993041 8588514 fk gl ty 6 Ww))&&((d5 13372659 4980753 8391906 fu 32 32 4 Wx)&&(d5 px 453030417 537070826 ie fw 0x9258a39248628a2 9 Wy)))&&((d5 iw 12305 yj jx 0 0 5 Xa)&&(d5 lh 436208144 536874154 fu 32 33 7 Xb)))&&((d5 ry 2583691792 60666416298 gq gl 0x8e1861 9 Xc)&&(d5 yq 45569 202 jx 0 0 5 Xf))))&&(((((d5 kd xl vt fu gl ty 7 Xh)&&(d5 845 773 72 255 0 0 4 Xi))&&((d5 ip 41488 yk jx 32 33 6 Xn)&&(d5 wx 33296 66568 511 0 0 4 Xo)))&&((d5 kd xl vt fu gl 0x8e38a1 8 Xp)&&(d5 gx yv yl jx 2080 2145 6 Xq)))&&((d5 iq yv zj fu 32 32 7 Xs)&&(d5 sc 2152476672 52621937856 gq gl 0x8a28a2 6 Jz))))=AC:=by decide +kernel
lemma j8:((((((((d5 uv 419430417 61740154920 fu 0 0 4 Ka)&&(d5 uu 419430912 61740158016 mm 0 0 4 Kb))&&((d5 io wv 9633826 ia 32 34 8 Kf)&&(d5 md wv 1114114 lm 0 0 5 Kg)))&&((d5 ya 28949 yj fu 32 32 5 Kh)&&(d5 jj wu 1115330 gq gr 0x238628a18a28a2 8 Ki)))&&((d5 io wv 9633826 ia 2080 2144 6 Kj)&&(d5 tu wu 9637090 ie fv zq 9 Kk)))&&(((((d5 oy rn 52622986432 fe fw 0x8a59659648a28a1 9 Kl)&&(d5 lg 54037 yl mm gl 0x8a28a0 7 Km))&&((d5 xr 49940 66568 lm 0 0 4 Kn)&&(d5 jh kq 67175496 ll fv zo 9 Ko)))&&((d5 yi 134267652 604112936 ia 32 32 5 Ks)&&(d5 rb 151048965 604113000 fk gl 0x8e38a1 8 Kt)))&&((d5 kc jp va ga fv zm 11 Kv)&&(d5 ig xm 18253677762 fu 32 33 7 Kw))))&&(((((d5 jk xk 52621934626 gz 2080 2210 8 Ky)&&(d5 ky 6447460373 52622983202 fe jg 0x9658a38a2 11 Kz))&&((d5 jd 12289 133346 lm 0 0 4 Lb)&&(d5 mo 4714451712 61807463488 fe jg 0x9649218a2 10 Lc)))&&((d5 14421495 4981013 9440482 lk 32 32 7 Lg)&&(d5 od yr 67175562 gq fw 0x8a28628a28a1861 8 Lh)))&&((d5 tk yr 604179626 ie gc 0x8a28a28a1860 9 Li)&&(d5 uq 6878716672 60733721728 ie gl 0x9228a1 10 Lj))))&&(((((d5 nf 6610223876 8657043594 fu kr 0x228a1 7 Ll)&&(d5 ij xn mh lm 32 32 5 Lm))&&((d5 ir 4775956 3211274 fu kr 0x238e3 8 Lo)&&(d5 sg rk 25836979338 fc fw 0x9249238e3861860 10 Lr)))&&((d5 ml 168297220 70254730 ia kr 0x238a2 8 Me)&&(d5 ij xn mh lm 0 0 7 Mf)))&&((d5 pk 4299162388 25772950536 ia 0 0 6 Mg)&&(d5 jm 6447170324 25772950666 gz gl 0x8e2861 10 Mh))))=AC:=by decide +kernel
lemma j9:((((((((d5 oh 150995717 67108936 lm 0 0 7 Mj)&&(d5 mj 184550149 67109066 fu 2080 2273 9 Mk))&&((d5 sq 4446224389 9733931016 ia xw 0x218e38e3 8 Mn)&&(d5 lj 787205 3145930 ia gl 0x861861 7 Mp)))&&((d5 vy 6610747396 8660189194 ia 32 32 7 Mr)&&(d5 ss 2148270593 9665773770 fu kr 0x22861 8 Mt)))&&((d5 845 773 72 255 0 0 3 Mw)&&(d5 iu 151257861 70254664 fu gl 0x8638e1 8 Na)))&&(((((d5 jj wu 1115330 gq kr 0x228a0 9 Nb)&&(d5 pl 6447194368 17180984448 fu 32 32 7 Nc))&&((d5 jc rn vu fk gl 0x8628a1 9 Nd)&&(d5 xf 6443266304 1074790592 mm 32 33 7 Nf)))&&((d5 kl 262917 3145800 jx 2080 2210 7 Nj)&&(d5 me 58132 yk fu 32 33 7 Nk)))&&((d5 1625 529 1096 511 0 0 3 Nm)&&(d5 lu 6447227648 25773016192 fk gl 0x8e38a2 9 Nn))))&&(((((d5 ns 4719120 2098314 jx 0 0 7 Np)&&(d5 mi 440926996 70255754 fk kr 0x238a2 10 Nq))&&((d5 vq xj 26846757952 gz gl 0x8e38e2 10 Nu)&&(d5 ur xj 61215018048 fc 32 32 11 Nv)))&&((d5 tm 5042197 3211274 rt jg 0x924924860 9 Nw)&&(d5 um 185336321 2097354 fu 32 35 8 Ny)))&&((d5 xt 45585 66762 ia 32 33 7 Nz)&&(d5 pn 4446225157 9733931080 lk gc 0x9249238e38a0 9 Oc))))&&(((((d5 ko 832001 2097354 fu 32 33 7 Of)&&(d5 oe 185336581 70254794 fk iy 0x238e38e2860 9 Pb))&&((d5 tf 6443266053 1074790402 0x7ffffff 32 34 7 Ph)&&(d5 te 6443266309 1074790594 rt gl 0x9248a1 9 Pi)))&&((d5 ni 2148315137 9665773578 fu 32 33 7 Pk)&&(d5 vw 6443298821 9666822154 gq gl 0x8e1861 9 Pl)))&&((d5 so 6443299589 oi fc jg 0x8e38a18a1 11 Pm)&&(d5 ri 5026321 2163914 fk gc 0x8e18608a28a4 8 Pz))))=AC:=by decide +kernel
lemma R7:((((d5 jh kq 67175496 ll gl 0x8e28a1 8 Qa)&&(d5 jc rn vu fk gl 0x8e38a2 8 Qf))&&(d5 vo 6447493888 26846758080 fe gr 0x249249248a2861 10 Qg))&&((d5 mv 6883377940 25840059530 fe 2080 2080 10 Qr)&&(d5 253821 54037 zj lk 2080 2080 7 Ri)))=AC:=by decide +kernel
lemma c6:(((((((m4 gj lf kx fm)&&(m4 gv ji rz jq))&&(m4 it rq mh ia))&&((m4 gf ji ld fk)&&(m4 gm kq rc fe)))&&((((m4 gi kt kv fp)&&((m4 jb rk uw ga)&&(m4 fr iv wz fk)))&&(m4 ft iv jl fe))&&((m4 gn rm rh fe)&&(m4 il 4776724 3212426 fk))))&&((((m4 gu xi wy fk)&&((m4 gk ti oi gz)&&(m4 gg jp lx fc)))&&(m4 fx kh kn fc))&&((m4 ic 4510485 3212360 gq)&&(m4 fz ku kf fc))))&&((((m4 c4 ib jz ff)&&((m4 gh ib ke fl)&&(m4 im th sk fm)))&&(m4 iz uf xh fc))&&((m4 gw oo my fe)&&(m4 fy kk ju gb))))=AC:=by decide +kernel
lemma f3:((((((((((c5 gj gc 0x8628a49218e2 11 Wz)&&(c5 gj 32 33 11 Xd))&&(c5 gv 32 32 10 Xe))&&(c5 it kr 0x21861 7 Xg))&&((((c5 gf fw 0x9248e38e38e3861 9 Xj)&&(c5 gv 32 32 10 Xk))&&(c5 gj 32 32 11 Xl))&&(c5 gj gr 0x228a2864924921 11 Xm)))&&((((c5 gf gc 0x9249249248a0 9 Xr)&&(c5 gj gc 0x9248e28a1861 11 Xt))&&(c5 gf gl ty 8 Kc))&&(c5 gv gc 0x9248e38a28a0 9 Kd)))&&((((c5 gj fh nn 11 Ke)&&(c5 gm xw 0x238e3822 10 Kp))&&(c5 gm 32 33 10 Kq))&&(c5 gm 32 33 10 Kr)))&&(((((((c5 gm fv zn 10 Ku)&&(c5 gi iy 0x258e4921921 13 Kx))&&(c5 gi 32 33 13 La))&&(c5 gi iy 0x249249228e4 13 Ld))&&((((c5 gi gc 0x8e4864922861 13 Le)&&(c5 gi 32 33 13 Lf))&&(c5 jb 32 32 11 Lk))&&(c5 fr fv zp 9 Ln)))&&((((c5 fr 32 32 9 Lp)&&(c5 fr gr 0x238e38e38e38e3 9 Lq))&&(c5 jb 32 32 11 Ls))&&(c5 ft 32 33 10 Lt)))&&((((c5 ft 32 32 10 Lu)&&(c5 ft iy 0x238e38e38e1 10 Lv))&&(c5 ft 32 33 10 Lw))&&(c5 ft 32 32 10 Lx))))&&(((((((c5 ft 32 33 10 Ly)&&(c5 ft 32 32 10 Lz))&&(c5 ft gy rg 10 Ma))&&(c5 ft 32 32 10 Mb))&&((((c5 jb 32 32 11 Mc)&&(c5 gi fs kp 13 Md))&&(c5 gn 32 32 11 Mi))&&(c5 gn 32 33 11 Ml)))&&((((c5 gn 32 33 11 Mm)&&(c5 gn ja 0x239258e69a69a48a2 11 Mo))&&(c5 il ja 0x249248e38e38e38a1 9 Mq))&&(c5 gu zf ze 9 Ms)))&&((((c5 gk 32 32 9 Mu)&&(c5 gk 32 32 9 Mv))&&(c5 gk gr 0x259249238e38a1 9 Mx))&&(c5 gk 0x820820820820820820 0x8e58e38e38e38e2861 9 My))))&&(((((((c5 gn ub ua 11 Mz)&&(c5 gg fw 0x8e49238a28618a1 11 Ng))&&(c5 il iy 0x259238e2861 10 Nh))&&(c5 fx 32 32 11 Ni))&&((((c5 fx fv zr 11 Nl)&&(c5 fx ja 0x218e59659a69a38e7 11 No))&&(c5 fx 32 32 11 Nr))&&(c5 ic gc 0x9249248e38a2 9 Ns)))&&((((c5 fx tz tx 11 Nt)&&(c5 il fw 0x8e39249249218a2 9 Nx))&&(c5 fx gc 0x8e38a69a1861 11 Oa))&&(c5 ic fw 0x9249249238e28a1 9 Ob)))&&((((c5 fz 32 32 10 Od)&&(c5 fz 32 32 10 Oe))&&(c5 gu gc 0x8649249248e3 9 Og))&&(c5 fz 2080 2080 10 Oh))))=AC:=by decide +kernel
lemma f4:((((((((((c5 fz 32 32 10 Oi)&&(c5 fz 32 33 10 Oj))&&(c5 fz 32 32 10 Ok))&&(c5 fz 32 33 10 Ol))&&((((c5 fz 32 32 10 Om)&&(c5 gu gl 0x8a28a1 8 On))&&(c5 fz gc 0x8618a4924861 10 Oo))&&(c5 gf jg 0x9229248e3 9 Op)))&&((((c5 gv 32 32 10 Oq)&&(c5 c4 fw 0x8e49239a4924925 14 Os))&&(c5 fx gc 0x9249248e28a0 10 Ot))&&(c5 fx 32 32 10 Ou)))&&((((c5 fx 2080 2080 10 Ov)&&(c5 fx 2080 2080 10 Ow))&&(c5 fx 32 32 10 Ox))&&(c5 fx 32 33 10 Oy)))&&(((((((c5 fx 32 32 10 Oz)&&(c5 fx 32 32 10 Pa))&&(c5 fx 32 32 10 Pc))&&(c5 ic ja 0x248e38a28a28a1861 8 Pd))&&((((c5 fx gr 0x229249258618a2 10 Pe)&&(c5 c4 jg 0x9249658e5 14 Pf))&&(c5 c4 fw 0x9249248e38e38e3 14 Pg))&&(c5 it 0 0 8 Pj)))&&((((c5 gh 32 33 13 Pn)&&(c5 gh 32 33 13 Po))&&(c5 gh 32 33 13 Pp))&&(c5 gh 32 33 13 Pq)))&&((((c5 gg iy 0x259649228a1 10 Pr)&&(c5 gf 32 33 9 Ps))&&(c5 gf 32 32 9 Pt))&&(c5 it 32 32 8 Pu))))&&(((((((c5 gf 32 32 9 Pv)&&(c5 gf gl 0x9238a2 9 Pw))&&(c5 gh fw 0x9659238e38e28a1 13 Px))&&(c5 gh 32 35 13 Py))&&((((c5 gh je xz 13 Qb)&&(c5 im 32 32 12 Qc))&&(c5 im 32 32 12 Qd))&&(c5 im 32 34 12 Qe)))&&((((c5 gg gr 0x259659238e1861 10 Qh)&&(c5 gg gc 0x9249248a1860 10 Qi))&&(c5 gg 32 33 10 Qj))&&(c5 gg 32 32 10 Qk)))&&((((c5 gg gc 0x8e1965965861 10 Ql)&&(c5 im wn wm 12 Qm))&&(c5 iz 2080 2145 10 Qn))&&(c5 iz 2080 2080 10 Qo))))&&(((((((c5 iz 2080 2145 10 Qp)&&(c5 iz fw 0x9248e38628a2861 10 Qq))&&(c5 gw 2080 2144 10 Qs))&&(c5 gw 2080 2080 10 Qt))&&((((c5 gw 2080 2145 10 Qu)&&(c5 gw 2080 2080 10 Qv))&&(c5 gw 32 33 10 Qw))&&(c5 gw 32 32 10 Qx)))&&((((c5 fy 2080 2146 11 Qy)&&(c5 fy 2080 2081 11 Qz))&&(c5 fy 2080 2209 11 Ra))&&(c5 fy 2080 2145 11 Rb)))&&((((c5 fy gr 0x259248a48e38e2 11 Rc)&&(c5 fy 32 34 11 Rd))&&(c5 fy 32 33 11 Re))&&(c5 fy 32 33 11 Rf))))=AC:=by decide +kernel
lemma Dx:((c5 fy 32 34 11 Rg)&&((c5 fy fw 0x9249248e38e28a2 11 Rh)&&(c5 c4 fh nm 14 Rj)))=AC:=by decide +kernel
lemma q7:(((((((a8 jw 37377 72 255 0 0 4 [] Yo dl)&&(a8 ma 8208 66690 255 0 0 4 [] Yp dl))&&(a8 ii rq 44023548138 gq gl 0x8e38e3 8 [] Yq dl))&&(a8 gx yv yl jx 0 0 5 [] Yr U))&&((((a8 iw 12305 yj jx 0 0 4 [] Ys U)&&(a8 jd 12289 133346 lm 0 0 3 [] Wk U))&&(a8 iq yv zj fu kr 0x22860 6 [] Wl U))&&(a8 uy xm 52613549282 ll 32 32 7 [] Wm ds)))&&((((a8 se 2148315649 44034033898 fc 32 32 9 [] Wn dl)&&(a8 jn 2147529216 26843612352 fu 0 0 6 [] Wo dr))&&(a8 lg 54037 yl mm 32 32 6 [] Wp U))&&(a8 nl 815365 9570530 gz gl 0x8228a0 7 [] Wq U)))&&((((a8 ip 41488 yk jx 0 0 5 [] Ws U)&&(a8 me 58132 yk fu 32 32 6 [] Wt U))&&(a8 11451115 832001 10619114 fk gl 0x8e2860 7 [] Wu U))&&(a8 zi 4993041 yj fu 32 32 5 [] Wv dp)))=AC:=by decide +kernel
lemma q8:(((((((a8 xp 4993041 8588514 fk gl ty 6 [] Ww dp)&&(a8 13372659 4980753 8391906 fu 32 32 4 [] Wx dp))&&(a8 iw 12305 yj jx 0 0 5 [] Xa dx))&&(a8 lh 436208144 536874154 fu 32 33 7 [] Xb ec))&&((((a8 ry 2583691792 60666416298 gq gl 0x8e1861 9 [] Xc ec)&&(a8 gj lf kx fm 32 33 11 [ey] Xd ec))&&(a8 gv ji rz jq 32 32 10 [] Xe du))&&(a8 yq 45569 202 jx 0 0 5 [] Xf dm)))&&((((a8 it rq mh ia kr 0x21861 7 [] Xg dm)&&(a8 kd xl vt fu gl ty 7 [] Xh dm))&&(a8 845 773 72 255 0 0 4 [] Xi dl))&&(a8 gv ji rz jq 32 32 10 [gp] Xk dm)))&&((((a8 gj lf kx fm 32 32 11 [fd,ey] Xl du)&&(a8 ip 41488 yk jx 32 33 6 [] Xn dl))&&(a8 wx 33296 66568 511 0 0 4 [] Xo dl))&&(a8 gx yv yl jx 2080 2145 6 [] Xq dl)))=AC:=by decide +kernel
lemma q9:(((((((a8 iq yv zj fu 32 32 7 [] Xs dl)&&(a8 sc 2152476672 52621937856 gq gl 0x8a28a2 6 [] Jz dp))&&(a8 uv 419430417 61740154920 fu 0 0 4 [] Ka dn))&&(a8 uu 419430912 61740158016 mm 0 0 4 [] Kb dn))&&((((a8 md wv 1114114 lm 0 0 5 [] Kg U)&&(a8 ya 28949 yj fu 32 32 5 [] Kh U))&&(a8 io wv 9633826 ia 2080 2144 6 [] Kj U))&&(a8 tu wu 9637090 ie fv zq 9 [] Kk U)))&&((((a8 lg 54037 yl mm gl 0x8a28a0 7 [] Km dl)&&(a8 xr 49940 66568 lm 0 0 4 [] Kn U))&&(a8 gm kq rc fe 32 33 10 [fd] Kq du))&&(a8 gm kq rc fe 32 33 10 [fj,fd] Kr ed)))&&((((a8 yi 134267652 604112936 ia 32 32 5 [] Ks dn)&&(a8 ig xm 18253677762 fu 32 33 7 [] Kw dx))&&(a8 gi kt kv fp iy 0x258e4921921 13 [] Kx ee))&&(a8 jk xk 52621934626 gz 2080 2210 8 [] Ky dz)))=AC:=by decide +kernel
lemma r3:(((((((a8 gi kt kv fp 32 33 13 [ey] La ec)&&(a8 jd 12289 133346 lm 0 0 4 [] Lb dx))&&(a8 gi kt kv fp iy 0x249249228e4 13 [fd,ey] Ld du))&&(a8 gi kt kv fp 32 33 13 [4032,fj,fd,ey] Lf eh))&&((((a8 14421495 4981013 9440482 lk 32 32 7 [] Lg dn)&&(a8 od yr 67175562 gq fw 0x8a28628a28a1861 8 [] Lh U))&&(a8 tk yr 604179626 ie gc 0x8a28a28a1860 9 [] Li U))&&(a8 uq 6878716672 60733721728 ie gl 0x9228a1 10 [] Lj du)))&&((((a8 jb rk uw ga 32 32 11 [] Lk du)&&(a8 nf 6610223876 8657043594 fu kr 0x228a1 7 [] Ll dl))&&(a8 ij xn mh lm 32 32 5 [] Lm dl))&&(a8 fr iv wz fk 32 32 9 [] Lp ea)))&&((((a8 jb rk uw ga 32 32 11 [gp] Ls dm)&&(a8 ft iv jl fe 32 33 10 [] Lt ee))&&(a8 ft iv jl fe 32 32 10 [gp] Lu ds))&&(a8 ft iv jl fe 32 33 10 [fd,ey] Lw ed)))=AC:=by decide +kernel
lemma r4:(((((((a8 ft iv jl fe 32 32 10 [fd,ey,gp] Lx dp)&&(a8 ft iv jl fe 32 33 10 [4032,fd,ey] Ly eh))&&(a8 ft iv jl fe 32 32 10 [4032,fd,ey,gp] Lz dl))&&(a8 ft iv jl fe 32 32 10 [63,4032,fd,ey,gp] Mb U))&&((((a8 jb rk uw ga 32 32 11 [fj] Mc U)&&(a8 ml 168297220 70254730 ia kr 0x238a2 8 [] Me ek))&&(a8 ij xn mh lm 0 0 7 [] Mf dx))&&(a8 pk 4299162388 25772950536 ia 0 0 6 [] Mg U)))&&((((a8 gn rm rh fe 32 32 11 [] Mi ei)&&(a8 oh 150995717 67108936 lm 0 0 7 [] Mj eg))&&(a8 gn rm rh fe 32 33 11 [fb] Ml eu))&&(a8 gn rm rh fe 32 33 11 [ez,fb] Mm et)))&&((((a8 sq 4446224389 9733931016 ia xw 0x218e38e3 8 [] Mn ef)&&(a8 lj 787205 3145930 ia gl 0x861861 7 [] Mp U))&&(a8 vy 6610747396 8660189194 ia 32 32 7 [] Mr dl))&&(a8 gk ti oi gz 32 32 9 [] Mu dv)))=AC:=by decide +kernel
lemma r5:(((((((a8 gk ti oi gz 32 32 9 [fb] Mv dy)&&(a8 845 773 72 255 0 0 3 [] Mw U))&&(a8 iu 151257861 70254664 fu gl 0x8638e1 8 [] Na dp))&&(a8 pl 6447194368 17180984448 fu 32 32 7 [] Nc dt))&&((((a8 xf 6443266304 1074790592 mm 32 33 7 [] Nf dt)&&(a8 fx kh kn fc 32 32 11 [] Ni er))&&(a8 kl 262917 3145800 jx 2080 2210 7 [] Nj dx))&&(a8 me 58132 yk fu 32 33 7 [] Nk dr)))&&((((a8 1625 529 1096 511 0 0 3 [] Nm U)&&(a8 ns 4719120 2098314 jx 0 0 7 [] Np en))&&(a8 mi 440926996 70255754 fk kr 0x238a2 10 [] Nq en))&&(a8 fx kh kn fc 32 32 11 [4032,fj,fq] Nr ev)))&&((((a8 ur xj 61215018048 fc 32 32 11 [] Nv ek)&&(a8 xt 45585 66762 ia 32 33 7 [] Nz dv))&&(a8 fx kh kn fc gc 0x8e38a69a1861 11 [] Oa el))&&(a8 pn 4446225157 9733931080 lk gc 0x9249238e38a0 9 [] Oc dq)))=AC:=by decide +kernel
lemma r6:(((((((a8 fz ku kf fc 32 32 10 [] Od dr)&&(a8 fz ku kf fc 32 32 10 [fa] Oe dy))&&(a8 ko 832001 2097354 fu 32 33 7 [] Of dm))&&(a8 fz ku kf fc 2080 2080 10 [ez,fa] Oh dw))&&((((a8 fz ku kf fc 32 32 10 [fg,ez,fa] Oi ds)&&(a8 fz ku kf fc 32 33 10 [ey,fg,ez,fa] Oj ea))&&(a8 fz ku kf fc 32 32 10 [fd,ey,fg,ez,fa] Ok dt))&&(a8 fz ku kf fc 32 33 10 [fq,fd,ey,fg,ez,fa] Ol dm)))&&((((a8 fz ku kf fc 32 32 10 [fj,fq,fd,ey,fg,ez,fa] Om dl)&&(a8 gv ji rz jq 32 32 10 [] Oq dw))&&(a8 fx kh kn fc gc 0x9249248e28a0 10 [] Ot dt))&&(a8 fx kh kn fc 32 32 10 [fq] Ou dm)))&&((((a8 fx kh kn fc 2080 2080 10 [fj,fq] Ov dp)&&(a8 fx kh kn fc 2080 2080 10 [4032,fj,fq] Ow dl))&&(a8 fx kh kn fc 32 32 10 [63,4032,fj,fq] Ox dv))&&(a8 fx kh kn fc 32 33 10 [63,4032,fj,fq,fb] Oy dy)))=AC:=by decide +kernel
lemma r7:(((((((a8 fx kh kn fc 32 32 10 [63,4032,fj,fq,ez,fb] Oz dw)&&(a8 fx kh kn fc 32 32 10 [63,4032,fj,fq,fg,ez,fb] Pa dq))&&(a8 oe 185336581 70254794 fk iy 0x238e38e2860 9 [] Pb dp))&&(a8 fx kh kn fc 32 32 10 [63,4032,fj,fq,fo,fg,ez,fb] Pc dr))&&((((a8 ic 4510485 3212360 gq ja 0x248e38a28a28a1861 8 [] Pd U)&&(a8 tf 6443266053 1074790402 0x7ffffff 32 34 7 [] Ph eb))&&(a8 vw 6443298821 9666822154 gq gl 0x8e1861 9 [] Pl eb))&&(a8 gh ib ke fl 32 33 13 [] Pn ef)))&&((((a8 gh ib ke fl 32 33 13 [ey] Po ex)&&(a8 gh ib ke fl 32 33 13 [fd,ey] Pp ew))&&(a8 gh ib ke fl 32 33 13 [fq,fd,ey] Pq eb))&&(a8 gg jp lx fc iy 0x259649228a1 10 [] Pr dx)))&&((((a8 gf ji ld fk 32 33 9 [] Ps ef)&&(a8 gf ji ld fk 32 32 9 [ey] Pt eb))&&(a8 it rq mh ia 32 32 8 [] Pu dx))&&(a8 gf ji ld fk 32 32 9 [fj,ey] Pv dx)))=AC:=by decide +kernel
lemma r8:(((((((a8 gh ib ke fl fw 0x9659238e38e28a1 13 [fj,fq,fd,ey] Px dx)&&(a8 gh ib ke fl 32 35 13 [4032,fj,fq,fd,ey] Py eo))&&(a8 ri 5026321 2163914 fk gc 0x8e18608a28a4 8 [] Pz U))&&(a8 jh kq 67175496 ll gl 0x8e28a1 8 [] Qa dm))&&((((a8 im th sk fm 32 32 12 [] Qc ej)&&(a8 im th sk fm 32 32 12 [fa] Qd el))&&(a8 im th sk fm 32 34 12 [fb,fa] Qe em))&&(a8 gg jp lx fc gc 0x9249248a1860 10 [] Qi dw)))&&((((a8 gg jp lx fc 32 33 10 [fg,fa] Qj em)&&(a8 gg jp lx fc 32 32 10 [fg,ez,fa] Qk eb))&&(a8 iz uf xh fc 2080 2145 10 [] Qn dr))&&(a8 iz uf xh fc 2080 2080 10 [fa] Qo dv)))&&((((a8 iz uf xh fc 2080 2145 10 [fb,fa] Qp dy)&&(a8 mv 6883377940 25840059530 fe 2080 2080 10 [] Qr U))&&(a8 gw oo my fe 2080 2144 10 [] Qs dr))&&(a8 gw oo my fe 2080 2080 10 [fa] Qt dv)))=AC:=by decide +kernel
lemma v9:(((((a8 gw oo my fe 2080 2145 10 [fb,fa] Qu dy)&&((a8 gw oo my fe 2080 2080 10 [ez,fb,fa] Qv dw)&&(a8 gw oo my fe 32 33 10 [fg,ez,fb,fa] Qw dm)))&&((a8 gw oo my fe 32 32 10 [fj,fg,ez,fb,fa] Qx U)&&((a8 fy kk ju gb 2080 2146 11 [] Qy dr)&&(a8 fy kk ju gb 2080 2081 11 [fa] Qz dv))))&&((a8 fy kk ju gb 2080 2209 11 [fb,fa] Ra dy)&&((a8 fy kk ju gb 2080 2145 11 [ez,fb,fa] Rb dq)&&(a8 fy kk ju gb 32 34 11 [ey,fo,ez,fb,fa] Rd ea))))&&((((a8 fy kk ju gb 32 33 11 [fd,ey,fo,ez,fb,fa] Re dm)&&(a8 fy kk ju gb 32 33 11 [fj,fd,ey,fo,ez,fb,fa] Rf dl))&&(a8 fy kk ju gb 32 34 11 [63,fj,fd,ey,fo,ez,fb,fa] Rg dp))&&(a8 253821 54037 zj lk 2080 2080 7 [] Ri U)))=AC:=by decide +kernel
abbrev DL:=J j7
lemma s0:Z jw dl 4:=d8 (N (J DL)) a5 (J (J q7))
abbrev CS:=J b4
abbrev FD:=J CS
lemma s1:Z lp dl 4:=Y (N (J FD)) s0
lemma g1:Z ma dl 4:=d8 (O (J DL)) a5 (I (J q7))
lemma Au:Z rp dl 4:=Y (O (J FD)) g1
lemma Hc:Z tb dl 4:=Y (N (I FD)) g1
lemma M0:Z ii dl 8:=d8 (N (I DL)) (E s1 (E Au (E Hc (E s0 a5)))) (H (J q7))
lemma l4:b3 gx 5:=k6 (O (I DL)) a5 (G (J q7))
lemma l5:b3 iw 4:=k6 (N (H DL)) a5 (J (I q7))
lemma Av:b3 zk 4:=c0 (Y (N (H FD)) (a9 l5))
lemma n1:b3 jd 3:=k6 (O (H DL)) a5 (I (I q7))
lemma L4:b3 uk 3:=c0 (Y (O (H FD)) (a9 n1))
lemma m5:b3 iq 6:=k6 (N (G DL)) (E l4 (E Av (E L4 a5))) (H (I q7))
lemma H4:b3 ig 6:=c0 (Y (N (G FD)) (a9 m5))
abbrev DM:=I j7
lemma Xu:Z se dl 9:=d8 (N (J DM)) (E M0 a5) (J (H q7))
lemma D4:Z jn dr 6:=d8 (O (J DM)) a5 (I (H q7))
abbrev FE:=I CS
lemma Ai:Z pd dn 6:=Y (N (J FE)) D4
lemma Aj:Z pe dn 6:=Y (O (J FE)) D4
lemma Ak:b3 wo 3:=c0 (Y (O (I FE)) (a9 n1))
lemma Al:b3 tv 3:=c0 (Y (N (H FE)) (a9 n1))
lemma Go:b3 xq 3:=c0 (Y (O (H FE)) (a9 n1))
lemma Gp:b3 sf 3:=c0 (Y (N (G FE)) (a9 n1))
lemma R8:b3 mu 3:=c0 (Y (O (G FE)) (a9 n1))
lemma D5:b3 lg 6:=k6 (N (I DM)) (E l4 a5) (H (H q7))
abbrev FF:=H CS
lemma R9:b3 ts 6:=c0 (Y (N (J FF)) (a9 D5))
lemma Gq:b3 xu 4:=c0 (Y (O (J FF)) (a9 l5))
lemma Xv:b3 9853248 4:=c0 (Y (N (I FF)) (a9 l5))
lemma Am:b3 tw 6:=c0 (Y (O (I FF)) (a9 m5))
lemma H5:b3 nl 7:=k6 (O (I DM)) (E R9 (E Gq (E Xv (E Am a5)))) (G (H q7))
lemma q12:a8 oz xk 52621937890 fc gr 0x20924924924921 8 [] Wr U=AC:=by decide +kernel
lemma Gr:b3 oz 8:=k6 (N (H DM)) (E H4 (E L4 (E Ak (E Al (E Go (E Gp (E R8 (E n1 (E (c0 (Y (N (H FF)) (a9 H5))) a5))))))))) q12
lemma Xw:b3 ut 8:=c0 (Y (O (H FF)) (a9 Gr))
lemma An:Z s4 dn 6:=Y (N (G FF)) D4
lemma Gs:Z 178923 dn 6:=Y (O (G FF)) D4
lemma p8:b3 ip 5:=k6 (O (H DM)) a5 (J (G q7))
lemma H6:b3 me 6:=k6 (N (G DM)) (E p8 a5) (I (G q7))
abbrev FG:=G CS
lemma Gt:b3 ko 6:=c0 (Y (N (J FG)) (a9 H6))
lemma L6:b3 nv 5:=c0 (Y (O (J FG)) (a9 p8))
lemma Gu:b3 uc 7:=c0 (Y (N (I FG)) (a9 (k6 (O (G DM)) (E Gt (E L6 (E Av (E Ak a5)))) (H (G q7)))))
lemma Xx:b3 yh 4:=c0 (Y (O (I FG)) (a9 l5))
lemma Ao:b3 s5 4:=c0 (Y (N (H FG)) (a9 l5))
abbrev DN:=H j7
lemma Xy:Z zi dp 5:=d8 (N (J DN)) (E (a3 4093 l5) a5) (G (G q7))
lemma Xz:Z yc dn 5:=Y (O (H FG)) Xy
lemma Ya:b3 oq 4:=c0 (Y (N (G FG)) (a9 l5))
lemma Yb:Z xp dp 6:=d8 (O (J DN)) (E (a3 4093 l5) (E (a3 4093 Ya) (E (a3 4093 Al) (E (a3 4093 Ak) a5)))) (J (J q8))
lemma Yc:Z yg dn 6:=Y (O (G FG)) Yb
abbrev CG:=I b4
abbrev EE:=J CG
lemma Gv:b3 ud 3:=c0 (Y (N (J EE)) (a9 n1))
lemma q13:a8 px 453030417 537070826 ie fw 0x9258a39248628a2 9 [] Wy dn=AC:=by decide +kernel
lemma Ap:Z px dn 9:=d8 (O (I DN)) (E An (E (a3 2047 m5) (E Gs (E (a3 2047 Gu) (E (a3 2047 Xx) (E (a3 2047 Ao) (E Xz (E Yc (E (a3 2047 Gv) (E (Y (O (J EE)) (d8 (N (I DN)) (E (a3 4093 Ak) a5) (I (J q8)))) a5)))))))))) q13
lemma Gw:Z rx dn 9:=Y (N (I EE)) Ap
lemma q14:a8 gj lf kx fm gc 0x8628a49218e2 11 [] Wz ee=AC:=by decide +kernel
lemma H7:Z iw dx 5:=d8 (N (H DN)) a5 (H (J q8))
abbrev HN:=H EE
lemma Yd:Z yd ec 5:=Y (O HN) H7
lemma Gx:Z lh ec 7:=d8 (O (H DN)) (E Yd a5) (G (J q8))
lemma Ye:Z ry ec 9:=d8 (N (G DN)) (E Gx (E (Y (N (G EE)) Gx) (E (Y (O (G EE)) Gx) (E Yd a5)))) (J (I q8))
abbrev EY:=I CG
lemma Yf:Z ii du 9:=Y (N (J EY)) Ye
lemma S0:Z yq dm 5:=d8 (O (G DN)) a5 (G (I q8))
lemma Gy:Z su dm 5:=Y (O (J EY)) S0
lemma Aq:Z pt dm 5:=Y (N (I EY)) S0
abbrev CY:=J c6
abbrev DD:=J f3
lemma Yg:Z it dm 7:=d8 (c7 (H CY) (G (J DD))) (E Gy (E Aq (E S0 a5))) (J (H q8))
lemma D6:b3 jt 5:=c0 (Y (O (I EY)) (a9 p8))
lemma Yh:Z vs dm 4:=Y (N (H EY)) g1
lemma Gz:Z ma dm 4:=Y (O (H EY)) g1
abbrev DO:=G j7
lemma Yi:Z kd dm 7:=d8 (N (J DO)) (E (a3 4091 D6) (E (a3 4091 p8) (E Yh (E Gz a5)))) (I (H q8))
lemma k4:Z 845 dl 4:=d8 (O (J DO)) a5 (H (H q8))
lemma Ar:Z 77843 dm 4:=Y (N (G EY)) k4
lemma q15:a8 gf ji ld fk fw 0x9248e38e38e3861 9 [] Xj dm=AC:=by decide +kernel
abbrev EN:=G CY
abbrev HJ:=N EN
lemma Yj:Z gf dm 9:=d8 (c7 HJ (J (I DD))) (E Yg (E Yi (E (a3 4091 D6) (E Aq (E Gy (E S0 (E (a3 4091 l4) (E (a3 4091 p8) (E Ar (E Yh a5)))))))))) q15
abbrev EB:=H CG
lemma Ha:Z lh dn 6:=Y (N (I EB)) D4
lemma q16:a8 gj lf kx fm gr 0x228a2864924921 11 [fj,fd,ey] Xm ed=AC:=by decide +kernel
lemma y4:Z ip dl 6:=d8 (N (I DO)) (E g1 a5) (I (G q8))
lemma L9:Z wx dl 4:=d8 (O (I DO)) a5 (H (G q8))
lemma q17:a8 kd xl vt fu gl 0x8e38a1 8 [] Xp dl=AC:=by decide +kernel
lemma Yk:Z kd dl 8:=d8 (N (H DO)) (E y4 (E (a3 4094 D6) (E g1 (E L9 a5)))) q17
abbrev ED:=G CG
lemma As:Z rr dl 4:=Y (O (J ED)) k4
lemma q1:Z gx dl 6:=d8 (O (H DO)) (E As (E s0 a5)) (G (G q8))
lemma q18:a8 gf ji ld fk gc 0x9249249248a0 9 [] Xr dl=AC:=by decide +kernel
lemma Yl:Z gf dl 9:=d8 (c7 HJ (J (H DD))) (E Yk (E q1 (E s1 (E Au (E Hc (E As (E s0 (E g1 a5)))))))) q18
lemma At:Z iq dl 7:=d8 (N (G DO)) (E q1 a5) (J (J q9))
lemma q19:a8 gj lf kx fm gc 0x9248e28a1861 11 [4032,fj,fd,ey] Xt eh=AC:=by decide +kernel
lemma Ym:b3 uz 6:=c0 (Y (N (H ED)) (a9 m5))
lemma Yn:Z vf dn 6:=Y (N (G ED)) D4
lemma Hb:Z sd dn 6:=Y (O (G ED)) D4
lemma Rk:Z sc dp 6:=d8 (O (G DO)) (E (a3 4093 Gp) (E (a3 4093 R8) (E (a3 4093 Go) (E (a3 4093 Al) a5)))) (I (J q9))
abbrev CI:=H b4
abbrev FH:=J CI
lemma Rl:b3 mt 3:=c0 (Y (O (H FH)) (a9 n1))
lemma Rm:b3 vl 3:=c0 (Y (N (G FH)) (a9 n1))
lemma Rn:b3 vh 3:=c0 (Y (O (G FH)) (a9 n1))
abbrev EV:=I CI
lemma Ro:b3 174762 3:=c0 (Y (N (J EV)) (a9 n1))
lemma Rp:b3 vg 4:=c0 (Y (O (I EV)) (a9 l5))
lemma Rq:b3 vm 4:=c0 (Y (N (H EV)) (a9 l5))
lemma P8:b3 mx 6:=c0 (Y (O (H EV)) (a9 m5))
lemma gU:a8 gf ji ld fk gl ty 8 [] Kc U=AC:=by decide +kernel
lemma Rr:b3 gf 8:=k6 (c7 HJ (H (H DD))) (E H4 (E P8 (E D6 (E l4 a5)))) gU
lemma gV:a8 gv ji rz jq gc 0x9248e38a28a0 9 [] Kd U=AC:=by decide +kernel
lemma P9:b3 gv 9:=k6 (c7 (I CY) (G (H DD))) (E Rr (E P8 (E Ym (E m5 (E D6 (E p8 (E Av (E (c0 (Y (N (G EV)) (a9 l5))) a5)))))))) gV
abbrev gC:=l7 gj lf Ke dn
abbrev gI:=z4 gj lf kx fm fh
abbrev Ea:=q0 fm fh nn 11 [63,4032,fj,fd,ey] gj gC
abbrev W6:=Ea.flatMap (fun s=>p6 gj fm fh 10 (AC,s))
abbrev W5:=E9 gj lf kx fm fh 10
lemma eR:(W6.take 16).all (W5)=AC:=by decide +kernel
lemma eS:((W6.drop 16).take 18).all (W5)=AC:=by decide +kernel
lemma eT:(W6.drop 34).all (W5)=AC:=by decide +kernel
lemma fV:W6.all (W5)=AC:=F5 eR (t0 eS eT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gW:Ea.all (gI 11)=AC:=F6 gj lf kx fm fh 8 Ea (by decide +kernel) fV
abbrev DP:=J j8
abbrev EA:=H CI
abbrev EO:=G CI
abbrev GW:=J CY
abbrev HD:=G EB
abbrev HG:=I ED
abbrev HV:=G EA
abbrev HW:=J EO
abbrev ID:=O HD
abbrev IH:=N HN
lemma Ei:Z gj dn 11:=o9 (e0 ey (O HV) (d7 (c7 GW (J (J DD))) (E (c8 (O (I EE)) (Y (O (I FD)) M0)) (E (c8 (O (I EE)) (d8 (O (G DL)) (E (a3 4063 H4) a5) (G (I q7)))) (E (c8 (O (I EE)) (Y (O (G FD)) Xu)) (E (c8 IH Ai) (E (c8 IH Aj) (E (c8 (O (I EE)) (Y (N (I FE)) M0)) (E (a3 2015 Xw) (E (c8 IH Gw) a5)))))))) q14) (d9 (N HW) (e0 fd (O (H EA)) (d7 (c7 GW (I (J DD))) (E Ye a5) (I (I q8))) (d9 (N HV) (e0 fj (O (I EA)) (d7 (c7 GW (H (I DD))) (E (c8 (O (J EB)) (o9 (e0 gp (O (G EY)) (d7 (c7 (I CY) (H (J DD))) (E Yf a5) (H (I q8))) (d9 (N (J EB)) (d7 (c7 (I CY) (I (I DD))) (E Yj a5) (G (H q8))))))) a5) (J (G q8))) (d9 (N (H EA)) (e0 4032 (O (J EA)) (d7 (c7 GW (G (I DD))) (E (c8 ID Ap) (E (c8 ID Ha) (E (c8 ID An) (E (a3 2045 m5) (E (c8 ID Aj) (E (c8 (N (J ED)) (Y (O (I EB)) Xu)) (E (c8 (N (J ED)) (Y (N (H EB)) M0)) (E (c8 (N (J ED)) (Y (O (H EB)) M0)) (E (a3 2045 (c0 (Y (N HD) (a9 Gr)))) a5))))))))) q16) (d9 (N (I EA)) (e0 63 (O (G EV)) (d7 (c7 GW (I (H DD))) (E (c8 (N HG) Gw) (E (c8 (O HG) Yl) (E (c8 (N HG) Ap) (E (c8 (O HG) M0) (E (c8 (O HG) Yk) (E (c8 (O HG) At) (E (c8 (N HG) Ai) (E (c8 (N HG) Ha) a5)))))))) q19) (d9 (N (J EA)) (d7 (c7 GW (J (G DD))) (E Gw (E Yc (E Ap (E (a3 2047 Ym) (E Ai (E Aj (E Ha (E An (E (a3 2047 m5) (E (a3 2047 n1) (E (a3 2047 L4) (E (a3 2047 Gv) (E (a3 2047 Ao) (E (a3 2047 Xx) (E (a3 2047 (c0 (Y (O (H ED)) (a9 l5)))) (E Gs (E Yn (E Hb (E (Y (N (J FH)) D4) (E (Y (O (J FH)) D4) (E (Y (N (I FH)) Rk) (E (Y (O (I FH)) Yb) (E (Y (N (H FH)) Rk) (E (d8 (N (J DP)) a5 (H (J q9))) (E (d8 (O (J DP)) a5 (G (J q9))) (E (a3 2047 Rl) (E (a3 2047 Rm) (E (a3 2047 Rn) (E (a3 2047 Ro) (E (a3 2047 (c0 (Y (O (J EV)) (a9 n1)))) (E (a3 2047 (c0 (Y (N (I EV)) (a9 n1)))) (E (a3 2047 Rp) (E (a3 2047 Rq) (E (a3 2047 Gu) (E (a3 2047 P9) a5))))))))))))))))))))))))))))))))))) gW)))))))))))
lemma Ej:Z oq dz 5:=Y (O HW) H7
lemma gX:a8 io wv 9633826 ia 32 34 8 [] Kf dz=AC:=by decide +kernel
lemma x9:Z io dz 8:=d8 (N (I DP)) (E Ej a5) gX
lemma Rs:Z la ee 8:=Y (N (I EO)) x9
lemma Rt:b3 14114165 7:=c0 (Y (O (I EO)) (a9 H5))
lemma Ru:b3 14159286 6:=c0 (Y (N (H EO)) (a9 m5))
lemma B0:b3 md 5:=k6 (O (I DP)) a5 (J (I q9))
lemma B1:b3 kg 5:=c0 (Y (O (H EO)) (a9 l4))
lemma K1:b3 nx 5:=c0 (Y (N (G EO)) (a9 l4))
lemma Q0:b3 ya 5:=k6 (N (H DP)) (E l5 a5) (I (I q9))
lemma Q1:b3 tq 6:=c0 (Y (O (G EO)) (a9 D5))
abbrev CT:=G b4
abbrev FI:=J CT
lemma W8:b3 wr 5:=c0 (Y (N (J FI)) (a9 l4))
lemma D0:b3 nt 5:=c0 (Y (O (J FI)) (a9 l4))
lemma gY:a8 jj wu 1115330 gq gr 0x238628a18a28a2 8 [] Ki U=AC:=by decide +kernel
lemma v8:b3 jj 8:=k6 (O (H DP)) (E B0 (E B1 (E K1 (E Q0 (E Q1 (E W8 (E D0 (E R9 (E l5 a5))))))))) gY
lemma Ek:b3 xo 6:=c0 (Y (N (I FI)) (a9 m5))
lemma F4:b3 io 6:=k6 (N (G DP)) (E B0 (E Gq a5)) (H (I q9))
lemma El:b3 tu 9:=k6 (O (G DP)) (E v8 (E Rt (E H5 (E Am (E Ru (E Ek (E F4 (E l5 (E n1 (E L4 (E Ya (E Q0 (E Gq a5))))))))))))) (G (I q9))
lemma Rv:b3 vj 7:=c0 (Y (O (I FI)) (a9 H5))
lemma Rw:b3 vk 6:=c0 (Y (N (H FI)) (a9 m5))
lemma Rx:b3 ms 6:=c0 (Y (O (H FI)) (a9 m5))
lemma gZ:a8 oy rn 52622986432 fe fw 0x8a59659648a28a1 9 [] Kl dn=AC:=by decide +kernel
abbrev DQ:=I j8
lemma Em:Z oy dn 9:=d8 (N (J DQ)) (E (a3 2047 Rv) (E (a3 2047 Ek) (E (a3 2047 Rw) (E (a3 2047 Rx) (E (a3 2047 Xv) (E (a3 2047 Al) (E (a3 2047 Go) (E (a3 2047 Gp) (E (a3 2047 R8) (E (a3 2047 (c0 (Y (N (G FI)) (a9 m5)))) a5)))))))))) gZ
lemma Ry:Z uo dl 4:=Y (O (G FI)) k4
abbrev FJ:=I CT
lemma W9:Z 1820 dl 4:=Y (N (J FJ)) k4
lemma X0:Z lg dl 7:=d8 (O (J DQ)) (E q1 (E k4 (E Ry (E W9 a5)))) (J (H q9))
lemma En:Z uj dl 4:=Y (N (H FJ)) k4
lemma Eo:Z ul dl 4:=Y (O (H FJ)) s0
lemma Rz:Z yy dl 4:=Y (N (G FJ)) s0
lemma X1:b3 xr 4:=k6 (N (I DQ)) a5 (I (H q9))
lemma hE:a8 jh kq 67175496 ll fv zo 9 [] Ko dl=AC:=by decide +kernel
lemma X2:Z jh dl 9:=d8 (O (I DQ)) (E q1 (E X0 (E (Y (O (J FJ)) k4) (E (Y (N (I FJ)) s0) (E (Y (O (I FJ)) s0) (E En (E Eo (E Rz (E Ry (E As (E W9 (E k4 (E (a3 4094 (c0 (Y (O (G FJ)) (a9 X1)))) a5))))))))))))) hE
abbrev FK:=H CT
lemma Q2:b3 jy 6:=c0 (Y (N (J FK)) (a9 F4))
lemma Ep:b3 lr 6:=c0 (Y (O (J FK)) (a9 F4))
lemma X3:b3 lq 6:=c0 (Y (N (I FK)) (a9 F4))
lemma hH:a8 gm kq rc fe xw 0x238e3822 10 [] Kp dl=AC:=by decide +kernel
lemma Sa:Z gm dl 10:=d8 (c7 (O EN) (I (G DD))) (E At (E X2 (E (a3 4094 Q2) (E (a3 4094 Ep) (E (a3 4094 X3) a5))))) hH
lemma Sb:Z lr ed 8:=Y (N (G FK)) x9
lemma X4:b3 s3 4:=c0 (Y (O (G FK)) (a9 l5))
lemma hJ:a8 rb 151048965 604113000 fk gl 0x8e38a1 8 [] Kt dn=AC:=by decide +kernel
lemma X5:Z rb dn 8:=d8 (O (H DQ)) (E (a3 2047 Q2) (E (d8 (N (H DQ)) (E (a3 2047 X4) a5) (J (G q9))) (E (a3 2047 Av) (E (a3 2047 X4) a5)))) hJ
abbrev FL:=G CT
lemma Sc:b3 ra 6:=c0 (Y (N (J FL)) (a9 m5))
lemma Sd:b3 yn 4:=c0 (Y (O (J FL)) (a9 l5))
lemma Se:Z yf dn 5:=Y (N (I FL)) Xy
abbrev gD:=l7 gm kq Ku dn
abbrev gJ:=z4 gm kq rc fe fv
abbrev Eb:=q0 fe fv zn 10 [63,4032,fj,fd] gm gD
abbrev Ds:=Eb.flatMap (fun s=>p6 gm fe fv 9 (AC,s))
abbrev Dc:=E9 gm kq rc fe fv 9
lemma eU:(Ds.take 35).all (Dc)=AC:=by decide +kernel
lemma eV:(Ds.drop 35).all (Dc)=AC:=by decide +kernel
lemma fW:Ds.all (Dc)=AC:=F5 eU eV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hQ:Eb.all (gJ 10)=AC:=F6 gm kq rc fe fv 7 Eb (by decide +kernel) fW
abbrev DE:=I f3
lemma X6:Z gm dn 10:=o9 (e0 fd (O (H EA)) (u6 [] (c8 (N (H FK)) (Y (O (I FK)) Sa))) (d9 (N (G FL)) (e0 fj (O (I EA)) (d7 (c7 (O EN) (H (G DD))) (E (Y (O (H FK)) x9) a5) (H (H q9))) (d9 (O (H FL)) (e0 4032 (O (J EA)) (d7 (c7 (O EN) (G (G DD))) (E Sb a5) (G (H q9))) (d9 (N (H FL)) (e0 63 (O (G EV)) (u6 [4032,fj,fd] (c8 (O HG) Sa)) (d9 (O (I FL)) (d7 (c7 (O EN) (J (J DE))) (E X5 (E (a3 2047 X3) (E (a3 2047 Ep) (E (a3 2047 Q2) (E (a3 2047 m5) (E (a3 2047 Sc) (E (a3 2047 X4) (E (a3 2047 Ao) (E (a3 2047 Sd) (E Xz (E Se (E (a3 2047 L4) (E (a3 2047 Gv) a5))))))))))))) hQ)))))))))
abbrev gE:=l7 kc jp Kv dn
abbrev gK:=z4 kc jp va ga fv
abbrev Ec:=q0 ga fv zm 11 [] kc gE
abbrev Dt:=Ec.flatMap (fun s=>p6 kc ga fv 10 (AC,s))
abbrev Dd:=E9 kc jp va ga fv 10
lemma eW:(Dt.take 11).all (Dd)=AC:=by decide +kernel
lemma eX:(Dt.drop 11).all (Dd)=AC:=by decide +kernel
lemma fX:Dt.all (Dd)=AC:=F5 eW eX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hU:Ec.all (gK 11)=AC:=F6 kc jp va ga fv 8 Ec (by decide +kernel) fX
lemma Sf:Z kc dn 11:=d8 (N (G DQ)) (E (a3 2047 H4) (E (a3 2047 Rt) (E (a3 2047 Am) (E (a3 2047 Ru) (E (a3 2047 Gr) (E (a3 2047 El) (E Em (E (Y (O (G FL)) X6) (E (a3 2047 Ek) (E (a3 2047 L4) (E (a3 2047 n1) (E (a3 2047 Rw) (E (a3 2047 R8) a5))))))))))))) hU
abbrev CU:=J b5
abbrev FM:=J CU
lemma Eq:Z rv dn 11:=Y (N (J FM)) Sf
lemma Q3:Z ig dx 7:=d8 (O (G DQ)) (E H7 a5) (I (G q9))
lemma Sg:Z vn dz 5:=Y (N (G FM)) H7
abbrev DR:=H j8
lemma K2:Z jk dz 8:=d8 (N (J DR)) (E Ej (E Sg a5)) (G (G q9))
lemma hV:a8 ky 6447460373 52622983202 fe jg 0x9658a38a2 11 [] Kz dz=AC:=by decide +kernel
lemma Er:Z ky dz 11:=d8 (O (J DR)) (E (Y (N (H FM)) x9) (E x9 (E (c8 (O (G FM)) (Y (O (H FM)) At)) (E K2 (E Sg (E Ej a5)))))) hV
abbrev FN:=I CU
lemma Sh:Z mr ec 11:=Y (N (J FN)) Er
lemma Si:Z mq du 7:=Y (N (I FN)) Q3
lemma hW:a8 mo 4714451712 61807463488 fe jg 0x9649218a2 10 [] Lc du=AC:=by decide +kernel
abbrev FO:=H CU
lemma Sj:Z jr ed 8:=Y (N (H FO)) x9
lemma Sk:Z ux dn 11:=Y (O (H FO)) Sf
lemma hX:a8 gi kt kv fp gc 0x8e4864922861 13 [fj,fd,ey] Le ed=AC:=by decide +kernel
lemma Sl:Z gm eh 11:=Y (O (G FO)) Er
abbrev FP:=G CU
lemma Sm:b3 vc 6:=c0 (Y (O (H FP)) (a9 m5))
lemma X7:b3 s2 6:=c0 (Y (N (G FP)) (a9 m5))
lemma Es:b3 ui 6:=c0 (Y (O (G FP)) (a9 D5))
abbrev CR:=I b5
abbrev FQ:=J CR
lemma Et:b3 ug 6:=c0 (Y (N (J FQ)) (a9 H6))
lemma Q4:b3 re 5:=c0 (Y (O (J FQ)) (a9 l4))
lemma Eu:b3 uh 5:=c0 (Y (N (I FQ)) (a9 B0))
lemma Ev:b3 ue 5:=c0 (Y (O (I FQ)) (a9 B0))
lemma Q5:b3 od 8:=k6 (O (H DR)) (E Es (E Et (E H6 (E Q4 (E Eu (E Ev (E p8 (E (c0 (Y (N (H FQ)) (a9 D5))) (E (c0 (Y (O (H FQ)) (a9 l4))) (E (c0 (Y (N (G FQ)) (a9 B0))) a5)))))))))) (I (I r3))
abbrev EZ:=I CR
lemma Sn:b3 py 6:=c0 (Y (N (J EZ)) (a9 m5))
lemma So:b3 tk 9:=k6 (N (G DR)) (E Q5 (E Gu (E (c0 (Y (O (G FQ)) (a9 H5))) (E Ep (E X3 (E X7 (E Sn (E H6 a5)))))))) (H (I r3))
lemma Sp:b3 ye 9:=c0 (Y (N (I EZ)) (a9 El))
lemma Sq:Z vb dn 8:=Y (N (H EZ)) X5
abbrev FR:=H CR
lemma Q6:b3 ng 5:=c0 (Y (N (J FR)) (a9 l4))
lemma Ew:Z tg dl 4:=Y (O (J FR)) s0
abbrev DS:=G j8
lemma X8:Z nf dl 7:=d8 (N (J DS)) (E (a3 4094 Q6) (E Ew (E Eo a5))) (I (H r3))
lemma Sr:Z ij dl 5:=d8 (O (J DS)) (E Au a5) (H (H r3))
lemma Ss:Z ol dl 4:=Y (N (I FR)) k4
lemma Su:Z zd dl 4:=Y (O (I FR)) k4
lemma Sv:Z km dl 4:=Y (N (H FR)) s0
lemma hY:a8 fr iv wz fk fv zp 9 [] Ln dl=AC:=by decide +kernel
abbrev CX:=I c6
abbrev GX:=I CX
lemma H1:Z fr dl 9:=d8 (c7 (O GX) (G (I DE))) (E X8 (E (a3 4094 Q4) (E Sr (E Ss (E Au (E Hc (E Rz (E Ew (E Eo (E Su (E En (E Sv (E k4 a5))))))))))))) hY
lemma X9:Z xd dm 4:=Y (N (G FR)) k4
lemma Sw:Z tp dm 4:=Y (O (G FR)) k4
abbrev FT:=G CR
lemma Y0:Z wq dm 4:=Y (N (J FT)) k4
lemma hZ:a8 ir 4775956 3211274 fu kr 0x238e3 8 [] Lo dm=AC:=by decide +kernel
lemma y0:Z ir dm 8:=d8 (N (I DS)) (E X9 (E Sw (E Y0 a5))) hZ
lemma Sx:Z vv ea 8:=Y (O (J FT)) y0
lemma Ex:Z fr dq 9:=Y (N (H FT)) H1
lemma Ey:Z fr ds 9:=Y (O (H FT)) H1
lemma Sy:Z fr dp 9:=Y (N (G FT)) H1
abbrev CF:=H b5
abbrev EP:=J CF
lemma Sz:b3 wc 5:=c0 (Y (N (J EP)) (a9 l4))
lemma Q7:b3 nh 5:=c0 (Y (O (J EP)) (a9 l4))
lemma Ez:b3 tc 5:=c0 (Y (N (I EP)) (a9 l4))
lemma Fa:b3 td 5:=c0 (Y (O (I EP)) (a9 B0))
lemma Ta:b3 yz 5:=c0 (Y (O (H EP)) (a9 l4))
lemma iA:a8 fr iv wz fk gr 0x238e38e38e38e3 9 [63,4032,ey,fo,fg,ez,fb] Lq U=AC:=by decide +kernel
abbrev DY:=I CF
abbrev DZ:=H CF
abbrev HE:=J DZ
abbrev HH:=I DZ
abbrev HK:=G DY
abbrev HO:=H DY
abbrev HX:=G EP
abbrev IE:=N HE
abbrev II:=N HH
lemma Fb:b3 fr 9:=c0 (o9 (e0 fb II (u6 [] (Y (O (H FR)) H1)) (d9 (O HH) (e0 ez IE (u6 [fb] (Y (N (I FT)) (d8 (c7 (O GX) (J (H DE))) (E Sx a5) (G (H r3))))) (d9 (O HE) (e0 fg (N HK) (u6 [ez,fb] (Y (O (I FT)) H1)) (d9 (O HK) (e0 fo (N HO) (u6 [fg,ez,fb] Ex) (d9 (O HO) (e0 ey (N (I DY)) (u6 [fo,fg,ez,fb] Ey) (d9 (O (I DY)) (e0 4032 (N (J DY)) (u6 [ey,fo,fg,ez,fb] Sy) (d9 (O (J DY)) (e0 63 (N HX) (u6 [4032,ey,fo,fg,ez,fb] H1) (d9 (O HX) (d7 (c7 (O GX) (I (H DE))) (E (a9 (c0 (Y (O (G FT)) (a9 B0)))) (E (a9 Q6) (E (a9 Sz) (E (a9 Q7) (E (a9 Ez) (E (a9 Fa) (E (a9 Q4) (E (a9 (c0 (Y (N (H EP)) (a9 B0)))) (E (a9 Ta) a5))))))))) iA))))))))))))))))
lemma Fc:b3 sh 9:=c0 (Y (N (H DZ)) (a9 Fb))
lemma Tb:b3 vp 8:=c0 (Y (O (H DZ)) (a9 Q5))
lemma iB:a8 sg rk 25836979338 fc fw 0x9249238e3861860 10 [] Lr U=AC:=by decide +kernel
lemma Tc:b3 sg 10:=k6 (O (I DS)) (E Fc (E Q5 (E Tb (E (c0 (Y (N (G DZ)) (a9 v8))) (E Es (E Et (E H6 (E D6 (E Eu (E Ev a5)))))))))) iB
abbrev FU:=G CF
lemma Td:b3 jr 6:=c0 (Y (N (J FU)) (a9 F4))
lemma Fd:b3 la 6:=c0 (Y (O (J FU)) (a9 F4))
lemma Te:b3 vi 6:=c0 (Y (N (I FU)) (a9 m5))
lemma Tf:b3 vd 6:=c0 (Y (O (I FU)) (a9 m5))
lemma iC:a8 ft iv jl fe iy 0x238e38e38e1 10 [ey] Lv ea=AC:=by decide +kernel
abbrev CO:=G b5
abbrev FV:=J CO
lemma Tg:b3 ve 6:=c0 (Y (O (J FV)) (a9 m5))
lemma Th:b3 ym 6:=c0 (Y (N (I FV)) (a9 m5))
abbrev gF:=l7 ft iv Ma dn
abbrev gL:=z4 ft iv jl fe gy
abbrev Ed:=q0 fe gy rg 10 [63,4032,fd,ey] ft gF
abbrev Du:=Ed.flatMap (fun s=>p6 ft fe gy 9 (AC,s))
abbrev De:=E9 ft iv jl fe gy 9
lemma eY:(Du.take 38).all (De)=AC:=by decide +kernel
lemma eZ:(Du.drop 38).all (De)=AC:=by decide +kernel
lemma fY:Du.all (De)=AC:=F5 eY eZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iD:Ed.all (gL 10)=AC:=F6 ft iv jl fe gy 7 Ed (by decide +kernel) fY
abbrev DF:=H f3
abbrev EI:=H CO
abbrev FA:=H CX
abbrev FW:=I CO
lemma Fe:b3 ft 10:=c0 (o9 (e0 ey (N (I DY)) (e0 gp (O (G DZ)) (d7 (c7 FA (G (H DE))) (E Rs a5) (I (G r3))) (d9 (N (J EB)) (d7 (c7 FA (J (G DE))) (E Ey a5) (H (G r3))))) (d9 (N HW) (e0 fd (O (J EI)) (d7 (c7 FA (I (G DE))) (E Sx (E (a3 4079 Q2) (E (a3 4079 X7) (E (a3 4079 Td) (E (a3 4079 Fd) (E (a3 4079 Te) (E (a3 4079 Tf) a5))))))) iC) (d9 (N HV) (e0 4032 (N (J DY)) (e0 gp (N (H FU)) (d7 (c7 FA (H (G DE))) (E Sj a5) (G (G r3))) (d9 (O (H FU)) (d7 (c7 FA (G (G DE))) (E Sy a5) (J (J r4))))) (d9 (N (J EI)) (e0 63 (N HX) (e0 gp (O (G FU)) (d7 (c7 FA (J (J DF))) (E (Y (N (G FU)) x9) a5) (I (J r4))) (d9 (N (J FV)) (d7 (c7 FA (I (J DF))) (E H1 a5) (H (J r4))))) (d9 (O (G FW)) (e0 gp (O (H FW)) (d7 (c7 FA (H (J DF))) (E (a3 2047 Td) (E (a3 2047 Sm) (E (a3 2047 Tf) (E (a3 2047 Tg) (E (a3 2047 Te) (E (a3 2047 Fd) (E (a3 2047 X7) (E (a3 2047 Q2) (E (a3 2047 Th) (E (a3 2047 (c0 (Y (O (I FV)) (a9 n1)))) (E (a3 2047 Rm) (E (a3 2047 Sd) (E (a3 2047 Ao) (E (a3 2047 (c0 (Y (N (H FV)) (a9 l5)))) (E (a3 2047 Rq) (E (a3 2047 Rp) (E (a3 2047 (c0 (Y (O (H FV)) (a9 l5)))) (E (a3 2047 (c0 (Y (N (G FV)) (a9 l5)))) (E (a3 2047 (c0 (Y (O (G FV)) (a9 n1)))) (E (a3 2047 (c0 (Y (N (J FW)) (a9 n1)))) (E (a3 2047 (c0 (Y (O (J FW)) (a9 n1)))) (E (a3 2047 (c0 (Y (N (I FW)) (a9 n1)))) (E (a3 2047 (c0 (Y (O (I FW)) (a9 l5)))) (E (a3 2047 (c0 (Y (N (H FW)) (a9 l5)))) (E Ai (E An (E Hb a5))))))))))))))))))))))))))) iD) (d9 (N (G FW)) (d7 (c7 FA (G (J DF))) (E (a9 Fb) a5) (G (J r4))))))))))))))
abbrev HY:=I EI
lemma Ff:b3 ru 10:=c0 (Y (N HY) (a9 Fe))
abbrev gG:=l7 gi kt Md dn
abbrev gM:=z4 gi kt kv fp fs
abbrev Ee:=q0 fp fs kp 13 [63,4032,fj,fd,ey] gi gG
abbrev Dv:=Ee.flatMap (fun s=>p6 gi fp fs 12 (AC,s))
abbrev Df:=E9 gi kt kv fp fs 12
lemma fB:(Dv.take 12).all (Df)=AC:=by decide +kernel
lemma fC:(Dv.drop 12).all (Df)=AC:=by decide +kernel
lemma fZ:Dv.all (Df)=AC:=F5 fB fC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:Ee.all (gM 13)=AC:=F6 gi kt kv fp fs 10 Ee (by decide +kernel) fZ
abbrev FX:=G CO
abbrev GY:=J CX
lemma Y1:Z gi dn 13:=o9 (e0 ey (O HV) (d7 (c7 GY (I (J DE))) (E (c8 IH Ei) (E Rs (E (c8 IH Eq) (E (Y (O (J FM)) x9) (E (Y (N (I FM)) x9) (E (a3 2015 P9) (E (Y (O (I FM)) Q3) a5))))))) (H (G q9))) (d9 (N HW) (e0 fd (O (H EA)) (d7 (c7 GY (H (J DE))) (E Sh a5) (J (J r3))) (d9 (N HV) (e0 fj (O (I EA)) (d7 (c7 GY (G (J DE))) (E (Y (O (J FN)) x9) (E Yf (E (d8 (O (I DR)) (E Si (E (Y (O (I FN)) Q3) (E (Y (N (H FN)) K2) (E (Y (O (H FN)) H7) (E (Y (N (G FN)) H7) (E (Y (O (G FN)) (d8 (N (I DR)) a5 (I (J r3)))) a5)))))) hW) (E (Y (N (J FO)) K2) (E (Y (O (J FO)) K2) (E (Y (N (I FO)) K2) (E (Y (O (I FO)) K2) a5))))))) (H (J r3))) (d9 (N (H EA)) (e0 4032 (O (J EA)) (d7 (c7 GY (J (I DE))) (E (c8 ID Eq) (E (c8 ID Ei) (E (c8 ID X6) (E Sb (E Sj (E (c8 ID Sk) (E (Y (N (G FO)) x9) (E (a3 2045 P9) a5)))))))) hX) (d9 (N (I EA)) (e0 63 (O (G EV)) (d7 (c7 GY (I (I DE))) (E Sl a5) (G (J r3))) (d9 (N (J EA)) (d7 (c7 GY (I (I DF))) (E Gs (E X6 (E Ei (E (a3 2047 Sc) (E (a3 2047 P9) (E (a3 2047 X3) (E Yn (E Aj (E (Y (N (J FP)) Em) (E (Y (O (J FP)) Em) (E (Y (N (I FP)) X6) (E (Y (O (I FP)) (d8 (N (H DR)) (E (a3 2047 Am) a5) (J (I r3)))) (E (a3 2047 (c0 (Y (N (H FP)) (a9 H5)))) (E (a3 2047 Sm) (E (a3 2047 X7) (E (a3 2047 So) (E (a3 2047 (c0 (Y (O (J EZ)) (a9 So)))) (E (a3 2047 Sp) (E (a3 2047 (c0 (Y (O (I EZ)) (a9 El)))) (E (a3 2047 (c0 (o9 (e0 fj (O HY) (e0 gp (O (G EY)) (d7 (c7 (N GX) (H (I DE))) (E (d8 (O (G DR)) (E (c8 (O (G EZ)) Sq) (E Si (E (Y (O (H EZ)) Q3) (E (Y (N (G EZ)) H7) a5)))) (G (I r3))) a5) (J (H r3))) (d9 (N (J EB)) (d7 (c7 (N GX) (H (H DE))) (E (a3 4091 Tc) a5) (J (G r3))))) (d9 (N (H EI)) (d7 (c7 (N GX) (J (I DF))) (E (a9 Ff) a5) (J (I r4)))))))) (E (a3 2047 Fe) (E X5 (E (Y (O (H EI)) X5) (E (a3 2047 (c0 (Y (N (G EI)) (a9 F4)))) (E (a3 2047 p8) (E (a3 2047 R8) (E (a3 2047 D6) (E (a3 2047 Rl) (E (a3 2047 l5) (E Se (E (a3 2047 (c0 (Y (O (G EI)) (a9 l5)))) (E (a3 2047 X4) (E (a3 2047 (c0 (Y (N (J FX)) (a9 H5)))) (E (a3 2047 Rn) (E Eq (E Sk (E (a3 2047 Ff) (E Sq (E (a3 2047 H6) (E Hb (E (a3 2047 Sn) (E (a3 2047 (c0 (Y (O (J FX)) (a9 m5)))) (E (a3 2047 Tg) (E (a3 2047 Th) (E (a3 2047 Q0) (E (a3 2047 (c0 (Y (N (I FX)) (a9 Q0)))) (E (a3 2047 (c0 (Y (O (I FX)) (a9 l5)))) (E (a3 2047 (c0 (Y (N (H FX)) (a9 l5)))) (E (a3 2047 (c0 (Y (O (H FX)) (a9 l5)))) (E (a3 2047 (c0 (Y (N (G FX)) (a9 l5)))) (E (a3 2047 (c0 (Y (O (G FX)) (a9 X1)))) (E (a3 2047 n1) (E (a3 2047 Ro) a5))))))))))))))))))))))))))))))))))))))))))))))))))))) iE)))))))))))
abbrev CK:=J b6
abbrev FY:=I CK
lemma Q8:b3 tr 5:=c0 (Y (N (J FY)) (a9 p8))
lemma Ti:b3 og 5:=c0 (Y (O (J FY)) (a9 p8))
lemma Tj:Z yx dv 4:=Y (N (I FY)) k4
lemma Tk:Z ml ek 8:=d8 (N (H DS)) (E (a3 3575 Q8) (E (a3 3575 Ti) (E (c8 (O (I FY)) Tj) a5))) (I (I r4))
lemma Y2:Z ij dx 7:=d8 (O (H DS)) a5 (H (I r4))
lemma Fg:b3 pk 6:=k6 (N (G DS)) a5 (G (I r4))
lemma iF:a8 jm 6447170324 25772950666 gz gl 0x8e2861 10 [] Mh ei=AC:=by decide +kernel
abbrev FZ:=J CK
lemma Tl:Z gk ei 10:=Y (N (G FY)) (d8 (O (G DS)) (E (Y (O (G FZ)) x9) (E (Y (N (H FY)) Tk) (E (Y (O (H FY)) Y2) (E (a3 3551 Fg) a5)))) iF)
abbrev DT:=J j9
lemma Tm:Z oh eg 7:=d8 (N (J DT)) a5 (I (H r4))
lemma iG:a8 mj 184550149 67109066 fu 2080 2273 9 [] Mk eg=AC:=by decide +kernel
lemma K3:Z mj eg 9:=d8 (O (J DT)) (E Tm (E (a3 3567 Q4) a5)) iG
lemma Tn:Z xe eu 9:=Y (O (G FY)) K3
abbrev EK:=H CK
lemma To:Z vx et 9:=Y (N (J EK)) K3
lemma Y3:Z pp dq 4:=Y (N (I EK)) g1
lemma Y4:Z ln dq 4:=Y (O (I EK)) k4
lemma Y5:Z kz dq 4:=Y (N (H EK)) k4
lemma Fh:Z tj ds 4:=Y (O (H EK)) L9
abbrev HP:=G EK
lemma Tp:Z ly ds 6:=Y (N HP) y4
abbrev EJ:=G CK
abbrev HL:=J EJ
abbrev IF:=N HL
abbrev IJ:=O HP
lemma Tq:Z sq ef 8:=d8 (N (I DT)) (E (c8 IJ Y3) (E (c8 IJ Y4) (E (c8 IJ Y5) (E (c8 IF Fh) (E (c8 IF Tp) a5))))) (J (G r4))
lemma Fi:Z jo dq 6:=Y (O HL) y4
lemma Tr:Z kz ds 4:=Y (N (I EJ)) s0
lemma Ts:Z km dq 4:=Y (O (I EJ)) k4
lemma Tt:Z ij ef 7:=Y (N (H EJ)) Y2
lemma Tu:b3 we 6:=c0 (Y (O (H EJ)) (a9 H6))
lemma Fj:Z lz ds 7:=Y (N (G EJ)) X8
lemma iH:a8 gn rm rh fe ja 0x239258e69a69a48a2 11 [fg,ez,fb] Mo ef=AC:=by decide +kernel
lemma Q9:b3 kl 5:=c0 (Y (O (G EJ)) (a9 l4))
lemma y3:b3 lj 7:=k6 (O (I DT)) (E Q9 (E K1 (E Q8 (E L6 a5)))) (I (G r4))
abbrev CV:=I b6
abbrev GA:=J CV
lemma K4:b3 sx 7:=c0 (Y (N (J GA)) (a9 y3))
lemma R0:b3 mb 5:=c0 (Y (O (J GA)) (a9 l4))
lemma Tv:b3 ns 5:=c0 (Y (N (I GA)) (a9 p8))
lemma Tw:b3 6922266 5:=c0 (Y (O (I GA)) (a9 l4))
lemma iI:a8 il 4776724 3212426 fk ja 0x249248e38e38e38a1 9 [] Mq dl=AC:=by decide +kernel
abbrev GB:=G CX
lemma R1:Z il dl 9:=d8 (c7 (O GB) (H (H DF))) (E (a3 4094 K4) (E y4 (E (a3 4094 W8) (E (a3 4094 Q8) (E (a3 4094 R0) (E (a3 4094 Tv) (E (a3 4094 Tw) (E (a3 4094 B0) (E W9 (E g1 (E L9 a5))))))))))) iI
lemma Tx:Z og dl 6:=Y (O (H GA)) y4
lemma Fk:b3 sp 6:=c0 (Y (N (G GA)) (a9 F4))
lemma iJ:a8 gu xi wy fk zf ze 9 [] Ms dl=AC:=by decide +kernel
abbrev CL:=H c6
abbrev GC:=I CV
lemma Y6:Z gu dl 9:=d8 (c7 (J CL) (G (H DF))) (E (d8 (N (H DT)) (E Tx a5) (H (G r4))) (E Tx (E (a3 4094 Fk) (E (a3 4094 Q6) (E (a3 4094 Q7) (E (a3 4094 Fa) (E Ss (E Ew (E Su (E En (E Sv (E (Y (O (G GA)) k4) (E (Y (N (J GC)) s0) (E (Y (O (J GC)) s0) a5)))))))))))))) iJ
lemma iK:a8 ss 2148270593 9665773770 fu kr 0x22861 8 [] Mt dv=AC:=by decide +kernel
lemma Ty:Z ss dv 8:=d8 (O (H DT)) (E (Y (O (I GC)) y4) (E (Y (N (H GC)) y4) (E (Y (O (H GC)) Sr) a5))) iK
lemma Tz:b3 nj 5:=c0 (Y (O (G GC)) (a9 p8))
abbrev GE:=H CV
lemma Ua:Z wf dq 4:=Y (N (J GE)) g1
lemma Fl:b3 845 3:=k6 (N (G DT)) a5 (I (J r5))
lemma iL:a8 gk ti oi gz gr 0x259249238e38a1 9 [] Mx dq=AC:=by decide +kernel
abbrev ES:=I CL
lemma Ub:Z gk dq 9:=d8 (c7 (N ES) (H (G DF))) (E (a3 4031 y3) (E Fi (E (a3 4031 K1) (E (a3 4031 L6) (E (a3 4031 Tz) (E Y3 (E Ua (E Y5 (E (a3 4031 Fl) a5))))))))) iL
lemma Uc:Z gk dw 9:=Y (O (J GE)) Ub
lemma Ud:b3 nd 7:=c0 (Y (N (I GE)) (a9 y3))
lemma Ue:b3 xg 5:=c0 (Y (O (I GE)) (a9 B0))
lemma R2:b3 oj 5:=c0 (Y (N (H GE)) (a9 l4))
lemma Uf:b3 jo 5:=c0 (Y (O (H GE)) (a9 p8))
lemma iM:a8 gk ti oi gz 0x820820820820820820 0x8e58e38e38e38e2861 9 [fo,fg,ez,fb] My U=AC:=by decide +kernel
lemma Y7:b3 gk 9:=c0 (o9 (e0 fb II (u6 [] (d8 (c7 (N ES) (J (G DF))) (E Ty a5) (G (G r4)))) (d9 (O HH) (e0 ez IE (d7 (c7 (N ES) (I (G DF))) (E (Y (N (G GC)) y0) a5) (J (J r5))) (d9 (O HE) (e0 fg (N HK) (u6 [ez,fb] Uc) (d9 (O HK) (e0 fo (N HO) (u6 [fg,ez,fb] Ub) (d9 (O HO) (d7 (c7 (N ES) (G (G DF))) (E (a9 Ud) (E (a9 y3) (E (a9 Fk) (E (a9 K1) (E (a9 L6) (E (a9 Q8) (E (a9 Q9) (E (a9 Tz) (E (a9 Ue) (E (a9 R2) (E (a9 Fl) (E (a9 Uf) a5)))))))))))) iM))))))))))
lemma iN:a8 gn rm rh fe ub ua 11 [fo,fg,ez,fb] Mz ds=AC:=by decide +kernel
abbrev CP:=H b6
abbrev DG:=G f3
abbrev GF:=J CP
abbrev GG:=G CV
lemma R3:Z gn ds 11:=o9 (e0 fb (N (J GF)) (d7 (c7 (N GB) (H (I DF))) (E Tl a5) (J (H r4))) (d9 (O HH) (e0 ez (O (G GG)) (d7 (c7 (N GB) (G (I DF))) (E Tn a5) (H (H r4))) (d9 (O HE) (e0 fg (N (G GG)) (d7 (c7 (N GB) (J (H DF))) (E To a5) (G (H r4))) (d9 (O HK) (e0 fo (O (H GG)) (d7 (c7 (N GB) (I (H DF))) (E (Y (O (J EK)) Tk) (E Tq (E (c8 IJ Fi) (E (c8 IF Fh) (E (c8 IJ Y4) (E (c8 IF Tr) (E (c8 IJ Ts) (E Tt (E (a3 3999 Ez) (E (a3 3999 Tu) (E (c8 IF Fj) a5))))))))))) iH) (d9 (O HO) (d7 (c7 (N GB) (J (J DG))) (E (Y (N (H GA)) R1) (E (Y (N (I GC)) Y6) (E Ey (E (a3 4063 Y7) (E Fj (E (Y (N (G GE)) g1) (E (Y (O (G GE)) s0) (E (Y (N (J GG)) s0) (E (Y (O (J GG)) k4) (E Fh (E (Y (N (I GG)) s0) (E Tr (E (Y (O (I GG)) s0) (E (Y (N (H GG)) s0) (E (a3 4063 Q6) (E (a3 4063 Uf) (E (a3 4063 Ez) (E (a3 4063 R2) (E (a3 4063 Tu) a5))))))))))))))))))) iN)))))))))
lemma Ug:Z kl dp 6:=Y (N (H GF)) q1
lemma Y8:Z ww dp 4:=Y (O (H GF)) s0
lemma Fm:Z 845 dp 4:=Y (N (G GF)) k4
lemma D1:Z iu dp 8:=d8 (O (G DT)) (E Ug (E Y8 (E Fm (E (Y (O (G GF)) q1) a5)))) (H (J r5))
abbrev GH:=I CP
lemma Fn:Z li dt 8:=Y (N (J GH)) D1
lemma Fo:Z kg dt 6:=Y (O (J GH)) q1
lemma iO:a8 jj wu 1115330 gq kr 0x228a0 9 [] Nb dt=AC:=by decide +kernel
abbrev DU:=I j9
lemma Uh:Z jj dt 9:=d8 (N (J DU)) (E Fn (E Fo (E (Y (N (I GH)) q1) a5))) iO
lemma Fp:Z sn dt 6:=Y (N (H GH)) q1
lemma Fq:Z pl dt 7:=d8 (O (J DU)) (E Fp a5) (G (J r5))
lemma iP:a8 jc rn vu fk gl 0x8628a1 9 [] Nd dt=AC:=by decide +kernel
lemma iQ:a8 gg jp lx fc fw 0x8e49238a28618a1 11 [] Ng dt=AC:=by decide +kernel
abbrev HQ:=O ES
lemma K5:Z gg dt 11:=d8 (c7 HQ (I (J DG))) (E Uh (E Fn (E (Y (O (I GH)) X2) (E (d8 (N (I DU)) (E Fq (E Fo (E Fp (E (Y (O (H GH)) X0) a5)))) iP) (E (Y (N (G GH)) D1) (E (Y (O (G GH)) D1) (E Fq (E Fo (E Fp (E (d8 (O (I DU)) (E (a3 4087 R2) a5) (J (I r5))) a5)))))))))) iQ
abbrev EW:=H CP
lemma K6:Z lw ea 11:=Y (N (J EW)) K5
lemma Y9:Z ir dr 8:=Y (O (I EW)) D1
lemma Ui:Z rj dt 6:=Y (N (H EW)) q1
lemma Fr:Z zg dr 4:=Y (N (G EW)) L9
lemma iR:a8 il 4776724 3212426 fk iy 0x259238e2861 10 [] Nh er=AC:=by decide +kernel
abbrev FB:=G CP
lemma Uj:Z il er 10:=d8 (c7 (O GB) (H (J DG))) (E (c8 (O (G EW)) Y9) (E (c8 (N (J FB)) Fn) (E (a3 3063 K4) (E (c8 (N (J FB)) Ui) (E (c8 (O (G EW)) (Y (O (H EW)) q1)) (E (a3 3063 Tv) (E (c8 (O (G EW)) Fr) a5))))))) iR
lemma Uk:Z 6656000 dm 4:=Y (N (I FB)) k4
lemma Z0:Z wt dm 4:=Y (O (I FB)) k4
lemma Ul:Z 5324820 dr 4:=Y (N (H FB)) k4
lemma Um:Z 4792338 dr 4:=Y (O (H FB)) k4
lemma Un:Z uo dr 4:=Y (N (G FB)) s0
lemma Fs:b3 rj 5:=c0 (Y (O (G FB)) (a9 l4))
abbrev CH:=G b6
abbrev DX:=J CH
abbrev HM:=J DX
abbrev IG:=N HM
lemma Ft:Z kl dx 7:=d8 (N (H DU)) (E (c8 IG Y8) (E (c8 IG Fm) a5)) (H (I r5))
lemma Fu:Z me dr 7:=d8 (O (H DU)) (E (a3 3071 p8) a5) (G (I r5))
lemma iS:a8 fx kh kn fc fv zr 11 [fq] Nl ej=AC:=by decide +kernel
abbrev HR:=H DX
lemma Uo:b3 6555200 3:=c0 (Y (O HR) (a9 (k6 (N (G DU)) a5 (J (H r5)))))
lemma Up:Z li dp 7:=Y (N (G DX)) X8
lemma Fv:Z s8 dp 4:=Y (O (G DX)) s0
abbrev EL:=I CH
lemma Fw:Z 1820 dp 4:=Y (N (J EL)) k4
lemma Uq:b3 mw 5:=c0 (Y (N (H EL)) (a9 p8))
lemma iT:a8 lu 6447227648 25773016192 fk gl 0x8e38a2 9 [] Nn dp=AC:=by decide +kernel
lemma Ur:Z ri dr 9:=Y (O (H EL)) (d8 (O (G DU)) (E (Y (N (I EL)) q1) (E (Y (O (I EL)) y4) (E (a3 4093 D0) (E (a3 4093 Uq) a5)))) iT)
lemma iU:a8 fx kh kn fc ja 0x218e59659a69a38e7 11 [fj,fq] No ep=AC:=by decide +kernel
abbrev GI:=H CH
lemma Us:Z yw dp 6:=Y (O (J GI)) q1
abbrev DV:=H j9
lemma Ut:Z mi en 10:=d8 (O (J DV)) (E (d8 (N (J DV)) a5 (I (H r5))) (E (Y (N (J GI)) Tm) (E (c8 (N (I GI)) Us) a5))) (H (H r5))
lemma Uu:Z il ev 10:=Y (O (I GI)) Ut
lemma Uv:Z ou dp 6:=Y (N (H GI)) q1
lemma iV:a8 ic 4510485 3212360 gq gc 0x9249248e38a2 9 [] Ns dp=AC:=by decide +kernel
abbrev EQ:=G CL
lemma Z1:Z ic dp 9:=d8 (c7 (N EQ) (G (I DG))) (E Ug (E Uv (E (a3 4093 B1) (E (a3 4093 l4) (E Y8 (E Fm (E Fw (E Fv a5)))))))) iV
abbrev FC:=G CH
lemma Z2:b3 rl 5:=c0 (Y (N (H FC)) (a9 l4))
lemma iW:a8 fx kh kn fc tz tx 11 [63,4032,fj,fq] Nt dr=AC:=by decide +kernel
abbrev CM:=J b8
abbrev EF:=H CL
abbrev ET:=J CM
abbrev HB:=I DX
abbrev HS:=G EL
abbrev IC:=O HB
abbrev IK:=N HR
lemma R4:Z fx dr 11:=o9 (e0 fq (O (I ET)) (d7 (c7 EF (G (J DG))) (E Uj a5) (I (I r5))) (d9 (N (H ET)) (e0 fj (O (J ET)) (d7 (c7 EF (J (I DG))) (E (a3 3067 v8) (E (c8 IC Uk) (E (c8 IC Y0) (E (c8 IC Z0) (E (c8 IK Ul) (E (c8 IK Um) (E (c8 IK Un) (E (c8 IC X9) (E (a3 3067 Fs) (E (Y (O HM) Ft) (E (Y (N HB) Tq) (E (c8 IC Gz) (E (c8 IK Fu) a5))))))))))))) iS) (d9 (N (I ET)) (e0 4032 (O (G FC)) (d7 (c7 EF (I (I DG))) (E (a3 3069 Uo) (E (c8 (N HS) Up) (E (c8 (O HS) Fu) (E (c8 (O HS) Fr) (E (c8 (N HS) Fv) (E (c8 (N HS) Fw) (E (a3 3069 Fs) (E (a3 3069 D0) (E (a3 3069 B1) (E (Y (O (J EL)) Ft) (E (c8 (O HS) Ur) a5))))))))))) iU) (d9 (N (J ET)) (e0 63 (O (H FC)) (d7 (c7 EF (H (I DG))) (E Uu a5) (G (H r5))) (d9 (N (G FC)) (d7 (c7 EF (J (H DG))) (E Y9 (E (Y (O (H GI)) Z1) (E Ur (E (Y (N (G GI)) q1) (E (a3 3071 K4) (E Fu (E (a3 3071 v8) (E (Y (O (G GI)) L9) (E Fr (E (Y (N (J FC)) s0) (E Ul (E (Y (O (J FC)) k4) (E Um (E Un (E (Y (N (I FC)) s0) (E (Y (O (I FC)) s0) (E (a3 3071 Z2) (E (a3 3071 D0) (E (a3 3071 B1) (E (a3 3071 l4) a5)))))))))))))))))))) iW)))))))))
lemma iX:a8 vq xj 26846757952 gz gl 0x8e38e2 10 [] Nu ek=AC:=by decide +kernel
abbrev GJ:=H CM
lemma Uw:Z tn dm 7:=Y (O (J GJ)) X0
lemma Fx:Z rr dm 4:=Y (N (I GJ)) k4
lemma iY:a8 tm 5042197 3211274 rt jg 0x924924860 9 [] Nw dm=AC:=by decide +kernel
lemma Z3:Z tm dm 9:=d8 (N (H DV)) (E y0 (E Uw (E Ar (E Fx (E Uk (E Z0 a5)))))) iY
lemma iZ:a8 il 4776724 3212426 fk fw 0x8e39249249218a2 9 [] Nx dp=AC:=by decide +kernel
lemma Fy:Z il dp 9:=d8 (c7 (O GB) (I (H DG))) (E Uv (E (Y (O (I GJ)) y4) (E Up (E Fv (E (Y (N (H GJ)) s0) (E (Y (O (H GJ)) g1) (E (Y (N (G GJ)) s0) (E Fw (E (a3 4093 Q8) (E (a3 4093 p8) a5)))))))))) iZ
lemma Z4:Z il dv 9:=Y (O (G GJ)) Fy
abbrev EM:=G CM
lemma Ux:Z ic dv 9:=Y (N (J EM)) Z1
lemma jA:a8 um 185336321 2097354 fu 32 35 8 [] Ny eg=AC:=by decide +kernel
lemma Uy:Z um eg 8:=d8 (O (H DV)) (E (c8 (O (J EM)) Tj) a5) jA
abbrev HT:=H EM
lemma Uz:Z fx el 11:=d8 (c7 EF (H (H DG))) (E (c8 (N HT) Z3) (E (c8 (O HT) Z4) (E (c8 (O HT) Ux) (E (c8 (N HT) Sw) (E (c8 (N HT) Fx) (E (Y (N (I EM)) Uy) (E (c8 (O HT) (d8 (N (G DV)) (E (a3 3583 l4) a5) (I (G r5)))) (E (c8 (O HT) (Y (O (I EM)) Fq)) a5)))))))) (H (G r5))
abbrev CN:=I b8
abbrev GK:=J CN
lemma Z5:Z gn dl 11:=Y (N (J GK)) R3
lemma K7:b3 jm 9:=c0 (Y (O (I GK)) (a9 Y7))
lemma Va:Z mi dv 9:=Y (N (H GK)) R1
lemma jB:a8 ic 4510485 3212360 gq fw 0x9249249238e28a1 9 [] Ob dl=AC:=by decide +kernel
lemma R5:Z ic dl 9:=d8 (c7 (N EQ) (G (H DG))) (E X0 (E q1 (E (a3 4094 Q1) (E (a3 4094 Q9) (E (a3 4094 R0) (E As (E W9 (E s0 (E L9 (E k4 a5)))))))))) jB
lemma Vb:Z rd dv 9:=Y (O (H GK)) R5
lemma Z6:b3 ph 7:=c0 (Y (N (G GK)) (a9 y3))
lemma Vc:Z iu dq 8:=Y (O (G GK)) y0
abbrev GM:=I CN
lemma Vd:b3 ly 5:=c0 (Y (N (J GM)) (a9 p8))
lemma Fz:Z pn dq 9:=d8 (O (G DV)) (E Vc (E Fi (E (a3 4031 Q7) (E (a3 4031 Sz) (E (a3 4031 Vd) (E Y3 (E Y4 (E Y5 a5)))))))) (G (G r5))
lemma Ve:Z lv dr 9:=Y (O (J GM)) Fz
lemma Vf:Z lv dy 9:=Y (N (I GM)) Fz
abbrev DW:=G j9
lemma K8:Z ko dm 7:=d8 (N (J DW)) (E S0 a5) (H (J r6))
lemma jC:a8 gu xi wy fk gc 0x8649249248e3 9 [] Og dq=AC:=by decide +kernel
lemma Z7:Z gu dq 9:=d8 (c7 (J CL) (H (G DG))) (E (a3 4031 Q7) (E (a3 4031 Vd) (E Y3 (E Ua (E Y4 (E Y5 (E Ts (E (Y (O (I GM)) K8) a5)))))))) jC
lemma Vg:Z jf dw 9:=Y (N (H GM)) Z7
lemma jD:a8 gu xi wy fk gl 0x8a28a1 8 [] On U=AC:=by decide +kernel
abbrev DH:=J f4
lemma Ga:b3 gu 8:=k6 (c7 (J CL) (I (I DH))) (E Fk (E Q6 (E Q7 (E Fa a5)))) jD
abbrev GN:=H CN
lemma Vh:b3 yo 8:=c0 (Y (O (I GN)) (a9 Q5))
lemma Gb:b3 sj 7:=c0 (Y (N (H GN)) (a9 y3))
lemma jE:a8 fz ku kf fc gc 0x8618a4924861 10 [63,fj,fq,fd,ey,fg,ez,fa] Oo U=AC:=by decide +kernel
abbrev EC:=G CN
abbrev HC:=G EC
abbrev HI:=O EQ
abbrev IL:=O HC
lemma Gc:b3 fz 10:=c0 (o9 (e0 fa (N HC) (d7 (c7 HI (J (G DG))) (E Ve a5) (J (J r6))) (d9 IL (e0 ez IE (d7 (c7 HI (I (G DG))) (E Vf a5) (I (J r6))) (d9 (O (H EC)) (e0 fg (N HK) (d7 (c7 HI (G (G DG))) (E Vg (E (Y (O (H GM)) Z7) a5)) (G (J r6))) (d9 (N (H EC)) (e0 ey (N (I DY)) (d7 (c7 HI (J (J DH))) (E (Y (N (G GM)) Y6) a5) (J (I r6))) (d9 (O (I EC)) (e0 fd (O (J EI)) (d7 (c7 HI (I (J DH))) (E (Y (O (G GM)) y0) a5) (I (I r6))) (d9 (N (I EC)) (e0 fq (N (J EC)) (d7 (c7 HI (H (J DH))) (E (Y (N (J GN)) Y6) a5) (H (I r6))) (d9 (O (J EC)) (e0 fj (O HY) (d7 (c7 HI (G (J DH))) (E y0 a5) (G (I r6))) (d9 (O (G GN)) (e0 63 (N HX) (d7 (c7 HI (J (I DH))) (E (Y (O (J GN)) Y6) a5) (J (H r6))) (d9 (N (G GN)) (d7 (c7 HI (H (I DH))) (E (a9 (c0 (Y (N (I GN)) (a9 Ga)))) (E (a9 Vh) (E (a9 Ti) (E (a9 Eu) (E (a9 D6) (E (a9 Gb) (E (a9 (c0 (Y (O (H GN)) (a9 Ga)))) (E (a9 Tb) a5)))))))) jE))))))))))))))))))
lemma jF:a8 gf ji ld fk jg 0x9229248e3 9 [] Op dw=AC:=by decide +kernel
abbrev CW:=H b8
abbrev GO:=J CW
lemma Vi:Z gv dw 10:=d8 (c7 (I CY) (J (H DH))) (E (d8 (c7 HJ (G (I DH))) (E (a3 3967 D6) (E (a3 3967 p8) (E (Y (O (J GO)) k4) (E (a3 3967 l5) (E (Y (N (I GO)) q1) (E (Y (O (I GO)) g1) a5)))))) jF) a5) (I (H r6))
abbrev Jw:=l7 c4 ib Os dv
abbrev gN:=z4 c4 ib jz ff fw
abbrev jZ:List h8:=[⟨0,Nat.sub 0x8e49239a4924925 (g0 Jw),Jw⟩]
lemma jG:jZ.all (gN 14)=AC:=by decide +kernel
abbrev GP:=I CW
lemma Vj:Z ir em 9:=Y (N (I GP)) K3
lemma Z8:Z js dp 11:=Y (N (H GP)) R4
abbrev GQ:=H CW
lemma Vk:Z vr dy 8:=Y (O (J GQ)) y0
lemma Z9:Z li dy 8:=Y (N (I GQ)) y0
lemma Vl:Z il dw 9:=Y (O (I GQ)) R1
lemma Aa:Z ic dq 9:=Y (N (H GQ)) R5
lemma Vm:Z oe dp 9:=d8 (O (J DW)) (E D1 (E (a3 4093 y3) (E Us (E (a3 4093 K1) (E (a3 4093 L6) (E (a3 4093 Q4) (E (a3 4093 Ta) a5))))))) (H (J r7))
lemma Ab:b3 wp 7:=c0 (Y (N (G GQ)) (a9 y3))
lemma Vn:b3 3461965 6:=c0 (Y (O (G GQ)) (a9 D5))
abbrev GR:=G CW
lemma Vo:b3 6656025 4:=c0 (Y (N (J GR)) (a9 X1))
abbrev DI:=I f4
lemma R6:b3 ic 8:=k6 (c7 (N EQ) (G (J DI))) (E Q1 (E Vn (E D5 (E B1 (E Q9 (E R0 (E Z2 (E l4 (E Vo (E X1 (E Fl a5))))))))))) (J (I r7))
lemma jH:a8 fx kh kn fc gr 0x229249258618a2 10 [63,4032,fj,fq,fo,fg,ez,fb,fa] Pe U=AC:=by decide +kernel
lemma Ac:b3 fx 10:=c0 (o9 (e0 fq (N (J EC)) (d7 (c7 EF (H (H DH))) (E Uh (E (a3 4087 K4) (E (a3 4087 y3) (E Ui (E (a3 4087 Q9) (E (a3 4087 R0) (E (a3 4087 Tw) (E (a3 4087 l4) a5)))))))) (H (H r6))) (d9 (N (H ET)) (e0 fj (O HY) (d7 (c7 EF (G (H DH))) (E Z3 a5) (G (H r6))) (d9 (N (I ET)) (e0 4032 (N (J DY)) (d7 (c7 EF (J (G DH))) (E Fy (E Z1 a5)) (J (G r6))) (d9 (N (J ET)) (e0 63 (N HX) (d7 (c7 EF (I (G DH))) (E R1 (E R5 a5)) (I (G r6))) (d9 (N (G FC)) (e0 fb II (d7 (c7 EF (H (G DH))) (E Z4 a5) (H (G r6))) (d9 (O (H GR)) (e0 ez IE (d7 (c7 EF (G (G DH))) (E Z9 a5) (G (G r6))) (d9 (N (H GR)) (e0 fg (N HK) (d7 (c7 EF (J (J DI))) (E Vl a5) (J (J r7))) (d9 (O (I GR)) (e0 fo (N HO) (d7 (c7 EF (I (J DI))) (E Aa a5) (I (J r7))) (d9 (N (I GR)) (e0 fa (N HC) (d7 (c7 EF (H (J DI))) (E (Y (O (H GQ)) Vm) a5) (G (J r7))) (d9 (O (J GR)) (d7 (c7 EF (J (I DI))) (E (a9 Ab) (E (a9 y3) (E (a9 R6) (E (a9 v8) (E (a9 l5) (E (a9 R0) (E (a9 B1) (E (a9 l4) (E (a9 K4) a5))))))))) jH))))))))))))))))))))
lemma Gd:b3 js 10:=c0 (Y (N (G GR)) (a9 Ac))
lemma Vp:Z mz dy 8:=Y (O (G GR)) y0
abbrev Jx:=l7 c4 ib Pf dy
abbrev gO:=z4 c4 ib jz ff jg
abbrev kA:List h8:=[⟨0,Nat.sub 0x9249658e5 (g0 Jx),Jx⟩]
lemma jI:kA.all (gO 14)=AC:=by decide +kernel
abbrev CJ:=G b8
abbrev GS:=I CJ
lemma Vq:Z ix dw 9:=Y (N (G GS)) X2
abbrev Jy:=l7 c4 ib Pg dw
abbrev gP:=z4 c4 ib jz ff fw
abbrev kB:List h8:=[⟨0,Nat.sub 0x9249248e38e38e3 (g0 Jy),Jy⟩]
lemma jJ:kB.all (gP 14)=AC:=by decide +kernel
abbrev ER:=H CJ
lemma Ge:Z lp dq 4:=Y (O (H ER)) k4
lemma Vr:Z tf eb 7:=d8 (N (I DW)) (E (c8 (N (G ER)) Ge) a5) (I (I r7))
lemma Vs:Z 1331520 dq 4:=Y (O (G ER)) k4
lemma jK:a8 te 6443266309 1074790594 rt gl 0x9248a1 9 [] Pi eb=AC:=by decide +kernel
lemma Vt:Z te eb 9:=d8 (O (I DW)) (E Vr (E (a3 4027 R9) (E (c8 (N (G ER)) Ge) (E (c8 (N (G ER)) Vs) a5)))) jK
lemma jL:a8 it rq mh ia 0 0 8 [] Pj eb=AC:=by decide +kernel
lemma Vu:Z it eb 8:=d8 (c7 (H CY) (G (I DI))) a5 jL
lemma jM:a8 ni 2148315137 9665773578 fu 32 33 7 [] Pk dm=AC:=by decide +kernel
lemma Ad:Z ni dm 7:=d8 (N (H DW)) (E Aq a5) jM
abbrev EG:=G CJ
abbrev HZ:=J EG
lemma Vv:Z wd dm 7:=Y (N HZ) Ad
lemma Gf:Z sr dm 7:=Y (O (I EG)) K8
lemma jN:a8 so 6443299589 oi fc jg 0x8e38a18a1 11 [] Pm eb=AC:=by decide +kernel
lemma Vw:Z so eb 11:=d8 (N (G DW)) (E Vt (E Vu (E (d8 (O (H DW)) (E Vr (E (c8 (O HZ) Vv) (E (c8 (O HZ) Ad) (E (c8 (O HZ) Aq) a5)))) (H (I r7))) (E (Y (N (I EG)) Uy) (E (c8 (O HZ) Gf) (E (c8 (O HZ) K8) a5)))))) jN
lemma Vx:Z ks dp 7:=Y (O (H EG)) X8
lemma Vy:Z it dx 8:=d8 (c7 (H CY) (G (G DI))) (E Y2 a5) (H (G r7))
lemma jO:a8 gf ji ld fk gl 0x9238a2 9 [63,4032,fj,ey] Pw dq=AC:=by decide +kernel
abbrev DA:=J e5
abbrev DJ:=H f4
abbrev GZ:=I DA
abbrev HA:=J DA
abbrev IA:=G EG
lemma Vz:Z gf dq 9:=o9 (e0 ey (H GZ) (d7 (c7 HJ (I (G DI))) (E Tt a5) (J (G r7))) (d9 (N HW) (e0 fj (J GZ) (d7 (c7 HJ (H (G DI))) (E Vu a5) (I (G r7))) (d9 (I GZ) (e0 4032 (H HA) (d7 (c7 HJ (J (J DJ))) (E Vy a5) (G (G r7))) (d9 (G HA) (e0 63 (J HA) (u6 [4032,fj,ey] (c8 (O IA) Yl)) (d9 (I HA) (d7 (c7 HJ (I (J DJ))) (E (a3 4031 H4) (E (a3 4031 P8) (E (a3 4031 l4) (E Ge a5)))) jO)))))))))
lemma Wa:Z iu eo 9:=Y (G GZ) K3
lemma Wb:b3 yu 8:=c0 (Y (H (H DA)) (a9 v8))
lemma Gg:b3 si 8:=c0 (Y (G (H DA)) (a9 v8))
lemma Wc:b3 ri 8:=k6 (O (G DW)) (E Uo (E Z2 (E L6 (E l4 (E Ab (E Gt (E (c0 (Y (J (G DA)) (a9 D5))) (E Vo a5)))))))) (H (J r8))
lemma Ae:b3 pg 8:=c0 (Y (I (G DA)) (a9 Wc))
lemma Gh:Z jh dm 8:=d8 (J R7) (E (a3 4091 D5) (E (a3 4091 Ev) (E (a3 4091 l4) (E Fx a5)))) (G (J r8))
abbrev gH:=l7 gh ib Qb dq
abbrev gQ:=z4 gh ib ke fl je
abbrev Ef:=q0 fl je xz 13 [63,4032,fj,fq,fd,ey] gh gH
abbrev Dw:=Ef.flatMap (fun s=>p6 gh fl je 12 (AC,s))
abbrev Dg:=E9 gh ib ke fl je 12
lemma fD:(Dw.take 13).all (Dg)=AC:=by decide +kernel
lemma fE:(Dw.drop 13).all (Dg)=AC:=by decide +kernel
lemma gA:Dw.all (Dg)=AC:=F5 fD fE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:Ef.all (gQ 13)=AC:=F6 gh ib ke fl je 10 Ef (by decide +kernel) gA
abbrev CQ:=G c6
abbrev DB:=I e5
abbrev EU:=I CQ
abbrev HU:=N EU
lemma Wd:Z gh dq 13:=o9 (e0 ey (H GZ) (d7 (c7 HU (J (H DI))) (E (c8 IF R3) a5) (G (I r7))) (d9 (N HW) (e0 fd (J (I DB)) (d7 (c7 HU (I (H DI))) (E (c8 (N (I ER)) K6) a5) (J (H r7))) (d9 (N HV) (e0 fq (H (J DB)) (d7 (c7 HU (H (H DI))) (E (c8 (N (H ER)) K5) a5) (I (H r7))) (d9 (G (J DB)) (e0 fj (J GZ) (d7 (c7 HU (G (H DI))) (E Vw a5) (H (H r7))) (d9 (I (J DB)) (e0 4032 (H HA) (d7 (c7 HU (H (J DJ))) (E (c8 IG Z8) (E (a3 4029 Ac) (E (d8 (c7 HQ (J (G DI))) (E (a3 4029 v8) (E (c8 IG Vx) (E Q3 (E (a3 4029 B1) (E (a3 4029 R2) (E (c8 IG Y8) (E (c8 (N IA) Vs) a5))))))) (G (H r7))) (E (c8 (N IA) Vz) (E (c8 (N IA) Ex) (E (c8 (N IA) Aa) (E (c8 IG Vm) (E Vy (E Y2 (E (c8 IG Vx) a5)))))))))) (J (J r8))) (d9 (J (J DB)) (e0 63 (J HA) (d7 (c7 HU (G (J DJ))) (E Wa a5) (I (J r8))) (d9 (O (G (G DA))) (d7 (c7 HU (J (I DJ))) (E (a3 4031 Ac) (E Vz (E Ex (E (a3 4031 Y7) (E Aa (E Z7 (E Vc (E (Y (J (H DA)) Z3) (E (Y (I (H DA)) Fy) (E (a3 4031 Wb) (E (a3 4031 Gg) (E (a3 4031 Ae) (E (a3 4031 v8) (E (Y (H (G DA)) Gh) (E (Y (N (G (G DA))) Gh) a5))))))))))))))) jP)))))))))))))
lemma We:b3 lu 8:=c0 (Y (G (H DB)) (a9 Wc))
lemma jQ:a8 jc rn vu fk gl 0x8e38a2 8 [] Qf dm=AC:=by decide +kernel
lemma Af:Z jc dm 8:=d8 (I R7) (E (a3 4091 B1) (E (a3 4091 D0) (E Y0 (E Z0 a5)))) jQ
lemma jR:a8 vo 6447493888 26846758080 fe gr 0x249249248a2861 10 [] Qg dm=AC:=by decide +kernel
lemma Gi:Z ix dm 8:=Y (I (G DB)) Gh
lemma jS:a8 gg jp lx fc gr 0x259659238e1861 10 [] Qh ej=AC:=by decide +kernel
lemma Wf:Z gg dw 10:=d8 (c7 HQ (I (H DJ))) (E Vq (E (a3 3967 v8) (E (Y (H (G DB)) Af) (E (Y (N (G (G DB))) At) (E (a3 3967 K1) (E (a3 3967 W8) (E (a3 3967 D0) (E (a3 3967 R2) a5)))))))) (G (I r8))
lemma jT:a8 gg jp lx fc gc 0x8e1965965861 10 [fo,fg,ez,fa] Ql dm=AC:=by decide +kernel
abbrev CZ:=H e5
abbrev GV:=H CZ
lemma Wg:Z ic dm 9:=Y (J GV) R5
lemma jU:a8 im th sk fm wn wm 12 [ez,fb,fa] Qm dm=AC:=by decide +kernel
abbrev DC:=G e5
lemma Wh:b3 ml 7:=c0 (Y (J (J DC)) (a9 y3))
lemma Wi:Z yp dr 8:=Y (I (J DC)) y0
lemma jV:a8 iz uf xh fc fw 0x9248e38628a2861 10 [ez,fb,fa] Qq U=AC:=by decide +kernel
lemma jW:a8 fy kk ju gb gr 0x259248a48e38e2 11 [fo,ez,fb,fa] Rc ds=AC:=by decide +kernel
lemma Wj:b3 vz 7:=c0 (Y (J (H DC)) (a9 y3))
lemma jX:a8 fy kk ju gb fw 0x9249248e38e28a2 11 [63,4032,fj,fd,ey,fo,ez,fb,fa] Rh U=AC:=by decide +kernel
def Dj:List F:=[⟨63,0x3fffffffff0000000000000000000ffff,0x7003003800c003001c01c006007001800e001800e00c01c00000000000100440008020200401ce7,0x3fffffffff0000000000000000000e318,0x7003003800c003001c01c006007001800e001800e00c01ffffffffff0010044000802020040e318,0x7003003800c003001c01c006007001800e001800e00c01c00000000000100440008020200400000,ob,0,ob,0x1001040040041000041041040041041001041041041041041000⟩,⟨4032,0x1fffffc0000000000000000000000001fff0000,0x7801c01c00f001c00e00e003803801e00f000e007000000001c01e007002080841104004278f2008,0x1fffffc00000000000000000000000018700000,0x7801c01c00f001c00e00e003803801e00f000e0071fffffc01c01e00700208084110400438702008,0x7801c01c00f001c00e00e003803801e00f000e007000000001c01e00700208084110400420002008,ot,0,ot,0x1041001040040001040041041041040041041040041001041041⟩,⟨0x3f000,0xfffffffffffffe000000000000000000000000003fffe0000000,0x180060020030006003001000c00c000000000000000030060020060018000100002000c78c0004000,0xfffffffffffffe00000000000000000000000000338720000000,0x180060020030006003001000c00c0fffffffffffffe03006002006001800010000200338720004000,0x180060020030006003001000c00c00000000000000003006002006001800010000200000000004000,oa,0,oa,0x1001001041040041040001041040041041001041041001040000⟩,⟨0xfc0000,0x3fffffffff0000000000000000000000000000000000003fffc00000000000,0x6003801c00c003801c00000000000060030007003800c01801c01800e004000801ce3908008100100,0x3fffffffff000000000000000000000000000000000000231c400000000000,0x6003801c00c003801c03fffffffff060030007003800c01801c01800e00400080231c508008100100,0x6003801c00c003801c00000000000060030007003800c01801c01800e004000800000108008100100,np,0,np,0x40001001001041041041001040001041041000001041041041⟩,⟨0x3f000000,0xfffffffffffffc00000000000000000000000000000000000000000ffffc000000000000000,0x800c000000000000000060030030018004001800c0030020060020030008063318000010000200200,0xfffffffffffffc000000000000000000000000000000000000000009cce4000000000000000,0x800c00fffffffffffffc60030030018004001800c003002006002003000809cce4000010000200200,0x800c000000000000000060030030018004001800c0030020060020030008000000000010000200200,nr,0,nr,0x41040041001000000000000041041040041001040040001001⟩,⟨0xfc0000000,0xffffff0000000000000000000000000000000000000000000000000000fff00000000000000000000,0xe007003c00e003803c01c00e007801e007001c03c03803c01c00f3c84022004200110008010,0xffffff00000000000000000000000000000000000000000000000000000c300000000000000000000,0xffffffe007003c00e003803c01c00e007801e007001c03c03803c01c000c384022004200110008010,0xe007003c00e003803c01c00e007801e007001c03c03803c01c0000084022004200110008010,pw,0,pw,0x1041041001001041001040040041041041040041000040000041⟩,⟨0x41041041,0xfffc000001fff00000000007ffe000000000001fff0000003c007c001e000001f,0x8004204101040400008204080002020810202000040040080440200010400024004400120810018,0xfffc000001fff00000000007ffe000000000001fff000000180038000c0000007,0x80042041010404fffc820409fff20208102027ffe400400804403fff104000180038000c0810007,0x8004204101040400008204080002020810202000040040080440200010400000000000000810000,xy,0,xy,0x1041041041041041041041041041000000000041041041000040⟩,⟨0x82082082,0xfff0000003fff0000003ffe0000000001fff800000000000000000003f003c00f8001e00000000,0x110000088024000002404400000900480220000012004004008004001003000c0018000601020421,0xfff0000003fff0000003ffe0000000001fff800000000000000000003c003000e0001800000000,0x11fff0088027fff0024047ffe0090048023fff801200400400800400103c003000e0001801020421,0x11000008802400000240440000090048022000001200400400800400100000000000000001020421,ny,0,ny,0x1000041040001000041041040001041041041040041040041040⟩,⟨0x104104104,0xfff000000000000000000000000000007ffe0000000003ffc003ffe000fc00000000001e0003f03e0,0x480040040008004002001001000a0000009004801400002400001200c021108420818000300300,0xfff000000000000000000000000000007ffe0000000003ffc003ffe000f00000000000060000f00e0,0xfff480040040008004002001001000a07ffe0900480143ffc243ffe120f00211084208060000f00e0,0x480040040008004002001001000a00000090048014000024000012000021108420800000000000,nq,0,nq,0x40041041040040041040001041041041041001041041001041⟩,⟨0x208208208,0x7ffc0000000000000000fff80000000001ffc00000000000000007c000003e001fc00000,0x202101481000090128090088024020001104420910400088908088044020804c00841320018400842,0x7ffc0000000000000000fff80000000001ffc000000000000000030000000c0007800000,0x2021014817ffc9012809008802402fff91044209105ffc889080880440208030008410c0007800842,0x202101481000090128090088024020001104420910400088908088044020800000841000000000842,os,0,os,0x1041000001041001000041000041041041041041000041041041⟩,⟨0x410410410,0xfff80000000003ffc00000000000000000000000003ffc000000000f8003f0000000000fc00,0xa0028000214102841400010508504082040804202081102000102880a4109800230004284204e000,0xfff80000000003ffc00000000000000000000000003ffc00000000060001c00000000001c00,0xa0028fffa1410284143ffd05085040820408042020811023ffd02880a41060001c00042842041c00,0xa0028000214102841400010508504082040804202081102000102880a41000000000042842040000,nz,0,nz,0x1001000041040041000000041040041041041041041001040001⟩,⟨jg,0,ik,0,ik,ik,oc,0,oc,0x1001041040040040000000000000000000000000000000000000⟩]
lemma fT:Dj=l7 c4 ib Rj (B 4095):=by decide +kernel
abbrev gR:=z4 c4 ib jz ff fh
abbrev Eg:List h8:=[⟨0,Nat.sub nm (g0 Dj),Dj⟩]
abbrev o7:=Eg.flatMap (fun s=>p6 c4 ff fh 13 (AC,s))
abbrev p7:=E9 c4 ib jz ff fh 13
abbrev Cu:=E9 c4 ib jz ff fh 12
lemma fF:(o7.take 1).all (p7)=AC:=by decide +kernel
abbrev Cj:=((o7.drop 1).take 1).flatMap (p6 c4 ff fh 12)
lemma cW:(Cj.take 23).all (Cu)=AC:=by decide +kernel
lemma cX:(Cj.drop 23).all (Cu)=AC:=by decide +kernel
lemma dK:Cj.all (Cu)=AC:=F5 cW cX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:((o7.drop 1).take 1).all (p7)=AC:=Ho c4 ib jz ff fh 10 ((o7.drop 1).take 1) (by decide +kernel) dK
lemma fH:((o7.drop 2).take 6).all (p7)=AC:=by decide +kernel
lemma fI:((o7.drop 8).take 1).all (p7)=AC:=by decide +kernel
lemma fJ:((o7.drop 9).take 2).all (p7)=AC:=by decide +kernel
lemma fK:((o7.drop 11).take 5).all (p7)=AC:=by decide +kernel
lemma fL:((o7.drop 16).take 1).all (p7)=AC:=by decide +kernel
lemma fM:((o7.drop 17).take 2).all (p7)=AC:=by decide +kernel
lemma fN:((o7.drop 19).take 5).all (p7)=AC:=by decide +kernel
lemma fP:((o7.drop 24).take 1).all (p7)=AC:=by decide +kernel
lemma eG:((o7.drop 25).take 1).all (p7)=AC:=by decide +kernel
lemma eH:((o7.drop 26).take 6).all (p7)=AC:=by decide +kernel
lemma eI:((o7.drop 32).take 1).all (p7)=AC:=by decide +kernel
lemma eJ:((o7.drop 33).take 1).all (p7)=AC:=by decide +kernel
lemma eK:((o7.drop 34).take 2).all (p7)=AC:=by decide +kernel
lemma eL:((o7.drop 36).take 20).all (p7)=AC:=by decide +kernel
lemma eM:(o7.drop 56).all (p7)=AC:=by decide +kernel
lemma gB:o7.all (p7)=AC:=F5 fF (t0 fG (t0 fH (t0 fI (t0 fJ (t0 fK (t0 fL (t0 fM (t0 fN (t0 fP (t0 eG (t0 eH (t0 eI (t0 eJ (t0 eK (t0 eL eM)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jY:Eg.all (gR 14)=AC:=F6 c4 ib jz ff fh 11 Eg (by decide +kernel) gB
abbrev dQ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
lemma dU:d5 c4 g8 jz ff 0 0 14 []=AC:=by decide +kernel
lemma cL:(q0 ff 0 0 14 [] c4 (l7 c4 g8 [] U)).all (fun s=>dQ.any (fun m=>s.ws.map F.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev DK:=G f4
abbrev EH:=G CQ
abbrev EX:=I CM
abbrev GT:=J CJ
abbrev GU:=G CZ
abbrev HF:=O EH
abbrev IB:=N EH
lemma cP:b3 c4 14:=cN dU g7 cL (E (h9 g7 i0 (N (J FZ)) (c8 IH Y1)) (E (h9 g7 i0 (O (J FZ)) Sh) (E (h9 g7 i0 (N (I FZ)) Er) (E (h9 g7 i0 (O (I FZ)) (c8 (O (G EZ)) Y1)) (E (h9 g7 i0 (N (H FZ)) (c8 ID Y1)) (E (h9 g7 i0 (O (H FZ)) Sl) (E (h9 g7 i0 (N (G FZ)) Y1) (E (h9 g7 i0 (N (I GF)) (c8 (O (I GF)) (Y (O (J GF)) R3))) (E (h9 g7 i0 (O (J EW)) (c8 (N (I EW)) K6)) (E (h9 g7 i0 (O (J FB)) Uj) (E (h9 g7 i0 (O (H ET)) (c8 IK R4)) (E (h9 g7 i0 (N (G ET)) (c8 (O HS) R4)) (E (h9 g7 i0 (O (G ET)) Uu) (E (h9 g7 i0 (N (J EX)) R4) (E (h9 g7 i0 (O (J EX)) Tl) (E (h9 g7 i0 (N (I EX)) K3) (E (h9 g7 i0 (N (J GJ)) (d8 (O (I DV)) (E (d8 (N (I DV)) (E (Y (O (I EX)) Ft) (E (c8 (O (G EX)) (Y (N (H EX)) y4)) (E (c8 (O (G EX)) (Y (O (H EX)) y4)) (E (c8 (O (G EX)) (Y (N (G EX)) y4)) a5)))) iX) a5) (J (G r5)))) (E (h9 g7 i0 (N (G EM)) Uz) (E (h9 g7 i0 (O (G EM)) Ut) (E (h9 g7 i0 (O (J GK)) (c8 (N (I GK)) Z5)) (E (S5 (c7 (J CQ) (I (H DH))) (E Ty (E (a3 3583 Fc) (E (a3 3583 K7) (E Va (E Vb (E (a3 3583 Z6) (E (a3 3583 Gc) (E Ux (E (Y (N (J GO)) R1) (E (Y (N (H GO)) Vi) a5)))))))))) jG) (E (h9 g7 i0 (O (H GO)) Tn) (E (h9 g7 i0 (N (G GO)) (c8 (O (G GO)) K6)) (E (h9 g7 i0 (N (J GP)) (c8 (O (J GP)) K5)) (E (h9 g7 i0 (O (I GP)) Vj) (E (h9 g7 i0 (O (H GP)) (c8 (N (G GP)) Z8)) (E (h9 g7 i0 (O (G GP)) (c8 (N (J GQ)) Z5)) (E (S5 (c7 (J CQ) (I (I DI))) (E Vk (E (a3 3839 Gd) (E Vp (E (Y (N (J GT)) D1) (E (Y (O (J GT)) X2) (E (Y (N (I GT)) Z1) a5)))))) jI) (E (h9 g7 i0 (O (I GT)) To) (E (h9 g7 i0 (N (H GT)) (c8 (O (H GT)) K6)) (E (h9 g7 i0 (N (G GT)) (c8 (O (G GT)) K5)) (E (h9 g7 i0 (O (J GS)) (Y (N (J GS)) K3)) (E (h9 g7 i0 (N (I GS)) (c8 (O (I GS)) Z8)) (E (h9 g7 i0 (N (H GS)) (c8 (O (H GS)) Z5)) (E (S5 (c7 (J CQ) (H (I DI))) (E (a3 3967 Fe) (E (a3 3967 Ff) (E (a3 3967 Gc) (E Vi (E (a3 3967 Ac) (E (a3 3967 Gd) (E Uc (E (a3 3967 K7) (E Vq (E (Y (O (G GS)) Z7) a5)))))))))) jJ) (E (h9 g7 i0 (N (J ER)) (c8 IF R3)) (E (h9 g7 i0 (O (J ER)) (c8 (N (I ER)) K6)) (E (h9 g7 i0 (O (I ER)) (c8 (N (H ER)) K5)) (E (h9 g7 i0 (N (H EG)) Vw) (E (h9 g7 i0 (I (I DB)) (c8 (N IA) Wd)) (E (h9 g7 i0 (H (I DB)) Wa) (E (h9 g7 i0 (G (I DB)) Wd) (E (h9 g7 i0 (J (H DB)) R3) (E (h9 g7 i0 (I (H DB)) K6) (E (h9 g7 i0 (H (H DB)) K5) (E (h9 g7 i0 (H GU) (o9 (e0 fa (G (I CZ)) (d7 (c7 (O EU) (I (I DJ))) (E (c8 IK R4) a5) (J (I r8))) (d9 IL (e0 fb (J GU) (d7 (c7 (O EU) (H (I DJ))) (E Uz a5) (I (I r8))) (d9 (I GU) (e0 ez (G (J CZ)) (d7 (c7 (O EU) (G (I DJ))) (E Vj a5) (H (I r8))) (d9 (G GV) (d7 (c7 (O EU) (I (G DJ))) (E Yj (E Z3 (E y0 (E (d8 (H R7) (E (a3 4091 We) (E Af (E Gf (E (Y (J (G DB)) K8) (E (a3 4091 B1) (E (a3 4091 D0) (E Gy (E (a3 4091 Fs) (E (a3 4091 Z2) a5))))))))) jR) (E (o9 (e0 fa (G (I CZ)) (d7 (c7 HQ (J (H DJ))) (E (c8 IC Gi) (E (c8 IC Af) (E (a3 3067 v8) (E (a3 3067 H4) (E (a3 3067 Q1) (E (a3 3067 D0) (E (c8 IC Ar) (E (c8 IC X9) (E (c8 IC Gz) a5))))))))) jS) (d9 IL (e0 fg (I (I CZ)) (u6 [fa] (c8 (O (G (G DB))) Wf)) (d9 (H (I CZ)) (e0 ez (G (J CZ)) (d7 (c7 HQ (H (H DJ))) (E (c8 (J (J CZ)) Z9) a5) (J (H r8))) (d9 (J (I CZ)) (e0 fo (I (J CZ)) (d7 (c7 HQ (G (H DJ))) (E Vt a5) (I (H r8))) (d9 (H (J CZ)) (d7 (c7 HQ (J (G DJ))) (E Gi (E (a3 4091 v8) (E Y0 (E Z0 (E X9 (E Ar (E Af (E (a3 4091 R9) a5)))))))) jT)))))))))) (E Wg (E (a3 4091 We) (E Uw (E Vv (E Gf (E Yg (E Yi (E K8 (E Ad (E Gi (E (Y (I GV) K8) (E (Y (H GV) Ad) a5))))))))))))))))) jU))))))))) (E (h9 g7 i0 (N (G GU)) Z8) (E (h9 g7 i0 (O (G GU)) Z5) (E (Ze fT (c7 (J CQ) (O (O Dx))) (E (a3 4095 Z6) (E (a3 4095 Ud) (E (a3 4095 Wh) (E (a3 4095 Ab) (E (a3 4095 R6) (E (a3 4095 Ga) (E (a3 4095 v8) (E (a3 4095 Wb) (E (a3 4095 Gg) (E (a3 4095 Rr) (E (a3 4095 (c0 (o9 (e0 fa (N HC) (d7 (c7 (H CQ) (H (G DJ))) (E Y9 (E Wi a5)) (H (H r8))) (d9 IL (e0 fb II (d7 (c7 (H CQ) (G (G DJ))) (E Va (E Z4 a5)) (G (H r8))) (d9 (I GU) (e0 ez IE (d7 (c7 (H CQ) (J (J DK))) (E (Y (H (J DC)) D1) (E Z9 a5)) (J (G r8))) (d9 (G GV) (d7 (c7 (H CQ) (I (J DK))) (E (a9 Q5) (E (a9 Vh) (E (a9 K4) (E (a9 Ab) (E (a9 Wh) (E (a9 (c0 (Y (G (J DC)) (a9 R6)))) (E (a9 Es) (E (a9 Et) (E (a9 W8) (E (a9 D0) a5)))))))))) jV)))))))))) (E (a3 4095 (k6 (N (G R7)) (E Fc (E K7 a5)) (I (G r8)))) (E (a3 4095 (c0 (o9 (e0 fa (N HC) (d7 (c7 IB (H (J DK))) (E (a3 3071 K7) (E Y9 a5)) (H (G r8))) (d9 IL (e0 fb II (d7 (c7 IB (G (J DK))) (E Z4 (E (a3 3583 K7) a5)) (G (G r8))) (d9 (I GU) (e0 ez IE (d7 (c7 IB (J (I DK))) (E Z9 (E Vp a5)) (N (J v9))) (d9 (G GV) (e0 fg (N HK) (d7 (c7 IB (I (I DK))) (E Vg (E Vl a5)) (N (O (J v9)))) (d9 (I (I DC)) (e0 fj (O HY) (d7 (c7 IB (H (I DK))) (E y0 a5) (O (O (J v9)))) (d9 (J (I DC)) (d7 (c7 IB (G (I DK))) (E (a9 K7) a5) (N (I v9)))))))))))))))) (E (a3 4095 Gd) (E (a3 4095 Gc) (E (a3 4095 Tc) (E (a3 4095 Fb) (E (a3 4095 (c0 (o9 (e0 fa (N HC) (d7 (c7 HF (J (H DK))) (E Wi (E Ve a5)) (N (O (I v9)))) (d9 IL (e0 fb II (d7 (c7 HF (I (H DK))) (E Vb (E (Y (H (I DC)) Wf) a5)) (O (O (I v9)))) (d9 (I GU) (e0 ez IE (d7 (c7 HF (H (H DK))) (E Vf (E Vk a5)) (N (H v9))) (d9 (G GV) (e0 fo (N HO) (d7 (c7 HF (G (H DK))) (E Aa (E Fz a5)) (N (O (H v9)))) (d9 (H (G DC)) (e0 ey (N (I DY)) (d7 (c7 HF (J (G DK))) (E (a3 4063 Ae) (E Fj (E (a3 4063 Z6) (E (a3 4063 Gb) (E Tp (E (a3 4063 R6) (E (a3 4063 P8) (E (a3 4063 Fg) (E (a3 4063 Uq) a5))))))))) jW) (d9 (I (G DC)) (e0 fd (O (J EI)) (d7 (c7 HF (I (G DK))) (E (Y (G (I DC)) D1) a5) (O (O (H v9)))) (d9 (J (G DC)) (e0 fj (O HY) (d7 (c7 HF (H (G DK))) (E Wg a5) (J (G v9))) (d9 (G (H DC)) (e0 63 (N HX) (d7 (c7 HF (G (G DK))) (E R5 a5) (I (G v9))) (d9 (H (H DC)) (e0 4032 (N (J DY)) (d7 (c7 HF (N Dx)) (E D1 a5) (H (G v9))) (d9 (I (H DC)) (d7 (c7 HF (N (O Dx))) (E (a9 R6) (E (a9 Gg) (E (a9 Ae) (E (a9 Z6) (E (a9 Gb) (E (a9 Wj) (E (a9 Q1) (E (a9 P8) (E (a9 Fg) (E (a9 Vn) a5)))))))))) jX)))))))))))))))))))))) (E (a3 4095 B1) (E (a3 4095 H4) (E (a3 4095 Gt) (E (a3 4095 Y7) (E (a3 4095 Ue) (E (a3 4095 R9) (E (a3 4095 (c0 (Y (N (G (G DC))) (a9 m5)))) (E (a3 4095 Rx) (E (a3 4095 (c0 (Y (O (G (G DC))) (a9 Q0)))) (E (a3 4095 (k6 (O (G R7)) (E m5 (E D5 a5)) (G (G v9)))) (E (a3 4095 Ae) (E (a3 4095 Sp) (E (a3 4095 Rv) (E (a3 4095 Fd) (E (a3 4095 Xw) (E (a3 4095 Wj) (E (a3 4095 P9) a5))))))))))))))))))))))))))))))))))) jY) a5)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Cv g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6900478741:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k8 c4 (Gj c4) (h7 C0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp dW i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h7 C0 i=0
      . exact Or.inl hx0
      . by_cases hx1:h7 C0 i=c4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (cT Js (Nat.le_of_not_lt h))
 have hfin:h7 (O5 C.gates C0) C.output=g8:=by
  rw [← dV,h7,dB,List.map_map]
  congr 1;unfold C0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=V0 (nu2:=1) (dC C.gates hF M5.1 M5.2.1 12 C0 (Gj c4) Js eQ hinv C.output hfin) hs (by rw [Zd];exact hN)
 rw [← M5.2.2] at hb
 exact cP hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem fU (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6900478741:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124819__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Cx:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,8]⟩,⟨.or,[3,7]⟩,⟨.and,[2,6]⟩,⟨.or,[5,13]⟩,⟨.or,[1,9]⟩,⟨.or,[4,9]⟩,⟨.and,[15,16]⟩,⟨.or,[12,14]⟩,⟨.or,[13,17]⟩,⟨.and,[19,20]⟩,⟨.or,[11,21]⟩,⟨.or,[19,20]⟩,⟨.or,[18,22]⟩,⟨.not,[24]⟩,⟨.and,[23,25]⟩],26⟩
theorem fS:PEqualNP.MetaComplexity.FanInTwo Cx:=by
 intro g hg
 simp only [Cx,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124819__k15_aux
open PEqualNP.Outside.V_meta_124819__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124819__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6900478741 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6900478741 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cx, fS, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => fU C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
