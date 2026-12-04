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
namespace PEqualNP.Outside.V_meta_125044__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, or_eq_false_iff → BO, toNat_true → BP, and_self → CA
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BE, any_eq_false → BG, getElem?_eq_none → BH, mem_append_right → BJ, mem_flatMap → BK, filter_cons → BL, reverse_nil → BM, perm_middle → BN, reverse → BT, toFinset_cons → BV, mem_singleton → BW, getElem?_map → BY
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, testBit_shiftRight → BF, le_succ_of_le → BX, xor_assoc → BZ, mul → CB, pow → CC, sub → CD
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AQ, union_subset_union_right → AR, mem_image_of_mem → AU, disjoint_empty_right → AW, filter_insert → AX, singleton_injective → AY, mem_union → AZ, insert_erase → BQ, notMem_empty → BR, empty_subset → BS, insert_comm → BU
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ac:=Finset
lemma ad:(AB=AC)=False:=Bool.false_eq_true
lemma ae(a b:Bool):((a||b)=AC)=(a=AC\/b=AC):=Bool.or_eq_true a b
lemma af{a b:Bool}:((a&&b)=AC)↔(a=AC/\b=AC):=Bool.and_eq_true_iff
lemma ag(a b:Bool):((a&&b)=AC)=(a=AC/\b=AC):=Bool.and_eq_true a b
lemma ah:(!AC)=AB:=rfl
lemma ai:(!AB)=AC:=rfl
lemma aj(b:Bool):(AC&&b)=b:=Bool.true_and b
lemma ak(b:Bool):(AB&&b)=AB:=Bool.false_and b
lemma al(b:Bool):(AC||b)=AC:=Bool.true_or b
lemma an(b:Bool):(AB||b)=b:=Bool.false_or b
lemma ao(b:Bool):(b&&AC)=b:=Bool.and_true b
lemma ap{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma aq(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma ar(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma au{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma aw(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ax(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ay{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma az{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aF{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma aN{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ba{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bb{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bc{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bd{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma be{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bf{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bg(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bh(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bi(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bj(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bk{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bl(b:Bool):(b||false)=b:=Bool.or_false b
lemma bm(b:Bool):(b&&AB)=AB:=Bool.and_false b
lemma bn{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bo{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AC)↔∀x∈l,p x=AC:=List.all_eq_true
lemma bp{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AC↔a∈l:=List.contains_iff_mem
lemma bq{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma br{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bs{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bt{α:Type*}{l:List α}{p:α->Bool}:l.any p=AC↔∃x∈l,p x=AC:=List.any_eq_true
lemma bu{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bv{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bw{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AC:=List.mem_filter
lemma bx{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bz{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bL{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bR{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma ca{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cb{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma cc{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma cd{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma ce(b:Bool):((!b)=AC)=(b=AB):=Bool.not_eq_true' b
lemma cf{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cg(x:ℕ):x&&&x=x:=Nat.and_self x
lemma ch(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma ci(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cj(i:ℕ):(0:ℕ).testBit i=AB:=Nat.zero_testBit i
lemma cl{α:Type*}(l:List α):[]++l=l:=rfl
lemma cm{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cn{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma co(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cp{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cq{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cr{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cs{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma ct{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cu{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cv{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma cw{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma cx{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cy{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cz{b:Bool}:b=AB↔b≠AC:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ac α) (uop:α->ac α) (goal:α)
def l9:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l9 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l9 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l9 k (nu - 1) (insert z av))
def n7:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n7 u (un - 1) (insert z d) av)
def Lv (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t9 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Lv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j0:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t9 bop uop AB s z s'/\j0 nu zs s') \/
   (0 < nu/\t9 bop uop AC s z s'/\j0 (nu - 1) zs s')
variable {bop uop goal}
lemma E7 {k e d:ℕ} {o:ac α} (h:l9 bop uop goal k e o) (g:e<=d):l9 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma N7 {k n c nu2:ℕ} {f:ac α} (h:l9 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l9 bop uop goal n nu2 f:=by
 have i:l9 bop uop goal k nu2 f:=E7 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I7 {k nu:ℕ} {f e:ac α} (h:l9 bop uop goal k nu f) (c:f ⊆ e):l9 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Bt {u un:ℕ} {d j i:ac α} (h:n7 bop uop u un d j) (f:i ⊆ j):n7 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Kn {u un m f:ℕ} {d r:ac α} (p:n7 bop uop u un d r) (s:l9 bop uop goal m f r):l9 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using E7 (I7 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Ka {u un:ℕ} {c d:ac α} (h:n7 bop uop u un c d):n7 bop uop (u+1) un c d:=inl h
lemma Kc {u un:ℕ} {d g:ac α} (h:n7 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n7 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Kd {u un:ℕ} {d m:ac α} (h:n7 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n7 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Jy {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n7 bop uop u un h s) (p:t9 bop uop e s z m):n7 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Bt (Kc o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Bt (Kd o l i) (bR z d)
lemma Jz {d c:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal d g s) (i:d<=c):j0 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Kl {k nu:ℕ} {l:ac α} (h:l9 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j0 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BX d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases bd.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (bd.mp (p hu'.2)).resolve_left hu'.1
      let s:ac α:=({a,b}:ac α) ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BQ f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,Jz g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases bd.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (bd.mp (p hu'.2)).resolve_left hu'.1
      let s:ac α:={a} ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BQ f] using g
lemma Js {nu:ℕ} {j:W α} {s:ac α} (h:j0 bop uop goal nu j s):l9 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,I7 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,I7 m e⟩)
lemma p9 {nu:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma kI (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:j0 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases bd.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bs _ (by simp),q⟩
      . exact ⟨b,bs _ (by simp),p⟩
    . exact ⟨w,br _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases bd.mp c with rfl | c
    . exact ⟨a,bs _ (by simp),f a w l i⟩
    . exact ⟨w,br _ c,i⟩
lemma kJ (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:j0 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases bd.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bs _ (by simp),q⟩
      . exact ⟨b,bs _ (by simp),p⟩
    . exact ⟨w,br _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Cb (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p9 f;rw[bq e] at l;have o:=ca ({a,b}:ac α) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bq e];simp only[bc] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases bd.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bs _ (by simp),ha⟩
      . exact ⟨b,bs _ (by simp),y⟩
    . exact ⟨w,br _ j,q⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p9 f;rw[bq e] at l;have o:=ca ({a}:ac α) c;simp only[bL,bc] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ) (goal:ℕ)
def N4 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Lv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (N4 bop uop AB ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\N4 bop uop AC ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma o7 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:n3 bop uop goal nu p j s):j0 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma kQ {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:n3 bop uop goal nu m i s) (l:s.card=i.length+1):n3 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p9 (o7 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p9 (o7 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma lY {o m:aa} {s0 s1 g7:ac ℕ} {c j:ℕ} (h1:t9 bop uop o s0 c s1) (h2:t9 bop uop m s1 j g7) (b2:¬ N4 bop uop m c s1 j g7):(∃ d2 ⊆ s0,t9 bop uop o d2 c g7)\/(j < c/\∃ sm,t9 bop uop m s0 j sm/\t9 bop uop o sm c g7):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ cb _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cs (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ cb _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BQ z).symm;have r:c ∉ r1:=fun t=>i (l ▸ br _ t)
 have d:r1=A2 ∪ Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2 ∪ Q):=by
   have:insert c r1=A2 ∪ insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[bd,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AQ t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1 ∪ Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AR cm
   . intro t;exact i (l ▸ (AR (d ▸ cm)) t)
   . ext x;simp only[AZ,bd];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BU]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AZ];tauto
   . intro t;rcases bd.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AR (d ▸ cm)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BU]
def J9:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J9 xs ys)
 | _,_=>False
lemma kP (c:W ℕ) {e d:W ℕ} (h:J9 e d):J9 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma mO:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ J9 m h:=by
 intro t;induction t with
 | zero=>intro P ⟨h,d,y⟩;have hx:h=[]:=AI d;subst hx;exact ⟨[],rfl,y,fun m g _=>by rw[AI g];exact id⟩
 | succ t ih =>
  intro P s
  classical
  have c:∃ a:ℕ,∃ i:W ℕ,i.length=t/\P (a::i):=by
   rcases s with ⟨h,d,y⟩;cases h with
   | nil=>simp at d
   | cons a i=>exact ⟨a,i,succ.inj d,y⟩
  let z:=Nat.find c;have v:∃ i:W ℕ,i.length=t/\P (z::i):=Nat.find_spec c;obtain ⟨q,f,j,e⟩:=ih (fun i=>P (z::i)) v;refine ⟨z::q,by simp[f],j,fun m g p o=>?_⟩
  cases m with
  | nil=>simp at g
  | cons b yt =>
   rcases o with r | ⟨rfl,l⟩
   . exact Nat.find_min c r ⟨yt,succ.inj g,p⟩
   . exact e yt (succ.inj g) p l
def u7 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t9 bop uop AB s0 z sm/\u7 bop uop un zs sm s) \/
   (0 < un/\t9 bop uop AC s0 z sm/\u7 bop uop (un - 1) zs sm s)
lemma lD {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:u7 bop uop d p f l) (s:u7 bop uop e q l j):u7 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma lZ {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:u7 bop uop un p f e) (g:t9 bop uop c e z d):u7 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply lD h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma jX {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:u7 bop uop d p f j) (r:j0 bop uop goal e q j):j0 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma kM {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:u7 bop uop un p r s):n7 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n7 bop uop u d f o->u7 bop uop c p o l ->
   n7 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Jy q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Jy q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma kD:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),u7 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\u7 bop uop c L e d/\t9 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BP];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma lB {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j0 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j0 bop uop goal o ys l3)->¬ J9 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->u7 bop uop h m s0 s->j0 bop uop goal f l s->n3 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t9 bop uop p s z2 c ->
    j0 bop uop goal i l c ->
    N4 bop uop p (m.getLastD 0) s z2 c /\
    n3 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:N4 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g7,hz,hs,s1⟩;exact ⟨A,m0,g7,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BT h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      kD d.reverse h z1 s0 s (hp ▸ b0)
     rcases lY o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n7 bop uop d.reverse.length e1 d3 l3 :=
        Bt (kM p0 a0) e4
       have a2:j0 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BP];omega,q,by simpa using e⟩⟩
       have l1:l9 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Js a2
       have h0:l9 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        E7 (Kn k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Kl h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:j0 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:j0 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BP];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BP];omega,d1,by simpa using h1⟩⟩
       have e3:j0 bop uop goal o ys s0 :=
        Jz (jX a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:J9 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact kP d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u7 bop uop (h+p.toNat) (m++[z2]) s0 c:=lZ b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma mB {k nu:ℕ} {g:ac ℕ} (h:l9 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Kl h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j0 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j0 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j0 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  mO t (fun xs=>∃ s ⊆ g,j0 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=lB y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma oJ {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma oX {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma M8 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 oJ L f c e d
lemma m3 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 oX L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma oL {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma T9 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma oV {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aF] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BE e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BE i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i6 (a b:ℕ):land a b=a&&&b:=rfl
lemma i4 (a b:ℕ):lor a b=a|||b:=rfl
lemma x5 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i7 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma W1 (x l:ℕ):d7 x l=(x/64^l) % 64:=by
 unfold d7;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma q2 (x:ℕ):d7 x 0=x % 64:=by rw[W1];simp
lemma q1 (x l:ℕ):d7 x (l+1)=d7 (x/64) l:=by rw[W1,W1,Nat.div_div_eq_div_mul,ch,ci]
lemma x8 (x y l:ℕ):d7 (x&&&y) l=d7 x l&&&d7 y l:=by unfold d7;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma w4 (x y l:ℕ):d7 (x|||y) l=d7 x l|||d7 y l:=by unfold d7;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma By:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 x l+d7 y l < 64)->x+y < 64^L/\∀ l < L,d7 (x+y) l=d7 x l+d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[q2] using c 0 (AG L)
  have d:∀ l < L,d7 (x/64) l+d7 (y/64) l < 64:=fun l h=>by
   simpa[q1] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[q2,q2,q2,f]
    | succ l=>rw[q1,q1,q1,g];exact e l (cw h)
lemma n4:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 y l<=d7 x l)->x - y < 64^L/\∀ l < L,d7 (x - y) l=d7 x l - d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[q2] using g 0 (AG L)
  have c:∀ l < L,d7 (y/64) l<=d7 (x/64) l:=fun l e=>by
   simpa[q1] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d7 b l<=d7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cf (by simpa[ch,ci] using v);have hb':b/64 < 64^k:=cf (by simpa[ch,ci] using t);have hhd:b % 64<=a % 64:=by simpa[q2] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q1] using h (l+1) (BA e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q2,q2,q2,f]
  | succ l=>rw[q1,q1,q1,j];exact d l (cw e)
def g5:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g5 L
def m5 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m5 K rest
lemma w3:∀ (L x:ℕ),x < 64^L->(x&&&g5 L=g5 L<->∀ l < L,32<=d7 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g5]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using j)
  have d:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply au;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[aq,c,AS,AS];by_cases g:r < 6
       . simp only[g,decide_true,aj];rw[<- aq,h]
       . simp[g]
     . apply au;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[aq,c,AT,AT,<- aq,h]
   . rintro ⟨o,q⟩;apply au;intro r;by_cases g:r < 6
     . have c:(64:ℕ)=2^6:=by decide
       have f:=congrArg (fun n=>n.testBit r) o;rw[aq,c,AS,AS] at f;simp only[g,decide_true,aj] at f;rw[aq];exact f
     . have c:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have f:=congrArg (fun n=>n.testBit (r - 6)) q;rw[aq,c,AT,AT] at f;rw[hr',aq];exact f
  rw[d];unfold g5;have t:(32+64*g5 L) % 64=32:=by omega
  have y:(32+64*g5 L)/64=g5 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q2];exact z
    | succ l=>rw[q1];exact m l (cw p)
  . intro h;exact ⟨by simpa[q2] using h 0 (AG L),
     fun l p=>by simpa[q1] using h (l+1) (BA p)⟩
lemma U2 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m5 K c < 64^c.length/\∀ l < c.length,d7 (m5 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m5],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold m5;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[q2];simp only[BB];omega
    | succ l =>
     rw[q1];have f:((32+K - p.2)+64*m5 K d)/64=m5 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma v9 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Di {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma W7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma mV {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma lN {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma mA {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma mW {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma nE {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v3 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def o9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o9 n
lemma mF (L:ℕ):o9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o9;rw[ch,ci];omega
lemma Bv (L l:ℕ) (e:l < L):d7 (o9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o9;cases l with
  | zero=>rw[q2];omega
  | succ l =>
   rw[q1];have c:(1+64*o9 L)/64=o9 L:=by omega
   rw[c];exact d l (cw e)
lemma kC (L:ℕ):g5 L=32*o9 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g5 o9;rw[c];omega
lemma lS (L:ℕ):shiftRight (g5 L) 5=o9 L:=by
 change (g5 L)>>>5=o9 L;rw[Nat.shiftRight_eq_div_pow,kC];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Cx (x y l:ℕ):d7 (x^^^y) l=d7 x l^^^d7 y l:=by unfold d7;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma lO:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 x l=d7 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[q2] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q1] using c (l+1) (BA h))
  omega
lemma nF {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma nO {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma V4 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cf (by simpa[ch,ci] using e);have hy':y/2 < 2^k:=cf (by simpa[ch,ci] using d);have hih:=g (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply au;intro r;simp only[Nat.testBit_div_two,ar]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply au;intro r;simp only[Nat.testBit_div_two,aq,ax,ar]
   have f:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[f,f,f,ar,aq,ax,ar];cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have c:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=i (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) c)
  (lt_of_le_of_lt (le_max_right a b) c)
 omega
lemma I1 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V4 (a&&&b) a
lemma Cc (a b:ℕ):a&&&b<=b:=by rw[bj];exact I1 b a
lemma Da {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact V4 a b
end BitPacked
section MaskOps
def f7 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g6 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j4 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma oN (M a b:ℕ):f7 M a b=f7 M b a:=by simp[f7,bj,bh,Finset.pair_comm]
lemma D0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma F4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma N6 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma N5 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ke {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j4 c o (a&&&c)) (p:j4 c o (b&&&c)) (q:z ∈ f7 M a b):j4 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f7 c t s):=by
 simp only[f7,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D0] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,D0];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[F4] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,N5 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,N5 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Kf {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j4 c h (a&&&c)) (i:z ∈ g6 M a):j4 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g6 c o):=by
 simp only[g6,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[N6 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def h5 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma A9 (c w:ℕ):h5 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h5;simp
lemma Cu {d x y:ℕ} {c:ac ℕ} (h:j4 d c y):j4 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma U1 {c a b z:ℕ} {h:ac ℕ} (d:h5 c a=AC) (e:j4 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j4 c h (z&&&c):=by
 rcases (A9 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D0,g];exact inl (by simp)
 . rw[F4,g,Nat.zero_or];exact e
 . rw[D0,f,bj,bi,cg];exact e
 . rw[F4,f,bh,N5 (by rw[bi,cg])];exact inr (inl rfl)
lemma Jn {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),j0 (f7 M) (g6 M) f nu zs s->(∀ w ∈ s,j4 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h5 d w=AC)).card<=zs.length/\l9 (f7 d) (g6 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h5 d f=AB:=by cases h:h5 d f;rfl;exact ((A9 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>h5 d w=AC)=∅:=by ext x;simp only[be,bf,BR,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j4 d t (w&&&d))->∀ w ∈ insert z c,j4 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Cu (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)) (c.filter (fun w=>h5 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)).card <= (if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f7] using (be.mp hz).1
    have v:h5 d a=AC->h5 d b=AC->h5 d z=AC:=fun j l=>by
     rw[A9] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D0];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[F4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h5 d a=AC\/h5 d b=AC\/h5 d z=AC
    . have i:j4 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact U1 j a1 d3
       . exact U1 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((A9 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:h5 d a<;>cases l:h5 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ke t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:h5 d z=h5 d a:=by
     rw[e3,Bool.eq_iff_iff,A9,A9,N6 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BZ] using congrArg (d^^^·) h0;left;simpa[<- BZ] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if h5 d a=AC then {a} else ∅) (c.filter (fun w=>h5 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:h5 d a=AC
    . have i:j4 d t (z&&&d):=((A9 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E7 r (by omega)⟩
    . rcases Kf c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E7 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y9:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y9 l
lemma Cy (l:W aa) (i:ℕ):(y9 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y9]
 | cons b l c =>
  cases i with
  | zero=>simp only[y9,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y9];cases b
   . simp
   . simp;omega
lemma X8 (w p:ℕ):beq (land w (CC 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CC 2 pq.1)) 0)) d
def u5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CC 2 pq.2)) 0)) d
lemma qc (c:W (ℕ×ℕ)) (w:ℕ):u6 c w=y9 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (u6 e w))) (CB 2 (u6 e w)) (beq (land w (CC 2 d.1)) 0)=_;rw[X8,f,bu,y9];cases w.testBit d.1<;>simp
lemma qb (c:W (ℕ×ℕ)) (w:ℕ):u5 c w=y9 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (u5 e w))) (CB 2 (u5 e w)) (beq (land w (CC 2 d.2)) 0)=_;rw[X8,f,bu,y9];cases w.testBit d.2<;>simp
lemma Ku {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BY];by_cases h:r < l.length<;>simp[h]
lemma v5 (c:W (ℕ×ℕ)) (w r:ℕ):(u6 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[qc,Cy,Ku]
lemma v4 (c:W (ℕ×ℕ)) (w r:ℕ):(u5 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[qb,Cy,Ku]
lemma pU (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a&&&b)=u6 c a&&&u6 c b:=by apply au;intro r;rw[aq,v5,v5,v5];split_ifs<;>simp
lemma qL (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a|||b)=u6 c a|||u6 c b:=by apply au;intro r;rw[ar,v5,v5,v5];split_ifs<;>simp
lemma pD (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a&&&b)=u5 c a&&&u5 c b:=by apply au;intro r;rw[aq,v4,v4,v4];split_ifs<;>simp
lemma qA (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a|||b)=u5 c a|||u5 c b:=by apply au;intro r;rw[ar,v4,v4,v4];split_ifs<;>simp
lemma pV {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):u6 c (M^^^a)=(2^c.length - 1)^^^u6 c a:=by
 apply au;intro r;rw[ax,aw,v5,v5];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma pE {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):u5 c (M^^^a)=(2^c.length - 1)^^^u5 c a:=by
 apply au;intro r;rw[ax,aw,v4,v4];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def O2 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Db (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v7 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Db (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Db (p,q)).map fun q=>(p,q))
lemma Ch (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v7 M c d<->g ∈ O2 M c d:=by
 simp only[v7,O2,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Db (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Cr (M c:ℕ) (e:W ℕ):∀ f ∈ v7 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Ch] at d;simp only[O2,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g9 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive k4 where
 | nil:k4
 | cons:J->ℕ->ℕ->k4->k4
inductive g3 where
 | nil:g3
 | cons:J->ℕ->ℕ->ℕ->g3->g3
inductive f0 where
 | nil:f0
 | cons:J->aa->ℕ->ℕ->f0->f0
section FastEval
def z3 (n:ℕ) (f:ℕ->aa):aa:=f n
def S8 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j5 (n:ℕ) (f:ℕ->aa):z3 n f=f n:=rfl
lemma Dx {α:Type} (n:ℕ) (f:ℕ->α):S8 n f=f n:=rfl
lemma g1 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma O8 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g4 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j2 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def G0 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma pW (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j2 c a b s=AC:=by
 unfold j2;simp only[i7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma oR (c a s:ℕ) (h:c=0\/c=a\/c < s):G0 c a s=AC:=by
 unfold G0;simp only[i7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma D4 (c a b s:ℕ):j2 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold j2;simp only[i7];by_cases i:beq c 0=AC
 . simp[beq_eq.mp i]
 . simp only[i,ad,↓reduceIte];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=AC
   . simp[beq_eq.mp h]
   . simp only[h,ad,↓reduceIte];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=AC
     . simp[beq_eq.mp g]
     . simp only[g,ad,↓reduceIte];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c
       . have f:c < s:=by
          by_contra hge;have:ble s c=AC:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',f]
       . have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]
def e7 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def c0 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma y4 (d:aa):c0 d []=0:=rfl
lemma p3 (d:aa) (w:J) (c:W J):c0 d (w::c)=(e7 d w)|||c0 d c:=rfl
lemma B0 (d:aa) (c e:W J):c0 d (c++e)=c0 d c|||c0 d e:=by
 induction c with
 | nil=>simp[y4]
 | cons x xs f=>simp[p3,f,bg]
lemma z4 (d:aa) (l:W J):c0 d l.reverse=c0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,B0,c,p3,p3,y4,co,bh]
lemma n2 (d:aa) (c:W J) (r:ℕ):(c0 d c).testBit r=c.any (fun w=>(e7 d w).testBit r):=by
 induction c with
 | nil=>simp[y4]
 | cons w c e=>simp[p3,e]
def c6 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def K1 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=K1 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g7::_=>lor (e7 d w2) g7::e
  | _,[]=>[0]
lemma nW (d:aa):∀ c:W J,K1 d c=match c with | []=>[] | _::e=>c0 d e::K1 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold K1
   simp only[f];rfl
lemma g8 (c:W J):c6 c=c0 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c6 c)=lor w.s0 (c0 AB c);rw[d]
lemma k6 (c:W J):e8 c=c0 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e8 c)=lor w.s1 (c0 AC c);rw[d]
def i8:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i8 tl)
lemma T4 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(i8 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[i8,i4,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Kp {w:J} {ws:W J} (d:w ∈ ws):w.tt<=i8 ws :=
 Da (fun _ c=>T4 d c)
lemma mD {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (i8 ws) :=
 Da fun r h=>by
  simp only[i4,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (T4 e d)
lemma mE {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=i8 ws :=
 Da fun r h=>by
  simp only[i4,ar,ae] at h
  rcases h with f | e
  . exact T4 d f
  . exact T4 c e
def f3:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma I9 (c:W J):AV (f3 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma mX (d:aa) (c:W J):c0 d (f3 c)=c0 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f3,p3,z4]
lemma E8 (c:W J):c6 (f3 c)=c6 c:=by rw[g8,g8,mX]
def j7:W J->k4
 | []=>.nil
 | w::tl=>.cons w (c6 tl) (lor w.tt (i8 tl)) (j7 tl)
def e6:W J->g3
 | []=>.nil
 | w::tl=>.cons w (e8 tl) (c6 tl) (lor w.tt (i8 tl)) (e6 tl)
def f4 (ck:J->aa):W J->f0
 | []=>.nil
 | w::tl=>.cons w (ck w) (e8 tl) (lor w.tt (i8 tl)) (f4 ck tl)
def O6 (l:k4):W J:=k4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def n0 (l:g3):W J:=g3.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m8 (l:f0):W J:=f0.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma mC (c:W J):O6 (j7 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::O6 (j7 d)=w::d;rw[e]
lemma k5 (c:W J):n0 (e6 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::n0 (e6 d)=w::d;rw[e]
lemma o8 (e:J->aa) (c:W J):m8 (f4 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m8 (f4 e d)=w::d;rw[f]
def W3 (ws:W J) (s0 tt:ℕ) (sl:k4) (k:ℕ->ℕ->k4->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->k4->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def W4 (ws:W J) (s0 s1 tt:ℕ) (sl:g3) (k:ℕ->ℕ->ℕ->g3->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g3->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def V5 (ws:W J) (s0 s1 tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def U3 (ws:W J) (s0 s1 dup tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def N9 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def P4 (ws:W J) (k:ℕ->g3->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>W4 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Du (pz d:ℕ) (ws:W J) (k:ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>N9 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Lk (ws:W J) (k:ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>V5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Kw (ws:W J) (k:ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>U3 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Dw (ws:W J) (k:ℕ->k4->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>W3 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma mY (d:W J):∀ c k,W3 d (c6 c) (i8 c) (j7 c) k=k (c6 (d.reverse++c)) (i8 (d.reverse++c)) (j7 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change W3 e (c6 (w::c)) (i8 (w::c)) (j7 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma mZ (d:W J):∀ c k,W4 d (c6 c) (e8 c) (i8 c) (e6 c) k=k (c6 (d.reverse++c)) (e8 (d.reverse++c)) (i8 (d.reverse++c)) (e6 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change W4 e (c6 (w::c)) (e8 (w::c)) (i8 (w::c)) (e6 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma lK (d:W J):∀ c k,V5 d (c6 c) (e8 c) (i8 c) (f4 (fun _=>AB) c) k=k (c6 (d.reverse++c)) (e8 (d.reverse++c)) (i8 (d.reverse++c)) (f4 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change V5 e (c6 (w::c)) (e8 (w::c)) (i8 (w::c)) (f4 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma mQ (e c:ℕ) (f:W J):∀ d k,N9 e c f (c6 d) (e8 d) (i8 d) (f4 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c6 (f.reverse++d)) (e8 (f.reverse++d)) (i8 (f.reverse++d)) (f4 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f4 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f4,j]
  change AA (motive:=fun _=>aa)
   (N9 e c g (c6 (w::d)) (e8 (w::d)) (i8 (w::d)) (.cons w AB (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (N9 e c g (c6 (w::d)) (e8 (w::d)) (i8 (w::d)) (.cons w AC (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma W8 (c:W J) (k:ℕ->k4->aa):Dw c k=k (c6 c) (j7 (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change W3 d (c6 []) (i8 []) (j7 []) _=_;rw[mY];simp only[AK,f3,j7];congr 1;change lor a.s0 (c6 d.reverse)=lor a.s0 (c6 d);rw[g8,g8,z4]
lemma F8 (c:W J) (k:ℕ->g3->aa):P4 c k=k (c6 c) (e6 (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change W4 d (c6 []) (e8 []) (i8 []) (e6 []) _=_;rw[mZ];simp only[AK,f3,e6];congr 1;change lor a.s0 (c6 d.reverse)=lor a.s0 (c6 d);rw[g8,g8,z4]
lemma W2 (e c:ℕ) (d:W J) (k:ℕ->f0->aa):Du e c d k=k (c6 d) (f4 (fun w=>beq (land (sub e w.c) c) c) (f3 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change N9 e c f (c6 []) (e8 []) (i8 []) (f4 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[mQ];simp only[AK,f3,f4];congr 1;change lor a.s0 (c6 f.reverse)=lor a.s0 (c6 f);rw[g8,g8,z4]
lemma Kx (c:W J) (k:ℕ->f0->aa):Lk c k=k (c6 c) (f4 (fun _=>AB) (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change V5 d (c6 []) (e8 []) (i8 []) (f4 (fun _=>AB) []) _=_;rw[lK];simp only[AK,f3,f4];congr 1;change lor a.s0 (c6 d.reverse)=lor a.s0 (c6 d);rw[g8,g8,z4]
def f2:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f2 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f2 tl)|||d9 tl
lemma N8 (c d:W J):f2 (c++d)=f2 c|||f2 d:=by
 induction c with
 | nil=>simp[f2]
 | cons w tl e=>simp[f2,e,bg]
lemma V9 (d c:W J):d9 (d++c)=(f2 d&&&f2 c)|||d9 d|||d9 c:=by
 induction d with
 | nil=>simp[f2,d9]
 | cons w e f=>simp only[cd,d9,f2,N8,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f2 e).testBit r<;>cases (f2 c).testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>rfl
lemma I8 (l:W J):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,N8,c];simp[f2,bh]
lemma Ko (c:W J):f2 c=e8 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f2 d=lor w.s1 (e8 d);rw[e];rfl
lemma N3 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,V9,I8,c];simp only[f2,d9,co,Nat.and_zero];rw[bj,bh]
lemma Ct (c:W J):d9 (f3 c)=d9 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f3,d9,I8,N3]
lemma kK (d:W J):∀ c k,U3 d (c6 c) (e8 c) (d9 c) (i8 c) (f4 (fun _=>AB) c) k=k (c6 (d.reverse++c)) (e8 (d.reverse++c)) (d9 (d.reverse++c)) (i8 (d.reverse++c)) (f4 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (d9 c) (land w.s1 (e8 c))=d9 (w::c):=by
   rw[<- Ko];change d9 c|||(w.s1&&&f2 c)=(w.s1&&&f2 c)|||d9 c;exact bh _ _
  change U3 e (c6 (w::c)) (e8 (w::c)) (lor (d9 c) (land w.s1 (e8 c))) (i8 (w::c)) (f4 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Kh (d:W J) (k:ℕ->ℕ->f0->aa):Kw d k=k (c6 d) (d9 d) (f4 (fun _=>AB) (f3 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change U3 c (c6 []) (e8 []) (d9 []) (i8 []) (f4 (fun _=>AB) []) _=_;rw[kK];simp only[AK,f3,f4]
  have e:lor a.s0 (c6 c.reverse)=c6 (a::c):=by
   change lor a.s0 (c6 c.reverse)=lor a.s0 (c6 c);rw[g8,g8,z4]
  have f:lor (d9 c.reverse) (land a.s1 (e8 c.reverse))=d9 (a::c):=by
   rw[<- Ko,I8,N3];change d9 c|||(a.s1&&&f2 c)=(a.s1&&&f2 c)|||d9 c;exact bh _ _
  rw[e,f]
lemma Cv (c:W J) (r:ℕ):(f2 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f2]
 | cons w tl d=>simp[f2,d]
lemma H9 (i:W J) (r:ℕ):(d9 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[d9,ar,aq,BO,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f2 q).testBit r=AC:=by
     rw[Cv,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f2 q).testBit r=AC:=by
     rw[Cv,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z5 (c:W J):∀ s d k,w6 c s d k=k (s|||f2 c) (d|||(s&&&f2 c)|||d9 c):=by
 induction c with
 | nil=>intro s d k;simp[w6,f2,d9]
 | cons w e f =>
  intro s d k;change w6 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f2,i4,bg]
  . simp only[f2,d9,i4,i6];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f2 e).testBit r<;>cases (d9 e).testBit r<;>rfl
def Lm (ws:g3) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g3.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma nI (c:g3):∀ s d k,Lm c s d k=w6 (n0 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def m2 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n1 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>z9 d w|||n1 d tl
lemma V2 (c:ℕ) (d e:W J):n1 c (d++e)=n1 c d|||n1 c e:=by
 induction d with
 | nil=>simp[n1]
 | cons w tl f=>simp[n1,f,bg]
lemma Cg (c:ℕ) (l:W J):n1 c l.reverse=n1 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,V2,d];simp[n1,bh]
lemma mI (c:ℕ) (d:W J) (r:ℕ):(n1 c d).testBit r=d.any (fun w=>(z9 c w).testBit r):=by
 induction d with
 | nil=>simp[n1]
 | cons w tl e=>simp[n1,e]
def p4 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma V8 (c:ℕ) (e:W J):∀ d k,p4 c e d k=(e.all (m2 c)&&k (d|||n1 c e)):=by
 induction e with
 | nil=>intro d k;simp[p4,n1]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (p4 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (p4 c f (lor d w.a0) k) (p4 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i7,g,all_cons,m2,z9,n1,i4,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def O5 (d:ℕ) (ws:g3) (e:ℕ) (k:ℕ->aa):aa:=g3.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma nH (c:ℕ) (e:g3):∀ d k,O5 c e d k=p4 c (n0 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (O5 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (O5 c f (lor d w.a0) k) (O5 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def l5 (f:ℕ) (ws:W J):aa:=w6 ws 0 0 fun _ d=>let e:=xor f d;p4 e ws 0 fun g=>beq g f
lemma F3 (c:ℕ) (d:W J):l5 c d=(d.all (m2 (c^^^d9 d))&&beq (n1 (c^^^d9 d) d) c):=by unfold l5;rw[z5,V8];simp
def Ck (k h g f:ℕ) (i j:W J) (e:g3):aa :=
 w6 i g 0 fun s1 d1 =>
 w6 j s1 d1 fun g7 d2 =>
 Lm e g7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    p4 d i l fun c1 =>
    p4 d j c1 fun c2 =>
    O5 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma U0 (g:ℕ) (f:J) (d e:W J) (c:g3):Ck g f.s0 f.s1 f.a0 d e c=l5 g (f::f5 d e (n0 c)):=by
 unfold Ck;rw[z5,z5,nI,z5,F3]
 have i :
   ((((0|||(f.s1&&&f2 d)|||d9 d) |||
    ((f.s1|||f2 d)&&&f2 e)|||d9 e) |||
    (((f.s1|||f2 d)|||f2 e)&&&f2 (n0 c))|||d9 (n0 c))) =
   d9 (f::f5 d e (n0 c)):=by
  simp only[f5,d9,V9,N8,N3,I8];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f2 d).testBit r<;>cases (d9 d).testBit r <;>
  cases (f2 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f2 (n0 c)).testBit r<;>cases (d9 (n0 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (f::f5 d e (n0 c)) from congrArg (g^^^·) i];set h:=g^^^d9 (f::f5 d e (n0 c))
 simp only[i7,nH,V8,f5,all_cons,all_append,all_reverse,
  m2,z9,n1,V2,Cg,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Cz (ws:f0) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=f0.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ks (c:f0):∀ s d k,Cz c s d k=w6 (m8 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def D2 (d:ℕ) (ws:f0) (e:ℕ) (k:ℕ->aa):aa:=f0.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Kr (c:ℕ) (e:f0):∀ d k,D2 c e d k=p4 c (m8 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (D2 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (D2 c f (lor d w.a0) k) (D2 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def H8 (j m k l:ℕ) (e:J) (h i:W J) (f:f0):aa :=
 w6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w6 i s1 d1 fun g7 d2 =>
 Cz f g7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (p4 d h (lor g e.s0) fun c1 =>
      p4 d i c1 fun c2 =>
      D2 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (p4 d h (lor g e.a0) fun c1 =>
      p4 d i c1 fun c2 =>
      D2 d f c2 fun c3=>beq c3 j)
     (p4 d h (lor g e.s1) fun c1 =>
      p4 d i c1 fun c2 =>
      D2 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Jp (i:ℕ) (h c:J) (e f:W J) (d:f0):H8 i h.s0 h.s1 h.a0 c e f d=l5 i (h::c::f5 e f (m8 d)):=by
 unfold H8;rw[z5,z5,Ks,z5,F3]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f2 e)|||d9 e) |||
    ((lor h.s1 c.s1|||f2 e)&&&f2 f)|||d9 f) |||
    (((lor h.s1 c.s1|||f2 e)|||f2 f)&&&f2 (m8 d))|||d9 (m8 d))) =
   d9 (h::c::f5 e f (m8 d)):=by
  simp only[f5,d9,f2,V9,N8,N3,I8,i6,i4];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f2 e).testBit r <;>
  cases (d9 e).testBit r<;>cases (f2 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f2 (m8 d)).testBit r<;>cases (d9 (m8 d)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (h::c::f5 e f (m8 d)) from congrArg (i^^^·) j];set g:=i^^^d9 (h::c::f5 e f (m8 d))
 simp only[i7,Kr,V8,f5,all_cons,all_append,all_reverse,
  m2,z9,n1,V2,Cg,i4,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def T5 (k h g f:ℕ) (i j:W J) (e:f0):aa :=
 w6 i g 0 fun s1 d1 =>
 w6 j s1 d1 fun g7 d2 =>
 Cz e g7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   p4 d i l fun c1 =>
   p4 d j c1 fun c2 =>
   D2 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma T1 (g:ℕ) (f:J) (d e:W J) (c:f0):T5 g f.s0 f.s1 f.a0 d e c=l5 g (f::f5 d e (m8 c)):=by
 unfold T5;rw[z5,z5,Ks,z5,F3]
 have i :
   ((((0|||(f.s1&&&f2 d)|||d9 d) |||
    ((f.s1|||f2 d)&&&f2 e)|||d9 e) |||
    (((f.s1|||f2 d)|||f2 e)&&&f2 (m8 c))|||d9 (m8 c))) =
   d9 (f::f5 d e (m8 c)):=by
  simp only[f5,d9,V9,N8,N3,I8];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f2 d).testBit r<;>cases (d9 d).testBit r <;>
  cases (f2 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f2 (m8 c)).testBit r<;>cases (d9 (m8 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (f::f5 d e (m8 c)) from congrArg (g^^^·) i];set h:=g^^^d9 (f::f5 d e (m8 c))
 simp only[i7,Kr,V8,f5,all_cons,all_append,all_reverse,
  m2,z9,n1,V2,Cg,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Do (d:ℕ) (ws:W J)
  (k0:aa) (k1:ℕ->aa) (k2:ℕ->ℕ->aa) (k3:aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->aa)
  (fun v1 v2 =>
   AA (AA (k2 (AN v1) (AN v2)) (k1 (AN v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Ky (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Do c s r q p o=match s.filter (fun w=>!m2 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
 have t:∀ (l:W J) (g:W J) (e h:ℕ),
   (g=[]/\e=0/\h=0 \/
    (∃ d,g=[d]/\e=succ d.tt/\h=0) \/
    (∃ d j,g=[d,j]/\e=succ d.tt/\h=succ j.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun e h=>AA (AA (p (AN e) (AN h)) (q (AN e)) (beq h 0)) r (beq e 0))
    (fun w _ i e h=>AA (AA (AA (AA o (i e (succ w.tt)) (beq h 0)) (i (succ w.tt) 0) (beq e 0)) (i e h) (beq (land c w.a0) 0)) (i e h) (beq (land c w.s0) 0))
    l e h =
   match g++l.filter (fun w=>!m2 c w) with
   | []=>r
   | [d]=>q d.tt
   | [d,j]=>p d.tt j.tt
   | _::_::_::_=>o:=by
  intro l;induction l with
  | nil=>intro g e h f;rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩<;>rfl
  | cons w tl i =>
   intro g e h f;dsimp only;rw[BL];have m:(!m2 c w)=!((beq (land c w.s0) 0)||(beq (land c w.a0) 0)):=rfl;rw[m];cases hs:beq (land c w.s0) 0
   . cases ha:beq (land c w.a0) 0
     . simp only[an,ai,↓reduceIte];rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩
       . exact i [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i7,↓reduceIte] using this
       . simp only[cd,Nat.beq,i7];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Do;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Lh (d:ℕ) (ws:f0)
  (k0:aa) (k1:ℕ->aa) (k2:ℕ->ℕ->aa) (k3:aa):aa :=
 f0.rec (motive:=fun _=>ℕ->ℕ->aa)
  (fun v1 v2 =>
   AA (AA (k2 (AN v1) (AN v2)) (k1 (AN v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ _ _ _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Kq (d:ℕ) (m:f0) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Lh d m j i h g=Do d (m8 m) j i h g:=by
 have o:∀ (l:f0) (c e:ℕ),
   f0.rec (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ _ _ _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    l c e =
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    (m8 l) c e:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl f=>intro c e;dsimp only[m8];rw[f c (succ w.tt),f (succ w.tt) 0,f c e];rfl
 exact o m 0 0
def G5 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma qM (z:ℕ) (c:W J):G5 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (G5 z d) AC (beq z x.tt)=_;rw[i7,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w7 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (G5 z ws)) AB (beq z d)) AB (beq z 0)
def o4 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (G5 z ws)) AB (beq z 0)
def o5 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (G5 z ws)) AB (beq z d)
lemma Kv {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w7 c z d=AC:=by
 unfold w7;simp only[i7,qM]
 have l:beq z 0=AB:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) g
 have j:beq z c=AB:=by
  cases h:beq z c
  . rfl
  . exact absurd (beq_eq.mp h) f
 have i:(d.map J.tt).contains z=AB:=by
  cases h:(d.map J.tt).contains z
  . rfl
  . exact absurd (bp.mp h) e
 simp only[l,j,i,ad,↓reduceIte]
lemma kN {c z:ℕ} {d:W J} (h:w7 c z d=AC):o4 z d=AC:=by unfold w7 at h;unfold o4;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G5 z d<;>simp_all
lemma kW {c z:ℕ} {d:W J} (h:w7 c z d=AC):o5 c z d=AC:=by unfold w7 at h;unfold o5;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G5 z d<;>simp_all
def Eq (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Lu (d:W J):∀ c k,Eq d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Eq d (x::c) k=_;rw[e];simp
def Dz (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Lq (d c:W J):∀ k,Dz d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Dz e c (fun r=>k (x::r))=_;rw[f];rfl
def Dj (l:k4) (d:W J) (k:W J->aa):aa :=
 k4.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Dk (l:g3) (d:W J) (k:W J->aa):aa :=
 g3.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def De (l:f0) (d:W J) (k:W J->aa):aa :=
 f0.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Ld (l:k4):∀ c k,Dj l c k=k ((O6 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Dj d (w::c) k=_;rw[e];simp[O6]
lemma Le (l:g3):∀ c k,Dk l c k=k ((n0 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Dk d (w::c) k=_;rw[e];simp[n0]
lemma Lc (l:f0):∀ c k,De l c k=k ((m8 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change De d (w::c) k=_;rw[e];simp[m8]
def t8:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t8 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Ci (c:W J) (h:J):t8 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t8 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def m6 (f e d:W J):W J :=
 match t8 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma nM (c:W J) (h:J) (e d:W J):m6 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[m6,Ci]
lemma B1 (f e c:W J):AV (m6 f e c) (f5 f e c):=by
 unfold m6 f5;cases f with
 | nil=>simp only[t8,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Ci,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def N2 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Dz e initP fun m=>k hasH h m)
lemma Cf (f g:W J) (k:aa->J->W J->aa):N2 f g k=match t8 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c AC x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match t8 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,t8 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t8 i).trans (Ci _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t8,r])
 unfold N2;rw[v];cases t8 f with
 | none=>simp[Lq]
 | some p=>simp[Lq]
def X1 (e f:W J) (d:k4) (k:W J->aa):aa :=
 N2 e f fun hasH h m=>Dj d m fun r0=>AA (k r0) (k (h::r0)) hasH
def A0 (e f:W J) (d:g3) (k:W J->aa):aa :=
 N2 e f fun hasH h m=>Dk d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z8 (e f:W J) (d:f0) (k:W J->aa):aa :=
 N2 e f fun hasH h m=>De d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma oF (d e:W J) (c:k4) (k:W J->aa):X1 d e c k=k (m6 d e (O6 c)):=by
 unfold X1 m6;rw[Cf];cases t8 d with
 | none=>simp[Ld]
 | some p=>simp[Ld]
lemma t7 (d e:W J) (c:g3) (k:W J->aa):A0 d e c k=k (m6 d e (n0 c)):=by
 unfold A0 m6;rw[Cf];cases t8 d with
 | none=>simp[Le]
 | some p=>simp[Le]
lemma z6 (d e:W J) (c:f0) (k:W J->aa):z8 d e c k=k (m6 d e (m8 c)):=by
 unfold z8 m6;rw[Cf];cases t8 d with
 | none=>simp[Lc]
 | some p=>simp[Lc]
lemma oP {f e:W J} (h:AV f e):f2 f=f2 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f2,g]
 | swap x y l=>simp[f2,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma oO {f e:W J} (h:AV f e):d9 f=d9 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=oP ‹_›;simp[d9,i,g]
 | swap x y l=>simp only[d9,f2];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f2 l).testBit r<;>cases (d9 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma nG (c:ℕ) {g f:W J} (h:AV g f):n1 c g=n1 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[n1,i]
 | swap x y l=>simp[n1,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Kt (c:ℕ) {e d:W J} (h:AV e d):l5 c e=l5 c d:=by
 rw[F3,F3,oO h,nG _ h]
 have f:e.all (m2 (c^^^d9 d))=d.all (m2 (c^^^d9 d)):=by
  cases i:e.all (m2 (c^^^d9 d))<;>cases g:d.all (m2 (c^^^d9 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (m2 (c^^^d9 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (m2 (c^^^d9 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma C9 (f:ℕ) (g:J) (d e c:W J):l5 f (g::m6 d e c)=l5 f (g::f5 d e c) :=
 Kt f (List.Perm.cons g (B1 d e c))
lemma T2 (g:ℕ) (h c:J) (e f d:W J):l5 g (h::c::m6 e f d)=l5 g (h::c::f5 e f d) :=
 Kt g (List.Perm.cons h (List.Perm.cons c (B1 e f d)))
lemma J2 (d:aa) {g f:W J} (h:AV g f):c0 d g=c0 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[p3,i]
 | swap x y l=>simp[p3,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w8 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Li (c:ℕ) (d:W J):w8 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w8];rfl
  | cons _ _=>simp[w8]
def w9 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B8 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def i0 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y6 (c:W J):i0 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change i0 _+1=_+1;rw[d]
def j6 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j8 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Dp (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c6 l) (c6 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Eq l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA AB
          (let h:=sub f a.c;
           AA AB
            (AA AB
             (AE (motive:=fun _=>aa) AB (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) AC
         (AA AB
          (AE (motive:=fun _=>aa) AB (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (w7 k tt ws))
    (beq (land f d) d))
  (G0 ls a.tt tt)
def u8 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Dp k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev t6:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g3->ℕ->aa
abbrev u9:=J->aa->J->aa->ℕ->ℕ->W J->W J->f0->ℕ->aa
abbrev L7:=J->J->W J->W J->k4->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def A7 (j m:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def M1 (ls:ℕ) (m j:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def M0 (ls:ℕ) (g m:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def D8 (ls:ℕ) (j:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D6 (j:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def D7 (ls:ℕ) (m j:t6) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D6 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def D9 (f i:t6) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (A7 f i a h g [] e d))
  l2 d p1 p0
def K3 (ls:ℕ) (e h:t6) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (M0 ls e h a i g [] f d) (M1 ls e h a i g [] f d) (ble a.tt ls))
     (A7 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def E0 (ls:ℕ) (i g:t6) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (D7 ls i g a2 h e [] f d) (D8 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def p6 (ls:ℕ) (d e:t6) (l2:g3):aa :=
 AA
  (g3.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (K3 ls d e l2 [] 0 0)
     (AA (E0 ls d e f [a] a.s1 a.s0) AC (A7 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (D9 d e l2 [] 0 0)
  (beq ls 0)
def U4 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:k4) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j6 d tt k l h g m a b fun nw =>
     X1 n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o4 tt ws))
  (beq (land f e) e)
def V0 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:k4) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j8 d tt l m h g n a b fun nw =>
     X1 o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o5 k tt ws))
  (beq (land f e) e)
def F0 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:k4) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (U4 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def B2 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:k4) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (V0 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Ba (m:ℕ) (dA dO:L7) (a:J) (zt zl zh:ℕ) (l:W J) (n:k4) (m0:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Ee (n ls:ℕ) (dO:L7) (a:J) (zt zl zh:ℕ) (m:W J) (l:k4) (m0:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
def Dr (n:ℕ) (dO:L7) (a:J) (zt zl zh:ℕ) (m:W J) (l:k4) (m0:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Ed (m ls:ℕ) (dA dO:L7) (a:J) (zt zl zh:ℕ) (l:W J) (n:k4) (m0:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
    (AA (Dr m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Eg (g ls:ℕ) (dA dO:L7) (l1:k4) (d:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Ed g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Ee g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Ef (g:ℕ) (dA dO:L7) (l1:k4) (d:W J) (p0:ℕ):aa :=
 k4.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Ba g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F1 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:k4):aa :=
 let dA:=U4 e d pz f ws
 let dO:=V0 k e d pz f ws
 AA
  (k4.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (P4 ws fun _ l2 =>
      p6 ls
       (fun a b _ _ m g l n h tt=>F0 i e d pz f ws a b m g l n (j7 (n0 h)) tt)
       (fun a b _ _ m g l n h tt=>B2 k i e d pz f ws a b m g l n (j7 (n0 h)) tt)
       l2)
     (AA (Eg i ls dA dO j [a] a.s0) AC (Ba i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Ef i dA dO o [] 0)
  (beq ls 0)
def X0 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g3) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j6 e tt n u m l x a b fun nw=>A0 v z s fun r=>k nw r)
     (j8 e tt n u m l x a b fun nw=>A0 v z s fun r=>k nw r)
     t)
   (AA (o4 tt ws) (o5 z0 tt ws) t)
 AA (AA (AA (AA AB
   (let g:=sub (sub i a.c) b.c
    AA AB (q fun nw r=>AE (motive:=fun _=>aa) AB (fun g _=>h nw.tt g (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty)) (add g 1)) (beq (land g d) d))
   (ble (succ sz) j)) AC (AA AB
   (let o:=sub i b.c
    AA AB (q fun nw r=>AE (motive:=fun _=>aa) AB (fun o _=>h nw.tt o (nw::b::r)) (add o 1)) (beq (land o d) d))
   (beq (lor f b.s0) w))) AC (AA AB
   (let p:=sub i a.c
    AA AB (q fun nw r=>AE (motive:=fun _=>aa) AB (fun p _=>h nw.tt p (nw::a::r)) (add p 1)) (beq (land p d) d))
   (beq (lor f a.s0) w))) AC (AA AB (q fun nw r=>AE (motive:=fun _=>aa) AB (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def O0 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 p6 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (X0 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (X0 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def R9 (h j:u9) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Im (ls:ℕ) (j h:u9) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Il (ls:ℕ) (f j:u9) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Ej (ls:ℕ) (h:u9) (a:J) (ka:aa) (j:W J) (i:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Dt (h:u9) (a:J) (ka:aa) (j:W J) (i:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Ei (ls:ℕ) (j h:u9) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Dt h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Ek (e i:u9) (l1:f0) (g:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (R9 e i a ka h f [] d))
  l1 g p1
def El (ls:ℕ) (d g:u9) (l1:f0) (i:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Il ls d g a ka h f [] e) (Im ls d g a ka h f [] e) (ble a.tt ls))
     (R9 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Em (ls:ℕ) (h f:u9) (l1:f0) (i:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Ei ls h f a2 ka2 g d [] e) (Ej ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def y3 (ls:ℕ) (d e:u9) (l1:f0):aa :=
 AA
  (f0.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (El ls d e l1 [] 0)
     (AA (Em ls d e f [a] a.s1) AC (R9 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Ek d e l1 [] 0)
  (beq ls 0)
def O1 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:f0) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j6 d tt f i h e l a b fun nw=>z8 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o4 tt ws)
def O4 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:f0) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j8 d tt f i h e m a b fun nw=>z8 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o5 l tt ws)
def F5 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:f0) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j6 e tt m s h g l a b fun nw=>z8 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o4 tt ws)) (H8 q h g l d n p k)) (A5 q j h l d.s0 d.a0)) (beq (land i f) f)
def F7 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:f0) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j8 e tt m t h g l a b fun nw=>z8 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o5 s tt ws)) (H8 q h g l d n p k)) (A5 q j h l d.s0 d.a0)) (beq (land i f) f)
def Cs (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:f0) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j6 e tt i n h g o a b fun nw=>z8 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o4 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Cw (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:f0) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j8 e tt i o h g p a b fun nw=>z8 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o5 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def I3 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:f0) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (O1 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def I6 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:f0) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (O4 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def U8 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:f0) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (F5 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (O1 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def V1 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:f0) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (F7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (O4 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p8 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:f0) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Cs j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (F5 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (F5 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (O1 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def q0 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:f0) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Cw j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (F7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (F7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (O4 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def O9 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:f0) (tt:ℕ):aa :=
 AA
  (AA (I3 l e d pz h ws a b j f i k g tt)
       (U8 l e d pz h ws a b b j f i k g tt) kb)
  (AA (U8 l e d pz h ws a b a j f i k g tt)
       (p8 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def P3 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:f0) (tt:ℕ):aa :=
 AA
  (AA (I6 i m e d pz h ws a b k f j l g tt)
       (V1 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (V1 i m e d pz h ws a b a k f j l g tt)
       (q0 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Cm (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:f0):aa :=
 y3 ls (fun a _ b _=>I3 g e d pz f ws a b)
        (fun a _ b _=>I6 h g e d pz f ws a b) l1
def Dl (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Du pz e ws fun _ i =>
  y3 ls (O9 g e d pz f ws) (P3 h g e d pz f ws) i
def Dm (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I3 l e d pz k ws
 let drO:=I6 m l e d pz k ws
 let doA:=O9 l e d pz k ws
 let doO:=P3 m l e d pz k ws
 y3 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Dn (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I3 l e d pz k ws
 let drO:=I6 m l e d pz k ws
 let doA:=O9 l e d pz k ws
 let doO:=P3 m l e d pz k ws
 y3 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def K2 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0):aa :=
 AA
  (Lh (xor i dup) l1d
   (AA (u8 g i e h ls pz AC j ws ws []) AC (Dl g i e d ls pz f ws))
   (fun v1=>AA (u8 g i e h ls pz AC j ws ws []) AC (Dm g i e d ls pz f ws l1d v1))
   (Dn g i e d ls pz f ws l1d)
   (Cm g i e d ls pz f ws l1d))
  (AA (u8 g i e h ls pz AC j ws ws []) AC
   (Du pz e ws fun _ k =>
    y3 ls (p8 i e d pz AC f ws) (q0 g i e d pz AC f ws) k))
  (beq h i)
def Cj (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:f0) (tt:ℕ):aa :=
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
       (j6 e tt l n h f m a b fun nw =>
        z8 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o4 tt ws))
      (T5 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Cn (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:f0) (tt:ℕ):aa :=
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
       (j8 e tt l n h f m a b fun nw =>
        z8 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o5 t tt ws))
      (T5 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Dh (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j6 g tt w z0 j i p a b fun nw=>A0 n o f fun r=>k nw r)
     (j8 g tt w z0 j i p a b fun nw=>A0 n o f fun r=>k nw r)
     z)
    (AA (o4 tt ws) (o5 zb tt ws) z)
  AA
   (AA
    (AA AB
     (let x:=sub e b.c
      AA AB (z1 (xor i j) fun nw r=>AE (motive:=fun _=>aa) AB (fun x _=>u nw.tt x (nw::b::r)) (add x 1)) (beq (land x d) d))
     (beq (lor v b.s0) q))
    AC
    (AA AB
     (let y:=sub e a.c
      AA AB (z1 (xor i j) fun nw r=>AE (motive:=fun _=>aa) AB (fun y _=>u nw.tt y (nw::a::r)) (add y 1)) (beq (land y d) d))
     (beq (lor v a.s0) q)))
   AC
   (let h:=lor s l
    AA AB
     (let p:=xor i j
     AA AB
      (AA AB
       (z1 p fun nw r=>AE (motive:=fun _=>aa) AB (fun e _=>u nw.tt e (nw::r)) (add e 1))
       (Ck q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p6 ls z2 za l2
def P6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:f0):aa :=
 AA
  (y3 ls (fun a _ b _=>Cj h e d pz f ws a b)
          (fun a _ b _=>Cn i h e d pz f ws a b) j)
  (P4 ws fun _ l2=>Dh i h e d ls pz f ws l2)
  (beq g h)
def P7 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g3) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j6 g tt h l w p z a b fun nw=>A0 m o f fun r=>k nw r)
      (j8 g tt h l w p z a b fun nw=>A0 m o f fun r=>k nw r)
      v)
    (AA (o4 tt ws) (o5 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (l5 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 p6 ls x z2 l2
def W5 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=i0 ws;let d:=succ nk
 AA (AA AB
  (AA
   (P4 ws fun f l2=>AA AB (O0 k j h e d sz ls pz g ws l2) (beq f j))
   (Dw ws fun f l0=>AA AB (F1 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (w8 i ws)
def W9 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=i0 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (P4 ws fun d l2=>AA (u8 h k g d ls pz AC i ws ws []) AC (P7 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Kw ws fun d dup l1d=>K2 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Lk ws fun d m=>AA (u8 h k g d ls pz AB i ws ws []) AC (P6 h k g f d ls pz j ws m)) (beq sz e))
  (Dw ws fun d l0=>AA AB (F1 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (w8 l ws)
def y0 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w8 d ws,fun _ _ ws=>w8 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w9 AB d f ws,fun _ _ ws=>w9 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>B8 AB h d f ws,fun _ _ ws=>B8 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(W5 h d i g e (succ (succ k2)) ih0,W9 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l6 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (y0 g d e h f k).2 ls pz ws else (y0 g d e h f k).1 ls pz ws
lemma U6 (e d f g c k:ℕ):y0 e d f g c (k+3)=(W5 e d g c (shiftRight c 5) (k+2) (y0 e d f g c (k+2)).1,W9 e d g c (shiftRight c 5) (k+2) (y0 e d f g c (k+2)).1 (y0 e d f g c (k+2)).2):=by rfl
def v6 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g9:=if chkT then (if beq (c0 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def u4 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o5 v tt ws else o4 tt ws) then [] else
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
 let other:=lor pmCut (c0 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def D3 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g9
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=f5 j k g
  u4 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  u4 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  D3 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l4 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g9
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  D3 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J4 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g9 :=
 let tt:=xor h a.tt
 if !G0 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c0 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def x0 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g9
 | [],_,_=>[]
 | a::post,h,d =>
  J4 g i f e sz ls pz ws a d (h.reverse++post) post ++
  x0 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def q3 (f g e nk:ℕ) (p:aa×g9):W (aa×g9) :=
 let sz:=i0 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c0 AB p.2.ws) g then
   (l4 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (l4 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (x0 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma o2 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma o3 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g9->aa):(v6 d e g i h c).any f=if e then (beq (c0 AB c) d&&f ⟨i,h,c⟩) else if g then (l5 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold v6;cases e<;>cases g<;>cases beq (c0 AB c) d<;>cases l5 d c<;>simp
lemma kZ (f a b:J) (d e c:W J):c0 AB (f::a::b::f5 d e c)=lor (c6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f5,g8,p3,B0,z4,e7,i4];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c0 AB d).testBit r<;>cases (c0 AB e).testBit r<;>cases (c0 AB c).testBit r<;>rfl
lemma lF (f a:J) (d e c:W J):c0 AB (f::a::f5 d e c)=lor (lor (lor (lor (c6 d) (c6 e)) (c6 c)) f.s0) a.s0:=by
 simp only[f5,g8,p3,B0,z4,e7,i4];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c0 AB d).testBit r<;>cases (c0 AB e).testBit r<;>cases (c0 AB c).testBit r<;>rfl
def m4 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o5 w tt ws else o4 tt ws) then [] else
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
 let r:=m6 v z p
 let other:=lor pmCut (c0 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma jZ (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g9->aa):(m4 i j g d f o q p m a b (e7 d a) (e7 d b) (lor (c0 d []) (c0 d e)) [] e c h).any P=(u4 i j g d f o q p m a b (e7 d a) (e7 d b) (lor (c0 d []) (c0 d c)) (f5 [] c e) e h).any P:=by
 have l:lor (lor (c0 d []) (c0 d e)) (c0 d c)=lor (lor (c0 d []) (c0 d c)) (c0 d e):=by
  simp only[y4,i4,Nat.zero_or];exact bh _ _
 have r:m6 [] e c=f5 [] c e:=by simp[m6,f5,t8]
 unfold m4 u4;simp only[l,r,List.isEmpty_nil]
lemma P0 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma jV (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g9->aa):(m4 l s i d j sz m p ws a b (e7 d a) (e7 d b) (lor (c0 d (e++[h])) (c0 d g)) (e++[h]) g f c).any P=(u4 l s i d j sz m p ws b a (e7 d b) (e7 d a) (lor (c0 d (f++[h])) (c0 d g.reverse)) (f5 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (c0 d (e++[h])) (c0 d g)) (c0 d f) =
   lor (lor (c0 d (f++[h])) (c0 d g.reverse)) (c0 d e):=by
  simp only[B0,p3,y4,z4,i4,co];apply au;intro r;simp only[ar];cases (c0 d e).testBit r<;>cases (e7 d h).testBit r<;>cases (c0 d g).testBit r<;>cases (c0 d f).testBit r<;>rfl
 have hr:m6 (e++[h]) g f=f5 (f++[h]) g.reverse e:=by simp[nM,f5]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j2 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j2 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[P0 c a.tt b.tt];cases h1:j2 m a.tt b.tt _<;>cases h2:j2 m b.tt a.tt _
  . rfl
  . exfalso;rw[D4] at h2;rw[(D4 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[D4] at h1;rw[(D4 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold m4 u4;dsimp only;rw[v]
 simp only[y,hr,a1,P0 c a.tt b.tt,t,a0,P0 c a.b b.b,
  P0 c a.lo b.lo,P0 c a.hi b.hi,q]
 cases j2 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then o5 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else o4 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma E9 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BT d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BT d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma v0 {c a b z:ℕ} (h:j2 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (D4 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma J8 {c a b z:ℕ} (h:c < z):j2 c a b z=AC:=(D4 ..).mpr (inr (inr (inr h)))
lemma Lo {c a b z:ℕ} (h:b=c):j2 c a b z=AC:=(D4 ..).mpr (inr (inr (inl h)))
lemma jY (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g9->aa):∀ j g,(D3 q v i d e sz ls pz ws a (e7 d a) l j g (lor (c0 d l) (c0 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(u4 q v i d e sz ls pz ws a b (e7 d a) (e7 d b) (lor (c0 d l) (c0 d (o++g))) (f5 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (c0 d p) (c0 d m)) (e7 d b)=lor (c0 d p) (c0 d (b::m)):=fun p m b=>by
  change (c0 d p|||c0 d m)|||e7 d b=c0 d p|||(e7 d b|||c0 d m);rw[bg,bh (c0 d m) (e7 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[D3,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[D3,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases E9 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma kA (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g9->aa):∀ l f,(l4 p r j d i sz ls pz ws l f (c0 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(u4 p r j d i sz ls pz ws a b (e7 d a) (e7 d b) (lor (c0 d (m++f)) (c0 d g)) (f5 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (c0 d v) (e7 d x)=c0 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,c0 d f=lor (c0 d f) (c0 d []):=fun f=>by change c0 d f=c0 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[l4,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[l4,ap,ae,q,ih (a::f)];rw[h0 f,jY];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases E9 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Ji (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g9->aa):(l4 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f3 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(m4 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c0 d g) (c0 d e)) g e c s).any P=AC:=by
 have o:=kA j m i d f y ls z p P p [];simp only[y4,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then u4 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c0 d g) (c0 d e)) (f5 g e c) c s
   else m4 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c0 d g) (c0 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases E9 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jZ] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jV,AO] using r
 cases p with
 | nil=>simp only[f3];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f3];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma X5 (x:J) (c:W J):lor (e8 c) x.s1=e8 (x::c):=bh _ _
lemma G3 (x:J) (c:W J):lor (c6 c) x.s0=c6 (x::c):=bh _ _
lemma A3 (p m:W J) (x:J):lor (lor (e8 p) (e8 m)) x.s1=lor (e8 p) (e8 (x::m)):=by change (e8 p|||e8 m)|||x.s1=e8 p|||(x.s1|||e8 m);rw[bg,bh (e8 m) x.s1]
lemma q4 (p m:W J) (x:J):lor (lor (c6 p) (c6 m)) x.s0=lor (c6 p) (c6 (x::m)):=by change (c6 p|||c6 m)|||x.s0=c6 p|||(x.s0|||c6 m);rw[bg,bh (c6 m) x.s0]
lemma X4 (p:W J):e8 p=lor (e8 p) (e8 []):=by change e8 p=e8 p|||0;simp
lemma G2 (p:W J):c6 p=lor (c6 p) (c6 []):=by change c6 p=c6 p|||0;simp
lemma rK (a:J):a.s1=e8 [a]:=by change a.s1=a.s1|||0;simp
lemma Pd (a:J):a.s0=c6 [a]:=by change a.s0=a.s0|||0;simp
lemma F9 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma B6 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma z7 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma J5 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Jt (o:ℕ) (k2:W J) (y v:t6):let S1 p m:=lor (e8 p) (e8 m)
  let S0 p m:=lor (c6 p) (c6 m)
  let Hit a b e c d :=
   (j2 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e8 d) (S0 e c) (c6 d) e c (e6 d) (land a.tt b.tt)=AC) \/
   (j2 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e8 d) (S0 e c) (c6 d) e c (e6 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p6 o y v (e6 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p6 o y v (e6 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases E9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases E9 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (A7 y v a e (e6 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[A7,e6,d2]
  | cons b d ih =>
   intro c o0;unfold A7 at ih ⊢;dsimp only[e6];rw[g1,g1,ae,ae,s];dsimp only[S1,S0];rw[A3,q4,ih (b::c) o0];have hp:∀ t,j2 o a.tt b.tt t=AC:=fun t=>(D4 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (M1 o y v a e (e6 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M1,e6,d2]
  | cons b d ih =>
   intro c g l e1;unfold M1 at ih ⊢;dsimp only[e6];rw[g1,ae,s];dsimp only[S1,S0];rw[A3,q4,ih (b::c) g l e1];apply or_congr_left;simp only[i7,O8,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Lo (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,J8 (F9 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (v0 i g l e2) (Nat.not_lt.mpr (le_trans (I1 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (v0 i g l e2) (Nat.not_lt.mpr (le_trans (I1 a.tt b.tt) e1))
       . exact absurd (v0 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (M0 o y v a e (e6 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M0,e6,d2]
  | cons b d ih =>
   intro c g l e3;unfold M0 at ih ⊢;dsimp only[e6];rw[g1,g1,ae,ae,s];dsimp only[S1,S0];rw[A3,q4,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j2 o a.tt b.tt (lor a.tt b.tt)=AC:=J8 (lt_of_lt_of_le e3 (V4 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i7];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Lo (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,J8 (F9 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (v0 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (v0 i g l e2) (Nat.not_lt.mpr (le_trans (Cc a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (D8 o v a e (e6 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D8 o v a e (e6 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D8;simp only[e6];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (i8 d))) o
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i7] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨J8 (F9 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[A3,q4] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (v0 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (I1 a.tt c2.tt) e1))
      . exact v0 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (i8 d))) o=AB:=B6 (lt_of_lt_of_le m0 (mD (ws:=b::d) b2));simp only[c3,g1,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i7];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (v0 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (I1 a.tt b.tt) e1))
       . simp only[B6 (v0 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[A3,q4];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (D6 v a e (e6 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e8 d) (S0 e (m1++c)) (c6 d) e (m1++c) (e6 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[D6,e6,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold D6 at ih ⊢;dsimp only[e6];rw[g1,ae];dsimp only[S1,S0];rw[A3,q4,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases E9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (D7 o y v a e (e6 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->D7 o y v a e (e6 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j2 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>J8 (lt_of_lt_of_le e3 (V4 a.tt x.tt));unfold D7;simp only[e6];constructor
   . intro h;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i7] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨J8 (F9 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[A3,q4] at h3;exact inr (ih1 h3)
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[A3,q4] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[g1,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i7];have s1:=v0 i g l (b1 b (by simp));simp only[B6 (lt_of_lt_of_le s1 (Cc a.tt b.tt)),B6 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[A3,q4];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Kp (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e8 j) (S0 e (m1++c)) (c6 j) e (m1++c) (e6 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (v0 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cc a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g1,ae];rcases E9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[A3,q4];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(D9 y v (e6 f) r (e8 r) (c6 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[D9,e6,d1]
  | cons a a1 ih=>intro r o0;unfold D9 at ih ⊢;dsimp only[e6];rw[g1,ae,b0,X5,G3,ih (a::r) o0,X4 r,G2 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(K3 o y v (e6 f) r (e8 r) (c6 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[K3,e6,d1]
  | cons a a1 ih =>
   intro r g;unfold K3 at ih ⊢;dsimp only[e6];rw[g1,ae,b0,X5,G3,ih (a::r) g,X4 r,G2 r,i7];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (F9 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (E0 o y v (e6 f) r (e8 r) (c6 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->E0 o y v (e6 f) r (e8 r) (c6 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold E0;simp only[e6];constructor
   . intro h;cases c3:ble (lor a2.tt (i8 a0)) o
     . simp only[c3,g1,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[X4 r,G2 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (F9 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[X5,G3] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (i8 a0)) o=AB:=by
      apply B6;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (v0 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (I1 r1.tt c2.tt) (Kp (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (v0 i g (b1 r1 k0) (b1 c2 k3)) (mE (ws:=a2::a0) k0 k3)
     simp only[c3,g1,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g7 | s0
     . left;rw[X4 r,G2 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (F9 q)).2 (fun z hz=>b1 z (by simp[hz])) g7
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g7
     . right;rw[X5,G3];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p6;rw[i7];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e6];rw[i7];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[g1,ae,<- r0,b0,rK,Pd];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma lW (p:J->aa) (r:ℕ) (h j:u9) (l o:t6) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e8 g) c e (f4 p g) tt=l a b f (e8 g) (lor (c6 c) (c6 e)) (c6 g) c e (e6 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e8 g) c e (f4 p g) tt=o a b f (e8 g) (lor (c6 c) (c6 e)) (c6 g) c e (e6 g) tt) (ws:W J):y3 r h j (f4 p ws)=p6 r l o (e6 ws):=by
 have t:∀ a c d e f,R9 h j a (p a) c (f4 p d) e f=A7 l o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[R9,A7,f4,e6] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Im r h j a (p a) c (f4 p d) e f=M1 r l o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Im,M1,f4,e6] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Il r h j a (p a) c (f4 p d) e f=M0 r l o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Il,M0,f4,e6] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Ej r j a (p a) c (f4 p d) e f=D8 r o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ej,D8,f4,e6] at m ⊢;rw[hO,q4,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Dt j a (p a) c (f4 p d) e f=D6 o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Dt,D6,f4,e6] at m ⊢;rw[hO,q4,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Ei r h j a (p a) c (f4 p d) e f=D7 r l o a c (e6 d) e f (lor (c6 c) (c6 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ei,D7,f4,e6] at m ⊢;rw[hA,hO,q4,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Ek h j (f4 p d) c i=D9 l o (e6 d) c i (c6 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Ek,D9,f4,e6] at m ⊢;rw[G3,m,G2 c,t]
 have y:∀ d c i,El r h j (f4 p d) c i=K3 r l o (e6 d) c i (c6 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[El,K3,f4,e6] at m ⊢;rw[G3,m,G2 c,b1,b0,t]
 have v:∀ d c i,Em r h j (f4 p d) c i=E0 r l o (e6 d) c i (c6 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Em,E0,f4,e6] at m ⊢;rw[G3,m,G2 c,a1,a0]
 unfold y3 p6;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f4,e6] at hg ⊢;rw[Pd a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Jh (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):F1 r m i d t pz k s (j7 (f3 s))=p6 t (fun a b _ _ f o c g h tt=>F0 m i d pz k s a b f o c g (j7 (n0 h)) tt) (fun a b _ _ f o c g h tt=>B2 r m i d pz k s a b f o c g (j7 (n0 h)) tt) (e6 (f3 s)):=by
 let dA:=U4 i d pz k s;let z:=V0 r i d pz k s;let fA:t6:=fun a b _ _ f o c g h tt=>F0 m i d pz k s a b f o c g (j7 (n0 h)) tt;let v:t6:=fun a b _ _ f o c g h tt=>B2 r m i d pz k s a b f o c g (j7 (n0 h)) tt
 have hF:∀ a c e g j f,Ba m dA z a a.tt a.lo a.hi c (j7 e) g f=A7 fA v a c (e6 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ba,A7,j7,e6] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,F0,B2];rw[k5]
 have c2:∀ a c e g j f,Ee m t z a a.tt a.lo a.hi c (j7 e) g f=D8 t v a c (e6 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ee,D8,j7,e6] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B2];rw[k5]
 have a0:∀ a c e g j f,Dr m z a a.tt a.lo a.hi c (j7 e) g f=D6 v a c (e6 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Dr,D6,j7,e6] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B2];rw[k5]
 have c3:∀ a c e g j f,Ed m t dA z a a.tt a.lo a.hi c (j7 e) g f=D7 t fA v a c (e6 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ed,D7,j7,e6] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,F0,B2];rw[k5]
 have c1:∀ e c p l,Ef m dA z (j7 e) c l=D9 fA v (e6 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[Ef,D9,j7,e6] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Eg m t dA z (j7 e) c l=E0 t fA v (e6 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Eg,E0,j7,e6] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change F1 r m i d t pz k s (j7 (f3 s))=p6 t fA v (e6 (f3 s));unfold F1;cases h0:beq t 0
 . cases b1:f3 s with
   | nil=>unfold p6;simp only[h0,j7,e6]
   | cons a y =>
    dsimp only[j7];cases b2:beq a.tt t
    . rw[F8,b1]
    . unfold p6;simp only[h0,e6,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p6;simp only[h0];exact c1 (f3 s) [] 0 0
lemma I0 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:t6) (v:∀ a b e f c,f3 o=e.reverse++a::(f.reverse++b::c)->j2 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e8 e) (e8 f)) (e8 c) (lor (c6 e) (c6 f)) (c6 c) e f (e6 c) (land a.tt b.tt)=AC->(m4 m p i d g y q z o a b (e7 d a) (e7 d b) (lor (c0 d e) (c0 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f3 o=e.reverse++a::(f.reverse++b::c)->j2 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e8 e) (e8 f)) (e8 c) (lor (c6 e) (c6 f)) (c6 c) e f (e6 c) (lor a.tt b.tt)=AC->(m4 m p i d g y q z o a b (e7 d a) (e7 d b) (lor (c0 d e) (c0 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):p6 q j l (e6 (f3 o))=AC->(l4 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Jt q (f3 o) j l).1 h;rw[Ji];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma H7 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:t6) (v:∀ a b e f c,f3 p=e.reverse++a::(f.reverse++b::c)->(m4 o q h d g y r z p a b (e7 d a) (e7 d b) (lor (c0 d e) (c0 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j2 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e8 e) (e8 f)) (e8 c) (lor (c6 e) (c6 f)) (c6 c) e f (e6 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f3 p=e.reverse++a::(f.reverse++b::c)->(m4 o q h d g y r z p a b (e7 d a) (e7 d b) (lor (c0 d e) (c0 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j2 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e8 e) (e8 f)) (e8 c) (lor (c6 e) (c6 f)) (c6 c) e f (e6 c) (lor a.tt b.tt)=AC):(l4 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->p6 r i m (e6 (f3 p))=AC:=by
 intro l;rw[Ji] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Jt r (f3 p) i m).2 (((I9 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma U7 (g:J->aa) (o:ℕ) (c f:u9) (l:W J):y3 o c f (f4 g l)=p6 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f4 g (n0 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f4 g (n0 e)) m) (e6 l) :=
 lW g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[k5]) (fun _ _ _ _ _ _ _=>by simp only[k5]) l
lemma U5 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then B2 l h d (shiftRight d 5) q k p a b g (c6 e) m o (j7 e) (lor a.tt b.tt) else F0 h d (shiftRight d 5) q k p a b g (c6 e) m o (j7 e) (land a.tt b.tt)) (j2 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(m4 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=B6 (by omega);have i:ble (succ (succ c)) c=AB:=B6 (by omega)
 cases f<;>(
  unfold F0 U4 B2 V0 j6 j8 m4;simp only[i7,oF,mC,g8,ak,ad,↓reduceIte];first
  | (cases j2 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c0 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases o4 (land a.tt b.tt) p<;>simp[j,i,o3])
  | (cases j2 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c0 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases o5 l (lor a.tt b.tt) p<;>simp[j,i,o3]))
lemma Kk (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):F1 e f d (shiftRight d 5) r q k o (j7 (f3 o))=AC->(l4 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Jh] at h;refine I0 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[k5] at p
 all_goals first
  | (have g:=U5 e f d c r q k o AB a b (lor (c6 i) (c6 j)) i j l;simp only[ad,↓reduceIte,e7,g8] at g ⊢;rw[<- g];exact g4 m p)
  | (have g:=U5 e f d c r q k o AC a b (lor (c6 i) (c6 j)) i j l;simp only[↓reduceIte,e7,g8] at g ⊢;rw[<- g];exact g4 m p)
lemma Ju (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(l4 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->F1 e f d (shiftRight d 5) q p k j (j7 (f3 j))=AC:=by
 intro m;rw[Jh];refine H7 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=U5 e f d c q p k j AB a b (lor (c6 h) (c6 i)) h i l;simp only[ad,↓reduceIte,e7,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f6 o;exact ⟨r,by simpa only[k5,g8] using v⟩)
  | (have g:=U5 e f d c q p k j AC a b (lor (c6 h) (c6 i)) h i l;simp only[↓reduceIte,e7,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f6 o;exact ⟨r,by simpa only[k5,g8] using v⟩)
lemma U9 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (X0 i a0 d (shiftRight d 5) e p r k ws f a b y (c6 g) t z (e6 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j2 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (m4 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=J5 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold X0 j6 j8 m4
 simp only[i7,O8,t7,k5,g8,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j2 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o4 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j2 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o5 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,o2,o3];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma mL (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):O0 e f d (shiftRight d 5) c p r q k o (e6 (f3 o))=AC->(l4 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold O0 at h;refine I0 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=U9 e f d c p r q k o t AB a b (lor (c6 i) (c6 j)) i j l;simp only[ad,↓reduceIte,e7,g8] at g ⊢;rw[<- g];exact g4 m v)
  | (have g:=U9 e f d c p r q k o t AC a b (lor (c6 i) (c6 j)) i j l;simp only[↓reduceIte,e7,g8] at g ⊢;rw[<- g];exact g4 m v)
lemma kT (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(l4 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->O0 e f d (shiftRight d 5) c o r q k j (e6 (f3 j))=AC:=by
 intro m;unfold O0;refine H7 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=U9 e f d c o r q k j t AB a b (lor (c6 h) (c6 i)) h i l;simp only[ad,↓reduceIte,e7,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f6 p;exact ⟨v,by simpa only[g8] using z⟩)
  | (have g:=U9 e f d c o r q k j t AC a b (lor (c6 h) (c6 i)) h i l;simp only[↓reduceIte,e7,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f6 p;exact ⟨v,by simpa only[g8] using z⟩)
lemma Cq (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,u8 l o g i ls pz c f z m e=AC->(x0 l o g d y ls pz z m e (c6 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (u8 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[g1,ae] at h;simp only[x0,ap,ae];rcases h with j | h2
  . left;unfold J4;simp only[Dp,Lu,g8] at j;obtain ⟨_,j⟩:=f6 j;obtain ⟨hp,j⟩:=f6 j;obtain ⟨hg,j⟩:=f6 j;obtain ⟨hf,j⟩:=f6 j;rw[g1,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,o2,List.any_cons,any_nil,bl,q,aj,<- a2,g8,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f6 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f6 p;obtain ⟨t,p⟩:=f6 p;obtain ⟨a1,p⟩:=f6 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c6 (a::e)=lor (c6 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma E5 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:f0) (o:ℕ):I3 h d c l k m a b g e i j f o=p8 h d c l AB k m a AB b AB g e i j f o:=by
 unfold I3 p8;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i7]
lemma E6 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:f0) (p:ℕ):I6 g i d c m k o a b h e j l f p=q0 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold I6 q0;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i7]
lemma J0 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:f0) (p:ℕ):O9 j d c q k o a m b l h e g i f p=p8 j d c q AB k o a m b l h e g i f p:=by
 unfold O9;cases m<;>cases l
 . exact E5 ..
 . simp[U8,p8,i7]
 . simp[U8,p8,i7]
 . rfl
lemma J3 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:f0) (q:ℕ):P3 g l d c r k p a o b m i e h j f q=q0 g l d c r AB k p a o b m i e h j f q:=by
 unfold P3;cases o<;>cases m
 . exact E6 ..
 . simp[V1,q0,i7]
 . simp[V1,q0,i7]
 . rfl
lemma Bu {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:f0} {q:ℕ}:p8 l d c o m k p a AB b AB i e g j f q=AC->p8 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p8;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i7]<;>tauto
lemma Bw {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:f0} {r:ℕ}:q0 g m d c p o k q a AB b AB j e i l f r=AC->q0 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold q0;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i7]<;>tauto
abbrev f1 (guard:ℕ) (isOr:aa) (a b:J):J :=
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
abbrev F6 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 z3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (z3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    z3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    z3 (xor zlo zhi) fun zs1 =>
    z3 (lor (lor (lor (e8 pre) (e8 mid)) (e8 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (z3 (land zlo zs1) fun zs0=>z3 (xor zs1 zs0) fun za0=>AA (j6 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A0 pre mid (e6 post) fun r=>k nw r) (j8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A0 pre mid (e6 post) fun r=>k nw r) isOr) (AA (o4 tt ws) (o5 cell tt ws) isOr)
     AA (AA (AA (z3 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (l5 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (z3 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (z3 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Jq (f a b:J) (d e c:W J):c0 AB (AA (f::b::a::m6 d e c) (f::a::b::m6 d e c) d.isEmpty)=lor (c6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::m6 d e c) (f::a::b::m6 d e c) d.isEmpty)
   (f::a::b::f5 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B1 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B1 d e c)))
 rw[J2 AB g];exact kZ f a b d e c
lemma C8 (f a:J) (d e c:W J):c0 AB (f::a::m6 d e c)=lor (lor (lor (lor (c6 d) (c6 e)) (c6 c)) f.s0) a.s0:=by rw[J2 AB (List.Perm.cons f (List.Perm.cons a (B1 d e c)))];exact lF f a d e c
lemma T6 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(m4 g t c d f y p o j a b (e7 d a) (e7 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j2 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then o5 g (lor a.tt b.tt) j else o4 (land a.tt b.tt) j)=AC:=by
 unfold m4 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j2 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o4 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j2 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o5 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma T0 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\F6 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(m4 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e8 b0) (e8 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=J5 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=z7 (by omega);have y:beq (succ sz) c=AB:=z7 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[F6,ad,↓reduceIte] at d h;rw[j5] at h;obtain ⟨q,h⟩:=f6 h;rw[j5,j5,j5,j5,g1,g1,g1,ae,ae,ae] at h;unfold m4;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,k6];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f6 h1;obtain ⟨j,h1⟩:=f6 h1;simp only[k6] at f;rw[j5,j5] at h1
      (first | unfold j6 at h1 | unfold j8 at h1);simp only[t7,k5] at h1
      simp only[j,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f6 m;simp only[k6] at f;rw[j5] at m;obtain ⟨p,m⟩:=f6 m;obtain ⟨j,m⟩:=f6 m;rw[j5,j5] at m;(first | unfold j6 at m | unfold j8 at m);simp only[t7,k5] at m;simp only[j,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f6 l;simp only[k6] at f;rw[j5] at l;obtain ⟨o,l⟩:=f6 l;obtain ⟨j,l⟩:=f6 l;rw[j5,j5] at l;(first | unfold j6 at l | unfold j8 at l);simp only[t7,k5] at l;simp only[j,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j5] at g;obtain ⟨i,g⟩:=f6 g;obtain ⟨j,g⟩:=f6 g;rw[j5,j5] at g
      (first | unfold j6 at g | unfold j8 at g);simp only[t7,k5] at g
      simp only[j,ah,ad,↓reduceIte,ap,o2,o3,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f6 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=T6 (by simpa only[e7] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold m4 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,k6,ap,o2,o3,ae] at h;refine ⟨d,?_⟩;simp only[F6,ad,↓reduceIte];rw[j5];apply g4 q;rw[j5,j5,j5,j5,g1,g1,g1,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- k6] at f;apply g4 f;apply g4 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- k6] at f;apply g4 f;rw[j5];apply g4 p;apply g4 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- k6] at f;apply g4 f;rw[j5];apply g4 o;apply g4 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j5];apply g4 i;apply g4 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t7,k5]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g4 b2 hn)
lemma oT (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):K2 p j c (shiftRight c 5) (c6 m) (d9 m) ls pz a1 i m (f4 (fun _=>AB) (f3 m))=AC->(l4 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/u8 p j c (c6 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=J5 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=z7 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=z7 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f3 m=f.reverse++a::(g.reverse++b::e) ->
   j2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then q0 p j c (shiftRight c 5) pz (beq (c6 m) j) i m a (ck a) b (ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 o e) (lor a.tt b.tt)
    else p8 j c (shiftRight c 5) pz (beq (c6 m) j) i m a (ck a) b (ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 o e) (land a.tt b.tt))=AC ->
   (m4 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e8 f) (e8 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,H8 j (f1 c l a b).s0 (f1 c l a b).s1 (f1 c l a b).a0 kw f g (f4 o e)=l5 j (f1 c l a b::kw::m6 f g e):=fun kw=>by
   rw[Jp,o8,<- T2]
  have d1:c0 AB (AA (f1 c l a b::b::a::m6 f g e) (f1 c l a b::a::b::m6 f g e) f.isEmpty)=lor (c6 (f3 m)) (f1 c l a b).s0:=by
   rw[Jq,<- a2]
  cases l<;>(
   simp only[p8,q0,ad,↓reduceIte] at c3 h;simp only[f1,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f6 h;rw[g1,g1,g1,ae,ae,ae] at h;unfold m4;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,k6];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f6 h1;(first | unfold O1 at h1 | unfold O4 at h1);obtain ⟨hf,h1⟩:=f6 h1;simp only[k6] at q
     (first | unfold j6 at h1 | unfold j8 at h1);simp only[z6,o8] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f6 v;obtain ⟨q,v⟩:=f6 v;simp only[k6] at q;(first | unfold F5 at v | unfold F7 at v);obtain ⟨l1,v⟩:=f6 v;obtain ⟨b0,v⟩:=f6 v;simp only[k6] at b0;obtain ⟨c1,v⟩:=f6 v;obtain ⟨hf,v⟩:=f6 v
     (first | unfold j6 at v | unfold j8 at v);simp only[z6,o8] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f6 t;obtain ⟨q,t⟩:=f6 t;simp only[k6] at q;(first | unfold F5 at t | unfold F7 at t);obtain ⟨l0,t⟩:=f6 t;obtain ⟨b0,t⟩:=f6 t;simp only[k6] at b0;obtain ⟨c1,t⟩:=f6 t;obtain ⟨hf,t⟩:=f6 t
     (first | unfold j6 at t | unfold j8 at t);simp only[z6,o8] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f6 h4;have e1:c6 (f3 m)=j:=by rw[E8];exact beq_eq.mp k3
     (first | unfold Cs at h4 | unfold Cw at h4);obtain ⟨d2,h4⟩:=f6 h4;obtain ⟨k2,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j6 at h4 | unfold j8 at h4);simp only[z6,o8] at h4;simp only[hf,ah,ad,↓reduceIte,ap,o2,o3,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:u9),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p8 j c (shiftRight c 5) pz (beq (c6 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->q0 p j c (shiftRight c 5) pz (beq (c6 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   y3 ls fA fO (f4 o (f3 m))=AC->(l4 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[U7] at c2
  exact I0 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e7,k6] using b1 o AB a b f g e a2 hp (by simpa only[k5,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e7,k6] using b1 o AC a b f g e a2 hp (by simpa only[k5,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold K2;cases r:beq (c6 m) j
 . rw[Kq,o8,Ky];cases (f3 m).filter (fun w=>!m2 (xor j (d9 m)) w) with
   | nil =>
    rw[g1,ae];rintro (q | hu)
    . left;unfold Dl at q;rw[W2] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,J0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,J3];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g1,ae];rintro (q | hu)
     . left;unfold Dm at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J0] at h;exact h) | (rw[E5] at h;exact Bu h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J3] at h;exact h) | (rw[E6] at h;exact Bw h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Dn at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J0] at h;exact h) | (rw[E5] at h;exact Bu h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J3] at h;exact h) | (rw[E6] at h;exact Bw h)) q
     | cons _ _=>intro q;left;unfold Cm at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E5] at h;exact Bu h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E6] at h;exact Bw h) q
 . rw[g1,ae];rintro (q | hu)
   . left;rw[W2] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma oS (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):P6 o i d (shiftRight d 5) (c6 ws) ls pz k ws (f4 (fun _=>AB) (f3 ws))=AC->(l4 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=J5 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=B6 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=z7 (by omega);unfold P6;cases beq (c6 ws) i
 . intro a2;rw[U7] at a2;refine I0 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Cj,Cn] at h;simp only[k5] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨b0,h⟩:=f6 h;obtain ⟨j,h⟩:=f6 h;obtain ⟨l,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[k6] at hb j;rw[g1] at j;(first | unfold j6 at h | unfold j8 at h);simp only[z6,o8] at h;unfold m4;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,o2,o3,ae,bl,e7];first
    | (have r:=T1 i (f1 d AB a b) f g (f4 (fun _=>AB) e);simp only[o8,<- C9,f1,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=T1 i (f1 d AC a b) f g (f4 (fun _=>AB) e);simp only[o8,<- C9,f1,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[F8];unfold Dh;refine I0 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f6 h;rw[g1,ae] at h;unfold m4;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e7];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f6 p;simp only[k6] at hb;obtain ⟨j,p⟩:=f6 p;simp only[k6] at j;obtain ⟨l,p⟩:=f6 p;obtain ⟨hf,p⟩:=f6 p
      (first | unfold j6 at p | unfold j8 at p);simp only[t7,k5] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o2,o3,ae,bl];first
      | (have r:=U0 i (f1 d AB a b) f g (e6 e);simp only[k5,<- C9,f1,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=U0 i (f1 d AC a b) f g (e6 e);simp only[k5,<- C9,f1,↓reduceIte] at r;rw[r] at l)
      rw[g1] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g1,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f6 h2;obtain ⟨b2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j6 at h2 | unfold j8 at h2);simp only[t7,k5] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o2,o3,ae,bl];first
        | (have t:=(C8 (f1 d AB a b) a f g e).symm;simp only[f1,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C8 (f1 d AC a b) a f g e).symm;simp only[f1,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f6 h3;obtain ⟨b1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j6 at h3 | unfold j8 at h3);simp only[t7,k5] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o2,o3,ae,bl];first
        | (have t:=(C8 (f1 d AB a b) b f g e).symm;simp only[f1,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C8 (f1 d AC a b) b f g e).symm;simp only[f1,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma oU (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):P7 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e6 (f3 j))=AC->(l4 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold P7
 exact I0 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e7,k6] using (T0 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[F6,j5,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e7,k6] using (T0 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[F6,j5,↓reduceIte] using h⟩)
lemma oG (e i r g d f:ℕ) (p:aa×g9):l6 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(w8 i p.2.ws||(q3 e g d (succ (succ f)) p).any (fun q=>l6 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold l6 q3;simp only[z,ad,↓reduceIte,ai,al,U6];unfold W5;simp only[g1,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f6 c;cases s:beq (i0 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[F8,g8] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn]
       have b1:i0 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:i0 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact mL e g d (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[W8,g8] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Kk e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold l6 q3;simp only[z,↓reduceIte,ah,an,U6];unfold W9;simp only[g1,W8,F8,Kx,Kh,g8,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f6 c;have a0:i0 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (i0 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:i0 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (i0 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:i0 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (i0 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (i0 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (i0 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact oU e g d (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Cq e g d (c0 AB p.2.ws) (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (i0 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases oT e g d (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g8] using c) with hb | y
           . exact inl hb
           . exact inr (Cq e g d (c0 AB p.2.ws) (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g8] using y))
       . rw[m] at c;rw[ae] at c;have a2:i0 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact oS e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g8] using hb)
         . right
           have c1:AB=ble (succ (i0 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (i0 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Cq e g d (c0 AB p.2.ws) (succ (succ (succ f))) (i0 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Kk e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma Bx (e c f g d m:ℕ) (o:W (aa×g9)) (j:o.all (fun p=>!w8 c p.2.ws)=AC) (i:(o.flatMap (q3 e g d (succ (succ m)))).all (fun q=>!l6 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!l6 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:w8 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:l6 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=oG e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (q3 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma T8 (f c e g d l:ℕ) (j:W g9) (i:j.all (fun s=>!w8 c s.ws)=AC) (h:(j.flatMap (fun s=>q3 f g d (succ (succ l)) (AC,s))).all (fun q=>!l6 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!l6 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=Bx f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g2 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A4 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g2 l)) d) d&&beq (c0 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else AC)
end FastEval
section Soundness
def O7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d7 x l<=1/\(d7 x l=1->P l)
structure e9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u6 pairs w.tt
 hhi:w.hi=u5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o9 lanes.length^^^w.c
lemma p5 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e9 M d c w):O7 w.c c.length (fun l=>h5 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ v3 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,w4];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Di p n;refine ⟨m,fun g=>(A9 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n8 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,v5,v4];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n9 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v5,v4];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma x7 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,v5,v4];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma nD {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma pY {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e9 M d c a) (f:e9 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e9 M d c ⟨y,o,v,t,m,z,s,r,q,o9 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[D0,e.sub,f.sub]
 . rw[e.hlo,f.hlo,pU]
 . rw[e.hhi,f.hhi,pD]
 . refine ⟨v3 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[w4];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Di u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D0];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v9 e.hb.1,fun l g=>?_⟩;rw[x8];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=W7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D0,uP (j i).1,vP (j i).2,cg]
lemma qN {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e9 M d c a) (f:e9 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e9 M d c ⟨y,o,v,t,m,z,s,r,q,o9 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[F4,e.sub,f.sub]
 . rw[e.hlo,f.hlo,qL]
 . rw[e.hhi,f.hhi,qA]
 . refine ⟨v9 e.ha.1,fun l g=>?_⟩;rw[x8];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=W7 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F4,uP (j i).1,vP (j i).2];rfl
 . refine ⟨v3 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[w4];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Di u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F4];rcases j i with h | h
   . rw[uP h,bh,N5 (by rw[bi,cg])]
   . rw[vP h,N5 (by rw[bi,cg])]
lemma pZ {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e9 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e9 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,pV (fun o h=>(j o h).1)]
 . rw[e.hhi,pE (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,v5,v4];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[N6 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[N6 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma nU {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e9 M j c a) (q:e9 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d7 r l) (a0:∀ l < c.length,d7 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e9 M j c w->∀ l < c.length,¬(d7 w.a l=1/\d7 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=By c.length r (a.c&&&b.c) o (v9 (p5 i).1) (fun l e=>by
  rw[x8];have h0:=a0 l e;have h1:=((p5 i).2 l e).1;have h2:=((p5 q).2 l e).1;have h3:=(W7 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d7 d l<=1/\d7 d l+d7 (a.c&&&b.c) l=d7 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n4 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n4 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact lO c.length _ _ t.1 s.1 (fun l e=>by
   change d7 (r - d) l=d7 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d7 a.nc l=1^^^(d7 a.a l|||d7 a.b l)/\d7 b.nc l=1^^^(d7 b.a l|||d7 b.b l) /\
   d7 a.c l=d7 a.a l|||d7 a.b l/\d7 b.c l=d7 b.a l|||d7 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Cx,Bv _ _ e,w4],
   by rw[q.hnc,q.hc,Cx,Bv _ _ e,w4],
   by rw[i.hc,w4],by rw[q.hc,w4]⟩
 cases m<;>simp only[↓reduceIte,ad,i6,i4]
 . exact b0 _ _ (v3 (v9 i.ha.1) (v9 q.ha.1))
    (v3 (v3 i.ha.1 q.ha.1) (v9 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w4,x8,e1,e2,e3,e4] using nF (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (v3 (v9 i.hb.1) (v9 q.hb.1))
    (v3 (v9 i.ha.1) (v3 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w4,x8,e1,e2,e3,e4] using nO (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma kU {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e9 M d c a) (g:e9 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d7 (a.c&&&b.c) l<=d7 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,x8,w4]
 . exact lN o m j i
 . exact mA o m j i
lemma oZ (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma pX (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g6 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g6,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma J6 (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma oM (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma N0 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e9 M c g w) (h:j0 (f7 M) (g6 M) e nu s (m.map J.tt).toFinset):c0 AC m=2^c.length - 1:=by
 apply au;intro r;rw[n2,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=kI (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (oZ M c[r].1 c[r].2) (pX M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n9 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[n9 (j w p)] at i;simp[l] at i
lemma Cd {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e9 M c f w) (h:j0 (f7 M) (g6 M) e 0 v (m.map J.tt).toFinset):c0 AB m=2^c.length - 1:=by
 apply au;intro r;rw[n2,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=kJ (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (J6 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n8 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n8 (i w p)] at g;simp[j] at g
lemma I2 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e9 M c f w) (h:j0 (f7 M) (g6 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):c0 AB i=2^c.length - 1:=by
 have e:=p9 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[n2,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (J6 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n8 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n8 (l w s)] at g;simp[m] at g
lemma Jl {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),j0 (f7 M) (g6 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p9 a0;rw[bq y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[bc] at hc;rcases m with l1 | k3
       . rw[BU,AJ l1] at hc;have:=cp b d;omega
       . rw[AJ k3] at hc;have:=cp a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bq y];omega
      refine ⟨s,∅,cy _,BS _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J6 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (J6 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
      . exact inl ⟨w,hs' ▸ by simp[d1],hd⟩
    . push Not at m;obtain ⟨j,b1⟩:=m
      have k1:s.card=d.card+2:=by rw[hs',bq (by simp[l0,j]),bq b1]
      have g:(insert z d).card=zs.length:=by rw[bq y];simp only[bc] at hc;omega
      obtain ⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ac ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(bd.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ac ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(bd.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p))
      have i:∀ {X Y:ac ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY =>
       ct.mpr (by
        intro u p d2;rcases bd.mp p with rfl | h4;exact j (hY d2);rcases bd.mp h4 with rfl | h3;exact b1 (hY d2);exact ct.mp hd (Finset.mem_erase.mp h3).2 d2)
      by_cases c3:z ∈ e4
      . have t:=e d3 (ct.mp o c3);refine ⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bR a (bR b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩
        rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
        . by_cases a1:w=z;subst a1;exact (J6 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (oM M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p9 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Cb (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J6 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Kb {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e9 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):l5 (2^c.length - 1) ws=AC:=by
 rw[F3,ag];set c2:=2^c.length - 1;set d:=c2^^^d9 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i6,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(d9 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n8 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[n9 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (H9 ws r (s h) w j a2 o m (by rw[n9 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=H9 ws r (s h) w j a2 o m (by rw[n9 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[x7 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[n9 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=H9 ws r (s h) w j a2 o m (by rw[n9 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (H9 ws r (s h) w j a2 o m (by rw[n9 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold m2;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[mI,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold z9;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n9 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n8 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold z9;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n9 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[x7 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(z9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold z9 at t;split_ifs at t
       . rw[n9 (f w j)] at t;simp[h] at t
       . rw[x7 (f w j)] at t;simp[h] at t
       . rw[n8 (f w j)] at t;simp[h] at t
lemma Bz {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e9 M e l w) (h:j0 (f7 M) (g6 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):l5 (2^e.length - 1) i=AC:=by
 have f:=p9 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=I2 hp m j h (Nat.le_refl _) (by omega);refine Kb i j (i.map J.tt).toFinset ∅ (cy _) (BS _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n2,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n8 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Jl hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact Kb i j R S hR hS o t
lemma Jo {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e9 M c l w) (h:j0 (f7 M) (g6 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p9 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=I2 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BS _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n2,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n8 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Jl y q nu _ h (by rw[bv m,bx,z];omega)
lemma mJ {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e9 M c l w) (h:j0 (f7 M) (g6 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (c0 AC r) j.s0) (2^c.length - 1)||beq (lor (c0 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Jo hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e9 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (c0 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i4,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n8 d];simp[q,p,o]
      . left;rw[n2,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n9 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[x7 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[n2,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n9 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(c0 AC r).testBit i=AB:=by rw[n2,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[n9 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[x7 d];simp[q]
    . rw[n8 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma mK {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e9 M e t w) (h:j0 (f7 M) (g6 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):A5 (2^e.length - 1) (c0 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Jo hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e9 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (c0 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i4,i4,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n8 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n8 d];simp[p,o,m]
        . left;left;rw[n2,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n9 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[x7 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[x7 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[n2,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n9 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(c0 AC r).testBit i=AB:=by rw[n2,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[n9 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[x7 c,x7 d];simp[p]
    . rw[x7 c,n8 d];simp[p]
    . rw[n8 c,x7 d];simp[p]
    . rw[n8 c,n8 d];simp[p]
 unfold A5;simp only[g1,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Ce {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j0 (f7 M) (g6 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w9 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=T9 i h;simp[w9,ha]
 | cons z t =>
  have a1:t=[]:=AI (by simp only[bc] at b1;omega);subst a1
  rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ |
            ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩
  . change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
    have q:d=∅:=by
     have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a,b}:=by simpa using v
    have a0:m.length=2:=by
     rw[<- bx J.tt,<- bv i,hs',Finset.card_pair c1]
    match m,a0,hs' with
    | [x,y],_,hs' =>
     have f:({x.tt,y.tt}:ac ℕ)={a,b}:=by simpa using hs'
     have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ac ℕ):=f ▸ by simp
      have hy:y.tt ∈ ({a,b}:ac ℕ):=f ▸ by simp
      simp only[bd,bf] at hx hy;have b0:x.tt≠y.tt:=by simpa using (bb.mp i).1
      rcases hx with l | l<;>rcases hy with j | j <;>
       first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩
     simp only[f7,be,bd,bf] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩
     . rcases r.1 with s | s<;>simp[w9,g1,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w9,g1,ae,beq_eq,i6];left;rw[l,j,bj,<- s]
       . simp only[w9,g1,ae,beq_eq,i4];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=T9 i hs';simp only[g6,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- BZ] using this.symm
     simp[w9,g1,hx,b2]
lemma Ki {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j0 (f7 M) (g6 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):B8 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f7 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f7] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Ce u3 h h1;cases ws with
   | nil=>simp[w9] at l1
   | cons a t=>cases t with
    | nil=>simpa[B8,w9] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w9,B8,g1,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w9] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p9 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g7,a1.toNat+o.toNat<=nb.toNat /\
      t9 (f7 M) (g6 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t9 (f7 M) (g6 M) o s1 z2 g7/\g7={e}:=by
     rcases h with ⟨s1,⟨d1,⟨g7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨g7,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,g7,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,g7,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,g7,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,g7,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,g7,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
    have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ br _ hm)
    have o1:ws≠[]:=fun he=>by
     subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1
     . rcases a0 with ⟨a,_,_,rfl,_⟩;exact BR a (d3 ▸ bs _ (by simp))
     . rcases a0 with ⟨a,rfl,_⟩;exact BR a (d3 ▸ bs _ (by simp))
    match ws,b2,o1 with
    | [x],_,_ =>
     have e4:({x.tt}:ac ℕ)=A1 ∪ d:=by simpa using d3
     cases a1 with
     | false =>
      exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bf.mp (e4 ▸ bs _ (by simp));have hb:b=x.tt:=bf.mp (e4 ▸ bs _ (by simp));exact k0 (ha.trans hb.symm)
     | true =>
      rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bf.mp (e4 ▸ bs _ (by simp))).symm;have f:z1=M^^^a:=bf.mp (be.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by simpa[x4] using (e4 ▸ br _ hu:u ∈ ({x.tt}:ac ℕ))
      cases o with
      | true=>cases nb<;>simp at c1
      | false =>
       exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ac ℕ) ⊆ {z1,a}:=hs1' ▸ bR z1 l0;have hu:u=z1\/u=a:=by simpa using k2 (by simp)
       have hv:v=z1\/v=a:=by simpa using k2 (by simp)
       have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
       . exact j rfl
       . rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
       . rcases m l with h | h;exact p1 (h.trans (bj _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bh _ _ ▸ f ▸ b0.2))
       . exact j rfl
    | [x,y],_,_ =>
     have r1:({x.tt,y.tt}:ac ℕ)=A1 ∪ d:=by simpa using d3
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by rw[<- r1] at hu;simpa using hu
     have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ f7 M u v ->
       ∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by
      intro u v j s0 l;have o0:z1=u\/z1=v:=by simpa using (s0 ▸ cb _ _:z1 ∈ ({u,v}:ac ℕ))
      rcases o0 with rfl | rfl
      . have hv:v ∈ d:=(bd.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ac ℕ)))).resolve_left j.symm;exact ⟨v,i v (br _ hv),m l⟩
      . have hu:u ∈ d:=(bd.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ac ℕ)))).resolve_left j;exact ⟨u,i u (br _ hu),(m l).elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))⟩
     cases a1 with
     | false =>
      rcases a0 with ⟨a,b,k0,rfl,c2⟩
      have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       have ha:=i a (bs _ (by simp));have hb:=i b (bs _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl
       . exact absurd rfl k0
       . exact m c2
       . exact (m c2).elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))
       . exact absurd rfl k0
      cases o with
      | false =>
       rcases s with ⟨u,v,j,rfl,l⟩;obtain ⟨w,hw,c3⟩:=a2 j hs1' l
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply au;intro r;simp only[aq,ar];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[B8,g1,ae,beq_eq,i6,i4];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
       . simp[h,(g x.tt y.tt).1]
       . simp[h,(g x.tt y.tt).2.1]
       . simp[h,bj x.tt y.tt,(g y.tt x.tt).1]
       . simp[h,bj x.tt y.tt,(g y.tt x.tt).2.1]
       . simp[h,(g x.tt y.tt).2.2.1]
       . simp[h,(g x.tt y.tt).2.2.2]
       . simp[h,bh x.tt y.tt,(g y.tt x.tt).2.2.1]
       . simp[h,bh x.tt y.tt,(g y.tt x.tt).2.2.2]
      | true =>
       cases nb with
       | false=>simp at c1
       | true =>
        rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bf.mp (hs1' ▸ cb z1 d)
        have m1:z1=M^^^e:=by
         have h1:=bf.mp (be.mp l).1;rw[<- r2] at h1;simpa[<- BZ] using (congrArg (M^^^·) h1).symm
        simp only[B8,g1,ae,beq_eq,i6,i4,x5];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[B8,g1,ae,beq_eq,i6,i4,x5];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
        . rcases c3 with h | h<;>simp[(f ▸ h).symm]
        . rcases c3 with h | h
          . rw[bj] at h;simp[(f ▸ h).symm]
          . rw[bh] at h;simp[(f ▸ h).symm]
        . exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))
    | [x,y,w],_,_ =>
     have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bb.mp u3;have h2:=bb.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have r0:({x.tt,y.tt,w.tt}:ac ℕ)=A1 ∪ d:=by simpa using d3
     have h3:(A1 ∪ d).card=3:=by
      rw[<- r0,bq (by simp[l2.1,l2.2.1]),bq (by simp[l2.2.2]),bL]
     cases a1 with
     | true =>
      exfalso;rcases a0 with ⟨a,rfl,_⟩
      have h0:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bq e2] at v1;omega
       . rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bL]);rw[bq e2] at v2;omega
      have hu:=ca ({a}:ac ℕ) d;rw[bL] at hu;omega
     | false =>
      rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by rw[hs1',bL]
       rw[bq e2] at v2;have hu:=ca ({a,b}:ac ℕ) d;have h2:=cp a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,j,rfl,l⟩
       have h0:d.card=1:=by
        have v1:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair j]
        rw[bq e2] at v1;omega
       obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ac ℕ)={x.tt,y.tt,w.tt}:=by rw[r0];ext q;simp only[AZ,bd,bf];tauto
       have x1:a≠c:=fun he=>by subst he;have x2:({a,b}:ac ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cp a {b};simp at this;omega
       have w0:b≠c:=fun he=>by subst he;have x2:({a,b}:ac ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cp a {b};simp at this;omega
       have c3:e=z1&&&c\/e=z1|||c:=by
        rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m l
        . exact (m l).elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))
       have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply au;intro k;simp only[aq,ar];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       have ha:a=x.tt\/a=y.tt\/a=w.tt:=by simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ac ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ac ℕ))
       have hb:b=x.tt\/b=y.tt\/b=w.tt:=by simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ac ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ac ℕ))
       have hc':c=x.tt\/c=y.tt\/c=w.tt:=by simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ac ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ac ℕ))
       simp only[B8,g1,ae,beq_eq,i6,i4];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
       all_goals first
        | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0
        | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>(
          (try rw[bj y.tt x.tt] at h);(try rw[bh y.tt x.tt] at h)
          (try rw[bj w.tt x.tt] at h);(try rw[bh w.tt x.tt] at h)
          (try rw[bj w.tt y.tt] at h);(try rw[bh w.tt y.tt] at h)
          (try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h)
          (try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h)
          simp[<- h]))
    | _::_::_::_::_,hc,_=>simp only[bc] at hc;omega
def i5 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d7 w.c l).sum
lemma lC {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e9 M d c w) {l:ℕ} (y:l < c.length):i5 h l<=((h.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i5]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e9 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(p5 f).2 l y;simp only[i5,bu,cu,BV,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:h5 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i5 at i;omega
  . have q:d7 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p7 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n7 (f7 e) (g6 e) u un (f e) av /\
   (∀ w ∈ ws,j4 e av (w.tt&&&e)) /\
   d7 pz l+lb_l+i5 ws l=32+u+k
lemma lR {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p7 c d k e o m) (hle:f<=e):p7 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma I4 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e9 M j c w) (i:p7 avM_fn c k nu pz v) (b0:j0 (f7 M) (g6 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g5 c.length=g5 c.length:=by
 rw[w3 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j4 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Jn e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Kn r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (N7 f (by omega) a2)
 have hfc:=lC b2 a1 hl;omega
lemma kX {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g9),(c ∈ u4 l o i d g s v t r a b (e7 d a) (e7 d b) (lor e (c0 d p)) (f5 m (p.reverse++j) f) f AB\/c ∈ u4 l o i d g s v t r a b (e7 d a) (e7 d b) (lor e (c0 d p)) (f5 m (p.reverse++j) f) f AC)->c ∈ D3 l o i d g s v t r a (e7 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,D3,bk,BM,y4,i4,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,D3,bk];right;apply z (y::j) (lor e (e7 d y)) f c;simpa[ba,aN,p3,i4,bg] using q
lemma kY {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g9),(c ∈ u4 j m h d g r t s q a b (e7 d a) (e7 d b) (lor (lor e (c0 d o)) (c0 d l)) (f5 (o.reverse++i) l.reverse f) f AB\/c ∈ u4 j m h d g r t s q a b (e7 d a) (e7 d b) (lor (lor e (c0 d o)) (c0 d l)) (f5 (o.reverse++i) l.reverse f) f AC)->c ∈ l4 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,l4,bk,BM,y4,i4,co] at p ⊢;left;exact kX l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,l4,bk];right;apply v (y::i) (lor e (e7 d y)) l f c;simpa[ba,aN,p3,i4,bg] using p
lemma mP {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g9),c ∈ J4 i j g f p r q o a (lor d (c0 AB l)) ((l.reverse++h).reverse++e) e->c ∈ x0 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,x0,bk,BM,y4,i4,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,x0,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,p3,e7,i4,bg] using m
lemma Kz {d c:W J} (e:d.Perm c) (l:ℕ):i5 d l=i5 c l :=
 (e.map _).sum_eq
lemma kH {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e9 M k1 c a) (m:e9 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f7 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p7 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d7 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p7 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d7 b1 l<=62/\d7 b1 l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l):=by
 have f:=p5 i;have g:=p5 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact v3 (v3 i.ha.1 m.ha.1) (v9 i.hb.1)
  . exact v3 (v9 i.ha.1) (v3 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d7 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,x8,w4]
  . exact mW (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact nE (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d7 (a.c&&&b.c) l<=1:=fun l e=>by rw[x8];exact (W7 (f.2 l e).1 (g.2 l e).1).1
 have l2:=By c.length pz (a.c&&&b.c) e2.1 (v9 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n4 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=kU i m t
 have d:∀ l < c.length,d7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d7 ((pz+(a.c&&&b.c)) - nw.c) l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d7 (a.c&&&b.c) l<=d7 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n7 (f7 za) (g6 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j4 za q (w.tt&&&za))/\d7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i5 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i5 ws l=d7 a.c l+d7 b.c l+i5 r l:=by rw[Kz y l];simp only[i5,bu,cu];omega
  have s0:i5 (nw::r) l=d7 nw.c l+i5 r l:=by simp only[i5,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j4 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d7 a.c l=0/\d7 b.c l=0
  . have z1:d7 (a.c&&&b.c) l=0:=by rw[x8,h0.1,h0.2];rfl
    rcases Ke av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Ka c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Kc c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Cu (j w hw)),by omega⟩
  . have o1:d7 a.c l=1\/d7 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>U1 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>U1 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(mV u2 t3).2 o1;rw[x8] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d7 x.c l<=1)->(x=a\/x=b) ->
   p7 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g7:=n4 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g7.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g7.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i5 (nw::x::r) l=d7 x.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n4 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n4 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i5 (nw::a::b::r) l=d7 a.c l+d7 b.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma kO {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e9 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g6 M a.tt) (y:ws.Perm (a::r)) (q:p7 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d7 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p7 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d7 a1 l<=62/\d7 a1 l=d7 pz l - d7 a.c l):=by
 have e:=p5 d3;have d:=n4 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n7 (f7 n) (g6 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j4 n j (w.tt&&&n))/\d7 (pz - a.c) l+h4+i5 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i5 ws l=d7 a.c l+i5 r l:=by rw[Kz y l];simp only[i5,bu,cu]
  have h3:i5 (nw::r) l=d7 a.c l+i5 r l:=by simp only[i5,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j4 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d7 a.c l=0
  . rcases Kf (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Ka v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Kd v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Cu (i w hw)),by omega⟩
  . have t:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,N6 (z _ c3)];rcases (A9 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n4 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i5 (nw::a::r) l=d7 a.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Ca {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e9 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(x0 M (2^c.length - 1) g e sz ls pz o p f (c6 f)).any (fun s=>l s.ls s.pz s.ws)=AC->u8 M (2^c.length - 1) g (c6 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[x0,ap,ae] at h;change AA (motive:=fun _=>aa) (u8 M (2^c.length - 1) g (c6 o) ls pz d l o m (a::f)) AC _=AC;rw[g1,ae];rcases h with v | h2
  . left;unfold J4 at v;dsimp only at v;cases t:G0 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w7 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,o2,List.any_cons,any_nil,bl,b2,aj,<- e1,g8,ae] at v;simp only[Dp,i7,O8,Lu,g8]
    have y:beq (lor (c0 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (c0 AB f) (c0 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (c0 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i4,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i4,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:c0 AB o|||a.s1=((c0 AB f|||c0 AB m)|||a.a0)|||a.s0:=by
         rw[b0,B0,z4,p3,<- nD q];apply au;intro j;simp only[ar,e7];cases (c0 AB f).testBit j<;>cases (c0 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,n2,n9 q];have h0:o.any (fun w=>(e7 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n8 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c6 (a::f)=lor (c6 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma T3 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d7 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d7 δ l<=1) (o:c < 64^L) (p:∀ l < L,d7 c l<=1) (s:beq (land (sub pz δ) (g5 L)) (g5 L)=AC) (r:beq (land (sub (sub pz δ) c) (g5 L)) (g5 L)=AC):beq (land (sub pz c) (g5 L)) (g5 L)=AC:=by
 have d:=n4 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d7 (pz - δ) l :=
  (w3 L (pz - δ) d.1).mp (by simpa[i6,beq_eq] using s)
 have g:=n4 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d7 (pz - δ - c) l :=
  (w3 L (pz - δ - c) g.1).mp (by simpa[i6,beq_eq] using r)
 have f:=n4 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((w3 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Kg {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d7 g l<=1) (i:e < 64^L/\∀ l < L,d7 e l<=1) (j:f < 64^L/\∀ l < L,d7 f l<=1) (h:d < 64^L/\∀ l < L,d7 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d7 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i4,i6,w4,x8];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma W6 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e9 M d c w):w.nc < 64^c.length/\∀ l < c.length,d7 w.nc l<=1:=by
 have h:=p5 f;have i:o9 c.length < 64^c.length:=mF c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Cx,Bv c.length l g];have hcl:=(h.2 l g).1
 interval_cases d7 w.c l<;>decide
lemma Jx {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e9 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c6 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c6 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i4,i6,x5,ar,aq,ax] at f;rw[<- f];cases c:(c6 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c6 i).testBit r=AC:=by
     rw[g8,n2,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c6 i).testBit r=AC:=by
     rw[g8,n2,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i6,i4,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma mT {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e9 M c d a) (h:e9 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i6,i4,x5,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma mU {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e9 M c d a) (h:e9 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i6,i4,x5,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma V3 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f5 d e c):w ∈ g:=by rw[f];unfold f5 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma T7 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e9 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:c0 AB (f1 guard isOr a b::k::f5 h i g)=2^c.length - 1):c6 q=2^c.length - 1:=by
 rw[g8];have ha:e9 M c e a:=j a (f ▸ by simp)
 have hb:e9 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,n2];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(c0 AB (f1 guard isOr a b::k::f5 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[n2,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases mT ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,V3 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n8 (j w y)];simp[p]
lemma kB (m:W J) (r:ℕ):(d9 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[d9,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[d9,ar,aq,ae,ag,Cv,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Jg {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e9 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f5 j l c) (y:m2 ((2^d.length - 1)^^^d9 ws) w=AB):l5 (2^d.length - 1) (f1 o q a b::g::f5 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e9 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e9 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=V3 a1 v;have t:e9 M d s w:=e2 w c3
 have i:(a::b::f5 j l c).map J.tt |>.Nodup:=by
  have hp:AV (a::b::f5 j l c) ws:=by
   rw[a1];unfold f5;have h1:AV (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BN
   have h2:AV (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- aN];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(bb.mp i).1 (h0 ▸ ay.mpr ⟨w,cc _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(bb.mp (bb.mp i).2).1 (h0 ▸ ay.mpr ⟨w,v,rfl⟩);have b0:(f5 j l c).map J.tt |>.Nodup:=(bb.mp (bb.mp i).2).2;set f:=f1 o q a b::g::f5 j l c
 have b2:∀ r,w.s1.testBit r=AC->(d9 ws).testBit r=AB->(d9 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(d9 f).testBit r=AC:=by cases h:(d9 f).testBit r<;>simp_all
  rw[kB] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>H9 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f1 o q a b).s1.testBit r=AB:=by
   cases h:(f1 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases mU ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f1 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f5 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (V3 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (V3 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:m2 (p^^^d9 f) w=AB:=by
  unfold m2 at y ⊢;simp only[BO] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^d9 ws) e) 0=AB->beq (land (p^^^d9 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^d9 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^d9 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d9 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i6,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n9 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^d9 f)&&&e).testBit r=AB:=by rw[<- i6,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(d9 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[F3]
 have d3:f.all (m2 (p^^^d9 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma I5 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f5 d e c:=by
 rw[f] at j;unfold f5;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Jr {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma lQ {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f5 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I5 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,I5 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BW] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Jr f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Jr f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma lP {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f5 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,I5 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I5 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,I5 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Ll {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v5,v4];have f:¬ r < c.length:=by omega
 simp[f]
lemma jU {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e9 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:m2 ((2^c.length - 1)^^^d9 d) u1=AB) (d2:m2 ((2^c.length - 1)^^^d9 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->u8 d1 (2^c.length - 1) a2 (c6 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,m2 (e^^^d9 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c6 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold m2 at hv;simp only[BO] at hv
  have h4:∃ r,(land (e^^^d9 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^d9 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^d9 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i6,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Ll j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(d9 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(d9 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (H9 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g8,n2];cases h:d.any (fun w=>(e7 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e7,g.2])
    . have b1:=b2 a ha;rw[e7,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c6 d) a.s1) e=AB:=fun a ha=>z7 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i4,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i4,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (u8 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c6 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma nB {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e9 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d7 pz l) (z2:succ sz=i):((l4 M (2^a2.length - 1) (g5 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/u8 M (2^a2.length - 1) (g5 o.length) (c6 p) ls pz AC d1 p p []=AC)->K2 M (2^a2.length - 1) (g5 o.length) (shiftRight (g5 o.length) 5) (c6 p) (d9 p) ls pz d1 q p (f4 (fun _=>AB) (f3 p))=AC:=by
 let d:=g5 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f3 p).map J.tt).Nodup:=((I9 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f3 p,e9 M a2 o w:=fun w hw=>x1 w ((I9 p).subset hw);have t2:ble (sub sz 1) i=AC:=J5 (by omega);have g7:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=z7 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=z7 (by omega)
 have v:∀ {j a b f g e w},f3 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f5 f g e->m2 (m^^^d9 (f3 p)) w=AB ->
   ¬ (l5 m (f1 d j a b::a::f5 f g e)=AC\/l5 m (f1 d j a b::b::f5 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Jg hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Jg hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f3 p=f.reverse++a::(g.reverse++b::e) ->
   ((l5 m (f1 d j a b::a::f5 f g e)=AC \/
    l5 m (f1 d j a b::b::f5 f g e)=AC)->c a b=AC) ->
   (m4 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e8 f) (e8 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j2 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then q0 M m d (shiftRight d 5) pz (beq (c6 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 b0 e) (lor a.tt b.tt)
    else p8 m d (shiftRight d 5) pz (beq (c6 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f3 p:=r ▸ by simp
  have h0:b ∈ f3 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d7 a.c l<=1:=⟨(p5 a0).1,fun l hl=>((p5 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d7 b.c l<=1:=⟨(p5 z).1,fun l hl=>((p5 z).2 l hl).1⟩;have hδ_and:=Kg ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (W6 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (W6 a0);have hδ_or:=Kg ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (W6 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (W6 a0)
  have s0:∀ kw:J,H8 m (f1 d j a b).s0 (f1 d j a b).s1 (f1 d j a b).a0 kw f g (f4 b0 e)=l5 m (f1 d j a b::kw::m6 f g e):=fun kw=>by
   rw[Jp,o8,<- T2]
  have r0:c0 AB (AA (f1 d j a b::b::a::m6 f g e) (f1 d j a b::a::b::m6 f g e) f.isEmpty)=lor (c6 (f3 p)) (f1 d j a b).s0:=by
   rw[Jq,<- r]
  obtain ⟨m1,e3,hf⟩:=T6 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f1,ad,↓reduceIte] at s0 r0;unfold m4 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g7,s1,v2,v1,t3,ah,ai,aj,al,an,ao,k6,ap,o2,o3,ae] at h;refine ⟨m1,?_⟩;simp only[p8,q0,ad,↓reduceIte];apply g4 e3;rw[g1,g1,g1,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- k6] at hb;apply g4 hb;(first | unfold O1 | unfold O4);apply g4 hf;(first | unfold j6 | unfold j8);simp only[z6,o8];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- T2];simpa[f1] using e4));have n:ck a=AC:=by first | exact T3 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact T3 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g4 (by simp[w0,n]);simp only[<- k6] at hb;apply g4 hb;(first | unfold F5 | unfold F7);apply g4 m0;simp only[<- k6] at l0;apply g4 l0;rw[<- s0 a] at e4;apply g4 e4;apply g4 hf;(first | unfold j6 | unfold j8);simp only[z6,o8];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- T2];simpa[f1] using e4));have k:ck b=AC:=by first | exact T3 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact T3 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g4 (by simp[w0,k]);simp only[<- k6] at hb;apply g4 hb;(first | unfold F5 | unfold F7);apply g4 l2;simp only[<- k6] at l0;apply g4 l0;rw[<- s0 b] at e4;apply g4 e4;apply g4 hf;(first | unfold j6 | unfold j8);simp only[z6,o8];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Jx AB hwf' k0 h0 (beq_eq.mp k1);rw[E8] at y;apply g4 (beq_eq.mpr y);unfold Cs;apply g4 l3;rw[E8,y] at k1;apply g4 k1)
     | (have y:=Jx AC hwf' k0 h0 (beq_eq.mp k1);rw[E8] at y;apply g4 (beq_eq.mpr y);unfold Cw;apply g4 l3;rw[E8,y] at k1;apply g4 k1)
     apply g4 hf;(first | unfold j6 | unfold j8);simp only[z6,o8];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:u9),
   (∀ j a b f g e,f3 p=f.reverse++a::(g.reverse++b::e) ->
    (l5 m (f1 d j a b::a::f5 f g e)=AC\/l5 m (f1 d j a b::b::f5 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p8 m d (shiftRight d 5) pz (beq (c6 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,q0 M m d (shiftRight d 5) pz (beq (c6 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (l4 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->y3 ls fA fO (f4 b0 (f3 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[U7]
  exact H7 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e7,k6] using h);exact ⟨hp,by simpa only[k5] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e7,k6] using h);exact ⟨hp,by simpa only[k5] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change K2 M m d (shiftRight d 5) (c6 p) (d9 p) ls pz d1 q p (f4 (fun _=>AB) (f3 p))=AC;unfold K2;cases c2:beq (c6 p) m
 . rw[Kq,o8,Ky,show xor m (d9 p)=m^^^d9 (f3 p) from by rw[Ct];rfl]
   cases hf:(f3 p).filter (fun w=>!m2 (m^^^d9 (f3 p)) w) with
   | nil =>
    rw[g1,ae];rcases d3 with t | hu
    . left;unfold Dl;rw[W2];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J3];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g1,ae];rcases d3 with t | hu
     . left;unfold Dm
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (I5 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J0,E5];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J3,E6];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:u8 M m d (c6 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact jU x1 ((I9 p).subset z0.1) ((I9 p).subset y2.1) o0
       (by rw[<- Ct];simpa using z0.2) (by rw[<- Ct];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(l4 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Dn
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=lQ hnd' r (fun w=>!m2 (m^^^d9 (f3 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J0,E5];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J3,E6];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Cm
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=lP hnd' r (fun w=>!m2 (m^^^d9 (f3 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E5];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E6];exact id) t
 . rw[g1,ae];rcases d3 with t | hu
   . left;rw[W2];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma nA {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e9 M i t w):(l4 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->P6 M (2^i.length - 1) guard (shiftRight guard 5) (c6 r) ls pz k r (f4 (fun _=>AB) (f3 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f3 r,e9 M i t w:=fun w hw=>d3 w ((I9 r).subset hw);have a2:ble (sub c 1) c=AC:=J5 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=B6 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=z7 (by omega);intro v;unfold P6;cases c1:beq (c6 r) l
 . rw[U7];refine H7 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=T6 h;simp only[ad,↓reduceIte] at j p hf;unfold m4 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e7,ap,any_nil,o2,o3,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Cj | unfold Cn);simp only[k5];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k6] at hb o;rw[<- g1] at o;apply g4 hb;apply g4 p;apply g4 o;first
      | (have z:=T1 l (f1 guard AB a b) e f (f4 (fun _=>AB) d);simp only[o8,<- C9,f1,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=T1 l (f1 guard AC a b) e f (f4 (fun _=>AB) d);simp only[o8,<- C9,f1,↓reduceIte] at z;rw[<- z] at q)
      apply g4 q;apply g4 hf;(first | unfold j6 | unfold j8);simp only[z6,o8];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c6 (f3 r)=l:=by
       first
       | exact T7 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- J2 AB (List.Perm.cons _ (List.Perm.cons a (B1 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
       | exact T7 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- J2 AB (List.Perm.cons _ (List.Perm.cons a (B1 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
      rw[E8] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c6 (f3 r)=l:=by
       first
       | exact T7 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- J2 AB (List.Perm.cons _ (List.Perm.cons b (B1 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
       | exact T7 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- J2 AB (List.Perm.cons _ (List.Perm.cons b (B1 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
      rw[E8] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[F8];unfold Dh;refine H7 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=T6 h;simp only[ad,↓reduceIte] at j p hf;unfold m4 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e7,ap,any_nil,o2,o3,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g4 p;rw[g1,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k6] at hb o;rw[<- g1] at o;apply g4 hb;apply g4 o;first
      | (have z:=U0 l (f1 guard AB a b) e f (e6 d);simp only[k5,<- C9,f1,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=U0 l (f1 guard AC a b) e f (e6 d);simp only[k5,<- C9,f1,↓reduceIte] at z;rw[<- z] at q)
      apply g4 q;apply g4 hf;(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn
    . right;rw[g1,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C8 (f1 guard AB a b) a e f d).symm;simp only[f1,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C8 (f1 guard AC a b) a e f d).symm;simp only[f1,↓reduceIte] at hc;rw[<- hc] at g)
      apply g4 g;apply g4 d1;apply g4 hf;(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn
    . right;rw[g1,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C8 (f1 guard AB a b) b e f d).symm;simp only[f1,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C8 (f1 guard AC a b) b e f d).symm;simp only[f1,↓reduceIte] at hc;rw[<- hc] at g)
      apply g4 g;apply g4 c3;apply g4 hf;(first | unfold j6 | unfold j8);simp only[t7,k5];exact hn)
lemma nC (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(l4 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->P7 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e6 (f3 i))=AC:=by
 unfold P7
 exact H7 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(T0 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e7,k6] using h);exact ⟨hp,by simpa only[F6,j5,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(T0 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e7,k6] using h);exact ⟨hp,by simpa only[F6,j5,↓reduceIte] using hd⟩)
lemma mS {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g9) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e9 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d7 c.pz l) (a1:c.ws.length<=k+4):(w8 target c.ws||(q3 M (2^pairs.length - 1) (g5 lanes.length) (k+2) (nb,c)).any (fun q=>l6 M target g (2^pairs.length - 1) (g5 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->l6 M target g (2^pairs.length - 1) (g5 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (i0 c.ws) (succ (succ (k+2)))=AC:=by rw[y6];exact ble_eq.mpr a1
 cases nb
 . unfold l6 q3;simp only[ad,↓reduceIte,ai,al,U6];unfold W5;simp only[i7,O8,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (c0 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (i0 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,F8,g8,v]
         have b2:i0 c.ws<=succ (k+2):=by
          rw[y6] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact kT M (2^pairs.length - 1) (g5 lanes.length) (succ (k+2)) (i0 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,W8,g8,v];rw[beq_eq.mp o] at d;exact Ju M (2^pairs.length - 1) (g5 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold l6 q3;simp only[↓reduceIte,ah,an,U6];unfold W9;simp only[i7,O8,W8,F8,Kx,Kh,g8,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (i0 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:i0 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[y6] at a0;cases m:beq (i0 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[y6,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (i0 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[y6,beq_eq.mpr t] at j;cases j
           have b1:succ (i0 c.ws) < succ (k+2):=by rw[y6];omega
           rcases d with y | z
           . left;exact nC M (2^pairs.length - 1) (g5 lanes.length) (succ (k+2)) (i0 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g8];exact Ca (g5 lanes.length) (succ (k+2)) (i0 c.ws) c.ls c.pz AC _ c.ws i (by rw[y6];omega) (ble_eq.mpr (by rw[y6];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (i0 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g8];apply nB (succ (k+2)) (i0 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Ca (g5 lanes.length) (succ (k+2)) (i0 c.ws) c.ls c.pz AC _ c.ws i (by rw[y6];omega) (ble_eq.mpr (by rw[y6];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:i0 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g8];exact nA (g5 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (i0 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (i0 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g8];exact Ca (g5 lanes.length) (succ (k+2)) (i0 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (c0 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Ju M (2^pairs.length - 1) (g5 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma nX {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e9 M q f w) (z2:p7 m0 f (k+3) nb.toNat pz t) (xd:n3 (f7 M) (g6 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g9) (nb':aa),(if !nb||beq t.length (k+4) then c0 AB t=2^q.length - 1/\nb'=AB/\c ∈ l4 M (2^q.length - 1) (g5 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ l4 M (2^q.length - 1) (g5 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ x0 M (2^q.length - 1) (g5 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w)/\p7 m0 f (k+2) nb'.toNat c.pz c.ws/\n3 (f7 M) (g6 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o7 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=T9 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g5 f.length;have x4:∀ l < f.length,32<=d7 pz l:=(w3 f.length pz z2.1).mp (I4 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:j0 (f7 M) (g6 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ v6 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold v6;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Bz hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[I2 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),c0 d (nw::x::r)=y->beq (lor (e7 d nw|||c0 d r) (e7 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i4,<- hc,p3,p3];apply au;intro i;simp only[ar];cases (e7 d nw).testBit i<;>cases (c0 d r).testBit i<;>cases (e7 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o7 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p9 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n3 (f7 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m->c0 d g=y) ->
      ∃ c ∈ l4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w) /\
        p7 m0 f (k+2) nu_out c.pz c.ws/\n3 (f7 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o7 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e9 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w7 M z t=AC:=Kv b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j2 ls a.tt b.tt z=AC:=pW ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=f1 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e9 M q f nw:=by
      have yh:shiftRight gd 5=o9 f.length:=lS f.length;cases e<;>(simp only[nw,f1,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact pY d2 p0 | exact qN d2 p0)
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- zz]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>zn (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr
     let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W J:=match s,k1 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,AB=>d1 | true,AB=>d1 - a.c | false,AC=>d1 - b.c | true,AC=>(d1 - a.c) - b.c;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (zz ▸ by simp[he])
     have zx:z≠b.tt:=fun he=>u3 (zz ▸ by simp[he])
     have r1:(g.map J.tt).Nodup:=by
      cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bu,bb,v2,aF,not_or]
      . exact ⟨m1,r0⟩
      . exact ⟨⟨zx,m1⟩,zn,r0⟩
      . exact ⟨⟨u,m1⟩,u1,r0⟩
      . exact ⟨⟨u,zx,m1⟩,⟨hab',u1⟩,zn,r0⟩
     have a0:∀ w ∈ g,e9 M q f w:=by
      intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aF] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
      . rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>cases l2:k1<;>(
       have ha':=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at ha' hb';simp only[g,c2,l2,bu,BV,bd,az,y2,v2];constructor
       . rintro (rfl | h)
         . exact inl rfl
         . try (rcases h with rfl | h;exact inr ha')
           try (rcases h with rfl | h;exact inr hb')
           exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv ha' | exact inr (inl rfl))
         by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩)))
     have zj:=kH (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (lR z2 xr) x4 s k1;have a2:p7 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=I4 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[w3 f.length d1 e2];intro l hl;have zr:=(w3 f.length b0 a2.1).mp c1 l hl;have e4:=p5 d2;have w0:=p5 p0
      have xw:∀ j < f.length,31<=d7 d1 j:=fun j hj=>by
       have hq:d7 d1 j+d7 nw.c j=d7 pz j+d7 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((p5 e3).2 j hj).1;omega
      have hsub_le:d7 b0 l<=d7 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n4 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n4 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n4 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n4 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:c0 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d a1)=c0 d r:=by simp[r,B0,bg]
     have xz:⟨z,b0,g⟩ ∈ u4 M y gd d (k+3) t.length ls pz t a b (e7 d a) (e7 d b) (lor (lor 0 (c0 d l0)) (c0 d l1)) r a1 e:=by
      unfold u4;have hpor':j2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i6,i4,<- o0] using xp
      have hfr':(if e then o5 M z t else o4 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact kN xt;exact kW xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=nU (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f1] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e7 d nw|||c0 d r:=by
       rw[k2,i4,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e7 d nw|||c0 d r) (e7 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||A5 y (c0 d r) nw.s0 nw.a0 x.s0 x.a0) then v6 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have g7:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||A5 y (c0 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact mK hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g7,yf,Bool.or_true,CA,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g7:beq (e7 d nw|||c0 d r) y=AC:=by simpa[beq_eq,p3] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (c0 d r) nw.s0) y||beq (lor (c0 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact mJ hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,g7,yg,CA,↓reduceIte]
        exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      . exact inl (inr (zp b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (zp a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,CA,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
     have zt:⟨z,b0,g⟩ ∈ l4 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ l4 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply kY l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f5 (l0.reverse++[]) l1.reverse a1=r from by simp[f5,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n3 (f7 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m->c0 d g=y) ->
      ∃ c ∈ l4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w) /\
        p7 m0 f (k+2) nu_out c.pz c.ws/\n3 (f7 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=oV xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (oN M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:c0 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Cd hp zf ya;simp at hnb0
       . exact I2 hp zi zf ya yc (beq_eq.mp zb)
      have h4:n3 (f7 M) (g6 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact kQ k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Cd hp a0 (e1 ▸ o7 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>N0 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:n3 (f7 M) (g6 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o7 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p9 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w7 M z t=AC:=Kv b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:G0 ls a.tt z=AC:=oR ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e9 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e9 M q f nw:=by subst z1;exact pZ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=kO (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
     let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c
     have zh:(g.map J.tt).Nodup:=by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ad]
      . exact bb.mpr ⟨m1,r0⟩
      . exact bb.mpr ⟨by simp[nw,u,m1],bb.mpr ⟨u1,r0⟩⟩
     have a0:∀ w ∈ g,e9 M q f w:=fun w hw=>by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ad,aF] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>(
       have ha':=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at ha';simp only[g,c2,↓reduceIte,ad,bu,BV,bd,az,y2,nw];constructor
       . rintro (rfl | h);exact inl rfl;try rcases h with rfl | h
         all_goals first | exact inr ha' | exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv ha' | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩))
     have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv zh,e1,bq ze];omega
     have c1:b0&&&gd=gd:=I4 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[w3 f.length (pz - a.c) e2];intro l hl;have zr:=(w3 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=p5 d2;have xa:=n4 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:c0 AB g=y:=Cd hp a0 (e1 ▸ x1);have k2:lor (lor 0 (c0 AB l0)) (c0 AB a1)=c0 AB r:=by simp[r,B0]
     have yk:⟨z,b0,g⟩ ∈ J4 M y gd (k+3) t.length ls pz t a (lor 0 (c0 AB l0)) r a1:=by
      unfold J4
      simp only[show G0 ls a.tt (xor M a.tt)=AC from by simpa[x5,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w7 M (xor M a.tt) t=AC from by simpa[x5,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (c0 AB l0)) (c0 AB a1)) a.a0=e7 AB nw|||c0 AB r from by rw[k2,i4,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e7 AB nw|||c0 AB r) y=AC from by simpa[beq_eq,p3] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have g7:beq (lor (e7 AB nw|||c0 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,g7,CA,↓reduceIte,BW];rfl
     have xg:⟨z,b0,g⟩ ∈ x0 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ x0 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=mP l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=z7 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Km {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e9 M pairs lanes w)->p7 avM_fn lanes k r.toNat pz i->n3 (f7 M) (g6 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->l6 M target (M^^^target) (2^pairs.length - 1) (g5 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=T9 e d;cases r<;>simp[l6,y0,Li,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold l6 y0;simp only[ad,↓reduceIte];exact Ce e (o7 d) f
   . unfold l6 y0;simp only[↓reduceIte];exact Ce e (o7 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold l6 y0;simp only[ad,↓reduceIte];exact Ki e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f
    . unfold l6 y0;simp only[↓reduceIte];exact Ki e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p9 (o7 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d7 pz l :=
     (w3 lanes.length pz m.1).mp (I4 a0 e o m (o7 d) f)
    apply mS (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Li,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=nX hp a0 e o m d f hg;unfold q3;simp only[y6];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (c0 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def B4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B4 tt rest
def B5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B5 tt rest
lemma lG (e:ℕ) (c:W (ℕ×ℕ)):O7 (B4 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[B4],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B4;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q2];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*B4 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i6] using j
    | succ l =>
     rw[q1]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*B4 e d)/64 =
       B4 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma lH (e:ℕ) (c:W (ℕ×ℕ)):O7 (B5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[B5],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B5;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q2];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*B5 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i6] using j
    | succ l =>
     rw[q1]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*B5 e d)/64 =
       B5 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma O3 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e9 M f c w) (h:g.length<=63):g2 g < 64^c.length/\∀ l < c.length,d7 (g2 g) l=i5 g l/\i5 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g2,i5,W1],by simp[i5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e9 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=p5 m
  have j:=By c.length w.c (g2 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d7 (w.c+g2 d) l=d7 w.c l+i5 d l /\
   d7 w.c l+i5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j1:ℕ:=36
def d4:ℕ:=68719476735
def h6:ℕ:=17212435791
lemma oQ:d4=2^j1 - 1:=by decide +kernel
lemma D1 (r:ℕ):d4.testBit r=decide (r < j1):=by rw[oQ,aw]
def Lp:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def rD (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def B9:W (W aa):=Lp.map rD
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ik (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c8 (M k:ℕ):Prop:=¬ l9 (f7 M) (g6 M) (h6&&&M) k 1 (Ik M)
def K0 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (u6 e w.tt)&&beq w.hi (u5 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B4 w.tt d)&&beq w.b (B5 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o9 d.length) w.c)
def L9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=u6 e w
 let hi:=u5 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B4 w d
 let b:=B5 w d
 let c:=lor a b
 let nc:=xor (o9 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w5:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w5 xs d else w5 xs (x::d)
lemma W0 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:K0 M d c w=AC):e9 M d c w:=by
 unfold K0 at h;simp only[ag,ce,beq_eq,i6,i4,x5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact lG w.tt c
 . rw[p];exact lH w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h7 (J:W (W aa)) (i:ℕ):ℕ:=y9 (J.map fun w=>w.getD i AB)
lemma nJ (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BY];cases J[r]?<;>simp
lemma x9 (J:W (W aa)) (i r:ℕ):(h7 J i).testBit r=(J.getD r []).getD i AB:=by rw[h7,Cy,nJ]
lemma Dg {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Df {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma nL {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma nK {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Lf (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BY];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Dq {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h7 (J.map (fun w=>step w g)) i=h7 J i:=by
 apply au;intro r;rw[x9,x9,Lf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[nL (by rw[c _ (Dg h)];exact d)]
 . simp only[h,↓reduceIte];rw[Df (cs h)]
lemma nZ {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h7 J i=0:=by
 apply au;intro r;rw[x9,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Dg h)];exact d)
 . rw[Df (cs h)];rfl
lemma oY {J:W (W aa)} (hN:J.length=j1) (i r:ℕ) (hr:j1<=r):(h7 J i).testBit r=AB:=by rw[x9,Df (by omega)];rfl
lemma Ln {x:ℕ} (c:∀ r,j1<=r->x.testBit r=AB):x&&&d4=x:=by apply au;intro r;rw[aq,D1];by_cases h:r < j1<;>simp[h];exact c r (cs h)
lemma Lr {x:ℕ} (c:∀ r,j1<=r->x.testBit r=AB):x|||d4=d4:=by apply au;intro r;rw[ar,D1];by_cases h:r < j1<;>simp[h];exact c r (cs h)
def Ds (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B7 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j1) (g:Gate) (z:ℕ) (c:∀ r,(r < j1->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j1<=r->z.testBit r=AB)):h7 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[x9,Lf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=nK (w:=J.getD r []) (g:=g);rw[d _ (Dg h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Lt:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def y5 (gs:W Gate):ℕ:=(gs.filter fun g=>Lt g.op).length
lemma kE (C:Circuit):y5 C.gates=PEqualNP.NotBracket.notCount C:=by unfold y5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma oB {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j1) (av:ac ℕ) (c:∀ i,j4 d4 av (h7 J i)) (g:Gate) (hg:Ds g):∃ z,(j4 d4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f7 d4 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g6 d4 a))/\h7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=oY o;have s:∀ r,j1<=r->d4.testBit r=AB:=fun r f=>by rw[D1];simp;omega
 have hmk':∀ r,r < j1->d4.testBit r=AC:=fun r f=>by rw[D1];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨d4,inl (inr (inl rfl)),B7 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),B7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨d4,inl (inr (inl rfl)),B7 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i,inl (c i),B7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x9,GateOp.eval],m i r⟩
  . refine ⟨h7 J i,inl (c i),B7 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x9,GateOp.eval],m i r⟩
  . refine ⟨d4^^^h7 J i,?_,B7 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:d4^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:d4^^^h7 J i=d4
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x9,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i&&&h7 J j,?_,B7 t o _ _ ?_⟩
    . by_cases e:h7 J i&&&h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i&&&h7 J j=d4
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Ln (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Ln (m i)];exact c i
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x9,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h7 J i|||h7 J j,?_,B7 t o _ _ ?_⟩
    . by_cases e:h7 J i|||h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i|||h7 J j=d4
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Lr (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Lr (m i)] at d;exact absurd rfl d
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x9,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨d4^^^h7 J i,?_,B7 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:d4^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:d4^^^h7 J i=d4
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x9,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def P2 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma oH (c:W Gate):∀ J,P2 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[P2]
 | cons g c d=>intro J;show P2 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma oI (gs:W Gate) (hg:∀ g ∈ gs,Ds g)
  (m:h6≠0) (l:h6≠d4) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=j1 ->
   (∀ i,j4 d4 av (h7 J i))->∀ o,h7 (P2 gs J) o=h6 ->
   l9 (f7 d4) (g6 d4) h6 gs.length (y5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=oB hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j1:=by simp[hN]
  have e:y5 gs<=y5 (g::gs):=by
   unfold y5;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j4 d4 av (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Dq hl g hi];exact d i
    exact inl (E7 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j4 d4 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E7 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j4 d4 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:y5 (g::gs)=y5 gs+1:=by
     unfold y5;rw[BL,ite_eq_left (by simp[Lt,j])];simp
    have h:y5 (g::gs) - 1=y5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma qP:B9.length=j1:=by decide +kernel
lemma Ls:∀ w ∈ B9,w.length=12:=by decide +kernel
lemma N1:h6≠0/\h6≠d4/\h6&&&d4=h6:=by decide +kernel
lemma pC:(AH 12).all (fun i=>let x:=h7 B9 i
 beq x 0||beq x d4||(a5.map (fun u=>land u d4)).contains x)=AC:=by decide +kernel
lemma pB:y9 (Lp.map (fun p=>(17212435791:ℕ).testBit (6*p.1.val+p.2.val)))=h6:=by decide +kernel
def V7 (i j w:Nat):Nat:=S8 (CC 2 i) fun pi=>S8 (CC 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q9G (i j w:Nat):V7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold V7;rw[Dx,Dx,X8,X8];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma lX (i j w k:Nat):(V7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q9G];by_cases e:i=j
 . subst j;simp
 by_cases d:k=i
 . subst k;simp only[Equiv.swap_apply_left];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ax,ar,Nat.testBit_two_pow_self,al];cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases c:k=j
 . subst k;simp only[Equiv.swap_apply_right];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ax,ar,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne d c]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm d),
      Nat.testBit_two_pow_of_ne (Ne.symm c)]
def n6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>V7 i j (n6 xs w)
def Cp:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Cp xs)
lemma M9 (c:W (Nat×Nat)) (w k:Nat):(n6 c w).testBit k=w.testBit (Cp c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (lX i j _ k).trans (e _)
lemma lU (c:W (Nat×Nat)):Function.Injective (n6 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Cp c).surjective k;simpa only[M9] using congrArg (fun z:Nat=>z.testBit j) d
lemma lT (c:W (Nat×Nat)) (a b:Nat):n6 c (a&&&b)=n6 c a&&&n6 c b:=by apply au;intro j;simp only[M9,aq]
lemma mG (c:W (Nat×Nat)) (a b:Nat):n6 c (a|||b)=n6 c a|||n6 c b:=by apply au;intro j;simp only[M9,ar]
lemma lV (c:W (Nat×Nat)) (a b:Nat):n6 c (a^^^b)=n6 c a^^^n6 c b:=by apply au;intro j;simp only[M9,ax]
lemma lI (c:W (Nat×Nat)):n6 c 0=0:=by apply au;intro j;simp[M9]
lemma kR (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):l9 (f7 m) (g6 m) g k nu s->l9 (f7 (n6 i m)) (g6 (n6 i m)) (n6 i g) k nu (s.image (n6 i)):=by
 let f:=n6 i;have t:Function.Injective f:=lU i;have z0:f 0=0:=lI i
 have d {x:Nat} (y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AU f h
 | succ k p =>
  rintro (j | ⟨a,r,b,hb,ne,z,q,n⟩ | ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inl ⟨f a,AU f r,f b,AU f hb,
     fun e=>ne (t e),f z,be.mpr ⟨?_,d o⟩,?_⟩)
    . rcases bd.mp c with rfl | h
      . exact bd.mpr (inl (lT i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (mG i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (lV i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def m7 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l9 (f7 M) (g6 M) (h6&&&M) k 1 (m7 M A)
def D5:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D5 xs (am/2) else D5 xs (am/2)
def B (am:ℕ):W ℕ:=D5 a5 am
lemma lM {M k:ℕ} (h:c8 M k):U M a5 k:=h
lemma Kj {M k:ℕ} (h:U M a5 k):c8 M k:=h
lemma oK {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):m7 M A ⊆ m7 M d:=by intro x c;simp only[m7,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Jw {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (I7 d (oK h))
lemma lA {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Jw (fun a d=>bp.mp (bo.mp h a d)) e
lemma V6 (L:W ℕ):∀ (d a:ℕ),a ∈ D5 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[D5] at c
 | cons x xs e =>
  intro d a c;simp only[D5] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma kG (c:ℕ) {M k:ℕ} (h:c8 M k):U M (B c) k :=
 Jw (fun a d=>V6 a5 c a d) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ m7 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (f7 M) (g6 M) (h6&&&M) 1 0 zs S
lemma Br {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=mB g;exact h e S d i (fun _ f=>nomatch f) c
lemma mR (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a4 M s K e) (z:a4 M A K (w::e)):a4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[m7,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def P5 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v7 M d (AH j1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w5 raw []).map (L9 e f)
def B3 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v7 M d (AH j1)
 beq (land M d4) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g5 e.length) &&
 beq j (m5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (K0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def e0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v7 M d (AH j1)
 beq (land M d4) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g5 e.length) &&
 beq i (m5 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j3 (M d f g:ℕ):aa :=
 let e:=v7 M d (AH j1)
 beq (land M d4) M &&
 beq d (land h6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a8 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g5 d.length) &&
 beq f (m5 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h6 p.1) 0&&!beq (land h6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma a9 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:j3 M c d j=AC) (i:a8 M f g K e=AC):e0 M c d j f g K e=AC:=by unfold e0;unfold j3 at h;unfold a8 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma mM (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):B3 M c f i g h K e d A=(e0 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (K0 M (v7 M c (AH j1)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Lb:∀ (d c:W ℕ) (y:ℕ),y ∈ w5 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[w5]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[w5,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[w5,ite_eq_right e,f,aF,aF];tauto
lemma mN:∀ (d c:W ℕ),c.Nodup->(w5 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[w5];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[w5,ite_eq_left e];exact f c h
  . rw[w5,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma rB (c d:W (ℕ×ℕ)) (w:ℕ):(L9 c d w).tt=w:=rfl
lemma oE (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (L9 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,rB]
lemma Lj (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(l8 M c d A).map J.tt=w5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 oE _ _ _
lemma oA {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):K0 M c d (L9 c d y)=AC:=by unfold K0 L9;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Lg {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ l8 M c d A):∃ x ∈ A,w=L9 (v7 M c (AH j1)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l8,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Lb _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Co {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:e0 M c e i f g K d=AC):B3 M c e i f g K d (l8 M c d A) A=AC:=by
 rw[mM,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Lj];exact mN _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Lg l;exact oA (by rw[i6,i6,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((l8 M c d A).map J.tt).contains (land x M))=AC
   rw[Lj];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Lb _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Lg l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=oL d c
lemma kL {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e :=
 fun f=>h (N7 f c (le_refl 1))
lemma lL {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma jW {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a4 M A K d:=by intro zs S e f _ c;exact h (I7 (N7 (Js (o7 c)) e (le_refl 1)) f)
lemma La {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:B3 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>P5 M k0 l&&A4 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n3 (f7 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset):a4 M A K k0:=by
 unfold B3 at h2
 simp only[ag,ce,beq_eq,ble_eq,i6,x5,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v7 M c (AH j1)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Cr M c (AH j1)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=h6&&&p.1:=by
   rw[j,bi,bj M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have b0:(l.map J.tt).Nodup:=by
  have r2:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zc.sublist r2
 have i:∀ w ∈ l,e9 M g d w:=fun w hw =>
  W0 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[m7,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n3 (f7 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o7 hpor'
 have h3:l.length<=K+1:=by
  have:=p9 htr';rw[bv b0,bx] at this;omega
 have t2:=U2 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=O3 i (by omega)
 have b1:=n4 d.length (m5 K d) (g2 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p7 (fun M'=>m7 M' A) d K 1 (o - g2 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,m7 (d.getD f (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bw.mp hw).1;obtain ⟨u,b2,p2⟩:=ay.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bi,bj M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have g7:(o - g2 l)&&&m=m:=by
  rw[l2];exact I4 (avM_fn:=fun M'=>m7 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=N0 v i htr';rw[hl,y4] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j1,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < j1
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D1] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     have w0:∃ b < j1,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply au;intro b;by_cases h4:b < j1
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D1] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Ch,O2,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:A4 k1 m o K l=AC:=by
  unfold A4;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i6];refine ⟨⟨⟨h3,g7⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact N0 v i htr'
    . simp only[ah];exact I2 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Bz v b0 i htr' t h
    . rfl
 have k2:P5 M k0 l=AC:=by
  simp only[P5,bo,i6,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>P5 M k0 l&&A4 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma kS {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:B3 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:A4 e1 m g K e=AC->!l6 M c b1 e1 m K AC 0 (sub g (g2 e)) e=AC):a4 M A K A:=by
 unfold B3 at h4
 simp only[ag,ce,beq_eq,ble_eq,i6,x5,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g7:c≠M:=fun he=>by simp[he] at m1
 let r:=v7 M c (AH j1)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Cr M c (AH j1)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=h6&&&p.1:=by
   rw[s,bi,bj M p.1,c2]
  refine ⟨c2,?_,?_,o1,?_⟩
  . rw[a2];intro he;simp[he] at s1
  . rw[a2];intro he;simp[he] at s0
  . rw[a2];exact hL p hp
 have z:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d3 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S y l2 u1 l3;rw[<- s] at l3;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have p2:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw);have t3:=u1 u a0;rw[b2] at t3;exact decide_eq_true t3
 have j:∀ w ∈ e,e9 M r d w:=fun w hw=>W0 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[m7,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n3 (f7 M) (g6 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o7 hpor'
 have k0:e.length<=K+1:=by
  have:=p9 htr';rw[bv k,bx] at this;omega
 have r1:=U2 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=O3 j (by omega)
 have b0:=n4 d.length (m5 K d) (g2 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p7 (fun v2=>m7 v2 A) d K 1 (g - g2 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,m7 (d.getD i (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bi,bj M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g2 e)&&&m=m:=by
  rw[d1];exact I4 (avM_fn:=fun v2=>m7 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=N0 o j htr';rw[hl,y4] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j1,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < j1
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D1] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < j1,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply g7;apply au;intro b;by_cases k1:b < j1
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D1] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Ch,O2,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:A4 e1 m g K e=AC:=by
  unfold A4;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i6];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact N0 o j htr'
    . simp only[ah];exact I2 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Bz o k j htr' y h
    . rfl
 have h1:=Km (avM_fn:=fun v2=>m7 v2 A) t2 g7 o t K AC 0
  (g - g2 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !l6 M c b1 e1 m K AC 0 (g - g2 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma E4 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e0 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g2 (l8 M c d A)),l8 M c d A⟩]:W g9).all (fun s=>!l6 M c e i f K AC s.ls s.pz s.ws)=AC):a4 M A K A :=
 kS (Co j) l (fun _=>by simpa using h)
lemma kV {K m:ℕ} (d:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AC) (h:a4 d4 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n3 (f7 d4) (g6 d4) h6 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&d4=x/\x≠0/\x≠d4:=by
  have f:=bo.mp d x (V6 a5 m x e);simpa[ag,i6,and_assoc] using f
 have j:h6&&&d4=h6:=N1.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma b5 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=lA h d
lemma b9 (c:ℕ) {M k:ℕ} (h:c8 M k):U M (B c) k:=kG c h
lemma jN {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e:=kL c h
lemma b8 {M k:ℕ} (h:c8 M k):U M a5 k:=h
lemma d8 {M k:ℕ} (h:U M a5 k):c8 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a4 M d K c) (f:a4 M A K (w::c)):a4 M A K c:=mR w e g f
lemma c4 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d:=lL e h
lemma o6 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a4 M A K c:=jW c h
lemma i9 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=Br h
lemma N {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma O {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=N (N (N h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=O (N (N h))
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=O (N h)
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=O h
def X2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Jm {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ X2 M A<->x ∈ m7 M A:=by
 simp only[X2,m7,bw,ay,be,az,
  ag,ce,i6]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (n6 xs M) M'&&beq (n6 xs (land h6 M)) (land h6 M')&&(X2 M A).all (fun x=>(X2 M' A').contains (n6 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=AC) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,i6,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=kR e M (h6&&&M) k 1 (m7 M A) l;rw[o,m] at hb';apply h;apply I7 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Jm.mp (d x (Jm.mpr j))
lemma Cl:∀ (c:W ℕ) (m:ℕ),c.Nodup->(D5 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold D5
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (V6 c (m/2) x d),Cl c (m/2) e.2⟩
  . exact Cl c (m/2) e.2
def h9 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub d4) M_sub&&!beq (land h6 M_sub) 0&&!beq (land h6 M_sub) M_sub&&ble K ((A.filter (fun u=>h5 M_sub u)).length+K_sub)
lemma i2 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AC) (c3:a5.Nodup) (c:h9 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):a4 d4 (B m) K (B m):=by
 unfold h9 at c;simp only[ag,ce,beq_eq,ble_eq,i6] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:h6&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:h6&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:h6&&&d4=h6:=N1.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&d4=x/\x≠0/\x≠d4:=by
  have hp:=bo.mp s x (V6 a5 m x hx);simpa[ag,i6,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[m7,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o7 l
 have g:∀ t ∈ (B m).toFinset,j4 M_sub (m7 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Jn j c2 c1 zs 1 (B m).toFinset (m7 M_sub (B m)) b2 g;have v:(B m).Nodup:=Cl a5 m c3
 have f:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)) =
   ((B m).filter (fun w=>h5 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)).card =
   ((B m).filter (fun w=>h5 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (N7 d1 d (le_refl 1))
def J1 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g9
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g9) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g9) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (l5 e l) (beq len K))
       (beq (c0 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g9) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g9)
       (AA (motive:=fun _=>W g9) []
        (J1 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g9) []
       (S8 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g9) []
         (S8 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g9) []
           (J1 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g9:=J1 h e K g M d (K1 AC d) 0 f 0 []
lemma nY (d c:W J):g2 (d++c)=g2 d+g2 c:=by
 induction d with
 | nil=>simp[g2]
 | cons w e ih=>change w.c+g2 (e++c)=(w.c+g2 e)+g2 c;omega
lemma Bs {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e9 M c e w) (r:ℕ) (j:c.length<=r):(c0 d g).testBit r=AB:=by
 rw[n2];simp only[BG];intro w h;have i:=Ll (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Jv {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e9 M c e w) (h:c0 AB g=2^c.length - 1):c0 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,n2,bt] at o;obtain ⟨w,j,d⟩:=o;rw[n2,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Bs f r i,aw];simp[l]
lemma Jj {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e9 M c d w) (g:∀ w ∈ f,e9 M c d w) (e:c0 AC (l++p)=2^c.length - 1):lor (c0 AC l) (c0 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((c0 AC l)|||(c0 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,B0,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[n2,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(c0 AC f).testBit r=AC:=by
      rw[n2,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Bs h r j,Bs g r j,aw];simp[q]
lemma lE {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e9 M l c w) (s:∀ w ∈ q,e9 M l c w) (v:(p++q).length<=K+1) (hg:(m5 K c - g2 (p++q))&&&g5 c.length=g5 c.length):(m5 K c - g2 p)&&&g5 c.length=g5 c.length:=by
 have y:=U2 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e9 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=O3 o (by omega);have i:=O3 m (by simp at v;omega)
 have h:=n4 c.length (m5 K c) (g2 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n4 c.length (m5 K c) (g2 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[w3 c.length _ h.1] at hg;rw[w3 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i5 p e<=i5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i5]
  | cons w ws ih=>simp only[cd,i5];exact Nat.add_le_add_left ih _
 omega
lemma Jk {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e9 M d lanes w)->P5 M c3 (c.reverse++l2)=AC->A4 (2^d.length - 1) (g5 lanes.length) (m5 K lanes) K (c.reverse++l2)=AC->(⟨0,m5 K lanes - g2 (c.reverse++l2),c.reverse++l2⟩:g9) ∈ J1 (2^d.length - 1) (g5 lanes.length) K c3 M s (K1 AC s) c.length (m5 K lanes - g2 c.reverse) (c0 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold A4 at v;simp only[ag,ce,ble_eq,beq_eq,i6] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:c0 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jv t l
  unfold J1
  have h0:(!c.isEmpty&&beq (c0 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (l5 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (c0 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[i7];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m5 K lanes - g2 c.reverse,c.reverse⟩:g9) ∈
   AA (motive:=fun _=>W g9) [] [⟨0,m5 K lanes - g2 c.reverse,c.reverse⟩]
    (AA
     (AA AC (l5 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (c0 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e9 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e9 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e9 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e9 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold A4 at h;simp only[ag,ce,ble_eq,beq_eq,i6] at h
  have m:c0 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Jv k1 l
  rw[nW AC (w::s)];unfold J1;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (c0 AC c.reverse) (c0 AC s)=2^d.length - 1 :=
    Jj hsub' g i m
   simp only[a1,j,Nat.beq_refl]
   have hnd':((c.reverse++s).map J.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map J.tt)
   have hwf':∀ x ∈ c.reverse++s,e9 M d lanes x:=fun x hx=>by
    rcases bk.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=AC:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,bc] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:g2 (w::c).reverse=g2 c.reverse+w.c:=by
    rw[ba,nY];change g2 c.reverse+(w.c+0)=_;omega
   have e2:sub (m5 K lanes - g2 c.reverse) w.c =
     m5 K lanes - g2 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e9 M d lanes x:=fun x hx=>by
    rw[ba,bk,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e9 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m5 K lanes - g2 (w::c).reverse)&&&g5 lanes.length =
     g5 lanes.length:=by
    apply lE o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (c0 AC c.reverse) w.s1=c0 AC (w::c).reverse:=by
    rw[ba,B0];change (c0 AC c.reverse)|||w.s1=(c0 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (c0 AC (w::c).reverse) (c0 AC s)=2^d.length - 1:=by
    apply Jj hsub' o i;rw[q];exact m
   simp only[y,i7,↓reduceIte,Dx,e2,i6,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e9 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma mH {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:B3 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(u0 c2 j f K k2 M m).all (fun s=>!l6 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a4 M A K k2:=by
 have m1:=b2;unfold B3 at b2
 simp only[ag,ce,beq_eq,ble_eq,i6,x5,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v7 M d (AH j1)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Cr M d (AH j1)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l9 (f7 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (m7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=h6&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e9 M a1 c w:=fun w hw=>W0 (x w hw);apply La m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g2 l,l⟩:g9) ∈ u0 c2 j f K k2 M m:=by
  unfold u0;rw[d3,r,t]
  have h1:=Jk p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g2,c0] using h1
 have c3:∀ w ∈ l,e9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o7 d2
 have p1:l.length<=K+1:=by
  have:=p9 htr';rw[bv e1,bx] at this;omega
 have o0:=U2 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=O3 c3 (by omega)
 have z:=n4 c.length (m5 K c) (g2 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p7 (fun t2=>m7 t2 A) c K 1 (f - g2 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g7:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,m7 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g7.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Km (avM_fn:=fun t2=>m7 t2 A) s0 r2 h3 o K AC 0
  (f - g2 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g2 l,l⟩ c1;change !l6 M d a2 c2 j K AC 0 (f - g2 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b7 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:e0 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u0 i e g K j M (l8 M c d A)).all (fun s=>!l6 M c f i e K AC s.ls s.pz s.ws)=AC):a4 M A K j :=
 mH (Co l) m h
lemma e5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:e0 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u0 i e g K [] M (l8 M c d A)).all (fun s=>!l6 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 Br (b7 j l h)
lemma n5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:e0 M c f i e g K d=AC) (m:∀ p ∈ d,c8 p.1 (p.2 - 1)) (h:(u0 i e g K [] M (l8 M c d a5)).all (fun s=>!l6 M c f i e K AC s.ls s.pz s.ws)=AC):c8 M K :=
 Kj (e5 j (fun p l=>lM (m p l)) h)
lemma kF {M c e j g h K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {f:W J} (o:f=l8 M c d A) (l:e0 M c e j g h K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (i:([⟨0,sub h (g2 f),f⟩]:W g9).all (fun s=>!l6 M c e j g K AC s.ls s.pz s.ws)=AC):a4 M A K A:=by subst o;exact E4 l m i
lemma lJ {M c f j e g K:ℕ} {d:W (ℕ×ℕ)} {A l:W ℕ} {i:W J} (q:i=l8 M c d A) (m:e0 M c f j e g K d=AC) (o:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u0 j e g K l M i).all (fun s=>!l6 M c f j e K AC s.ls s.pz s.ws)=AC):a4 M A K l:=by subst q;exact b7 m o h
abbrev y7 (cell target ngoal m60 guard k:ℕ) (s:g9):aa :=
 !l6 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev P1 (cell target ngoal m60 guard k:ℕ) (q:aa×g9):aa :=
 !l6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (u0 M60 GD BI K req M (l8 M T L A)).all (y7 M T NG M60 GD K)
lemma nP {K v t:ℕ} {g:W ℕ} (b0:e0 d4 h6 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AC) (a2:(u0 v 0 0 K [] d4 (l8 d4 h6 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a4 d4 (B m) K (B m)):c8 d4 K:=by
 have c:=Co (A:=a5) b0;have a0:=c;unfold B3 at c
 simp only[ag,ce,beq_eq,ble_eq,i6,x5,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v7 d4 h6 (AH j1)
 have i:∀ w ∈ l8 d4 h6 [] a5,e9 d4 r [] w :=
  fun w hw=>W0 (k w hw)
 apply Kj;apply Br;apply La a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (l8 d4 h6 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g2 l,l⟩:g9) ∈
   u0 v 0 0 K [] d4 (l8 d4 h6 [] a5):=by
  unfold u0
  have h1:=Jk (lanes:=[]) b1 (fun _ h=>by cases h)
   (l8 d4 h6 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g5,m5] using z)
  rw[q];simpa[g2,c0,g5,m5] using h1
 have h:=bo.mp a2 ⟨0,0 - g2 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact kV y (a1 m hm) zs hz hp
abbrev da:=[(22906404885,9)]
abbrev db:=[(61218229881,10)]
abbrev dc:=[(44034165353,9)]
abbrev dd:=[(24702186944,10)]
abbrev de:=[(26850100825,9)]
abbrev df:=[(732871360,10)]
abbrev dg:=[(596523235,10)]
abbrev dh:=[(24702092759,10)]
abbrev di:=[(22906490901,11)]
abbrev dj:=[(22906406229,10)]
abbrev dk:=[(22900985856,8)]
abbrev dl:=[(20719939584,8)]
abbrev dm:=[(20401173715,9)]
abbrev dn:=[(664697280,10),(732871360,10)]
abbrev dp:=[(732871360,11)]
abbrev dq:=[(664697280,10)]
abbrev dr:=[(11451115,11)]
abbrev ds:=[(7190235,10)]
abbrev dt:=B 4031
abbrev du:=B 3839
abbrev dv:=B 4087
abbrev dw:=B 3583
abbrev dx:=B 4091
abbrev dy:=B 4093
abbrev dz:=B 3967
abbrev ea:=B 4063
abbrev eb:=B 4094
abbrev ec:=B 2047
abbrev ed:=B 4079
abbrev ee:=B 3071
abbrev ef:=B 3837
abbrev eg:=B 3831
abbrev eh:=B 3575
abbrev ei:=B 3567
abbrev ej:=B 3838
abbrev ek:=B 3965
abbrev el:=B 4029
abbrev em:=B 3999
abbrev en:=B 3835
abbrev eo:=B 3823
abbrev ep:=B 3807
abbrev er:=B 4015
abbrev es:=B 2015
abbrev et:=B 4023
abbrev eu:=B 4030
abbrev ev:=B 3935
abbrev ew:=B 3579
abbrev ex:=B 2039
abbrev ey:=B 3959
abbrev ez:=B 3966
abbrev fa:=B 3963
abbrev fb:=B 3055
abbrev fc:=B 3951
abbrev fd:=B 3582
abbrev fe:=B 2043
abbrev ff:=B 3069
abbrev fg:=B 3581
abbrev fh:=B 2046
abbrev fi:=B 4027
abbrev fj:=B 3551
abbrev fk:=B 2045
abbrev fl:=B 3039
abbrev fm:=B 3063
abbrev fo:=B 2031
abbrev fp:=B 3070
abbrev fq:=1056964608
abbrev fr:=2181570690
abbrev fs:=0x7ffffffffffffffffffffffff
abbrev ft:=8726282760
abbrev fu:=4363141380
abbrev fv:=1090785345
abbrev fw:=67645734912
abbrev fx:=16515072
abbrev fy:=17452565520
abbrev fz:=0xfffffffffffffffffffffffff
abbrev ga:=0x7fffffffffffffff
abbrev gb:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gc:=34905131040
abbrev gf:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gg:=258048
abbrev gh:=61218229881
abbrev gi:=0x820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev gj:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gk:=0x7fffffffffffffffffffffffffffffffffff
abbrev gl:=63366237947
abbrev gm:=25082033600
abbrev gn:=664697319
abbrev gp:=25088062912
abbrev gq:=0x20820820820
abbrev gr:=33294251999
abbrev gu:=31632775005
abbrev gv:=24702186967
abbrev gw:=0x820820820
abbrev gx:=0xffffffffffffffff
abbrev gy:=732871360
abbrev gz:=11451115
abbrev ia:=59993193975
abbrev ib:=801045440
abbrev ic:=0x7ffffffff
abbrev ie:=0x20820820
abbrev ig:=0x820820820820
abbrev ii:=24696157655
abbrev ij:=0x20820820820820
abbrev ik:=25087968727
abbrev il:=22906490901
abbrev im:=55630049280
abbrev ip:=0xfffffffffffffff
abbrev iq:=59070221815
abbrev ir:=61218463353
abbrev it:=55629840435
abbrev iu:=31632656221
abbrev iv:=25088062935
abbrev iw:=59070443575
abbrev ix:=766958400
abbrev iy:=52626194481
abbrev iz:=0xffffffffffffffffffffffffffffffffffff
abbrev ja:=801045487
abbrev jb:=62174764665
abbrev jc:=0x820820820820820820820820820820820820820
abbrev jd:=53687094450
abbrev je:=33294251968
abbrev jf:=24702186944
abbrev jg:=22906404885
abbrev jh:=44034165353
abbrev ji:=27924209664
abbrev jj:=0x20820820820820820820820820820820820
abbrev jk:=23622321558
abbrev jl:=17212435791
abbrev jm:=0xfffffffff
abbrev jn:=27269529625
abbrev jo:=562300992
abbrev jp:=732871403
abbrev jq:=53448278016
abbrev jr:=20401173696
abbrev js:=664537575
abbrev jt:=60129545784
abbrev ju:=0xffffffffffffff
abbrev jv:=52626197617
abbrev jw:=23628177408
abbrev jx:=22906404864
abbrev jy:=20401173715
abbrev jz:=20401095891
abbrev kc:=0x820820820820820820820820820
abbrev kd:=0x820820820820820
abbrev ke:=630456357
abbrev kf:=117469632
abbrev kg:=664697280
abbrev kh:=62292233914
abbrev ki:=596523235
abbrev kj:=44023677488
abbrev kk:=23622411648
abbrev kl:=17194552393
abbrev km:=0x820820
abbrev kn:=10750569
abbrev ko:=119304192
abbrev kp:=61203521145
abbrev kq:=53700198450
abbrev kr:=51507040944
abbrev ks:=46171685552
abbrev kt:=32220243840
abbrev ku:=27263078400
abbrev kv:=25088061440
abbrev kx:=21474919680
abbrev ky:=17201915200
abbrev kz:=17194552395
abbrev la:=0xfffffffffffffffffffffffffffffffffffffff
abbrev lc:=0x20820820820820820820820
abbrev ld:=85197120
abbrev lf:=85196805
abbrev lg:=25081939415
abbrev lh:=23997276160
abbrev li:=22548664341
abbrev lj:=6555225
abbrev lk:=638455968
abbrev ll:=221512512
abbrev lm:=9320640
abbrev ln:=61218463296
abbrev lp:=60144225848
abbrev lq:=60129775104
abbrev lr:=53687299200
abbrev lu:=32220120990
abbrev lv:=27263078425
abbrev lw:=26850099225
abbrev lx:=24702092759
abbrev ly:=22906490880
abbrev lz:=22554084693
abbrev ma:=22554083349
abbrev mb:=20719861760
abbrev md:=18538893312
abbrev me:=17204036941
abbrev mf:=17187267919
abbrev mg:=16106984080
abbrev mh:=14428738064
abbrev mi:=800852975
abbrev mj:=698616384
abbrev ml:=688036416
abbrev mm:=664694784
abbrev mn:=596377635
abbrev mo:=153354249
abbrev mq:=7886147712
abbrev mr:=11274987
abbrev ms:=10747945
abbrev mt:=8652897
abbrev mu:=2929344
abbrev mv:=0xfffff
abbrev mw:=0x20820
abbrev mx:=630607872
abbrev my:=357912576
abbrev mz:=54774205683
abbrev nd:=26850100825
abbrev nf:=26843547225
abbrev ng:=26241351
abbrev nh:=17210305863
abbrev ni:=17196672320
abbrev nj:=0xffffffff
abbrev nl:=0x20820820820820820
abbrev nm:=698781696
abbrev nn:=119275520
abbrev np:=11182080
abbrev nq:=11012778
abbrev nr:=10385856
abbrev ns:=44034165312
abbrev nt:=42782888112
abbrev nv:=26843649600
abbrev nx:=26172456984
abbrev ny:=22906406229
abbrev nz:=21810462720
abbrev oa:=21480161280
abbrev ob:=21480079380
abbrev oc:=20719940819
abbrev od:=18538824768
abbrev oe:=17185137991
abbrev og:=9177315
abbrev oh:=7885361280
abbrev oi:=11451072
abbrev oj:=10918464
abbrev ok:=772674176
abbrev ol:=698613801
abbrev oo:=664694823
abbrev oq:=630610240
abbrev os:=587348160
abbrev ot:=145635
abbrev ou:=7190235
abbrev ov:=0x9e79e79e7965965965963a69a29a68a29a29a288e28a38e59259659659669a69a6a28a28a28
abbrev ow:=0x41040000000000040001041001040041040040000000040040000000001000040000041041
abbrev ox:=0x41000000000041000001000001040001040001000000001000040000041041000041000040
abbrev oy:=0x40041040041040000000001040000040040000040000000001001041001040041000041001
abbrev oz:=0x40001040041040000040041041001041040001041000000001041040001040040041001001
abbrev pa:=0x40000001000001000000001000001001001001000000000000000040000040000001001000
abbrev pb:=0x1040000000000041001000040040040041040000001040040000000001000041000041041
abbrev pc:=0x1001041001000041040041000001000001041000040000000000041040001001000041040
abbrev pd:=0x1000041000001000000040001000040000040000001041001000000000000041000000000
abbrev pe:=83906880
abbrev pf:=7517048976
abbrev pg:=62174531136
abbrev ph:=59993193920
abbrev pk:=54760836339
abbrev pl:=53700403200
abbrev pm:=38177484800
abbrev pn:=30064772892
abbrev po:=28998219483
abbrev pp:=27269529600
abbrev pr:=24702185495
abbrev ps:=22900987200
abbrev pt:=22900985877
abbrev pu:=18253680657
abbrev pv:=0xffffffffffffffffffffffff
abbrev pw:=0x41041000000000000000041041001001000000000000001001000000000000041000001
abbrev px:=0x41000001040041040041040041001001040040000000040001001040001000041040041
abbrev py:=323825664
abbrev ra:=0x7fffffffffffff
abbrev rb:=0x3fffffffffffff
abbrev rc:=0x1040001001040040040001040001041001041001000040000040041001041000000
abbrev rd:=28371264
abbrev re:=10750528
abbrev rf:=9961510
abbrev rg:=5059776
abbrev rh:=0x40000000000000001040000040001000000001000040001000001000040040040
abbrev ri:=9817030656
abbrev rj:=698616425
abbrev rk:=62292471424
abbrev rl:=55616683200
abbrev rm:=36507224226
abbrev rn:=357826581
abbrev ro:=27269632025
abbrev rp:=27263080000
abbrev rq:=25776095256
abbrev rr:=22900985856
abbrev rs:=22548665685
abbrev rt:=17201890631
abbrev ru:=117469184
abbrev rv:=10918505
abbrev rx:=0x10528b411597
abbrev ry:=7886078096
abbrev rz:=772674208
abbrev sc:=7633662400
abbrev sd:=705565312
abbrev se:=698784320
abbrev sf:=664535079
abbrev sg:=630458725
abbrev sh:=596523200
abbrev si:=596520995
abbrev sj:=596377600
abbrev sk:=587204835
abbrev sn:=579477504
abbrev so:=426088000
abbrev sp:=289670208
abbrev sq:=9318435
abbrev sr:=5857280
abbrev ss:=57996214326
abbrev su:=55834787840
abbrev sv:=55630052544
abbrev sw:=54774414528
abbrev sx:=44023878192
abbrev sy:=41876717744
abbrev s2:=37580966115
abbrev s3:=31146116957
abbrev s4:=31138633565
abbrev s5:=28371279
abbrev s6:=27924103194
abbrev s7:=27262976025
abbrev s8:=27262976000
abbrev s9:=25776193536
abbrev ta:=23628087318
abbrev tb:=21474837780
abbrev tc:=18258067473
abbrev td:=17203987789
abbrev te:=17201915207
abbrev tf:=17194585161
abbrev tg:=17193504071
abbrev th:=14428668432
abbrev ti:=10383399
abbrev tj:=0x3c66c754b60d491753
abbrev tk:=7079643
abbrev tm:=6657625
abbrev tn:=3408704
abbrev tp:=352407552
abbrev tq:=323747840
abbrev tr:=798912
abbrev ts:=7886147728
abbrev tu:=5452615680
abbrev tv:=29120
abbrev tw:=27306048
abbrev tx:=10528843
abbrev ty:=10117120
abbrev tz:=66588503936
abbrev ua:=6555200
abbrev ub:=61218226233
abbrev uc:=54774411315
abbrev ud:=54761045235
abbrev ue:=52613349425
abbrev uf:=44963402288
abbrev ug:=41876918320
abbrev uh:=38420811776
abbrev ui:=38420611120
abbrev uj:=37590141155
abbrev uk:=31625172800
abbrev ul:=27269531200
abbrev um:=27263080025
abbrev uo:=26850201600
abbrev uq:=26843649625
abbrev ur:=22906406208
abbrev ut:=20719939584
abbrev uu:=17211362377
abbrev uv:=17209237504
abbrev uw:=17209229315
abbrev ux:=17193525255
abbrev uy:=17179895111
abbrev uz:=0x60678760800a70c88d00e11069281361409665e660062
abbrev va:=0x3ffff
abbrev vb:=0x28018224470c60e6d02522940d689879a85c6de8603e2
abbrev vc:=834928640
abbrev vd:=630456320
abbrev ve:=596520960
abbrev vf:=426086425
abbrev vg:=27306059
abbrev vh:=153354816
abbrev vi:=13312000
abbrev vj:=11010090
abbrev vk:=10487881
abbrev vl:=0x5c05415024842c62472ca44c3cd45075e6df6a0622
abbrev vm:=9814708224
abbrev vn:=7516262544
abbrev vo:=5704515600
abbrev vp:=1863680
abbrev vq:=170601
abbrev vr:=0xa248a18a29269658a68e5a28a28a279e7a28a28
abbrev vs:=0x40001000000040000000000041040000040000
abbrev vt:=0x40000041040000000001041041001001000040
abbrev vu:=0x40000000001001040001000000041041041001
abbrev vv:=0x40000000001000000040040040000000001041
abbrev vw:=0x40000000000000001000041041000000000000
abbrev vx:=0x1000040041041001000001001000041041040
abbrev vy:=0x1000000041040000000041041040041041041
abbrev vz:=0x1000000000001001041041000041040000041
abbrev wc:=83906565
abbrev wd:=61218459648
abbrev we:=60144455168
abbrev wf:=57996435456
abbrev wg:=56922427392
abbrev wh:=56922210357
abbrev wi:=55616474355
abbrev wj:=53435432960
abbrev wk:=52626395136
abbrev wl:=46182173376
abbrev wm:=44023417449
abbrev wn:=38168312000
abbrev wo:=30534649600
abbrev wp:=30072112924
abbrev wq:=28998219456
abbrev wr:=28998217755
abbrev wt:=28998217728
abbrev wu:=27269531225
abbrev wv:=25769902104
abbrev ww:=23991510400
abbrev wx:=23622410240
abbrev wy:=20719940800
abbrev wz:=19332145152
abbrev xb:=18253612113
abbrev xc:=17201905669
abbrev xd:=17187267904
abbrev xe:=16106984064
abbrev xf:=15036056448
abbrev xg:=13962052416
abbrev xh:=0x600704745
abbrev xi:=0x5403c12455c64474cc
abbrev xj:=0x2ca4505d675c
abbrev xk:=0x28628b40c4111120940d501789881a85b79d
abbrev xl:=0x1802c11c548c5cd4d1
abbrev xm:=9320675
abbrev xn:=766774125
abbrev xo:=738595328
abbrev xp:=732868608
abbrev xq:=705565344
abbrev xr:=6817434
abbrev xt:=638320800
abbrev xu:=6293016
abbrev xv:=6124992
abbrev xw:=4981971
abbrev xx:=443131520
abbrev xy:=318846144
abbrev xz:=2359881
abbrev ya:=187478016
abbrev yc:=119275968
abbrev yd:=0xfffffffffffffffffffffffffffffffffff
abbrev ye:=0x40001000040001040041041041000041041
abbrev yf:=0x40000000001040001000000041041041001
abbrev yg:=0x269679e79e39248a59a69a39a79e79e79e3
abbrev yh:=0xc054648958a5cb85e
abbrev yi:=79059
abbrev yj:=9666036288
abbrev yk:=922272
abbrev yl:=7518028224
abbrev ym:=5704585232
abbrev yn:=158080
abbrev yo:=9850917
abbrev yp:=7190208
abbrev yq:=6923904
abbrev yr:=51130368
abbrev yu:=28363072
abbrev yv:=26216775
abbrev yw:=12483
abbrev yx:=12249984
abbrev yy:=11184768
abbrev yz:=10652160
abbrev za:=0x8a29249669a69a69a68619238629a6
abbrev zb:=0x820820820820820820820820820820
abbrev zd:=715827840
abbrev ze:=647495718
abbrev zf:=620908544
abbrev zg:=570566784
abbrev zi:=494143325
abbrev zj:=460175040
abbrev zk:=425985625
abbrev zm:=425985600
abbrev zn:=117469639
abbrev zo:=66588250046
abbrev zp:=66521915261
abbrev zq:=63366479611
abbrev zr:=62159822457
abbrev zu:=62159588985
abbrev zv:=61218459705
abbrev zw:=61218229824
abbrev zx:=59992968695
abbrev zy:=57982062006
abbrev zz:=57811402805
abbrev F2:=56922427445
abbrev L0:=56922213749
abbrev L5:=55629843699
abbrev L8:=53448281152
abbrev St:=48330181485
abbrev aa0:=46903769835
abbrev aa1:=44963201536
abbrev aa2:=44034333248
abbrev aa3:=44034162729
abbrev aa4:=44023677472
abbrev aa5:=44023677440
abbrev aa6:=42782888064
abbrev aa7:=42530404839
abbrev aa8:=40802191782
abbrev aa9:=38420025472
abbrev ab0:=37590141120
abbrev ab1:=37581750448
abbrev ab2:=37581109475
abbrev ab3:=36507363456
abbrev ab4:=26843648025
abbrev ab5:=25082033623
abbrev ab6:=25081937920
abbrev ab7:=24702185472
abbrev ab8:=24696157632
abbrev ab9:=22900901205
abbrev ac0:=22900899840
abbrev ac1:=22554169365
abbrev ac2:=22548664320
abbrev ac3:=20719861779
abbrev ac4:=19327426578
abbrev ac5:=18543280128
abbrev ac6:=17211329600
abbrev ac7:=17210305856
abbrev ac8:=17201913856
abbrev ac9:=17201890629
abbrev ad0:=17196657728
abbrev ad1:=17196646400
abbrev ad2:=17192455235
abbrev ad3:=17187267840
abbrev ad4:=17186202699
abbrev ad5:=17185137984
abbrev ad6:=15032976000
abbrev ad7:=11812016784
abbrev ad8:=0x9248a58a49249a69a69a69a68a6
abbrev ad9:=0x49e4df5a2
abbrev ae0:=0x1d3214296
abbrev ae1:=0x1442ca5d6
abbrev ae2:=0x21965963924924924924921864
abbrev ae3:=0x20820820820820820820820820
abbrev ae4:=9699365
abbrev ae5:=9318400
abbrev ae6:=2884288
abbrev ae7:=1864128
abbrev ae8:=0x614708804b48c5cd50e4d1759
abbrev ae9:=7886147584
abbrev af0:=7635468736
abbrev af1:=7517048960
abbrev af2:=5453926400
abbrev af3:=12845105
abbrev af4:=12516288
abbrev af5:=12061614
abbrev af6:=10915881
abbrev af7:=0xc124785f
abbrev af8:=0x60068474520a51631e3a2463
abbrev af9:=0x259659239249249258a38e3
abbrev ag0:=0x218a49269a69a69a19629a6
abbrev ag1:=0x218629a69a69a49a49219a2
abbrev ag2:=772539040
abbrev ag3:=755161920
abbrev ag4:=715655850
abbrev ag5:=688033792
abbrev ag6:=687868521
abbrev ag7:=654313959
abbrev ag8:=638455936
abbrev ag9:=637692288
abbrev ah0:=620908581
abbrev ah1:=528349120
abbrev ah2:=460173312
abbrev ah3:=426088025
abbrev ah4:=392000983
abbrev ah5:=392000960
abbrev ah6:=385971671
abbrev ah7:=385971648
abbrev ah8:=369100182
abbrev ah9:=323826880
abbrev ai0:=318844928
abbrev ai1:=255591360
abbrev ai2:=221511693
abbrev ai3:=221511680
abbrev ai4:=119304640
abbrev ai5:=119275975
abbrev ai6:=0x8629249249a49659228e3
abbrev ai7:=0x820820820820820820820
abbrev ai8:=0x5c05414852c624744c3cd
abbrev ai9:=0x58050248440c89881a79c
abbrev aj0:=0x1802c11c548c5cd4d1759
abbrev aj1:=6030807
abbrev aj2:=3994560
abbrev aj3:=0xc05464895cb3d831b45d
abbrev aj4:=0x404d235831941c45d7de
abbrev aj5:=0x268e58a28a39658e5962
abbrev aj6:=0x20820820820820820820
abbrev aj7:=(2275,5)
abbrev aj8:=(ld,5)
abbrev aj9:=(jo,5)
abbrev ak0:=(mt,5)
abbrev ak1:=(lf,5)
abbrev ak2:=(re,5)
abbrev ak3:=(pe,5)
abbrev ak4:=(ms,5)
abbrev ak5:=(mb,5)
abbrev ak6:=(lw,6)
abbrev ak7:=(jr,6)
lemma i1:a5.all (fun x=>(Nat.land x d4==x)&&(x != 0)&&(x != d4))=AC:=by decide +kernel
lemma i3:a5.Nodup:=by decide +kernel
abbrev jO:List (ℕ×ℕ):=[]
abbrev jP:List (ℕ×ℕ):=[]
abbrev jQ:List (ℕ×ℕ):=[]
abbrev hZ:=[aj7,(yw,5)]
abbrev iA:List (ℕ×ℕ):=[]
abbrev iB:=[aj7,(1235,5),(rm,5),(3250,5)]
abbrev iC:List (ℕ×ℕ):=[]
abbrev iD:=[(ru,4)]
abbrev iE:=[(rm,5),(ot,8),(pk,9),(yi,8),(lr,7)]
abbrev iF:=[(ua,5),(ri,5),(yj,5),(vh,5)]
abbrev iG:List (ℕ×ℕ):=[]
abbrev iH:=[aj7,(yw,5)]
abbrev iI:List (ℕ×ℕ):=[]
abbrev iJ:=[(21810380820,5),(ma,7),(rn,7)]
abbrev iK:=[(ul,9),(mo,5),(yj,5),(lj,8),(jn,9)]
abbrev iL:=[(26850203225,11)]
abbrev iM:=[(kp,11)]
abbrev iN:=[(ah3,11)]
abbrev iO:=[(698784361,11)]
abbrev iP:=[(ai3,4)]
abbrev iQ:List (ℕ×ℕ):=[]
abbrev iR:=[(11182122,5),(af6,6)]
abbrev Qf:=[(mj,7),ak2,aj9,ak0,(mo,5),(xz,5),ak4,(ag6,6),(ol,7)]
abbrev Qg:=de
abbrev Qh:=[(kn,8)]
abbrev Qi:=dc
abbrev Qj:=[(kn,8)]
abbrev Qk:=[(ub,9)]
abbrev Ql:List (ℕ×ℕ):=[]
abbrev Qm:List (ℕ×ℕ):=[]
abbrev Qn:=[(iy,6),ak6,(ua,5),ak2,ak4,ak0,(lp,8)]
abbrev Qo:=[(10488360,5),(2665,5),(vj,5),ak4,aj7,ak0,(og,7),(nq,7)]
abbrev Qp:=[(rn,7),(li,6),(22900899861,6),ak1,(wc,5),(ma,7),(tc,5)]
abbrev Qq:=da
abbrev Qr:=[(mx,6),(ko,6)]
abbrev Qs:List (ℕ×ℕ):=[]
abbrev Qt:List (ℕ×ℕ):=[]
abbrev Qu:=[(pt,8),(ob,5),(tc,5),(5505045,5),(ma,7),(pu,5),(4526097,5),(352407573,5)]
abbrev Qv:=[(99864,5),(37449,5),(jv,8),(gh,10),(42949839360,5),(vq,7),(rv,9),(27269633600,10),(um,10)]
abbrev Qw:=[(tr,5),(ae6,5)]
abbrev Qx:=[(xr,7),(13107250,5),(kq,8),(jd,8),(nq,7)]
abbrev Qy:List (ℕ×ℕ):=[]
abbrev Qz:=[(jw,6),(23997186048,4)]
abbrev Ra:List (ℕ×ℕ):=[]
abbrev Rb:=[(lh,7),(yr,5),(ko,7),(py,8),(jx,7),(ut,8)]
abbrev Rc:=[(kv,11)]
abbrev Rd:=[(py,8),ak5,(jx,7),(rr,8),(tq,5)]
abbrev Re:=[(kv,11)]
abbrev Rf:=[ak5]
abbrev Rg:=[(nn,5),(sp,5),(3272355840,6),(my,8),(jx,8),(ko,8),(ah7,9),(tp,5),(md,5)]
abbrev Rh:List (ℕ×ℕ):=[]
abbrev Ri:=[(ns,6)]
abbrev Rj:=[aj8,(tp,5),(rr,8),(jx,7),(ai4,9),(my,7),(lh,8)]
abbrev Rk:=[(ab4,7),(md,5),(nx,5),(pu,5),(26172555264,5),(s7,7)]
abbrev Rl:=[(85217280,4)]
abbrev Rm:=[(ac5,4),(jx,7),(ac0,5),(tp,5),(my,7),(af2,5)]
abbrev Rn:=[(kk,6),(wx,4),(ru,4),(xy,6),(kf,6),ak7,(ww,7),(sc,7),(20719862976,5)]
abbrev Ro:=[(md,5),(ly,9),(tu,5),(5453905920,5),ak3,aj8,(od,5),(sp,5),(3271569408,5),(yr,5),(jx,7),(ko,7),(my,7),(391999488,9),(xy,6),(gm,9),(ww,7),(lh,7)]
abbrev Rp:=[(lm,7),(vi,5),(pl,7),(jr,7),(rg,7),(lr,7)]
abbrev Rq:=[(sj,5),(ae5,5)]
abbrev Rr:=[(wy,9),(zg,5),(ab3,5),(lr,7),(os,7),(55616679936,7)]
abbrev Rs:=[(jq,8)]
abbrev Rt:=[(jq,7),(pl,7),(ve,8),(py,8),(ut,8)]
abbrev Ru:=[(py,8)]
abbrev Rv:=dl
abbrev Rw:=[(pm,7),(jq,7),(wj,5),(vc,5),ak5,(sj,5),(tq,5)]
abbrev Rx:=[(sh,9),(tr,5),(sw,10),(rg,7),(lr,7),(9054336,5),(lm,7),(4793472,5),(19327427712,5),(ab3,5),(zg,5),(sn,5),(ah9,9),(rl,10),(im,10)]
abbrev Ry:=[(sq,8),(oi,9),(kn,8)]
abbrev Rz:=[(jz,6),(yi,6),(20401172499,6),ak7]
abbrev Sa:=[(iy,7),ak0,(xb,5)]
abbrev Sb:=[(se,8),(ll,7),(218157888,7),(nm,7),(oq,8)]
abbrev Sc:=[(sh,9)]
abbrev Sd:=[(sh,9)]
abbrev Se:=dn
abbrev Sf:=[(oj,8)]
abbrev Sg:=[(ml,8)]
abbrev Sh:=[(oi,9)]
abbrev Si:=[(oj,7),(mu,6),(ag5,5),(ml,7),(xp,8),(yz,5),(ae6,5)]
abbrev Sj:=[ak0,aj8,aj9,(ke,7)]
abbrev Sk:=[(tv,5),(jk,7),(kk,7),(95703,8),(rs,8)]
abbrev Sl:=[(yi,8)]
abbrev Sm:=dm
abbrev Sn:=[(rs,8),ak7,(jz,6),(kk,6),(jy,8),(95703,8),(tv,5)]
abbrev So:=[(gy,10),(ix,10)]
abbrev Sp:=[aj8,aj9,(tv,5),(kf,7),(oq,8),(lm,6),(mm,9)]
abbrev Sq:=[aj9,(lm,6),(mj,7),(mu,7),(xp,9),(os,6)]
abbrev Sr:=dn
abbrev Ss:=df
abbrev Su:List (ℕ×ℕ):=[]
abbrev Sv:=[(nr,8),(tn,5),(1835456,4),(ty,5),(aj2,8),(vp,4)]
abbrev Sw:=[(af4,10)]
abbrev Sx:=[(nq,6)]
abbrev Sy:=[(lq,6)]
abbrev Sz:=[(jk,6),(jy,8),(li,6),(kk,6),(rs,7),(95703,7)]
abbrev Ta:=[(mm,8),(ko,6),(kf,6),(nr,8),(aj2,8),aj8,(yx,7),(ix,9)]
abbrev Tb:=df
abbrev Tc:=[(yq,7)]
abbrev Td:=[(oj,6),(os,6),(se,8),(oi,8),aj9,(sj,5),(ae5,5),(174720,5),(zd,8),(np,5)]
abbrev Te:=df
abbrev Tf:=df
abbrev Tg:=[(mm,9)]
abbrev Th:=[(xw,6),(jd,6),(jz,6),(ab0,4),(iy,6),(kq,6),(og,6),(jv,7),(uj,7),(tc,4),(8915106,4)]
abbrev Ti:=[(ai1,7),(yx,7),(oi,8),(oj,6),(647651328,5),(ag9,5),(kf,6),(238551936,4),(ml,6),(mu,6),(mx,6),(lm,6),(se,8),(255652800,9)]
abbrev Tj:=[(xw,7),(ta,7),(jk,7),(jz,7),(lz,8)]
abbrev Tk:=[(nd,9),(ii,10),(ah1,11),(ji,7),(lv,9),(lu,10)]
abbrev Tl:=[(nn,5),(rf,5),(ke,7)]
abbrev Tm:=[(wh,9)]
abbrev Tn:=[(ae4,5),(2470,5),(rf,5),(aj1,8),(lx,10),(10226151,8),(L0,10),(zy,9),(ss,9)]
abbrev To:=[(ly,9)]
abbrev Tp:=dg
abbrev Tq:=[(kf,7),aj8,(yn,5),(nr,8),(oq,8)]
abbrev Tr:=[(oo,10)]
abbrev Ts:=dq
abbrev Tt:=[(rf,5),(ty,5),(vp,4),(ae4,5)]
abbrev Tu:=[(nr,9)]
abbrev Tv:=[(ai4,9)]
abbrev Tw:=[(sf,9)]
abbrev Tx:=[(mm,8),(nr,8),ak1,aj8,ak3,(ae7,6),(wc,5),(yo,6)]
abbrev Ty:=dg
abbrev Tz:=[(kg,10),(oo,10)]
abbrev Ua:=dq
abbrev Ub:=dg
abbrev Uc:=dg
abbrev Ud:=dq
abbrev Ue:=[(si,9)]
abbrev Uf:=[(sg,7),(zn,7),(oq,7),(xm,8),(yc,5),(kf,6),(ke,6),(lm,6),(mx,6),(ko,6),(119304199,7),(sq,6),(ag9,5),(ze,5),(ah0,5)]
abbrev Ug:=[(mo,5),(pp,7)]
abbrev Uh:=da
abbrev Ui:=dj
abbrev Uj:=dj
abbrev Uk:=da
abbrev Ul:=da
abbrev Um:=da
abbrev Un:=[(ur,7),(jg,8),(ab9,7),(lz,7),(357827925,7)]
abbrev Uo:=[(ab7,7),(sr,5),(rg,6)]
abbrev Up:List (ℕ×ℕ):=[]
abbrev Uq:=[ak6,(nf,6),(lj,6),(xg,5),(pn,6),(ma,6),(wp,7),(lz,7)]
abbrev Ur:=[(ny,9),(jg,8),(ob,5),ak1,(31625054045,9),(31632656192,9),(zi,9),(s3,9)]
abbrev Us:=dh
abbrev Ut:=[(jw,7),(1835456,4),(vp,4),(ae7,6),(sr,5),(oa,5),(xv,8)]
abbrev Uu:=dd
abbrev Uv:=[(ac1,9)]
abbrev Uw:=[(xv,9)]
abbrev Ux:=[(ii,10)]
abbrev Uy:=[(kk,7)]
abbrev Uz:=[(jw,7)]
abbrev Va:=[(oa,5),(kx,5),(7989120,7)]
abbrev Vb:=[(pr,9),(xv,8),(ae7,6),(5591061,6),(ii,9),(lx,9)]
abbrev Vc:=[(1820,5),(3670912,4)]
abbrev Vd:=[(jk,7),(1430,5),(1820,5),(3670912,4),(pn,7),(7866270,8)]
abbrev Ve:=[(lu,10)]
abbrev Vf:=[(sf,9)]
abbrev Vg:=[ak1]
abbrev Vh:=[(ke,7),(mn,6),(10226151,8),(sk,6),ak0,(ai5,8)]
abbrev Vi:=[(ke,8)]
abbrev Vj:=[aj7]
abbrev Vk:=[(sg,8),aj9,aj8,(og,7),(ag7,8)]
abbrev Vl:=[(mn,6),ak1,(ke,7),aj9,(og,6),(sk,6)]
abbrev Vm:=[(654473703,10)]
abbrev Vn:=[(gn,11),(iu,11),(gv,11),(s4,10),(ix,10),(tz,11),(aa7,11)]
abbrev Vo:=[(ku,8),(vm,5),(jn,9),(vf,9),(mo,5)]
abbrev Vp:=di
abbrev Vq:=di
abbrev Vr:=[(wx,4),(ru,4),(nz,5),(91520,5),(tu,5),(tv,5),(kf,7),(kk,7),(wy,9)]
abbrev Vs:=[(wj,5),(vc,5),ak2,(od,5),(sp,5),(698613760,5),(pp,7),(zm,7),(44722031168,8),(L8,8)]
abbrev Vt:=[(oa,5),(su,5),(9850880,4)]
abbrev Vu:=[(tu,5),(nz,5),(sr,5),(ah5,10),(yn,5),(gm,10),(jf,10),(nr,9),(wf,9),(wg,8)]
abbrev Vv:=[(sv,12)]
abbrev Vw:=[(ph,13)]
abbrev Vx:=[(kx,5),(5452595520,4),ak3]
abbrev Vy:=[(kx,5),ak3,(rs,8),(kk,7),(kf,7),(ii,10),(ps,9),(ah6,10),(lg,10)]
abbrev Vz:=[(ab5,12)]
abbrev Wa:=[(sf,9),(vd,4),(mx,6),(yo,6),(ti,9),(ke,7),(nn,5),(ty,5),ak1,(rf,5),(mm,8)]
abbrev Wb:=[(oo,11)]
abbrev Wc:=[(iq,12)]
abbrev Wd:=dk
abbrev We:=[(ps,9)]
abbrev Wf:=dk
abbrev Wg:=[(kx,5),ak3,(ww,7),(sc,7),(ac2,5),(tp,5)]
abbrev Wh:=[ak2]
abbrev Wi:=[(ue,5),(od,5),ak5,(jz,6),(sk,6),(318768339,6)]
abbrev Wj:=[(wh,9)]
abbrev Wk:=[(wf,9)]
abbrev Wl:=[(iy,7),(jq,7),(ac3,7)]
abbrev Wm:=[(jq,8)]
abbrev Wn:=[(iy,8)]
abbrev Wo:=[(os,6)]
abbrev Wp:=[(mn,6),(af3,5),(jq,7),(iy,7),(vc,5),(tq,5),ak5,(wj,5),(38177341475,7)]
abbrev Wq:=[aj9,(it,10),(xb,5),(4457553,5),(sk,6),(jv,8),(L8,8),(wi,9)]
abbrev Wr:=[(ac1,9)]
abbrev Ws:=[(li,6),(yo,6),(oa,5),(ob,5),(F2,9),(su,5),(6123543,8),(ti,8)]
abbrev Wt:=dj
abbrev Wu:=[(lg,10)]
abbrev Wv:=dh
abbrev Ww:=da
abbrev Wx:=da
abbrev Wy:=[(ur,7),(ob,5),(jg,8),ak1,(lx,9),(af0,7),(lg,9)]
abbrev Wz:=[(ik,11)]
abbrev Xa:=[ak5,(ai0,5),(wn,7),(os,6),ak7,(od,5)]
abbrev Xb:=[ak3,(ac2,5),(wc,5),ak1,(yo,6),(mx,6),(ae7,6),aj8,(ob,5),(tb,5),(oa,5),(kx,5),(nr,8),(gm,10),(lh,7),(gn,11),(mm,8),(jg,8),(40349356069,7),(F2,9),(gv,11),(iw,11),(zx,12),(ah4,11),(57811619840,9),(aa8,5)]
abbrev Xc:=[(kn,8),(lj,8),(jt,8),(ub,9)]
abbrev Xd:=[(lj,8)]
abbrev Xe:=[(ns,6)]
abbrev Xf:=dc
abbrev Xg:=dc
abbrev Xh:=dc
abbrev Xi:=[(kn,6)]
abbrev Xj:List (ℕ×ℕ):=[]
abbrev Xk:=[(og,6),(vj,5),aj7]
abbrev Xl:=[(iy,6),ak6,(nf,6),(jt,6),(jh,7),(zw,6),(nd,8),(ns,5)]
abbrev Xm:=[(jh,7),(nf,6),ak6,ak4,(4457553,5),(ua,5),(iy,7)]
abbrev Xn:=[(ah7,9)]
abbrev Xo:=[(ps,9)]
abbrev Xp:=dl
abbrev Xq:=[ak7,(xy,6),ak5,(kf,7),ak3,(ai0,5),(ru,5)]
abbrev Xr:=[(gh,10),(ah2,9),(mm,9),(rj,9),(zk,9),(uk,10)]
abbrev Xs:=[(gh,11)]
abbrev Xt:=[(kp,11)]
abbrev Xu:=[(sr,5),(tr,5),(4793472,5),(91520,5),(jw,7),(kk,7),(rg,8),(jr,8),(7518056896,8)]
abbrev Xv:=[(ln,11)]
abbrev Xw:=[(kn,8),ak2,ak4,(lw,7),(lj,8),(lp,9),(xu,5)]
abbrev Xx:=[(gh,11)]
abbrev Xy:=[(iy,7),(ac0,5),(rn,7),(jx,7),(ue,5),(vc,5),(ke,7),(jq,7)]
abbrev Xz:=[(rq,5),(jh,9),(jt,7),(26850201625,9),(kp,10),(ln,10)]
abbrev Ya:=[(yz,5),(232960,5),(rv,9),(kp,10),(uq,8),(jt,7),(ln,10),(gh,10),(xu,5),(60129771520,5),(60129542200,5),(rq,5),(6391296,5),(s9,5),(37449,5),(af6,6),(lq,7),(vq,7),(tm,9),(zv,9)]
abbrev Yb:=[(ir,12)]
abbrev Yc:=[aj7,(vj,5),ak0,(2860,5),(xn,9),(og,8),(nq,8),(732692523,9),(671091240,5)]
abbrev Yd:=[(rg,6),(lj,8),(99864,5),(74898,5),(1690,5),(yq,7),(yi,7),(108160,5)]
abbrev Ye:=dc
abbrev Yf:=[(kq,6),(iy,6),(jq,6),(mn,7),(ac3,7)]
abbrev Yg:=[(ji,6),(yp,8),ak7,(nv,6),(wt,7)]
abbrev Yh:=[(jt,6),(s7,7)]
abbrev Yi:=[(44023585385,7),(jt,6),(lq,6),(kp,9),(lv,9),(62159818752,7),(zu,9)]
abbrev Yj:=[(pt,9),(zr,11)]
abbrev Yk:=[(pl,6),(45108341376,8),(lr,6),(lq,6)]
abbrev Yl:=[(si,9),(St,10),(uc,10),(zp,12),(rk,10),(kh,10),(ab2,7)]
abbrev Ym:=[(py,8),(xy,6),(so,9),(tq,5),(xx,8)]
abbrev Yn:=[(ve,8),(os,7),(yy,8),(se,9)]
abbrev Yo:=[(732868651,11)]
abbrev Yp:=dp
abbrev Yq:=dr
abbrev Yr:=[(ki,11)]
abbrev Ys:=[(oi,9)]
abbrev Yt:=[(mr,9)]
abbrev Yu:=[(lm,8)]
abbrev Yv:=[(rv,9)]
abbrev Yw:=[(xm,9)]
abbrev Yx:=[(yy,7),(ot,6),(oj,6),(np,5),(yw,5),(lm,7),(rv,8)]
abbrev Yy:=[(lm,6),(oj,6),(vq,6),(mu,7),(xz,5),(xm,8)]
abbrev Yz:=[ak4,ak2,(si,9),(lm,6),(gy,10),(mo,5),(xz,5),(579338274,5),(8785953,5),(sn,5),aj9,(ol,7),(mn,7),(rj,9),(gz,10)]
abbrev Za:=dr
abbrev Zb:=[(mi,12)]
abbrev Zc:=dr
abbrev Zd:=dp
abbrev Ze:=dp
abbrev Zf:=[(xn,9),(10488360,5),(vj,5),ak4,(np,5),aj7,ak0,(ol,6),(si,9),(vq,6),(ke,6),(os,6),(nq,7),(gy,10),(se,8),(zd,8),(mr,9),(yn,5),(174720,5),(rf,5),(2860,5),(sq,7),(ml,6)]
abbrev Ly:=di
abbrev Lz:=[(pr,11)]
abbrev Ma:=[(ot,6),(zg,5),(sn,5),(9054336,5),(ve,8),(lm,7),(os,7),(sq,7)]
abbrev Mb:=[(oc,11)]
abbrev Mc:=[(oc,11)]
abbrev Md:=[(uo,5),(wk,4)]
abbrev Me:=[(pp,7),(mj,6),(61069069824,4),(62159588928,7),(ri,5)]
abbrev Mf:=dd
abbrev Mg:=dm
abbrev Mh:=[(6657600,6),ak2,(wd,7),(nv,6)]
abbrev Mi:=[(ma,6),(li,7),(jy,8),(ac4,5),(oa,5),(jk,6),(jf,9)]
abbrev Mj:=[(gm,10)]
abbrev Mk:=dd
abbrev Ml:=dk
abbrev Mm:=dl
abbrev Mn:=[(ko,6),(ru,4),(lh,7),(jx,6),(wx,4),(wz,4),(ac5,4),(my,6),(ab7,7)]
abbrev Mo:=[(jf,9),(ur,7),(sc,7),ak7,(kv,9),(kk,6),(md,5),(kx,5),(nz,5),(gm,9)]
abbrev Mp:=[(lx,10),(lg,10)]
abbrev Mq:=[(ab8,9)]
abbrev Mr:=[(yp,9)]
abbrev Ms:=dd
abbrev Mt:=[(jr,7),(rg,7),(jw,6),(mu,6),(91520,5)]
abbrev Mu:=[(nz,5),(pu,5),(pt,9),(sc,7),(jy,8),(tb,5),(ac4,5),(li,7),(20719939603,9),(gv,11),(gp,11),(ik,11)]
abbrev Mv:=[(pk,9)]
abbrev Mw:=db
abbrev Mx:=[(6815770,5),(wl,7),(mr,8),(tk,8),(13107250,5),(kq,7)]
abbrev My:=db
abbrev Mz:=[(jd,7),(uj,7),(jz,6),(kq,7),(ab0,4)]
abbrev Na:=[(mz,10)]
abbrev Nb:=db
abbrev Nc:=db
abbrev Nd:=[(3250,5),(mr,8),(kq,7),(jd,7),(tk,8)]
abbrev Nf:=de
abbrev Ng:=[(mr,9)]
abbrev Nh:=db
abbrev Ni:=[(tk,9)]
abbrev Nj:=[(lj,6),(nf,6),(ns,5),(kn,6),(jt,6),(iy,6),ak6,(lp,7),(jv,7),(jh,7)]
abbrev Nk:=[(kn,6),(kh,9),(mz,9),(xr,6),(nq,6),(lj,6),ak6,(jt,6),(nf,6),(og,6),(xw,6),(iy,6),(jh,7),(wm,5),(aa3,5),(ns,5),(gh,9)]
abbrev Nl:=[(ma,7)]
abbrev Nm:=[(mj,7),(11983680,8),(ll,7),(yz,5),(nm,6)]
abbrev Nn:=[(ml,7)]
abbrev No:=[(nm,7),(mj,6),(ll,6),(ag3,8)]
abbrev Np:=[(ml,8)]
abbrev Nq:=[(mj,6),(ag5,5),(tn,5),(yz,5),(54080,5),(ml,7),(oj,7)]
abbrev Nr:=[(uc,10)]
abbrev Ns:=[(pk,9)]
abbrev Nt:=[(ss,9)]
abbrev Nu:=[(mz,10)]
abbrev Nv:=dh
abbrev Nw:=[(jd,7),(yl,4),(uj,7),(xw,6),(jk,6),(kq,7),(2470,5)]
abbrev Nx:=[(gl,11),(ah4,11),(jd,7),(ii,10),(sh,9),(gz,10),(iw,11),(tz,11),(iq,11),(af5,7),(7989120,7)]
abbrev Ny:=[(tk,9),(lu,10),(s6,7),(mr,9),(nd,9),(it,10),(oc,10)]
abbrev Nz:=[(gp,12)]
abbrev Oa:=[(jp,12)]
abbrev Ob:=[(mn,6),(ag4,7),(ai1,7),(mr,8)]
abbrev Oc:=[(xn,9)]
abbrev Od:=[(lv,9),(nd,9)]
abbrev Oe:=[(rp,9),(tm,9)]
abbrev Of:=[(iu,11),(uk,10)]
abbrev Og:=[(ly,9),(zk,9)]
abbrev Oh:=[(um,10)]
abbrev Oi:=[(tm,9)]
abbrev Oj:=[(rp,9)]
abbrev Ok:=[(il,10)]
abbrev Ol:=[(ly,9)]
abbrev Om:=[(pt,9)]
abbrev On:=[(jg,8),(ll,6),(my,6),(pn,6),(uq,8),(so,8),(jn,8),(li,6)]
abbrev Oo:=[(gv,11)]
abbrev Op:=[(ou,10),(ii,10)]
abbrev Oq:=[(tm,9),(s4,10)]
abbrev Os:=dm
abbrev Ot:=ds
abbrev Ou:=[(po,11)]
abbrev Ov:=[(tm,9)]
abbrev Ow:=ds
abbrev Ox:=[(gv,11)]
abbrev Oy:=ds
abbrev Oz:=de
abbrev Pa:=de
abbrev Pb:=[(wr,9),(yq,6),(mu,6),(jy,8),ak6,(jk,6),(uq,8),(s3,9),(wq,9),(pr,9),(6657600,6),(5059795,8),(xg,5)]
abbrev Pc:=[(nq,6),(ke,6),(vq,6),(ol,6),(jk,6),(ta,6),(so,8),(oi,8),(jg,8),(jy,8),(xm,8),(ny,9),(62174527545,9),(kp,9),(kh,9),(pr,9),(rk,9),(mi,10),(kv,9),(ib,11),(ah1,11),(gu,12),(gr,12),(gl,11),(li,6),(ll,6),(469763868,5),(sq,6),(aa8,5),(mu,6),(pn,6),(ze,5),(40812306432,5),(xr,6),(wm,5),(xg,5),(gn,11),(s3,9),(zi,9),(xn,9),(gm,9),(mz,9),(gh,9),(wr,9),(wo,7),(we,7),(lp,7),(ag4,7),(oq,7),(ab2,7)]
lemma c9:(((((((((((V (Z 0x8987db79c661) mb s8 ee dt)&&(V (Z 0xd86d985c11e85f) nx mb ea ee))&&((V (Z 0x2c31c48db7dc161062) rm nx eb ea)&&(V (Z 0x2c11c58df) rm rm dy eb)))&&((V (Z 0x38620b3123973581dd) tv jo dt dv)&&(V (Z 0x4614700814c2cd04e) 2275 tv dz dt)))&&((V (Z 0x60d00f4916d30d50d7) mo np dw dv)&&(V (Z 0x8351569b) lf mo du dw)))&&(((((V (Z 0x423123541981da) yw lf dz du)&&(ek.all (fun a=>dz.contains a)))&&((V (Z 0x4d08f1111d3215297) 1430 np dy dv)&&(V (Z 0x2188) 1235 1430 dy dy)))&&((V (Z 0x1442ca) 2275 1235 dy dy)&&(V (Z 0x4334f1e12a2) 74898 wv dy ea)))&&((V (Z 0xc12473cd) 99864 74898 dy dy)&&(V (Z 0x2832cf150) 3640 99864 dw dy))))&&(((((V (Z 0x431c9) 3250 3640 dz dw)&&(ek.all (fun a=>dy.contains a)))&&((V (Z 0x10528b411) yi ot ek ek)&&(V (Z 0x4d045f5e2) vi wz a5 a5)))&&((V (Z 0x60d690751493516) vd vi a5 a5)&&(V (Z 0x5576dd) ai3 vd a5 a5)))&&((V (Z 0x31239435565b) ru ai3 a5 a5)&&(V (Z 0x48c60d00e4d26530545d875915a) mn ko ec ed))))&&(((((V (Z 0x5805c14851121135978988d979d) iy mn dt ec)&&(V (Z 0x60068474551631e3a2463) mx iy dt dt))&&((V (Z 0x3ce5546da) nm mx dt dt)&&(V (Z 0x6cc60f7512521952d7) ml nm dw dt)))&&((V (Z 0x28610c0cf15189885b8dd) jt ml dw dw)&&(V (Z 0x431c97e1) jd jt dz dw)))&&((V (Z 0x341404445) lr jd dz dz)&&(V (Z 0x5005814844c508648750a58b80c88d7907d169e71f622663) 25087967255 ud fp ek))))&&((((((((h9 25087967255 10 14 fp)&&(V (Z 0x180202) ld lf du du))&&((V (Z 0x2c62c81520145d815a) mt ld dt du)&&(V (Z 0x600745) jo mt dt dt)))&&((V (Z 0x5c655825d) re jo dv dt)&&(V (Z 0x20b517) tn re dv dv)))&&((V (Z 0x288594) ua tn dv dv)&&(V (Z 0x331b41c7a1) pu nx ea ea)))&&(((((V (Z 0x600704) md pu ea ea)&&(V (Z 0x4903584dc45e5e2) ae5 md ec ea))&&((V (Z 0x4cc1d1197) tr ae5 dy ec)&&(V (Z 0x6066c73cd792853) vm tr ed dy)))&&((V (Z 0x48c54f) ri vm ed ed)&&(V (Z 0x6d261585e) ri ri dv ed)))&&((V (Z 0x25219519825b85e) yj ri dv ed)&&(V (Z 0x5432446c548918a60b) vh 3640 dv dw))))&&(((((eh.all (fun a=>dv.contains a))&&(V (Z 0x10528b597) lj kn eh eh))&&((V (Z 0x88384471b) nx nx eb ea)&&(V (Z 0x38340469b821) nz nx dx eb)))&&((V (Z 0x8e110) 21810380820 nz eb dx)&&(V (Z xl) og ot ec dz)))&&((V (Z 0x58088110550680708b793597) ma og eb ec)&&(ej.all (fun a=>eb.contains a)))))&&(((((V (Z 0x5805424840d489885a79c6e0) jn jg eh ej)&&(eh.all (fun a=>dw.contains a)))&&((V (Z 0xc054648958a3d831b41c85e) 26850203225 wu el eh)&&(V (Z 0xc12473cd85f) kp ud fg ek)))&&((V (Z 0x54058348458648954a3d841b31c41e3213e2) ah3 wu ff eh)&&(V (Z 0x1442ca4505d675c) 698784361 ah3 fk ff)))&&((V (Z 0xc600b2520d73d831d) 37449 jo dy dv)&&(V (Z 0x5400c23c34d20543555d815a45b) 11182122 ai2 a5 a5)))))&&((((((((V (Z 0xc12476d9) ag6 sk dt dt)&&(V (Z aj3) af6 ag6 dw dt))&&((V (Z 0x1802c12031c548c5cd50f4d1395) nr 11448363 du dw)&&(V (Z 0x28b411597) xv nr du du)))&&((V (Z 0x3463073883ca2504d2556) aj2 xv du du)&&(V (Z 0xc684754810c88d58e28f1528d35d42d5) lp aj2 dv du)))&&((V (Z 0x348958a5cb1957a1) jv lp dy dv)&&(V (Z 0xc00c225219429685e860) nf ma eb eb)))&&(((((V (Z 0x3c03434045464c958a85e7e1) ji nf dx eb)&&(V (Z 0x88d58f853) ji ji ee dx))&&((V (Z 0x4d08f1101d3215296821) jk ji ee ee)&&(V (Z 0x34138230418a65f6a0622) kf jk dt ee)))&&((V (Z 0x24728848c54d58e6d971a) zm kf dt dt)&&(V (Z 0x2ca5d675c) mj zm dt dt)))&&((V (Z 0x24728848c54d58e) ua tv dt dt)&&(V (Z 0x2ca5d6) re ua dt dt))))&&(((((V (Z 0xc00c26d26145586da) mo lf dt du)&&(V (Z 0x19825b) xz mo dt dt))&&((V (Z 0x61490ca5d55d6) ms ua dt dt)&&(V (Z 0x61490ca5d55d675b75c) ol zm dt dt)))&&((V (Z 0x10528b59771d) zk rj dt dt)&&(V (Z 0x18348454a0581db4dc) tk zk eb dt)))&&((V (Z 0x5403c1244586407313) tm tk dw eb)&&(V (Z 0x18028324478c88f850595) nd tm ee dw))))&&(((((fm.all (fun a=>ee.contains a))&&(V (Z 0x1802c32455d5) kn kn ex eh))&&((V (Z 0x38034140430520620b81e823) ab8 pk ek ek)&&(V (Z 0x5c648754858a14c00d0ce1108de8df860) ub ab8 et ek)))&&((V (Z 0x38f51569b) ko ya a5 a5)&&(V (Z 0x48c5cd50e453759) mx ko a5 a5)))&&((V (Z 0x7cc88e8d14d259435841a8dd) pl mx a5 a5)&&(V (Z 0xd11015149379f) iy pl a5 a5)))))&&((((((((V (Z 0x4d0cf110) s6 ji a5 a5)&&(V (Z 0x83515821) ta s6 a5 a5))&&((V (Z 0x149379f) ma ta a5 a5)&&(V (Z 0xc2554860) lw ma a5 a5)))&&((V (Z 0x60c81495545d5) ms tn dv dv)&&(V (Z 0x1815d) mt jo dv dv)))&&((dv.all (fun a=>a==fv||et.contains a))&&([fv,ft,fy,gc].all (fun r=>(fv::[ft,fy,gc]).contains r))))&&(((((dv.all (fun a=>a==gc||ex.contains a))&&([ft,fy,gc].all (fun r=>(gc::[ft,fy]).contains r)))&&((dv.all (fun a=>a==ft||eh.contains a))&&([ft,fy].all (fun r=>(ft::[fy]).contains r))))&&((dv.all (fun a=>a==fy||fm.contains a))&&([fy].all (fun r=>(fy::[]).contains r))))&&((V (Z yh) gh gh dy dv)&&(V (Z 0x44c2d825b8de) 42949839360 vm dy ed))))&&(((((V (Z 0x18028324431e4213e2) 104025 nf dy eb)&&(V (Z 0x1442ca450) vq 104025 dy dy))&&((V (Z 0x5c04852c6) mt mt ec dt)&&(V (Z 0xc05465cb252) 10488360 mt ec ec)))&&((V (Z 0x2861c9112055016) 1235 ua ee dt)&&(V (Z 0xc11442472ca) 2665 1235 ec ee)))&&((V (Z 0x5c05434c54d2057) vj ms ec dt)&&(V (Z 0x5c0543485) ms ms ec dt))))&&(((((V (Z 0x1442ca) 2275 1235 ec ee)&&(V (Z 0xc05464c75cb252) nq og ec ec))&&((V (Z 0x6011834856c754b753) rj mr dv ec)&&(V (Z aj3) rv rj dy dv)))&&((V (Z 0x8351569b) ke ol dt dt)&&(V (Z 0x10559771d) rn ke dt dt)))&&((V (Z 0x3cd2532962d785f) lq pl a5 a5)&&(V (Z 0x10908a00b88f8107918213a2323) li lq a5 a5)))))=AC:=by decide +kernel
abbrev q9K:=G (F c9)
abbrev q1F:=E c9
abbrev q1G:=H c9
abbrev q1R:=G c9
abbrev q25:=F c9
abbrev q26:=O (H q9K)
abbrev q2c:=N (E q9K)
abbrev q2n:=F q1G
abbrev q2N:=F q1F
abbrev q2O:=G q1F
abbrev q2P:=H q25
abbrev q3a:=E q1G
abbrev q3z:=E q1F
abbrev q3A:=H q1F
abbrev q3B:=E q25
abbrev q3C:=F q25
abbrev q3D:=E q1R
abbrev q3E:=F q1R
abbrev q3F:=G q1R
abbrev q3G:=H q1R
abbrev q3H:=G q1G
abbrev q3I:=H q1G
abbrev q4v:=O (E q2N)
abbrev q4w:=O (E q2O)
abbrev q4x:=O (E q2P)
abbrev q5l:=O (G q2n)
lemma c7:(((((((((((V (Z 0x8068c60e71081e) 22900899861 li a5 a5)&&(V (Z 0x80692614) lf lf dt du))&&((V (Z 0x8069261439831a) wc lf dt du)&&(V (Z 0x88678911201559811b) tc vh eb dv)))&&((eu.all (fun a=>dt.contains a))&&(eu.all (fun a=>eb.contains a))))&&((V (Z 0x80c38d08e69179281301461789841911a71d) pt mm eb du)&&(V (Z 0x54658b2522970d811d) xu jo dw dt)))&&(((((V (Z 0x348448958a095516) 5505045 xu eb dw)&&(V (Z 0x610778c88d792413) pu tr eb dy))&&((V (Z 0x610748c58d413) 4526097 tr eb dy)&&(V (Z 0x8038168508630760b11e41f723) 352407573 s2 a5 a5)))&&((eb.all (fun a=>a==fu||ej.contains a))&&([fv,fu].all (fun r=>(fu::[fv]).contains r))))&&((eb.all (fun a=>a==fv||eu.contains a))&&([fv].all (fun r=>(fv::[]).contains r)))))&&(((((V (Z 0x18028224478c88e85059455671a6dc8603e2) 27269633600 il dy eb)&&(V (Z vb) um il dy eb))&&((dy.all (fun a=>a==gc||fk.contains a))&&([fv,ft,fy,gc].all (fun r=>(gc::[fv,ft,fy]).contains r))))&&((dy.all (fun a=>a==fy||ff.contains a))&&([fv,ft,fy].all (fun r=>(fy::[fv,ft]).contains r))))&&((dy.all (fun a=>a==ft||fg.contains a))&&([fv,ft].all (fun r=>(ft::[fv]).contains r)))))&&(((((dy.all (fun a=>a==fv||el.contains a))&&(h9 jb 12 14 ff))&&((ff.all (fun a=>dy.contains a))&&(V (Z 0x4d0cf1101df2612a2) xr ji eb dx)))&&((V (Z 0x4c758a5cb) 13107250 3250 dz dz)&&(V (Z 0x64c60d7514d2) sj ae5 ec ec)))&&((V (Z 0x51769d) nn sj du ec)&&(V (Z 0x2521d31945581d925a) ae6 nn dt du))))&&((((((((el.all (fun a=>dy.contains a))&&(el.all (fun a=>dt.contains a)))&&((V (Z 0x3c630740940c3cd28f852793895) nv mu ew el)&&(V (Z 0x2c61c914c04f1108de7e1) jd nv ez ew)))&&((V (Z 0x4c758a5cb) kq jd ez ez)&&(V (Z 0x4d0cf1505d61df2612e2) nq ji eb dx)))&&((ez.all (fun a=>eb.contains a))&&(ez.all (fun a=>dz.contains a))))&&(((((V (Z 0x8815834057c74c988a34b81351509639779f4a1022323) pr kh fl ez)&&(h9 pr 10 14 fl))&&((V (Z 0x38f515821) jw ji a5 a5)&&(V (Z 0x4c75084891957a1) yl xf a5 a5)))&&((V (Z 0x5c64875888d279389445e31f420) wk yl a5 a5)&&(V (Z 0x64c7106914d25177de823) 23997186048 wk a5 a5)))&&((V (Z 0x606647) yr tr ed dy)&&(V (Z 0x34f65b49e4e15a2) py ku fc ei))))&&(((((V (Z xh) jq iy dt dt)&&(V (Z 0x5576dd863) pp jq dt dt))&&((V (Z 0x71289579b) pp pp ed dt)&&(V (Z 0x51569b821) jx pp ed ed)))&&((V (Z 0x34f65b7e1) ut ku fc ei)&&(fc.all (fun a=>ed.contains a))))&&((V (Z 0x48c58f4d071b65c49e4e1362) py ku fb ei)&&(V (Z 0x78c88f81071b69c8213a2) rr ku fb ei))))&&(((((V (Z 0x59471a) tq nn ee du)&&(fb.all (fun a=>ee.contains a)))&&((fb.all (fun a=>ed.contains a))&&(V (Z 0x692653614) nn nn dt du)))&&((V (Z 0x60070528b597) sp mt dt dt)&&(V (Z 0x3587d94da7dc31e31f4a0362) 3272355840 ab6 ed ee)))&&((V (Z 0x60670768948c58d50f413395) my mu er el)&&(V (Z 0x60170468548758a50b79f823) jx jd er ez)))))&&((((((((V (Z 0x60664768938f515) ko mu er el)&&(V (Z 0x38668920a31261539635865b1dc41e1e1222) ah7 ul er eh))&&((V (Z 0x312453394759) zf nn du du)&&(V (Z 0x68c60e71141d) tp zf dt du)))&&((V (Z 0x40c89879c) md md ed ea)&&(er.all (fun a=>dt.contains a))))&&((er.all (fun a=>ed.contains a))&&(V (Z 0x41171d) tp zf du du)))&&(((((V (Z 0x38f69b821) rr ku eo ei)&&(V (Z 0x6014843050c66c754a3cb49e71f5a2423) vf pk ei ek))&&((V (Z 0x1802031c448c50f4d039535669b65c) ai4 vf eo ei)&&(V (Z 0x48c5cd54e4533d47596da) nm ko ed ed)))&&((V (Z 0x38f41151559769b71d) my nm ed ed)&&(V (Z 0x34640938b7cc88f8114d259551765e7216a3) lh aa2 eo es)))&&((eo.all (fun a=>du.contains a))&&(eo.all (fun a=>ed.contains a)))))&&(((((V (Z 0x601485753) mn mn dv ec)&&(V (Z 0xc11057928538976d971d) s7 mn ea dv))&&((V (Z 0xc03d831b41c85e) ab4 s7 ea ea)&&(V (Z 0x6cc7103d885e) 26172555264 md ea ea)))&&((V (Z 0x8338f69b821) pt lv ea ea)&&(V (Z ai9) ly pt ed ea)))&&((V (Z 0x38f69b821) tu vm ed ed)&&(V (Z 0x51569b821) 5453905920 ri ed ed))))&&(((((V (Z 0x28628b71261789879d) od jo ed dv)&&(V (Z 0x20a69c31e3a2) pe od ed ed))&&((V (Z 0x49e5a2) sp od ed ed)&&(V (Z 0x20a51669c) ld sp ed ed)))&&((V (Z 0x7927d3) 3271569408 yr ed ed)&&(V (Z 0x71259489771a79d) ac5 vd a5 a5)))&&((V (Z 0x600704685517823) jx iy dt dt)&&(V (Z 0x1121530148988d979a) ue nn dt du)))))&&((((((((V (Z 0x600704685823) ac0 ue dt dt)&&(V (Z 0x41159771d) my mx dt dt))&&((V (Z 0x69239731d) 85217280 vd a5 a5)&&(V (Z 0x70c58e69265e4e0362) 391999488 ly ed dt)))&&((V (Z 0x48c5cd54f453759) nm ya a5 a5)&&(V (Z 0x64c60f7111d219529735865b41d) xy nm a5 a5)))&&((V (Z 0x4d00f1101d31952967a1) jz ji a5 a5)&&(V (Z 0x8020681e) jk jz a5 a5)))&&(((((V (Z 0x341382404) kk jk a5 a5)&&(V (Z 0x41239435789881a7dd) wx vd a5 a5))&&((V (Z af7) pn jk a5 a5)&&(V (Z 0x50254348418a6a06e1622) ll pn a5 a5)))&&((V (Z 0x1c931239435565b) kf ll a5 a5)&&(V (Z 0xcf110151) jt lq a5 a5)))&&((V (Z 0x431c97e1) jd jt a5 a5)&&(V (Z 0x341404445) lr jd a5 a5))))&&(((((V (Z 0x18b3117a3) jr lr a5 a5)&&(V (Z ae0) ww lh a5 a5))&&((V (Z 0x3cd2532142966d985f) wo lh a5 a5)&&(V (Z 0x1c918a34f31081a7db79c661622) sc wo a5 a5)))&&((V (Z 0x18060148520668750b69e65f4e3) yc s2 a5 a5)&&(V (Z 0x2887927d389471a) 20719862976 yc a5 a5)))&&((ed.all (fun a=>a==fu||eo.contains a))&&([fv,fr,fu,fy].all (fun r=>(fu::[fv,fr,fy]).contains r)))))&&(((((ed.all (fun a=>a==fv||er.contains a))&&([fv,fr,fy].all (fun r=>(fv::[fr,fy]).contains r)))&&((ed.all (fun a=>a==fy||fb.contains a))&&([fr,fy].all (fun r=>(fy::[fr]).contains r))))&&((ed.all (fun a=>a==fr||fc.contains a))&&([fr].all (fun r=>(fr::[]).contains r))))&&((h9 gp 11 14 fb)&&(V (Z 0x18028324478c88f85071b) rp lv dx ea)))))=AC:=by decide +kernel
abbrev q9R:=E c7
abbrev q9T:=F c7
abbrev q1H:=G c7
abbrev q1J:=H c7
abbrev q21:=G (E q9R)
abbrev q2h:=E q9T
abbrev q2o:=O (G (H q1J))
abbrev q2K:=H q9R
abbrev q2L:=H q9T
abbrev q2M:=E q1H
abbrev q2Q:=G q9T
abbrev q32:=F q9R
abbrev q33:=F q1H
abbrev q3c:=G q9R
abbrev q3J:=F q9T
abbrev q3K:=G q1H
abbrev q3L:=H q1H
abbrev q3M:=E q1J
abbrev q3N:=F q1J
abbrev q3O:=G q1J
abbrev q4z:=N q21
abbrev q4A:=E q2h
abbrev q4B:=H q1J
abbrev q4C:=O (G q2Q)
abbrev q4D:=O (E q2L)
abbrev q4W:=N (F q2K)
abbrev q5f:=E q9R
abbrev q5m:=O (H q32)
abbrev q5n:=N (H q2h)
abbrev q5p:=O (G q2M)
abbrev q5q:=N (H q2M)
lemma b3:(((((((((((V (Z 0x1c934f65b49e4e15a2) ah9 rp dx dx)&&(V (Z 0x7927d3896) wy ah9 dx dx))&&((V (Z 0x2ca45075c49e4df5e2) sh wy dx dx)&&(V (Z 0x3463074d2) tr tr dx dy)))&&((V (Z 0x34140430518b7a3) jr jd dz dz)&&(V (Z 0x2ca45049e4df5e2) lm jr dz dz)))&&((V (Z 0x3414044454c758a5cb) vi 3250 dz dz)&&(V (Z 0x3414044454c758a5cb) pl jd dz dz)))&&(((((V (Z ad9) rg jr dz dz)&&(V (Z 0x88640758b7cc4d18d2) sw sw dx dz))&&((V (Z 0x3411c44c540758b31f1a24a3) rg jd dx dz)&&(V (Z 0x3411c47c540788b45f) lr jd dx dz)))&&((V (Z 0x2c61c94523555d84db) 9054336 vh dx dv)&&(V (Z 0x18e4912d43581da4dd) lm mx dx dt)))&&((V (Z 0x2861c94123555984db) 4793472 vh dx dv)&&(V (Z 0x3431c47c540988b) 19327427712 3640 dx dw))))&&(((((V (Z 0x341445) ab3 rm dx eb)&&(V (Z 0x34644744c2cd652753) zg tr dx dy))&&((V (Z 0x44c7526535d8) sn yr dv ed)&&(V (Z 0x5cd4d1759) sn sn dx dv)))&&((V (Z 0x1802c31c475b65c31e461362) os s7 dx ea)&&(V (Z 0x44c7526536178de) pm pm dt ec)))&&((V (Z 0x60d7914127138977dd) 55616679936 pm dx dt)&&(V (Z 0x60170474549379f) jq kq er ez))))&&(((((V (Z 0x78c88f8d159571b) jq nm ed ed)&&(V (Z 0x34f45065b75c49e4e15e2) ve ku fc ei))&&((fc.all (fun a=>dz.contains a))&&(V (Z 0x64c60d7107514d27de) im im fi fc)))&&((V (Z 0x70c60f65059849b4dc65e4e1362) py ku et ei)&&(V (Z 0x70c60f65089879b7dc65e7e1362) ut ku em ei)))&&((V (Z xh) wj ue dt dt)&&(V (Z 0x5861090155d815b) af3 vh dt dv))))&&((((((((V (Z xh) vc af3 dt dt)&&(V (Z 0x65b7e1) mb s8 dt dt))&&((V (Z 0x752653617) sj sj dt ec)&&(V (Z 0x65b49e4e15a2) tq s8 dt dt)))&&((dt.all (fun a=>a==fw||em.contains a))&&([gg,fx,fq,fw].all (fun r=>(fw::[gg,fx,fq]).contains r))))&&((dt.all (fun a=>a==fx||et.contains a))&&([gg,fx,fq].all (fun r=>(fx::[gg,fq]).contains r))))&&(((((dt.all (fun a=>a==gg||fi.contains a))&&([gg,fq].all (fun r=>(gg::[fq]).contains r)))&&((dt.all (fun a=>a==fq||er.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((V (Z 0x60d4907917138977dd) im im dx dt)&&(h9 sv 11 14 (B 3067))))&&(((B 3067).all (fun a=>dx.contains a))&&(V (Z 0x614904a48c5cf4d049e461362) sq nv ex ew))))&&(((((V (Z 0x58050248489881a79c) jg jg eg ej)&&(V (Z 0x3c05422444525d42d63584da1dc31e4601a2) oi jg ex eg))&&((V (Z rx) ou gz fm ex)&&(h9 ou 10 14 fm)))&&((V (Z 0x1802811c431e41f362) yi jz a5 a5)&&(V (Z 0x4234e7e0) 20401172499 li a5 a5)))&&((V (Z 0xc12473cd85f) uq jy a5 a5)&&(V (Z 0x58054348428640c71e6e1622) so uq a5 a5))))&&(((((V (Z xj) se so a5 a5)&&(V (Z 0x24748c54d50e6d9) ll kf dt dt))&&((V (Z ai8) oj ot dw dz)&&(V (Z 0x60648960b6cc54f491692515217) ll oj dv dw)))&&((V (Z 0x2c85d475a) mj ll dv dv)&&(V (Z 0x38668920b3126153973d869d) 218157888 mj dt dv)))&&((V (Z 0x10528b792897) xb mt dt dt)&&(V (Z af8) oq jv dt dt)))))&&((((((((V (Z 0x2861c928b40c34f41111209405501789881a7db79d) ii ix ee dt)&&(V (Z 0x6cc60e7102521942963d86da85e860) rp ly dw dt))&&((V (Z 0x1c92ca34f45065b75c49e4e15e2) sh rp dz dw)&&(V (Z 0x38668750b60d491753) kg kg ed dz)))&&((V (Z tj) gy gy ed dz)&&(V (Z ai8) oj ot fg ek)))&&((V (Z 0x2c62ca44c45075e6e1622) ml nv ew ew)&&(V (Z 0x2c05c24442525543d619825a31c1de4e0362) oi jg eh eg)))&&(((((ei.all (fun a=>ed.contains a))&&(V (Z 0x1981d925b) mu ya a5 a5))&&((V (Z 0x3ce6da) ag5 zf dw du)&&(V (Z 0x3ce5546da) xp mm dw du)))&&((V (Z 0x3c34442ca5d6) yz xu dw dw)&&(V (Z 0x5541981d925a) ae6 nn dw du)))&&((dw.all (fun a=>a==fq||ei.contains a))&&([4032,gg,fx,fq].all (fun r=>(fq::[4032,gg,fx]).contains r)))))&&(((((dw.all (fun a=>a==fx||eh.contains a))&&([4032,gg,fx].all (fun r=>(fx::[4032,gg]).contains r)))&&((dw.all (fun a=>a==gg||ew.contains a))&&([4032,gg].all (fun r=>(gg::[4032]).contains r))))&&((dw.all (fun a=>a==4032||fg.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&((V (Z tj) gy gy dy dw)&&(V (Z 0x34138230418a) tv 1430 dy dy))))&&(((((V (Z 0x5805024c441239435689881a7dc) jw rn eg ej)&&(V (Z 0x4d08e1101d3214296) jk jw ef eg))&&((V (Z ae0) kk jw ef eg)&&(V (Z 0x206692614) ld ld dt du)))&&((V (Z 0x58050248528628b11259789881a79d) lz sg ee dt)&&(V (Z 0x5802825064de1e0062) aj1 lz eb ee)))&&((V (Z 0x1802812021c4312413394356) 95703 aj1 dy eb)&&(V (Z 0x88080478528620a20b81209689741e3a2323) rs jv dy dy)))))&&((((((((ef.all (fun a=>dy.contains a))&&(ff.all (fun a=>ee.contains a)))&&((V (Z 0x400421d219429635831a41c7de7e0) jy jg el eg)&&([fv,fr,fu,fy].all (fun r=>(fv::[fr,fu,fy]).contains r))))&&((dy.all (fun a=>a==fr||ek.contains a))&&([fr,fu,fy].all (fun r=>(fr::[fu,fy]).contains r))))&&(([fu,fy].all (fun r=>(fy::[fu]).contains r))&&(dy.all (fun a=>a==fu||ef.contains a))))&&((((([fu].all (fun r=>(fu::[]).contains r))&&(V (Z vl) ix ii dy dy))&&((V (Z 0x3463074492cf4d25d5) lm mu a5 a5)&&(V (Z 0x4314434f45065b75c49e4e15e2) si lv dv ea)))&&((V (Z 0x5403c16c54cc65161759841971d) ah2 si dt dv)&&(V (Z 0x38f4505155d669b75c) mm ah2 dt dt)))&&((V (Z 0x38668750b60d49141271329459771d) ah5 kg dx dt)&&(V (Z xj) kg ah5 dx dx))))&&(((((V (Z 0x3463073cb2514d2557) mu lm dt dz)&&(V (Z 0x3ce5546da) xp mm dt dt))&&((V (Z 0x18a3106e1622763) ml lq a5 a5)&&(V (Z 0x1c934f65b) os ml a5 a5)))&&((V (Z tj) gy gy dx dt)&&(V (Z 0x1cc18d20e4d2) 1835456 vp eg eg)))&&((V (Z 0x5815024c440738834a) sr 1430 dx dy)&&(V (Z 0x4505d6) ty sr dx dx))))&&(((((V (Z 0x5cd50e4d1) ty ty dv dx)&&(eg.all (fun a=>du.contains a)))&&((eg.all (fun a=>dv.contains a))&&(V (Z 0x1df2612a2) xr s6 a5 a5)))&&((V (Z ae1) nq xr a5 a5)&&(V (Z 0x3413823c3445) yx af5 a5 a5)))&&((V (Z 0xcf110151) lp we a5 a5)&&(V (Z 0x348958a5cb1957a1) jv lp a5 a5)))))=AC:=by decide +kernel
abbrev q9H:=H b3
abbrev q9L:=N (E (E q9H))
abbrev q9O:=G b3
abbrev q9Q:=F b3
abbrev q9V:=N (F (H q9H))
abbrev q1I:=O (E (H q9H))
abbrev q1S:=E b3
abbrev q1V:=F (F q9Q)
abbrev q1W:=N (E (F q9O))
abbrev q22:=G q9O
abbrev q2i:=E q9Q
abbrev q2l:=E q9H
abbrev q2p:=O (G q22)
abbrev q2R:=F q9H
abbrev q3e:=F q9Q
abbrev q3f:=N (G q2i)
abbrev q3P:=E q1S
abbrev q3Q:=F q1S
abbrev q3R:=G q1S
abbrev q3S:=H q1S
abbrev q3T:=O q1V
abbrev q3U:=G q9Q
abbrev q3V:=H q9Q
abbrev q3W:=E q9O
abbrev q3X:=F q9O
abbrev q3Y:=H q9O
abbrev q3Z:=G q9H
abbrev q4E:=N (H q2i)
abbrev q4F:=N (E q2R)
abbrev q4G:=O (E q2l)
abbrev q5g:=H q9H
abbrev q5r:=N (E q3e)
abbrev q5t:=N (G q22)
abbrev q5u:=N (F q22)
abbrev q5v:=N (E q22)
abbrev q5w:=O (F q2l)
lemma b4:(((((((((((V (Z 0x60070468520b517823) ur jv a5 a5)&&(V (Z 0x28611209401689881a79c) ab9 ur a5 a5))&&((V (Z 0x8020639831a41c81e) rs ab9 a5 a5)&&(V (Z 0x8475480cb88d58e28f111813097) wp yx a5 a5)))&&((V (Z 0x3823433041c918a3940550166a0661622) zn wp a5 a5)&&(V (Z 0x20038130729841911a) 95703 zn a5 a5)))&&((V (Z vl) ix ii a5 a5)&&(du.all (fun a=>a==fx||eg.contains a))))&&((((([4032,gg,fx,fq,ft].all (fun r=>(fx::[4032,gg,fq,ft]).contains r))&&(V (Z 0x2c85d475a) mj ll a5 a5))&&((V (Z 0x5464895cb3d831b45d) oj mj a5 a5)&&(V (Z ad9) 5059795 jy a5 a5)))&&((V (Z 0x5403c12445864074cc) yp 5059795 a5 a5)&&(V (Z 0x2ca4505d6) oi yp a5 a5)))&&((V (Z 0x60d18f4917532d5) jo np ec dv)&&(V (Z 0x600684645312396357) ru af3 dt dt))))&&(((((V (Z 0x44c3ce2d81d925a) 174720 ru ec dt)&&(V (Z 0x1df2612a2) yq ji ee ee))&&((V (Z xj) zd xx ec ee)&&(V (Z 0xc0543845112595897) rq ms eb dt)))&&((V (Z 0x5432445152164a11a2) tn rq dw eb)&&(V (Z 0x3463c84494d25545d5) np tn ec dw)))&&((V (Z tj) gy gy dv ec)&&(V (Z 0x88d58e8535543d679949a31c860) wt lh a5 a5))))&&(((((V (Z 0x4cc54d50f4901d225321519665e6df6a1622) ai1 wt a5 a5)&&(V (Z 0x805064c75cb69e65f763) ze s2 a5 a5))&&((V (Z 0x341382445) 647651328 ze a5 a5)&&(V (Z 0x3866874527532d4358) ag9 yc a5 a5)))&&((V (Z 0x65f6a06e1) 238551936 xf a5 a5)&&(V (Z ad9) xw jz a5 a5)))&&((V (Z 0x2c85d48e0) ab0 yl a5 a5)&&(V (Z 0x404d27de) kq iy a5 a5))))&&((((((((V (Z 0x1442ca49e4df5e2) og jz a5 a5)&&(V (Z 0x2c62c814c04d00e5d84d949a8de8e0) uj sc a5 a5))&&((V (Z 0xd790491113896897) tc vi a5 a5)&&(V (Z 0x4d1d04d11532d6) 8915106 vi a5 a5)))&&((V (Z 0xc05464c758a5cb25285e) kh mz a5 a5)&&(V (Z 0x6011833044856c73ca54b69321539651765f6e13626a3) 255652800 kh a5 a5)))&&((a5.all (fun a=>a==fv||dt.contains a))&&([4032,gg,fx,fq,fv,fr,fu,ft,gc].all (fun r=>(fv::[4032,gg,fx,fq,fr,fu,ft,gc]).contains r))))&&(((((a5.all (fun a=>a==fx||dv.contains a))&&([4032,gg,fx,fq,fr,fu,ft,gc].all (fun r=>(fx::[4032,gg,fq,fr,fu,ft,gc]).contains r)))&&((a5.all (fun a=>a==gc||ec.contains a))&&([4032,gg,fq,fr,fu,ft,gc].all (fun r=>(gc::[4032,gg,fq,fr,fu,ft]).contains r))))&&((a5.all (fun a=>a==fr||dz.contains a))&&([4032,gg,fq,fr,fu,ft].all (fun r=>(fr::[4032,gg,fq,fu,ft]).contains r))))&&((a5.all (fun a=>a==fu||du.contains a))&&([4032,gg,fq,fu,ft].all (fun r=>(fu::[4032,gg,fq,ft]).contains r)))))&&(((((a5.all (fun a=>a==ft||dw.contains a))&&([4032,gg,fq,ft].all (fun r=>(ft::[4032,gg,fq]).contains r)))&&((a5.all (fun a=>a==gg||dx.contains a))&&([4032,gg,fq].all (fun r=>(gg::[4032,fq]).contains r))))&&((a5.all (fun a=>a==4032||dy.contains a))&&([4032,fq].all (fun r=>(4032::[fq]).contains r))))&&((a5.all (fun a=>a==fq||ed.contains a))&&(V (Z 0x28b41159771d) ah1 ib a5 a5))))&&(((((V (Z 0x40c3ce1120d401689885a79c6e0) lv ly ee dt)&&(V (Z 0x21887a0) jz jk ee ee))&&((V (Z ad9) xw jz ee ee)&&(V (Z 0x4c750858a) ta jk ee ee)))&&((V (Z 0xc05464c750858a25285e) lu lx ee ee)&&(V (Z 0x48508650b) ae4 mt eb dt)))&&((V (Z 0x4d08e151) rf ty eb dx)&&(V (Z 0x1d32142d7) 2470 rf eb eb)))))&&((((((((V (Z 0x881582283847548813) lu lu eb ee)&&(V (Z 0x34c750848958a1957a1) lx lu eb eb))&&((V (Z ae1) 10226151 aj1 eb eb)&&(V (Z 0x5c15024c5) rf rf dv eb)))&&((V (Z 0x60881495d575b) ke ll dv dv)&&(V (Z 0x5805c15024c54124533943578988d981a7dd) wf sf en eg)))&&((V (Z 0x4d08e1101511d32142962d7) zy wf ej en)&&(V (Z 0x4c750858a5cb) ss zy ej ej)))&&(((((V (Z 0x149379f) wh ss ej ej)&&(h9 iq 11 14 ej))&&((dt.all (fun a=>a==63||eu.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&((V (Z 0x2c01821c474c60e6501522d40565d815a4dc45e760362) ki il ec dt)&&(V (Z 0x3101d321419665f6a0622) kf jw ef eg)))&&((V (Z 0x28641239489881a) kx ld du du)&&(V (Z 0x38a2ce4501e0362) yn kx dy du))))&&(((((V (Z 0x38668750b60d491753) oq nr dy du)&&(ef.all (fun a=>du.contains a)))&&((V (Z ae8) oo kg ej ef)&&(V (Z 0x60881495d5) ae4 tn dv dv)))&&((V (Z 0x1802c12021c548c5cd50e4d1) nr ti en eg)&&(V (Z 0x312394) pe ld du du)))&&((V (Z 0x8338f515) yo af6 du dw)&&(V (Z 0x105411597) 5591061 yo du du))))&&(((((V (Z 0x1802021c448c50e4d0356) ae7 5591061 du du)&&(V (Z 0x312394) wc lf du du))&&(([63,4032,gg,fx,fq,gc].all (fun r=>(fx::[63,4032,gg,fq,gc]).contains r))&&(du.all (fun a=>a==fq||eo.contains a))))&&(([63,4032,gg,fq,gc].all (fun r=>(fq::[63,4032,gg,gc]).contains r))&&(du.all (fun a=>a==gg||en.contains a))))&&(([63,4032,gg,gc].all (fun r=>(gg::[63,4032,gc]).contains r))&&(du.all (fun a=>a==4032||ef.contains a))))))&&(((((((([63,4032,gc].all (fun r=>(4032::[63,gc]).contains r))&&(du.all (fun a=>a==63||ej.contains a)))&&(([63,gc].all (fun r=>(63::[gc]).contains r))&&(V (Z aj0) ki ki dz ec)))&&((V (Z ae8) oo kg dt dt)&&(V (Z ai9) il il dv eb)))&&((V (Z 0x4004214464c60e7501d21942d635865a45c4de1e05e2) ki il dy dv)&&(V (Z aj0) ki ki eb dy)))&&(((((V (Z 0x1802c120214748c5cd50e759) sg zn a5 a5)&&(V (Z af8) oq jv a5 a5))&&((V (Z 0x1442ca45049e4df5e2) xm jy a5 a5)&&(V (Z 0x60881495d575b) ke ll a5 a5)))&&((V (Z 0x608804b48c50e4d135765d) 119304199 oq a5 a5)&&(V (Z 0x5c04c448505645e362323) sq iy a5 a5)))&&((V (Z 0x6147088312453394759) ah0 yc a5 a5)&&([63,4032,gg,fx,fq,fv,fr,fu,gc].all (fun r=>(fx::[63,4032,gg,fq,fv,fr,fu,gc]).contains r)))))&&((((([63,4032,gg,fq,fv,fr,fu,gc].all (fun r=>(gg::[63,4032,fq,fv,fr,fu,gc]).contains r))&&([63,4032,fq,fv,fr,fu,gc].all (fun r=>(4032::[63,fq,fv,fr,fu,gc]).contains r)))&&((a5.all (fun a=>a==63||eb.contains a))&&([63,fq,fv,fr,fu,gc].all (fun r=>(63::[fq,fv,fr,fu,gc]).contains r))))&&(([fq,fv,fr,fu,gc].all (fun r=>(fq::[fv,fr,fu,gc]).contains r))&&([fv,fr,fu,gc].all (fun r=>(fv::[fr,fu,gc]).contains r))))&&(([fr,fu,gc].all (fun r=>(fr::[fu,gc]).contains r))&&([fu,gc].all (fun r=>(fu::[gc]).contains r)))))&&((((([gc].all (fun r=>(gc::[]).contains r))&&(V (Z 0x60ca5566dc) mo sp ed ed))&&((V (Z 0x8351569b821) jg jn eo ei)&&(V (Z 0x60678760848900b70c88d28e58f111692813614615097) ny af4 ef eg)))&&((V (Z 0x58050348409589881b79c6a1) jg jn ep ei)&&(V (Z 0x61090ca78c88f85059571b) jn so a5 a5)))&&((V (Z 0x8351569b821) jg jn a5 a5)&&(V (Z 0x350848958a1957a1) lz wp a5 a5)))))=AC:=by decide +kernel
abbrev q9I:=F b4
abbrev q9J:=G b4
abbrev q1A:=H b4
abbrev q1C:=E b4
abbrev q1T:=G q9I
abbrev q1X:=O (H (E q1C))
abbrev q1Y:=O (E (G q9J))
abbrev q1Z:=H q9J
abbrev q24:=F q9I
abbrev q29:=F (F q9J)
abbrev q2e:=O (E (E q1A))
abbrev q2q:=N (H (E q9I))
abbrev q2s:=O (H q1Z)
abbrev q2S:=G q1A
abbrev q3i:=N (G q1T)
abbrev q3j:=N (G q24)
abbrev q3k:=N (E q24)
abbrev q3l:=O (G q1Z)
abbrev q3m:=O (F q1Z)
abbrev q40:=F q1C
abbrev q41:=G q1C
abbrev q42:=H q1C
abbrev q43:=H q9I
abbrev q44:=E q9J
abbrev q45:=F q1A
abbrev q46:=H q1A
abbrev q4H:=E q1C
abbrev q4I:=E q9I
abbrev q4J:=O (G q1T)
abbrev q4K:=N (F q1T)
abbrev q4L:=N (E q1T)
abbrev q4M:=N (H q24)
abbrev q4N:=G q9J
abbrev q4O:=E q1A
abbrev q4P:=N (F q2S)
abbrev q5h:=F q9J
abbrev q5x:=N (H q1T)
abbrev q5y:=N (F q24)
abbrev q5z:=N q29
abbrev q5A:=O q29
lemma d5:(((((((((((V (Z 0x10528b59771d) 357827925 sg a5 a5)&&(V (Z 0x50858a08e110) ob kx du du))&&((V (Z 0x58088140550680738b4d27d33577de323) ab7 uj a5 a5)&&(V (Z 0x58d50e4d0) sr sr dv dx)))&&((V (Z 0x34630740928f4d2595) rg mu a5 a5)&&(V (Z uz) lg jf du dv)))&&((V (Z 0xc12476d985f) 31625054045 lg du du)&&(V (Z 0x58054150248428624789885981a79c6df) 31632656192 lg du du)))&&(((((V (Z af7) nf jz a5 a5)&&(V (Z 0x10528b597) lj kn a5 a5))&&((V (Z 0x58054248540c3ce41189885a79d) uo ah0 a5 a5)&&(V (Z 0x64c04f1d069209521671e1212a2) ah8 uo a5 a5)))&&((V (Z 0x18120224448750854a79981a85c) xg ah8 a5 a5)&&(V (Z 0x58050254348428671e6a06e1622) zi s3 a5 a5)))&&(([63,4032,fx,fq,fw].all (fun r=>(63::[4032,fx,fq,fw]).contains r))&&([4032,fx,fq,fw].all (fun r=>(fx::[4032,fq,fw]).contains r)))))&&(((((du.all (fun a=>a==fw||ep.contains a))&&([4032,fq,fw].all (fun r=>(fw::[4032,fq]).contains r)))&&((V (Z 0x50858a) oa kx du du)&&(V (Z 0x58050348440c38f09589881b79c) ac1 vf ep ei)))&&((V (Z 0x28b411597) xv nr en en)&&(V (Z 0x8815834057c74c988a34b8533d779f4a1022323) wr kh a5 a5)))&&((V (Z 0x8338f515821) pr wr a5 a5)&&(V (Z 0x28b411597) 7989120 yx a5 a5))))&&((((([4032,fx].all (fun r=>(fx::[4032]).contains r))&&(V (Z 0x4c750848958a04d08e00f1101957a1) lx kt du du))&&(([63,4032,gg,fx,fw].all (fun r=>(4032::[63,gg,fx,fw]).contains r))&&([63,gg,fx,fw].all (fun r=>(gg::[63,fx,fw]).contains r))))&&(([63,fx,fw].all (fun r=>(fw::[63,fx]).contains r))&&([63,fx].all (fun r=>(fx::[63]).contains r))))&&((V (Z xk) s4 ix dy dy)&&(V (Z 0xc1247) 1820 1430 dy dy))))&&((((((((V (Z 0x48c5cd50e453) 9850880 vp en eg)&&(V (Z 0x1cc20e2514d2557) 3670912 9850880 ef en))&&((V (Z af7) pn jk ef ef)&&(V (Z 0x3413823c3404445) tz zo ef ef)))&&((V (Z 0x50668908a6150165d875b15c4de661062) sf ul er eh)&&(V (Z 0x14c04d00e7526536145d875a) mn ko a5 a5)))&&((V (Z 0x800815064875cb68c60d751) ke ot et ek)&&(V (Z 0x4d00e1501d31942d61df4a05e2) og jw el eg)))&&(((((dt.all (fun a=>a==4032||el.contains a))&&([63,4032,fx,fq].all (fun r=>(4032::[63,fx,fq]).contains r)))&&(([63,fx,fq].all (fun r=>(fx::[63,fq]).contains r))&&([63,fq].all (fun r=>(63::[fq]).contains r))))&&((V (Z 0x18060118230520668738b69265361435729871911a41d) ah6 js dy dt)&&(V (Z 0x1442ca45075c) 654473703 ah6 dy dy)))&&((V (Z 0x58050348440c38f09589881b79c6a1) il ro ep ei)&&(h9 il 10 14 ep))))&&(((((V (Z 0x8338f51569b821) il ro eo ei)&&(h9 il 10 14 eo))&&((V (Z 0x78c81069c3a2) tu md dx ea)&&(V (Z 0x4501d32142d6) yn sr dx dx)))&&((V (Z ae0) 91520 sr dx dx)&&(V (Z 0x1812021c430738834a) tv 1430 dx dy)))&&((V (Z 0x38668760d) kf kf dx dt)&&(V (Z 0x38f515821) jw ji dx dx))))&&(((((V (Z ae0) kk jw dx dx)&&(V (Z 0x600704) od xb dt dt))&&((V (Z 0x5d655775c6dd) 698613760 vc dt dt)&&(V (Z 0x6c774960a54d5cf4907532d51968598db79c) 44722031168 xx dt ee)))&&((V (Z xh) L8 jv dt dt)&&(V (Z 0x2861c920b1120550160978987db79c81d6616a3) lg pg ee dt)))&&((V (Z 0x28088158240420680750838a51879949a31c81e4e0362) jf lg dx ee)&&(V (Z 0x8864098123958de461) su yj du dv)))))&&((((((((en.all (fun a=>du.contains a))&&(en.all (fun a=>dx.contains a)))&&((dx.all (fun a=>a==fu||en.contains a))&&(V (Z 0x78c60d18e812693214) 5452595520 vp ef eg)))&&((V (Z uz) lg jf ef eg)&&(V (Z 0x3117a3) ac2 su du du)))&&((V (Z 0x8e110) tb kx du du)&&(V (Z 0x40c38f89881b79c6a1) rr ku ep ei)))&&((((([4032,gg,fq,fw].all (fun r=>(fw::[4032,gg,fq]).contains r))&&(V (Z 0x60678748960b69281351521765e821663) af0 wl du dv))&&((V (Z 0x61470883124533947598df) 40349356069 af0 du du)&&(V (Z 0x10528b71d) 318768339 sk dt dt)))&&((V (Z 0xc00c154648758a5cb3d831941c45d85e85f) zv wi dw dt)&&(V (Z 0x8338f515821) F2 zv du dw)))&&((V (Z 0x4365b7e1) ac3 s7 ea ea)&&(em.all (fun a=>dt.contains a)))))&&(((((em.all (fun a=>ea.contains a))&&(V (Z 0x148758a5cb79f) iy jd eu ez))&&((V (Z 0x614704b48c5cd4d17598df) 38177341475 wn dt dt)&&([63,fq,fw].all (fun r=>(63::[fq,fw]).contains r))))&&(([fq,fw].all (fun r=>(fq::[fw]).contains r))&&([fw].all (fun r=>(fw::[]).contains r))))&&((V (Z 0x58d28f111493195017) 4457553 np dt dv)&&(V (Z 0x58088140550680708a38b4d27d38963573588d941c45d7de323) iw L5 dv dt))))&&(((((V (Z 0x614708804b48c5cd50e4d1) ti nr du du)&&(V (Z 0x105411597) 6123543 ti du du))&&(([63,gg,fx,fw].all (fun r=>(fw::[63,gg,fx]).contains r))&&([63,gg,fx].all (fun r=>(fx::[63,gg]).contains r))))&&(([63,gg].all (fun r=>(gg::[63]).contains r))&&([63,4032,fx,fq,fw].all (fun r=>(fw::[63,4032,fx,fq]).contains r))))&&(([63,4032,fx,fq].all (fun r=>(fx::[63,4032,fq]).contains r))&&([63,4032,fq].all (fun r=>(63::[4032,fq]).contains r))))))&&((((((((V (Z 0x10528b41159771d) ah4 gn a5 a5)&&(V (Z 0x71b65c31e421362) ai0 s8 dt dt))&&((V (Z 0x50648758a5cb68c60d71075139869981e81f) 57811619840 rl du dt)&&(V (Z 0x8cc2cf1508122150967de1e1062) aa8 uo a5 a5)))&&(([63,4032,gg,fx,fq,fw].all (fun r=>(63::[4032,gg,fx,fq,fw]).contains r))&&([4032,gg,fx,fq,fw].all (fun r=>(fx::[4032,gg,fq,fw]).contains r))))&&(([4032,gg,fq,fw].all (fun r=>(4032::[gg,fq,fw]).contains r))&&([gg,fq,fw].all (fun r=>(gg::[fq,fw]).contains r))))&&((((([fq,fw].all (fun r=>(fw::[fq]).contains r))&&(h9 ia 13 14 en))&&((h9 oo 10 14 eg)&&(h9 ia 13 14 du)))&&((V (Z 0x54058348458648954a) lj lj ff eh)&&(V (Z 0x180283244595) lj lj fd ff)))&&((V (Z ae1) kn lj fd fd)&&(V (Z 0x2c614c0cf1108de) jt nv fd ew))))&&(((((V (Z 0xc2554860) ub wh fd ej)&&(V (Z yh) gh gh eu fd))&&((h9 gh 10 14 eu)&&(V (Z xi) gz gz el ex)))&&((h9 gz 10 14 el)&&(V (Z 0x2801831c470c60f6501d229505689879b7dc65e7e1362) oc ro em ei)))&&((h9 oc 10 14 em)&&(h9 gp 11 14 er))))&&(((((h9 im 10 14 fi)&&(V (Z 0x2c01831c474c60f6501522d50565d815b4dc45e761362) ki ro et ei))&&((h9 ki 10 14 et)&&(V (Z 0xc054648958a) lj lj eu fd)))&&((et.all (fun a=>dv.contains a))&&(V (Z 0x5c05434852c68de) jh jh em es)))&&((fl.all (fun a=>ee.contains a))&&(V (Z 0x1802c32455d58e1) jh jh fj es)))))=AC:=by decide +kernel
abbrev q9U:=G d5
abbrev q1z:=E d5
abbrev q1M:=F d5
abbrev q1O:=O (E (E q9U))
abbrev q1P:=H d5
abbrev q2f:=N (E (G q1z))
abbrev q2t:=N (E (H q1z))
abbrev q2U:=F q1M
abbrev q34:=F q9U
abbrev q35:=G q9U
abbrev q3o:=E q9U
abbrev q3r:=H q1P
abbrev q47:=E q1z
abbrev q48:=F q1z
abbrev q49:=E q1M
abbrev q4a:=G q1M
abbrev q4b:=H q1M
abbrev q4c:=H q9U
abbrev q4d:=E q1P
abbrev q4e:=F q1P
abbrev q4f:=G q1P
abbrev q4Q:=G q1z
abbrev q4R:=H q1z
abbrev q4S:=N (E q2U)
abbrev q5D:=N (E q3o)
lemma d0:(((((((((((V (Z 0x404d2) vj ms dz dt)&&(V (Z 0x10528b597) tk mr dz dz))&&((V (Z 0x580881283546847793) nd tk ea dz)&&(V (Z af7) wm s2 a5 a5)))&&((V (Z 0xc05464895cb85e) aa3 wm a5 a5)&&(V (Z 0x5405c34852522d519785e8e1) ns aa3 a5 a5)))&&((ea.all (fun a=>a==ft||fj.contains a))&&([fv,ft,fy,gc].all (fun r=>(ft::[fv,fy,gc]).contains r))))&&(((((ea.all (fun a=>a==fy||fl.contains a))&&([fv,fy,gc].all (fun r=>(fy::[fv,gc]).contains r)))&&((ea.all (fun a=>a==gc||es.contains a))&&([fv,gc].all (fun r=>(gc::[fv]).contains r))))&&((ea.all (fun a=>a==fv||em.contains a))&&([63,4032,fx,fw].all (fun r=>(fw::[63,4032,fx]).contains r))))&&(([63,4032,fx].all (fun r=>(fx::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r)))))&&(((((fi.all (fun a=>dx.contains a))&&(V (Z 0x20668c60e71081e) ps ps el ef))&&((V (Z 0x20669261439831a) pe ld dt du)&&([4032,gg,fq].all (fun r=>(4032::[gg,fq]).contains r))))&&((V (Z 0x2473cd6d985f) uk gm dt dt)&&(h9 gh 10 14 fd)))&&((h9 kp 10 14 fg)&&(V (Z 0x34140430518b4df5a24a3) rg jd fa ez))))&&(((((V (Z 0x34630740928f7d2793895) jr mu fa el)&&(V (Z 0x7cc34e1d04d18123542163577e01a27e3) 7518056896 wg fa en))&&((fa.all (fun a=>dx.contains a))&&(V (Z 0x88640758884c3cd54e2508d24535d42d685f8e0) ln jf ew fa)))&&((V (Z 0x5805424840d489885a79c) lw rn eh ej)&&(V (Z 0x8802815821058cc2cd5ce1118522535540d7) lp ti eh eg)))&&((V (Z 0x84988a) rq xu dw dw)&&(V (Z 0x58054348440c89885b79c) 26850201625 vf fj ei))))&&((((((((V (Z 0xc00c22521942962d73d831a41c45d85e860) kp zz dw dt)&&(V (Z 0x54648958a5cb3d831b41c45d85e) ln pg dw dt))&&((fj.all (fun a=>dw.contains a))&&(V (Z 0x3c3404445) 232960 3640 dw dw)))&&((V (Z 0x1442ca4505d6) rv tm dw dw)&&(V (Z yh) gh gh dw dt)))&&((V (Z 0x3ce860) 60129771520 su dw du)&&(V (Z 0xce110151860) 60129542200 su dw du)))&&(((((V (Z 0x3c3404) 6391296 xu dw dw)&&(V (Z 0x3cd54f851413595897) s9 np ee dv))&&((V (Z 0x88f850595) s9 s9 dw ee)&&(V (Z 0xc23123d419825a) 37449 lf dw du)))&&((V (Z 0x3c3404445) lq jt dw dw)&&(V (Z 0xc12473cd) vq ot dw dz)))&&((dw.all (fun a=>a==fw||fj.contains a))&&([63,4032,gg,fx,fw].all (fun r=>(fw::[63,4032,gg,fx]).contains r)))))&&((((([63,4032,gg,fx].all (fun r=>(fx::[63,4032,gg]).contains r))&&([63,4032,gg].all (fun r=>(gg::[63,4032]).contains r)))&&((dw.all (fun a=>a==63||fd.contains a))&&(h9 ir 11 14 fj)))&&((h9 ro 10 14 ei)&&(h9 ln 10 14 ew)))&&((h9 gh 10 14 eh)&&(h9 zq 12 14 dw))))&&(((((V (Z 0xc12532142d7) 2860 rf eb eb)&&(V (Z 0x1442ca5d675c) xn zi a5 a5))&&((V (Z xl) og ot fh ek)&&(V (Z 0x5405c14c50c64c75cb24c5cd4d1) nq ot fh ek)))&&((V (Z 0x5406c44cc04f6506165d815b75c) 732692523 vf fh ei)&&(V (Z 0x14475c2612e2) 671091240 nx eb eb)))&&((fh.all (fun a=>ec.contains a))&&(fh.all (fun a=>eb.contains a))))))&&((((((((h9 mi 11 14 fh)&&(V (Z 0x2832441c504b) 1690 3640 ee dw))&&((V (Z 0x431c934f) yi 104025 dy dy)&&(V (Z 0x28b411) 108160 174720 ee ec)))&&((V (Z 0x1442ca4505d6) gz ou fk ff)&&(h9 gz 10 14 fk)))&&((V (Z 0x614704b48c5cd4d1759) si sh ec dz)&&(V (Z xh) jq iy a5 a5)))&&(((((es.all (fun a=>ec.contains a))&&(es.all (fun a=>ea.contains a)))&&((V (Z aj4) uc it es es)&&(V (Z 0x81490ca18e2cf15079a8db85c3204612e2) 44023585385 wo a5 a5)))&&((V (Z 0x18b3117a3) nv lq a5 a5)&&(V (Z 0x88640710984c3cd0cf1107928530158968de45f1612e2) kp wq a5 a5)))&&((V (Z 0x60d7914127138973d86d985d85f) 62159818752 pm ea ec)&&(V (Z 0x7d985b8dd) 45108341376 zd ec ec))))&&(((((V (Z 0x4d0cf110151) kh rk es es)&&(V (Z 0x4614700814c2cd04e2d845915a7de8df8e0) ab2 sc a5 a5))&&((V (Z 0x18028324459571b31e4213e2) so jn fb ei)&&(V (Z xj) gy zj fo fb)))&&((h9 gy 10 14 fo)&&(V (Z 0x4cc5cf49035845b4dc65e761362) ve ku fe ei)))&&((V (Z 0x5405c14c53c644734b24c) yy ot fe ek)&&(V (Z 0x5405c34842522d51963d845b31c45e7613e2) se jn fe ei))))&&(((((fe.all (fun a=>dx.contains a))&&(h9 gy 10 14 fe))&&((V (Z 0xc23ce5546da) 732868651 oo eh eg)&&(V (Z 0x3c66c754a60d4904527532d55d675c) gy zj ey fb)))&&((V (Z 0x60cb5576dd) mo jo dv dv)&&(V (Z 0x30700804e) yw tv dy dt)))&&((V (Z 0xc00c154648724c54d) xz yw dv dy)&&(V (Z 0x4d151) 579338274 sn dv dv)))))&&((((((((V (Z 0x14445049e5e2) 8785953 pu dv ea)&&(V (Z 0x61490cb5d575b) ol mj dv dv))&&((V (Z 0x2c05c34442523d619825b31c1de4e1362) oi jn et ei)&&(V (Z ae1) mr tk eb eb)))&&((V (Z xl) lm sq fa ex)&&(ew.all (fun a=>dw.contains a))))&&((V (Z 0x400431441d21952d635831b45c4de1e15e2) xm jn fi ei)&&(V (Z 0x4505d61df2612e2) yy ji dx dx)))&&(((((V (Z 0xc25546da) ol ke a5 a5)&&(V (Z 0x400431d21952d735831b45d) ot ol a5 a5))&&((V (Z 0x34f4d03553564e1362) 6922240 s9 dv ee)&&(V (Z 0x5cd54f4d04535d6) np 6922240 dx dv)))&&((V (Z 0x40346307) yw yw dx dy)&&(V (Z 0x1802c32441492ca5d55d631e4613e2) rv nd dx ea)))&&((dx.all (fun a=>a==fv||fi.contains a))&&([fv,fr,ft].all (fun r=>(fv::[fr,ft]).contains r)))))&&(((((dx.all (fun a=>a==ft||ew.contains a))&&([fr,ft].all (fun r=>(ft::[fr]).contains r)))&&((dx.all (fun a=>a==fr||fa.contains a))&&(V (Z 0xc11442472ca3cd450) vq yi a5 a5)))&&(([63,4032,gg,fx].all (fun r=>(gg::[63,4032,fx]).contains r))&&([63,4032,fx].all (fun r=>(63::[4032,fx]).contains r))))&&((V (Z xi) gz gz dv dt)&&([fv,fr,ft,gc].all (fun r=>(fv::[fr,ft,gc]).contains r)))))&&((((([fr,ft,gc].all (fun r=>(gc::[fr,ft]).contains r))&&(dv.all (fun a=>a==fr||ey.contains a)))&&(([fr,ft].all (fun r=>(fr::[ft]).contains r))&&([ft].all (fun r=>(ft::[]).contains r))))&&((h9 jp 11 14 ex)&&(ex.all (fun a=>dv.contains a))))&&((V (Z 0x2c644c) yn tv ec dt)&&(V (Z 0x5c64c750814c04d08e) rf tv ec dt)))))=AC:=by decide +kernel
abbrev q9S:=E d0
abbrev q1B:=G d0
abbrev q1D:=F d0
abbrev q1N:=H d0
abbrev q20:=N (F (H q9S))
abbrev q2g:=N (E (H q1B))
abbrev q2m:=F q9S
abbrev q2w:=N (F (E q1D))
abbrev q2W:=H q1D
abbrev q2X:=F q1B
abbrev q3s:=G q9S
abbrev q3t:=G q1N
abbrev q3u:=H q1N
abbrev q4g:=E q9S
abbrev q4h:=F q1D
abbrev q4i:=G q1D
abbrev q4j:=E q1B
abbrev q4k:=G q1B
abbrev q4l:=E q1N
abbrev q4m:=F q1N
abbrev q4T:=N (G q2m)
abbrev q4U:=H q9S
abbrev q4V:=E q1D
abbrev q4X:=H q1B
abbrev q5E:=N (E q2m)
abbrev q5G:=N (H q2W)
abbrev q5H:=N (E q2X)
lemma d6:((((((((((V (Z 0x2c624714c0cd08e) 2860 tv ec dt)&&((V (Z 0x614704b48c5cd4d1) sq lm ec dz)&&(ec.all (fun a=>a==fq||fo.contains a))))&&(([63,4032,gg,fx,fq].all (fun r=>(fq::[63,4032,gg,fx]).contains r))&&(ec.all (fun a=>a==gg||fe.contains a))))&&((ec.all (fun a=>a==fx||ex.contains a))&&(ec.all (fun a=>a==63||fh.contains a))))&&((((([63,4032].all (fun r=>(63::[4032]).contains r))&&(ec.all (fun a=>a==4032||fk.contains a)))&&((h9 ja 12 14 ec)&&(h9 kh 10 14 ez)))&&((h9 ud 10 14 ek)&&(fe.all (fun a=>ec.contains a))))&&((V (Z 0x1802811c510728b78c88d7d179241389771971d) oc ki ev fe)&&(V (Z 0x88e81071a) nz nz ea dx))))&&((((V (Z 0x200283086109812895) tb xz ea dv)&&((V (Z 0x4334f7e1) ac4 wv ea ea)&&(V (Z 0x8338f821) li ab4 ea ea)))&&((V (Z 0x4334f65b7e1) 20719939603 lv ea ea)&&(V (Z 0x6cc7107512522962d785e) 61069069824 wk a5 a5)))&&((V (Z 0x6cc60f7107512521952962d785e) 62159588928 wd dw dt)&&(ei.all (fun a=>dw.contains a)))))&&(((((V (Z 0x38680920a50b4128952162173587db1dc4dd31e3213a2423) jf pg ev ei)&&(V (Z 0x2801831c41d229505689879b7dc41e321362) jy jn em ei))&&((ep.all (fun a=>du.contains a))&&(V (Z 0x50658b81289739841d) oa jo ea dv)))&&((V (Z 0x58054148428624740c3cd) 6657600 yi a5 a5)&&(V (Z 0x88640958b7cc34f1d04d18123952165177e1823) jf ln ea dt)))&&((ea.all (fun a=>a==fu||ep.contains a))&&([fv,fr,fu].all (fun r=>(fu::[fv,fr]).contains r)))))&&((((((([fv,fr].all (fun r=>(fv::[fr]).contains r))&&((ea.all (fun a=>a==fr||ev.contains a))&&(V (Z 0x28640c8987d981a79c) gm gm ee dt)))&&((V (Z 0x51769d823) jx jq a5 a5)&&(V (Z 0x41159771d) my mx a5 a5)))&&((V (Z 0x382404) kx tb ea ea)&&([fr,fu,fy].all (fun r=>(fu::[fr,fy]).contains r))))&&((((([fr,fy].all (fun r=>(fr::[fy]).contains r))&&(V (Z 0x28088158240420680750838a2528535543d655879925a31c81e860362) je ik dx ee))&&((V (Z 0x3c05432444125952963584db1dc31e4211a2) yp jn ey ei)&&(V (Z 0x34640738840c28d) 91520 tv dz dt)))&&((dz.all (fun a=>a==fw||ev.contains a))&&([4032,gg,fx,fw].all (fun r=>(fw::[4032,gg,fx]).contains r))))&&((dz.all (fun a=>a==fx||ey.contains a))&&(dz.all (fun a=>a==4032||ek.contains a)))))&&((((([4032,gg].all (fun r=>(4032::[gg]).contains r))&&(dz.all (fun a=>a==gg||fa.contains a)))&&(([gg].all (fun r=>(gg::[]).contains r))&&(V (Z 0x60678760848900a70c88d00e58f11069281361461509665e660661062) ik je ea dz)))&&((h9 iv 12 14 ev)&&(ev.all (fun a=>ea.contains a))))&&((h9 im 10 14 fc)&&(h9 sv 11 14 fa))))&&(((((h9 gy 10 14 ey)&&(V (Z 0x4d0cf110) 6815770 6922240 dv dv))&&((V (Z 0x404d27de) kq iy dz dt)&&(ey.all (fun a=>dv.contains a))))&&((ey.all (fun a=>dz.contains a))&&([4032,fr].all (fun r=>(fr::[4032]).contains r))))&&((ev.all (fun a=>dz.contains a))&&([4032,fx,fr].all (fun r=>(fr::[4032,fx]).contains r))))))&&((((((([63,4032,fx,fw,fv,fr,ft,fy,gc].all (fun r=>(63::[4032,fx,fw,fv,fr,ft,fy,gc]).contains r))&&(([4032,fx,fw,fv,fr,ft,fy,gc].all (fun r=>(fv::[4032,fx,fw,fr,ft,fy,gc]).contains r))&&([4032,fx,fw,fr,ft,fy,gc].all (fun r=>(gc::[4032,fx,fw,fr,ft,fy]).contains r))))&&((a5.all (fun a=>a==fy||ee.contains a))&&([4032,fx,fw,fr,ft,fy].all (fun r=>(fy::[4032,fx,fw,fr,ft]).contains r))))&&(([4032,fx,fw,fr,ft].all (fun r=>(fr::[4032,fx,fw,ft]).contains r))&&([4032,fx,fw,ft].all (fun r=>(ft::[4032,fx,fw]).contains r))))&&(((((a5.all (fun a=>a==fw||ea.contains a))&&([4032,fx,fw].all (fun r=>(fw::[4032,fx]).contains r)))&&((fg.all (fun a=>dy.contains a))&&(V (Z 0x3c054224438650850a4525d42d631e4603a2) 11983680 lz dw eb)))&&((V (Z 0x3c32443952163211a2) 54080 rq dw eb)&&([4032,gg,fx,fq].all (fun r=>(gg::[4032,fx,fq]).contains r))))&&(([4032,fx,fq].all (fun r=>(fq::[4032,fx]).contains r))&&(V (Z xk) s4 ix dw dw))))&&(((((V (Z 0x431c934f7e1) ii s4 dz dw)&&(V (Z xi) gz gz dz dx))&&((V (Z aj4) uc it dz dt)&&(V (Z 0x805064c758a5cb81e) ss pk ey ek)))&&((V (Z 0x2c61c9152094055) 2470 tn dz dw)&&(dz.all (fun a=>a==63||ez.contains a))))&&(([63,4032,fx,fw].all (fun r=>(63::[4032,fx,fw]).contains r))&&(V (Z 0x3c03413824044455464c750858a5cb25285e) tz iq dz dz))))&&(((((V (Z 0x4d0cf110) s6 ji eb dx)&&(V (Z 0x58054348528628b11259789885b79d) nd rj eb dv))&&((V (Z 0x6014847857138977dd) it it eb dt)&&(V (Z 0x10528b4117927d389771d) oc ki eb eb)))&&((h9 jb 12 14 dy)&&(h9 iv 12 14 ea)))&&((h9 iv 12 14 ed)&&(h9 sv 11 14 dx)))))&&(((((((h9 aa0 12 14 dv)&&((V (Z 0xc054648958a5cb6cc60f71075185e) 62174527545 kp a5 a5)&&(V (Z 0x3413c3404445) rk kh a5 a5)))&&((V (Z 0x74c2cd5cf1506d22530d665e1df261062) ag4 wt a5 a5)&&(V (Z 0x2473cd6d985f) uk gm du du)))&&((V (Z vb) um il eb dv)&&(V (Z rx) tm rv dy dy)))&&((((([63,4032,gg,fx,fq,fw,fv,fu,ft,fy].all (fun r=>(fw::[63,4032,gg,fx,fq,fv,fu,ft,fy]).contains r))&&([63,4032,gg,fx,fq,fv,fu,ft,fy].all (fun r=>(fq::[63,4032,gg,fx,fv,fu,ft,fy]).contains r)))&&(([63,4032,gg,fx,fv,fu,ft,fy].all (fun r=>(fx::[63,4032,gg,fv,fu,ft,fy]).contains r))&&([63,4032,gg,fv,fu,ft,fy].all (fun r=>(gg::[63,4032,fv,fu,ft,fy]).contains r))))&&(([63,4032,fv,fu,ft,fy].all (fun r=>(4032::[63,fv,fu,ft,fy]).contains r))&&([63,fv,fu,ft,fy].all (fun r=>(63::[fv,fu,ft,fy]).contains r))))&&(([fv,fu,ft,fy].all (fun r=>(fv::[fu,ft,fy]).contains r))&&([fu,ft,fy].all (fun r=>(fu::[ft,fy]).contains r)))))&&(((((V (Z rx) ou gz dz dz)&&(V (Z rx) ou gz dt dt))&&((V (Z rx) ou gz dx dx)&&(V (Z rx) ou gz dv dv)))&&((V (Z 0x1df2612a2) yq ji a5 a5)&&([63,4032,gg,fx,fw,fv,fr,fu,ft,fy].all (fun r=>(fy::[63,4032,gg,fx,fw,fv,fr,fu,ft]).contains r))))&&(([63,4032,gg,fx,fw,fv,fr,fu,ft].all (fun r=>(63::[4032,gg,fx,fw,fv,fr,fu,ft]).contains r))&&([4032,gg,fx,fw,fv,fr,fu,ft].all (fun r=>(fx::[4032,gg,fw,fv,fr,fu,ft]).contains r)))))&&((((([4032,gg,fw,fv,fr,fu,ft].all (fun r=>(fw::[4032,gg,fv,fr,fu,ft]).contains r))&&([4032,gg,fv,fr,fu,ft].all (fun r=>(gg::[4032,fv,fr,fu,ft]).contains r)))&&(([4032,fv,fr,fu,ft].all (fun r=>(4032::[fv,fr,fu,ft]).contains r))&&([fv,fr,fu,ft].all (fun r=>(fv::[fr,fu,ft]).contains r))))&&(([fr,fu,ft].all (fun r=>(ft::[fr,fu]).contains r))&&([fr,fu].all (fun r=>(fr::[fu]).contains r))))&&((V (Z 0x6cc0cf25069209521671e1212a2) 469763868 uo a5 a5)&&(V (Z 0x3413824444c75085ca7d981a8dc) 40812306432 ah8 a5 a5)))))=AC:=by decide +kernel
abbrev q1y:=F d6
abbrev q1K:=G d6
abbrev q1Q:=E d6
abbrev q1U:=H d6
abbrev q2x:=H q1y
abbrev q30:=F q1y
abbrev q31:=F q1K
abbrev q36:=H q1Q
abbrev q37:=N (F (E q1y))
abbrev q3v:=E q1K
abbrev q4n:=F q1Q
abbrev q4o:=G q1Q
abbrev q4p:=G q1y
abbrev q4q:=G q1K
abbrev q4r:=H q1K
abbrev q4s:=G q1U
abbrev q4t:=H q1U
abbrev q4u:=F q1U
abbrev q4Y:=E q1Q
abbrev q50:=N (G q2x)
abbrev q51:=E q1U
abbrev q5j:=E q1y
abbrev q5J:=N (H q36)
abbrev q5K:=N (E q31)
abbrev q5L:=N (G q3v)
lemma k7:((((((((e0 s8 ad1 10066329600 255 0 0 4 jO)&&(e0 jo 25167936 537133056 255 0 0 4 jP))&&((e0 np 10526720 655360 255 0 0 4 jQ)&&(e0 ot 10307 135328 mv 2080 2210 7 hZ)))&&((e0 wv 17179901960 8590000144 511 0 0 4 iA)&&(e0 pk 17179872323 37580964016 jm km 0x8e38e3 8 iB)))&&((e0 wz 17184071680 2148073472 511 0 0 3 iC)&&(e0 ko 17850368 101453824 mv 32 34 6 iD)))&&(((((e0 ud 17179880515 37581164720 ga ie 0x238a18a5 10 iE)&&(e0 ul 17202938944 10066592256 jm km 0x8e38e3 8 iF))&&((e0 kn vk 262688 va 0 0 7 iG)&&(e0 ot 10307 135328 mv 2080 2145 6 iH)))&&((e0 rn 22020101 335806480 mv 0 0 6 iI)&&(e0 jg 17201889285 vo jm mw 0x21863 8 iJ)))&&((e0 wu 17202938953 10066592272 ju ie 0x218a5961 10 iK)&&(e0 ai2 19922957 201588736 va 32 32 4 iP))))&&(((((e0 sk 16779331 570425504 mv 0 0 5 iQ)&&(e0 11448363 10526731 921632 ic 2080 2146 7 iR))&&((e0 rj 27265097 671351328 ic ij 0x218a38e38e38e1 8 Qf)&&(e0 ya 18915328 168562688 mv 0 0 5 Ql)))&&((e0 ji 17186201600 10738008064 mv 0 0 5 Qm)&&(e0 mr 10487883 787104 ic ig 0x8618e38e38e3 8 Qo)))&&((e0 mm 26238976 638455808 ic 2080 2145 7 Qr)&&(e0 ob 17185112068 4294967312 255 0 0 4 Qs))))&&(((((e0 s2 2115 37580964000 mv 0 0 4 Qt)&&(e0 mu 2138176 791168 mv 2080 2210 7 Qw))&&((e0 kh 17194552330 45097681584 gx ie 0x238a2963 10 Qx)&&(e0 xf 3145984 15032910464 va 0 0 3 Qy)))&&((e0 lh 17185136640 6812139520 ic 2080 2208 6 Qz)&&(e0 ku 17196679168 10066399232 va 0 0 7 Ra)))&&((e0 ab6 ad1 7885291520 4095 32 32 5 Rf)&&(e0 ns 10487872 aa5 mv 0 0 5 Rh))))=AC:=by decide +kernel
abbrev q53:=E k7
abbrev q54:=F k7
abbrev q55:=G k7
abbrev q56:=H k7
lemma k8:((((((((e0 aa2 10520640 44023812608 ic 32 33 7 Ri)&&(e0 lv 17196679177 10066399248 ic gw 0x8638e38e1 8 Rk))&&((e0 af2 17842176 5436084224 32767 32 32 4 Rl)&&(e0 ly 17201905664 5704585216 ic gw 0x8e18e3864 8 Rm)))&&((e0 sw 17192463424 37581951104 ga gw 0x8a28a2922 9 Rp)&&(e0 pm 25174016 38152310784 0x7ffffff 2080 2145 6 Rq)))&&((e0 rl ad0 aa9 ip gw 0x8a28a4920 9 Rr)&&(e0 sv 17209240640 38420811904 pv lc ag1 11 Rx)))&&(((((e0 jy 17179878467 3221295248 jm km 0x861861 7 Rz)&&(e0 jv 17192455233 35433742384 ic mw 0x228a0 7 Sa))&&((e0 sg 26216773 604241952 nj km 0x8228a2 7 Sj)&&(e0 vp 1073152 790528 511 0 0 3 Su)))&&((e0 af4 11594048 922240 rb gw 0x961925921 9 Sv)&&(e0 af5 11536654 524960 nj 32 32 6 Sx)))&&((e0 we 17194585088 42949870080 ic 32 32 6 Sy)&&(e0 xx 6333440 436798080 ic 32 32 7 Tc))))&&(((((e0 mz ad2 ab1 gx nl 0x249218628a29228a2 8 Th)&&(e0 lx 17185113415 7516979344 ga ie 0x218a28a2 9 Tj))&&((e0 sf 26214407 638320672 jm mw 0x218e3 8 Tl)&&(e0 L0 17193504069 39728709680 ip 32 32 9 Tm)))&&((e0 ti 9461767 921632 ic km 0x8e48e3 8 Tt)&&(e0 jn 17202937865 10066591760 jm 2080 2147 8 Ug)))&&((e0 ny ac9 vo rb 32 32 9 Uh)&&(e0 ny ac9 vo rb ie 0x21861821 8 Un))))&&(((((e0 kn vk 262688 va 0 0 5 Up)&&(e0 s3 17187210573 13958906384 ip ig 0x8618a28e28a2 8 Uq))&&((e0 7866270 7341326 524944 nj 2080 2274 7 Vc)&&(e0 lu 17187210510 15032910480 ga gw 0x862964922 9 Vd)))&&((e0 zo 17195601166 49392648880 fs 32 32 10 Ve)&&(e0 ai5 17826119 101449856 ic 32 34 7 Vg)))&&((e0 ag7 16779591 637534368 ic 32 34 7 Vj)&&(e0 aa7 16804167 42513600672 fs 32 32 10 Vm))))=AC:=by decide +kernel
abbrev q57:=E k8
abbrev q58:=F k8
abbrev q59:=G k8
abbrev q5a:=H k8
lemma k9:((((((((e0 ro 17202970633 10066661392 ju ie 0x25861962 10 Vo)&&(e0 pg ac6 aa1 gx kd 0x8618a2924924924 9 Vs))&&((e0 wg 17193517056 39728910336 ic mw 0x238a2 7 Vt)&&(e0 ph ac7 aa6 gf kd 0x9238e28a78a79e7 12 Vu)))&&((e0 ph ac7 aa6 gf 32 32 12 Vv)&&(e0 ps 17196664128 5704323072 jm mw 0x23923 8 Vx)))&&((e0 ab5 17196672327 7885361296 fz ij 0x218628649239a6 11 Vy)&&(e0 oo 26238983 638455840 gx nl 0x229659658e19249a1 10 Wa)))&&(((((e0 wl 10487872 46171685504 nj 32 33 6 Wh)&&(e0 wi 17196649539 38419824816 ga gw 0x8a28a38e3 8 Wi))&&((e0 wn 16787520 38151524480 nj 32 32 6 Wo)&&(e0 L5 17209232451 38420611248 fs ig 0x8628a4965825 10 Wq)))&&((e0 zx 17210281287 42782687408 la 32 32 11 Wz)&&(e0 rl ad0 aa9 ip gw 0x8e28a18e3 8 Xa)))&&((e0 zw 17194552384 aa5 ic 0 0 5 Xj)&&(e0 mr 10487883 787104 ic mw 0x228a1 7 Xk))))&&(((((e0 zz 17210277893 40601124912 ga ig 0x8a29248a2922 9 Xy)&&(e0 zq 17194593355 46171886256 la 32 32 12 Yb))&&((e0 ou 6333515 856720 ga ig 0x9638e59658a4 10 Yd)&&(e0 St 11536717 48318644768 ga 32 32 9 Ye)))&&((e0 wq 17186202688 11812016768 ga ie 0x218a2822 8 Yg)&&(e0 zu 17196649545 44962939440 ga 2080 2146 8 Yh)))&&((e0 zr 17196682313 44963140144 pv gq 0x218e1864923 10 Yi)&&(e0 zp 17196698957 49325216304 gf 2080 2082 11 Yj))))&&(((((e0 rk 17194593280 45097878144 gx km 0x8e3863 9 Yk)&&(e0 zj 23110720 437064320 ga ie 0x22961922 10 Ym))&&((e0 ki 25176131 571347104 ju ig 0x8e38e2965964 10 Ma)&&(e0 wd 17194582016 44023877632 ic 2080 2209 6 Md)))&&((e0 pg ac6 aa1 gx ie 0x248a58e2 9 Me)&&(e0 ln 17194585152 44023878144 gx km 0x8a18e2 8 Mh)))&&((e0 mz ad2 ab1 gx ie 0x258a38a2 9 Mz)&&(e0 lz 17185113413 5368971280 nj 32 32 7 Nl))))=AC:=by decide +kernel
abbrev q5b:=E k9
abbrev q5c:=F k9
abbrev q5d:=G k9
abbrev q5e:=H k9
lemma Bb:((((e0 ag3 16828736 738333184 jm 32 32 7 Nn)&&(e0 aa0 vg 46876463776 yd 32 32 12 Oa))&&(e0 po ad4 ad7 fz 32 33 10 Os))&&(e0 po ad4 ad7 fz 32 32 10 Ot))=AC:=by decide +kernel
lemma b6:((((((((j3 jb uu uf gk)&&(j3 gh kl kj ga))&&((j3 jh vk aa4 jm)&&(j3 il xc ym ju)))&&((j3 kv ac8 ae9 ip)&&(j3 gp ky mq fs)))&&((j3 gm ni oh ga)&&(j3 im uv uh ra)))&&(((((j3 gz tx yk ga)&&(j3 ix yu xo ga))&&((j3 kg 26241344 ag8 gx)&&(j3 gy tw sd ga)))&&((j3 ib rd ok fz)&&(j3 ii uy vn ga)))&&((j3 d4 jl kr gb)&&(j3 iq tg sy fs))))&&(((((j3 gn ng lk fs)&&(j3 iu td th fs))&&((j3 jf ad5 af1 gx)&&(j3 gv oe pf fs)))&&((j3 kt ad3 ad6 ga)&&(j3 js yv xt ga)))&&((j3 ia nh nt gj)&&(j3 iw ux ug fs))))&&(((((j3 it uw ui ip)&&(j3 ik rt ry fz))&&((j3 ir tf sx fz)&&(j3 mi 28313935 ag2 fs)))&&((j3 jp vg xq fz)&&(j3 ja s5 rz gf)))&&((j3 iv te ts iz)&&(j3 je xd xe fz))))=AC:=by decide +kernel
abbrev q9M:=E b6
abbrev q9N:=F b6
abbrev q9P:=G b6
abbrev q1x:=H b6
abbrev q1E:=N (E q9P)
abbrev q1L:=O (E q9M)
abbrev q23:=N (G q9N)
abbrev q27:=N (H q9M)
abbrev q28:=O (G q9M)
abbrev q2d:=O (F q9P)
abbrev q2j:=N (E q9N)
abbrev q2k:=O (F q9N)
abbrev q2r:=H q9N
abbrev q2u:=N (H q9P)
abbrev q2v:=O (E q1x)
abbrev q2T:=O (E q9P)
abbrev q2V:=N (F q1x)
abbrev q2Y:=G q1x
abbrev q2Z:=N (H q1x)
abbrev q3b:=N (E q9M)
abbrev q3d:=O (H q9M)
abbrev q3g:=O (E q9N)
abbrev q3h:=O (G q9N)
abbrev q3n:=O (G q9P)
abbrev q3p:=N (E q1x)
abbrev q3q:=O (H q9P)
abbrev q4y:=F q9M
abbrev q4Z:=O (H q1x)
abbrev q52:=N q2r
abbrev q5i:=O q2r
abbrev q5k:=O q2Y
abbrev q5o:=N (G q9M)
abbrev q5s:=N (F q9N)
abbrev q5B:=N (F q9P)
abbrev q5C:=N (G q9P)
abbrev q5F:=O (F q1x)
abbrev q5I:=N q2Y
lemma j9:((j3 gl kz ks fz)&&((j3 gu me mh gk)&&(j3 gr mf mg gf)))=AC:=by decide +kernel
abbrev q2a:=O (O j9)
abbrev q2b:=N (O j9)
abbrev q38:=N j9
lemma f8:((((((((((a8 jb 32 33 12 iL)&&(a8 jb 32 33 12 iM))&&(a8 jb 32 33 12 iN))&&(a8 jb 32 33 12 iO))&&((((a8 gh 32 32 9 Qg)&&(a8 jh 32 32 8 Qh))&&(a8 gh 32 32 9 Qi))&&(a8 gh 32 33 9 Qj)))&&((((a8 gh 32 32 9 Qk)&&(a8 gh gq 0x219249248e3 9 Qn))&&(a8 il gq 0x248a49238e2 9 Qp))&&(a8 il 32 32 9 Qq)))&&((((a8 il ig 0x924922924921 9 Qu)&&(a8 jb ij 0x228a39678a49e7 12 Qv))&&(a8 kv gw 0x8a38a3963 10 Rb))&&(a8 gp 32 32 11 Rc)))&&(((((((a8 kv ie 0x258a3962 10 Rd)&&(a8 gp 32 32 11 Re))&&(a8 gp ij 0x269a28e38e59a6 11 Rg))&&(a8 gp gq 0x239229239a6 11 Rj))&&((((a8 gm ij 0x238618a28a4922 8 Rn)&&(a8 gp kc ad8 11 Ro))&&(a8 im 32 33 9 Rs))&&(a8 im ie 0x228a28e3 10 Rt)))&&((((a8 im 32 33 9 Ru)&&(a8 im 32 33 9 Rv))&&(a8 im gq 0x249249248a2 9 Rw))&&(a8 gz mw 0x22862 10 Ry)))&&((((a8 ix ie 0x218a28a1 9 Sb)&&(a8 kg 32 32 9 Sc))&&(a8 gy 32 32 9 Sd))&&(a8 ib 2080 2080 10 Se))))&&(((((((a8 gy 32 33 9 Sf)&&(a8 gy 32 33 9 Sg))&&(a8 gy 32 32 9 Sh))&&(a8 gy gq 0x249218a48e2 9 Si))&&((((a8 ii ie 0x218628a4 9 Sk)&&(a8 ii 32 33 9 Sl))&&(a8 ii 32 32 9 Sm))&&(a8 ii gq 0x248618e38e1 9 Sn)))&&((((a8 ib 2080 2080 10 So)&&(a8 kg gq 0x208e18a4924 9 Sp))&&(a8 gy gw 0x8e08a28e4 9 Sq))&&(a8 ib 2080 2080 10 Sr)))&&((((a8 ib 32 32 10 Ss)&&(a8 ib 32 32 10 Sw))&&(a8 ii gw 0x8618a2822 8 Sz))&&(a8 ib ig 0x8639628a4922 10 Ta))))&&(((((((a8 ib 32 32 10 Tb)&&(a8 gy kd 0x9219249248618e3 9 Td))&&(a8 ib 32 32 10 Te))&&(a8 ib 32 32 10 Tf))&&((((a8 ib 32 33 10 Tg)&&(a8 ib ai7 ai6 10 Ti))&&(a8 d4 gw 0x9259e3925 14 Tk))&&(a8 iq ij 0x228a18e18e69a6 11 Tn)))&&((((a8 il 32 32 9 To)&&(a8 gn 32 32 10 Tp))&&(a8 kg ie 0x21864922 9 Tq))&&(a8 gn 32 32 10 Tr)))&&((((a8 gn 32 32 10 Ts)&&(a8 gn 32 33 10 Tu))&&(a8 gn 32 33 10 Tv))&&(a8 gn 32 33 10 Tw))))=AC:=by decide +kernel
abbrev q2y:=E f8
abbrev q2z:=F f8
abbrev q2A:=G f8
abbrev q2B:=H f8
lemma f9:((((((((((a8 gn ig 0x9259259658a2 10 Tx)&&(a8 gn 32 32 10 Ty))&&(a8 gn 2080 2080 10 Tz))&&(a8 gn 32 32 10 Ua))&&((((a8 gn 32 32 10 Ub)&&(a8 gn 32 32 10 Uc))&&(a8 gn 32 32 10 Ud))&&(a8 gn 32 33 10 Ue)))&&((((a8 gn lc af9 10 Uf)&&(a8 iu 32 32 10 Ui))&&(a8 iu 32 32 10 Uj))&&(a8 iu 32 33 10 Uk)))&&((((a8 iu 32 33 10 Ul)&&(a8 iu 32 33 10 Um))&&(a8 jf mw 0x228e1 8 Uo))&&(a8 iu ig 0x8618619658a1 10 Ur)))&&(((((((a8 gv 32 32 10 Us)&&(a8 jf gq 0x219248e5962 9 Ut))&&(a8 gv 32 32 10 Uu))&&(a8 gv 32 33 10 Uv))&&((((a8 gv 32 33 10 Uw)&&(a8 gv 32 32 10 Ux))&&(a8 kt 32 33 8 Uy))&&(a8 kt 32 33 8 Uz)))&&((((a8 kt mw 0x218e3 8 Va)&&(a8 gv gw 0x8619248a1 10 Vb))&&(a8 js 32 32 9 Vf))&&(a8 js gw 0x8648e18e2 9 Vh)))&&((((a8 js 32 33 9 Vi)&&(a8 js ie 0x218a4921 9 Vk))&&(a8 js gw 0x8e3922923 9 Vl))&&(a8 d4 gq 0x238e49238e3 14 Vn))))&&(((((((a8 ia 32 34 13 Vp)&&(a8 ia 32 34 13 Vq))&&(a8 gm ij 0x208a2924924965 9 Vr))&&(a8 ia 32 32 13 Vw))&&((((a8 ia 32 33 13 Vz)&&(a8 ia 32 34 13 Wb))&&(a8 ia 32 33 13 Wc))&&(a8 gm 32 33 9 Wd)))&&((((a8 gm 32 32 9 We)&&(a8 gm 32 33 9 Wf))&&(a8 gm gw 0x9248a2924 9 Wg))&&(a8 iw 32 33 10 Wj)))&&((((a8 iw 32 33 10 Wk)&&(a8 it mw 0x228a2 9 Wl))&&(a8 it 32 33 9 Wm))&&(a8 it 32 33 9 Wn))))&&(((((((a8 it ij 0x229249248a2923 9 Wp)&&(a8 iw 32 33 10 Wr))&&(a8 iw ig 0x8a2961965924 10 Ws))&&(a8 ik 32 32 10 Wt))&&((((a8 ik 32 32 10 Wu)&&(a8 ik 32 32 10 Wv))&&(a8 ik 32 33 10 Ww))&&(a8 ik 32 33 10 Wx)))&&((((a8 ik gq 0x218e1962963 10 Wy)&&(a8 ia jc vr 13 Xb))&&(a8 gh km 0x8628a2 10 Xc))&&(a8 gh 32 33 9 Xd)))&&((((a8 jh 32 34 8 Xe)&&(a8 gh 32 32 9 Xf))&&(a8 gh 32 32 9 Xg))&&(a8 gh 32 32 9 Xh))))=AC:=by decide +kernel
abbrev q2C:=E f9
abbrev q2D:=F f9
abbrev q2E:=G f9
abbrev q2F:=H f9
lemma g0:((((((((((a8 jh 32 32 6 Xi)&&(a8 gh ig 0x9218e28e38e3 9 Xl))&&(a8 gh gq 0x229249238e2 9 Xm))&&(a8 gm 32 32 9 Xn))&&((((a8 gm 32 32 9 Xo)&&(a8 gm 32 33 9 Xp))&&(a8 gm gq 0x249248a48e3 9 Xq))&&(a8 d4 gw 0x925965964 14 Xr)))&&((((a8 ir 32 32 11 Xs)&&(a8 ir 32 32 11 Xt))&&(a8 jf ij 0x228a28e3965965 10 Xu))&&(a8 ir 32 32 11 Xv)))&&((((a8 gh gq 0x258628e5962 10 Xw)&&(a8 ir 32 32 11 Xx))&&(a8 ir gw 0x8618a48a6 11 Xz))&&(a8 ir zb za 11 Ya)))&&(((((((a8 mi ij 0x268a38e29a69a6 11 Yc)&&(a8 it ie 0x228a38e3 9 Yf))&&(a8 d4 gq 0x279248a4925 14 Yl))&&(a8 gy km 0x8628e2 10 Yn))&&((((a8 jp 32 32 11 Yo)&&(a8 jp 32 32 11 Yp))&&(a8 jp 32 32 11 Yq))&&(a8 jp 32 32 11 Yr)))&&((((a8 gz 32 32 9 Ys)&&(a8 gz 32 32 9 Yt))&&(a8 gz 32 33 9 Yu))&&(a8 gz 32 32 9 Yv)))&&((((a8 gz 32 32 9 Yw)&&(a8 gz gq 0x218a49238e2 9 Yx))&&(a8 gz gw 0x8648a38e3 9 Yy))&&(a8 jp lc ag0 11 Yz))))&&(((((((a8 ja 32 33 12 Za)&&(a8 ja 32 32 12 Zb))&&(a8 ja 32 33 12 Zc))&&(a8 ja 32 33 12 Zd))&&((((a8 ja 32 33 12 Ze)&&(a8 ja jj yg 12 Zf))&&(a8 iv 32 33 12 Ly))&&(a8 iv 32 33 12 Lz)))&&((((a8 iv 32 33 12 Mb)&&(a8 iv 32 33 12 Mc))&&(a8 gv 32 32 10 Mf))&&(a8 gv 32 33 10 Mg)))&&((((a8 gv gq 0x219259628e4 10 Mi)&&(a8 gp 32 32 10 Mj))&&(a8 gp 32 32 10 Mk))&&(a8 gp 32 34 10 Ml))))&&(((((((a8 gp 32 34 10 Mm)&&(a8 kv ij 0x218a49248a1922 8 Mn))&&(a8 gp kd 0x8659659219238e1 10 Mo))&&(a8 ik 2080 2080 10 Mp))&&((((a8 je 32 33 10 Mq)&&(a8 je 32 33 10 Mr))&&(a8 je 32 32 10 Ms))&&(a8 je ie 0x259248e3 10 Mt)))&&((((a8 iv 0x820820820820820820 0x8618639679e49639e7 12 Mu)&&(a8 gl 32 33 10 Mv))&&(a8 gl 32 32 10 Mw))&&(a8 gl gw 0x8e58a28e5 10 Mx)))&&((((a8 gl 32 32 10 My)&&(a8 gl 32 32 10 Na))&&(a8 gl 32 32 10 Nb))&&(a8 gl 32 32 10 Nc))))=AC:=by decide +kernel
abbrev q2G:=E g0
abbrev q2H:=F g0
abbrev q2I:=G g0
abbrev q2J:=H g0
lemma h8:((((((((a8 gl ie 0x228e38a5 10 Nd)&&(a8 gl 32 33 10 Nf))&&((a8 gl 32 33 10 Ng)&&((a8 gl 32 32 10 Nh)&&(a8 gl 32 33 10 Ni))))&&((a8 gh kd 0x8618628a28a38a2 8 Nj)&&((a8 gl ae3 ae2 10 Nk)&&(a8 ix ie 0x23922862 9 Nm))))&&((a8 ix km 0x8638e2 9 No)&&((a8 ix 32 33 9 Np)&&(a8 ix gq 0x228a4924923 9 Nq))))&&(((((a8 iw 32 32 10 Nr)&&(a8 iq 32 33 10 Ns))&&((a8 iq 32 33 10 Nt)&&((a8 iq 32 32 10 Nu)&&(a8 iq 32 32 10 Nv))))&&((a8 iq gq 0x258e49239a3 10 Nw)&&((a8 d4 nl 0x279e38e39259278e3 14 Nx)&&(a8 d4 gq 0x24925967925 14 Ny))))&&((a8 iv 32 32 12 Nz)&&((a8 mi km 0x8628a3 9 Ob)&&(a8 mi 32 32 9 Oc)))))&&(((((a8 gu 2080 2210 11 Od)&&(a8 gu 2080 2210 11 Oe))&&((a8 gu 2080 2144 11 Of)&&((a8 gu 2080 2210 11 Og)&&(a8 gu 32 33 11 Oh))))&&((a8 gu 32 34 11 Oi)&&((a8 gu 32 34 11 Oj)&&(a8 gu 32 33 11 Ok))))&&((a8 gu 32 34 11 Ol)&&((a8 gu 32 34 11 Om)&&(a8 gu ig 0x9638e3965963 11 On)))))&&(((((a8 gr 32 32 11 Oo)&&((a8 gr 2080 2145 11 Op)&&(a8 gr 2080 2146 11 Oq)))&&((a8 gr 32 32 11 Ou)&&((a8 gr 32 34 11 Ov)&&(a8 gr 32 33 11 Ow))))&&((a8 gr 32 32 11 Ox)&&((a8 gr 32 33 11 Oy)&&(a8 gr 32 34 11 Oz))))&&((a8 gr 32 34 11 Pa)&&((a8 gr aj6 aj5 11 Pb)&&(a8 d4 gi ov 14 Pc)))))=AC:=by decide +kernel
abbrev q39:=H h8
abbrev q3w:=E h8
abbrev q3x:=F h8
abbrev q3y:=G h8
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 s8 ad1 10066329600 255 0 0 4 [] jO dt)&&(a7 jo 25167936 537133056 255 0 0 4 [] jP dv))&&(a7 np 10526720 655360 255 0 0 4 [] jQ dv))&&(a7 ot 10307 135328 mv 2080 2210 7 [] hZ ek))&&((((a7 wv 17179901960 8590000144 511 0 0 4 [] iA ea)&&(a7 pk 17179872323 37580964016 jm km 0x8e38e3 8 [] iB ek))&&(a7 wz 17184071680 2148073472 511 0 0 3 [] iC a5))&&(a7 ko 17850368 101453824 mv 32 34 6 [] iD ed)))&&((((a7 ud 17179880515 37581164720 ga ie 0x238a18a5 10 [] iE ek)&&(a7 ul 17202938944 10066592256 jm km 0x8e38e3 8 [] iF eh))&&(a7 kn vk 262688 va 0 0 7 [] iG eh))&&(a7 ot 10307 135328 mv 2080 2145 6 [] iH dz)))&&((((a7 rn 22020101 335806480 mv 0 0 6 [] iI ej)&&(a7 jg 17201889285 vo jm mw 0x21863 8 [] iJ ej))&&(a7 wu 17202938953 10066592272 ju ie 0x218a5961 10 [] iK eh))&&(a7 jb uu uf gk 32 33 12 [] iL el)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 jb uu uf gk 32 33 12 [fv] iM fg)&&(a7 jb uu uf gk 32 33 12 [fv,ft] iN ff))&&(a7 jb uu uf gk 32 33 12 [fv,ft,fy] iO fk))&&(a7 ai2 19922957 201588736 va 32 32 4 [] iP a5))&&((((a7 sk 16779331 570425504 mv 0 0 5 [] iQ dt)&&(a7 11448363 10526731 921632 ic 2080 2146 7 [] iR dw))&&(a7 gh kl kj ga 32 32 9 [] Qg ee))&&(a7 jh vk aa4 jm 32 32 8 [] Qh eh)))&&((((a7 gh kl kj ga 32 32 9 [fy] Qi eh)&&(a7 gh kl kj ga 32 33 9 [ft,fy] Qj ex))&&(a7 gh kl kj ga 32 32 9 [ft,fy,gc] Qk et))&&(a7 ya 18915328 168562688 mv 0 0 5 [] Ql a5)))&&((((a7 ji 17186201600 10738008064 mv 0 0 5 [] Qm a5)&&(a7 mr 10487883 787104 ic ig 0x8618e38e38e3 8 [] Qo ec))&&(a7 il xc ym ju gq 0x248a49238e2 9 [] Qp eu))&&(a7 il xc ym ju 32 32 9 [fv] Qq ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 mm 26238976 638455808 ic 2080 2145 7 [] Qr du)&&(a7 ob 17185112068 4294967312 255 0 0 4 [] Qs eb))&&(a7 s2 2115 37580964000 mv 0 0 4 [] Qt a5))&&(a7 mu 2138176 791168 mv 2080 2210 7 [] Qw el))&&((((a7 kh 17194552330 45097681584 gx ie 0x238a2963 10 [] Qx ez)&&(a7 xf 3145984 15032910464 va 0 0 3 [] Qy a5))&&(a7 lh 17185136640 6812139520 ic 2080 2208 6 [] Qz a5))&&(a7 ku 17196679168 10066399232 va 0 0 7 [] Ra ei)))&&((((a7 gp ky mq fs 32 32 11 [] Rc fc)&&(a7 kv ac8 ae9 ip ie 0x258a3962 10 [] Rd fb))&&(a7 gp ky mq fs 32 32 11 [fr] Re fb))&&(a7 ab6 ad1 7885291520 4095 32 32 5 [] Rf ee)))&&((((a7 gp ky mq fs ij 0x269a28e38e59a6 11 [fr,fy] Rg er)&&(a7 ns 10487872 aa5 mv 0 0 5 [] Rh es))&&(a7 aa2 10520640 44023812608 ic 32 33 7 [] Ri es))&&(a7 lv 17196679177 10066399248 ic gw 0x8638e38e1 8 [] Rk ea)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a7 af2 17842176 5436084224 32767 32 32 4 [] Rl dt)&&(a7 sw 17192463424 37581951104 ga gw 0x8a28a2922 9 [] Rp dz))&&(a7 pm 25174016 38152310784 0x7ffffff 2080 2145 6 [] Rq ec))&&(a7 rl ad0 aa9 ip gw 0x8a28a4920 9 [] Rr dx))&&((((a7 im uv uh ra 32 33 9 [] Rs er)&&(a7 im uv uh ra 32 33 9 [gg,fq] Ru et))&&(a7 im uv uh ra 32 33 9 [gg,fx,fq] Rv em))&&(a7 gz tx yk ga mw 0x22862 10 [] Ry ex)))&&((((a7 jy 17179878467 3221295248 jm km 0x861861 7 [] Rz a5)&&(a7 jv 17192455233 35433742384 ic mw 0x228a0 7 [] Sa dt))&&(a7 ix yu xo ga ie 0x218a28a1 9 [] Sb dt))&&(a7 kg 26241344 ag8 gx 32 32 9 [] Sc dz)))&&((((a7 gy tw sd ga 32 32 9 [] Sd dz)&&(a7 ib rd ok fz 2080 2080 10 [] Se ed))&&(a7 gy tw sd ga 32 33 9 [] Sf fg))&&(a7 gy tw sd ga 32 33 9 [4032] Sg ew)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a7 gy tw sd ga 32 32 9 [4032,gg] Sh eh)&&(a7 gy tw sd ga gq 0x249218a48e2 9 [4032,gg,fx,fq] Si dw))&&(a7 sg 26216773 604241952 nj km 0x8228a2 7 [] Sj dt))&&(a7 ii uy vn ga ie 0x218628a4 9 [] Sk ef))&&((((a7 ii uy vn ga 32 33 9 [fu,fy] Sl ek)&&(a7 ii uy vn ga 32 32 9 [fr,fu,fy] Sm el))&&(a7 ib rd ok fz 2080 2080 10 [fq] So dy))&&(a7 kg 26241344 ag8 gx gq 0x208e18a4924 9 [] Sp dt)))&&((((a7 gy tw sd ga gw 0x8e08a28e4 9 [] Sq dt)&&(a7 ib rd ok fz 2080 2080 10 [4032,fq] Sr dx))&&(a7 ib rd ok fz 32 32 10 [4032,gg,fq] Ss dw))&&(a7 vp 1073152 790528 511 0 0 3 [] Su eg)))&&((((a7 ib rd ok fz 32 32 10 [4032,gg,fq,ft] Sw eg)&&(a7 af5 11536654 524960 nj 32 32 6 [] Sx a5))&&(a7 we 17194585088 42949870080 ic 32 32 6 [] Sy a5))&&(a7 ii uy vn ga gw 0x8618a2822 8 [] Sz a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((a7 ib rd ok fz 32 32 10 [4032,gg,fq,fu,ft] Tb dz)&&(a7 xx 6333440 436798080 ic 32 32 7 [] Tc ee))&&(a7 ib rd ok fz 32 32 10 [4032,gg,fq,fr,fu,ft] Te ec))&&(a7 ib rd ok fz 32 32 10 [4032,gg,fq,fr,fu,ft,gc] Tf dv))&&((((a7 ib rd ok fz 32 33 10 [4032,gg,fx,fq,fr,fu,ft,gc] Tg dt)&&(a7 lx 17185113415 7516979344 ga ie 0x218a28a2 9 [] Tj ee))&&(a7 sf 26214407 638320672 jm mw 0x218e3 8 [] Tl eg))&&(a7 L0 17193504069 39728709680 ip 32 32 9 [] Tm ej)))&&((((a7 iq tg sy fs ij 0x228a18e18e69a6 11 [] Tn ej)&&(a7 il xc ym ju 32 32 9 [63] To dt))&&(a7 gn ng lk fs 32 32 10 [] Tp ec))&&(a7 kg 26241344 ag8 gx ie 0x21864922 9 [] Tq ef)))&&((((a7 gn ng lk fs 32 32 10 [gc] Tr ej)&&(a7 gn ng lk fs 32 32 10 [63,gc] Ts ef))&&(a7 ti 9461767 921632 ic km 0x8e48e3 8 [] Tt eg))&&(a7 gn ng lk fs 32 33 10 [63,4032,gc] Tu en)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((((a7 gn ng lk fs 32 33 10 [63,4032,gg,gc] Tv eo)&&(a7 gn ng lk fs 32 33 10 [63,4032,gg,fq,gc] Tw eg))&&(a7 gn ng lk fs 32 32 10 [fu,gc] Ty dz))&&(a7 gn ng lk fs 2080 2080 10 [fr,fu,gc] Tz dt))&&((((a7 gn ng lk fs 32 32 10 [fv,fr,fu,gc] Ua ed)&&(a7 gn ng lk fs 32 32 10 [fq,fv,fr,fu,gc] Ub eb))&&(a7 gn ng lk fs 32 32 10 [63,fq,fv,fr,fu,gc] Uc dy))&&(a7 gn ng lk fs 32 32 10 [63,4032,fq,fv,fr,fu,gc] Ud dx)))&&((((a7 gn ng lk fs 32 33 10 [63,4032,gg,fq,fv,fr,fu,gc] Ue dv)&&(a7 jn 17202937865 10066591760 jm 2080 2147 8 [] Ug ei))&&(a7 ny ac9 vo rb 32 32 9 [] Uh eo))&&(a7 iu td th fs 32 32 10 [] Ui eo)))&&((((a7 iu td th fs 32 32 10 [fq] Uj ef)&&(a7 iu td th fs 32 33 10 [4032,fq] Uk ep))&&(a7 iu td th fs 32 33 10 [4032,fq,fw] Ul eg))&&(a7 iu td th fs 32 33 10 [4032,fx,fq,fw] Um ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((a7 ny ac9 vo rb ie 0x21861821 8 [] Un a5)&&(a7 kn vk 262688 va 0 0 5 [] Up a5))&&(a7 gv oe pf fs 32 32 10 [] Us eb))&&(a7 gv oe pf fs 32 32 10 [63] Uu eg))&&((((a7 gv oe pf fs 32 33 10 [63,fx] Uv ep)&&(a7 gv oe pf fs 32 33 10 [63,fx,fw] Uw en))&&(a7 gv oe pf fs 32 32 10 [63,gg,fx,fw] Ux ef))&&(a7 kt ad3 ad6 ga 32 33 8 [] Uy ef)))&&((((a7 kt ad3 ad6 ga 32 33 8 [4032] Uz eg)&&(a7 kt ad3 ad6 ga mw 0x218e3 8 [4032,fx] Va du))&&(a7 7866270 7341326 524944 nj 2080 2274 7 [] Vc ef))&&(a7 zo 17195601166 49392648880 fs 32 32 10 [] Ve ef)))&&((((a7 js yv xt ga 32 32 9 [] Vf er)&&(a7 ai5 17826119 101449856 ic 32 34 7 [] Vg eu))&&(a7 js yv xt ga gw 0x8648e18e2 9 [fq] Vh eu))&&(a7 js yv xt ga 32 33 9 [63,fq] Vi et)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((a7 ag7 16779591 637534368 ic 32 34 7 [] Vj el)&&(a7 js yv xt ga ie 0x218a4921 9 [63,fx,fq] Vk el))&&(a7 aa7 16804167 42513600672 fs 32 32 10 [] Vm dy))&&(a7 ro 17202970633 10066661392 ju ie 0x25861962 10 [] Vo ei))&&((((a7 ia nh nt gj 32 34 13 [] Vp eo)&&(a7 ia nh nt gj 32 34 13 [fq] Vq ep))&&(a7 gm ni oh ga ij 0x208a2924924965 9 [] Vr dx))&&(a7 pg ac6 aa1 gx kd 0x8618a2924924924 9 [] Vs dt)))&&((((a7 wg 17193517056 39728910336 ic mw 0x238a2 7 [] Vt en)&&(a7 ph ac7 aa6 gf kd 0x9238e28a78a79e7 12 [] Vu en))&&(a7 ph ac7 aa6 gf 32 32 12 [fu] Vv dx))&&(a7 ia nh nt gj 32 32 13 [] Vw dx)))&&((((a7 ps 17196664128 5704323072 jm mw 0x23923 8 [] Vx ef)&&(a7 ia nh nt gj 32 33 13 [gg,fq,fw] Vz ef))&&(a7 ia nh nt gj 32 34 13 [4032,gg,fq,fw] Wb eg))&&(a7 ia nh nt gj 32 33 13 [4032,gg,fx,fq,fw] Wc ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((a7 gm ni oh ga 32 33 9 [] Wd eo)&&(a7 gm ni oh ga 32 32 9 [fq] We ef))&&(a7 gm ni oh ga 32 33 9 [4032,gg,fq] Wf ep))&&(a7 wl 10487872 46171685504 nj 32 33 6 [] Wh dv))&&((((a7 wi 17196649539 38419824816 ga gw 0x8a28a38e3 8 [] Wi dt)&&(a7 iw ux ug fs 32 33 10 [] Wj ej))&&(a7 iw ux ug fs 32 33 10 [63] Wk en))&&(a7 it uw ui ip mw 0x228a2 9 [] Wl em)))&&((((a7 it uw ui ip 32 33 9 [fw] Wm er)&&(a7 it uw ui ip 32 33 9 [fq,fw] Wn eu))&&(a7 wn 16787520 38151524480 nj 32 32 6 [] Wo dt))&&(a7 L5 17209232451 38420611248 fs ig 0x8628a4965825 10 [] Wq dt)))&&((((a7 iw ux ug fs 32 33 10 [63,gg,fx] Wr ep)&&(a7 ik rt ry fz 32 32 10 [] Wt eo))&&(a7 ik rt ry fz 32 32 10 [fq] Wu ef))&&(a7 ik rt ry fz 32 32 10 [4032,fq] Wv ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 ik rt ry fz 32 33 10 [63,4032,fq] Ww eg)&&(a7 ik rt ry fz 32 33 10 [63,4032,fx,fq] Wx ep))&&(a7 zx 17210281287 42782687408 la 32 32 11 [] Wz du))&&(a7 rl ad0 aa9 ip gw 0x8e28a18e3 8 [] Xa dt))&&((((a7 gh kl kj ga km 0x8628a2 10 [] Xc fd)&&(a7 gh kl kj ga 32 33 9 [] Xd eu))&&(a7 gh kl kj ga 32 32 9 [] Xf em))&&(a7 gh kl kj ga 32 32 9 [fv] Xg es)))&&((((a7 gh kl kj ga 32 32 9 [fv,fy,gc] Xh fj)&&(a7 jh vk aa4 jm 32 32 6 [] Xi a5))&&(a7 zw 17194552384 aa5 ic 0 0 5 [] Xj a5))&&(a7 mr 10487883 787104 ic mw 0x228a1 7 [] Xk dz)))&&((((a7 gm ni oh ga 32 32 9 [] Xn er)&&(a7 gm ni oh ga 32 32 9 [gg,fq] Xo el))&&(a7 gm ni oh ga 32 33 9 [4032,gg,fq] Xp em))&&(a7 ir tf sx fz 32 32 11 [] Xs fd)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 ir tf sx fz 32 32 11 [63] Xt fg)&&(a7 ir tf sx fz 32 32 11 [63,4032] Xv ew))&&(a7 gh kl kj ga gq 0x258628e5962 10 [] Xw eh))&&(a7 ir tf sx fz 32 32 11 [63,4032,gg] Xx eh))&&((((a7 zz 17210277893 40601124912 ga ig 0x8a29248a2922 9 [] Xy dt)&&(a7 ir tf sx fz gw 0x8618a48a6 11 [63,4032,gg,fx] Xz fj))&&(a7 zq 17194593355 46171886256 la 32 32 12 [] Yb dw))&&(a7 ou 6333515 856720 ga ig 0x9638e59658a4 10 [] Yd ff)))&&((((a7 St 11536717 48318644768 ga 32 32 9 [] Ye es)&&(a7 wq 17186202688 11812016768 ga ie 0x218a2822 8 [] Yg a5))&&(a7 zu 17196649545 44962939440 ga 2080 2146 8 [] Yh ea))&&(a7 zp 17196698957 49325216304 gf 2080 2082 11 [] Yj ea)))&&((((a7 gy tw sd ga km 0x8628e2 10 [] Yn fe)&&(a7 jp vg xq fz 32 32 11 [] Yo eh))&&(a7 jp vg xq fz 32 32 11 [ft] Yp ey))&&(a7 jp vg xq fz 32 32 11 [fr,ft] Yq ex)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 jp vg xq fz 32 32 11 [fr,ft,gc] Yr et)&&(a7 gz tx yk ga 32 32 9 [4032] Ys et))&&(a7 gz tx yk ga 32 32 9 [4032,fx] Yt eu))&&(a7 gz tx yk ga 32 33 9 [] Yu fa))&&((((a7 gz tx yk ga 32 32 9 [] Yv dw)&&(a7 gz tx yk ga 32 32 9 [fr,ft] Yw fi))&&(a7 gz tx yk ga gw 0x8648a38e3 9 [63,4032,gg,fx] Yy dt))&&(a7 ja s5 rz gf 32 33 12 [] Za fk)))&&((((a7 ja s5 rz gf 32 32 12 [4032] Zb fh)&&(a7 ja s5 rz gf 32 33 12 [63,4032] Zc ex))&&(a7 ja s5 rz gf 32 33 12 [63,4032,fx] Zd fe))&&(a7 ja s5 rz gf 32 33 12 [63,4032,gg,fx] Ze fo)))&&((((a7 iv te ts iz 32 33 12 [] Ly ep)&&(a7 iv te ts iz 32 33 12 [fu] Lz fl))&&(a7 iv te ts iz 32 33 12 [fu,fy] Mb ev))&&(a7 iv te ts iz 32 33 12 [fr,fu,fy] Mc em)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 wd 17194582016 44023877632 ic 2080 2209 6 [] Md dt)&&(a7 gv oe pf fs 32 32 10 [] Mf ev))&&(a7 gv oe pf fs 32 33 10 [fr] Mg em))&&(a7 ln 17194585152 44023878144 gx km 0x8a18e2 8 [] Mh dt))&&((((a7 gv oe pf fs gq 0x219259628e4 10 [fv,fr,fu] Mi ea)&&(a7 gp ky mq fs 32 32 10 [] Mj fl))&&(a7 gp ky mq fs 32 32 10 [fy] Mk ev))&&(a7 gp ky mq fs 32 34 10 [fr,fy] Ml ep)))&&((((a7 gp ky mq fs 32 34 10 [fr,fu,fy] Mm em)&&(a7 ik rt ry fz 2080 2080 10 [] Mp ee))&&(a7 je xd xe fz 32 33 10 [gg] Mq ek))&&(a7 je xd xe fz 32 33 10 [4032,gg] Mr ey)))&&((((a7 je xd xe fz 32 32 10 [4032,gg,fx] Ms ev)&&(a7 gl kz ks fz 32 33 10 [] Mv ek))&&(a7 gl kz ks fz 32 32 10 [fr] Mw dy))&&(a7 gl kz ks fz gw 0x8e58a28e5 10 [4032] Mx ey)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 gl kz ks fz 32 32 10 [4032,fr] My dv)&&(a7 gl kz ks fz 32 32 10 [4032,fx] Na ev))&&(a7 gl kz ks fz 32 32 10 [4032,fx,fr] Nb ea))&&(a7 gl kz ks fz 32 32 10 [4032,fx,fw] Nc dw))&&((((a7 gl kz ks fz ie 0x228e38a5 10 [4032,fx,fw,ft] Nd dz)&&(a7 gl kz ks fz 32 33 10 [4032,fx,fw,fr,ft] Nf ee))&&(a7 gl kz ks fz 32 33 10 [4032,fx,fw,fr,ft,fy] Ng ec))&&(a7 gl kz ks fz 32 32 10 [4032,fx,fw,fr,ft,fy,gc] Nh dt)))&&((((a7 gl kz ks fz 32 33 10 [4032,fx,fw,fv,fr,ft,fy,gc] Ni eb)&&(a7 lz 17185113413 5368971280 nj 32 32 7 [] Nl eb))&&(a7 ix yu xo ga ie 0x23922862 9 [4032] Nm eh))&&(a7 ag3 16828736 738333184 jm 32 32 7 [] Nn dw)))&&((((a7 ix yu xo ga km 0x8638e2 9 [4032,fx] No ei)&&(a7 ix yu xo ga 32 33 9 [4032,fx,fq] Np ew))&&(a7 iw ux ug fs 32 32 10 [] Nr dz))&&(a7 iq tg sy fs 32 33 10 [] Ns ek)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 iq tg sy fs 32 33 10 [4032] Nt ey)&&(a7 iq tg sy fs 32 32 10 [4032,fx] Nu ev))&&(a7 iq tg sy fs 32 32 10 [4032,fx,fw] Nv ez))&&(a7 iv te ts iz 32 32 12 [] Nz ed))&&((((a7 aa0 vg 46876463776 yd 32 32 12 [] Oa dv)&&(a7 mi 28313935 ag2 fs km 0x8628a3 9 [] Ob dz))&&(a7 mi 28313935 ag2 fs 32 32 9 [fr] Oc a5))&&(a7 gu me mh gk 2080 2210 11 [] Od ee)))&&((((a7 gu me mh gk 2080 2210 11 [fy] Oe dw)&&(a7 gu me mh gk 2080 2144 11 [ft,fy] Of du))&&(a7 gu me mh gk 2080 2210 11 [fu,ft,fy] Og dt))&&(a7 gu me mh gk 32 33 11 [fv,fu,ft,fy] Oh eb)))&&((((a7 gu me mh gk 32 34 11 [63,fv,fu,ft,fy] Oi dy)&&(a7 gu me mh gk 32 34 11 [63,4032,fv,fu,ft,fy] Oj dx))&&(a7 gu me mh gk 32 33 11 [63,4032,gg,fv,fu,ft,fy] Ok dv))&&(a7 gu me mh gk 32 34 11 [63,4032,gg,fx,fv,fu,ft,fy] Ol ed)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v8:(((((a7 gu me mh gk 32 34 11 [63,4032,gg,fx,fq,fv,fu,ft,fy] Om ea)&&((a7 gr mf mg gf 32 32 11 [] Oo du)&&(a7 gr mf mg gf 2080 2145 11 [fu] Op dz)))&&((a7 gr mf mg gf 2080 2146 11 [fr,fu] Oq dw)&&((a7 po ad4 ad7 fz 32 33 10 [] Os em)&&(a7 po ad4 ad7 fz 32 32 10 [fw] Ot dt))))&&((a7 gr mf mg gf 32 32 11 [fr,fu,ft] Ou dt)&&((a7 gr mf mg gf 32 34 11 [fv,fr,fu,ft] Ov dy)&&(a7 gr mf mg gf 32 33 11 [4032,fv,fr,fu,ft] Ow dx))))&&((((a7 gr mf mg gf 32 32 11 [4032,gg,fv,fr,fu,ft] Ox ea)&&(a7 gr mf mg gf 32 33 11 [4032,gg,fw,fv,fr,fu,ft] Oy dv))&&(a7 gr mf mg gf 32 34 11 [4032,gg,fx,fw,fv,fr,fu,ft] Oz eb))&&(a7 gr mf mg gf 32 34 11 [63,4032,gg,fx,fw,fv,fr,fu,ft] Pa ee)))=AC:=by decide +kernel
lemma s0:U s8 dt 4:=e5 (N (E q53)) a6 (E (E r4))
lemma s1:U mb ee 4:=a3 (N (E q3z)) s0
lemma g7:U nx ea 4:=a3 (O (E q3z)) s1
lemma jR:U rm eb 4:=a3 (N (F q3z)) g7
lemma jS:U rm dy 4:=a3 (O (F q3z)) jR
lemma H6:U jo dv 4:=e5 (O (E q53)) a6 (F (E r4))
lemma E3:U tv dt 4:=a3 (N (G q3z)) H6
lemma Jf:U 2275 dz 4:=a3 (O (G q3z)) E3
lemma S9:U np dv 4:=e5 (N (F q53)) a6 (G (E r4))
lemma jT:U mo dw 4:=a3 (N (H q3z)) S9
lemma x6:U lf du 4:=a3 (O (H q3z)) jT
lemma iS:U yw dz 4:=a3 (N (E q2N)) x6
lemma H4:U ot ek 7:=e5 (O (F q53)) (I (b5 q4v Jf) (I (b5 q4v iS) a6)) (H (E r4))
lemma M2:U 1430 dy 4:=a3 (N (F q2N)) S9
lemma iT:U 1235 dy 4:=a3 (O (F q2N)) M2
lemma iU:U 2275 dy 4:=a3 (N (G q2N)) iT
lemma iV:U wv ea 4:=e5 (N (G q53)) a6 (E (F r4))
lemma iW:U 74898 dy 4:=a3 (O (G q2N)) iV
lemma In:U 99864 dy 4:=a3 (N (H q2N)) iW
lemma S2:U 3640 dw 4:=a3 (O (H q2N)) In
lemma Bc:U 3250 dz 4:=a3 (N (E q2O)) S2
lemma M3:U pk ek 8:=e5 (O (G q53)) (I (b5 q4w iU) (I (b5 q4w iT) (I (b5 q4w jS) (I (b5 q4v Bc) a6)))) (F (F r4))
lemma iX:U yi ek 7:=a3 (N (F q2O)) H4
lemma iY:c8 wz 3:=n5 (N (H q53)) a6 (G (F r4))
lemma Io:c8 vi 3:=d8 (a3 (O (F q2O)) (b8 iY))
lemma S3:c8 vd 3:=d8 (a3 (N (G q2O)) (b8 Io))
lemma iZ:c8 ai3 3:=d8 (a3 (O (G q2O)) (b8 S3))
lemma Bd:c8 ru 3:=d8 (a3 (N (H q2O)) (b8 iZ))
lemma Be:U ko ed 6:=e5 (O (H q53)) (I (b9 4079 Bd) a6) (H (F r4))
lemma Ip:U mn ec 6:=a3 (O (H q2O)) Be
lemma C4:U iy dt 6:=a3 (N (E q3A)) Ip
lemma Iq:U mx dt 6:=a3 (O (E q3A)) C4
lemma jA:U nm dt 6:=a3 (N (F q3A)) Iq
lemma Bf:U ml dw 6:=a3 (O (F q3A)) jA
lemma Bg:U jt dw 6:=a3 (N (G q3A)) Bf
lemma C5:U jd dz 6:=a3 (O (G q3A)) Bg
lemma jB:U lr dz 6:=a3 (N (H q3A)) C5
lemma Ir:U ud ek 10:=e5 (N (E q54)) (I (b5 q4w jS) (I H4 (I M3 (I iX (I (b5 q4v jB) a6))))) (E (G r4))
lemma A8:U ld du 4:=a3 (O (E q3B)) x6
lemma C6:U mt dt 4:=a3 (N (F q3B)) A8
lemma C7:U jo dt 4:=a3 (O (F q3B)) C6
lemma S4:U re dv 4:=a3 (N (G q3B)) C7
lemma Bh:U tn dv 4:=a3 (O (G q3B)) S4
lemma jC:U ua dv 4:=a3 (N (H q3B)) Bh
lemma Bi:U pu ea 4:=a3 (O (H q3B)) g7
lemma M4:U md ea 4:=a3 (N (E q3C)) Bi
lemma Bj:U ae5 ec 4:=a3 (O (E q3C)) M4
lemma H5:U tr dy 4:=a3 (N (F q3C)) Bj
lemma Bk:U vm ed 4:=a3 (O (F q3C)) H5
lemma Bl:U ri ed 4:=a3 (N (G q3C)) Bk
lemma Is:U yj dv 4:=a3 (N (H q3C)) Bl
lemma S5:U vh dv 4:=a3 (O (H q3C)) S2
lemma It:U ul eh 8:=e5 (O (E q54)) (I (b5 q2c jC) (I (b5 q2c (a3 (O (G q3C)) Bl)) (I (b5 q2c Is) (I (b5 q2c S5) a6)))) (F (G r4))
lemma Bm:U kn eh 7:=e5 (N (F q54)) a6 (G (G r4))
lemma Iu:U lj eh 7:=a3 (O (E q9K)) Bm
lemma jD:U nx eb 4:=a3 (N (F q9K)) g7
lemma Bn:U nz dx 4:=a3 (O (F q9K)) jD
lemma Iv:U ot dz 6:=e5 (O (F q54)) (I Jf (I iS a6)) (H (G r4))
lemma Iw:U og ec 6:=a3 (O (G q9K)) Iv
lemma S6:U ma eb 6:=a3 (N (H q9K)) Iw
lemma Ix:U rn ej 6:=e5 (N (G q54)) a6 (E (H r4))
lemma Bo:U jg ej 8:=e5 (O (G q54)) (I (b5 q26 (a3 (N (G q9K)) Bn)) (I (b5 q26 S6) (I Ix a6))) (F (H r4))
lemma jE:U wu eh 10:=e5 (N (H q54)) (I It (I (b5 q4x jT) (I (b5 q2c Is) (I Iu (I (a3 (N (E q2P)) Bo) a6))))) (G (H r4))
lemma Iy:U kp fg 10:=a3 (O (F q2P)) Ir
lemma jF:U ah3 ff 10:=a3 (N (G q2P)) jE
lemma M5:U sk dt 5:=e5 (N (E q55)) a6 (E (F r5))
lemma jG:U ag6 dt 5:=a3 (N (E q3D)) M5
lemma Iz:U af6 dw 5:=a3 (O (E q3D)) jG
lemma E2:U nr du 7:=a3 (N (F q3D)) (e5 (O (E q55)) (I (b9 3583 (d8 (a3 (O (H q2P)) (b8 (n5 (O (H q54)) (I iZ a6) (H (E r5))))))) (I Iz a6)) (F (F r5)))
lemma Ja:U xv du 7:=a3 (O (F q3D)) E2
lemma Jb:U aj2 du 7:=a3 (N (G q3D)) Ja
lemma jH:U lp dv 7:=a3 (O (G q3D)) Jb
lemma jI:U jv dy 7:=a3 (N (H q3D)) jH
lemma jJ:U nf eb 6:=a3 (O (H q3D)) S6
lemma M6:U ji dx 6:=a3 (N (E q3E)) jJ
lemma Jc:U ji ee 6:=a3 (O (E q3E)) M6
lemma Bp:U jk ee 6:=a3 (N (F q3E)) Jc
lemma S7:U kf dt 6:=a3 (O (F q3E)) Bp
lemma Jd:U zm dt 6:=a3 (N (G q3E)) S7
lemma jK:U mj dt 6:=a3 (O (G q3E)) Jd
lemma Bq:U ua dt 4:=a3 (N (H q3E)) E3
lemma Je:U re dt 4:=a3 (O (H q3E)) Bq
lemma jL:U mo dt 4:=a3 (N (E q3F)) x6
lemma jM:U xz dt 4:=a3 (O (E q3F)) jL
lemma M7:U ms dt 4:=a3 (N (F q3F)) Bq
lemma Zg:U ol dt 6:=a3 (O (F q3F)) Jd
lemma qd:a7 rj 27265097 671351328 ic ij 0x218a38e38e38e1 8 [] Qf dt=AC:=by decide +kernel
lemma Zh:U rj dt 8:=e5 (N (F q55)) (I jK (I Je (I C7 (I C6 (I jL (I jM (I M7 (I jG (I Zg a6))))))))) qd
lemma Er:U zk dt 8:=a3 (N (G q3F)) Zh
lemma X9:U tk eb 8:=a3 (O (G q3F)) Er
lemma P8:U tm dw 8:=a3 (N (H q3F)) X9
lemma P9:U nd ee 8:=a3 (O (H q3F)) P8
lemma Zi:U gh ee 9:=e5 (a9 q1L (E (F q2y))) (I P9 a6) (G (F r5))
lemma Zj:U kn ex 7:=a3 (O (E q3G)) Bm
lemma Zk:U ab8 ek 8:=a3 (N (F q3G)) M3
lemma Es:c8 ya 5:=n5 (O (F q55)) a6 (H (G r5))
lemma K4:c8 ko 5:=d8 (a3 (N (G q3G)) (b8 Es))
lemma G6:c8 mx 5:=d8 (a3 (O (G q3G)) (b8 K4))
lemma Et:c8 pl 5:=d8 (a3 (N (H q3G)) (b8 G6))
lemma C0:c8 iy 5:=d8 (a3 (O (H q3G)) (b8 Et))
lemma Q0:c8 ji 5:=n5 (N (G q55)) a6 (E (H r5))
lemma Zl:c8 s6 5:=d8 (a3 (N (E q3a)) (b8 Q0))
lemma Zm:c8 ta 5:=d8 (a3 (O (E q3a)) (b8 Zl))
lemma Eu:c8 ma 5:=d8 (a3 (N (F q3a)) (b8 Zm))
lemma G7:c8 lw 5:=d8 (a3 (O (F q3a)) (b8 Eu))
lemma Ev:U ms dv 4:=a3 (N (G q3a)) Bh
set_option maxHeartbeats 0 in
lemma qe:a7 gh kl kj ga gq 0x219249248e3 9 [fv,ft,fy,gc] Qn dv=AC:=by decide +kernel
lemma Ew:U gh dv 9:=i9 (c5 fy (N (G q2n)) (o6 [] (b5 (N (E q3G)) Zi)) (c4 q5l (c5 ft (N (F q2n)) (b7 (a9 q1L (G (F q2y))) (I (e5 (a9 (N q4y) (F (F q2y))) (I Bm a6) (H (F r5))) a6) (E (G r5))) (c4 (O (F q2n)) (c5 gc (N (E q2n)) (b7 (a9 q1L (H (F q2y))) (I Zj a6) (F (G r5))) (c4 (O (E q2n)) (c5 fv (N (H q3a)) (b7 (a9 q1L (E (G q2y))) (I (a3 (O (F q3G)) Zk) a6) (G (G r5))) (c4 (O (H q3a)) (b7 (a9 q1L (F (G q2y))) (I (b9 4087 C0) (I (b9 4087 G7) (I jC (I S4 (I Ev (I (a3 (O (G q3a)) H6) (I jH a6))))))) qe)))))))))
lemma Ey:U gh dy 9:=a3 (N (H q2n)) Ew
lemma Zn:U 104025 dy 6:=a3 (N (E q3H)) jJ
lemma Y0:U mt ec 4:=a3 (N (F q3H)) C6
lemma Zo:U 10488360 ec 4:=a3 (O (F q3H)) Y0
lemma Zp:U 1235 ee 4:=a3 (N (G q3H)) Bq
lemma Ez:U vj ec 4:=a3 (N (H q3H)) M7
lemma Zq:U ms ec 4:=a3 (O (H q3H)) M7
lemma Fa:U 2275 ec 4:=a3 (N (E q3I)) Zp
lemma Zr:U nq ec 6:=a3 (O (E q3I)) Iw
lemma Fb:U mr ec 8:=e5 (O (G q55)) (I Zo (I (a3 (O (G q3H)) Zp) (I Ez (I Zq (I Fa (I Y0 (I Iw (I Zr a6)))))))) (F (H r5))
lemma Fc:U rj dv 8:=a3 (N (F q3I)) Fb
lemma Zs:U rv dy 8:=a3 (O (F q3I)) Fc
lemma Q1:U ke dt 6:=a3 (N (G q3I)) Zg
lemma Zt:U rn dt 6:=a3 (O (G q3I)) Q1
lemma G8:c8 lq 5:=d8 (a3 (N (H q3I)) (b8 Et))
lemma G9:c8 li 5:=d8 (a3 (O (H q3I)) (b8 G8))
lemma Fd:U lf dt 4:=a3 (O (E q5f)) x6
lemma Zu:U tc eb 4:=a3 (O (F q5f)) S5
lemma Zv:a4 il eu 9 []:=b7 (a9 (O q4y) (G (G q2y))) (I (b5 q4z Zt) (I (b9 4030 G9) (I (b9 4030 (d8 (a3 (N (E q5f)) (b8 G9)))) (I (b5 q4z Fd) (I (b5 q4z (a3 (N (F q5f)) x6)) (I (b5 (O q21) S6) (I (b5 (O q21) Zu) a6))))))) (G (H r5))
lemma K5:U mm du 7:=e5 (N (H q55)) (I (b9 3839 G6) (I (b9 3839 K4) a6)) (E (E r6))
lemma K6:U xu dw 4:=a3 (O (H q5f)) C7
lemma Y1:c8 s2 4:=n5 (N (E q56)) a6 (G (E r6))
set_option maxHeartbeats 0 in
lemma qf:a7 il xc ym ju ig 0x924922924921 9 [fv,fu] Qu eb=AC:=by decide +kernel
lemma Fe:U il eb 9:=i9 (c5 fv (N (H q32)) Zv (c4 q5m (c5 fu (N (G q32)) (b7 (a9 (O q4y) (H (G q2y))) (I Bo a6) (H (H r5))) (c4 (O (G q32)) (b7 (a9 (O q4y) (E (H q2y))) (I (a3 (N (H q5f)) K5) (I (e5 (O (H q55)) a6 (F (E r6))) (I Zu (I (a3 (N (E q32)) K6) (I S6 (I (a3 (O (E q32)) H5) (I (a3 (N (F q32)) H5) (I (b9 4094 (d8 (a3 (O (F q32)) (b8 Y1)))) a6)))))))) qf)))))
set_option maxHeartbeats 0 in
lemma qg:a7 jb uu uf gk ij 0x228a39678a49e7 12 [fv,ft,fy,gc] Qv dy=AC:=by decide +kernel
lemma Zw:U jb dy 12:=i9 (c5 fv (N (E q2K)) (b7 (a9 q3b (E (E q2y))) (I (a3 (N (F q2P)) jE) a6) (H (H r4))) (c4 q5m (c5 ft (N (H q3c)) (b7 (a9 q3b (F (E q2y))) (I Iy a6) (E (E r5))) (c4 (O (H q3c)) (c5 fy (N (G q3c)) (b7 (a9 q3b (G (E q2y))) (I jF a6) (F (E r5))) (c4 (O (G q3c)) (c5 gc (N (F q3c)) (b7 (a9 q3b (H (E q2y))) (I (a3 (O (G q2P)) jF) a6) (G (E r5))) (c4 (O (F q3c)) (b7 (a9 q3b (F (H q2y))) (I In (I (a3 (N (H q2P)) H6) (I jI (I Ey (I (a3 (O (H q2n)) Bk) (I (a3 (O (E q3H)) Zn) (I Zs (I (a3 (N (E q3c)) Fe) (I (a3 (O (E q3c)) Fe) a6))))))))) qg)))))))))
lemma Zx:U 13107250 dz 4:=a3 (N (G q2K)) Bc
lemma Y2:U sj ec 4:=a3 (O (G q2K)) Bj
lemma E1:U nn du 4:=a3 (N (H q2K)) Y2
lemma Y3:U mu el 7:=e5 (O (E q56)) (I (b5 (N q4A) H5) (I (b5 (O q4A) (a3 (O (H q2K)) E1)) a6)) (H (E r6))
lemma Y4:U nv ew 7:=a3 (N (F q2h)) Y3
lemma Q2:U jd ez 7:=a3 (O (F q2h)) Y4
lemma Zy:U kq ez 7:=a3 (N (G q2h)) Q2
lemma Zz:U kh ez 10:=e5 (N (F q56)) (I (b5 q5n (a3 (O (F q2K)) M6)) (I (b5 (O (H q2h)) Zx) (I Zy (I Q2 (I (b5 q5n (a3 (O (G q2h)) M6)) a6))))) (E (F r6))
lemma aA:U pr fl 10:=a3 (N (E q3J)) Zz
lemma aB:c8 jw 5:=d8 (a3 (N (F q3J)) (b8 Q0))
lemma aC:c8 xf 3:=n5 (O (F q56)) a6 (F (F r6))
lemma Ff:c8 yl 3:=d8 (a3 (O (F q3J)) (b8 aC))
lemma Fg:c8 wk 3:=d8 (a3 (N (G q3J)) (b8 Ff))
lemma H0:c8 lh 6:=n5 (N (G q56)) (I aB (I (d8 (a3 (O (G q3J)) (b8 Fg))) a6)) (G (F r6))
lemma Y5:U yr ed 4:=a3 (N (H q3J)) H5
lemma y8:U ku ei 7:=e5 (O (G q56)) a6 (H (F r6))
lemma aD:U py fc 7:=a3 (O (H q3J)) y8
lemma Q3:U jq dt 6:=a3 (N (E q2Q)) C4
lemma aE:U pp dt 6:=a3 (O (E q2Q)) Q3
lemma Fh:U pp ed 6:=a3 (N (F q2Q)) aE
lemma Y6:U jx ed 6:=a3 (O (F q2Q)) Fh
lemma aG:U ut fc 7:=a3 (N (G q2Q)) y8
set_option maxHeartbeats 0 in
lemma qh:a7 kv ac8 ae9 ip gw 0x8a38a3963 10 [] Rb fc=AC:=by decide +kernel
lemma aH:U py fb 7:=a3 (N (H q2Q)) y8
lemma aI:U tq ee 4:=a3 (N (E q2L)) E1
lemma aJ:U sp dt 4:=a3 (N (G q2L)) C6
lemma aK:U ah7 er 8:=a3 (O (E q2M)) It
lemma Fi:U zf du 4:=a3 (N (F q2M)) E1
lemma aL:U tp dt 4:=a3 (O (F q2M)) Fi
lemma aM:U md ed 4:=a3 (N (G q2M)) M4
lemma aO:U tp du 4:=a3 (O (H q2M)) Fi
lemma aP:U rr eo 7:=a3 (N (E q33)) y8
lemma Q4:U vf ei 8:=a3 (O (E q33)) M3
lemma aQ:U ai4 eo 8:=a3 (N (F q33)) Q4
lemma Fj:U nm ed 6:=a3 (O (F q33)) Be
lemma aR:U my ed 6:=a3 (N (G q33)) Fj
lemma aS:U ns es 5:=e5 (O (H q56)) a6 (F (H r6))
set_option maxHeartbeats 0 in
lemma qi:a7 gp ky mq fs gq 0x239229239a6 11 [fv,fr,fy] Rj eo=AC:=by decide +kernel
lemma aT:U mn dv 6:=a3 (N (E q3K)) Ip
lemma Q5:U s7 ea 6:=a3 (O (E q3K)) aT
lemma aU:U ab4 ea 6:=a3 (N (F q3K)) Q5
lemma Q6:U lv ea 8:=e5 (O (E q57)) (I aU (I M4 (I g7 (I Bi (I (a3 (O (F q3K)) M4) (I Q5 a6)))))) (H (H r6))
lemma Y7:U pt ea 8:=a3 (N (G q3K)) Q6
lemma aV:U ly ed 8:=a3 (O (G q3K)) Y7
lemma Fk:U od ed 4:=a3 (N (E q3L)) H6
lemma Fl:U sp ed 4:=a3 (N (F q3L)) Fk
lemma aW:c8 ac5 3:=d8 (a3 (O (G q3L)) (b8 S3))
lemma aX:U jx dt 6:=a3 (N (H q3L)) C4
lemma Y8:U ue dt 4:=a3 (O (H q3L)) E1
lemma aY:U ac0 dt 4:=a3 (N (E q3M)) Y8
set_option maxHeartbeats 0 in
lemma qj:a7 ly 17201905664 5704585216 ic gw 0x8e18e3864 8 [] Rm dt=AC:=by decide +kernel
lemma Q7:U ly dt 8:=e5 (O (F q57)) (I (b9 4031 aW) (I aX (I aY (I aL (I (a3 (O (E q3M)) Iq) (I (e5 (N (F q57)) (I (b9 4031 (d8 (a3 (N (F q3M)) (b8 S3)))) a6) (E (E r7))) a6)))))) qj
lemma aZ:c8 nm 5:=d8 (a3 (N (G q3M)) (b8 Es))
lemma Y9:c8 xy 5:=d8 (a3 (O (G q3M)) (b8 aZ))
lemma A6:c8 jz 5:=d8 (a3 (N (H q3M)) (b8 Q0))
lemma H1:c8 jk 5:=d8 (a3 (O (H q3M)) (b8 A6))
lemma Z0:c8 kk 5:=d8 (a3 (N (E q3N)) (b8 H1))
lemma Fm:c8 wx 3:=d8 (a3 (O (E q3N)) (b8 S3))
lemma Z1:c8 pn 5:=d8 (a3 (N (F q3N)) (b8 H1))
lemma K7:c8 ll 5:=d8 (a3 (O (F q3N)) (b8 Z1))
lemma Z2:c8 kf 5:=d8 (a3 (N (G q3N)) (b8 K7))
lemma K8:c8 jt 5:=d8 (a3 (O (G q3N)) (b8 G8))
lemma bA:c8 jd 5:=d8 (a3 (N (H q3N)) (b8 K8))
lemma bB:c8 lr 5:=d8 (a3 (O (H q3N)) (b8 bA))
lemma H2:c8 jr 5:=d8 (a3 (N (E q3O)) (b8 bB))
lemma Fn:c8 ww 6:=d8 (a3 (O (E q3O)) (b8 H0))
lemma Fo:c8 wo 6:=d8 (a3 (N (F q3O)) (b8 H0))
lemma K9:c8 sc 6:=d8 (a3 (O (F q3O)) (b8 Fo))
lemma Z3:c8 yc 4:=d8 (a3 (N (G q3O)) (b8 Y1))
set_option maxHeartbeats 0 in
lemma qk:a7 gm ni oh ga ij 0x238618a28a4922 8 [] Rn a5=AC:=by decide +kernel
lemma Fp:c8 gm 8:=n5 (a9 q27 (E (F q2z))) (I Z0 (I Fm (I Bd (I Y9 (I Z2 (I H2 (I Fn (I K9 (I (d8 (a3 (O (G q3O)) (b8 Z3))) a6))))))))) qk
abbrev zS:=l8 gp ky Ro ed
abbrev zU:=y7 gp ky mq fs kc
abbrev En:=u0 fs kc ad8 11 [fv,fr,fu,fy] gp zS
abbrev Eh:=En.flatMap (fun s=>q3 gp fs kc 10 (AC,s))
abbrev Ea:=P1 gp ky mq fs kc 10
set_option maxHeartbeats 0 in
lemma qQ:(Eh.take 21).all (Ea)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qR:(Eh.drop 21).all (Ea)=AC:=by decide +kernel
lemma sB:Eh.all (Ea)=AC:=M8 qQ qR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ql:En.all (zU 11)=AC:=T8 gp ky mq fs kc 8 En (by decide +kernel) sB
lemma Fq:U gp ed 11:=i9 (c5 fr (N (G q4B)) (b7 (a9 q28 (H (H q2y))) (I (e5 (a9 q5o (G (H q2y))) (I (b9 3951 H0) (I (b5 q4C Y5) (I (b5 q4C Be) (I aD (I (b5 q4C Y6) (I aG a6)))))) qh) a6) (E (G r6))) (c4 q2o (c5 fy (N (F q4B)) (b7 (a9 q28 (F (E q2z))) (I (e5 (a9 q5o (E (E q2z))) (I aH (I (b5 q4D s1) (I (b5 (N (F q2L)) Y6) (I (a3 (O (H q2Q)) y8) (I (b5 q4D aI) a6))))) (F (G r6))) a6) (G (G r6))) (c4 (O (F q4B)) (c5 fv (N (E q4B)) (b7 (a9 q28 (G (E q2z))) (I (b5 q5p (a3 (O (F q2L)) E1)) (I (b5 q5p aJ) (I (b5 q5q (a3 (O (G q2L)) (e5 (N (H q56)) (I s1 a6) (H (G r6))))) (I (a3 (N (H q2L)) Y3) (I (a3 (O (H q2L)) Q2) (I (a3 (N (E q2M)) Y3) (I aK (I (b5 q5p aL) (I (b5 q5q aM) a6))))))))) (E (H r6))) (c4 (O (E q4B)) (c5 fu (N (H q3O)) (b7 (a9 q28 (H (E q2z))) (I (b5 (N (H q33)) A8) (I (b5 (N (H q33)) aO) (I aP (I (b5 (O (H q33)) Y6) (I aQ (I (b5 (O (H q33)) aR) (I (a3 (O (G q33)) (e5 (N (E q57)) (I aS a6) (G (H r6)))) a6))))))) qi) (c4 (O (H q3O)) (b7 (a9 q28 (F (F q2z))) (I aM (I aV (I (a3 (N (H q3K)) Bk) (I (a3 (O (H q3K)) Bl) (I (a3 (O (E q3L)) Fk) (I (a3 (O (F q3L)) Fl) (I Fk (I Fl (I (a3 (N (G q3L)) Y5) (I Y5 (I Y6 (I Be (I aR (I (a3 (O (F q3M)) Q7) (I (b9 4079 Y9) (I (b9 4079 Fp) (I (b9 4079 Fn) (I (b9 4079 H0) a6)))))))))))))))))) ql)))))))))
lemma bC:U rp dx 8:=a3 (O (H q4B)) Q6
lemma bD:U ah9 dx 8:=a3 (N (E q3P)) bC
lemma Fr:U wy dx 8:=a3 (O (E q3P)) bD
lemma bE:U tr dx 4:=a3 (O (F q3P)) H5
lemma Z4:U jr dz 6:=a3 (N (G q3P)) C5
lemma Fs:U lm dz 6:=a3 (O (G q3P)) Z4
lemma bF:U pl dz 6:=a3 (O (H q3P)) C5
lemma bG:U rg dz 6:=a3 (N (E q3Q)) Z4
lemma bH:U lr dx 6:=a3 (O (F q3Q)) C5
lemma bI:U 9054336 dx 4:=a3 (N (G q3Q)) S5
lemma Ft:U lm dx 6:=a3 (O (G q3Q)) Iq
lemma bJ:U 4793472 dx 4:=a3 (N (H q3Q)) S5
lemma bK:U ab3 dx 4:=a3 (N (E q3R)) jR
lemma Fu:U zg dx 4:=a3 (O (E q3R)) H5
lemma Fv:U sn dv 4:=a3 (N (F q3R)) Y5
lemma bM:U sn dx 4:=a3 (O (F q3R)) Fv
lemma Fw:U os dx 6:=a3 (N (G q3R)) Q5
lemma bN:U pm ec 6:=e5 (O (G q57)) (I Y2 (I Bj a6)) (G (E r7))
lemma bO:U pm dt 6:=a3 (O (G q3R)) bN
lemma bP:U jq er 7:=a3 (O (H q3R)) Zy
lemma qm:a7 im uv uh ra ie 0x228a28e3 10 [] Rt fc=AC:=by decide +kernel
lemma bQ:U im fc 10:=e5 (a9 q3d (H (F q2z))) (I (b5 q4C (a3 (N (E q3S)) Fj)) (I (b5 (N (F q3S)) bF) (I (a3 (O (E q3S)) y8) (I aD (I aG a6))))) qm
lemma bS:U im fi 10:=a3 (O (F q3S)) bQ
lemma Fx:U ut em 7:=a3 (O (G q3S)) y8
lemma Fy:U wj dt 4:=a3 (N (H q3S)) Y8
lemma Fz:U af3 dt 4:=a3 (O (H q3S)) S5
lemma Q8:U vc dt 4:=a3 (N (E q2i)) Fz
lemma Q9:U mb dt 4:=a3 (O (E q2i)) s0
lemma bT:U tq dt 4:=a3 (O (F q2i)) s0
lemma qn:a7 im uv uh ra gq 0x249249248a2 9 [gg,fx,fq,fw] Rw dt=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qo:a7 sv 17209240640 38420811904 pv lc ag1 11 [] Rx dx=AC:=by decide +kernel
lemma Z5:U sv dx 11:=e5 (O (H q57)) (I (a3 (N (F q3P)) Fr) (I bE (I (a3 (O (E q3Q)) (e5 (N (G q57)) (I Fs (I (a3 (N (H q3P)) Bc) (I bF (I Z4 (I bG (I jB a6)))))) (F (E r7)))) (I (a3 (N (F q3Q)) C5) (I bH (I bI (I Ft (I bJ (I (a3 (O (H q3Q)) S2) (I bK (I Fu (I bM (I bD (I (e5 (N (H q57)) (I Fr (I Fu (I bK (I bH (I Fw (I (a3 (N (H q3R)) bO) a6)))))) (H (E r7))) (I (a3 (N (G q3e)) (i9 (c5 fq (N q1V) (b7 (a9 q3d (G (F q2z))) (I bP a6) (E (F r7))) (c4 q3T (c5 gg q5r (o6 [fq] (jN (by decide) (bS))) (c4 (O (E q3e)) (c5 fx q4E (b7 (a9 q3d (E (G q2z))) (I (a3 (N (G q3S)) y8) a6) (F (F r7))) (c4 (O (H q2i)) (c5 fw q3f (b7 (a9 q3d (F (G q2z))) (I Fx a6) (G (F r7))) (c4 (O (G q2i)) (b7 (a9 q3d (G (G q2z))) (I bO (I Q3 (I Fy (I Q8 (I Q9 (I (a3 (N (F q2i)) Y2) (I bT a6))))))) qn))))))))))) a6))))))))))))))) qo
lemma bU:U sq ex 7:=a3 (O (H q3e)) Y4
lemma R0:U jg eg 8:=a3 (N (E q3U)) Bo
lemma Z6:U gz ex 10:=e5 (a9 q2j (H (G q2z))) (I bU (I (a3 (O (E q3U)) R0) (I Zj a6))) (H (F r7))
lemma Ga:c8 yi 5:=d8 (a3 (N (G q3U)) (b8 A6))
lemma C1:c8 jy 7:=n5 (N (E q58)) (I A6 (I Ga (I (d8 (a3 (O (G q3U)) (b8 G9))) (I H2 a6)))) (E (G r7))
lemma Z7:c8 uq 7:=d8 (a3 (N (H q3U)) (b8 C1))
lemma Z8:c8 so 7:=d8 (a3 (O (H q3U)) (b8 Z7))
lemma Z9:c8 se 7:=d8 (a3 (N (E q3V)) (b8 Z8))
lemma Gb:U oj dw 6:=a3 (N (F q3V)) Iv
lemma Gc:U ll dv 6:=a3 (O (F q3V)) Gb
lemma Gd:U mj dv 6:=a3 (N (G q3V)) Gc
lemma Ge:U xb dt 4:=a3 (N (H q3V)) C6
lemma Gf:U jv dt 7:=e5 (O (E q58)) (I C4 (I C6 (I Ge a6))) (F (G r7))
lemma bV:U oq dt 7:=a3 (O (H q3V)) Gf
lemma bW:U ii ee 9:=a3 (N (E q3W)) (e5 (a9 q3g (E (H q2z))) (I (b9 4031 Z9) (I (a3 (O (E q3V)) S7) (I (a3 (O (G q3V)) Gd) (I jA (I bV a6))))) (G (G r7)))
lemma bX:U rp dw 8:=a3 (O (E q3W)) Q7
lemma Aa:U sh dz 8:=a3 (N (F q3W)) bX
lemma bY:U kg ed 9:=a3 (O (F q3W)) (e5 (a9 q5s (F (H q2z))) (I Aa a6) (H (G r7)))
lemma bZ:U gy dz 9:=e5 (a9 q2k (G (H q2z))) (I Aa a6) (E (H r7))
lemma cA:U gy ed 9:=a3 (N (G q3W)) bZ
lemma cB:U ml ew 7:=a3 (N (H q3W)) Y4
lemma H3:c8 mu 5:=d8 (a3 (O (E q3X)) (b8 Es))
lemma cC:U ag5 dw 4:=a3 (N (F q3X)) Fi
lemma Ab:U yz dw 4:=a3 (N (G q3X)) K6
lemma cD:U gy dw 9:=i9 (c5 4032 q5t (b7 (a9 q2k (E (E q2A))) (I (a3 (O (G q3W)) H4) a6) (G (H r7))) (c4 q2p (c5 gg q5u (b7 (a9 q2k (F (E q2A))) (I cB a6) (H (H r7))) (c4 (O (F q22)) (c5 fx q5v (b7 (a9 q2k (G (E q2A))) (I (a3 (O (H q3W)) R0) a6) (E (E r8))) (c4 (O (E q22)) (c5 fq (N (H q3X)) (o6 [4032,gg,fx] (b5 q1W cA)) (c4 (O (H q3X)) (b7 (a9 q2k (H (E q2A))) (I Gb (I (b9 3583 H3) (I cC (I Bf (I (a3 (O (F q3X)) K5) (I Ab (I (a3 (O (G q3X)) E1) a6))))))) (F (E r8)))))))))))
lemma cE:U tv dy 4:=a3 (O (H q22)) M2
lemma L1:U jw eg 6:=a3 (N (E q3Y)) Ix
lemma Gg:U jk ef 6:=a3 (O (E q3Y)) L1
lemma Gh:U kk ef 6:=a3 (N (F q3Y)) L1
lemma Gi:U ld dt 4:=a3 (O (F q3Y)) A8
lemma cF:U sg dt 7:=e5 (N (F q58)) (I C6 (I Gi (I C7 (I Q1 a6)))) (G (E r8))
lemma cG:U lz ee 7:=a3 (N (G q3Y)) cF
lemma Gj:U aj1 eb 7:=a3 (O (G q3Y)) cG
lemma cH:U 95703 dy 7:=a3 (N (H q3Y)) Gj
lemma Gk:U rs dy 7:=a3 (O (H q3Y)) jI
lemma qp:a7 ii uy vn ga gq 0x248618e38e1 9 [fv,fr,fu,fy] Sn dy=AC:=by decide +kernel
lemma Gl:U ii dy 9:=i9 (c5 fu (O (H q2l)) (b7 (a9 q3h (E (F q2A))) (I (b5 q9L cE) (I Gg (I Gh (I (b5 q9L cH) (I (b5 q9L Gk) a6))))) (H (E r8))) (c4 q4F (c5 fy (N (G q3c)) (o6 [fu] (b5 q4G bW)) (c4 (N (H q2l)) (c5 fr (N (G q2l)) (b7 (a9 q3h (F (F q2A))) (I iX a6) (E (F r8))) (c4 (O (G q2l)) (c5 fv (N (E q2K)) (b7 (a9 q3h (G (F q2A))) (I (a3 (N (F q2l)) R0) a6) (F (F r8))) (c4 q5w (b7 (a9 q3h (H (F q2A))) (I Gk (I (b9 4093 H2) (I (b9 4093 A6) (I (b9 4093 Z0) (I (b9 4093 C1) (I cH (I cE a6))))))) qp)))))))))
lemma Ac:U ix dy 9:=a3 (O (E q2R)) Gl
lemma L2:c8 lm 5:=d8 (a3 (N (F q2R)) (b8 H3))
lemma Gm:U si dv 8:=a3 (O (F q2R)) Q6
lemma cI:U ah2 dt 8:=a3 (N (G q2R)) Gm
lemma Ad:U mm dt 8:=a3 (O (G q2R)) cI
lemma Gn:U kg dt 9:=e5 (a9 q5s (F (G q2A))) (I Gi (I C7 (I E3 (I S7 (I bV (I (b9 4031 L2) (I Ad a6))))))) (H (F r8))
lemma cJ:U ah5 dx 9:=a3 (N (H q2R)) Gn
lemma cK:U kg dx 9:=a3 (O (H q2R)) cJ
lemma cL:U mu dt 6:=a3 (N (E q3Z)) Fs
lemma Go:c8 ml 5:=d8 (a3 (N (F q3Z)) (b8 G8))
lemma R1:c8 os 5:=d8 (a3 (O (F q3Z)) (b8 Go))
lemma L3:U vp eg 3:=e5 (O (F q58)) a6 (H (G r8))
lemma cM:U 1835456 eg 3:=a3 (O (G q3Z)) L3
lemma L4:U sr dx 4:=a3 (N (H q3Z)) M2
lemma cN:U ty dx 4:=a3 (O (H q3Z)) L4
lemma Gp:U ty dv 4:=a3 (N (E q5g)) cN
set_option maxHeartbeats 0 in
lemma qq:a7 af4 11594048 922240 rb gw 0x961925921 9 [] Sv eg=AC:=by decide +kernel
lemma cO:U af4 eg 9:=e5 (N (G q58)) (I (b5 q1I E2) (I (b5 q9V Bh) (I cM (I (b5 q9V Gp) (I (b5 q1I Jb) (I L3 a6)))))) qq
lemma Gq:c8 xr 5:=d8 (a3 (O (F q5g)) (b8 Zl))
lemma Gr:c8 nq 5:=d8 (a3 (N (G q5g)) (b8 Gq))
lemma cP:c8 af5 6:=n5 (O (G q58)) (I Gr a6) (F (H r8))
lemma Ae:c8 yx 6:=d8 (a3 (O (G q5g)) (b8 cP))
lemma cQ:c8 we 6:=n5 (N (H q58)) (I G8 a6) (G (H r8))
lemma Gs:c8 lp 6:=d8 (a3 (N (H q5g)) (b8 cQ))
lemma Af:c8 jv 6:=d8 (a3 (O (H q5g)) (b8 Gs))
lemma Ag:c8 ur 6:=d8 (a3 (N (E q4H)) (b8 Af))
lemma cR:c8 ab9 6:=d8 (a3 (O (E q4H)) (b8 Ag))
lemma Gt:c8 wp 6:=d8 (a3 (O (F q4H)) (b8 Ae))
lemma Gu:c8 zn 6:=d8 (a3 (N (G q4H)) (b8 Gt))
lemma cS:c8 ii 8:=n5 (a9 q3h (G (H q2A))) (I H1 (I C1 (I G9 (I Z0 (I (d8 (a3 (N (F q4H)) (b8 cR))) (I (d8 (a3 (O (G q4H)) (b8 Gu))) a6)))))) (H (H r8))
set_option maxHeartbeats 0 in
lemma qr:a7 ib rd ok fz ig 0x8639628a4922 10 [4032,gg,fx,fq,ft] Ta du=AC:=by decide +kernel
lemma Ah:c8 mj 5:=d8 (a3 (O (E q40)) (b8 K7))
lemma Ai:c8 oj 5:=d8 (a3 (N (F q40)) (b8 Ah))
lemma cT:c8 5059795 7:=d8 (a3 (O (F q40)) (b8 C1))
lemma cU:c8 yp 7:=d8 (a3 (N (G q40)) (b8 cT))
lemma Gv:c8 oi 7:=d8 (a3 (O (G q40)) (b8 cU))
lemma cV:U ru dt 4:=a3 (O (H q40)) Fz
lemma Gw:U 174720 ec 4:=a3 (N (E q41)) cV
lemma cW:U yq ee 6:=a3 (O (E q41)) Jc
lemma Gx:U xx ee 7:=e5 (O (H q58)) (I cW a6) (F (E r9))
lemma Gy:U zd ec 7:=a3 (N (F q41)) Gx
lemma cX:U rq eb 4:=a3 (O (F q41)) M7
lemma Gz:U tn dw 4:=a3 (N (G q41)) cX
lemma cY:U np ec 4:=a3 (O (G q41)) Gz
set_option maxHeartbeats 0 in
lemma qs:a7 gy tw sd ga kd 0x9219249248618e3 9 [] Td ec=AC:=by decide +kernel
lemma Ha:U gy ec 9:=e5 (a9 q2k (F (E q2B))) (I (b9 2047 Ai) (I (b9 2047 R1) (I (b9 2047 Z9) (I (b9 2047 Gv) (I (a3 (N (H q40)) S9) (I Y2 (I Bj (I Gw (I Gy (I cY a6)))))))))) qs
lemma cZ:U gy dv 9:=a3 (N (H q41)) Ha
lemma Hb:c8 wt 6:=d8 (a3 (O (H q41)) (b8 H0))
lemma dB:c8 ai1 6:=d8 (a3 (N (E q42)) (b8 Hb))
lemma Hc:c8 ze 4:=d8 (a3 (O (E q42)) (b8 Y1))
lemma dC:c8 ag9 4:=d8 (a3 (O (F q42)) (b8 Z3))
lemma Hd:c8 xw 5:=d8 (a3 (O (G q42)) (b8 A6))
lemma dD:c8 ab0 3:=d8 (a3 (N (H q42)) (b8 Ff))
lemma dE:c8 kq 5:=d8 (a3 (O (H q42)) (b8 C0))
lemma Aj:c8 og 5:=d8 (a3 (N (E q4I)) (b8 A6))
lemma Ak:c8 uj 6:=d8 (a3 (O (E q4I)) (b8 K9))
set_option maxHeartbeats 0 in
lemma qt:a7 mz ad2 ab1 gx nl 0x249218628a29228a2 8 [] Th a5=AC:=by decide +kernel
lemma He:c8 mz 8:=n5 (N (E q59)) (I Hd (I bA (I A6 (I dD (I C0 (I dE (I Aj (I Af (I Ak (I (d8 (a3 (N (F q4I)) (b8 Io))) (I (d8 (a3 (O (F q4I)) (b8 Io))) a6))))))))))) qt
lemma R2:c8 kh 8:=d8 (a3 (N (G q4I)) (b8 He))
set_option maxHeartbeats 0 in
lemma qu:a7 ib rd ok fz ai7 ai6 10 [4032,gg,fx,fq,fv,fr,fu,ft,gc] Ti a5=AC:=by decide +kernel
lemma dF:c8 ib 10:=d8 (i9 (c5 fq q5x (b7 (a9 q23 (H (H q2z))) (I bY (I cA a6)) (F (H r7))) (c4 q3T (c5 4032 q3i (b7 (a9 q23 (E (G q2A))) (I (a3 (N (H q22)) cD) (I Ac a6)) (G (F r8))) (c4 q4J (c5 gg q4K (b7 (a9 q23 (H (G q2A))) (I cK (I (a3 (N (G q3Z)) (e5 (a9 q2k (G (G q2A))) (I C7 (I (b9 4031 L2) (I jK (I cL (I (a3 (O (E q3Z)) Ad) (I (b9 4031 R1) a6)))))) (E (G r8)))) a6)) (F (G r8))) (c4 (O (F q1T)) (c5 ft q4L (b7 (a9 q23 (E (H q2A))) (I cD a6) (G (G r8))) (c4 (O (E q1T)) (c5 fu q4M (c5 fx q1X (b7 (a9 q23 (F (H q2A))) (I cO a6) (E (H r8))) (c4 (N (E q40)) (b7 (a9 q23 (H (H q2A))) (I K5 (I (b9 3839 K4) (I (b9 3839 Z2) (I E2 (I Jb (I A8 (I (b9 3839 Ae) (I (b9 3839 (d8 (a3 (N (H q4H)) (b8 cS)))) a6)))))))) qr))) (c4 (O (H q24)) (c5 fr q3j (b7 (a9 q23 (E (E q2B))) (I bZ a6) (E (E r9))) (c4 (O (G q24)) (c5 gc q5y (b7 (a9 q23 (G (E q2B))) (I Ha a6) (G (E r9))) (c4 (O (F q24)) (c5 fx q3k (b7 (a9 q23 (H (E q2B))) (I cZ a6) (H (E r9))) (c4 (O (E q24)) (c5 fv q2q (b7 (a9 q23 (E (F q2B))) (I Ad a6) (E (F r9))) (c4 (O (H q4I)) (b7 (a9 q23 (F (F q2B))) (I (b8 dB) (I (b8 Ae) (I (b8 Gv) (I (b8 Ai) (I (b8 (d8 (a3 (N (F q42)) (b8 Hc)))) (I (b8 dC) (I (b8 Z2) (I (b8 (d8 (a3 (N (G q42)) (b8 aC)))) (I (b8 Go) (I (b8 H3) (I (b8 G6) (I (b8 L2) (I (b8 Z9) (I (b8 (d8 (a3 (O (G q4I)) (b8 R2)))) a6)))))))))))))) qu))))))))))))))))))))
lemma dG:c8 ah1 10:=d8 (a3 (O (H q1T)) (b8 dF))
lemma dH:U lv ee 8:=a3 (N (E q43)) Q7
lemma dI:U jz ee 6:=a3 (O (E q43)) Bp
lemma dJ:U lx ee 9:=e5 (O (E q59)) (I (a3 (N (F q43)) dI) (I (a3 (O (F q43)) Bp) (I Bp (I dI (I cG a6))))) (F (F r9))
lemma dK:U lu ee 9:=a3 (N (G q43)) dJ
abbrev Qa:=l8 d4 jl Tk ee
abbrev zV:=y7 d4 jl kr gb gw
abbrev q1t:List g9:=[⟨0,CD 0x9259e3925 (g2 Qa),Qa⟩]
lemma qv:q1t.all (zV 14)=AC:=by decide +kernel
lemma Al:U rf eb 4:=a3 (N (H q43)) cN
lemma dL:U lu eb 9:=a3 (N (E q44)) dK
lemma Am:U lx eb 9:=a3 (O (E q44)) dL
lemma dM:U 10226151 eb 7:=a3 (N (F q44)) Gj
lemma Hf:U rf dv 4:=a3 (O (F q44)) Al
lemma dN:U ke dv 6:=a3 (N (G q44)) Gc
lemma Hg:U sf eg 8:=e5 (N (F q59)) (I (b5 q1I E1) (I (b5 q9V Hf) (I (b5 q9V dN) a6))) (G (F r9))
lemma Hh:U wf en 8:=a3 (O (G q44)) Hg
lemma dP:U zy ej 8:=a3 (N (H q44)) Hh
lemma dQ:U ss ej 8:=a3 (O (H q44)) dP
lemma Hi:U wh ej 8:=a3 (N (E q5h)) dQ
lemma dR:U iq ej 11:=e5 (a9 q5i (H (F q2B))) (I (b5 q26 (a3 (O (G q43)) C6)) (I (b5 q26 (a3 (O (H q43)) Al)) (I (b5 q26 Al) (I (b5 q26 Gj) (I (b5 q26 Am) (I (b5 q26 dM) (I (e5 (O (F q59)) (I Hi a6) (H (F r9))) (I dP (I dQ a6))))))))) (E (G r9))
lemma dS:U ki ec 9:=a3 (N (G q5h)) (i9 (c5 63 q5z Zv (c4 q5A (b7 (a9 (O q4y) (E (G q2B))) (I Q7 a6) (F (G r9))))))
lemma dT:U kf ef 6:=a3 (O (G q5h)) L1
lemma C2:U kx du 4:=a3 (N (H q5h)) A8
lemma dU:U kg ef 9:=e5 (a9 q5s (G (G q2B))) (I dT (I (b5 q1Y A8) (I (b5 q9L (a3 (O (H q5h)) C2)) (I (b5 q1Y E2) (I (b5 q9L (a3 (N (E q4N)) E2)) a6))))) (H (G r9))
lemma Hj:U ti eg 8:=e5 (N (G q59)) (I (b5 q9V Hf) (I (b5 q9V Gp) (I L3 (I (b5 q9V (a3 (O (F q4N)) Bh)) a6)))) (G (H r9))
lemma Hk:U nr en 8:=a3 (N (G q4N)) Hj
lemma R3:U pe du 4:=a3 (O (G q4N)) A8
lemma R4:U yo du 5:=a3 (N (H q4N)) Iz
lemma dV:U 5591061 du 5:=a3 (O (H q4N)) R4
lemma An:U ae7 du 5:=a3 (N (E q1Z)) dV
lemma dW:U wc du 4:=a3 (O (E q1Z)) x6
set_option maxHeartbeats 0 in
lemma qw:a7 gn ng lk fs ig 0x9259259658a2 10 [63,4032,gg,fx,fq,gc] Tx du=AC:=by decide +kernel
lemma Hl:U il dv 9:=a3 (O (G q4O)) Fe
lemma dX:U ki dy 9:=a3 (N (H q4O)) Hl
lemma dY:U ki eb 9:=a3 (O (H q4O)) dX
lemma dZ:c8 sg 6:=d8 (a3 (N (E q45)) (b8 Gu))
lemma Hm:c8 oq 6:=d8 (a3 (O (E q45)) (b8 Af))
lemma Hn:c8 xm 7:=d8 (a3 (N (F q45)) (b8 C1))
lemma Ao:c8 ke 5:=d8 (a3 (O (F q45)) (b8 K7))
lemma eA:c8 sq 5:=d8 (a3 (O (G q45)) (b8 C0))
lemma eB:c8 ah0 4:=d8 (a3 (N (H q45)) (b8 Z3))
set_option maxHeartbeats 0 in
lemma qx:a7 gn ng lk fs lc af9 10 [63,4032,gg,fx,fq,fv,fr,fu,gc] Uf a5=AC:=by decide +kernel
lemma Ap:c8 gn 10:=d8 (i9 (c5 gc q5y (b7 (a9 q1E (F (G q2B))) (I dS a6) (G (G r9))) (c4 (N (E q46)) (c5 fu q4M (c5 63 q2e (b7 (a9 q1E (H (G q2B))) (I (a3 (N (F q4N)) dU) a6) (E (H r9))) (c4 (N (F q4O)) (c5 4032 q2s (b7 (a9 q1E (E (H q2B))) (I dU a6) (F (H r9))) (c4 (N (E q4O)) (c5 gg q3l (b7 (a9 q1E (F (H q2B))) (I Hk a6) (H (H r9))) (c4 (N (H q1Z)) (c5 fq q3m (b7 (a9 q1E (G (H q2B))) (I aQ a6) (E (E t0))) (c4 (N (G q1Z)) (c5 fx q1X (b7 (a9 q1E (H (H q2B))) (I Hg a6) (F (E t0))) (c4 (N (F q1Z)) (b7 (a9 q1E (E (E q2C))) (I K5 (I E2 (I x6 (I A8 (I R3 (I An (I dW (I R4 a6)))))))) qw))))))))))) (c4 (O (H q2S)) (c5 fr q3j (b7 (a9 q1E (F (E q2C))) (I (a3 (O (F q4O)) dS) a6) (G (E t0))) (c4 (N (H q2S)) (c5 fv q2q (b7 (a9 q1E (G (E q2C))) (I Gn (I (a3 (N (G q4O)) Gn) a6)) (H (E t0))) (c4 (O (G q2S)) (c5 fq q5x (b7 (a9 q1E (H (E q2C))) (I bY a6) (E (F t0))) (c4 (N (G q2S)) (c5 63 q4P (b7 (a9 q1E (E (F q2C))) (I dY a6) (F (F t0))) (c4 (O (F q2S)) (c5 4032 q3i (b7 (a9 q1E (F (F q2C))) (I dX a6) (G (F t0))) (c4 (O (E q2S)) (c5 gg q4K (b7 (a9 q1E (G (F q2C))) (I cK a6) (H (F t0))) (c4 (N (E q2S)) (c5 fx q3k (b7 (a9 q1E (H (F q2C))) (I Gm a6) (E (G t0))) (c4 (O (H q45)) (b7 (a9 q1E (E (G q2C))) (I (b8 dZ) (I (b8 Gu) (I (b8 Hm) (I (b8 Hn) (I (b8 Z3) (I (b8 Z2) (I (b8 Ao) (I (b8 L2) (I (b8 G6) (I (b8 K4) (I (b8 (d8 (a3 (N (G q45)) (b8 Hm)))) (I (b8 eA) (I (b8 dC) (I (b8 Hc) (I (b8 eB) a6))))))))))))))) qx))))))))))))))))))))
lemma eC:U mo ed 4:=a3 (O (E q46)) Fl
lemma C3:U jn ei 8:=e5 (O (G q59)) (I (b5 q1W eC) (I (b5 q1W Fh) a6)) (F (G t0))
lemma eD:U ny eo 9:=e5 (N (H q59)) (I (a3 (N (F q46)) C3) a6) (G (G t0))
lemma eE:U jg ep 8:=a3 (N (G q46)) C3
lemma eF:c8 jn 7:=d8 (a3 (O (G q46)) (b8 Z8))
lemma L6:c8 jg 7:=d8 (a3 (N (H q46)) (b8 eF))
lemma eG:c8 lz 6:=d8 (a3 (O (H q46)) (b8 Gt))
lemma eH:c8 ny 8:=n5 (O (H q59)) (I Ag (I L6 (I cR (I eG (I (d8 (a3 (N (E q47)) (b8 dZ))) a6))))) (E (E t1))
lemma Aq:U ob du 4:=a3 (O (E q47)) C2
lemma eI:c8 ab7 6:=d8 (a3 (N (F q47)) (b8 Ak))
lemma eJ:U sr dv 4:=a3 (O (F q47)) L4
lemma eK:c8 rg 5:=d8 (a3 (N (G q47)) (b8 H3))
set_option maxHeartbeats 0 in
lemma qy:a7 jf ad5 af1 gx mw 0x228e1 8 [] Uo dv=AC:=by decide +kernel
lemma Ho:U lg du 8:=a3 (O (G q47)) (e5 (a9 q5B (G (H q2C))) (I (b9 4087 eI) (I eJ (I (b9 4087 eK) a6))) qy)
lemma R5:c8 nf 5:=d8 (a3 (N (E q48)) (b8 A6))
lemma Ar:c8 kn 5:=n5 (N (E q5a)) a6 (F (E t1))
lemma Hp:c8 lj 5:=d8 (a3 (O (E q48)) (b8 Ar))
lemma As:c8 uo 4:=d8 (a3 (N (F q48)) (b8 eB))
lemma eL:c8 ah8 4:=d8 (a3 (O (F q48)) (b8 As))
lemma Hq:c8 xg 4:=d8 (a3 (N (G q48)) (b8 eL))
set_option maxHeartbeats 0 in
lemma qz:a7 s3 17187210573 13958906384 ip ig 0x8618a28e28a2 8 [] Uq a5=AC:=by decide +kernel
lemma At:c8 s3 8:=n5 (O (E q5a)) (I G7 (I R5 (I Hp (I Hq (I Z1 (I Eu (I Gt (I eG a6)))))))) qz
lemma Hr:c8 zi 8:=d8 (a3 (O (G q48)) (b8 At))
set_option maxHeartbeats 0 in
lemma q10:a7 iu td th fs ig 0x8618619658a1 10 [63,4032,fx,fq,fw] Ur du=AC:=by decide +kernel
lemma eM:U iu du 10:=i9 (c5 fq q3m (b7 (a9 q2T (F (G q2C))) (I eD a6) (H (G t0))) (c4 q3T (c5 4032 q2s (b7 (a9 q2T (G (G q2C))) (I (a3 (O (F q46)) cO) a6) (E (H t0))) (c4 q4J (c5 fw q2f (b7 (a9 q2T (H (G q2C))) (I eE a6) (F (H t0))) (c4 (O (E q4Q)) (c5 fx q1X (b7 (a9 q2T (E (H q2C))) (I R0 a6) (G (H t0))) (c4 (O (H q48)) (c5 63 q2e (b7 (a9 q2T (F (H q2C))) (I Bo a6) (H (H t0))) (c4 (N (H q48)) (b7 (a9 q2T (H (H q2C))) (I (b9 3839 eH) (I (b9 3839 L6) (I Aq (I x6 (I (a3 (N (H q47)) Ho) (I (a3 (O (H q47)) Ho) (I (b9 3839 Hr) (I (b9 3839 At) a6)))))))) q10)))))))))))
lemma R6:U oa du 4:=a3 (N (F q4Q)) C2
set_option maxHeartbeats 0 in
lemma q11:a7 jf ad5 af1 gx gq 0x219248e5962 9 [] Ut eg=AC:=by decide +kernel
lemma eN:U jf eg 9:=e5 (a9 q5B (F (E q2D))) (I L1 (I cM (I L3 (I (b5 q1I An) (I (b5 q9V eJ) (I (b5 q1I R6) (I (b5 q1I Ja) a6))))))) q11
lemma eO:U ac1 ep 8:=a3 (O (F q4Q)) Q4
lemma Hs:c8 wr 8:=d8 (a3 (O (G q4Q)) (b8 R2))
lemma Ht:c8 pr 8:=d8 (a3 (N (H q4Q)) (b8 Hs))
lemma eP:c8 7989120 6:=d8 (a3 (O (H q4Q)) (b8 Ae))
lemma eQ:U lx du 8:=a3 (O (E q4R)) (i9 (c5 4032 q2s (b7 (a9 q5C (G (F q2D))) (I Gh a6) (H (F t1))) (c4 q2p (c5 fx q1X (b7 (a9 q5C (H (F q2D))) (I L1 a6) (E (G t1))) (c4 q2t (b7 (a9 q5C (E (G q2D))) (I R6 (I C2 (I (b9 3839 eP) a6))) (F (G t1))))))))
set_option maxHeartbeats 0 in
lemma q12:a7 gv oe pf fs gw 0x8619248a1 10 [63,4032,gg,fx,fw] Vb du=AC:=by decide +kernel
lemma Au:U gv du 10:=i9 (c5 63 q2e (o6 [] (b5 q26 (e5 (a9 q2d (E (E q2D))) (I Am a6) (G (E t1))))) (c4 q5A (c5 fx q1X (b7 (a9 q2d (G (E q2D))) (I eN a6) (H (E t1))) (c4 (O (G q4R)) (c5 fw q2f (b7 (a9 q2d (H (E q2D))) (I eO a6) (E (F t1))) (c4 (N (G q4R)) (c5 gg q3l (b7 (a9 q2d (E (F q2D))) (I (a3 (N (G q4Q)) Hk) a6) (F (F t1))) (c4 (O (F q4R)) (c5 4032 q2s (b7 (a9 q2d (F (F q2D))) (I (b5 q9L Gl) a6) (G (F t1))) (c4 (N (F q4R)) (b7 (a9 q2d (F (G q2D))) (I (b9 3839 Ht) (I Ja (I An (I dV (I (b9 3839 cS) (I eQ a6)))))) q12)))))))))))
lemma eR:U 1820 dy 4:=a3 (O (H q4R)) M2
lemma eS:U 9850880 en 3:=a3 (N (E q49)) L3
lemma eT:U 3670912 ef 3:=a3 (O (E q49)) eS
set_option maxHeartbeats 0 in
lemma q13:a7 lu 17187210510 15032910480 ga gw 0x862964922 9 [] Vd ef=AC:=by decide +kernel
lemma Av:c8 mn 5:=d8 (a3 (O (G q49)) (b8 K4))
set_option maxHeartbeats 0 in
lemma q14:a7 js yv xt ga gw 0x8e3922923 9 [63,4032,fx,fq] Vl dt=AC:=by decide +kernel
lemma eU:U ah6 dy 9:=a3 (N (G q2U)) (i9 (c5 fq (N q1V) (b7 (a9 q3n (G (G q2D))) (I (a3 (N (G q49)) It) a6) (E (H t1))) (c4 q3T (c5 63 q5z (b7 (a9 q3n (H (G q2D))) (I (b5 q4z Q1) (I (b9 4030 Av) (I (b5 (O q21) dM) (I (b5 q4z M5) (I (b5 q4z C6) (I (e5 (O (G q5a)) (I (b5 q4z Fd) a6) (F (H t1))) a6)))))) (G (H t1))) (c4 (O (F q2U)) (c5 fx q4E (b7 (a9 q3n (E (H q2D))) (I (a3 (N (H q49)) H4) a6) (H (H t1))) (c4 (N (F q2U)) (c5 4032 q4S (b7 (a9 q3n (F (H q2D))) (I (b5 (O q4A) cF) (I (b5 (O q4A) C7) (I (b5 (O q4A) Gi) (I (a3 (O (H q49)) L1) (I (e5 (N (H q5a)) (I (b5 (N q4A) iU) a6) (E (E t4))) a6))))) (F (E t4))) (c4 (O (E q2U)) (b7 (a9 q3n (G (H q2D))) (I (b9 4031 Av) (I Fd (I Q1 (I C7 (I (b9 4031 Aj) (I M5 a6)))))) q14))))))))))
abbrev Qb:=l8 d4 jl Vn ef
abbrev zW:=y7 d4 jl kr gb gq
abbrev q1u:List g9:=[⟨0,CD 0x238e49238e3 (g2 Qb),Qb⟩]
lemma q15:q1u.all (zW 14)=AC:=by decide +kernel
lemma R7:U ro ei 10:=e5 (N (E q5b)) (I y8 (I (b5 q1W Bk) (I C3 (I Q4 (I (b5 q1W eC) a6))))) (H (E t4))
lemma Hu:U il ep 10:=a3 (N (H q2U)) R7
lemma eV:U il eo 10:=a3 (N (E q4a)) R7
lemma eW:U tu dx 4:=a3 (N (F q4a)) M4
lemma eX:U 91520 dx 4:=a3 (N (G q4a)) L4
lemma eY:U jw dx 6:=a3 (O (H q4a)) M6
lemma eZ:U kk dx 6:=a3 (N (E q4b)) eY
lemma Hv:U gm dx 9:=e5 (a9 q27 (G (E q2E))) (I (b9 4091 Fm) (I (b9 4091 Bd) (I Bn (I eX (I eW (I (a3 (O (G q4a)) M2) (I (a3 (N (H q4a)) S7) (I eZ (I Fr a6))))))))) (G (F t4))
lemma Hw:U od dt 4:=a3 (O (E q4b)) Ge
lemma fB:U L8 dt 7:=a3 (N (G q4b)) Gf
lemma fC:U pg dt 9:=e5 (O (E q5b)) (I Fy (I Q8 (I Je (I Hw (I aJ (I (a3 (N (F q4b)) Q8) (I aE (I Jd (I (a3 (O (F q4b)) Gx) (I fB a6)))))))))) (H (F t4))
lemma fD:U lg ee 9:=a3 (O (G q4b)) fC
lemma R8:U su du 4:=a3 (O (H q4b)) Is
lemma fE:U wg en 7:=e5 (N (F q5b)) (I (b5 q5D R6) (I (b5 q5D R8) (I eS a6))) (E (G t4))
lemma Hx:U ps ef 8:=e5 (O (G q5b)) (I (b5 q1Y C2) (I (a3 (O (F q3o)) L3) (I (b5 q1Y R3) a6))) (E (H t4))
lemma fF:U lg ef 9:=a3 (N (G q3o)) eN
lemma q16:a7 ab5 17196672327 7885361296 fz ij 0x218628649239a6 11 [] Vy ef=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q17:a7 oo 26238983 638455840 gx nl 0x229659658e19249a1 10 [] Wa eg=AC:=by decide +kernel
lemma Hy:U oo eg 10:=e5 (O (H q5b)) (I Hg (I (b9 3831 S3) (I (b9 3831 G6) (I (b5 q1I R4) (I Hj (I (b5 q9V dN) (I (b5 q1I E1) (I (b5 q9V Gp) (I (b5 q1I x6) (I (b5 q9V Hf) (I (b5 q1I K5) a6))))))))))) q17
lemma fG:U ac2 du 4:=a3 (O (G q3o)) R8
lemma fH:U rr ep 7:=a3 (O (H q3o)) y8
set_option maxHeartbeats 0 in
lemma q18:a7 gm ni oh ga gw 0x9248a2924 9 [4032,gg,fq,fw] Wg du=AC:=by decide +kernel
lemma fI:U gm du 9:=i9 (c5 fq q3m (b7 (a9 q27 (H (F q2E))) (I aP a6) (E (E t5))) (c4 q3T (c5 4032 q2s (b7 (a9 q27 (E (G q2E))) (I Hx a6) (F (E t5))) (c4 q4J (c5 gg q3l (o6 [4032,fq] (b5 q1O Hv)) (c4 (O (F q1T)) (c5 fw q2f (b7 (a9 q27 (F (G q2E))) (I fH a6) (G (E t5))) (c4 (N (E q34)) (b7 (a9 q27 (G (G q2E))) (I C2 (I R3 (I (b9 3839 Fn) (I (b9 3839 K9) (I fG (I aO a6)))))) q18)))))))))
lemma fJ:U wl dv 6:=e5 (N (E q5c)) (I S4 a6) (H (E t5))
lemma fK:U af0 du 6:=a3 (O (E q34)) fJ
lemma fL:U wi dt 8:=e5 (O (E q5c)) (I Y8 (I Hw (I Q9 (I (b9 4031 A6) (I M5 (I (a3 (O (F q34)) M5) a6)))))) (E (F t5))
lemma fM:U zv dw 8:=a3 (N (G q34)) fL
lemma fN:U F2 du 8:=a3 (O (G q34)) fM
lemma fP:U ac3 ea 6:=a3 (N (H q34)) Q5
lemma fQ:U wn dt 6:=e5 (N (F q5c)) (I (b9 4031 R1) a6) (G (G t5))
lemma q19:a7 it uw ui ip ij 0x229249248a2923 9 [63,fq,fw] Wp dt=AC:=by decide +kernel
lemma Hz:U it dt 9:=i9 (c5 fw q3f (b7 (a9 q3p (F (H q2E))) (I (b5 (O (H q34)) C4) (I (b5 (O (H q34)) Q3) (I (b5 (N (E q35)) fP) a6))) (H (F t5))) (c4 (O (G q35)) (c5 fq (N q1V) (b7 (a9 q3p (G (H q2E))) (I bP a6) (E (G t5))) (c4 (N (G q35)) (c5 63 q5z (b7 (a9 q3p (H (H q2E))) (I (a3 (O (E q35)) Q2) a6) (F (G t5))) (c4 (O (F q35)) (b7 (a9 q3p (E (E q2F))) (I (b9 4031 Av) (I Fz (I Q3 (I C4 (I Q8 (I bT (I Q9 (I Fy (I (a3 (N (F q35)) fQ) a6))))))))) q19)))))))
lemma fR:U 4457553 dt 4:=a3 (N (H q35)) S9
lemma fS:U ti du 7:=a3 (N (E q4c)) E2
set_option maxHeartbeats 0 in
lemma q1a:a7 iw ux ug fs ig 0x8a2961965924 10 [63,gg,fx,fw] Ws du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1b:a7 ik rt ry fz gq 0x218e1962963 10 [63,4032,fx,fq,fw] Wy du=AC:=by decide +kernel
lemma fT:c8 ah4 10:=d8 (a3 (N (E q4d)) (b8 Ap))
lemma fU:U ai0 dt 4:=a3 (O (E q4d)) s0
lemma fV:c8 aa8 4:=d8 (a3 (O (F q4d)) (b8 As))
def Qc:List J:=[⟨55,0x1ffffffff000000000000007fff,0x80c0100200600c0600400400600600000000020010800004401863,0x1ffffffff00000000000000679c,0x80c0100200600c06004004006007ffffffff02001080000440679c,0x80c0100200600c0600400400600600000000020010800004400000,vz,0,vz,0x40041041041040040000000041000001041000⟩,⟨3520,0x1fffffffffffe0000000000000000007fff8000,0x1010020040080100000000000000000200001000000000088888080,0x1fffffffffffe00000000000000000077770000,0x10100200400801001fffffffffffe002000010000000000f7770080,0x1010020040080100000000000000000200001000000000080000080,vx,0,vx,0x40041001000000040041040040041000000001⟩,⟨0x37000,0x1ffffe0000000000000000000000000007ff80000000,0x60600c0180700000001801803801801c0380604042101c711010004,0x1ffffe00000000000000000000000000063880000000,0x60600c018071ffffe01801803801801c03806040421063891010004,0x60600c0180700000001801803801801c03806040421000011010004,vs,0,vs,0x1040041041001041041041000001041001041⟩,⟨0xdc0000,0x3fffffffe00000000000000000000000000003fff80000000000,0x1808000000000060080600600c0020060040080008c6180800020108,0x3fffffffe0000000000000000000000000000339e00000000000,0x18083fffffffe060080600600c002006004008000b39e00800020108,0x1808000000000060080600600c002006004008000800000800020108,vv,0,vv,0x1041041040041041001001001041041040000⟩,⟨0x37000000,0x7fc00000000000000000000000000000000001fc00000000000000,0xe0000700e0380380703803807003c0380380f008f108221022102200,0x7fc000000000000000000000000000000000010c00000000000000,0xe07fc700e0380380703803807003c0380380f0090d08221022102200,0xe0000700e0380380703803807003c0380380f0080108221022102200,vt,0,vt,0x1041000001041041040000000040040041001⟩,⟨0xdc0000000,0xff800000000000000000000000000000000000fe0000000000000000,0x70380f01c01c0381c03c03801c01c01c0700f10200442040244410,0xff8000000000000000000000000000000000000e0000000000000000,0xfff0380f01c01c0381c03c03801c01c01c07000f0200442040244410,0x70380f01c01c0381c03c03801c01c01c0700010200442040244410,yf,0,yf,0x41001041041040001040041041000000000040⟩,⟨0x41041041,0x7fc0000000000000000000001ffe000007ff01fc0000000007801f,0xa000841084104208842842884800042444800110c4208410007001c,0x7fc0000000000000000000001ffe000007ff00f000000000008003,0xa7fc8410841042088428428849ffe42444fff10f042084100008003,0xa000841084104208842842884800042444800100042084100000000,vw,0,vw,0x1041041041041040041000000041041041041⟩,⟨0x82082082,0x3fe000000000000001ff800000000003f800007e0,0x31191122248888d0008c08c11804608c200119201084103888888780,0x3fe000000000000001ff800000000000700000060,0x31191122248888d3fe8c08c11804608c3ff919201084100708888060,0x31191122248888d0008c08c11804608c200119201084100008888000,vy,0,vy,0x40041041000001041041000000001000000000⟩,⟨0x410410410,0xff80000ffe00000000003ffc00000000000000fe000f800003c00000,0x24490001221042221400021210a108110420e4009808203400821,0xff80000ffe00000000003ffc00000000000000f00006000000800000,0xff82449ffe12210422217ffc21210a10811042f04006008200800821,0x24490001221042221400021210a10811042004000008200000821,vu,0,vu,0x1041041040040001040041041000000000040⟩,⟨gw,0x3ff00000000001ffc000000000000000000003f000007c000000,0x84c480089324520a4400221642521521122484808330010474001042,0x3ff00000000001ffc000000000000000000000c0000008000000,0x84c4bff89324520a45ffe216425215211224848080c0010408001042,0x84c480089324520a4400221642521521122484808000010400001042,ye,0,ye,0x41001040041001040001000000000041000000⟩]
set_option maxHeartbeats 0 in
lemma rI:Qc=l8 ia nh Xb du:=by decide +kernel
abbrev zX:=y7 ia nh nt gj jc
abbrev Eo:=u0 gj jc vr 13 [63,4032,gg,fx,fq,fw] ia Qc
abbrev G4:=Eo.flatMap (fun s=>q3 ia gj jc 12 (AC,s))
abbrev G1:=P1 ia nh nt gj jc 12
set_option maxHeartbeats 0 in
lemma qS:(G4.take 4).all (G1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qT:((G4.drop 4).take 5).all (G1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qU:((G4.drop 9).take 3).all (G1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qV:((G4.drop 12).take 5).all (G1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qW:((G4.drop 17).take 11).all (G1)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qX:(G4.drop 28).all (G1)=AC:=by decide +kernel
lemma sC:G4.all (G1)=AC:=M8 qS (m3 qT (m3 qU (m3 qV (m3 qW qX))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1c:Eo.all (zX 13)=AC:=T8 ia nh nt gj jc 10 Eo (by decide +kernel) sC
lemma q72:a4 ia du 13 [fq,fw]:=c5 gg q3l (o6 [fq,fw] (b5 q1O (e5 (a9 q2u (H (E q2E))) (I (i9 (c5 fu (N (F q3o)) (b7 (O (F q5b)) (I (b5 q1O eW) (I (b5 q1O Bn) (I (b5 q1O L4) (I (b5 q1O cJ) (I (b5 q1O (a3 (O (F q4a)) L4)) (I (b5 q1O Hv) (I (b5 q1O (a3 (N (H q4b)) fD)) (I Hk (I Hh (I fE a6)))))))))) (F (G t4))) (c4 q4F (b7 (N (G q5b)) (I Z5 a6) (G (G t4)))))) a6) (H (G t4))))) (c4 (O (H q4d)) (c5 4032 q2s (b7 (a9 q2u (E (F q2E))) (I (e5 (N (H q5b)) (I (b5 q1Y C2) (I (b5 q1Y R3) (I (b5 q9L Gk) (I Gh (I dT (I (b5 q9L Gl) (I Hx (I (b5 q9L eU) (I fF a6))))))))) q16) a6) (F (H t4))) (c4 (N (H q4d)) (c5 fx q1X (b7 (a9 q2u (F (F q2E))) (I Hy a6) (G (H t4))) (c4 (O (G q4d)) (c5 63 q2e (b7 (a9 q2u (G (F q2E))) (I dR a6) (H (H t4))) (c4 (N (G q4d)) (lJ rI (a9 q2u (F (G q2F))) (I R3 (I fG (I dW (I x6 (I R4 (I (b9 3839 G6) (I An (I A8 (I Aq (I (a3 (N (H q3o)) C2) (I R6 (I C2 (I E2 (I fI (I (b9 3839 H0) (I (b9 3839 Ap) (I K5 (I (b9 3839 L6) (I (a3 (N (F q34)) fK) (I fN (I Au (I (i9 (c5 63 q2e (b7 (a9 q3q (H (G q2E))) (I Hi a6) (F (F t5))) (c4 q5A (c5 gg q3l (b7 (a9 q3q (E (H q2E))) (I Hh a6) (G (F t5))) (c4 (N (G q4c)) (c5 fx q1X (o6 [63,gg] (b5 q9V (a3 (O (H q35)) (e5 (O (F q5c)) (I C7 (I Hz (I Ge (I fR (I M5 (I Gf (I fB (I fL a6)))))))) (H (G t5)))))) (c4 (O (F q4c)) (c5 fw q2f (b7 (a9 q3q (F (E q2F))) (I eO a6) (E (H t5))) (c4 (N (F q4c)) (b7 (a9 q3q (G (E q2F))) (I (b9 3839 G9) (I R4 (I R6 (I Aq (I fN (I R8 (I (a3 (O (E q4c)) fS) (I fS a6)))))))) q1a)))))))))) (I (e5 (N (G q5c)) (I (i9 (c5 fq q3m (b7 (a9 q2v (H (E q2F))) (I eD a6) (F (H t5))) (c4 q3T (c5 4032 q2s (b7 (a9 q2v (E (F q2F))) (I fF a6) (G (H t5))) (c4 q4J (c5 63 q2e (b7 (a9 q2v (F (F q2F))) (I (b5 q26 Am) a6) (H (H t5))) (c4 (O (H q4c)) (c5 fx q1X (b7 (a9 q2v (G (F q2F))) (I R0 a6) (E (E q5))) (c4 (N (H q4c)) (c5 fw q2f (b7 (a9 q2v (H (F q2F))) (I eE a6) (F (E q5))) (c4 (O (G q4c)) (b7 (a9 q2v (E (G q2F))) (I (b9 3839 Ag) (I Aq (I (b9 3839 L6) (I x6 (I eQ (I fK (I Ho a6))))))) q1b)))))))))))) a6) (G (E q5))) (I (b9 3839 fT) (I (a3 (N (F q4d)) (e5 (O (G q5c)) (I Q9 (I fU (I fQ (I (b9 4031 R1) (I (b9 4031 H2) (I Hw a6)))))) (H (E q5)))) (I (b9 3839 fV) a6)))))))))))))))))))))))))) q1c))))))))
lemma fW:U ia du 13:=i9 (c5 fq q3m (b7 (a9 q2u (E (E q2E))) (I eV a6) (E (F t4))) (c4 q3T (c5 fw q2f (b7 (a9 q2u (F (E q2E))) (I Hu a6) (F (F t4))) (c4 (N (E q4e)) q72))))
lemma fX:U lj ff 7:=a3 (N (G q4e)) Iu
lemma Ia:U lj fd 7:=a3 (O (G q4e)) fX
lemma Ib:U gh fd 10:=e5 (a9 q1L (G (G q2F))) (I (a3 (N (H q4e)) Ia) (I Ia (I (a3 (O (H q4e)) Y4) (I (a3 (N (E q4f)) Hi) a6)))) (E (F q5))
lemma fY:U gz el 10:=a3 (O (F q4f)) Z6
lemma fZ:U oc em 10:=a3 (O (G q4f)) R7
lemma gA:U ki et 10:=a3 (O (E q3r)) R7
lemma q1d:a7 jh vk aa4 jm 32 34 8 [] Xe es=AC:=by decide +kernel
lemma Aw:U jh es 8:=e5 (a9 (N q4y) (E (H q2F))) (I aS a6) q1d
lemma gB:U jh fj 8:=a3 (O (H q3r)) Aw
lemma Ax:c8 jh 6:=n5 (a9 (N q4y) (E (E q2G))) (I Ar a6) (F (G q5))
lemma Ay:U mr dz 7:=e5 (O (H q5c)) (I (b9 3967 Aj) (I (a3 (N (E q4g)) M7) (I Jf a6))) (H (G q5))
lemma Ic:U tk dz 7:=a3 (O (E q4g)) Ay
lemma gC:U nd ea 7:=a3 (N (F q4g)) Ic
lemma Id:c8 wm 4:=d8 (a3 (O (F q4g)) (b8 Y1))
lemma gD:c8 aa3 4:=d8 (a3 (N (G q4g)) (b8 Id))
lemma Ie:c8 ns 4:=d8 (a3 (O (G q4g)) (b8 gD))
set_option maxHeartbeats 0 in
lemma q1e:a7 gh kl kj ga ig 0x9218e28e38e3 9 [fv,ft,fy,gc] Xl ea=AC:=by decide +kernel
lemma gE:U gh ea 9:=i9 (c5 fv q4T (b7 (a9 q1L (F (H q2F))) (I (a3 (O (G q3r)) Aw) a6) (G (F q5))) (c4 q5m (c5 gc (N (F q2m)) (b7 (a9 q1L (G (H q2F))) (I Aw a6) (H (F q5))) (c4 (O (F q2m)) (c5 fy q5E (o6 [fv,gc] (b5 (N (H q3r)) Zi)) (c4 (O (E q2m)) (c5 ft (N (H q4g)) (b7 (a9 q1L (H (H q2F))) (I gB a6) (E (G q5))) (c4 (O (H q4g)) (b7 (a9 q1L (F (E q2G))) (I (b9 4063 C0) (I (b9 4063 G7) (I (b9 4063 R5) (I (b9 4063 K8) (I (b9 4063 Ax) (I (b9 4063 (n5 (N (H q5c)) a6 (G (G q5)))) (I gC (I (b9 4063 Ie) a6)))))))) q1e)))))))))
set_option maxHeartbeats 0 in
lemma q1f:a7 gh kl kj ga gq 0x229249238e2 9 [63,4032,fx,fw] Xm dt=AC:=by decide +kernel
lemma If:U gh dt 9:=i9 (c5 63 q5z (b7 (a9 q1L (H (G q2F))) (I (a3 (O (F q3r)) Ia) a6) (F (F q5))) (c4 q5A (c5 4032 q4S (o6 [63] (b5 (N q4A) Ey)) (c4 (O (H q2m)) (c5 fx q4E (o6 [63,4032] (b5 (N (G q3r)) Ew)) (c4 (N (H q2m)) (c5 fw q3f (o6 [63,4032,fx] (b5 (N (E q35)) gE)) (c4 (O (G q2m)) (b7 (a9 q1L (G (E q2G))) (I (b9 4031 Ax) (I (b9 4031 R5) (I (b9 4031 G7) (I M7 (I fR (I Bq (I C4 a6))))))) q1f)))))))))
set_option maxHeartbeats 0 in
lemma q1g:a7 gm ni oh ga gq 0x249248a48e3 9 [4032,gg,fq,fw] Xq dt=AC:=by decide +kernel
lemma gF:U gm dt 9:=i9 (c5 fq (N q1V) (b7 (a9 q27 (H (E q2G))) (I aK a6) (E (H q5))) (c4 q3T (c5 gg q5r (o6 [fq] (b5 (N (E q3s)) Hv)) (c4 (O (E q3e)) (c5 4032 q4S (b7 (a9 q27 (E (F q2G))) (I (a3 (O (E q3s)) Hx) a6) (F (H q5))) (c4 (O (F q3s)) (c5 fw q3f (b7 (a9 q27 (F (F q2G))) (I Fx a6) (G (H q5))) (c4 (N (E q34)) (b7 (a9 q27 (G (F q2G))) (I (b9 4031 H2) (I (b9 4031 Y9) (I Q9 (I S7 (I (a3 (N (F q3s)) A8) (I fU (I cV a6))))))) q1g)))))))))
abbrev Qd:=l8 d4 jl Xr dt
abbrev zY:=y7 d4 jl kr gb gw
abbrev q1v:List g9:=[⟨0,CD 0x925965964 (g2 Qd),Qd⟩]
lemma q1h:q1v.all (zY 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1i:a7 jf ad5 af1 gx ij 0x228a28e3965965 10 [] Xu fa=AC:=by decide +kernel
lemma gG:U ln ew 10:=a3 (O (F q4U)) (e5 (a9 q5B (G (G q2G))) (I (b5 q20 L4) (I (b5 q20 bE) (I (b5 q20 bJ) (I (b5 q20 eX) (I (b5 q20 eY) (I (b5 q20 eZ) (I (a3 (O (H q3s)) Q2) (I (a3 (N (E q4U)) Y3) (I (a3 (O (E q4U)) fE) a6))))))))) q1i)
lemma gH:U gh eh 10:=e5 (a9 q1L (E (H q2G))) (I Bm (I (b5 q2c S4) (I (b5 q2c Ev) (I (a3 (N (G q4U)) Ix) (I Iu (I (a3 (O (G q4U)) Hj) (I (b5 q4x K6) a6))))))) (G (E q6))
lemma gI:U rq dw 4:=a3 (N (H q4U)) K6
lemma gJ:U kp dw 9:=a3 (N (E q4V)) (e5 (N (E q5d)) (I C4 (I aY (I Zt (I aX (I Y8 (I Q8 (I Q1 (I Q3 a6)))))))) (E (F q6)))
lemma gK:U ln dw 9:=a3 (O (E q4V)) fC
lemma gL:U rv dw 8:=a3 (N (G q4V)) P8
lemma gM:U gh dw 9:=a3 (O (G q4V)) If
lemma gN:U s9 ee 4:=a3 (O (E q4h)) S9
set_option maxHeartbeats 0 in
lemma q1j:a7 ir tf sx fz zb za 11 [63,4032,gg,fx,fw] Ya dw=AC:=by decide +kernel
lemma gO:U ir dw 11:=i9 (c5 63 (N (F q4i)) (b7 (a9 q2V (E (G q2G))) (I Ib a6) (H (H q5))) (c4 q5A (c5 4032 q5t (b7 (a9 q2V (F (G q2G))) (I Iy a6) (E (E q6))) (c4 (O (H q2m)) (c5 gg q5u (b7 (a9 q2V (H (G q2G))) (I gG a6) (F (E q6))) (c4 (O (E q4i)) (c5 fx q5v (b7 (a9 q2V (F (H q2G))) (I gH a6) (H (E q6))) (c4 (N (E q4i)) (c5 fw (N (H q4h)) (b7 (a9 q2V (G (H q2G))) (I (b5 q2w gI) (I gB (I (b5 q2w Bg) (I (a3 (O (H q4U)) Q4) (I (b5 q2w gJ) (I (b5 q2w gK) a6)))))) (F (F q6))) (c4 (O (H q4h)) (b7 (a9 q2V (H (H q2G))) (I Ab (I (a3 (O (F q4V)) S2) (I gL (I gJ (I (b9 3583 Z7) (I Bg (I gK (I gM (I K6 (I (a3 (N (H q4V)) R8) (I (a3 (O (H q4V)) R8) (I gI (I (a3 (N (E q4h)) K6) (I (a3 (N (F q4h)) gN) (I (a3 (O (F q4h)) x6) (I Iz (I (a3 (N (G q4h)) Bg) (I (a3 (O (G q4h)) Iv) (I P8 (I fM a6)))))))))))))))))))) q1j)))))))))))
lemma Az:c8 xn 8:=d8 (a3 (O (E q2W)) (b8 Hr))
set_option maxHeartbeats 0 in
lemma q1k:a7 mi 28313935 ag2 fs ij 0x268a38e29a69a6 11 [] Yc fh=AC:=by decide +kernel
lemma gP:U mi fh 11:=e5 (a9 q5F (E (E q2H))) (I (b5 q5G Fa) (I (b5 q5G Ez) (I (b5 q5G Y0) (I (b5 (O (H q2W)) (a3 (N (E q2W)) Al)) (I (b9 2046 Az) (I (a3 (N (F q2W)) H4) (I (a3 (O (F q2W)) H4) (I (a3 (N (G q2W)) Q4) (I (b5 (O (H q2W)) (a3 (O (G q2W)) jD)) a6))))))))) q1k
lemma gQ:U gz fk 10:=a3 (N (G q4j)) (e5 (N (F q5d)) (I (b9 3069 eK) (I fX (I (b5 q4W In) (I (b5 q4W iW) (I (b5 q4G (a3 (O (E q4j)) S2)) (I (b5 q4G cW) (I (b5 q4W (a3 (N (F q4j)) Zn)) (I (b5 q4G (a3 (O (F q4j)) Gw)) a6)))))))) (H (F q6)))
lemma gR:U si ec 8:=a3 (N (H q4j)) Aa
lemma gS:c8 jq 5:=d8 (a3 (O (H q4j)) (b8 C0))
set_option maxHeartbeats 0 in
lemma q1l:a7 it uw ui ip ie 0x228a38e3 9 [] Yf es=AC:=by decide +kernel
lemma gT:c8 nv 5:=d8 (a3 (N (G q2X)) (b8 G8))
lemma gU:c8 wq 8:=n5 (N (G q5d)) (I Q0 (I cU (I H2 (I gT (I Hb a6))))) (F (G q6))
lemma Ig:c8 kp 8:=d8 (a3 (O (G q2X)) (b8 gU))
set_option maxHeartbeats 0 in
lemma q1m:a7 zr 17196682313 44963140144 pv gq 0x218e1864923 10 [] Yi ea=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1n:a7 rk 17194593280 45097878144 gx km 0x8e3863 9 [] Yk es=AC:=by decide +kernel
lemma gV:U rk es 9:=e5 (N (E q5e)) (I (b9 2015 Et) (I (b5 q5H (a3 (O (H q2X)) Gy)) (I (b9 2015 bB) (I (b9 2015 G8) a6)))) q1n
lemma gW:c8 ab2 6:=d8 (a3 (O (E q4k)) (b8 K9))
abbrev Qe:=l8 d4 jl Yl es
abbrev zZ:=y7 d4 jl kr gb gq
abbrev q1w:List g9:=[⟨0,CD 0x279248a4925 (g2 Qe),Qe⟩]
lemma q1o:q1w.all (zZ 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1p:a7 zj 23110720 437064320 ga ie 0x22961922 10 [] Ym fb=AC:=by decide +kernel
lemma gX:U zj fb 10:=e5 (O (E q5e)) (I aH (I (b9 3055 Y9) (I (a3 (N (F q4k)) C3) (I (b5 q4D aI) (I (b5 q4D Gx) a6))))) q1p
lemma gY:U gy fo 10:=a3 (O (F q4k)) gX
lemma gZ:U ve fe 7:=a3 (O (G q4k)) y8
lemma hD:U gy fe 10:=e5 (a9 q2k (H (E q2H))) (I gZ (I (b5 q2g Fw) (I (a3 (N (H q4k)) H4) (I (a3 (O (H q4k)) C3) a6)))) (E (H q6))
lemma hE:U gy ey 10:=a3 (O (F q4X)) gX
lemma hH:U yw dy 4:=a3 (O (G q4X)) E3
lemma hI:U xz dv 4:=a3 (N (H q4X)) hH
lemma hJ:U mr eb 8:=a3 (O (F q4l)) X9
lemma Ih:c8 ol 5:=d8 (a3 (N (E q4m)) (b8 Ao))
lemma hM:c8 ot 5:=d8 (a3 (O (E q4m)) (b8 Ih))
lemma hP:U 6922240 dv 4:=a3 (N (F q4m)) gN
lemma q1q:a7 gz tx yk ga gq 0x218a49238e2 9 [fv,fr,ft] Yx dx=AC:=by decide +kernel
lemma Ii:U gz dx 9:=i9 (c5 fr (N (F q3t)) (b7 (a9 q2j (G (G q2H))) (I (a3 (N (G q4l)) bU) a6) (H (E q7))) (c4 q2o (c5 ft (N (E q3t)) (o6 [fr] (b5 (O (G q4l)) (e5 (a9 q2j (H (G q2H))) (I gL a6) (E (F q7))))) (c4 (O (E q3t)) (c5 fv (N (H q4m)) (b7 (a9 q2j (E (H q2H))) (I (a3 (N (H q4l)) C3) a6) (F (F q7))) (c4 (O (H q4m)) (b7 (a9 q2j (F (H q2H))) (I (a3 (O (H q4l)) M6) (I (b9 4091 hM) (I (b9 4091 Ai) (I (a3 (O (F q4m)) hP) (I (a3 (N (G q4m)) hH) (I Ft (I (a3 (O (G q4m)) gC) a6))))))) q1q)))))))
lemma Ij:c8 vq 5:=d8 (a3 (O (F q3t)) (b8 Ga))
lemma hQ:U gz dt 9:=i9 (c5 4032 q4S (o6 [] (jN (by decide) (fY))) (c4 q2p (c5 fx q4E (b7 (a9 q2j (E (G q2H))) (I (a3 (N (F q4l)) C3) a6) (F (E q7))) (c4 q2t (c5 63 q5z (b7 (a9 q2j (F (G q2H))) (I (b5 (O q21) hJ) a6) (G (E q7))) (c4 (O (G q3t)) (c5 gg q5r (o6 [63,4032,fx] (b5 (N (E q3s)) Ii)) (c4 (N (G q3t)) (b7 (a9 q2j (G (H q2H))) (I (b9 4031 L2) (I (b9 4031 Ai) (I (b9 4031 Ij) (I cL (I jM (I (b9 4031 Hn) a6)))))) (G (F q7)))))))))))
lemma hU:U gz dv 9:=a3 (N (H q3t)) hQ
set_option maxHeartbeats 0 in
lemma q1r:a7 jp vg xq fz lc ag0 11 [fv,fr,ft,gc] Yz dv=AC:=by decide +kernel
lemma hV:U jp dv 11:=i9 (c5 ft (N (F q2n)) (b7 (a9 q5I (E (F q2H))) (I (a3 (N (F q4X)) Hy) a6) (F (H q6))) (c4 (O (F q3u)) (c5 fr (O (E q3u)) (b7 (a9 q5I (F (F q2H))) (I hE a6) (G (H q6))) (c4 (N (F q3u)) (c5 gc (N (E q2n)) (b7 (a9 q5I (G (F q2H))) (I Z6 a6) (H (H q6))) (c4 (N (E q3u)) (c5 fv (N (H q3a)) (b7 (a9 q5I (H (F q2H))) (I gA a6) (E (E q7))) (c4 (O (H q3t)) (b7 (a9 q5I (H (H q2H))) (I Ev (I S4 (I Gm (I (b9 4087 L2) (I cZ (I (a3 (N (G q4X)) H6) (I hI (I (a3 (O (H q4X)) Fv) (I (a3 (N (E q4l)) Bi) (I Fv (I H6 (I (a3 (O (E q4l)) Gd) (I aT (I Fc (I hU a6))))))))))))))) q1r)))))))))
lemma hW:U sq ec 6:=a3 (N (F q4Y)) Fs
abbrev zT:=l8 ja s5 Zf ec
abbrev qa:=y7 ja s5 rz gf jj
abbrev Ep:=u0 gf jj yg 12 [63,4032,gg,fx,fq] ja zT
abbrev X7:=Ep.flatMap (fun s=>q3 ja gf jj 11 (AC,s))
abbrev X3:=P1 ja s5 rz gf jj 11
set_option maxHeartbeats 0 in
lemma qY:(X7.take 5).all (X3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qZ:((X7.drop 5).take 10).all (X3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rA:(X7.drop 15).all (X3)=AC:=by decide +kernel
lemma sD:X7.all (X3)=AC:=M8 qY (m3 qZ rA)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1s:Ep.all (qa 12)=AC:=T8 ja s5 rz gf jj 9 Ep (by decide +kernel) sD
set_option maxHeartbeats 0 in
lemma rL:a7 ki 25176131 571347104 ju ig 0x8e38e2965964 10 [] Ma fe=AC:=by decide +kernel
lemma Pe:U nz ea 4:=a3 (O (H q4n)) Bn
lemma Pf:U tb ea 4:=a3 (E q4o) hI
lemma Pg:U ac4 ea 4:=a3 (N (F q4o)) iV
lemma Ph:U li ea 6:=a3 (O (F q4o)) aU
lemma Pi:U wd dt 6:=e5 (O (F q5e)) (I (b9 4031 As) (I (b9 4031 Fg) a6)) (E (E q8))
set_option maxHeartbeats 0 in
lemma rM:a7 pg ac6 aa1 gx ie 0x248a58e2 9 [] Me ei=AC:=by decide +kernel
lemma Ec:U jf ev 9:=a3 (N (E q36)) (e5 (N (G q5e)) (I (b5 q1W Fh) (I (b9 3567 Ah) (I (b9 3567 (d8 (a3 (O (G q4o)) (b8 Fg)))) (I (b5 (O (H q4o)) (a3 (N (H q4o)) Pi)) (I (b5 q1W Bl) a6))))) rM)
lemma Pj:U jy em 8:=a3 (O (E q36)) C3
lemma Pk:c8 6657600 5:=d8 (a3 (N (G q36)) (b8 Ga))
lemma Pl:U jf ea 8:=a3 (O (G q36)) (e5 (O (G q5e)) (I (b9 4031 Pk) (I Je (I Pi (I (b9 4031 gT) a6)))) (H (E q8)))
lemma Pm:U gv ea 10:=i9 (c5 fr q37 (b7 (a9 q2d (G (G q2I))) (I Ec a6) (F (E q8))) (c4 q2o (c5 fv q4T (b7 (a9 q2d (H (G q2I))) (I Pj a6) (G (E q8))) (c4 (E q5j) (c5 fu q5J (o6 [fv,fr] (b5 (N (F q36)) Au)) (c4 (O (H q36)) (b7 (a9 q2d (E (H q2I))) (I (b9 4063 Eu) (I Ph (I (b9 4063 C1) (I Pg (I (a3 (O (F q36)) H6) (I (b9 4063 H1) (I Pl a6))))))) (E (F q8)))))))))
lemma Pn:c8 my 5:=d8 (a3 (O (G q5j)) (b8 G6))
set_option maxHeartbeats 0 in
lemma rN:a7 kv ac8 ae9 ip ij 0x218a49248a1922 8 [] Mn a5=AC:=by decide +kernel
lemma Po:c8 kv 8:=n5 (a9 q5o (F (E q2J))) (I K4 (I Bd (I H0 (I (d8 (a3 (N (G q5j)) (b8 gS))) (I Fm (I iY (I aW (I Pn (I eI a6))))))))) rN
set_option maxHeartbeats 0 in
lemma rO:a7 gp ky mq fs kd 0x8659659219238e1 10 [fv,fr,fu,fy] Mo ea=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rP:a7 je xd xe fz ie 0x259248e3 10 [4032,gg,fx,fw] Mt dz=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rQ:a7 iv te ts iz 0x820820820820820820 0x8618639679e49639e7 12 [fv,fr,fu,fy] Mu ea=AC:=by decide +kernel
lemma uL:a4 iv ea 12 []:=c5 fu q5J (b7 (a9 q2Z (G (F q2I))) (I Hu a6) (E (H q7))) (c4 q4F (c5 fy q5E (b7 (a9 q2Z (H (F q2I))) (I aA a6) (F (H q7))) (c4 (N (H q2l)) (c5 fr q37 (b7 (a9 q2Z (E (G q2I))) (I (a3 (N (H q4n)) (e5 (N (F q5e)) (I (b9 2043 hM) (I (b5 q2g Fu) (I (b5 q2g bM) (I (b5 q2g bI) (I gZ (I (b5 q2g Ft) (I (b5 q2g Fw) (I (b5 (O (G q4n)) hW) a6)))))))) rL)) a6) (G (H q7))) (c4 (O (G q2l)) (c5 fv q4T (b7 (a9 q2Z (F (G q2I))) (I fZ a6) (H (H q7))) (c4 q5w (b7 (a9 q2Z (E (G q2J))) (I Pe (I Bi (I Y7 (I (b9 4063 K9) (I (b9 4063 C1) (I Pf (I Pg (I Ph (I (a3 (N (G q4o)) Q6) (I Pm (I (i9 (c5 fy q5E (b7 (a9 q28 (F (H q2I))) (I (b5 (N (H q3r)) (a3 (O (F q5j)) gF)) a6) (F (F q8))) (c4 q5l (c5 fr q37 (b7 (a9 q28 (G (H q2I))) (I Ec a6) (G (F q8))) (c4 (N (E q30)) (c5 fu q5J (b7 (a9 q28 (H (H q2I))) (I fH a6) (H (F q8))) (c4 (O (H q5j)) (c5 fv q4T (b7 (a9 q28 (E (E q2J))) (I Fx a6) (E (G q8))) (c4 q5w (b7 (a9 q28 (G (E q2J))) (I Pl (I (b9 4063 Ag) (I (b9 4063 K9) (I (b9 4063 H2) (I (b9 4063 Po) (I (b9 4063 Z0) (I M4 (I (a3 (N (H q5j)) Pf) (I Pe (I (b9 4063 Fp) a6)))))))))) rO)))))))))) (I (a3 (O (F q4p)) (i9 (c5 gg (O (E q4p)) (o6 [] (b5 q20 (a3 (O (E q30)) (e5 (a9 q2v (H (E q2J))) (I dJ (I fD a6)) (F (G q8)))))) (c4 (N (F q4p)) (c5 4032 (O (H q30)) (b7 (a9 q4Z (E (F q2J))) (I Zk a6) (G (G q8))) (c4 (N (E q4p)) (c5 fx (N (H q30)) (b7 (a9 q4Z (F (F q2J))) (I (a3 (N (F q30)) C3) a6) (H (G q8))) (c4 (O (E q22)) (c5 fw (N (G q30)) (b7 (a9 q4Z (G (F q2J))) (I Ec a6) (E (H q8))) (c4 (O (G q30)) (b7 (a9 q4Z (H (F q2J))) (I Z4 (I bG (I (b9 3967 aB) (I (b9 3967 H3) (I (a3 (O (F q30)) E3) a6))))) rP))))))))))) a6)))))))))))) rQ))))))))
lemma Pp:U iv ea 12:=i9 uL
lemma X6:U kq dz 6:=a3 (N (F q2x)) C4
set_option maxHeartbeats 0 in
lemma rR:a7 mz ad2 ab1 gx ie 0x258a38a2 9 [] Mz ev=AC:=by decide +kernel
lemma Pq:U mz ev 9:=e5 (N (H q5e)) (I (b5 (N (H q2x)) C5) (I (b9 3935 Ak) (I (b9 3935 A6) (I (b5 (N (H q2x)) X6) (I (b9 3935 dD) a6))))) rR
lemma rS:a7 gh kl kj ga kd 0x8618628a28a38a2 8 [] Nj a5=AC:=by decide +kernel
lemma Pr:c8 gh 8:=n5 (a9 q1L (N (G q3w))) (I Hp (I R5 (I Ie (I Ar (I K8 (I C0 (I G7 (I Gs (I Af (I Ax a6)))))))))) rS
set_option maxHeartbeats 0 in
lemma rT:a7 gl kz ks fz ae3 ae2 10 [63,4032,fx,fw,fv,fr,ft,fy,gc] Nk a5=AC:=by decide +kernel
lemma Ps:c8 gl 10:=d8 (i9 (c5 4032 q3i (c5 fr (N (G q2l)) (b7 (a9 q38 (F (G q2J))) (I M3 a6) (F (H q8))) (c4 q2o (b7 (a9 q38 (G (G q2J))) (I Ey a6) (G (H q8))))) (c4 q2p (c5 fx q3k (c5 fr (O (E q3u)) (b7 (a9 q38 (H (G q2J))) (I (b5 (O (F q2x)) (a3 (O (E q2x)) hP)) (I (b5 (O (F q2x)) fJ) (I (b5 q50 Ay) (I (b5 q50 Ic) (I (b5 q50 Zx) (I (b5 q50 X6) a6)))))) (H (H q8))) (c4 (O (G q2x)) (b7 (a9 q38 (E (H q2J))) (I Ew a6) (E (E q9))))) (c4 q2t (c5 fw q5K (c5 fr q37 (b7 (a9 q38 (F (H q2J))) (I Pq a6) (F (E q9))) (c4 (O (H q2x)) (b7 (a9 q38 (G (H q2J))) (I gE a6) (G (E q9))))) (c4 (O (E q31)) (c5 ft q4L (b7 (a9 q38 (H (H q2J))) (I gM a6) (H (E q9))) (c4 (O (H q3v)) (c5 fr q3j (b7 (a9 q38 (N (E q3w))) (I Bc (I Ay (I X6 (I C5 (I Ic a6))))) (E (F q9))) (c4 (N (H q3v)) (c5 fy q5L (b7 (a9 q38 (O (E q3w))) (I P9 a6) (F (F q9))) (c4 (O (G q3v)) (c5 gc q5y (b7 (a9 q38 (N (F q3w))) (I Fb a6) (G (F q9))) (c4 (O (F q3v)) (c5 fv q2q (b7 (a9 q38 (N (O (F q3w)))) (I If a6) (H (F q9))) (c4 (N (F q3v)) (c5 63 q4P (b7 (a9 q38 (O (O (F q3w)))) (I X9 a6) (E (G q9))) (c4 (E q3v) (b7 (a9 q38 (N (O (G q3w)))) (I (b8 Ar) (I (b8 R2) (I (b8 He) (I (b8 Gq) (I (b8 Gr) (I (b8 Hp) (I (b8 G7) (I (b8 K8) (I (b8 R5) (I (b8 Aj) (I (b8 Hd) (I (b8 C0) (I (b8 Ax) (I (b8 Id) (I (b8 gD) (I (b8 Ie) (I (b8 Pr) a6))))))))))))))))) rT))))))))))))))))))))
lemma rU:a7 ix yu xo ga gq 0x228a4924923 9 [4032,gg,fx,fq] Nq dw=AC:=by decide +kernel
lemma Pt:U s4 dw 9:=a3 (O (H q31)) (i9 (c5 4032 q5t (o6 [] (b5 (N (F q31)) Ac)) (c4 q2p (c5 fx q5v (b7 (a9 q3g (O (O (G q3w)))) (I (b5 q2c Gd) (I (b5 q4x (a3 (O (F q31)) (e5 (O (H q5e)) (I S6 a6) (F (G q9))))) (I (b5 q2c Gc) (I (b5 q4x Ab) (I (b9 3575 aZ) a6))))) (G (G q9))) (c4 q2t (c5 fq (N (H q3X)) (b7 (a9 q3g (N (H q3w))) (I (b5 q1W Fj) (I (b9 3567 Ah) (I (b9 3567 K7) (I (b5 (O (H q4o)) (e5 (E Bb) (I Bf a6) (H (G q9)))) a6)))) (E (H q9))) (c4 (N (H q31)) (c5 gg q5u (b7 (a9 q3g (N (O (H q3w)))) (I cB a6) (F (H q9))) (c4 (O (G q31)) (b7 (a9 q3g (O (O (H q3w)))) (I (b9 3583 Ah) (I cC (I Gz (I Ab (I (a3 (N (G q31)) cX) (I Bf (I Gb a6))))))) rU))))))))))
lemma Pu:U ii dz 9:=a3 (N (E q4q)) Pt
lemma Pv:U gz dz 9:=a3 (O (E q4q)) Ii
set_option maxHeartbeats 0 in
lemma rV:a7 iq tg sy fs gq 0x258e49239a3 10 [63,4032,fx,fw] Nw dz=AC:=by decide +kernel
lemma Pw:U iq dz 10:=i9 (c5 4032 (O (H q30)) (b7 (a9 q5i (O (E q3x))) (I M3 a6) (H (H q9))) (c4 q2p (c5 fx (N (H q30)) (b7 (a9 q5i (N (F q3x))) (I (a3 (O (F q4q)) M3) a6) (E (E r3))) (c4 q2t (c5 fw (N (G q30)) (b7 (a9 q5i (N (O (F q3x)))) (I Pq a6) (F (E r3))) (c4 (O (E q31)) (c5 63 (O (G q4q)) (b7 (a9 q5i (O (O (F q3x)))) (I (b5 q5n Am) a6) (G (E r3))) (c4 (N (H q4q)) (b7 (a9 q5i (N (G q3x))) (I C5 (I (b9 3967 Ff) (I (b9 3967 Ak) (I (b9 3967 Hd) (I (b9 3967 H1) (I X6 (I (a3 (N (G q4q)) Gz) a6))))))) rV)))))))))
abbrev Lw:=l8 d4 jl Nx dz
abbrev rF:=y7 d4 jl kr gb nl
abbrev sE:List g9:=[⟨0,CD 0x279e38e39259278e3 (g2 Lw),Lw⟩]
set_option maxHeartbeats 0 in
lemma rW:sE.all (rF 14)=AC:=by decide +kernel
lemma Px:U nd eb 8:=a3 (O (E q4r)) Fc
abbrev Lx:=l8 d4 jl Ny eb
abbrev rG:=y7 d4 jl kr gb gq
abbrev sF:List g9:=[⟨0,CD 0x24925967925 (g2 Lx),Lx⟩]
lemma rX:sF.all (rG 14)=AC:=by decide +kernel
lemma Py:c8 ag4 6:=d8 (a3 (N (G q51)) (b8 Hb))
lemma Pz:U tm dy 8:=a3 (O (H q51)) Zs
set_option maxHeartbeats 0 in
lemma rY:a7 gu me mh gk ig 0x9638e3965963 11 [63,4032,gg,fx,fq,fw,fv,fu,ft,fy] On a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rZ:a7 gr mf mg gf aj6 aj5 11 [63,4032,gg,fx,fw,fv,fr,fu,ft,fy] Pb a5=AC:=by decide +kernel
lemma zO:c8 gr 11:=d8 (i9 (c5 fu q4M (b7 (a9 q2a (N (E q39))) (I Au a6) (N (O (E v8)))) (c4 q4F (c5 fr q3j (b7 (a9 q2a (N (O (E q39)))) (I (a3 (N (E q4s)) Pv) (I Pu a6)) (O (O (E v8)))) (c4 (O (G q4t)) (c5 ft q4L (b7 (a9 q2a (O (O (E q39)))) (I P8 (I Pt a6)) (N (F v8))) (c4 (N (G q4t)) (c5 fv q2q (b7 (a9 q2a (N (F q39))) (I (i9 (c5 fw q3f (b7 (G Bb) (I Pj a6) (N (O (F v8)))) (c4 (O (G q35)) (b7 (H Bb) (I (a3 (O (E q4s)) hQ) a6) (O (O (F v8))))))) a6) (N (G v8))) (c4 (O (F q4t)) (c5 4032 q3i (b7 (a9 q2a (N (O (F q39)))) (I Pz a6) (N (O (G v8)))) (c4 (N (F q4t)) (c5 gg q4K (b7 (a9 q2a (O (O (F q39)))) (I (a3 (N (F q4s)) Ii) a6) (O (O (G v8)))) (c4 (O (E q4t)) (c5 fw q5K (b7 (a9 q2a (N (G q39))) (I Pm a6) (E (H v8))) (c4 (N (E q4t)) (c5 fx q3k (b7 (a9 q2a (N (O (G q39)))) (I (a3 (O (F q4s)) hU) a6) (F (H v8))) (c4 (O (H q4s)) (c5 63 q4P (b7 (a9 q2a (O (O (G q39)))) (I Px a6) (G (H v8))) (c4 (N (H q4s)) (c5 fy q5L (b7 (a9 q2a (N (H q39))) (I P9 a6) (H (H v8))) (c4 (O (G q4s)) (b7 (a9 q2a (N (O (H q39)))) (I (b8 Hs) (I (b8 (d8 (a3 (N (G q4s)) (b8 Q0)))) (I (b8 H3) (I (b8 C1) (I (b8 G7) (I (b8 H1) (I (b8 Z7) (I (b8 At) (I (b8 gU) (I (b8 Ht) (I (b8 Pk) (I (b8 cT) (I (b8 Hq) a6))))))))))))) rZ))))))))))))))))))))))
def Dy:List J:=[⟨63,0x3fffffffffffffc000000000000000000fffff,0x100600100040030006003000c00c0020008003000c0000000000000004001080000000420019863,0x3fffffffffffffc000000000000000000e679c,0x100600100040030006003000c00c0020008003000ffffffffffffffc040010800000004200e679c,0x100600100040030006003000c00c0020008003000c0000000000000004001080000000420000000,pd,0,pd,0x40041000041040041041001040041001041001041040000040041041041041000041041041⟩,⟨4032,0x3fffffffffffffc000000000000000000000000000fffff00000,0x6018006001800400180040030010000000000000000010006001000c000000040100118c6320080,0x3fffffffffffffc000000000000000000000000000e739c00000,0x6018006001800400180040030013fffffffffffffc0010006001000c0000000401001e739c20080,0x6018006001800400180040030010000000000000000010006001000c00000004010010000020080,rh,0,rh,0x41041041001041041041041040001041001040041041040041001040041040041001001001⟩,⟨0x3f000,0x1fffffffffc0000000000000000000000000000000000003ffff0000000000,0x18060018006003800e0000000000000c003001c003000e003800e0030080421000e38e2100400004,0x1fffffffffc00000000000000000000000000000000000031c710000000000,0x18060018006003800e1fffffffffc00c003001c003000e003800e00300804210031c712100400004,0x18060018006003800e0000000000000c003001c003000e003800e003008042100000002100400004,px,0,px,0x41000041040001000001000001000040040001001041041001040040001040041000001000⟩,⟨0xfc0000,0x1fffffffffffffe000000000000000000000000000000000000000003ffffc00000000000000,0x600800000000000000001800c002003000c0060004003000c001000400008c618c00100000800108,0x1fffffffffffffe00000000000000000000000000000000000000000339e7000000000000000,0x60081fffffffffffffe01800c002003000c0060004003000c00100040000b39e7000100000800108,0x600800000000000000001800c002003000c0060004003000c0010004000080000000100000800108,pa,0,pa,0x1041040041040041041040041040040040040041041041041041001041001041040040041⟩,⟨0x3f000000,0xffe000000000000000000000000000000000000000000000000000003fc0000000000000000000,0x7800001e007803c00f001e00f003c03c00f007800f803c00f001e00f8011f10821104204208042200,0xffe0000000000000000000000000000000000000000000000000000020c0000000000000000000,0x780ffe1e007803c00f001e00f003c03c00f007800f803c00f001e00f80120d0821104204208042200,0x7800001e007803c00f001e00f003c03c00f007800f803c00f001e00f8010010821104204208042200,oz,0,oz,0x1040001000001041001000000040000001040000041041040000001040001001000040040⟩,⟨0xfc0000000,0x7ff0000000000000000000000000000000000000000000000000000003fc000000000000000000000,0xf01e00f803c00f001e00f003c03c01f007800f003c00f001e00f003e2020042208408011084410,0x7ff00000000000000000000000000000000000000000000000000000001c000000000000000000000,0x7fff01e00f803c00f001e00f003c03c01f007800f003c00f001e00f0001e020042208408011084410,0xf01e00f803c00f001e00f003c03c01f007800f003c00f001e00f00002020042208408011084410,pb,0,pb,0x40001041041041000040041001001001000001041040001001041041040041000041000000⟩,⟨0x41041041,0xffe0000000000000000000000000000000000fffc0000000000fffc03fc0000000000001f0001f,0x280002080820408102020810404204141050824000041210482120000220c4208420820001c0001c,0xffe0000000000000000000000000000000000fffc0000000000fffc01f00000000000000300003,0x28ffe2080820408102020810404204141050824fffc4121048212fffc21f04208420820000300003,0x28000208082040810202081040420414105082400004121048212000020004208420820000000000,pw,0,pw,0x41000000041041041041041000000040040041041041041040040041041041041000041040⟩,⟨0x82082082,0x3ffc000000000000000000001fff0000000000000007f00000007e0,0xc218842210888442108434219000086021810c010c0861218200010c440108410800710842100780,0x3ffc000000000000000000001fff0000000000000000e0000000060,0xc2188422108884421084342193ffc86021810c010c08612183fff10c4401084108000e0842100060,0xc218842210888442108434219000086021810c010c0861218200010c440108410800000842100000,pc,0,pc,0x40040000040041000001000041040041040000041001041041041000001040040041000001⟩,⟨0x104104104,0xfffe000fffc0000000007fff0000000fffe000000000000003c0f80001e007800,0x10020084021010800000840000084108042000002101080000042021008020000300c000018006000,0xfffe000fffc0000000007fff0000000fffe000000000000000c03800006001800,0x1002008402101080fffe840fffc8410804207fff2101080fffe420210080200000c03800006001800,0x100200840210108000008400000841080420000021010800000420210080200000000000000000000,oy,0,oy,0x1000001000001041041040001041001001041001041041040040000040001000041000040⟩,⟨0x208208208,0x3fff0001fff000000000000000000003fff000000000000000007c3f00000000f8000,0x2044110844210000421000042210921008402100420000042048414209004000643100010842e0000,0x3fff0001fff000000000000000000003fff00000000000000000180e0000000018000,0x2044110844213fff4211fff422109210084021004203fff42048414209004000180e0001084218000,0x204411084421000042100004221092100840210042000004204841420900400000000001084200000,ox,0,ox,0x41041041000041040041040001040001040041041040041001041000000041000041001⟩,⟨0x410410410,0x7ff000000fffc00000000000000000001fff8000000000000000000003fc000f800000003e0000000,0x2211100001110442081040410420a00002090414104041008404101c800980041040320008821,0x7ff000000fffc00000000000000000001fff8000000000000000000003e00006000000000c0000000,0x7ff022111fffc1110442081040410420bfff8209041410404100840413e08006000410400c0008821,0x2211100001110442081040410420a000020904141040410084041000800000041040000008821,ow,0,ow,0x1041041041001040000040001000001001041041001001041041040041001041000000⟩,⟨gw,0x1fff000000000000000000003ffe00000000000000000000000000003f00000000fc00000000,0x41184400084462228885102880a208001082c412882a208882110888220103300008208e400011042,0x1fff000000000000000000003ffe00000000000000000000000000000c000000001800000000,0x411845fff84462228885102880a20bfff082c412882a208882110888220100c000082081800011042,0x41184400084462228885102880a208001082c412882a2088821108882201000000082080000011042,rc,0,rc,0x41041040001040040001001001040001040000040000040041001041001000040000041041⟩]
set_option maxHeartbeats 0 in
lemma qO:Dy=l8 d4 jl Pc (B 4095):=by decide +kernel
abbrev rH:=y7 d4 jl kr gb gi
abbrev Eb:List g9:=[⟨0,CD ov (g2 Dy),Dy⟩]
abbrev l7:=Eb.flatMap (fun s=>q3 d4 gb gi 13 (AC,s))
abbrev m9:=P1 d4 jl kr gb gi 13
abbrev J7:=P1 d4 jl kr gb gi 12
set_option maxHeartbeats 0 in
lemma qB:(l7.take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qC:((l7.drop 2).take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qD:((l7.drop 4).take 3).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qE:((l7.drop 7).take 4).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qF:((l7.drop 11).take 1).all (m9)=AC:=by decide +kernel
abbrev Dc:=((l7.drop 12).take 1).flatMap (q3 d4 gb gi 12)
set_option maxHeartbeats 0 in
lemma nQ:(Dc.take 34).all (J7)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nR:(Dc.drop 34).all (J7)=AC:=by decide +kernel
lemma oC:Dc.all (J7)=AC:=M8 nQ nR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qG:((l7.drop 12).take 1).all (m9)=AC:=Bx d4 jl kr gb gi 10 ((l7.drop 12).take 1) (by decide +kernel) oC
abbrev Dd:=((l7.drop 13).take 1).flatMap (q3 d4 gb gi 12)
set_option maxHeartbeats 0 in
lemma nS:(Dd.take 40).all (J7)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nT:(Dd.drop 40).all (J7)=AC:=by decide +kernel
lemma oD:Dd.all (J7)=AC:=M8 nS nT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qH:((l7.drop 13).take 1).all (m9)=AC:=Bx d4 jl kr gb gi 10 ((l7.drop 13).take 1) (by decide +kernel) oD
set_option maxHeartbeats 0 in
lemma qI:((l7.drop 14).take 4).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qJ:((l7.drop 18).take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qK:((l7.drop 20).take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pF:((l7.drop 22).take 4).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pG:((l7.drop 26).take 5).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pH:((l7.drop 31).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pI:((l7.drop 32).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pJ:((l7.drop 33).take 3).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pK:((l7.drop 36).take 6).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pL:((l7.drop 42).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pM:((l7.drop 43).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pN:((l7.drop 44).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pO:((l7.drop 45).take 1).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pP:((l7.drop 46).take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pQ:((l7.drop 48).take 8).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pR:((l7.drop 56).take 2).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pS:((l7.drop 58).take 4).all (m9)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pT:(l7.drop 62).all (m9)=AC:=by decide +kernel
lemma rC:l7.all (m9)=AC:=M8 qB (m3 qC (m3 qD (m3 qE (m3 qF (m3 qG (m3 qH (m3 qI (m3 qJ (m3 qK (m3 pF (m3 pG (m3 pH (m3 pI (m3 pJ (m3 pK (m3 pL (m3 pM (m3 pN (m3 pO (m3 pP (m3 pQ (m3 pR (m3 pS pT)))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sA:Eb.all (rH 14)=AC:=T8 d4 jl kr gb gi 11 Eb (by decide +kernel) rC
lemma zR:a4 d4 (B 4095) 14 (B 4095):=kF qO (a9 q52 (O (O (H q39)))) (I (b9 4095 Gr) (I (b9 4095 Ao) (I (b9 4095 Ij) (I (b9 4095 Ih) (I (b9 4095 H1) (I (b9 4095 Zm) (I (b9 4095 Z8) (I (b9 4095 Gv) (I (b9 4095 L6) (I (b9 4095 C1) (I (b9 4095 Hn) (I (b9 4095 eH) (I (b9 4095 (d8 (a3 (N (F q51)) (b8 Ig)))) (I (b9 4095 Ig) (I (b9 4095 R2) (I (b9 4095 Ht) (I (b9 4095 (d8 (a3 (O (F q51)) (b8 R2)))) (I (b9 4095 (d8 (i9 (c5 fr q3j (b7 (a9 q5F (N (O (H q3x)))) (I (b9 3967 Av) (I (b9 3967 Py) (I (b9 3967 dB) (I Ay a6)))) (F (F r3))) (c4 q2o (b7 (a9 q5F (O (O (H q3x)))) (I (b8 Az) a6) (G (F r3)))))))) (I (b9 4095 Po) (I (b9 4095 dF) (I (b9 4095 dG) (I (b9 4095 (d8 (i9 (c5 fy q5L (b7 (a9 q2b (N (E q3y))) (I dH (I P9 a6)) (H (F r3))) (c4 q5l (c5 ft q4L (b7 (a9 q2b (O (E q3y))) (I bX (I P8 a6)) (E (G r3))) (c4 (O (F q2n)) (c5 fu q4M (b7 (a9 q2b (N (F q3y))) (I eM (I (a3 (O (G q51)) fI) a6)) (F (G r3))) (c4 (O (H q4u)) (c5 fv q2q (b7 (a9 q2b (N (O (F q3y)))) (I Q7 (I Er a6)) (G (G r3))) (c4 (N (H q4u)) (c5 63 q4P (b7 (a9 q2b (O (O (F q3y)))) (I (a3 (N (H q51)) Hl) a6) (H (G r3))) (c4 (O (G q4u)) (c5 4032 q3i (b7 (a9 q2b (N (G q3y))) (I Pz a6) (E (H r3))) (c4 (N (G q4u)) (c5 gg q4K (b7 (a9 q2b (N (O (G q3y)))) (I bC a6) (F (H r3))) (c4 (O (F q4u)) (c5 fx q3k (b7 (a9 q2b (O (O (G q3y)))) (I Hl a6) (G (H r3))) (c4 (N (F q4u)) (c5 fq q5x (b7 (a9 q2b (N (H q3y))) (I aV a6) (H (H r3))) (c4 (O (E q4u)) (c5 fw q5K (b7 (a9 q2b (N (O (H q3y)))) (I Y7 a6) (N (E v8))) (c4 (N (E q4u)) (b7 (a9 q2b (O (O (H q3y)))) (I (b8 L6) (I (b8 K7) (I (b8 Pn) (I (b8 Z1) (I (b8 Z7) (I (b8 Z8) (I (b8 eF) (I (b8 G9) a6)))))))) rY)))))))))))))))))))))))) (I (b9 4095 zO) (I (b9 4095 Ps) (I (b9 4095 G9) (I (b9 4095 K7) (I (b9 4095 (d8 (a3 (N (H q4t)) (b8 As)))) (I (b9 4095 eA) (I (b9 4095 fV) (I (b9 4095 H3) (I (b9 4095 Z1) (I (b9 4095 Hc) (I (b9 4095 (d8 (a3 (O (H q4t)) (b8 eL)))) (I (b9 4095 Gq) (I (b9 4095 Id) (I (b9 4095 Hq) (I (b9 4095 Ap) (I (b9 4095 At) (I (b9 4095 Hr) (I (b9 4095 Az) (I (b9 4095 Fp) (I (b9 4095 He) (I (b9 4095 Pr) (I (b9 4095 Hs) (I (b9 4095 Fo) (I (b9 4095 cQ) (I (b9 4095 Gs) (I (b9 4095 Py) (I (b9 4095 Hm) (I (b9 4095 gW) a6)))))))))))))))))))))))))))))))))))))))))))))))))) sA
abbrev oW:List ℕ:=[3070,3069,3039,3055,3067,3063,3071,3838,3837,3807,3823,3835,3831,3839,4030,4029,3999,4015,4027,4023,4031,3582,3581,3551,3567,3579,3575,3583,2046,2045,2015,2031,2043,2039,2047,3966,3965,3935,3951,3963,3959,3967,4094,4093,4063,4079,4091,4087,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pA:e0 d4 h6 kr gb 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nN:(u0 gb 0 0 14 [] d4 (l8 d4 h6 [] a5)).all (fun s=>oW.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nV:c8 d4 14:=nP pA i1 nN (I (i2 i1 i3 (N (E q3B)) (a3 (O (H q3A)) Ir)) (I (i2 i1 i3 (O (E q2K)) (b5 q4W Zw)) (I (i2 i1 i3 (O (E q3J)) aA) (I (i2 i1 i3 (N (H q4B)) (b5 (N (F q2L)) Fq)) (I (i2 i1 i3 (O (G q3e)) (b5 (N (H q3e)) Z5)) (I (i2 i1 i3 (O (F q3U)) (a3 (N (F q3U)) Z6)) (I (E4 (a9 q52 (G (F q2B))) (I P9 (I bW (I (b9 3071 dG) (I Jc (I dH (I dK a6)))))) qv) (I (i2 i1 i3 (O (E q5h)) dR) (I (E4 (a9 q52 (H (H q2D))) (I (b9 3837 Ap) (I (b5 q1Y eM) (I (b5 q1Y Au) (I (b5 q9L (a3 (N (H q4R)) Ac)) (I (b5 q9L Ac) (I (a3 (O (F q49)) (e5 (N (G q5a)) (I (e5 (O (F q5a)) (I Gg (I (b5 q9L M2) (I (b5 q9L eR) (I eT (I (a3 (N (F q49)) Gg) (I (e5 (N (F q5a)) (I (b5 q9L eR) (I eT a6)) (G (G t1))) a6)))))) q13) a6) (H (G t1)))) (I (b5 q9L (e5 (O (H q5a)) (I (a3 (O (G q2U)) eU) a6) (G (E t4)))) a6))))))) q15) (I (i2 i1 i3 (O (H q2U)) Hu) (I (i2 i1 i3 (O (E q4a)) eV) (I (i2 i1 i3 (O (E q4e)) (b5 q5D fW)) (I (i2 i1 i3 (N (F q4e)) Hy) (I (i2 i1 i3 (O (F q4e)) fW) (I (i2 i1 i3 (N (F q4f)) (a3 (O (E q4f)) Ib)) (I (i2 i1 i3 (N (G q4f)) fY) (I (i2 i1 i3 (N (H q4f)) fZ) (I (i2 i1 i3 (O (H q4f)) (b5 q5q Fq)) (I (i2 i1 i3 (N (E q3r)) bS) (I (i2 i1 i3 (N (F q3r)) gA) (I (E4 (a9 q52 (H (F q2G))) (I If (I cI (I Ad (I Zh (I Er (I (a3 (N (G q3s)) gF) a6)))))) q1h) (I (i2 i1 i3 (O (G q3s)) Ib) (I (i2 i1 i3 (N (H q3s)) Iy) (I (i2 i1 i3 (O (F q4i)) (b5 q2w gO)) (I (i2 i1 i3 (N (G q4i)) R7) (I (i2 i1 i3 (O (G q4i)) gG) (I (i2 i1 i3 (N (H q4i)) gH) (I (i2 i1 i3 (O (H q4i)) (e5 (O (E q5d)) (I gO a6) (G (F q6)))) (I (i2 i1 i3 (N (E q4j)) gP) (I (i2 i1 i3 (O (G q4j)) gQ) (I (E4 (a9 q52 (G (E q2H))) (I (b5 q5H gR) (I (e5 (O (F q5d)) (I Aw a6) (E (G q6))) (I (a3 (N (F q2X)) (e5 (a9 q3p (F (E q2H))) (I (b9 2015 dE) (I (b9 2015 C0) (I (b9 2015 gS) (I (b5 q5H Ip) (I (b5 (O (E q2X)) fP) a6))))) q1l)) (I (b5 (O (E q2X)) (e5 (O (H q5d)) (I Y7 (I (e5 (N (H q5d)) (I (b9 4063 (d8 (a3 (O (F q2X)) (b8 Fo)))) (I (b9 4063 K8) (I (b9 4063 G8) (I (b9 4063 Ig) (I Q6 (I (a3 (N (H q2X)) bN) (I (e5 (O (G q5d)) (I (b9 4063 K8) (I Q5 a6)) (G (G q6))) a6))))))) q1m) a6)) (H (G q6)))) (I gV (I (a3 (N (E q4k)) gV) (I (b9 2015 gW) a6))))))) q1o) (I (i2 i1 i3 (N (G q4k)) gY) (I (i2 i1 i3 (O (E q4X)) hD) (I (i2 i1 i3 (N (G q3u)) (b5 (O (G q3u)) hV)) (I (i2 i1 i3 (N (F q4n)) (i9 (c5 4032 (O (E q4n)) (b7 (a9 q5k (E (E q2I))) (I gQ a6) (H (F q7))) (c4 q2p (c5 63 (O (H q4Y)) (b7 (a9 q5k (F (E q2I))) (I gP a6) (E (G q7))) (c4 (N (E q4n)) (c5 fx (N (H q4Y)) (b7 (a9 q5k (G (E q2I))) (I Z6 a6) (F (G q7))) (c4 (N (H q2m)) (c5 gg (O (G q4Y)) (b7 (a9 q5k (H (E q2I))) (I hD a6) (G (G q7))) (c4 (N (G q3t)) (c5 fq (O (F q4Y)) (b7 (a9 q5k (E (F q2I))) (I gY a6) (H (G q7))) (c4 (N (G q4Y)) (b7 (a9 q5k (F (F q2I))) (I (b9 2047 Az) (I Zo (I Ez (I Zq (I cY (I Fa (I Y0 (I (b9 2047 Ih) (I gR (I (b9 2047 Ij) (I (b9 2047 Ao) (I (b9 2047 R1) (I Zr (I Ha (I (b9 2047 Z9) (I Gy (I Fb (I (a3 (N (H q3u)) E3) (I Gw (I (a3 (O (H q3u)) E3) (I (a3 (E q4Y) E3) (I hW (I (b9 2047 Go) a6))))))))))))))))))))))) q1s))))))))))))) (I (i2 i1 i3 (O (F q4n)) Zz) (I (i2 i1 i3 (N (G q4n)) Ir) (I (i2 i1 i3 (N (G q4p)) (b5 (O (G q4p)) Pp)) (I (i2 i1 i3 (N (H q4p)) bQ) (I (i2 i1 i3 (O (H q4p)) (b5 q20 Z5)) (I (i2 i1 i3 (N (E q2x)) hE) (I (E4 (a9 q52 (N (O (G q3x)))) (I (b9 3967 Ps) (I (b9 3967 fT) (I C5 (I Pu (I Aa (I Pv (I (e5 (a9 q3q (N (E q3x))) (I (a3 (N (F q4q)) Hz) a6) (G (H q9))) (I (a3 (O (H q4q)) Pw) (I Pw (I (b9 3967 cP) (I (b9 3967 eP) a6))))))))))) rW) (I (E4 (a9 q52 (O (O (G q3x)))) (I X9 (I dL (I (a3 (N (E q4r)) M6) (I hJ (I Px (I (a3 (N (F q4r)) Hz) (I (a3 (O (F q4r)) dY) a6))))))) rX) (I (i2 i1 i3 (N (G q4r)) Zw) (I (i2 i1 i3 (O (G q4r)) Pp) (I (i2 i1 i3 (N (H q4r)) (e5 (a9 q2Z (N (H q3x))) (I Fq a6) (H (E r3)))) (I (i2 i1 i3 (O (H q4r)) Z5) (I (i2 i1 i3 (E q51) (e5 (F Bb) (I hV a6) (E (F r3)))) (I zR a6)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ds g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(17212435791:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j4 d4 (Ik d4) (h7 B9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp pC i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h7 B9 i=0
      . exact Or.inl hx0
      . by_cases hx1:h7 B9 i=d4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (nZ Ls (Nat.le_of_not_lt h))
 have hfin:h7 (P2 C.gates B9) C.output=h6:=by
  rw [← pB,h7,oH,List.map_map]
  congr 1;unfold B9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N7 (nu2:=1) (oI C.gates hF N1.1 N1.2.1 12 B9 (Ik d4) Ls qP hinv C.output hfin) hs (by rw [kE];exact hN)
 rw [← N1.2.2] at hb
 exact nV hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem rJ (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (17212435791:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125044__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Dv:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,9]⟩,⟨.or,[2,12]⟩,⟨.or,[1,6]⟩,⟨.or,[3,14]⟩,⟨.and,[13,14]⟩,⟨.or,[5,7]⟩,⟨.or,[0,2]⟩,⟨.or,[10,18]⟩,⟨.or,[16,17]⟩,⟨.or,[8,12]⟩,⟨.or,[17,21]⟩,⟨.not,[20]⟩,⟨.and,[15,23]⟩,⟨.and,[19,22]⟩,⟨.or,[24,25]⟩],26⟩
theorem rE:PEqualNP.MetaComplexity.FanInTwo Dv:=by
 intro g hg
 simp only [Dv,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125044__k15_aux
open PEqualNP.Outside.V_meta_125044__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125044__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17212435791 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17212435791 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Dv, rE, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => rJ C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
