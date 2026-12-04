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
namespace PEqualNP.Outside.V_meta_125148__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, or_eq_false_iff → BO, toNat_true → BP, and_self → CB
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BE, any_eq_false → BG, getElem?_eq_none → BH, mem_append_right → BJ, mem_flatMap → BK, filter_cons → BL, reverse_nil → BM, perm_middle → BN, reverse → BT, toFinset_cons → BW, mem_singleton → BX, getElem?_map → BZ
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, testBit_shiftRight → BF, sub → BU, le_succ_of_le → BY, xor_assoc → CA, mul → CC, pow → CD
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AQ, union_subset_union_right → AR, mem_image_of_mem → AU, disjoint_empty_right → AW, filter_insert → AX, singleton_injective → AY, mem_union → AZ, insert_erase → BQ, notMem_empty → BR, empty_subset → BS, insert_comm → BV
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
def l6:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l6 k (nu - 1) (insert z av))
def n3:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n3 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n3 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n3 u (un - 1) (insert z d) av)
def Mw (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t4 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Mw bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j1:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t4 bop uop AB s z s'/\j1 nu zs s') \/
   (0 < nu/\t4 bop uop AC s z s'/\j1 (nu - 1) zs s')
variable {bop uop goal}
lemma F3 {k e d:ℕ} {o:ac α} (h:l6 bop uop goal k e o) (g:e<=d):l6 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma O5 {k n c nu2:ℕ} {f:ac α} (h:l6 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l6 bop uop goal n nu2 f:=by
 have i:l6 bop uop goal k nu2 f:=F3 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I9 {k nu:ℕ} {f e:ac α} (h:l6 bop uop goal k nu f) (c:f ⊆ e):l6 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Cd {u un:ℕ} {d j i:ac α} (h:n3 bop uop u un d j) (f:i ⊆ j):n3 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Lm {u un m f:ℕ} {d r:ac α} (p:n3 bop uop u un d r) (s:l6 bop uop goal m f r):l6 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using F3 (I9 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Kz {u un:ℕ} {c d:ac α} (h:n3 bop uop u un c d):n3 bop uop (u+1) un c d:=inl h
lemma Lb {u un:ℕ} {d g:ac α} (h:n3 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n3 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Lc {u un:ℕ} {d m:ac α} (h:n3 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n3 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Kx {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n3 bop uop u un h s) (p:t4 bop uop e s z m):n3 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Cd (Lb o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Cd (Lc o l i) (bR z d)
lemma Ky {d c:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal d g s) (i:d<=c):j1 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Lk {k nu:ℕ} {l:ac α} (h:l6 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j1 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BY d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BY d,t,sub,g⟩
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
    . exact ⟨m,BY d,t,sub,Ky g (by omega)⟩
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
lemma Kq {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):l6 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,I9 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,I9 m e⟩)
lemma p6 {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma jN (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma jO (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:j1 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Ck (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p6 f;rw[bq e] at l;have o:=ca ({a,b}:ac α) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bq e];simp only[bc] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases bd.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bs _ (by simp),ha⟩
      . exact ⟨b,bs _ (by simp),y⟩
    . exact ⟨w,br _ j,q⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=p6 f;rw[bq e] at l;have o:=ca ({a}:ac α) c;simp only[bL,bc] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ) (goal:ℕ)
def O2 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Mw bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n0:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (O2 bop uop AB ls s z s'/\n0 nu z zs s') \/
   (0 < nu/\O2 bop uop AC ls s z s'/\n0 (nu - 1) z zs s')
variable {bop uop goal}
lemma o3 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:n0 bop uop goal nu p j s):j1 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma jV {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:n0 bop uop goal nu m i s) (l:s.card=i.length+1):n0 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma lC {o m:aa} {s0 s1 g9:ac ℕ} {c j:ℕ} (h1:t4 bop uop o s0 c s1) (h2:t4 bop uop m s1 j g9) (b2:¬ O2 bop uop m c s1 j g9):(∃ d2 ⊆ s0,t4 bop uop o d2 c g9)\/(j < c/\∃ sm,t4 bop uop m s0 j sm/\t4 bop uop o sm c g9):=by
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
   . rw[b1,e,BV]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AZ];tauto
   . intro t;rcases bd.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AR (d ▸ cm)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BV]
def K0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\K0 xs ys)
 | _,_=>False
lemma jU (c:W ℕ) {e d:W ℕ} (h:K0 e d):K0 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma lS:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ K0 m h:=by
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
def t9 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t4 bop uop AB s0 z sm/\t9 bop uop un zs sm s) \/
   (0 < un/\t4 bop uop AC s0 z sm/\t9 bop uop (un - 1) zs sm s)
lemma kI {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:t9 bop uop d p f l) (s:t9 bop uop e q l j):t9 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma lD {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:t9 bop uop un p f e) (g:t4 bop uop c e z d):t9 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply kI h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma jD {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:t9 bop uop d p f j) (r:j1 bop uop goal e q j):j1 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma jR {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:t9 bop uop un p r s):n3 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n3 bop uop u d f o->t9 bop uop c p o l ->
   n3 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Kx q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Kx q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma jJ:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),t9 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\t9 bop uop c L e d/\t4 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BP];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma kG {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j1 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j1 bop uop goal o ys l3)->¬ K0 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->t9 bop uop h m s0 s->j1 bop uop goal f l s->n0 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t4 bop uop p s z2 c ->
    j1 bop uop goal i l c ->
    O2 bop uop p (m.getLastD 0) s z2 c /\
    n0 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:O2 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g9,hz,hs,s1⟩;exact ⟨A,m0,g9,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BT h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      jJ d.reverse h z1 s0 s (hp ▸ b0)
     rcases lC o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n3 bop uop d.reverse.length e1 d3 l3 :=
        Cd (jR p0 a0) e4
       have a2:j1 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BP];omega,q,by simpa using e⟩⟩
       have l1:l6 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Kq a2
       have h0:l6 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        F3 (Lm k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Lk h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:j1 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:j1 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BP];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BP];omega,d1,by simpa using h1⟩⟩
       have e3:j1 bop uop goal o ys s0 :=
        Ky (jD a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:K0 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact jU d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':t9 bop uop (h+p.toNat) (m++[z2]) s0 c:=lD b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma lF {k nu:ℕ} {g:ac ℕ} (h:l6 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n0 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Lk h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j1 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  lS t (fun xs=>∃ s ⊆ g,j1 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=kG y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma nL {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma nZ {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma U1 {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 nL L f c e d
lemma C8 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 nZ L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma nN {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma V0 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma nX {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma i4 (a b:ℕ):land a b=a&&&b:=rfl
lemma i1 (a b:ℕ):lor a b=a|||b:=rfl
lemma w9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i9 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma X2 (x l:ℕ):d5 x l=(x/64^l) % 64:=by
 unfold d5;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma p9 (x:ℕ):d5 x 0=x % 64:=by rw[X2];simp
lemma p8 (x l:ℕ):d5 x (l+1)=d5 (x/64) l:=by rw[X2,X2,Nat.div_div_eq_div_mul,ch,ci]
lemma x9 (x y l:ℕ):d5 (x&&&y) l=d5 x l&&&d5 y l:=by unfold d5;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma v9 (x y l:ℕ):d5 (x|||y) l=d5 x l|||d5 y l:=by unfold d5;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ch:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 x l+d5 y l < 64)->x+y < 64^L/\∀ l < L,d5 (x+y) l=d5 x l+d5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[p9] using c 0 (AG L)
  have d:∀ l < L,d5 (x/64) l+d5 (y/64) l < 64:=fun l h=>by
   simpa[p8] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[p9,p9,p9,f]
    | succ l=>rw[p8,p8,p8,g];exact e l (cw h)
lemma n1:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 y l<=d5 x l)->x - y < 64^L/\∀ l < L,d5 (x - y) l=d5 x l - d5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[p9] using g 0 (AG L)
  have c:∀ l < L,d5 (y/64) l<=d5 (x/64) l:=fun l e=>by
   simpa[p8] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d5 b l<=d5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cf (by simpa[ch,ci] using v);have hb':b/64 < 64^k:=cf (by simpa[ch,ci] using t);have hhd:b % 64<=a % 64:=by simpa[p9] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[p8] using h (l+1) (BA e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[p9,p9,p9,f]
  | succ l=>rw[p8,p8,p8,j];exact d l (cw e)
def g4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g4 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma v8:∀ (L x:ℕ),x < 64^L->(x&&&g4 L=g4 L<->∀ l < L,32<=d5 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g4]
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
  rw[d];unfold g4;have t:(32+64*g4 L) % 64=32:=by omega
  have y:(32+64*g4 L)/64=g4 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[p9];exact z
    | succ l=>rw[p8];exact m l (cw p)
  . intro h;exact ⟨by simpa[p9] using h 0 (AG L),
     fun l p=>by simpa[p8] using h (l+1) (BA p)⟩
lemma V3 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d5 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m2],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold m2;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[p9];simp only[BB];omega
    | succ l =>
     rw[p8];have f:((32+K - p.2)+64*m2 K d)/64=m2 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma v7 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Dp {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma X8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma mA {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma kR {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma lE {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma mB {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma mJ {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v0 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def o5:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o5 n
lemma lJ (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o5;rw[ch,ci];omega
lemma Cf (L l:ℕ) (e:l < L):d5 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o5;cases l with
  | zero=>rw[p9];omega
  | succ l =>
   rw[p8];have c:(1+64*o5 L)/64=o5 L:=by omega
   rw[c];exact d l (cw e)
lemma jI (L:ℕ):g4 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g4 o5;rw[c];omega
lemma kW (L:ℕ):shiftRight (g4 L) 5=o5 L:=by
 change (g4 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,jI];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Dg (x y l:ℕ):d5 (x^^^y) l=d5 x l^^^d5 y l:=by unfold d5;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma kS:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d5 x l=d5 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[p9] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[p8] using c (l+1) (BA h))
  omega
lemma mK {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma mV {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma W5 (a b:ℕ):a<=a|||b:=by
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
lemma I3 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact W5 (a&&&b) a
lemma Cl (a b:ℕ):a&&&b<=b:=by rw[bj];exact I3 b a
lemma Dj {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact W5 a b
end BitPacked
section MaskOps
def f6 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g6 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j4 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma nP (M a b:ℕ):f6 M a b=f6 M b a:=by simp[f6,bj,bh,Finset.pair_comm]
lemma D2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma F9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma O4 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma O3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ld {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j4 c o (a&&&c)) (p:j4 c o (b&&&c)) (q:z ∈ f6 M a b):j4 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f6 c t s):=by
 simp only[f6,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D2] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,D2];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[F9] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,O3 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,O3 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Le {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j4 c h (a&&&c)) (i:z ∈ g6 M a):j4 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g6 c o):=by
 simp only[g6,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[O4 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def h5 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma B3 (c w:ℕ):h5 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h5;simp
lemma Dd {d x y:ℕ} {c:ac ℕ} (h:j4 d c y):j4 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma V2 {c a b z:ℕ} {h:ac ℕ} (d:h5 c a=AC) (e:j4 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j4 c h (z&&&c):=by
 rcases (B3 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D2,g];exact inl (by simp)
 . rw[F9,g,Nat.zero_or];exact e
 . rw[D2,f,bj,bi,cg];exact e
 . rw[F9,f,bh,O3 (by rw[bi,cg])];exact inr (inl rfl)
lemma Kl {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),j1 (f6 M) (g6 M) f nu zs s->(∀ w ∈ s,j4 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h5 d w=AC)).card<=zs.length/\l6 (f6 d) (g6 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h5 d f=AB:=by cases h:h5 d f;rfl;exact ((B3 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>h5 d w=AC)=∅:=by ext x;simp only[be,bf,BR,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j4 d t (w&&&d))->∀ w ∈ insert z c,j4 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Dd (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)) (c.filter (fun w=>h5 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>h5 d w=AC)).card <= (if h5 d a=AC then 1 else 0)+(if h5 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f6] using (be.mp hz).1
    have v:h5 d a=AC->h5 d b=AC->h5 d z=AC:=fun j l=>by
     rw[B3] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D2];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[F9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h5 d a=AC\/h5 d b=AC\/h5 d z=AC
    . have i:j4 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact V2 j a1 d3
       . exact V2 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((B3 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:h5 d a<;>cases l:h5 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ld t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:h5 d z=h5 d a:=by
     rw[e3,Bool.eq_iff_iff,B3,B3,O4 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h5 d w=AC)).card <= (c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if h5 d a=AC then {a} else ∅) (c.filter (fun w=>h5 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h5 d w=AC)).card=(c.filter (fun w=>h5 d w=AC)).card+(if h5 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:h5 d a=AC
    . have i:j4 d t (z&&&d):=((B3 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,F3 r (by omega)⟩
    . rcases Le c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,F3 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y8:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y8 l
lemma Dh (l:W aa) (i:ℕ):(y8 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y8]
 | cons b l c =>
  cases i with
  | zero=>simp only[y8,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y8];cases b
   . simp
   . simp;omega
lemma Y7 (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma wY (c:W (ℕ×ℕ)) (w:ℕ):t8 c w=y8 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t8 e w))) (CC 2 (t8 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[Y7,f,bu,y8];cases w.testBit d.1<;>simp
lemma wX (c:W (ℕ×ℕ)) (w:ℕ):t7 c w=y8 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t7 e w))) (CC 2 (t7 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[Y7,f,bu,y8];cases w.testBit d.2<;>simp
lemma Lv {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BZ];by_cases h:r < l.length<;>simp[h]
lemma v4 (c:W (ℕ×ℕ)) (w r:ℕ):(t8 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[wY,Dh,Lv]
lemma v3 (c:W (ℕ×ℕ)) (w r:ℕ):(t7 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[wX,Dh,Lv]
lemma oG (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a&&&b)=t8 c a&&&t8 c b:=by apply au;intro r;rw[aq,v4,v4,v4];split_ifs<;>simp
lemma oT (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a|||b)=t8 c a|||t8 c b:=by apply au;intro r;rw[ar,v4,v4,v4];split_ifs<;>simp
lemma oE (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a&&&b)=t7 c a&&&t7 c b:=by apply au;intro r;rw[aq,v3,v3,v3];split_ifs<;>simp
lemma oM (c:W (ℕ×ℕ)) (a b:ℕ):t7 c (a|||b)=t7 c a|||t7 c b:=by apply au;intro r;rw[ar,v3,v3,v3];split_ifs<;>simp
lemma oH {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):t8 c (M^^^a)=(2^c.length - 1)^^^t8 c a:=by
 apply au;intro r;rw[ax,aw,v4,v4];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma oF {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):t7 c (M^^^a)=(2^c.length - 1)^^^t7 c a:=by
 apply au;intro r;rw[ax,aw,v3,v3];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def P0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dk (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dk (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dk (p,q)).map fun q=>(p,q))
lemma Cq (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v6 M c d<->g ∈ P0 M c d:=by
 simp only[v6,P0,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Dk (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Da (M c:ℕ) (e:W ℕ):∀ f ∈ v6 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Cq] at d;simp only[P0,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j9 where
 | nil:j9
 | cons:J->ℕ->ℕ->j9->j9
inductive g2 where
 | nil:g2
 | cons:J->ℕ->ℕ->ℕ->g2->g2
inductive e9 where
 | nil:e9
 | cons:J->aa->ℕ->ℕ->e9->e9
section FastEval
def z3 (n:ℕ) (f:ℕ->aa):aa:=f n
def U0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j5 (n:ℕ) (f:ℕ->aa):z3 n f=f n:=rfl
lemma Ee {α:Type} (n:ℕ) (f:ℕ->α):U0 n f=f n:=rfl
lemma g0 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma P6 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g3 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j3 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def G6 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma oI (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j3 c a b s=AC:=by
 unfold j3;simp only[i9];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma nT (c a s:ℕ) (h:c=0\/c=a\/c < s):G6 c a s=AC:=by
 unfold G6;simp only[i9];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma D6 (c a b s:ℕ):j3 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold j3;simp only[i9];by_cases i:beq c 0=AC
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
def e6 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def b9 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma y5 (d:aa):b9 d []=0:=rfl
lemma o6 (d:aa) (w:J) (c:W J):b9 d (w::c)=(e6 d w)|||b9 d c:=rfl
lemma B4 (d:aa) (c e:W J):b9 d (c++e)=b9 d c|||b9 d e:=by
 induction c with
 | nil=>simp[y5]
 | cons x xs f=>simp[o6,f,bg]
lemma z5 (d:aa) (l:W J):b9 d l.reverse=b9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,B4,c,o6,o6,y5,co,bh]
lemma m9 (d:aa) (c:W J) (r:ℕ):(b9 d c).testBit r=c.any (fun w=>(e6 d w).testBit r):=by
 induction c with
 | nil=>simp[y5]
 | cons w c e=>simp[o6,e]
def c7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def K2 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=K2 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g9::_=>lor (e6 d w2) g9::e
  | _,[]=>[0]
lemma mZ (d:aa):∀ c:W J,K2 d c=match c with | []=>[] | _::e=>b9 d e::K2 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold K2
   simp only[f];rfl
lemma g8 (c:W J):c7 c=b9 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c7 c)=lor w.s0 (b9 AB c);rw[d]
lemma k5 (c:W J):e7 c=b9 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e7 c)=lor w.s1 (b9 AC c);rw[d]
def j0:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (j0 tl)
lemma U6 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(j0 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[j0,i1,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Lp {w:J} {ws:W J} (d:w ∈ ws):w.tt<=j0 ws :=
 Dj (fun _ c=>U6 d c)
lemma lH {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (j0 ws) :=
 Dj fun r h=>by
  simp only[i1,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (U6 e d)
lemma lI {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=j0 ws :=
 Dj fun r h=>by
  simp only[i1,ar,ae] at h
  rcases h with f | e
  . exact U6 d f
  . exact U6 c e
def f2:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma J1 (c:W J):AV (f2 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma mC (d:aa) (c:W J):b9 d (f2 c)=b9 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,o6,z5]
lemma F4 (c:W J):c7 (f2 c)=c7 c:=by rw[g8,g8,mC]
def j7:W J->j9
 | []=>.nil
 | w::tl=>.cons w (c7 tl) (lor w.tt (j0 tl)) (j7 tl)
def e5:W J->g2
 | []=>.nil
 | w::tl=>.cons w (e7 tl) (c7 tl) (lor w.tt (j0 tl)) (e5 tl)
def f3 (ck:J->aa):W J->e9
 | []=>.nil
 | w::tl=>.cons w (ck w) (e7 tl) (lor w.tt (j0 tl)) (f3 ck tl)
def P4 (l:j9):W J:=j9.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m7 (l:g2):W J:=g2.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m5 (l:e9):W J:=e9.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma lG (c:W J):P4 (j7 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::P4 (j7 d)=w::d;rw[e]
lemma k4 (c:W J):m7 (e5 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m7 (e5 d)=w::d;rw[e]
lemma o4 (e:J->aa) (c:W J):m5 (f3 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m5 (f3 e d)=w::d;rw[f]
def X4 (ws:W J) (s0 tt:ℕ) (sl:j9) (k:ℕ->ℕ->j9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j9->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def X5 (ws:W J) (s0 s1 tt:ℕ) (sl:g2) (k:ℕ->ℕ->ℕ->g2->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g2->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def W6 (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def V4 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def O7 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Q2 (ws:W J) (k:ℕ->g2->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>X5 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Eb (pz d:ℕ) (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>O7 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Ml (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>W6 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Lx (ws:W J) (k:ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>V4 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Ed (ws:W J) (k:ℕ->j9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>X4 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma mD (d:W J):∀ c k,X4 d (c7 c) (j0 c) (j7 c) k=k (c7 (d.reverse++c)) (j0 (d.reverse++c)) (j7 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change X4 e (c7 (w::c)) (j0 (w::c)) (j7 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma mE (d:W J):∀ c k,X5 d (c7 c) (e7 c) (j0 c) (e5 c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (j0 (d.reverse++c)) (e5 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change X5 e (c7 (w::c)) (e7 (w::c)) (j0 (w::c)) (e5 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma kO (d:W J):∀ c k,W6 d (c7 c) (e7 c) (j0 c) (f3 (fun _=>AB) c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (j0 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change W6 e (c7 (w::c)) (e7 (w::c)) (j0 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma lV (e c:ℕ) (f:W J):∀ d k,O7 e c f (c7 d) (e7 d) (j0 d) (f3 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c7 (f.reverse++d)) (e7 (f.reverse++d)) (j0 (f.reverse++d)) (f3 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f3 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f3,j]
  change AA (motive:=fun _=>aa)
   (O7 e c g (c7 (w::d)) (e7 (w::d)) (j0 (w::d)) (.cons w AB (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (O7 e c g (c7 (w::d)) (e7 (w::d)) (j0 (w::d)) (.cons w AC (e7 d) (lor w.tt (j0 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma X9 (c:W J) (k:ℕ->j9->aa):Ed c k=k (c7 c) (j7 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change X4 d (c7 []) (j0 []) (j7 []) _=_;rw[mD];simp only[AK,f2,j7];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
lemma G3 (c:W J) (k:ℕ->g2->aa):Q2 c k=k (c7 c) (e5 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change X5 d (c7 []) (e7 []) (j0 []) (e5 []) _=_;rw[mE];simp only[AK,f2,e5];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
lemma X3 (e c:ℕ) (d:W J) (k:ℕ->e9->aa):Eb e c d k=k (c7 d) (f3 (fun w=>beq (land (sub e w.c) c) c) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change O7 e c f (c7 []) (e7 []) (j0 []) (f3 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[lV];simp only[AK,f2,f3];congr 1;change lor a.s0 (c7 f.reverse)=lor a.s0 (c7 f);rw[g8,g8,z5]
lemma Ly (c:W J) (k:ℕ->e9->aa):Ml c k=k (c7 c) (f3 (fun _=>AB) (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change W6 d (c7 []) (e7 []) (j0 []) (f3 (fun _=>AB) []) _=_;rw[kO];simp only[AK,f2,f3];congr 1;change lor a.s0 (c7 d.reverse)=lor a.s0 (c7 d);rw[g8,g8,z5]
def f1:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def e0:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||e0 tl
lemma O6 (c d:W J):f1 (c++d)=f1 c|||f1 d:=by
 induction c with
 | nil=>simp[f1]
 | cons w tl e=>simp[f1,e,bg]
lemma X0 (d c:W J):e0 (d++c)=(f1 d&&&f1 c)|||e0 d|||e0 c:=by
 induction d with
 | nil=>simp[f1,e0]
 | cons w e f=>simp only[cd,e0,f1,O6,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f1 e).testBit r<;>cases (f1 c).testBit r<;>cases (e0 e).testBit r<;>cases (e0 c).testBit r<;>rfl
lemma J0 (l:W J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,O6,c];simp[f1,bh]
lemma Ln (c:W J):f1 c=e7 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f1 d=lor w.s1 (e7 d);rw[e];rfl
lemma O1 (l:W J):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,X0,J0,c];simp only[f1,e0,co,Nat.and_zero];rw[bj,bh]
lemma Dc (c:W J):e0 (f2 c)=e0 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,e0,J0,O1]
lemma jP (d:W J):∀ c k,V4 d (c7 c) (e7 c) (e0 c) (j0 c) (f3 (fun _=>AB) c) k=k (c7 (d.reverse++c)) (e7 (d.reverse++c)) (e0 (d.reverse++c)) (j0 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (e0 c) (land w.s1 (e7 c))=e0 (w::c):=by
   rw[<- Ln];change e0 c|||(w.s1&&&f1 c)=(w.s1&&&f1 c)|||e0 c;exact bh _ _
  change V4 e (c7 (w::c)) (e7 (w::c)) (lor (e0 c) (land w.s1 (e7 c))) (j0 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Lg (d:W J) (k:ℕ->ℕ->e9->aa):Lx d k=k (c7 d) (e0 d) (f3 (fun _=>AB) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change V4 c (c7 []) (e7 []) (e0 []) (j0 []) (f3 (fun _=>AB) []) _=_;rw[jP];simp only[AK,f2,f3]
  have e:lor a.s0 (c7 c.reverse)=c7 (a::c):=by
   change lor a.s0 (c7 c.reverse)=lor a.s0 (c7 c);rw[g8,g8,z5]
  have f:lor (e0 c.reverse) (land a.s1 (e7 c.reverse))=e0 (a::c):=by
   rw[<- Ln,J0,O1];change e0 c|||(a.s1&&&f1 c)=(a.s1&&&f1 c)|||e0 c;exact bh _ _
  rw[e,f]
lemma De (c:W J) (r:ℕ):(f1 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f1]
 | cons w tl d=>simp[f1,d]
lemma I1 (i:W J) (r:ℕ):(e0 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[e0,ar,aq,BO,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[De,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[De,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w4 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z6 (c:W J):∀ s d k,w4 c s d k=k (s|||f1 c) (d|||(s&&&f1 c)|||e0 c):=by
 induction c with
 | nil=>intro s d k;simp[w4,f1,e0]
 | cons w e f =>
  intro s d k;change w4 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f1,i1,bg]
  . simp only[f1,e0,i1,i4];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 e).testBit r<;>cases (e0 e).testBit r<;>rfl
def Mn (ws:g2) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma mN (c:g2):∀ s d k,Mn c s d k=w4 (m7 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def l7 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def A0 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def m8 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>A0 d w|||m8 d tl
lemma W3 (c:ℕ) (d e:W J):m8 c (d++e)=m8 c d|||m8 c e:=by
 induction d with
 | nil=>simp[m8]
 | cons w tl f=>simp[m8,f,bg]
lemma Cp (c:ℕ) (l:W J):m8 c l.reverse=m8 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,W3,d];simp[m8,bh]
lemma lM (c:ℕ) (d:W J) (r:ℕ):(m8 c d).testBit r=d.any (fun w=>(A0 c w).testBit r):=by
 induction d with
 | nil=>simp[m8]
 | cons w tl e=>simp[m8,e]
def o7 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma W9 (c:ℕ) (e:W J):∀ d k,o7 c e d k=(e.all (l7 c)&&k (d|||m8 c e)):=by
 induction e with
 | nil=>intro d k;simp[o7,m8]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (o7 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (o7 c f (lor d w.a0) k) (o7 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i9,g,all_cons,l7,A0,m8,i1,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def P3 (d:ℕ) (ws:g2) (e:ℕ) (k:ℕ->aa):aa:=g2.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma mM (c:ℕ) (e:g2):∀ d k,P3 c e d k=o7 c (m7 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (P3 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (P3 c f (lor d w.a0) k) (P3 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def l4 (f:ℕ) (ws:W J):aa:=w4 ws 0 0 fun _ d=>let e:=xor f d;o7 e ws 0 fun g=>beq g f
lemma F8 (c:ℕ) (d:W J):l4 c d=(d.all (l7 (c^^^e0 d))&&beq (m8 (c^^^e0 d) d) c):=by unfold l4;rw[z6,W9];simp
def Ct (k h g f:ℕ) (i j:W J) (e:g2):aa :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun g9 d2 =>
 Mn e g9 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    o7 d i l fun c1 =>
    o7 d j c1 fun c2 =>
    P3 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A6 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma V1 (g:ℕ) (f:J) (d e:W J) (c:g2):Ct g f.s0 f.s1 f.a0 d e c=l4 g (f::f4 d e (m7 c)):=by
 unfold Ct;rw[z6,z6,mN,z6,F8]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m7 c))|||e0 (m7 c))) =
   e0 (f::f4 d e (m7 c)):=by
  simp only[f4,e0,X0,O6,O1,J0];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m7 c)).testBit r<;>cases (e0 (m7 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m7 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m7 c))
 simp only[i9,mM,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Di (ws:e9) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Lt (c:e9):∀ s d k,Di c s d k=w4 (m5 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def D4 (d:ℕ) (ws:e9) (e:ℕ) (k:ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ls (c:ℕ) (e:e9):∀ d k,D4 c e d k=o7 c (m5 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (D4 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (D4 c f (lor d w.a0) k) (D4 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def I0 (j m k l:ℕ) (e:J) (h i:W J) (f:e9):aa :=
 w4 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w4 i s1 d1 fun g9 d2 =>
 Di f g9 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (o7 d h (lor g e.s0) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o7 d h (lor g e.a0) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (o7 d h (lor g e.s1) fun c1 =>
      o7 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Kn (i:ℕ) (h c:J) (e f:W J) (d:e9):I0 i h.s0 h.s1 h.a0 c e f d=l4 i (h::c::f4 e f (m5 d)):=by
 unfold I0;rw[z6,z6,Lt,z6,F8]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f1 e)|||e0 e) |||
    ((lor h.s1 c.s1|||f1 e)&&&f1 f)|||e0 f) |||
    (((lor h.s1 c.s1|||f1 e)|||f1 f)&&&f1 (m5 d))|||e0 (m5 d))) =
   e0 (h::c::f4 e f (m5 d)):=by
  simp only[f4,e0,f1,X0,O6,O1,J0,i4,i1];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f1 e).testBit r <;>
  cases (e0 e).testBit r<;>cases (f1 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f1 (m5 d)).testBit r<;>cases (e0 (m5 d)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (h::c::f4 e f (m5 d)) from congrArg (i^^^·) j];set g:=i^^^e0 (h::c::f4 e f (m5 d))
 simp only[i9,Ls,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,i1,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def U7 (k h g f:ℕ) (i j:W J) (e:e9):aa :=
 w4 i g 0 fun s1 d1 =>
 w4 j s1 d1 fun g9 d2 =>
 Di e g9 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   o7 d i l fun c1 =>
   o7 d j c1 fun c2 =>
   D4 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma U3 (g:ℕ) (f:J) (d e:W J) (c:e9):U7 g f.s0 f.s1 f.a0 d e c=l4 g (f::f4 d e (m5 c)):=by
 unfold U7;rw[z6,z6,Lt,z6,F8]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m5 c))|||e0 (m5 c))) =
   e0 (f::f4 d e (m5 c)):=by
  simp only[f4,e0,X0,O6,O1,J0];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m5 c)).testBit r<;>cases (e0 (m5 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m5 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m5 c))
 simp only[i9,Ls,W9,f4,all_cons,all_append,all_reverse,
  l7,A0,m8,W3,Cp,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Dv (d:ℕ) (ws:W J)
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
lemma Lz (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Dv c s r q p o=match s.filter (fun w=>!l7 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
 have t:∀ (l:W J) (g:W J) (e h:ℕ),
   (g=[]/\e=0/\h=0 \/
    (∃ d,g=[d]/\e=succ d.tt/\h=0) \/
    (∃ d j,g=[d,j]/\e=succ d.tt/\h=succ j.tt)) ->
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun e h=>AA (AA (p (AN e) (AN h)) (q (AN e)) (beq h 0)) r (beq e 0))
    (fun w _ i e h=>AA (AA (AA (AA o (i e (succ w.tt)) (beq h 0)) (i (succ w.tt) 0) (beq e 0)) (i e h) (beq (land c w.a0) 0)) (i e h) (beq (land c w.s0) 0))
    l e h =
   match g++l.filter (fun w=>!l7 c w) with
   | []=>r
   | [d]=>q d.tt
   | [d,j]=>p d.tt j.tt
   | _::_::_::_=>o:=by
  intro l;induction l with
  | nil=>intro g e h f;rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩<;>rfl
  | cons w tl i =>
   intro g e h f;dsimp only;rw[BL];have m:(!l7 c w)=!((beq (land c w.s0) 0)||(beq (land c w.a0) 0)):=rfl;rw[m];cases hs:beq (land c w.s0) 0
   . cases ha:beq (land c w.a0) 0
     . simp only[an,ai,↓reduceIte];rcases f with ⟨rfl,rfl,rfl⟩ | ⟨d,rfl,rfl,rfl⟩ | ⟨d,j,rfl,rfl,rfl⟩
       . exact i [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i9,↓reduceIte] using this
       . simp only[cd,Nat.beq,i9];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Dv;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Mi (d:ℕ) (ws:e9)
  (k0:aa) (k1:ℕ->aa) (k2:ℕ->ℕ->aa) (k3:aa):aa :=
 e9.rec (motive:=fun _=>ℕ->ℕ->aa)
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
lemma Lr (d:ℕ) (m:e9) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Mi d m j i h g=Dv d (m5 m) j i h g:=by
 have o:∀ (l:e9) (c e:ℕ),
   e9.rec (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ _ _ _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    l c e =
   AD (motive:=fun _=>ℕ->ℕ->aa)
    (fun c e=>AA (AA (h (AN c) (AN e)) (i (AN c)) (beq e 0)) j (beq c 0))
    (fun w _ f c e=>AA (AA (AA (AA g (f c (succ w.tt)) (beq e 0)) (f (succ w.tt) 0) (beq c 0)) (f c e) (beq (land d w.a0) 0)) (f c e) (beq (land d w.s0) 0))
    (m5 l) c e:=by
  intro l;induction l with
  | nil=>intro _ _;rfl
  | cons w _ _ _ tl f=>intro c e;dsimp only[m5];rw[f c (succ w.tt),f (succ w.tt) 0,f c e];rfl
 exact o m 0 0
def H0 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma oU (z:ℕ) (c:W J):H0 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (H0 z d) AC (beq z x.tt)=_;rw[i9,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w5 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (H0 z ws)) AB (beq z d)) AB (beq z 0)
def n8 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (H0 z ws)) AB (beq z 0)
def n9 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (H0 z ws)) AB (beq z d)
lemma Lw {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w5 c z d=AC:=by
 unfold w5;simp only[i9,oU]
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
lemma jS {c z:ℕ} {d:W J} (h:w5 c z d=AC):n8 z d=AC:=by unfold w5 at h;unfold n8;simp only[i9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
lemma kB {c z:ℕ} {d:W J} (h:w5 c z d=AC):n9 c z d=AC:=by unfold w5 at h;unfold n9;simp only[i9] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:H0 z d<;>simp_all
def Fb (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Mv (d:W J):∀ c k,Fb d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Fb d (x::c) k=_;rw[e];simp
def Ef (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Mr (d c:W J):∀ k,Ef d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Ef e c (fun r=>k (x::r))=_;rw[f];rfl
def Dq (l:j9) (d:W J) (k:W J->aa):aa :=
 j9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Dr (l:g2) (d:W J) (k:W J->aa):aa :=
 g2.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Dl (l:e9) (d:W J) (k:W J->aa):aa :=
 e9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Me (l:j9):∀ c k,Dq l c k=k ((P4 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Dq d (w::c) k=_;rw[e];simp[P4]
lemma Mf (l:g2):∀ c k,Dr l c k=k ((m7 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Dr d (w::c) k=_;rw[e];simp[m7]
lemma Md (l:e9):∀ c k,Dl l c k=k ((m5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Dl d (w::c) k=_;rw[e];simp[m5]
def t1:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t1 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Cr (c:W J) (h:J):t1 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t1 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def m3 (f e d:W J):W J :=
 match t1 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma mT (c:W J) (h:J) (e d:W J):m3 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[m3,Cr]
lemma B5 (f e c:W J):AV (m3 f e c) (f4 f e c):=by
 unfold m3 f4;cases f with
 | nil=>simp only[t1,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Cr,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def O0 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Ef e initP fun m=>k hasH h m)
lemma Co (f g:W J) (k:aa->J->W J->aa):O0 f g k=match t1 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c AC x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match t1 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,t1 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t1 i).trans (Cr _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t1,r])
 unfold O0;rw[v];cases t1 f with
 | none=>simp[Mr]
 | some p=>simp[Mr]
def Y3 (e f:W J) (d:j9) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dq d m fun r0=>AA (k r0) (k (h::r0)) hasH
def A3 (e f:W J) (d:g2) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dr d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z9 (e f:W J) (d:e9) (k:W J->aa):aa :=
 O0 e f fun hasH h m=>Dl d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma nH (d e:W J) (c:j9) (k:W J->aa):Y3 d e c k=k (m3 d e (P4 c)):=by
 unfold Y3 m3;rw[Co];cases t1 d with
 | none=>simp[Me]
 | some p=>simp[Me]
lemma t0 (d e:W J) (c:g2) (k:W J->aa):A3 d e c k=k (m3 d e (m7 c)):=by
 unfold A3 m3;rw[Co];cases t1 d with
 | none=>simp[Mf]
 | some p=>simp[Mf]
lemma z7 (d e:W J) (c:e9) (k:W J->aa):z9 d e c k=k (m3 d e (m5 c)):=by
 unfold z9 m3;rw[Co];cases t1 d with
 | none=>simp[Md]
 | some p=>simp[Md]
lemma nR {f e:W J} (h:AV f e):f1 f=f1 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f1,g]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma nQ {f e:W J} (h:AV f e):e0 f=e0 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=nR ‹_›;simp[e0,i,g]
 | swap x y l=>simp only[e0,f1];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (e0 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma mL (c:ℕ) {g f:W J} (h:AV g f):m8 c g=m8 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[m8,i]
 | swap x y l=>simp[m8,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Lu (c:ℕ) {e d:W J} (h:AV e d):l4 c e=l4 c d:=by
 rw[F8,F8,nQ h,mL _ h]
 have f:e.all (l7 (c^^^e0 d))=d.all (l7 (c^^^e0 d)):=by
  cases i:e.all (l7 (c^^^e0 d))<;>cases g:d.all (l7 (c^^^e0 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma D0 (f:ℕ) (g:J) (d e c:W J):l4 f (g::m3 d e c)=l4 f (g::f4 d e c) :=
 Lu f (List.Perm.cons g (B5 d e c))
lemma U4 (g:ℕ) (h c:J) (e f d:W J):l4 g (h::c::m3 e f d)=l4 g (h::c::f4 e f d) :=
 Lu g (List.Perm.cons h (List.Perm.cons c (B5 e f d)))
lemma J4 (d:aa) {g f:W J} (h:AV g f):b9 d g=b9 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[o6,i]
 | swap x y l=>simp[o6,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w6 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Mj (c:ℕ) (d:W J):w6 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w6];rfl
  | cons _ _=>simp[w6]
def w7 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def C2 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y7 (c:W J):h8 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h8 _+1=_+1;rw[d]
def j6 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j8 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Dw (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c7 l) (c7 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Fb l j fun r =>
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
     (w5 k tt ws))
    (beq (land f d) d))
  (G6 ls a.tt tt)
def u0 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Dw k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev r9:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g2->ℕ->aa
abbrev u8:=J->aa->J->aa->ℕ->ℕ->W J->W J->e9->ℕ->aa
abbrev M4:=J->J->W J->W J->j9->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def B0 (j m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def M8 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def M7 (ls:ℕ) (g m:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def E0 (ls:ℕ) (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D8 (j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def D9 (ls:ℕ) (m j:r9) (a:J) (k:W J) (l:g2) (m0:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D8 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def E1 (f i:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (B0 f i a h g [] e d))
  l2 d p1 p0
def K6 (ls:ℕ) (e h:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (M7 ls e h a i g [] f d) (M8 ls e h a i g [] f d) (ble a.tt ls))
     (B0 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def E2 (ls:ℕ) (i g:r9) (l2:g2) (d:W J) (p1 p0:ℕ):aa :=
 g2.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (D9 ls i g a2 h e [] f d) (E0 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def p3 (ls:ℕ) (d e:r9) (l2:g2):aa :=
 AA
  (g2.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (K6 ls d e l2 [] 0 0)
     (AA (E2 ls d e f [a] a.s1 a.s0) AC (B0 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (E1 d e l2 [] 0 0)
  (beq ls 0)
def V5 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j9) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j6 d tt k l h g m a b fun nw =>
     Y3 n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n8 tt ws))
  (beq (land f e) e)
def W1 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j9) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j8 d tt l m h g n a b fun nw =>
     Y3 o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n9 k tt ws))
  (beq (land f e) e)
def F6 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j9) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (V5 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def B6 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j9) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (W1 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Bj (m:ℕ) (dA dO:M4) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Em (n ls:ℕ) (dO:M4) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
def Dy (n:ℕ) (dO:M4) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def El (m ls:ℕ) (dA dO:M4) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
    (AA (Dy m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Eo (g ls:ℕ) (dA dO:M4) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (El g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Em g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def En (g:ℕ) (dA dO:M4) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Bj g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def F7 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j9):aa :=
 let dA:=V5 e d pz f ws
 let dO:=W1 k e d pz f ws
 AA
  (j9.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (Q2 ws fun _ l2 =>
      p3 ls
       (fun a b _ _ m g l n h tt=>F6 i e d pz f ws a b m g l n (j7 (m7 h)) tt)
       (fun a b _ _ m g l n h tt=>B6 k i e d pz f ws a b m g l n (j7 (m7 h)) tt)
       l2)
     (AA (Eo i ls dA dO j [a] a.s0) AC (Bj i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (En i dA dO o [] 0)
  (beq ls 0)
def Y1 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g2) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j6 e tt n u m l x a b fun nw=>A3 v z s fun r=>k nw r)
     (j8 e tt n u m l x a b fun nw=>A3 v z s fun r=>k nw r)
     t)
   (AA (n8 tt ws) (n9 z0 tt ws) t)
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
def O8 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 p3 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (Y1 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (Y1 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def T3 (h j:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Jg (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Jf (ls:ℕ) (f j:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Es (ls:ℕ) (h:u8) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Ea (h:u8) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Er (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Ea h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Et (e i:u8) (l1:e9) (g:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (T3 e i a ka h f [] d))
  l1 g p1
def Eu (ls:ℕ) (d g:u8) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Jf ls d g a ka h f [] e) (Jg ls d g a ka h f [] e) (ble a.tt ls))
     (T3 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Ev (ls:ℕ) (h f:u8) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Er ls h f a2 ka2 g d [] e) (Es ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def y4 (ls:ℕ) (d e:u8) (l1:e9):aa :=
 AA
  (e9.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (Eu ls d e l1 [] 0)
     (AA (Ev ls d e f [a] a.s1) AC (T3 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Et d e l1 [] 0)
  (beq ls 0)
def O9 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j6 d tt f i h e l a b fun nw=>z9 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 tt ws)
def P2 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j8 d tt f i h e m a b fun nw=>z9 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n9 l tt ws)
def G0 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j6 e tt m s h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n8 tt ws)) (I0 q h g l d n p k)) (A6 q j h l d.s0 d.a0)) (beq (land i f) f)
def G2 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j8 e tt m t h g l a b fun nw=>z9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n9 s tt ws)) (I0 q h g l d n p k)) (A6 q j h l d.s0 d.a0)) (beq (land i f) f)
def Db (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:e9) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j6 e tt i n h g o a b fun nw=>z9 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n8 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Df (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:e9) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j8 e tt i o h g p a b fun nw=>z9 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n9 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def I5 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (O9 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def I8 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (P2 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def V9 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e9) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (G0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (O9 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def W2 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (G2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (P2 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Db j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (G0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (G0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (O9 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p7 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:e9) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Df j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (G2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (G2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (P2 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def P7 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (I5 l e d pz h ws a b j f i k g tt)
       (V9 l e d pz h ws a b b j f i k g tt) kb)
  (AA (V9 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def Q1 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (I8 i m e d pz h ws a b k f j l g tt)
       (W2 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (W2 i m e d pz h ws a b a k f j l g tt)
       (p7 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Cv (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:e9):aa :=
 y4 ls (fun a _ b _=>I5 g e d pz f ws a b)
        (fun a _ b _=>I8 h g e d pz f ws a b) l1
def Ds (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Eb pz e ws fun _ i =>
  y4 ls (P7 g e d pz f ws) (Q1 h g e d pz f ws) i
def Dt (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I5 l e d pz k ws
 let drO:=I8 m l e d pz k ws
 let doA:=P7 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y4 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Du (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I5 l e d pz k ws
 let drO:=I8 m l e d pz k ws
 let doA:=P7 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y4 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def K4 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9):aa :=
 AA
  (Mi (xor i dup) l1d
   (AA (u0 g i e h ls pz AC j ws ws []) AC (Ds g i e d ls pz f ws))
   (fun v1=>AA (u0 g i e h ls pz AC j ws ws []) AC (Dt g i e d ls pz f ws l1d v1))
   (Du g i e d ls pz f ws l1d)
   (Cv g i e d ls pz f ws l1d))
  (AA (u0 g i e h ls pz AC j ws ws []) AC
   (Eb pz e ws fun _ k =>
    y4 ls (p5 i e d pz AC f ws) (p7 g i e d pz AC f ws) k))
  (beq h i)
def Cs (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (t o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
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
        z9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n8 tt ws))
      (U7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Cw (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (u o:ℕ) (p s:W J) (k:e9) (tt:ℕ):aa :=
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
        z9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n9 t tt ws))
      (U7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Do (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j6 g tt w z0 j i p a b fun nw=>A3 n o f fun r=>k nw r)
     (j8 g tt w z0 j i p a b fun nw=>A3 n o f fun r=>k nw r)
     z)
    (AA (n8 tt ws) (n9 zb tt ws) z)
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
       (Ct q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p3 ls z2 za l2
def Q5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:e9):aa :=
 AA
  (y4 ls (fun a _ b _=>Cs h e d pz f ws a b)
          (fun a _ b _=>Cw i h e d pz f ws a b) j)
  (Q2 ws fun _ l2=>Do i h e d ls pz f ws l2)
  (beq g h)
def Q6 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g2):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g2) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j6 g tt h l w p z a b fun nw=>A3 m o f fun r=>k nw r)
      (j8 g tt h l w p z a b fun nw=>A3 m o f fun r=>k nw r)
      v)
    (AA (n8 tt ws) (n9 za tt ws) v)
  AA (AA (AA (let q:=sub (sub e a.c) b.c
    AA AB
     (t fun nw r =>
      let c:=AA (nw::b::a::r) (nw::a::b::r) m.isEmpty
      AA (j tt q c) (AA AB (j tt q c) (l4 u c)) y)
     (beq (land q d) d)) AC (AA AB
    (let z0:=sub e b.c
     AA AB (t fun nw r=>j tt z0 (nw::b::r)) (beq (land z0 d) d))
    (beq (lor n b.s1) u))) AC (AA AB
    (let z1:=sub e a.c
     AA AB (t fun nw r=>j tt z1 (nw::a::r)) (beq (land z1 d) d))
    (beq (lor n a.s1) u))) AC (AA AB (t fun nw r=>j tt e (nw::r)) (beq n u))
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:g2) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 p3 ls x z2 l2
def X6 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let d:=succ nk
 AA (AA AB
  (AA
   (Q2 ws fun f l2=>AA AB (O8 k j h e d sz ls pz g ws l2) (beq f j))
   (Ed ws fun f l0=>AA AB (F7 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (w6 i ws)
def Y0 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (Q2 ws fun d l2=>AA (u0 h k g d ls pz AC i ws ws []) AC (Q6 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Lx ws fun d dup l1d=>K4 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Ml ws fun d m=>AA (u0 h k g d ls pz AB i ws ws []) AC (Q5 h k g f d ls pz j ws m)) (beq sz e))
  (Ed ws fun d l0=>AA AB (F7 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (w6 l ws)
def y3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w6 d ws,fun _ _ ws=>w6 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w7 AB d f ws,fun _ _ ws=>w7 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>C2 AB h d f ws,fun _ _ ws=>C2 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(X6 h d i g e (succ (succ k2)) ih0,Y0 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l8 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (y3 g d e h f k).2 ls pz ws else (y3 g d e h f k).1 ls pz ws
lemma V7 (e d f g c k:ℕ):y3 e d f g c (k+3)=(X6 e d g c (shiftRight c 5) (k+2) (y3 e d f g c (k+2)).1,Y0 e d g c (shiftRight c 5) (k+2) (y3 e d f g c (k+2)).1 (y3 e d f g c (k+2)).2):=by rfl
def v5 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (b9 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def t5 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n9 v tt ws else n8 tt ws) then [] else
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
 let other:=lor pmCut (b9 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n a.s0 a.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n b.s0 b.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def D5 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=f4 j k g
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  t5 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  D5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k9 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  D5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7 :=
 let tt:=xor h a.tt
 if !G6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (b9 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  J6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t6 (f g e nk:ℕ) (p:aa×g7):W (aa×g7) :=
 let sz:=h8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (b9 AB p.2.ws) g then
   (k9 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k9 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma n6 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma n7 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g7->aa):(v5 d e g i h c).any f=if e then (beq (b9 AB c) d&&f ⟨i,h,c⟩) else if g then (l4 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold v5;cases e<;>cases g<;>cases beq (b9 AB c) d<;>cases l4 d c<;>simp
lemma kE (f a b:J) (d e c:W J):b9 AB (f::a::b::f4 d e c)=lor (c7 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f4,g8,o6,B4,z5,e6,i1];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (b9 AB d).testBit r<;>cases (b9 AB e).testBit r<;>cases (b9 AB c).testBit r<;>rfl
lemma kK (f a:J) (d e c:W J):b9 AB (f::a::f4 d e c)=lor (lor (lor (lor (c7 d) (c7 e)) (c7 c)) f.s0) a.s0:=by
 simp only[f4,g8,o6,B4,z5,e6,i1];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (b9 AB d).testBit r<;>cases (b9 AB e).testBit r<;>cases (b9 AB c).testBit r<;>rfl
def l9 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n9 w tt ws else n8 tt ws) then [] else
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
 let r:=m3 v z p
 let other:=lor pmCut (b9 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v5 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n a.s0 a.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A6 g other j n b.s0 b.a0)
  then v5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma jF (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g7->aa):(l9 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b9 d []) (b9 d e)) [] e c h).any P=(t5 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (b9 d []) (b9 d c)) (f4 [] c e) e h).any P:=by
 have l:lor (lor (b9 d []) (b9 d e)) (b9 d c)=lor (lor (b9 d []) (b9 d c)) (b9 d e):=by
  simp only[y5,i1,Nat.zero_or];exact bh _ _
 have r:m3 [] e c=f4 [] c e:=by simp[m3,f4,t1]
 unfold l9 t5;simp only[l,r,List.isEmpty_nil]
lemma P8 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma jB (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g7->aa):(l9 l s i d j sz m p ws a b (e6 d a) (e6 d b) (lor (b9 d (e++[h])) (b9 d g)) (e++[h]) g f c).any P=(t5 l s i d j sz m p ws b a (e6 d b) (e6 d a) (lor (b9 d (f++[h])) (b9 d g.reverse)) (f4 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (b9 d (e++[h])) (b9 d g)) (b9 d f) =
   lor (lor (b9 d (f++[h])) (b9 d g.reverse)) (b9 d e):=by
  simp only[B4,o6,y5,z5,i1,co];apply au;intro r;simp only[ar];cases (b9 d e).testBit r<;>cases (e6 d h).testBit r<;>cases (b9 d g).testBit r<;>cases (b9 d f).testBit r<;>rfl
 have hr:m3 (e++[h]) g f=f4 (f++[h]) g.reverse e:=by simp[mT,f4]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j3 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[P8 c a.tt b.tt];cases h1:j3 m a.tt b.tt _<;>cases h2:j3 m b.tt a.tt _
  . rfl
  . exfalso;rw[D6] at h2;rw[(D6 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[D6] at h1;rw[(D6 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l9 t5;dsimp only;rw[v]
 simp only[y,hr,a1,P8 c a.tt b.tt,t,a0,P8 c a.b b.b,
  P8 c a.lo b.lo,P8 c a.hi b.hi,q]
 cases j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then n9 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else n8 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma F5 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BT d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BT d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma u9 {c a b z:ℕ} (h:j3 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (D6 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma J9 {c a b z:ℕ} (h:c < z):j3 c a b z=AC:=(D6 ..).mpr (inr (inr (inr h)))
lemma Mp {c a b z:ℕ} (h:b=c):j3 c a b z=AC:=(D6 ..).mpr (inr (inr (inl h)))
lemma jE (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g7->aa):∀ j g,(D5 q v i d e sz ls pz ws a (e6 d a) l j g (lor (b9 d l) (b9 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(t5 q v i d e sz ls pz ws a b (e6 d a) (e6 d b) (lor (b9 d l) (b9 d (o++g))) (f4 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (b9 d p) (b9 d m)) (e6 d b)=lor (b9 d p) (b9 d (b::m)):=fun p m b=>by
  change (b9 d p|||b9 d m)|||e6 d b=b9 d p|||(e6 d b|||b9 d m);rw[bg,bh (b9 d m) (e6 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[D5,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[D5,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases F5 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma jG (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g7->aa):∀ l f,(k9 p r j d i sz ls pz ws l f (b9 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(t5 p r j d i sz ls pz ws a b (e6 d a) (e6 d b) (lor (b9 d (m++f)) (b9 d g)) (f4 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (b9 d v) (e6 d x)=b9 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,b9 d f=lor (b9 d f) (b9 d []):=fun f=>by change b9 d f=b9 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k9,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[k9,ap,ae,q,ih (a::f)];rw[h0 f,jE];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases F5 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Kg (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g7->aa):(k9 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f2 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) g e c s).any P=AC:=by
 have o:=jG j m i d f y ls z p P p [];simp only[y5,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then t5 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) (f4 g e c) c s
   else l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (b9 d g) (b9 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases F5 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jF] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,jB,AO] using r
 cases p with
 | nil=>simp only[f2];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f2];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma Y6 (x:J) (c:W J):lor (e7 c) x.s1=e7 (x::c):=bh _ _
lemma G9 (x:J) (c:W J):lor (c7 c) x.s0=c7 (x::c):=bh _ _
lemma A4 (p m:W J) (x:J):lor (lor (e7 p) (e7 m)) x.s1=lor (e7 p) (e7 (x::m)):=by change (e7 p|||e7 m)|||x.s1=e7 p|||(x.s1|||e7 m);rw[bg,bh (e7 m) x.s1]
lemma q0 (p m:W J) (x:J):lor (lor (c7 p) (c7 m)) x.s0=lor (c7 p) (c7 (x::m)):=by change (c7 p|||c7 m)|||x.s0=c7 p|||(x.s0|||c7 m);rw[bg,bh (c7 m) x.s0]
lemma Y5 (p:W J):e7 p=lor (e7 p) (e7 []):=by change e7 p=e7 p|||0;simp
lemma G8 (p:W J):c7 p=lor (c7 p) (c7 []):=by change c7 p=c7 p|||0;simp
lemma pU (a:J):a.s1=e7 [a]:=by change a.s1=a.s1|||0;simp
lemma Pu (a:J):a.s0=c7 [a]:=by change a.s0=a.s0|||0;simp
lemma G4 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma C0 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma z8 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma J7 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Kr (o:ℕ) (k2:W J) (y v:r9):let S1 p m:=lor (e7 p) (e7 m)
  let S0 p m:=lor (c7 p) (c7 m)
  let Hit a b e c d :=
   (j3 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e7 d) (S0 e c) (c7 d) e c (e5 d) (land a.tt b.tt)=AC) \/
   (j3 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e7 d) (S0 e c) (c7 d) e c (e5 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p3 o y v (e5 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p3 o y v (e5 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (B0 y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[B0,e5,d2]
  | cons b d ih =>
   intro c o0;unfold B0 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) o0];have hp:∀ t,j3 o a.tt b.tt t=AC:=fun t=>(D6 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (M8 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M8,e5,d2]
  | cons b d ih =>
   intro c g l e1;unfold M8 at ih ⊢;dsimp only[e5];rw[g0,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) g l e1];apply or_congr_left;simp only[i9,P6,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Mp (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,J9 (G4 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (M7 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[M7,e5,d2]
  | cons b d ih =>
   intro c g l e3;unfold M7 at ih ⊢;dsimp only[e5];rw[g0,g0,ae,ae,s];dsimp only[S1,S0];rw[A4,q0,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j3 o a.tt b.tt (lor a.tt b.tt)=AC:=J9 (lt_of_lt_of_le e3 (W5 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i9];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Mp (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,J9 (G4 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (Cl a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (E0 o v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->E0 o v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold E0;simp only[e5];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (j0 d))) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i9] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨J9 (G4 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[A4,q0] at h2;exact inr (ih1 h2)
     . simp only[c3,i9,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (I3 a.tt c2.tt) e1))
      . exact u9 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (j0 d))) o=AB:=C0 (lt_of_lt_of_le m0 (lH (ws:=b::d) b2));simp only[c3,g0,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i9];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (u9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (I3 a.tt b.tt) e1))
       . simp only[C0 (u9 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[A4,q0];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (D8 v a e (e5 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e7 d) (S0 e (m1++c)) (c7 d) e (m1++c) (e5 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[D8,e5,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold D8 at ih ⊢;dsimp only[e5];rw[g0,ae];dsimp only[S1,S0];rw[A4,q0,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (D9 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->D9 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j3 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>J9 (lt_of_lt_of_le e3 (W5 a.tt x.tt));unfold D9;simp only[e5];constructor
   . intro h;cases c3:ble (lor b.tt (j0 d)) o
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i9] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨J9 (G4 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[A4,q0] at h3;exact inr (ih1 h3)
     . simp only[c3,g0,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[A4,q0] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (j0 d)) o
     . simp only[g0,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i9];have s1:=u9 i g l (b1 b (by simp));simp only[C0 (lt_of_lt_of_le s1 (Cl a.tt b.tt)),C0 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[A4,q0];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Lp (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e7 j) (S0 e (m1++c)) (c7 j) e (m1++c) (e5 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Cl a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g0,ae];rcases F5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[A4,q0];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(E1 y v (e5 f) r (e7 r) (c7 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[E1,e5,d1]
  | cons a a1 ih=>intro r o0;unfold E1 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,Y6,G9,ih (a::r) o0,Y5 r,G8 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(K6 o y v (e5 f) r (e7 r) (c7 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[K6,e5,d1]
  | cons a a1 ih =>
   intro r g;unfold K6 at ih ⊢;dsimp only[e5];rw[g0,ae,b0,Y6,G9,ih (a::r) g,Y5 r,G8 r,i9];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (G4 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (E2 o y v (e5 f) r (e7 r) (c7 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->E2 o y v (e5 f) r (e7 r) (c7 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold E2;simp only[e5];constructor
   . intro h;cases c3:ble (lor a2.tt (j0 a0)) o
     . simp only[c3,g0,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Y5 r,G8 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (G4 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[Y6,G9] at h2;exact inr (ih1 h2)
     . simp only[c3,i9,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (j0 a0)) o=AB:=by
      apply C0;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (I3 r1.tt c2.tt) (Lp (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (lI (ws:=a2::a0) k0 k3)
     simp only[c3,g0,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g9 | s0
     . left;rw[Y5 r,G8 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (G4 q)).2 (fun z hz=>b1 z (by simp[hz])) g9
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g9
     . right;rw[Y6,G9];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p3;rw[i9];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e5];rw[i9];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[g0,ae,<- r0,b0,pU,Pu];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma lA (p:J->aa) (r:ℕ) (h j:u8) (l o:r9) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e7 g) c e (f3 p g) tt=l a b f (e7 g) (lor (c7 c) (c7 e)) (c7 g) c e (e5 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e7 g) c e (f3 p g) tt=o a b f (e7 g) (lor (c7 c) (c7 e)) (c7 g) c e (e5 g) tt) (ws:W J):y4 r h j (f3 p ws)=p3 r l o (e5 ws):=by
 have t:∀ a c d e f,T3 h j a (p a) c (f3 p d) e f=B0 l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[T3,B0,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Jg r h j a (p a) c (f3 p d) e f=M8 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Jg,M8,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Jf r h j a (p a) c (f3 p d) e f=M7 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Jf,M7,f3,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Es r j a (p a) c (f3 p d) e f=E0 r o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Es,E0,f3,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Ea j a (p a) c (f3 p d) e f=D8 o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ea,D8,f3,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Er r h j a (p a) c (f3 p d) e f=D9 r l o a c (e5 d) e f (lor (c7 c) (c7 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Er,D9,f3,e5] at m ⊢;rw[hA,hO,q0,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Et h j (f3 p d) c i=E1 l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Et,E1,f3,e5] at m ⊢;rw[G9,m,G8 c,t]
 have y:∀ d c i,Eu r h j (f3 p d) c i=K6 r l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Eu,K6,f3,e5] at m ⊢;rw[G9,m,G8 c,b1,b0,t]
 have v:∀ d c i,Ev r h j (f3 p d) c i=E2 r l o (e5 d) c i (c7 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Ev,E2,f3,e5] at m ⊢;rw[G9,m,G8 c,a1,a0]
 unfold y4 p3;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f3,e5] at hg ⊢;rw[Pu a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Kf (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):F7 r m i d t pz k s (j7 (f2 s))=p3 t (fun a b _ _ f o c g h tt=>F6 m i d pz k s a b f o c g (j7 (m7 h)) tt) (fun a b _ _ f o c g h tt=>B6 r m i d pz k s a b f o c g (j7 (m7 h)) tt) (e5 (f2 s)):=by
 let dA:=V5 i d pz k s;let z:=W1 r i d pz k s;let fA:r9:=fun a b _ _ f o c g h tt=>F6 m i d pz k s a b f o c g (j7 (m7 h)) tt;let v:r9:=fun a b _ _ f o c g h tt=>B6 r m i d pz k s a b f o c g (j7 (m7 h)) tt
 have hF:∀ a c e g j f,Bj m dA z a a.tt a.lo a.hi c (j7 e) g f=B0 fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Bj,B0,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,F6,B6];rw[k4]
 have c2:∀ a c e g j f,Em m t z a a.tt a.lo a.hi c (j7 e) g f=E0 t v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Em,E0,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B6];rw[k4]
 have a0:∀ a c e g j f,Dy m z a a.tt a.lo a.hi c (j7 e) g f=D8 v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Dy,D8,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,B6];rw[k4]
 have c3:∀ a c e g j f,El m t dA z a a.tt a.lo a.hi c (j7 e) g f=D9 t fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[El,D9,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,F6,B6];rw[k4]
 have c1:∀ e c p l,En m dA z (j7 e) c l=E1 fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[En,E1,j7,e5] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Eo m t dA z (j7 e) c l=E2 t fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Eo,E2,j7,e5] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change F7 r m i d t pz k s (j7 (f2 s))=p3 t fA v (e5 (f2 s));unfold F7;cases h0:beq t 0
 . cases b1:f2 s with
   | nil=>unfold p3;simp only[h0,j7,e5]
   | cons a y =>
    dsimp only[j7];cases b2:beq a.tt t
    . rw[G3,b1]
    . unfold p3;simp only[h0,e5,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p3;simp only[h0];exact c1 (f2 s) [] 0 0
lemma I2 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:r9) (v:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (land a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (lor a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):p3 q j l (e5 (f2 o))=AC->(k9 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Kr q (f2 o) j l).1 h;rw[Kg];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma H9 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:r9) (v:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (b9 d e) (b9 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e7 e) (e7 f)) (e7 c) (lor (c7 e) (c7 f)) (c7 c) e f (e5 c) (lor a.tt b.tt)=AC):(k9 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->p3 r i m (e5 (f2 p))=AC:=by
 intro l;rw[Kg] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Kr r (f2 p) i m).2 (((J1 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma V8 (g:J->aa) (o:ℕ) (c f:u8) (l:W J):y4 o c f (f3 g l)=p3 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f3 g (m7 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f3 g (m7 e)) m) (e5 l) :=
 lA g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[k4]) (fun _ _ _ _ _ _ _=>by simp only[k4]) l
lemma V6 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then B6 l h d (shiftRight d 5) q k p a b g (c7 e) m o (j7 e) (lor a.tt b.tt) else F6 h d (shiftRight d 5) q k p a b g (c7 e) m o (j7 e) (land a.tt b.tt)) (j3 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l9 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=C0 (by omega);have i:ble (succ (succ c)) c=AB:=C0 (by omega)
 cases f<;>(
  unfold F6 V5 B6 W1 j6 j8 l9;simp only[i9,nH,lG,g8,ak,ad,↓reduceIte];first
  | (cases j3 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b9 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases n8 (land a.tt b.tt) p<;>simp[j,i,n7])
  | (cases j3 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (b9 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases n9 l (lor a.tt b.tt) p<;>simp[j,i,n7]))
lemma Lj (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):F7 e f d (shiftRight d 5) r q k o (j7 (f2 o))=AC->(k9 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Kf] at h;refine I2 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[k4] at p
 all_goals first
  | (have g:=V6 e f d c r q k o AB a b (lor (c7 i) (c7 j)) i j l;simp only[ad,↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m p)
  | (have g:=V6 e f d c r q k o AC a b (lor (c7 i) (c7 j)) i j l;simp only[↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m p)
lemma Ks (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(k9 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->F7 e f d (shiftRight d 5) q p k j (j7 (f2 j))=AC:=by
 intro m;rw[Kf];refine H9 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=V6 e f d c q p k j AB a b (lor (c7 h) (c7 i)) h i l;simp only[ad,↓reduceIte,e6,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g8] using v⟩)
  | (have g:=V6 e f d c q p k j AC a b (lor (c7 h) (c7 i)) h i l;simp only[↓reduceIte,e6,g8] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g8] using v⟩)
lemma W0 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (Y1 i a0 d (shiftRight d 5) e p r k ws f a b y (c7 g) t z (e5 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j3 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l9 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=J7 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold Y1 j6 j8 l9
 simp only[i9,P6,t0,k4,g8,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j3 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n8 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j3 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n9 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,n6,n7];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma lP (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):O8 e f d (shiftRight d 5) c p r q k o (e5 (f2 o))=AC->(k9 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold O8 at h;refine I2 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=W0 e f d c p r q k o t AB a b (lor (c7 i) (c7 j)) i j l;simp only[ad,↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m v)
  | (have g:=W0 e f d c p r q k o t AC a b (lor (c7 i) (c7 j)) i j l;simp only[↓reduceIte,e6,g8] at g ⊢;rw[<- g];exact g3 m v)
lemma jY (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(k9 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->O8 e f d (shiftRight d 5) c o r q k j (e5 (f2 j))=AC:=by
 intro m;unfold O8;refine H9 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=W0 e f d c o r q k j t AB a b (lor (c7 h) (c7 i)) h i l;simp only[ad,↓reduceIte,e6,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g8] using z⟩)
  | (have g:=W0 e f d c o r q k j t AC a b (lor (c7 h) (c7 i)) h i l;simp only[↓reduceIte,e6,g8] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g8] using z⟩)
lemma Cz (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,u0 l o g i ls pz c f z m e=AC->(w8 l o g d y ls pz z m e (c7 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (u0 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[g0,ae] at h;simp only[w8,ap,ae];rcases h with j | h2
  . left;unfold J6;simp only[Dw,Mv,g8] at j;obtain ⟨_,j⟩:=f5 j;obtain ⟨hp,j⟩:=f5 j;obtain ⟨hg,j⟩:=f5 j;obtain ⟨hf,j⟩:=f5 j;rw[g0,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,n6,List.any_cons,any_nil,bl,q,aj,<- a2,g8,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f5 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f5 p;obtain ⟨t,p⟩:=f5 p;obtain ⟨a1,p⟩:=f5 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c7 (a::e)=lor (c7 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma F0 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:e9) (o:ℕ):I5 h d c l k m a b g e i j f o=p5 h d c l AB k m a AB b AB g e i j f o:=by
 unfold I5 p5;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i9]
lemma F1 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:e9) (p:ℕ):I8 g i d c m k o a b h e j l f p=p7 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold I8 p7;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i9]
lemma J2 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:e9) (p:ℕ):P7 j d c q k o a m b l h e g i f p=p5 j d c q AB k o a m b l h e g i f p:=by
 unfold P7;cases m<;>cases l
 . exact F0 ..
 . simp[V9,p5,i9]
 . simp[V9,p5,i9]
 . rfl
lemma J5 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:e9) (q:ℕ):Q1 g l d c r k p a o b m i e h j f q=p7 g l d c r AB k p a o b m i e h j f q:=by
 unfold Q1;cases o<;>cases m
 . exact F1 ..
 . simp[W2,p7,i9]
 . simp[W2,p7,i9]
 . rfl
lemma Ce {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:e9} {q:ℕ}:p5 l d c o m k p a AB b AB i e g j f q=AC->p5 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p5;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i9]<;>tauto
lemma Cg {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:e9} {r:ℕ}:p7 g m d c p o k q a AB b AB j e i l f r=AC->p7 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold p7;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i9]<;>tauto
abbrev f0 (guard:ℕ) (isOr:aa) (a b:J):J :=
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
abbrev G1 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 z3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (z3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    z3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    z3 (xor zlo zhi) fun zs1 =>
    z3 (lor (lor (lor (e7 pre) (e7 mid)) (e7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (z3 (land zlo zs1) fun zs0=>z3 (xor zs1 zs0) fun za0=>AA (j6 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A3 pre mid (e5 post) fun r=>k nw r) (j8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>A3 pre mid (e5 post) fun r=>k nw r) isOr) (AA (n8 tt ws) (n9 cell tt ws) isOr)
     AA (AA (AA (z3 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (l4 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (z3 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (z3 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Ko (f a b:J) (d e c:W J):b9 AB (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)=lor (c7 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)
   (f::a::b::f4 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B5 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (B5 d e c)))
 rw[J4 AB g];exact kE f a b d e c
lemma C9 (f a:J) (d e c:W J):b9 AB (f::a::m3 d e c)=lor (lor (lor (lor (c7 d) (c7 e)) (c7 c)) f.s0) a.s0:=by rw[J4 AB (List.Perm.cons f (List.Perm.cons a (B5 d e c)))];exact kK f a d e c
lemma U8 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l9 g t c d f y p o j a b (e6 d a) (e6 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j3 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then n9 g (lor a.tt b.tt) j else n8 (land a.tt b.tt) j)=AC:=by
 unfold l9 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n8 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n9 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma U2 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\G1 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(l9 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e7 b0) (e7 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=J7 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=z8 (by omega);have y:beq (succ sz) c=AB:=z8 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[G1,ad,↓reduceIte] at d h;rw[j5] at h;obtain ⟨q,h⟩:=f5 h;rw[j5,j5,j5,j5,g0,g0,g0,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,k5];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f5 h1;obtain ⟨j,h1⟩:=f5 h1;simp only[k5] at f;rw[j5,j5] at h1
      (first | unfold j6 at h1 | unfold j8 at h1);simp only[t0,k4] at h1
      simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f5 m;simp only[k5] at f;rw[j5] at m;obtain ⟨p,m⟩:=f5 m;obtain ⟨j,m⟩:=f5 m;rw[j5,j5] at m;(first | unfold j6 at m | unfold j8 at m);simp only[t0,k4] at m;simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f5 l;simp only[k5] at f;rw[j5] at l;obtain ⟨o,l⟩:=f5 l;obtain ⟨j,l⟩:=f5 l;rw[j5,j5] at l;(first | unfold j6 at l | unfold j8 at l);simp only[t0,k4] at l;simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j5] at g;obtain ⟨i,g⟩:=f5 g;obtain ⟨j,g⟩:=f5 g;rw[j5,j5] at g
      (first | unfold j6 at g | unfold j8 at g);simp only[t0,k4] at g
      simp only[j,ah,ad,↓reduceIte,ap,n6,n7,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f5 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=U8 (by simpa only[e6] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l9 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,k5,ap,n6,n7,ae] at h;refine ⟨d,?_⟩;simp only[G1,ad,↓reduceIte];rw[j5];apply g3 q;rw[j5,j5,j5,j5,g0,g0,g0,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- k5] at f;apply g3 f;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- k5] at f;apply g3 f;rw[j5];apply g3 p;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- k5] at f;apply g3 f;rw[j5];apply g3 o;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j5];apply g3 i;apply g3 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t0,k4]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g3 b2 hn)
lemma nV (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):K4 p j c (shiftRight c 5) (c7 m) (e0 m) ls pz a1 i m (f3 (fun _=>AB) (f2 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/u0 p j c (c7 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=J7 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=z8 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=z8 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f2 m=f.reverse++a::(g.reverse++b::e) ->
   j3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then p7 p j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (lor a.tt b.tt)
    else p5 j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (land a.tt b.tt))=AC ->
   (l9 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,I0 j (f0 c l a b).s0 (f0 c l a b).s1 (f0 c l a b).a0 kw f g (f3 o e)=l4 j (f0 c l a b::kw::m3 f g e):=fun kw=>by
   rw[Kn,o4,<- U4]
  have d1:b9 AB (AA (f0 c l a b::b::a::m3 f g e) (f0 c l a b::a::b::m3 f g e) f.isEmpty)=lor (c7 (f2 m)) (f0 c l a b).s0:=by
   rw[Ko,<- a2]
  cases l<;>(
   simp only[p5,p7,ad,↓reduceIte] at c3 h;simp only[f0,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f5 h;rw[g0,g0,g0,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,k5];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f5 h1;(first | unfold O9 at h1 | unfold P2 at h1);obtain ⟨hf,h1⟩:=f5 h1;simp only[k5] at q
     (first | unfold j6 at h1 | unfold j8 at h1);simp only[z7,o4] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f5 v;obtain ⟨q,v⟩:=f5 v;simp only[k5] at q;(first | unfold G0 at v | unfold G2 at v);obtain ⟨l1,v⟩:=f5 v;obtain ⟨b0,v⟩:=f5 v;simp only[k5] at b0;obtain ⟨c1,v⟩:=f5 v;obtain ⟨hf,v⟩:=f5 v
     (first | unfold j6 at v | unfold j8 at v);simp only[z7,o4] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f5 t;obtain ⟨q,t⟩:=f5 t;simp only[k5] at q;(first | unfold G0 at t | unfold G2 at t);obtain ⟨l0,t⟩:=f5 t;obtain ⟨b0,t⟩:=f5 t;simp only[k5] at b0;obtain ⟨c1,t⟩:=f5 t;obtain ⟨hf,t⟩:=f5 t
     (first | unfold j6 at t | unfold j8 at t);simp only[z7,o4] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f5 h4;have e1:c7 (f2 m)=j:=by rw[F4];exact beq_eq.mp k3
     (first | unfold Db at h4 | unfold Df at h4);obtain ⟨d2,h4⟩:=f5 h4;obtain ⟨k2,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j6 at h4 | unfold j8 at h4);simp only[z7,o4] at h4;simp only[hf,ah,ad,↓reduceIte,ap,n6,n7,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:u8),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p5 j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->p7 p j c (shiftRight c 5) pz (beq (c7 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   y4 ls fA fO (f3 o (f2 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[V8] at c2
  exact I2 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AB a b f g e a2 hp (by simpa only[k4,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AC a b f g e a2 hp (by simpa only[k4,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold K4;cases r:beq (c7 m) j
 . rw[Lr,o4,Lz];cases (f2 m).filter (fun w=>!l7 (xor j (e0 m)) w) with
   | nil =>
    rw[g0,ae];rintro (q | hu)
    . left;unfold Ds at q;rw[X3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,J2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,J5];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g0,ae];rintro (q | hu)
     . left;unfold Dt at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J2] at h;exact h) | (rw[F0] at h;exact Ce h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J5] at h;exact h) | (rw[F1] at h;exact Cg h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Du at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J2] at h;exact h) | (rw[F0] at h;exact Ce h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J5] at h;exact h) | (rw[F1] at h;exact Cg h)) q
     | cons _ _=>intro q;left;unfold Cv at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[F0] at h;exact Ce h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[F1] at h;exact Cg h) q
 . rw[g0,ae];rintro (q | hu)
   . left;rw[X3] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma nU (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):Q5 o i d (shiftRight d 5) (c7 ws) ls pz k ws (f3 (fun _=>AB) (f2 ws))=AC->(k9 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=J7 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=C0 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=z8 (by omega);unfold Q5;cases beq (c7 ws) i
 . intro a2;rw[V8] at a2;refine I2 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Cs,Cw] at h;simp only[k4] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨b0,h⟩:=f5 h;obtain ⟨j,h⟩:=f5 h;obtain ⟨l,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[k5] at hb j;rw[g0] at j;(first | unfold j6 at h | unfold j8 at h);simp only[z7,o4] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,n6,n7,ae,bl,e6];first
    | (have r:=U3 i (f0 d AB a b) f g (f3 (fun _=>AB) e);simp only[o4,<- D0,f0,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=U3 i (f0 d AC a b) f g (f3 (fun _=>AB) e);simp only[o4,<- D0,f0,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[G3];unfold Do;refine I2 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f5 h;rw[g0,ae] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e6];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f5 p;simp only[k5] at hb;obtain ⟨j,p⟩:=f5 p;simp only[k5] at j;obtain ⟨l,p⟩:=f5 p;obtain ⟨hf,p⟩:=f5 p
      (first | unfold j6 at p | unfold j8 at p);simp only[t0,k4] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
      | (have r:=V1 i (f0 d AB a b) f g (e5 e);simp only[k4,<- D0,f0,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=V1 i (f0 d AC a b) f g (e5 e);simp only[k4,<- D0,f0,↓reduceIte] at r;rw[r] at l)
      rw[g0] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g0,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f5 h2;obtain ⟨b2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold j6 at h2 | unfold j8 at h2);simp only[t0,k4] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
        | (have t:=(C9 (f0 d AB a b) a f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C9 (f0 d AC a b) a f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f5 h3;obtain ⟨b1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold j6 at h3 | unfold j8 at h3);simp only[t0,k4] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n6,n7,ae,bl];first
        | (have t:=(C9 (f0 d AB a b) b f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C9 (f0 d AC a b) b f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma nW (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):Q6 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e5 (f2 j))=AC->(k9 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold Q6
 exact I2 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (U2 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[G1,j5,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (U2 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[G1,j5,↓reduceIte] using h⟩)
lemma nI (e i r g d f:ℕ) (p:aa×g7):l8 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(w6 i p.2.ws||(t6 e g d (succ (succ f)) p).any (fun q=>l8 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold l8 t6;simp only[z,ad,↓reduceIte,ai,al,V7];unfold X6;simp only[g0,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;cases s:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[G3,g8] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h8 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact lP e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[X9,g8] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Lj e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold l8 t6;simp only[z,↓reduceIte,ah,an,V7];unfold Y0;simp only[g0,X9,G3,Ly,Lg,g8,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;have a0:h8 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h8 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h8 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h8 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h8 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h8 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact nW e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h8 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases nV e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g8] using c) with hb | y
           . exact inl hb
           . exact inr (Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g8] using y))
       . rw[m] at c;rw[ae] at c;have a2:h8 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact nU e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g8] using hb)
         . right
           have c1:AB=ble (succ (h8 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h8 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Cz e g d (b9 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Lj e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma jW (e c f g d m:ℕ) (o:W (aa×g7)) (j:o.all (fun p=>!w6 c p.2.ws)=AC) (i:(o.flatMap (t6 e g d (succ (succ m)))).all (fun q=>!l8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:w6 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=nI e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (t6 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma N7 (f c e g d l:ℕ) (j:W g7) (i:j.all (fun s=>!w6 c s.ws)=AC) (h:(j.flatMap (fun s=>t6 f g d (succ (succ l)) (AC,s))).all (fun q=>!l8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!l8 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=jW f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g1 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A5 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g1 l)) d) d&&beq (b9 (!beq l.length (k+1)) l) f&&(if beq l.length k then l4 f l else AC)
end FastEval
section Soundness
def P5 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d5 x l<=1/\(d5 x l=1->P l)
structure e8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t8 pairs w.tt
 hhi:w.hi=t7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:P5 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:P5 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma o9 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e8 M d c w):P5 w.c c.length (fun l=>h5 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ v0 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,v9];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Dp p n;refine ⟨m,fun g=>(B3 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n4 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma x8 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma mI {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma oK {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[D2,e.sub,f.sub]
 . rw[e.hlo,f.hlo,oG]
 . rw[e.hhi,f.hhi,oE]
 . refine ⟨v0 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[v9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Dp u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D2];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v7 e.hb.1,fun l g=>?_⟩;rw[x9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=X8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[D2,uP (j i).1,vP (j i).2,cg]
lemma oV {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[F9,e.sub,f.sub]
 . rw[e.hlo,f.hlo,oT]
 . rw[e.hhi,f.hhi,oM]
 . refine ⟨v7 e.ha.1,fun l g=>?_⟩;rw[x9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=X8 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F9,uP (j i).1,vP (j i).2];rfl
 . refine ⟨v0 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[v9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Dp u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[F9];rcases j i with h | h
   . rw[uP h,bh,O3 (by rw[bi,cg])]
   . rw[vP h,O3 (by rw[bi,cg])]
lemma oL {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e8 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e8 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,oH (fun o h=>(j o h).1)]
 . rw[e.hhi,oF (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,v4,v3];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O4 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O4 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma mX {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e8 M j c a) (q:e8 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d5 r l) (a0:∀ l < c.length,d5 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e8 M j c w->∀ l < c.length,¬(d5 w.a l=1/\d5 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Ch c.length r (a.c&&&b.c) o (v7 (o9 i).1) (fun l e=>by
  rw[x9];have h0:=a0 l e;have h1:=((o9 i).2 l e).1;have h2:=((o9 q).2 l e).1;have h3:=(X8 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d5 d l<=1/\d5 d l+d5 (a.c&&&b.c) l=d5 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n1 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n1 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact kS c.length _ _ t.1 s.1 (fun l e=>by
   change d5 (r - d) l=d5 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d5 a.nc l=1^^^(d5 a.a l|||d5 a.b l)/\d5 b.nc l=1^^^(d5 b.a l|||d5 b.b l) /\
   d5 a.c l=d5 a.a l|||d5 a.b l/\d5 b.c l=d5 b.a l|||d5 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Dg,Cf _ _ e,v9],
   by rw[q.hnc,q.hc,Dg,Cf _ _ e,v9],
   by rw[i.hc,v9],by rw[q.hc,v9]⟩
 cases m<;>simp only[↓reduceIte,ad,i4,i1]
 . exact b0 _ _ (v0 (v7 i.ha.1) (v7 q.ha.1))
    (v0 (v0 i.ha.1 q.ha.1) (v7 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v9,x9,e1,e2,e3,e4] using mK (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (v0 (v7 i.hb.1) (v7 q.hb.1))
    (v0 (v7 i.ha.1) (v0 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[v9,x9,e1,e2,e3,e4] using mV (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma jZ {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e8 M d c a) (g:e8 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d5 (a.c&&&b.c) l<=d5 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,x9,v9]
 . exact kR o m j i
 . exact lE o m j i
lemma oB (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma oJ (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g6 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g6,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma J8 (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma nO (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma N9 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e8 M c g w) (h:j1 (f6 M) (g6 M) e nu s (m.map J.tt).toFinset):b9 AC m=2^c.length - 1:=by
 apply au;intro r;rw[m9,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=jN (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (oB M c[r].1 c[r].2) (oJ M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n5 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e6 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[n5 (j w p)] at i;simp[l] at i
lemma Cm {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e8 M c f w) (h:j1 (f6 M) (g6 M) e 0 v (m.map J.tt).toFinset):b9 AB m=2^c.length - 1:=by
 apply au;intro r;rw[m9,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=jO (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (J8 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n4 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n4 (i w p)] at g;simp[j] at g
lemma I4 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e8 M c f w) (h:j1 (f6 M) (g6 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):b9 AB i=2^c.length - 1:=by
 have e:=p6 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[m9,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (J8 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n4 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n4 (l w s)] at g;simp[m] at g
lemma Kj {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),j1 (f6 M) (g6 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p6 a0;rw[bq y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[bc] at hc;rcases m with l1 | k3
       . rw[BV,AJ l1] at hc;have:=cp b d;omega
       . rw[AJ k3] at hc;have:=cp a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bq y];omega
      refine ⟨s,∅,cy _,BS _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J8 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (J8 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (J8 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (nO M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p6 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Ck (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (J8 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma La {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e8 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):l4 (2^c.length - 1) ws=AC:=by
 rw[F8,ag];set c2:=2^c.length - 1;set d:=c2^^^e0 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i4,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(e0 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n4 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[n5 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[x8 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[n5 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (I1 ws r (s h) w j a2 o m (by rw[n5 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold l7;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[lM,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold A0;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n4 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold A0;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[x8 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(A0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold A0 at t;split_ifs at t
       . rw[n5 (f w j)] at t;simp[h] at t
       . rw[x8 (f w j)] at t;simp[h] at t
       . rw[n4 (f w j)] at t;simp[h] at t
lemma Ci {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e8 M e l w) (h:j1 (f6 M) (g6 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):l4 (2^e.length - 1) i=AC:=by
 have f:=p6 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=I4 hp m j h (Nat.le_refl _) (by omega);refine La i j (i.map J.tt).toFinset ∅ (cy _) (BS _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[m9,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n4 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Kj hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact La i j R S hR hS o t
lemma Km {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e8 M c l w) (h:j1 (f6 M) (g6 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p6 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=I4 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BS _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[m9,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n4 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Kj y q nu _ h (by rw[bv m,bx,z];omega)
lemma lN {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e8 M c l w) (h:j1 (f6 M) (g6 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (b9 AC r) j.s0) (2^c.length - 1)||beq (lor (b9 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Km hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e8 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (b9 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i1,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n4 d];simp[q,p,o]
      . left;rw[m9,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n5 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[x8 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[m9,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n5 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(b9 AC r).testBit i=AB:=by rw[m9,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[n5 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[x8 d];simp[q]
    . rw[n4 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma lO {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e8 M e t w) (h:j1 (f6 M) (g6 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):A6 (2^e.length - 1) (b9 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Km hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e8 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (b9 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i1,i1,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n4 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n4 d];simp[p,o,m]
        . left;left;rw[m9,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n5 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[x8 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[x8 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[m9,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n5 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(b9 AC r).testBit i=AB:=by rw[m9,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[n5 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[x8 c,x8 d];simp[p]
    . rw[x8 c,n4 d];simp[p]
    . rw[n4 c,x8 d];simp[p]
    . rw[n4 c,n4 d];simp[p]
 unfold A6;simp only[g0,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Cn {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j1 (f6 M) (g6 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w7 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=V0 i h;simp[w7,ha]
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
     simp only[f6,be,bd,bf] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩
     . rcases r.1 with s | s<;>simp[w7,g0,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w7,g0,ae,beq_eq,i4];left;rw[l,j,bj,<- s]
       . simp only[w7,g0,ae,beq_eq,i1];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=V0 i hs';simp only[g6,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm
     simp[w7,g0,hx,b2]
lemma Lh {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j1 (f6 M) (g6 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):C2 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f6] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Cn u3 h h1;cases ws with
   | nil=>simp[w7] at l1
   | cons a t=>cases t with
    | nil=>simpa[C2,w7] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w7,C2,g0,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w7] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p6 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g9,a1.toNat+o.toNat<=nb.toNat /\
      t4 (f6 M) (g6 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t4 (f6 M) (g6 M) o s1 z2 g9/\g9={e}:=by
     rcases h with ⟨s1,⟨d1,⟨g9,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨g9,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,g9,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,g9,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,g9,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,g9,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,g9,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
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
     have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ f6 M u v ->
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
       simp only[C2,g0,ae,beq_eq,i4,i1];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
         have h1:=bf.mp (be.mp l).1;rw[<- r2] at h1;simpa[<- CA] using (congrArg (M^^^·) h1).symm
        simp only[C2,g0,ae,beq_eq,i4,i1,w9];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[C2,g0,ae,beq_eq,i4,i1,w9];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[C2,g0,ae,beq_eq,i4,i1];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def i3 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d5 w.c l).sum
lemma kH {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e8 M d c w) {l:ℕ} (y:l < c.length):i3 h l<=((h.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i3]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e8 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(o9 f).2 l y;simp only[i3,bu,cu,BW,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h5 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:h5 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i3 at i;omega
  . have q:d5 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p4 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n3 (f6 e) (g6 e) u un (f e) av /\
   (∀ w ∈ ws,j4 e av (w.tt&&&e)) /\
   d5 pz l+lb_l+i3 ws l=32+u+k
lemma kV {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p4 c d k e o m) (hle:f<=e):p4 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma I6 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e8 M j c w) (i:p4 avM_fn c k nu pz v) (b0:j1 (f6 M) (g6 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g4 c.length=g4 c.length:=by
 rw[v8 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j4 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Kl e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Lm r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (O5 f (by omega) a2)
 have hfc:=kH b2 a1 hl;omega
lemma kC {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g7),(c ∈ t5 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b9 d p)) (f4 m (p.reverse++j) f) f AB\/c ∈ t5 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (b9 d p)) (f4 m (p.reverse++j) f) f AC)->c ∈ D5 l o i d g s v t r a (e6 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,D5,bk,BM,y5,i1,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,D5,bk];right;apply z (y::j) (lor e (e6 d y)) f c;simpa[ba,aN,o6,i1,bg] using q
lemma kD {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g7),(c ∈ t5 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b9 d o)) (b9 d l)) (f4 (o.reverse++i) l.reverse f) f AB\/c ∈ t5 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (b9 d o)) (b9 d l)) (f4 (o.reverse++i) l.reverse f) f AC)->c ∈ k9 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,k9,bk,BM,y5,i1,co] at p ⊢;left;exact kC l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,k9,bk];right;apply v (y::i) (lor e (e6 d y)) l f c;simpa[ba,aN,o6,i1,bg] using p
lemma lT {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g7),c ∈ J6 i j g f p r q o a (lor d (b9 AB l)) ((l.reverse++h).reverse++e) e->c ∈ w8 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,w8,bk,BM,y5,i1,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,w8,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,o6,e6,i1,bg] using m
lemma Ma {d c:W J} (e:d.Perm c) (l:ℕ):i3 d l=i3 c l :=
 (e.map _).sum_eq
lemma jM {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e8 M k1 c a) (m:e8 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f6 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p4 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d5 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p4 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d5 b1 l<=62/\d5 b1 l+d5 nw.c l=d5 pz l+d5 (a.c&&&b.c) l):=by
 have f:=o9 i;have g:=o9 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact v0 (v0 i.ha.1 m.ha.1) (v7 i.hb.1)
  . exact v0 (v7 i.ha.1) (v0 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d5 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,x9,v9]
  . exact mB (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact mJ (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d5 (a.c&&&b.c) l<=1:=fun l e=>by rw[x9];exact (X8 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Ch c.length pz (a.c&&&b.c) e2.1 (v7 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n1 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=jZ i m t
 have d:∀ l < c.length,d5 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d5 ((pz+(a.c&&&b.c)) - nw.c) l+d5 nw.c l=d5 pz l+d5 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d5 (a.c&&&b.c) l<=d5 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n3 (f6 za) (g6 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j4 za q (w.tt&&&za))/\d5 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i3 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i3 ws l=d5 a.c l+d5 b.c l+i3 r l:=by rw[Ma y l];simp only[i3,bu,cu];omega
  have s0:i3 (nw::r) l=d5 nw.c l+i3 r l:=by simp only[i3,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j4 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d5 a.c l=0/\d5 b.c l=0
  . have z1:d5 (a.c&&&b.c) l=0:=by rw[x9,h0.1,h0.2];rfl
    rcases Ld av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Kz c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Lb c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Dd (j w hw)),by omega⟩
  . have o1:d5 a.c l=1\/d5 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>V2 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>V2 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(mA u2 t3).2 o1;rw[x9] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d5 x.c l<=1)->(x=a\/x=b) ->
   p4 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g9:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g9.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g9.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i3 (nw::x::r) l=d5 x.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n1 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n1 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i3 (nw::a::b::r) l=d5 a.c l+d5 b.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma jT {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e8 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g6 M a.tt) (y:ws.Perm (a::r)) (q:p4 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d5 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p4 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d5 a1 l<=62/\d5 a1 l=d5 pz l - d5 a.c l):=by
 have e:=o9 d3;have d:=n1 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n3 (f6 n) (g6 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j4 n j (w.tt&&&n))/\d5 (pz - a.c) l+h4+i3 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i3 ws l=d5 a.c l+i3 r l:=by rw[Ma y l];simp only[i3,bu,cu]
  have h3:i3 (nw::r) l=d5 a.c l+i3 r l:=by simp only[i3,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j4 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d5 a.c l=0
  . rcases Le (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Kz v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Lc v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Dd (i w hw)),by omega⟩
  . have t:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,O4 (z _ c3)];rcases (B3 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n1 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i3 (nw::a::r) l=d5 a.c l+i3 (nw::r) l:=by simp only[i3,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Cj {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e8 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(w8 M (2^c.length - 1) g e sz ls pz o p f (c7 f)).any (fun s=>l s.ls s.pz s.ws)=AC->u0 M (2^c.length - 1) g (c7 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[w8,ap,ae] at h;change AA (motive:=fun _=>aa) (u0 M (2^c.length - 1) g (c7 o) ls pz d l o m (a::f)) AC _=AC;rw[g0,ae];rcases h with v | h2
  . left;unfold J6 at v;dsimp only at v;cases t:G6 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w5 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,n6,List.any_cons,any_nil,bl,b2,aj,<- e1,g8,ae] at v;simp only[Dw,i9,P6,Mv,g8]
    have y:beq (lor (b9 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (b9 AB f) (b9 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (b9 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i1,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i1,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:b9 AB o|||a.s1=((b9 AB f|||b9 AB m)|||a.a0)|||a.s0:=by
         rw[b0,B4,z5,o6,<- mI q];apply au;intro j;simp only[ar,e6];cases (b9 AB f).testBit j<;>cases (b9 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,m9,n5 q];have h0:o.any (fun w=>(e6 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n4 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c7 (a::f)=lor (c7 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma U5 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d5 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d5 δ l<=1) (o:c < 64^L) (p:∀ l < L,d5 c l<=1) (s:beq (land (sub pz δ) (g4 L)) (g4 L)=AC) (r:beq (land (sub (sub pz δ) c) (g4 L)) (g4 L)=AC):beq (land (sub pz c) (g4 L)) (g4 L)=AC:=by
 have d:=n1 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d5 (pz - δ) l :=
  (v8 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using s)
 have g:=n1 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d5 (pz - δ - c) l :=
  (v8 L (pz - δ - c) g.1).mp (by simpa[i4,beq_eq] using r)
 have f:=n1 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((v8 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Lf {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d5 g l<=1) (i:e < 64^L/\∀ l < L,d5 e l<=1) (j:f < 64^L/\∀ l < L,d5 f l<=1) (h:d < 64^L/\∀ l < L,d5 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d5 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i1,i4,v9,x9];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma X7 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e8 M d c w):w.nc < 64^c.length/\∀ l < c.length,d5 w.nc l<=1:=by
 have h:=o9 f;have i:o5 c.length < 64^c.length:=lJ c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Dg,Cf c.length l g];have hcl:=(h.2 l g).1
 interval_cases d5 w.c l<;>decide
lemma Kw {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e8 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c7 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c7 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i1,i4,w9,ar,aq,ax] at f;rw[<- f];cases c:(c7 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c7 i).testBit r=AC:=by
     rw[g8,m9,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c7 i).testBit r=AC:=by
     rw[g8,m9,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i4,i1,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma lY {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i4,i1,w9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma lZ {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i4,i1,w9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma W4 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f4 d e c):w ∈ g:=by rw[f];unfold f4 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma U9 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e8 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:b9 AB (f0 guard isOr a b::k::f4 h i g)=2^c.length - 1):c7 q=2^c.length - 1:=by
 rw[g8];have ha:e8 M c e a:=j a (f ▸ by simp)
 have hb:e8 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,m9];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(b9 AB (f0 guard isOr a b::k::f4 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[m9,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases lY ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,W4 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n4 (j w y)];simp[p]
lemma jH (m:W J) (r:ℕ):(e0 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[e0,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[e0,ar,aq,ae,ag,De,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Ke {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e8 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f4 j l c) (y:l7 ((2^d.length - 1)^^^e0 ws) w=AB):l4 (2^d.length - 1) (f0 o q a b::g::f4 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e8 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e8 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=W4 a1 v;have t:e8 M d s w:=e2 w c3
 have i:(a::b::f4 j l c).map J.tt |>.Nodup:=by
  have hp:AV (a::b::f4 j l c) ws:=by
   rw[a1];unfold f4;have h1:AV (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BN
   have h2:AV (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by
    rw[<- aN];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr o0
 have k2:w.tt≠a.tt:=fun h0=>(bb.mp i).1 (h0 ▸ ay.mpr ⟨w,cc _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(bb.mp (bb.mp i).2).1 (h0 ▸ ay.mpr ⟨w,v,rfl⟩);have b0:(f4 j l c).map J.tt |>.Nodup:=(bb.mp (bb.mp i).2).2;set f:=f0 o q a b::g::f4 j l c
 have b2:∀ r,w.s1.testBit r=AC->(e0 ws).testBit r=AB->(e0 f).testBit r=AB:=by
  intro r b1 e3;by_contra htrue;have ht:(e0 f).testBit r=AC:=by cases h:(e0 f).testBit r<;>simp_all
  rw[jH] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>I1 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f0 o q a b).s1.testBit r=AB:=by
   cases h:(f0 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases lZ ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f0 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (W4 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (W4 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l7 (p^^^e0 f) w=AB:=by
  unfold l7 at y ⊢;simp only[BO] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^e0 ws) e) 0=AB->beq (land (p^^^e0 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^e0 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^e0 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^e0 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i4,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n5 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^e0 f)&&&e).testBit r=AB:=by rw[<- i4,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(e0 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[F8]
 have d3:f.all (l7 (p^^^e0 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma I7 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f4 d e c:=by
 rw[f] at j;unfold f4;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Kp {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma kU {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f4 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I7 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,I7 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BX] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Kp f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Kp f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma kT {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f4 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,I7 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,I7 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,I7 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Mm {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];have f:¬ r < c.length:=by omega
 simp[f]
lemma jA {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e8 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:l7 ((2^c.length - 1)^^^e0 d) u1=AB) (d2:l7 ((2^c.length - 1)^^^e0 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->u0 d1 (2^c.length - 1) a2 (c7 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,l7 (e^^^e0 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c7 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l7 at hv;simp only[BO] at hv
  have h4:∃ r,(land (e^^^e0 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^e0 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^e0 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i4,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Mm j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(e0 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(e0 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (I1 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g8,m9];cases h:d.any (fun w=>(e6 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e6,g.2])
    . have b1:=b2 a ha;rw[e6,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c7 d) a.s1) e=AB:=fun a ha=>z8 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i1,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i1,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (u0 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c7 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma mG {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e8 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d5 pz l) (z2:succ sz=i):((k9 M (2^a2.length - 1) (g4 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/u0 M (2^a2.length - 1) (g4 o.length) (c7 p) ls pz AC d1 p p []=AC)->K4 M (2^a2.length - 1) (g4 o.length) (shiftRight (g4 o.length) 5) (c7 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC:=by
 let d:=g4 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f2 p).map J.tt).Nodup:=((J1 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f2 p,e8 M a2 o w:=fun w hw=>x1 w ((J1 p).subset hw);have t2:ble (sub sz 1) i=AC:=J7 (by omega);have g9:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=z8 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=z8 (by omega)
 have v:∀ {j a b f g e w},f2 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f4 f g e->l7 (m^^^e0 (f2 p)) w=AB ->
   ¬ (l4 m (f0 d j a b::a::f4 f g e)=AC\/l4 m (f0 d j a b::b::f4 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Ke hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Ke hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f2 p=f.reverse++a::(g.reverse++b::e) ->
   ((l4 m (f0 d j a b::a::f4 f g e)=AC \/
    l4 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (l9 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j3 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then p7 M m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (lor a.tt b.tt)
    else p5 m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f2 p:=r ▸ by simp
  have h0:b ∈ f2 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d5 a.c l<=1:=⟨(o9 a0).1,fun l hl=>((o9 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d5 b.c l<=1:=⟨(o9 z).1,fun l hl=>((o9 z).2 l hl).1⟩;have hδ_and:=Lf ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (X7 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (X7 a0);have hδ_or:=Lf ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (X7 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (X7 a0)
  have s0:∀ kw:J,I0 m (f0 d j a b).s0 (f0 d j a b).s1 (f0 d j a b).a0 kw f g (f3 b0 e)=l4 m (f0 d j a b::kw::m3 f g e):=fun kw=>by
   rw[Kn,o4,<- U4]
  have r0:b9 AB (AA (f0 d j a b::b::a::m3 f g e) (f0 d j a b::a::b::m3 f g e) f.isEmpty)=lor (c7 (f2 p)) (f0 d j a b).s0:=by
   rw[Ko,<- r]
  obtain ⟨m1,e3,hf⟩:=U8 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f0,ad,↓reduceIte] at s0 r0;unfold l9 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g9,s1,v2,v1,t3,ah,ai,aj,al,an,ao,k5,ap,n6,n7,ae] at h;refine ⟨m1,?_⟩;simp only[p5,p7,ad,↓reduceIte];apply g3 e3;rw[g0,g0,g0,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- k5] at hb;apply g3 hb;(first | unfold O9 | unfold P2);apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- U4];simpa[f0] using e4));have n:ck a=AC:=by first | exact U5 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact U5 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g3 (by simp[w0,n]);simp only[<- k5] at hb;apply g3 hb;(first | unfold G0 | unfold G2);apply g3 m0;simp only[<- k5] at l0;apply g3 l0;rw[<- s0 a] at e4;apply g3 e4;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- U4];simpa[f0] using e4));have k:ck b=AC:=by first | exact U5 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact U5 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g3 (by simp[w0,k]);simp only[<- k5] at hb;apply g3 hb;(first | unfold G0 | unfold G2);apply g3 l2;simp only[<- k5] at l0;apply g3 l0;rw[<- s0 b] at e4;apply g3 e4;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Kw AB hwf' k0 h0 (beq_eq.mp k1);rw[F4] at y;apply g3 (beq_eq.mpr y);unfold Db;apply g3 l3;rw[F4,y] at k1;apply g3 k1)
     | (have y:=Kw AC hwf' k0 h0 (beq_eq.mp k1);rw[F4] at y;apply g3 (beq_eq.mpr y);unfold Df;apply g3 l3;rw[F4,y] at k1;apply g3 k1)
     apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:u8),
   (∀ j a b f g e,f2 p=f.reverse++a::(g.reverse++b::e) ->
    (l4 m (f0 d j a b::a::f4 f g e)=AC\/l4 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p5 m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,p7 M m d (shiftRight d 5) pz (beq (c7 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->y4 ls fA fO (f3 b0 (f2 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[V8]
  exact H9 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change K4 M m d (shiftRight d 5) (c7 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC;unfold K4;cases c2:beq (c7 p) m
 . rw[Lr,o4,Lz,show xor m (e0 p)=m^^^e0 (f2 p) from by rw[Dc];rfl]
   cases hf:(f2 p).filter (fun w=>!l7 (m^^^e0 (f2 p)) w) with
   | nil =>
    rw[g0,ae];rcases d3 with t | hu
    . left;unfold Ds;rw[X3];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J5];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g0,ae];rcases d3 with t | hu
     . left;unfold Dt
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (I7 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J2,F0];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J5,F1];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:u0 M m d (c7 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact jA x1 ((J1 p).subset z0.1) ((J1 p).subset y2.1) o0
       (by rw[<- Dc];simpa using z0.2) (by rw[<- Dc];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Du
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=kU hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J2,F0];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J5,F1];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Cv
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=kT hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,F0];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,F1];exact id) t
 . rw[g0,ae];rcases d3 with t | hu
   . left;rw[X3];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma mF {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e8 M i t w):(k9 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q5 M (2^i.length - 1) guard (shiftRight guard 5) (c7 r) ls pz k r (f3 (fun _=>AB) (f2 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f2 r,e8 M i t w:=fun w hw=>d3 w ((J1 r).subset hw);have a2:ble (sub c 1) c=AC:=J7 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=C0 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=z8 (by omega);intro v;unfold Q5;cases c1:beq (c7 r) l
 . rw[V8];refine H9 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=U8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n6,n7,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Cs | unfold Cw);simp only[k4];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g0] at o;apply g3 hb;apply g3 p;apply g3 o;first
      | (have z:=U3 l (f0 guard AB a b) e f (f3 (fun _=>AB) d);simp only[o4,<- D0,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=U3 l (f0 guard AC a b) e f (f3 (fun _=>AB) d);simp only[o4,<- D0,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j6 | unfold j8);simp only[z7,o4];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c7 (f2 r)=l:=by
       first
       | exact U9 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons a (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact U9 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons a (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[F4] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c7 (f2 r)=l:=by
       first
       | exact U9 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons b (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact U9 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- J4 AB (List.Perm.cons _ (List.Perm.cons b (B5 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[F4] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[G3];unfold Do;refine H9 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=U8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,n6,n7,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g3 p;rw[g0,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g0] at o;apply g3 hb;apply g3 o;first
      | (have z:=V1 l (f0 guard AB a b) e f (e5 d);simp only[k4,<- D0,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=V1 l (f0 guard AC a b) e f (e5 d);simp only[k4,<- D0,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g3 q;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;rw[g0,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C9 (f0 guard AB a b) a e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C9 (f0 guard AC a b) a e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 d1;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn
    . right;rw[g0,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C9 (f0 guard AB a b) b e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C9 (f0 guard AC a b) b e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g3 g;apply g3 c3;apply g3 hf;(first | unfold j6 | unfold j8);simp only[t0,k4];exact hn)
lemma mH (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(k9 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q6 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e5 (f2 i))=AC:=by
 unfold Q6
 exact H9 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(U2 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[G1,j5,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(U2 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[G1,j5,↓reduceIte] using hd⟩)
lemma lX {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g7) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e8 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d5 c.pz l) (a1:c.ws.length<=k+4):(w6 target c.ws||(t6 M (2^pairs.length - 1) (g4 lanes.length) (k+2) (nb,c)).any (fun q=>l8 M target g (2^pairs.length - 1) (g4 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->l8 M target g (2^pairs.length - 1) (g4 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (h8 c.ws) (succ (succ (k+2)))=AC:=by rw[y7];exact ble_eq.mpr a1
 cases nb
 . unfold l8 t6;simp only[ad,↓reduceIte,ai,al,V7];unfold X6;simp only[i9,P6,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (b9 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h8 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,G3,g8,v]
         have b2:h8 c.ws<=succ (k+2):=by
          rw[y7] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact jY M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,X9,g8,v];rw[beq_eq.mp o] at d;exact Ks M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold l8 t6;simp only[↓reduceIte,ah,an,V7];unfold Y0;simp only[i9,P6,X9,G3,Ly,Lg,g8,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h8 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h8 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[y7] at a0;cases m:beq (h8 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[y7,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h8 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[y7,beq_eq.mpr t] at j;cases j
           have b1:succ (h8 c.ws) < succ (k+2):=by rw[y7];omega
           rcases d with y | z
           . left;exact mH M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g8];exact Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[y7];omega) (ble_eq.mpr (by rw[y7];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h8 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g8];apply mG (succ (k+2)) (h8 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[y7];omega) (ble_eq.mpr (by rw[y7];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h8 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g8];exact mF (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (h8 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h8 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g8];exact Cj (g4 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (b9 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Ks M (2^pairs.length - 1) (g4 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma nA {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e8 M q f w) (z2:p4 m0 f (k+3) nb.toNat pz t) (xd:n0 (f6 M) (g6 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g7) (nb':aa),(if !nb||beq t.length (k+4) then b9 AB t=2^q.length - 1/\nb'=AB/\c ∈ k9 M (2^q.length - 1) (g4 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ k9 M (2^q.length - 1) (g4 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ w8 M (2^q.length - 1) (g4 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w)/\p4 m0 f (k+2) nb'.toNat c.pz c.ws/\n0 (f6 M) (g6 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o3 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=V0 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g4 f.length;have x4:∀ l < f.length,32<=d5 pz l:=(v8 f.length pz z2.1).mp (I6 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:j1 (f6 M) (g6 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ v5 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold v5;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Ci hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[I4 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),b9 d (nw::x::r)=y->beq (lor (e6 d nw|||b9 d r) (e6 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i1,<- hc,o6,o6];apply au;intro i;simp only[ar];cases (e6 d nw).testBit i<;>cases (b9 d r).testBit i<;>cases (e6 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o3 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n0 (f6 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b9 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\n0 (f6 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o3 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w5 M z t=AC:=Lw b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j3 ls a.tt b.tt z=AC:=oI ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=f0 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e8 M q f nw:=by
      have yh:shiftRight gd 5=o5 f.length:=kW f.length;cases e<;>(simp only[nw,f0,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact oK d2 p0 | exact oV d2 p0)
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
     have a0:∀ w ∈ g,e8 M q f w:=by
      intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aF] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
      . rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>cases l2:k1<;>(
       have ha':=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at ha' hb';simp only[g,c2,l2,bu,BW,bd,az,y2,v2];constructor
       . rintro (rfl | h)
         . exact inl rfl
         . try (rcases h with rfl | h;exact inr ha')
           try (rcases h with rfl | h;exact inr hb')
           exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv ha' | exact inr (inl rfl))
         by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩)))
     have zj:=jM (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (kV z2 xr) x4 s k1;have a2:p4 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=I6 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[v8 f.length d1 e2];intro l hl;have zr:=(v8 f.length b0 a2.1).mp c1 l hl;have e4:=o9 d2;have w0:=o9 p0
      have xw:∀ j < f.length,31<=d5 d1 j:=fun j hj=>by
       have hq:d5 d1 j+d5 nw.c j=d5 pz j+d5 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((o9 e3).2 j hj).1;omega
      have hsub_le:d5 b0 l<=d5 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n1 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n1 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n1 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:b9 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (b9 d l0)) (b9 d l1)) (b9 d a1)=b9 d r:=by simp[r,B4,bg]
     have xz:⟨z,b0,g⟩ ∈ t5 M y gd d (k+3) t.length ls pz t a b (e6 d a) (e6 d b) (lor (lor 0 (b9 d l0)) (b9 d l1)) r a1 e:=by
      unfold t5;have hpor':j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i4,i1,<- o0] using xp
      have hfr':(if e then n9 M z t else n8 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact jS xt;exact kB xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=mX (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f0] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (b9 d l0)) (b9 d l1)) (b9 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e6 d nw|||b9 d r:=by
       rw[k2,i1,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e6 d nw|||b9 d r) (e6 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||A6 y (b9 d r) nw.s0 nw.a0 x.s0 x.a0) then v5 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have g9:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||A6 y (b9 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact lO hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g9,yf,Bool.or_true,CB,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g9:beq (e6 d nw|||b9 d r) y=AC:=by simpa[beq_eq,o6] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (b9 d r) nw.s0) y||beq (lor (b9 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact lN hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,g9,yg,CB,↓reduceIte]
        exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp)
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      . exact inl (inr (zp b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))
      . exact inl (inl (inr (zp a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))
      . have v1:g=nw::a::b::r:=by simp[g,c2,l2]
        have z0:b0=(d1 - a.c) - b.c:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,CB,↓reduceIte]
        exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1
         (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
     have zt:⟨z,b0,g⟩ ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ k9 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by
       apply kD l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f4 (l0.reverse++[]) l1.reverse a1=r from by simp[f4,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n0 (f6 M) (g6 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->b9 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p4 m0 f (k+2) nu_out c.pz c.ws/\n0 (f6 M) (g6 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=nX xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (nP M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:b9 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Cm hp zf ya;simp at hnb0
       . exact I4 hp zi zf ya yc (beq_eq.mp zb)
      have h4:n0 (f6 M) (g6 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact jV k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Cm hp a0 (e1 ▸ o3 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>N9 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:n0 (f6 M) (g6 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o3 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w5 M z t=AC:=Lw b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:G6 ls a.tt z=AC:=nT ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e8 M q f nw:=by subst z1;exact oL (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=jT (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
     let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c
     have zh:(g.map J.tt).Nodup:=by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ad]
      . exact bb.mpr ⟨m1,r0⟩
      . exact bb.mpr ⟨by simp[nw,u,m1],bb.mpr ⟨u1,r0⟩⟩
     have a0:∀ w ∈ g,e8 M q f w:=fun w hw=>by
      cases c2:s<;>simp only[g,c2,↓reduceIte,ad,aF] at hw
      . rcases hw with rfl | hw;exact e3;exact o1 w hw
      . rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw
     have e1:(g.map J.tt).toFinset=insert z m:=by
      ext v;cases c2:s<;>(
       have ha':=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at ha';simp only[g,c2,↓reduceIte,ad,bu,BW,bd,az,y2,nw];constructor
       . rintro (rfl | h);exact inl rfl;try rcases h with rfl | h
         all_goals first | exact inr ha' | exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv ha' | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩))
     have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv zh,e1,bq ze];omega
     have c1:b0&&&gd=gd:=I6 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[v8 f.length (pz - a.c) e2];intro l hl;have zr:=(v8 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=o9 d2;have xa:=n1 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:b9 AB g=y:=Cm hp a0 (e1 ▸ x1);have k2:lor (lor 0 (b9 AB l0)) (b9 AB a1)=b9 AB r:=by simp[r,B4]
     have yk:⟨z,b0,g⟩ ∈ J6 M y gd (k+3) t.length ls pz t a (lor 0 (b9 AB l0)) r a1:=by
      unfold J6
      simp only[show G6 ls a.tt (xor M a.tt)=AC from by simpa[w9,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w5 M (xor M a.tt) t=AC from by simpa[w9,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (b9 AB l0)) (b9 AB a1)) a.a0=e6 AB nw|||b9 AB r from by rw[k2,i1,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e6 AB nw|||b9 AB r) y=AC from by simpa[beq_eq,o6] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have g9:beq (lor (e6 AB nw|||b9 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,g9,CB,↓reduceIte,BX];rfl
     have xg:⟨z,b0,g⟩ ∈ w8 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ w8 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=lT l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=z8 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Ll {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e8 M pairs lanes w)->p4 avM_fn lanes k r.toNat pz i->n0 (f6 M) (g6 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->l8 M target (M^^^target) (2^pairs.length - 1) (g4 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=V0 e d;cases r<;>simp[l8,y3,Mj,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold l8 y3;simp only[ad,↓reduceIte];exact Cn e (o3 d) f
   . unfold l8 y3;simp only[↓reduceIte];exact Cn e (o3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold l8 y3;simp only[ad,↓reduceIte];exact Lh e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
    . unfold l8 y3;simp only[↓reduceIte];exact Lh e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p6 (o3 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d5 pz l :=
     (v8 lanes.length pz m.1).mp (I6 a0 e o m (o3 d) f)
    apply lX (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Mj,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=nA hp a0 e o m d f hg;unfold t6;simp only[y7];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (b9 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def B8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B8 tt rest
def B9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B9 tt rest
lemma kL (e:ℕ) (c:W (ℕ×ℕ)):P5 (B8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[B8],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B8;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*B8 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*B8 e d)/64 =
       B8 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma kM (e:ℕ) (c:W (ℕ×ℕ)):P5 (B9 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[B9],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B9;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*B9 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i4] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*B9 e d)/64 =
       B9 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma P1 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e8 M f c w) (h:g.length<=63):g1 g < 64^c.length/\∀ l < c.length,d5 (g1 g) l=i3 g l/\i3 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g1,i3,X2],by simp[i3]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e8 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=o9 m
  have j:=Ch c.length w.c (g1 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d5 (w.c+g1 d) l=d5 w.c l+i3 d l /\
   d5 w.c l+i3 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j2:ℕ:=36
def c9:ℕ:=68719476735
def i0:ℕ:=25871822621
lemma nS:c9=2^j2 - 1:=by decide +kernel
lemma D3 (r:ℕ):c9.testBit r=decide (r < j2):=by rw[nS,aw]
def Mq:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def pM (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def C3:W (W aa):=Mq.map pM
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def M5 (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ l6 (f6 M) (g6 M) (i0&&&M) k 1 (M5 M)
def K1 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t8 e w.tt)&&beq w.hi (t7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B8 w.tt d)&&beq w.b (B9 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def M6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t8 e w
 let hi:=t7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B8 w d
 let b:=B9 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w3 xs d else w3 xs (x::d)
lemma X1 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:K1 M d c w=AC):e8 M d c w:=by
 unfold K1 at h;simp only[ag,ce,beq_eq,i4,i1,w9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact kL w.tt c
 . rw[p];exact kM w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h7 (J:W (W aa)) (i:ℕ):ℕ:=y8 (J.map fun w=>w.getD i AB)
lemma mO (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BZ];cases J[r]?<;>simp
lemma y0 (J:W (W aa)) (i r:ℕ):(h7 J i).testBit r=(J.getD r []).getD i AB:=by rw[h7,Dh,mO]
lemma Dn {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Dm {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma mQ {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma mP {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Mg (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BZ];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Dx {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h7 (J.map (fun w=>step w g)) i=h7 J i:=by
 apply au;intro r;rw[y0,y0,Mg];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[mQ (by rw[c _ (Dn h)];exact d)]
 . simp only[h,↓reduceIte];rw[Dm (cs h)]
lemma nC {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h7 J i=0:=by
 apply au;intro r;rw[y0,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Dn h)];exact d)
 . rw[Dm (cs h)];rfl
lemma oA {J:W (W aa)} (hN:J.length=j2) (i r:ℕ) (hr:j2<=r):(h7 J i).testBit r=AB:=by rw[y0,Dm (by omega)];rfl
lemma Mo {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x&&&c9=x:=by apply au;intro r;rw[aq,D3];by_cases h:r < j2<;>simp[h];exact c r (cs h)
lemma Ms {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x|||c9=c9:=by apply au;intro r;rw[ar,D3];by_cases h:r < j2<;>simp[h];exact c r (cs h)
def Dz (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma C1 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j2) (g:Gate) (z:ℕ) (c:∀ r,(r < j2->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j2<=r->z.testBit r=AB)):h7 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[y0,Mg];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=mP (w:=J.getD r []) (g:=g);rw[d _ (Dn h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Mu:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def y6 (gs:W Gate):ℕ:=(gs.filter fun g=>Mu g.op).length
lemma jK (C:Circuit):y6 C.gates=PEqualNP.NotBracket.notCount C:=by unfold y6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma nE {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j2) (av:ac ℕ) (c:∀ i,j4 c9 av (h7 J i)) (g:Gate) (hg:Dz g):∃ z,(j4 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f6 c9 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g6 c9 a))/\h7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=oA o;have s:∀ r,j2<=r->c9.testBit r=AB:=fun r f=>by rw[D3];simp;omega
 have hmk':∀ r,r < j2->c9.testBit r=AC:=fun r f=>by rw[D3];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),C1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),C1 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i,inl (c i),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],m i r⟩
  . refine ⟨h7 J i,inl (c i),C1 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],m i r⟩
  . refine ⟨c9^^^h7 J i,?_,C1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i&&&h7 J j,?_,C1 t o _ _ ?_⟩
    . by_cases e:h7 J i&&&h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i&&&h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Mo (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Mo (m i)];exact c i
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h7 J i|||h7 J j,?_,C1 t o _ _ ?_⟩
    . by_cases e:h7 J i|||h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i|||h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Ms (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Ms (m i)] at d;exact absurd rfl d
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c9^^^h7 J i,?_,C1 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y0,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def Q0 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma nJ (c:W Gate):∀ J,Q0 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[Q0]
 | cons g c d=>intro J;show Q0 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma nK (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Dz g)
  (m:tgt≠0) (l:tgt≠c9) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=j2 ->
   (∀ i,j4 c9 av (h7 J i))->∀ o,h7 (Q0 gs J) o=tgt ->
   l6 (f6 c9) (g6 c9) tgt gs.length (y6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=nE hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j2:=by simp[hN]
  have e:y6 gs<=y6 (g::gs):=by
   unfold y6;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j4 c9 av (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Dx hl g hi];exact d i
    exact inl (F3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j4 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     F3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j4 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Dx hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:y6 (g::gs)=y6 gs+1:=by
     unfold y6;rw[BL,ite_eq_left (by simp[Mu,j])];simp
    have h:y6 (g::gs) - 1=y6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma oW:C3.length=j2:=by decide +kernel
lemma Mt:∀ w ∈ C3,w.length=12:=by decide +kernel
lemma Lo:i0≠0/\i0≠c9/\i0&&&c9=i0:=by decide +kernel
lemma oD:(AH 12).all (fun i=>let x:=h7 C3 i
 beq x 0||beq x c9||(a5.map (fun u=>land u c9)).contains x)=AC:=by decide +kernel
def W8 (i j w:Nat):Nat:=U0 (CD 2 i) fun pi=>U0 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q8P (i j w:Nat):W8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold W8;rw[Ee,Ee,Y7,Y7];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma lB (i j w k:Nat):(W8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q8P];by_cases e:i=j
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
def m6:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>W8 i j (m6 xs w)
def Cy:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Cy xs)
lemma N8 (c:W (Nat×Nat)) (w k:Nat):(m6 c w).testBit k=w.testBit (Cy c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (lB i j _ k).trans (e _)
lemma kY (c:W (Nat×Nat)):Function.Injective (m6 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Cy c).surjective k;simpa only[N8] using congrArg (fun z:Nat=>z.testBit j) d
lemma kX (c:W (Nat×Nat)) (a b:Nat):m6 c (a&&&b)=m6 c a&&&m6 c b:=by apply au;intro j;simp only[N8,aq]
lemma lK (c:W (Nat×Nat)) (a b:Nat):m6 c (a|||b)=m6 c a|||m6 c b:=by apply au;intro j;simp only[N8,ar]
lemma kZ (c:W (Nat×Nat)) (a b:Nat):m6 c (a^^^b)=m6 c a^^^m6 c b:=by apply au;intro j;simp only[N8,ax]
lemma kN (c:W (Nat×Nat)):m6 c 0=0:=by apply au;intro j;simp[N8]
lemma Ku (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):l6 (f6 m) (g6 m) g k nu s->l6 (f6 (m6 i m)) (g6 (m6 i m)) (m6 i g) k nu (s.image (m6 i)):=by
 let f:=m6 i;have t:Function.Injective f:=kY i;have z0:f 0=0:=kN i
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
      . exact bd.mpr (inl (kX i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (lK i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (kZ i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def m4 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (f6 M) (g6 M) (i0&&&M) k 1 (m4 M A)
def D7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D7 xs (am/2) else D7 xs (am/2)
def B (am:ℕ):W ℕ:=D7 a5 am
lemma kQ {M k:ℕ} (h:d0 M k):U M a5 k:=h
lemma Li {M k:ℕ} (h:U M a5 k):d0 M k:=h
lemma nM {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):m4 M A ⊆ m4 M d:=by intro x c;simp only[m4,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Kv {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (I9 d (nM h))
lemma kF {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Kv (fun a d=>bp.mp (bo.mp h a d)) e
lemma W7 (L:W ℕ):∀ (d a:ℕ),a ∈ D7 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[D7] at c
 | cons x xs e =>
  intro d a c;simp only[D7] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma jL (c:ℕ) {M k:ℕ} (h:d0 M k):U M (B c) k :=
 Kv (fun a d=>W7 a5 c a d) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ m4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n0 (f6 M) (g6 M) (i0&&&M) 1 0 zs S
lemma Cb {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=lF g;exact h e S d i (fun _ f=>nomatch f) c
lemma lW (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a4 M s K e) (z:a4 M A K (w::e)):a4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[m4,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def Q4 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v6 M d (AH j2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w3 raw []).map (M6 e f)
def B7 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g4 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (K1 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g4 e.length) &&
 beq i (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i5 (M d f g:ℕ):aa :=
 let e:=v6 M d (AH j2)
 beq (land M c9) M &&
 beq d (land i0 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a9 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g4 d.length) &&
 beq f (m2 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i0 p.1) 0&&!beq (land i0 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:i5 M c d j=AC) (i:a9 M f g K e=AC):d8 M c d j f g K e=AC:=by unfold d8;unfold i5 at h;unfold a9 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma lQ (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):B7 M c f i g h K e d A=(d8 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (K1 M (v6 M c (AH j2)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Mc:∀ (d c:W ℕ) (y:ℕ),y ∈ w3 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[w3]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[w3,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[w3,ite_eq_right e,f,aF,aF];tauto
lemma lR:∀ (d c:W ℕ),c.Nodup->(w3 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[w3];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[w3,ite_eq_left e];exact f c h
  . rw[w3,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma pK (c d:W (ℕ×ℕ)) (w:ℕ):(M6 c d w).tt=w:=rfl
lemma nF (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (M6 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,pK]
lemma Mk (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(l5 M c d A).map J.tt=w3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 nF _ _ _
lemma nD {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):K1 M c d (M6 c d y)=AC:=by unfold K1 M6;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Mh {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ l5 M c d A):∃ x ∈ A,w=M6 (v6 M c (AH j2)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l5,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Mc _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Cx {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:d8 M c e i f g K d=AC):B7 M c e i f g K d (l5 M c d A) A=AC:=by
 rw[lQ,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Mk];exact lR _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Mh l;exact nD (by rw[i4,i4,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((l5 M c d A).map J.tt).contains (land x M))=AC
   rw[Mk];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Mc _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Mh l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma H {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=nN d c
lemma jQ {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e :=
 fun f=>h (O5 f c (le_refl 1))
lemma kP {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma jC {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a4 M A K d:=by intro zs S e f _ c;exact h (I9 (O5 (Kq (o3 c)) e (le_refl 1)) f)
lemma Mb {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:B7 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>Q4 M k0 l&&A5 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset):a4 M A K k0:=by
 unfold B7 at h2
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v6 M c (AH j2)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Da M c (AH j2)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i0&&&p.1:=by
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
 have i:∀ w ∈ l,e8 M g d w:=fun w hw =>
  X1 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[m4,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n0 (f6 M) (g6 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o3 hpor'
 have h3:l.length<=K+1:=by
  have:=p6 htr';rw[bv b0,bx] at this;omega
 have t2:=V3 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=P1 i (by omega)
 have b1:=n1 d.length (m2 K d) (g1 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p4 (fun M'=>m4 M' A) d K 1 (o - g1 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,m4 (d.getD f (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bw.mp hw).1;obtain ⟨u,b2,p2⟩:=ay.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,bi,bj M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have g9:(o - g1 l)&&&m=m:=by
  rw[l2];exact I6 (avM_fn:=fun M'=>m4 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=N9 v i htr';rw[hl,y5] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < j2
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D3] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     have w0:∃ b < j2,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra k;push Not at k;apply z0;apply au;intro b;by_cases h4:b < j2
      . by_cases a0:M.testBit b=AC
        . have y2:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,D3] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Cq,P0,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:A5 k1 m o K l=AC:=by
  unfold A5;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨h3,g9⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact N9 v i htr'
    . simp only[ah];exact I4 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Ci v b0 i htr' t h
    . rfl
 have k2:Q4 M k0 l=AC:=by
  simp only[Q4,bo,i4,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>Q4 M k0 l&&A5 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma jX {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:B7 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:A5 e1 m g K e=AC->!l8 M c b1 e1 m K AC 0 (sub g (g1 e)) e=AC):a4 M A K A:=by
 unfold B7 at h4
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g9:c≠M:=fun he=>by simp[he] at m1
 let r:=v6 M c (AH j2)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Da M c (AH j2)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i0&&&p.1:=by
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
 have j:∀ w ∈ e,e8 M r d w:=fun w hw=>X1 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[m4,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n0 (f6 M) (g6 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o3 hpor'
 have k0:e.length<=K+1:=by
  have:=p6 htr';rw[bv k,bx] at this;omega
 have r1:=V3 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=P1 j (by omega)
 have b0:=n1 d.length (m2 K d) (g1 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p4 (fun v2=>m4 v2 A) d K 1 (g - g1 e) e:=by
  rw[l1];refine ⟨b0.1,fun i f=>?_⟩
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have ze:=t _ v;have hlb:=z _ v;rw[b0.2 i f,r1.2 i f,(e4.2 i f).1];have hsl:=(e4.2 i f).2;refine ⟨by omega,0,0,m4 (d.getD i (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,a0,b2⟩:=ay.mp (za w hw)
  have x1:w.tt&&&(d.getD i (0,0)).1=u&&&(d.getD i (0,0)).1:=by
   rw[<- b2,bi,bj M _,ze.1]
  rw[x1];by_cases h0:u&&&(d.getD i (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD i (0,0)).1=(d.getD i (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,a0,rfl⟩),h0,h1⟩))
 have r0:(g - g1 e)&&&m=m:=by
  rw[d1];exact I6 (avM_fn:=fun v2=>m4 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=N9 o j htr';rw[hl,y5] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D3] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < j2,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply g9;apply au;intro b;by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,D3] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Cq,P0,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:A5 e1 m g K e=AC:=by
  unfold A5;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i4];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact N9 o j htr'
    . simp only[ah];exact I4 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Ci o k j htr' y h
    . rfl
 have h1:=Ll (avM_fn:=fun v2=>m4 v2 A) t2 g9 o t K AC 0
  (g - g1 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !l8 M c b1 e1 m K AC 0 (g - g1 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma z4 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g1 (l5 M c d A)),l5 M c d A⟩]:W g7).all (fun s=>!l8 M c e i f K AC s.ls s.pz s.ws)=AC):a4 M A K A :=
 jX (Cx j) l (fun _=>by simpa using h)
lemma kA {K m:ℕ} (d:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (h:a4 c9 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n0 (f6 c9) (g6 c9) i0 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have f:=bo.mp d x (W7 a5 m x e);simpa[ag,i4,and_assoc] using f
 have j:i0&&&c9=i0:=Lo.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma c5 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=kF h d
lemma a8 (c:ℕ) {M k:ℕ} (h:d0 M k):U M (B c) k:=jL c h
lemma Kc {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e:=jQ c h
lemma b7 {M k:ℕ} (h:d0 M k):U M a5 k:=h
lemma d6 {M k:ℕ} (h:U M a5 k):d0 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a4 M d K c) (f:a4 M A K (w::c)):a4 M A K c:=lW w e g f
lemma c0 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d:=kP e h
lemma o8 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a4 M A K c:=jC c h
lemma i6 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=Cb h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma E {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def Y4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Kk {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Y4 M A<->x ∈ m4 M A:=by
 simp only[Y4,m4,bw,ay,be,az,
  ag,ce,i4]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m6 xs M) M'&&beq (m6 xs (land i0 M)) (land i0 M')&&(Y4 M A).all (fun x=>(Y4 M' A').contains (m6 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=AC) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,i4,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Ku e M (i0&&&M) k 1 (m4 M A) l;rw[o,m] at hb';apply h;apply I9 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Kk.mp (d x (Kk.mpr j))
lemma Cu:∀ (c:W ℕ) (m:ℕ),c.Nodup->(D7 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold D7
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (W7 c (m/2) x d),Cu c (m/2) e.2⟩
  . exact Cu c (m/2) e.2
def h9 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c9) M_sub&&!beq (land i0 M_sub) 0&&!beq (land i0 M_sub) M_sub&&ble K ((A.filter (fun u=>h5 M_sub u)).length+K_sub)
lemma i7 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (c3:a5.Nodup) (c:h9 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):a4 c9 (B m) K (B m):=by
 unfold h9 at c;simp only[ag,ce,beq_eq,ble_eq,i4] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i0&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i0&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i0&&&c9=i0:=Lo.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bo.mp s x (W7 a5 m x hx);simpa[ag,i4,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[m4,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o3 l
 have g:∀ t ∈ (B m).toFinset,j4 M_sub (m4 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Kl j c2 c1 zs 1 (B m).toFinset (m4 M_sub (B m)) b2 g;have v:(B m).Nodup:=Cu a5 m c3
 have f:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)) =
   ((B m).filter (fun w=>h5 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h5 M_sub w=AC)).card =
   ((B m).filter (fun w=>h5 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (O5 d1 d (le_refl 1))
def J3 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g7) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (l4 e l) (beq len K))
       (beq (b9 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g7)
       (AA (motive:=fun _=>W g7) []
        (J3 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g7) []
       (U0 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g7) []
         (U0 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g7) []
           (J3 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=J3 h e K g M d (K2 AC d) 0 f 0 []
lemma nB (d c:W J):g1 (d++c)=g1 d+g1 c:=by
 induction d with
 | nil=>simp[g1]
 | cons w e ih=>change w.c+g1 (e++c)=(w.c+g1 e)+g1 c;omega
lemma Cc {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e8 M c e w) (r:ℕ) (j:c.length<=r):(b9 d g).testBit r=AB:=by
 rw[m9];simp only[BG];intro w h;have i:=Mm (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Kt {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e8 M c e w) (h:b9 AB g=2^c.length - 1):b9 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,m9,bt] at o;obtain ⟨w,j,d⟩:=o;rw[m9,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Cc f r i,aw];simp[l]
lemma Kh {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e8 M c d w) (g:∀ w ∈ f,e8 M c d w) (e:b9 AC (l++p)=2^c.length - 1):lor (b9 AC l) (b9 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((b9 AC l)|||(b9 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,B4,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[m9,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(b9 AC f).testBit r=AC:=by
      rw[m9,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Cc h r j,Cc g r j,aw];simp[q]
lemma kJ {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e8 M l c w) (s:∀ w ∈ q,e8 M l c w) (v:(p++q).length<=K+1) (hg:(m2 K c - g1 (p++q))&&&g4 c.length=g4 c.length):(m2 K c - g1 p)&&&g4 c.length=g4 c.length:=by
 have y:=V3 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e8 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=P1 o (by omega);have i:=P1 m (by simp at v;omega)
 have h:=n1 c.length (m2 K c) (g1 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n1 c.length (m2 K c) (g1 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[v8 c.length _ h.1] at hg;rw[v8 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i3 p e<=i3 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i3]
  | cons w ws ih=>simp only[cd,i3];exact Nat.add_le_add_left ih _
 omega
lemma Ki {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e8 M d lanes w)->Q4 M c3 (c.reverse++l2)=AC->A5 (2^d.length - 1) (g4 lanes.length) (m2 K lanes) K (c.reverse++l2)=AC->(⟨0,m2 K lanes - g1 (c.reverse++l2),c.reverse++l2⟩:g7) ∈ J3 (2^d.length - 1) (g4 lanes.length) K c3 M s (K2 AC s) c.length (m2 K lanes - g1 c.reverse) (b9 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold A5 at v;simp only[ag,ce,ble_eq,beq_eq,i4] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:b9 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kt t l
  unfold J3
  have h0:(!c.isEmpty&&beq (b9 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (b9 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[i9];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m2 K lanes - g1 c.reverse,c.reverse⟩:g7) ∈
   AA (motive:=fun _=>W g7) [] [⟨0,m2 K lanes - g1 c.reverse,c.reverse⟩]
    (AA
     (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (b9 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e8 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e8 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e8 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e8 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold A5 at h;simp only[ag,ce,ble_eq,beq_eq,i4] at h
  have m:b9 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kt k1 l
  rw[mZ AC (w::s)];unfold J3;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (b9 AC c.reverse) (b9 AC s)=2^d.length - 1 :=
    Kh hsub' g i m
   simp only[a1,j,Nat.beq_refl]
   have hnd':((c.reverse++s).map J.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map J.tt)
   have hwf':∀ x ∈ c.reverse++s,e8 M d lanes x:=fun x hx=>by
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
   have d3:g1 (w::c).reverse=g1 c.reverse+w.c:=by
    rw[ba,nB];change g1 c.reverse+(w.c+0)=_;omega
   have e2:sub (m2 K lanes - g1 c.reverse) w.c =
     m2 K lanes - g1 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e8 M d lanes x:=fun x hx=>by
    rw[ba,bk,BX] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e8 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m2 K lanes - g1 (w::c).reverse)&&&g4 lanes.length =
     g4 lanes.length:=by
    apply kJ o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (b9 AC c.reverse) w.s1=b9 AC (w::c).reverse:=by
    rw[ba,B4];change (b9 AC c.reverse)|||w.s1=(b9 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (b9 AC (w::c).reverse) (b9 AC s)=2^d.length - 1:=by
    apply Kh hsub' o i;rw[q];exact m
   simp only[y,i9,↓reduceIte,Ee,e2,i4,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e8 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma lL {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:B7 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(u4 c2 j f K k2 M m).all (fun s=>!l8 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a4 M A K k2:=by
 have m1:=b2;unfold B7 at b2
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v6 M d (AH j2)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Da M d (AH j2)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g6 p.1) (d&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i0&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e8 M a1 c w:=fun w hw=>X1 (x w hw);apply Mb m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g1 l,l⟩:g7) ∈ u4 c2 j f K k2 M m:=by
  unfold u4;rw[d3,r,t]
  have h1:=Ki p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g1,b9] using h1
 have c3:∀ w ∈ l,e8 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o3 d2
 have p1:l.length<=K+1:=by
  have:=p6 htr';rw[bv e1,bx] at this;omega
 have o0:=V3 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=P1 c3 (by omega)
 have z:=n1 c.length (m2 K c) (g1 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p4 (fun t2=>m4 t2 A) c K 1 (f - g1 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g9:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,m4 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g9.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ll (avM_fn:=fun t2=>m4 t2 A) s0 r2 h3 o K AC 0
  (f - g1 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g1 l,l⟩ c1;change !l8 M d a2 c2 j K AC 0 (f - g1 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b6 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:d8 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u4 i e g K j M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):a4 M A K j :=
 lL (Cx l) m h
lemma d9 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(u4 i e g K [] M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 Cb (b6 j l h)
lemma n2 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:d8 M c f i e g K d=AC) (m:∀ p ∈ d,d0 p.1 (p.2 - 1)) (h:(u4 i e g K [] M (l5 M c d a5)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):d0 M K :=
 Li (d9 j (fun p l=>kQ (m p l)) h)
abbrev u5 (cell target ngoal m60 guard k:ℕ) (s:g7):aa :=
 !l8 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev P9 (cell target ngoal m60 guard k:ℕ) (q:aa×g7):aa :=
 !l8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (u4 M60 GD BI K req M (l5 M T L A)).all (u5 M T NG M60 GD K)
lemma mW {K v t:ℕ} {g:W ℕ} (b0:d8 c9 i0 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (a2:(u4 v 0 0 K [] c9 (l5 c9 i0 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a4 c9 (B m) K (B m)):d0 c9 K:=by
 have c:=Cx (A:=a5) b0;have a0:=c;unfold B7 at c
 simp only[ag,ce,beq_eq,ble_eq,i4,w9,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v6 c9 i0 (AH j2)
 have i:∀ w ∈ l5 c9 i0 [] a5,e8 c9 r [] w :=
  fun w hw=>X1 (k w hw)
 apply Li;apply Cb;apply Mb a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (l5 c9 i0 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g1 l,l⟩:g7) ∈
   u4 v 0 0 K [] c9 (l5 c9 i0 [] a5):=by
  unfold u4
  have h1:=Ki (lanes:=[]) b1 (fun _ h=>by cases h)
   (l5 c9 i0 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g4,m2] using z)
  rw[q];simpa[g1,b9,g4,m2] using h1
 have h:=bo.mp a2 ⟨0,0 - g1 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact kA y (a1 m hm) zs hz hp
abbrev da:=[(59978550775,11)]
abbrev db:=[(57797512565,10)]
abbrev dc:=[(31632773120,10)]
abbrev dd:=[(587204835,8)]
abbrev de:=[(63250345600,10)]
abbrev df:=[(32715696000,10)]
abbrev dg:=[(145635,8)]
abbrev dh:=[(721599211,10)]
abbrev di:=[(771940398,9)]
abbrev dj:=B 3071
abbrev dk:=B 3583
abbrev dl:=B 4063
abbrev dm:=B 3967
abbrev dn:=B 4091
abbrev dp:=B 4031
abbrev dq:=B 2047
abbrev dr:=B 4094
abbrev ds:=B 4093
abbrev dt:=B 3839
abbrev du:=B 4079
abbrev dv:=B 4087
abbrev dw:=B 3551
abbrev dx:=B 3039
abbrev dy:=B 2043
abbrev dz:=B 2045
abbrev ea:=B 3581
abbrev eb:=B 3807
abbrev ec:=B 2046
abbrev ed:=B 2015
abbrev ee:=B 3838
abbrev ef:=B 3579
abbrev eg:=B 2031
abbrev eh:=B 3963
abbrev ei:=B 3935
abbrev ej:=B 3063
abbrev ek:=B 3837
abbrev el:=B 3055
abbrev em:=B 3069
abbrev en:=B 3567
abbrev eo:=B 3070
abbrev ep:=B 2039
abbrev er:=B 3999
abbrev es:=B 3965
abbrev et:=B 3951
abbrev eu:=B 4027
abbrev ev:=B 3582
abbrev ew:=B 3575
abbrev ex:=B 4030
abbrev ey:=B 3835
abbrev ez:=B 3966
abbrev fa:=B 3067
abbrev fb:=B 3831
abbrev fc:=B 3959
abbrev fd:=B 4015
abbrev fe:=B 3823
abbrev ff:=1090785345
abbrev fg:=34905131040
abbrev fh:=1056964608
abbrev fi:=8726282760
abbrev fj:=17452565520
abbrev fk:=4363141380
abbrev fl:=67645734912
abbrev fm:=2181570690
abbrev fo:=0x7ffffffffffffffffffffffff
abbrev fp:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fq:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fr:=16515072
abbrev fs:=0x7fffffffffffffff
abbrev ft:=258048
abbrev fu:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fv:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fw:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fx:=0xfffffffffffffffffffffffff
abbrev fy:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fz:=0xffffffffffffffff
abbrev ga:=51254397935
abbrev gb:=64340868859
abbrev gc:=0x820820820
abbrev gf:=67612438400
abbrev gg:=0x820820820820820
abbrev gh:=0x20820820820820
abbrev gi:=66537906045
abbrev gj:=64356335355
abbrev gk:=57797512565
abbrev gl:=0xfffffffffffffff
abbrev gm:=0xffffffffffffffffffffffff
abbrev gn:=255652800
abbrev gp:=11451115
abbrev gq:=0x820820820820
abbrev gr:=755161965
abbrev gu:=66537902141
abbrev gv:=59978776055
abbrev gw:=31632773120
abbrev gx:=0x7ffffffff
abbrev gy:=66521915261
abbrev gz:=68719476672
abbrev ia:=771943342
abbrev ib:=0x20820820
abbrev ic:=54774414528
abbrev ie:=32715696000
abbrev ig:=59992968695
abbrev ii:=53687299200
abbrev ij:=16361780160
abbrev ik:=64356335296
abbrev il:=58902187446
abbrev im:=62159822457
abbrev ip:=25871822621
abbrev iq:=23997277568
abbrev ir:=0xffffffffffffffffffffffffffffffffffff
abbrev it:=49073359725
abbrev iu:=66588503936
abbrev iv:=59070447040
abbrev iw:=0x820820
abbrev ix:=66588503998
abbrev iy:=57811406197
abbrev iz:=0x20820820820
abbrev ja:=255652815
abbrev jb:=23997186048
abbrev jc:=15270936576
abbrev jd:=0x820820820820820820820820820820820820820820820
abbrev je:=0x820820820820820820820820820820
abbrev jf:=0xfffffffffffffffffffffffffffffffffff
abbrev jg:=53435436145
abbrev jh:=52626197568
abbrev ji:=22554084672
abbrev jj:=63366479552
abbrev jk:=30534647808
abbrev jl:=27917393920
abbrev jm:=25087968704
abbrev jn:=21480080640
abbrev jo:=15267266574
abbrev jp:=0x7ffffffffffffffffffffff
abbrev jq:=0x20820
abbrev jr:=42530245095
abbrev js:=25087968727
abbrev jt:=23628177408
abbrev ju:=14180155392
abbrev jv:=0xfffffffff
abbrev jw:=26850201600
abbrev jx:=23991508992
abbrev jy:=15711995
abbrev jz:=58888252800
abbrev kc:=54761045235
abbrev kd:=49404373934
abbrev ke:=42847654114
abbrev kf:=12888048384
abbrev kg:=255651855
abbrev kh:=221564928
abbrev ki:=771943296
abbrev kj:=63250345600
abbrev kk:=28998217728
abbrev kl:=25087967232
abbrev km:=21810382080
abbrev kn:=15267324800
abbrev ko:=15179385
abbrev kp:=637692288
abbrev kq:=23622410240
abbrev kr:=10918464
abbrev ks:=721599211
abbrev kt:=61218463296
abbrev ku:=52613352561
abbrev kv:=42563797218
abbrev kx:=41741926528
abbrev ky:=40699646048
abbrev kz:=38552670434
abbrev la:=38537466082
abbrev lc:=30534649600
abbrev ld:=25870511872
abbrev lf:=25838259997
abbrev lg:=25836949277
abbrev lh:=25803664921
abbrev li:=25803402777
abbrev lj:=22906404864
abbrev lk:=15267267456
abbrev ll:=234939264
abbrev lm:=0xfffff
abbrev ln:=54525955200
abbrev lp:=52613553265
abbrev lq:=44034165312
abbrev lr:=42711122146
abbrev lu:=25838256157
abbrev lv:=22554170688
abbrev lw:=654473703
abbrev lx:=503441280
abbrev ly:=0x7fffffffffffff
abbrev lz:=8690600717
abbrev ma:=1006878780
abbrev mb:=0x64d4df6104a200431c79618a7515e368f52108339b815209
abbrev md:=167813760
abbrev me:=57996438912
abbrev mf:=57797509173
abbrev mg:=56908320117
abbrev mh:=50163878830
abbrev mi:=45801802368
abbrev mj:=40684965984
abbrev ml:=32220241920
abbrev mm:=25871822592
abbrev mn:=23997276160
abbrev mo:=23622411648
abbrev mq:=0x3ffff
abbrev mr:=771940398
abbrev ms:=201376512
abbrev mt:=0xffffffffffffff
abbrev mu:=0x80e68859388d41f70729910178c60684f6c98d174b
abbrev mv:=65431388220
abbrev mw:=58888031670
abbrev mx:=56922213749
abbrev my:=53687296000
abbrev mz:=46182349504
abbrev nd:=42847654080
abbrev nf:=42698232034
abbrev ng:=40699645984
abbrev nh:=29451202560
abbrev ni:=24702186944
abbrev nj:=17280544021
abbrev nl:=771754926
abbrev nm:=238609280
abbrev nn:=63250341888
abbrev np:=59991920119
abbrev nq:=59978550775
abbrev nr:=55616474355
abbrev ns:=54525952000
abbrev nt:=26850201625
abbrev nv:=24696157655
abbrev nx:=23997187456
abbrev ny:=23991510400
abbrev nz:=23991420288
abbrev oa:=16361718720
abbrev ob:=15270993920
abbrev oc:=13581555
abbrev od:=13086229248
abbrev oe:=13048945
abbrev og:=0x3d086224a6dc0c4556
abbrev oh:=939753528
abbrev oi:=732695275
abbrev oj:=153637056
abbrev ok:=102015744
abbrev ol:=11451072
abbrev oo:=11145442
abbrev oq:=7190208
abbrev os:=738377772
abbrev ot:=704817792
abbrev ou:=704645802
abbrev ov:=671236258
abbrev ow:=66521911357
abbrev ox:=59992968640
abbrev oy:=57811402805
abbrev oz:=49404373888
abbrev pa:=46903593664
abbrev pb:=46892321515
abbrev pc:=30072225792
abbrev pd:=25838256128
abbrev pe:=25769840153
abbrev pf:=24702186967
abbrev pg:=23628087296
abbrev ph:=22900899840
abbrev pk:=20724842515
abbrev pl:=19634061312
abbrev pm:=187478720
abbrev pn:=17281846549
abbrev po:=17246981397
abbrev pp:=15270994816
abbrev pr:=15267323904
abbrev ps:=100707084
abbrev pt:=0xfffffffffffffffffffff
abbrev pu:=178923
abbrev pv:=0x8503e224a6dc0c455680e7cd8d178c
abbrev pw:=0x79f6136d569465271675718730d001
abbrev px:=0x8320935945d39b3da41c318821515
abbrev py:=5794516992
abbrev ra:=503439390
abbrev rb:=369098774
abbrev rc:=212211
abbrev rd:=174720
abbrev re:=6657600
abbrev rf:=2928651
abbrev rg:=64440483840
abbrev rh:=61069295616
abbrev ri:=55834787892
abbrev rj:=55629843648
abbrev rk:=53700406400
abbrev rl:=50164067200
abbrev rm:=50163875886
abbrev rn:=49404185472
abbrev ro:=40358906176
abbrev rp:=38552670400
abbrev rq:=38168168675
abbrev rr:=37590284480
abbrev rs:=32212379520
abbrev rt:=28991139867
abbrev ru:=28353601536
abbrev rv:=25803664896
abbrev rx:=25088061440
abbrev ry:=23628177430
abbrev rz:=20401172480
abbrev sc:=16361717760
abbrev sd:=13086228492
abbrev se:=5858688
abbrev sf:=698616425
abbrev sg:=637536640
abbrev sh:=443131520
abbrev si:=238608398
abbrev sj:=187478731
abbrev sk:=8691950336
abbrev sn:=7669829824
abbrev so:=12848241
abbrev sp:=10750569
abbrev sq:=0x60c64d68f7506ce7117927d38158d68548972092ca083144
abbrev sr:=0x4d81c665204c3407de55c24a6d60d03c48625dd15151a08e
abbrev ss:=62292467712
abbrev su:=62277267072
abbrev sv:=6124992
abbrev sw:=61218459705
abbrev sx:=57811406144
abbrev sy:=51266718656
abbrev s2:=48330181440
abbrev s3:=41889255616
abbrev s4:=41620603042
abbrev s5:=41439881600
abbrev s6:=41439725990
abbrev s7:=40817606818
abbrev s8:=40817606784
abbrev s9:=40563114080
abbrev ta:=40550531168
abbrev tb:=37594271936
abbrev tc:=37581109475
abbrev td:=36389982304
abbrev te:=33806217247
abbrev tf:=33294251968
abbrev tg:=31146235712
abbrev th:=30534647836
abbrev ti:=28360417280
abbrev tj:=25770897180
abbrev tk:=25770897152
abbrev tm:=24702092736
abbrev tn:=2396169
abbrev tp:=21810380820
abbrev tq:=20719861779
abbrev tr:=20719861760
abbrev ts:=20406075392
abbrev tu:=17281584404
abbrev tv:=17280544000
abbrev tw:=17248292117
abbrev tx:=17181191424
abbrev ty:=17181183253
abbrev tz:=17180142592
abbrev ua:=17179872273
abbrev ub:=16357786575
abbrev uc:=15036112896
abbrev ud:=15036055552
abbrev ue:=15032443776
abbrev uf:=10907811840
abbrev ug:=0x8e58e8a28a28a218638e38e39639659659659659659a6
abbrev uh:=0x8a28a2861
abbrev ui:=0x81084a7dc8c479620f1db2c319535a442314741613017
abbrev uj:=305673
abbrev uk:=973319866
abbrev ul:=838864050
abbrev um:=587204835
abbrev uo:=392000960
abbrev uq:=391905303
abbrev ur:=323747859
abbrev ut:=306708498
abbrev uu:=255651840
abbrev uv:=251720640
abbrev uw:=238608384
abbrev ux:=153637058
abbrev uy:=12250030
abbrev uz:=11448363
abbrev va:=102260736
abbrev vb:=102015757
abbrev vc:=0x79f00d30161349918708e6941517570cf6d5110716
abbrev vd:=0x249249238e38a1
abbrev ve:=6442475904
abbrev vf:=4697702400
abbrev vg:=1864128
abbrev vh:=158118
abbrev vi:=0xffffffff
abbrev vj:=57996435456
abbrev vk:=56706993408
abbrev vl:=52613550129
abbrev vm:=50164064256
abbrev vn:=50163878784
abbrev vo:=49073359680
abbrev vp:=49073356845
abbrev vq:=47982837804
abbrev vr:=46182349547
abbrev vs:=40802191782
abbrev vt:=39728449893
abbrev vu:=32715694080
abbrev vv:=31632773149
abbrev vw:=30072225820
abbrev vx:=29444124699
abbrev vy:=28353495040
abbrev vz:=26850099200
abbrev wc:=23628178816
abbrev wd:=22900901205
abbrev we:=22554084693
abbrev wf:=21480079380
abbrev wg:=17281844501
abbrev wh:=17281590528
abbrev wi:=16361717775
abbrev wj:=11998638091
abbrev wk:=11998638080
abbrev wl:=11814088704
abbrev wm:=0x2432021c12842c518024f20e1cd2902d118c
abbrev wn:=9320640
abbrev wo:=855641331
abbrev wp:=738380588
abbrev wq:=732871360
abbrev wr:=688033833
abbrev wt:=5857302
abbrev wu:=5857280
abbrev wv:=4457553
abbrev ww:=3994560
abbrev wx:=374957440
abbrev wy:=318768339
abbrev wz:=2929344
abbrev xb:=234881920
abbrev xc:=187478027
abbrev xd:=100705024
abbrev xe:=100687878
abbrev xf:=0x228a2
abbrev xg:=7806124226
abbrev xh:=6715687040
abbrev xi:=237177
abbrev xj:=203889
abbrev xk:=155686
abbrev xl:=145635
abbrev xm:=29127
abbrev xn:=15405282
abbrev xo:=14646775
abbrev xp:=0xa689e8a239639659659249649e28a5
abbrev xq:=0x9e79679e49628a28e49298e8a25963
abbrev xr:=0x7d03621ca65c0444d684f80e8d178c
abbrev xt:=0x7c778641159710588b2a371d849808
abbrev xu:=0x45d3590c23da6ce55424886031841c
abbrev xv:=0x10a0c90880473117a300b61d185497
abbrev xw:=0xc910a04708800b1463117a361d497
abbrev xx:=0x238e68e59269a69a38e48e38e38e5
abbrev xy:=0x20820820820820820820820820820
abbrev xz:=869010675
abbrev ya:=834931825
abbrev yc:=822086769
abbrev yd:=754977645
abbrev ye:=688036457
abbrev yf:=688017504
abbrev yg:=687868521
abbrev yh:=637689894
abbrev yi:=596379840
abbrev yj:=391999511
abbrev yk:=251719695
abbrev yl:=221564941
abbrev ym:=218157888
abbrev yn:=218157056
abbrev yo:=208050
abbrev yp:=187478016
abbrev yq:=153636866
abbrev yr:=117469632
abbrev yu:=117469191
abbrev yv:=102014989
abbrev yw:=100688256
abbrev yx:=67662512064
abbrev yy:=67612434432
abbrev yz:=66588499968
abbrev za:=66537905984
abbrev zb:=66537902080
abbrev zd:=65514495808
abbrev ze:=65431392000
abbrev zf:=65431388160
abbrev zg:=63265549952
abbrev zi:=62159818809
abbrev zj:=61218463353
abbrev zk:=61203521145
abbrev zm:=59993190400
abbrev zn:=59978776000
abbrev zo:=58888028214
abbrev zp:=57996217782
abbrev zq:=57797729653
abbrev zr:=56922430837
abbrev zu:=56908537205
abbrev zv:=56706993460
abbrev zw:=56706990132
abbrev zx:=55848419380
abbrev zy:=54774411264
abbrev zz:=54539062400
abbrev F2:=53700201600
abbrev L0:=53687094400
abbrev L3:=50175937454
abbrev L7:=50175937408
abbrev St:=47256174592
abbrev aa0:=46892497600
abbrev aa1:=44034162688
abbrev aa2:=42429579490
abbrev aa3:=41607708800
abbrev aa4:=41439725952
abbrev aa5:=40813346978
abbrev aa6:=39741030496
abbrev aa7:=37596369088
abbrev aa8:=37581164770
abbrev aa9:=35433680992
abbrev ab0:=32723558400
abbrev ab1:=31625170973
abbrev ab2:=27924209664
abbrev ab3:=27269632000
abbrev ab4:=25870509824
abbrev ab5:=25836947200
abbrev ab6:=25803402752
abbrev ab7:=25770110464
abbrev ab8:=23628088704
abbrev ab9:=22906404885
abbrev ac0:=21810462720
abbrev ac1:=20406153216
abbrev ac2:=19629343872
abbrev ac3:=17281851392
abbrev ac4:=17280797973
abbrev ac5:=17181189376
abbrev ac6:=17181181184
abbrev ac7:=17180925952
abbrev ac8:=17179880465
abbrev ac9:=17179872533
abbrev ad0:=17179872256
abbrev ad1:=16110121920
abbrev ad2:=13962051584
abbrev ad3:=11995709451
abbrev ad4:=5059795
abbrev ad5:=5059776
abbrev ad6:=8690639616
abbrev ad7:=8690597900
abbrev ad8:=8657043468
abbrev ad9:=8591026956
abbrev ae0:=7633633287
abbrev ae1:=7520997568
abbrev ae2:=7516193223
abbrev ae3:=6845186176
abbrev ae4:=67144461
abbrev ae5:=6576685184
abbrev ae6:=6576668674
abbrev ae7:=6447251456
abbrev ae8:=5372903488
abbrev ae9:=50331843
abbrev af0:=298521
abbrev af1:=14880864
abbrev af2:=12848192
abbrev af3:=0x259659649249249238e38a1
abbrev af4:=0x20820820820820820820820
abbrev af5:=971480697
abbrev af6:=939737120
abbrev af7:=851971250
abbrev af8:=766955565
abbrev af9:=698781737
abbrev ag0:=671236224
abbrev ag1:=664697280
abbrev ag2:=511305600
abbrev ag3:=469878528
abbrev ag4:=453097179
abbrev ag5:=369190272
abbrev ag6:=306709632
abbrev ag7:=302063634
abbrev ag8:=255590415
abbrev ag9:=201375756
abbrev ah0:=184550091
abbrev ah1:=134234240
abbrev ah2:=119275520
abbrev ah3:=117440519
abbrev ah4:=100707072
abbrev ah5:=100665605
abbrev ah6:=0x9648a58a28a3865965962
abbrev ah7:=0x820820820820820820820
abbrev ah8:=6656000
abbrev ah9:=3994575
abbrev ai0:=3461952
abbrev ai1:=3408704
abbrev ai2:=3195648
abbrev ai3:=306713
abbrev ai4:=2359881
abbrev ai5:=0x238e38e39249a6925965
abbrev ai6:=0x20820820820820820820
lemma i2:a5.all (fun x=>(Nat.land x c9==x)&&(x != 0)&&(x != c9))=AC:=by decide +kernel
lemma i8:a5.Nodup:=by decide +kernel
abbrev iW:List (ℕ×ℕ):=[]
abbrev iX:List (ℕ×ℕ):=[]
abbrev iY:=[(kq,5)]
abbrev gU:=[(jx,7),(jb,7),(kq,5),(pg,5)]
abbrev gV:=[(kq,5),(jx,7),(kl,9),(ac1,8),(jt,8)]
abbrev gW:=[(nh,11)]
abbrev gX:=[(rx,11)]
abbrev gY:List (ℕ×ℕ):=[]
abbrev gZ:=[(mi,6),(lq,6),(uf,5)]
abbrev hD:List (ℕ×ℕ):=[]
abbrev hE:List (ℕ×ℕ):=[]
abbrev hH:=[(mi,6),(lk,7),(od,5)]
abbrev hI:=[(ud,5),(kf,5)]
abbrev hJ:=[(sc,9),(vn,9),(s2,9),(lk,7),(rn,8),(vo,8),(pa,9),(ud,5),(11814043648,5)]
abbrev hM:=[(sy,12)]
abbrev hP:=[(ox,12)]
abbrev hQ:=[(mo,6),(km,5),(jx,7),(ac0,5)]
abbrev hU:=[(jb,7),(jn,5)]
abbrev hV:List (ℕ×ℕ):=[]
abbrev hW:=[(jn,5),(ny,9),(jt,8),(nx,9),(ac0,5)]
abbrev hZ:=[(iq,11)]
abbrev iA:=[(ji,7)]
abbrev iB:=[(mi,6),(ln,6),(ii,6),(nn,8)]
abbrev iC:=[(145600,5)]
abbrev iD:List (ℕ×ℕ):=[]
abbrev Qo:List (ℕ×ℕ):=[]
abbrev Qp:=[(os,5),(oh,4)]
abbrev Qq:=[(lj,7),(jh,6),(ro,7)]
abbrev Qr:=[(ii,6)]
abbrev Qs:=[(jl,5)]
abbrev Qt:=[(vj,7),(rg,7),(ss,7)]
abbrev Qu:=[(ph,5),(jb,7),(ts,5),(lj,7),(tr,5),(pg,5)]
abbrev Qv:=[(lj,7),(jx,7),(vj,7),(pl,5),(jb,7),(zy,7),(mn,9),(kl,9)]
abbrev Qw:=[(kh,7),(jk,7),(ju,7)]
abbrev Qx:=[(ud,5),(uf,5)]
abbrev Qy:=[(ju,8)]
abbrev Qz:=[(kh,8)]
abbrev Ra:List (ℕ×ℕ):=[]
abbrev Rb:=[(ju,7),(jw,6),(jk,6),(pc,6),(kh,7),(yn,5),(ad2,5),(ab3,7)]
abbrev Rc:List (ℕ×ℕ):=[]
abbrev Rd:=[(so,6),(xj,5)]
abbrev Re:=[(jk,6)]
abbrev Rf:=[(391999488,7),(uq,7),(ur,6),(369188886,6),(yu,6),(wt,6)]
abbrev Rg:=[(tg,9),(rg,7),(lq,6),(jh,6)]
abbrev Rh:=[(jh,6),(zf,7),(rg,7),(lq,6),(gw,10),(lj,7),(sx,9),(ju,7),(49085156160,9),(zd,10)]
abbrev Ri:=[(kj,10),(sc,9),(rr,7),(jh,6),(lq,6),(ii,6),(L7,9),(yz,9),(zm,11),(za,12)]
abbrev Rj:=[(ad5,8)]
abbrev Rk:=[(ad5,8)]
abbrev Rl:=[(ii,8)]
abbrev Rm:List (ℕ×ℕ):=[]
abbrev Rn:=[(ii,7),(rr,7),(my,5),(145600,5),(rz,5)]
abbrev Ro:=[(ac1,8)]
abbrev Rp:=[(rj,10)]
abbrev Rq:List (ℕ×ℕ):=[]
abbrev Rr:=[(xm,6),(ve,5)]
abbrev Rs:=[(jl,5),(my,5),(tr,5),(ru,7),(F2,5),(ts,5),(rj,9),(kt,9),(pl,5)]
abbrev Rt:=de
abbrev Ru:List (ℕ×ℕ):=[]
abbrev Rv:=[(ag3,6)]
abbrev Rw:=[(mo,6),(se,6),(ve,5)]
abbrev Rx:=[(ku,6),(xj,5)]
abbrev Ry:=[(ku,6),(ln,6),(ns,5),(jg,7),(wy,6),(ul,6),(tq,6),(tr,5)]
abbrev Rz:=[(jw,6),(re,6),(kr,6),(su,8),(aa1,5),(oq,8),(kk,8),(mz,9),(lq,6)]
abbrev Sa:=[(jj,11)]
abbrev Sb:=[(ic,10)]
abbrev Sc:=[(jl,5),(wl,6),(lq,6),(jw,6),(jh,6),(ii,6),(zy,7)]
abbrev Sd:=[(nn,8),(jw,6),(jh,6),(uf,5),(pl,5),(jl,5),(ru,7),(jj,10)]
abbrev Se:=[(kp,7),(ot,7),(md,5)]
abbrev Sf:=[(yu,6),(45067,5),(kh,7),(rf,7),(si,9)]
abbrev Sg:=[(lk,7),(ms,5),(ue,6),(pr,7),(od,5),(md,5)]
abbrev Sh:=[(lx,9)]
abbrev Si:=[(yk,9)]
abbrev Sj:=[(uu,9)]
abbrev Sk:=[(uc,6),(jc,6),(uw,6),(pr,6)]
abbrev Sl:=[(xc,8),(kh,7),(rf,6),(uw,6),(3727374,6),(yp,6),(yn,5)]
abbrev Sm:=[(jx,8)]
abbrev Sn:=[(km,5),(jk,6),(jx,7),(nz,7),(jl,5),(kq,5)]
abbrev So:=[(tm,7),(lv,7),(mo,6),(se,6),(ji,6),(vg,6)]
abbrev Sp:=[(ln,6),(kp,6),(ii,6),(s5,7),(ny,8)]
abbrev Sq:=[(rg,7),(vj,7),(ss,7),(ii,6),(mo,6),(uc,6),(jl,5),(jn,5),(kf,5),(11184768,5)]
abbrev Sr:=[(jc,7),(ik,12),(sc,9),(kl,9),(gw,10),(ie,10),(ni,9),(ad1,9),(jj,10),(iu,10)]
abbrev Ss:=[(wn,8),(oe,7),(xl,8),(yo,7),(5058579,7)]
abbrev Su:=[(wn,8),(xl,8),(kr,6),(uz,8),(rd,5)]
abbrev Sv:=[(3728256,6),(va,5),(lx,9),(se,7),(sh,8)]
abbrev Sw:=[(ie,10),(rl,10)]
abbrev Sx:=[(lx,9),(ki,9)]
abbrev Sy:=[(vu,8),(vm,7)]
abbrev Sz:=[(ot,6),(kp,6),(sg,5),(rd,5)]
abbrev Ta:=[(ii,7),(rd,5),(yy,9),(ki,8)]
abbrev Tb:=df
abbrev Tc:=de
abbrev Td:=[(ki,8),(s5,7),(vm,7),(mi,6)]
abbrev Te:=[(ki,8),(jk,6),(ii,6),(mi,6),(nn,7),(kj,9),(jz,9),(rd,5),(rl,9),(vm,7)]
abbrev Tf:=df
abbrev Tg:=df
abbrev Th:=[(kn,9)]
abbrev Ti:=[(jx,7),(ii,7)]
abbrev Tj:=[(ii,6),(km,5),(mo,6),(ln,6),(ns,5),(jx,7),(nz,7),(kq,5)]
abbrev Tk:=[(jz,10)]
abbrev Tl:=[(lx,9)]
abbrev Tm:List (ℕ×ℕ):=[]
abbrev Tn:=[(ny,8),(jk,6),(vu,8),(kj,9),(mi,6),(ot,6),(lk,6),(ll,6),(mo,6)]
abbrev To:=[(ku,6)]
abbrev Tp:=[(ln,6),(ul,6),(sg,5),(vk,6),(zv,8),(s6,8)]
abbrev Tq:=[(45067,5),(rd,5),(170601,6)]
abbrev Tr:=[(pu,9)]
abbrev Ts:=[(wn,8)]
abbrev Tt:=[(wn,8)]
abbrev Tu:=[(2929355,9)]
abbrev Tv:=[(rf,7),(kr,6),(wz,6),(rd,5),(798912,5),(45067,5)]
abbrev Tw:=[(mg,8),(tp,5),(wd,8),(3185,5)]
abbrev Tx:List (ℕ×ℕ):=[]
abbrev Ty:=[(yc,6)]
abbrev Tz:=[(km,5),(ph,5),(tp,5),(jg,8),(yc,6)]
abbrev Ua:=[(zv,8),(mg,8),(km,5),(3185,5)]
abbrev Ub:=[(mg,8),(ph,5),(tp,5),(ku,6),(mf,8),(57797512512,8)]
abbrev Uc:=[(tp,5),(km,5),(mg,8),(ku,6)]
abbrev Ud:=[(gf,11),(mw,10),(uy,10),(gp,10),(gr,10),(lc,8)]
abbrev Ue:List (ℕ×ℕ):=[]
abbrev Uf:=[(jk,6),(zw,5),(oh,4),(ri,4),(os,5),(th,7)]
abbrev Ug:=[(oh,4),(vl,4),(wr,4)]
abbrev Uh:=[(mf,7),(oh,4),(ri,4),(vl,4),(53435433009,4),(mv,8),(jk,6),(vp,7),(755159085,7),(ma,7),(rh,4),(zi,7),(zw,5),(wr,4)]
abbrev Ui:List (ℕ×ℕ):=[]
abbrev Uj:=di
abbrev Uk:=[(ki,9)]
abbrev Ul:=di
abbrev Um:=di
abbrev Un:=[(os,5)]
abbrev Uo:=[(ll,6),(ym,5),(yr,5)]
abbrev Up:=[(ou,6),(vh,6),(kp,6),(ot,6),(mr,7),(os,5),(wp,6),(ki,8)]
abbrev Uq:=[(oq,9),(ol,9)]
abbrev Ur:=dg
abbrev Us:=dg
abbrev Ut:=[(kr,6),(xj,5),(oe,7),(so,6),(3185,5),(2665,5)]
abbrev Uu:=[(uz,7),(kr,6),(wz,6),(rf,6),(sp,6),(11184768,5)]
abbrev Uv:=[(15445690,8),(oc,9),(uz,7),(2665,5),(yo,6),(sp,6),(rd,5),(kr,6),(gp,9),(ko,9)]
abbrev Uw:=[(10918505,9)]
abbrev Ux:=[(ae9,5),(sg,5)]
abbrev Uy:=[(jw,7),(tn,5)]
abbrev Uz:List (ℕ×ℕ):=[]
abbrev Va:=[(721423083,9),(jr,9),(251659215,8),(nl,8),(jo,7),(lk,7)]
abbrev Vb:=[(kq,5),(pg,5)]
abbrev Vc:=[(jt,6),(jn,5),(mo,6),(se,6),(rk,7)]
abbrev Vd:=[(os,5)]
abbrev Ve:=[(wv,5),(xj,5),(re,6),(oe,7),(so,6)]
abbrev Vf:=[(xi,8),(ah8,5)]
abbrev Vg:=[(ou,6),(xb,5),(pb,9),(ub,9),(jr,9),(mh,9),(it,10)]
abbrev Vh:=[(2405,5),(rq,7),(sg,5)]
abbrev Vi:=[(gr,9)]
abbrev Vj:=[(gr,9)]
abbrev Vk:=[(ye,7),(wr,4),(ag9,5),(ms,5),(yd,6)]
abbrev Vl:=[(os,5),(wp,6),(187245,6),(yg,5),(ym,5),(wr,4),(yd,6)]
abbrev Vm:=[(vp,7),(mi,6),(it,9),(jr,9),(mh,9),(rq,7)]
abbrev Vn:=[(jr,9),(mi,6),(ou,6),(it,9),(2665,5),(2405,5),(rm,7)]
abbrev Vo:=[(mh,10)]
abbrev Vp:=dd
abbrev Vq:=dd
abbrev Vr:=[(it,10)]
abbrev Vs:=[(tc,7),(ii,7),(rz,5),(my,5),(20401172499,7),(rc,9)]
abbrev Vt:=[(pb,10)]
abbrev Vu:=[(it,10)]
abbrev Vv:List (ℕ×ℕ):=[]
abbrev Vw:=[(it,9),(vt,5),(od,5),(sd,5),(mh,9),(vs,4),(s6,7),(ub,9),(ae2,4)]
abbrev Vx:=[(aa4,5),(vt,5),(ae0,5)]
abbrev Vy:=[(it,9),(jr,8),(rm,7),(nl,7),(16357786560,7),(mi,6),(ou,6),(lk,6),(ah0,6),(jo,6),(ad3,6),(vt,5),(yg,5),(ae0,5),(aa4,5)]
abbrev Vz:=[(jz,10)]
abbrev Wa:=[(nq,11),(zn,11)]
abbrev Wb:=[(lq,7),(vz,5),(jw,7),(jh,7),(kr,7),(re,7)]
abbrev Wc:=[(nv,10)]
abbrev Wd:=da
abbrev We:=[(pu,9)]
abbrev Wf:=[(ol,9)]
abbrev Wg:=[(170601,6),(45771,6),(174762,6)]
abbrev Wh:=[(ol,8),(pu,8),(170601,6),(45771,6),(174762,6),(tn,5)]
abbrev Wi:=[(pu,9)]
abbrev Wj:=[(lw,10),(nq,11)]
abbrev Wk:=[(nq,11),(kc,10)]
abbrev Wl:=dg
abbrev Wm:=da
abbrev Wn:=[(nv,10)]
abbrev Wo:=da
abbrev Wp:=db
abbrev Wq:=[(zq,11)]
abbrev Wr:=[(lj,7)]
abbrev Ws:=[(gk,9),(mv,9),(gr,9),(ma,7),(oh,4),(ye,7),(jk,7),(it,9),(jg,7)]
abbrev Wt:=db
abbrev Wu:=[(jg,7),(lp,7)]
abbrev Wv:List (ℕ×ℕ):=[]
abbrev Ww:=[(xi,8)]
abbrev Wx:=[(jg,7)]
abbrev Wy:=[(jg,6),(xi,6)]
abbrev Wz:List (ℕ×ℕ):=[]
abbrev Xa:=[(gk,9),(ow,10),(vp,7),(mf,7),(zf,7),(it,9),(im,9),(rh,5)]
abbrev Xb:=[(ri,4),(vl,4),(mf,7),(ow,10),(lp,7),(ma,7),(gr,9),(620910949,7)]
abbrev Xc:=[(lc,7),(vq,5),(gk,9),(gr,9),(ri,4),(ow,10),(ma,7),(im,9),(mf,7),(it,9)]
abbrev Xd:=[(rj,10)]
abbrev Xe:=[(nq,11),(ox,11)]
abbrev Xf:=[(yi,8)]
abbrev Xg:=da
abbrev Xh:=[(np,12)]
abbrev Xi:=[(nq,11),(pk,9)]
abbrev Xj:=[(gk,10),(jm,10)]
abbrev Xk:=[(gk,10),(kl,9)]
abbrev Xl:=[(jm,10)]
abbrev Xm:=da
abbrev Xn:=[(xi,6),(lp,7)]
abbrev Xo:=[(sw,8),(zk,8),(oe,7),(kr,6),(re,6),(jh,6)]
abbrev Xp:=[(te,11),(oi,9),(oc,9),(ou,6),(vh,6),(gf,11),(9701696,5),(1039650877,10),(ia,10),(jy,11),(gv,12),(gy,12),(51266718703,12),(gp,9),(16510910,10),(654471207,7),(uz,7),(nh,9),(12247086,7),(rm,7)]
abbrev Xq:=[(jn,5)]
abbrev Xr:=[(jb,7),(20724842496,8),(323749056,8),(ji,8)]
abbrev Xs:=[(sv,9),(798912,5),(24966,5),(wt,7),(xm,7),(ad4,9),(20406153235,9),(ry,9),(nv,10)]
abbrev Xt:List (ℕ×ℕ):=[]
abbrev Xu:List (ℕ×ℕ):=[]
abbrev Xv:=[(ag5,7),(va,5),(ag6,5),(yw,5)]
abbrev Xw:=[(ac2,5),(nx,9),(wx,9),(pl,5),(yw,5),(va,5),(ag5,7),(mn,8),(nz,7)]
abbrev Xx:List (ℕ×ℕ):=[]
abbrev Xy:=[(gp,10)]
abbrev Xz:=[(nr,9),(3185,5),(79059,6),(uk,9),(kc,9),(wy,6),(vx,9),(tq,6),(ag7,5),(46892497643,11)]
abbrev Ya:=[(wo,9)]
abbrev Yb:=[(gb,12)]
abbrev Yc:List (ℕ×ℕ):=[]
abbrev Yd:=[(jg,7),(ns,5),(rz,5),(tr,5),(kc,9),(nr,9),(my,5),(ru,7),(L0,4)]
abbrev Ye:=[(rc,9)]
abbrev Yf:=[(kc,10)]
abbrev Yg:=[(lp,7),(jg,7),(ul,6),(rc,8),(nr,9),(kj,9),(wy,6),(vx,9)]
abbrev Yh:=[(ji,8)]
abbrev Yi:=[(mg,8),(ji,7),(jh,6),(ku,6),(so,6),(jn,5),(wv,5),(18258067473,5),(wf,5)]
abbrev Yj:=[(jn,5),(wf,5)]
abbrev Yk:=[(af7,7),(zz,7),(jb,7),(wf,5),(jn,5),(zp,9)]
abbrev Yl:=[(23997186070,9)]
abbrev Ym:=[(oe,8),(6657625,8),(kr,7),(sp,7),(af2,5),(ai4,5)]
abbrev Yn:=[(mw,10)]
abbrev Yo:=[(uy,10)]
abbrev Yp:=[(12249984,9)]
abbrev Yq:=[(kf,5),(ai2,5),(uc,6),(ue,6),(45108341376,7)]
abbrev Yr:=[(oz,9),(11717420,8),(47256177452,8),(191406,7),(vh,6),(10119552,6),(58240,5),(ve,5),(rd,5)]
abbrev Ys:=[(jb,8)]
abbrev Yt:=[(km,5),(ln,6),(jn,5),(nz,7),(ns,5),(jb,7),(ul,6)]
abbrev Yu:=[(jn,5)]
abbrev Yv:=[(xz,9),(gb,12),(gv,12),(ji,7),(ie,10),(nh,9),(mx,10),(gk,10),(uo,9),(kl,9),(kj,9),(vx,9),(528347167,11),(me,9),(il,11),(ab8,6),(se,6),(rt,7),(jt,6),(ts,5)]
abbrev Yw:=[(md,5),(ms,5),(xb,5)]
abbrev Yx:=[(lk,7),(58240,5),(md,5),(ms,5),(od,5),(xb,5),(ll,8)]
abbrev Yy:=[(pm,9),(wk,9)]
abbrev Yz:=[(vu,8),(pr,6),(jl,5),(kq,5),(wu,5),(va,5),(ti,8),(jb,6),(ob,8),(vy,5)]
abbrev Za:=[(ll,8)]
abbrev Zb:=[(uu,9)]
abbrev Zc:=[(pm,9)]
abbrev Zd:=[(ww,8),(kh,7),(uw,6),(yp,6),(3728256,6),(ai1,5),(ms,5),(md,5),(yn,5)]
abbrev Ze:=[(gn,10),(16361779200,10)]
abbrev Zf:=[(uw,6),(ai2,5),(ud,5),(kn,9),(jc,7)]
abbrev Zg:=[(pp,10)]
abbrev Zh:=[(pp,10)]
abbrev Zi:=[(sc,9)]
abbrev Zj:=[(pm,9)]
abbrev Zk:=[(nm,9)]
abbrev Zl:=[(ww,8),(uv,7),(wz,6),(xb,5),(md,5),(58240,5)]
abbrev Zm:=[(uv,7),(vg,7),(kh,7),(nm,9)]
abbrev Zn:=[(ah2,5),(ai0,7),(119304192,7),(pm,9)]
abbrev Zo:=[(uu,8),(ww,8),(uw,6),(ll,6),(kh,6),(vg,6),(yr,5),(ym,5),(yp,6),(uv,7)]
abbrev Zp:=[(gn,10)]
abbrev Zq:=[(tg,9),(ad1,9),(ww,8),(rs,8),(kk,8),(ml,8),(oq,8),(13962052416,7),(wl,6),(ue,6)]
abbrev Zr:=[(ml,9)]
abbrev Zs:List (ℕ×ℕ):=[]
abbrev Zt:=[(ah3,5),(12888047628,5),(jo,7),(14180155405,8),(ag8,8)]
abbrev Zu:=[(32220243840,10)]
abbrev Zv:=[(su,8),(rn,8),(rs,8),(ml,8),(pc,6),(uc,6),(St,5)]
abbrev Zw:=[(oz,9),(su,8),(rs,8),(ml,8),(pc,6),(ue,6),(ai2,5),(ab2,5),(kf,5),(St,5)]
abbrev Zx:=[(xc,8),(ij,11),(jj,11),(tf,11),(te,11),(rt,8),(kk,8),(kg,10),(it,10),(gp,10),(iu,11)]
abbrev Zy:=[(wc,8),(sv,8),(ji,7),(ve,5)]
abbrev Zz:=[(ni,10)]
abbrev aA:=[(45801974400,9)]
abbrev aB:=[(56922430784,10)]
abbrev aC:=[(jt,8)]
abbrev aD:=[(sv,9)]
abbrev aE:=[(se,6),(mo,6),(lv,7),(sv,8),(pg,5),(wu,5),(jn,5),(10385856,8),(me,9)]
abbrev aG:=[(gf,11),(iv,11),(ij,11),(si,9),(jm,10),(nl,8),(uq,8),(kl,8),(it,10),(gr,10)]
abbrev aH:=[(oq,9),(kk,9),(ic,10),(mz,10),(kt,10),(re,7),(jw,7),(lq,7),(6555200,5),(vz,5)]
abbrev aI:=[(jj,12)]
abbrev aJ:List (ℕ×ℕ):=[]
abbrev aK:=[(ki,9)]
abbrev aL:=[(ll,8)]
abbrev aM:=[(637692326,9)]
abbrev aO:=[(mr,7),(vh,7),(kp,6),(ot,6),(ll,6),(24966,5)]
abbrev aP:=[(iq,10)]
abbrev aQ:=[(mn,9)]
abbrev aR:=[(sj,10)]
abbrev aS:=[(sj,10)]
abbrev aT:=[(kg,10),(gn,10)]
abbrev aU:=[(si,9),(nm,9)]
abbrev aV:=[(yk,9)]
abbrev aW:=[(gn,10)]
abbrev Nc:=dc
abbrev Nd:=[(it,10),(zb,11)]
abbrev Nf:=[(ko,10),(kr,7),(re,7),(ya,8),(sf,8),(af9,7)]
abbrev Ng:=[(kt,10),(af5,11)]
abbrev Nh:=[(gw,10),(gk,10)]
abbrev Ni:=[(mg,8),(lp,7),(xj,5)]
abbrev Nj:=[(lv,8),(52626395185,7),(zx,7),(oe,7),(zu,9),(mx,10)]
abbrev Nk:=[(gk,10),(zr,11)]
abbrev Nl:=[(gr,10)]
abbrev Nm:=[(kt,10)]
abbrev Nn:=[(gy,12)]
abbrev No:=[(gk,9),(ji,6),(lj,7),(jh,7),(ro,7)]
abbrev Np:=[(ro,7),(jh,6),(gk,9),(oy,9),(sx,9)]
abbrev Nq:=db
abbrev Nr:=db
abbrev Ns:=[(jh,6),(gk,9),(ji,6),(jn,5),(lj,7),(ro,7)]
abbrev Nt:=[(766958445,11)]
abbrev Nu:=dc
abbrev Nv:=db
abbrev Nw:=[(sd,5),(ag9,5),(jk,7),(gr,9),(it,9),(gk,9)]
abbrev Nx:=[(jw,6),(pc,6),(jk,6),(kh,7)]
abbrev Ny:=[(mv,9),(gw,9)]
abbrev Nz:=dc
abbrev Oa:=[(lc,8),(738380544,6),(vk,6)]
abbrev Ob:=[(494260253,9),(ab1,9),(ab9,8),(vw,8),(nt,8),(yl,8)]
abbrev Oc:=[(vv,11)]
abbrev Od:=dc
abbrev Oe:=[(af8,9),(gw,9)]
abbrev Of:=[(jw,7)]
abbrev Og:=[(lj,7)]
abbrev Oh:=[(ow,10)]
abbrev Oi:=[(kh,6),(ju,6),(th,7),(pc,6),(sw,8),(oy,8)]
abbrev Oj:=[(gu,11),(re,6),(gk,9),(th,7),(it,9),(gr,9),(tg,9),(kr,6),(so,6)]
abbrev Ok:=[(mw,10),(ia,10),(ie,10),(ja,11),(gi,13),(wo,9),(11998593035,9),(pa,10)]
abbrev Ol:=[(pm,9),(kr,7),(ai0,7),(kk,9),(ol,9),(ml,9),(oa,10),(ic,10),(gw,10)]
abbrev Om:=[(ia,10),(nq,11),(ij,11),(vr,11),(436315776,7),(uo,10),(ks,10),(gr,10),(L3,11),(kd,11),(lc,8),(mz,9)]
abbrev On:=[(ji,6)]
abbrev Oo:=[(ww,8),(3461965,7),(xm,6),(rf,6),(3727374,6)]
abbrev Op:=[(pk,9)]
abbrev Oq:=[(25081939415,10)]
abbrev Os:=[(25087967255,10)]
abbrev Ot:=[(we,7),(tq,6),(ah3,5),(wd,8),(ab9,8),(rb,5),(ut,5),(pk,8),(323749075,8)]
abbrev Ou:=[(ra,9),(ah9,9),(yk,9),(ks,10),(vw,8),(ad4,8),(lw,10),(gr,10),(25088061463,11),(29451202587,11),(vv,11),(js,11),(54774414579,11)]
abbrev Ov:=[(vw,8),(uy,9)]
abbrev Ow:=[(iu,10)]
abbrev Ox:=[(kd,11)]
abbrev Oy:=[(ml,9)]
abbrev Oz:=[(15445690,8),(191406,7),(12247086,7),(ii,6),(mo,6),(pc,6),(wt,6)]
abbrev Pa:=[(sh,7),(kj,9),(rk,7),(zz,7),(ti,7)]
abbrev Pb:=[(wv,5),(ko,9),(oc,9),(xz,9),(nh,9),(ts,5),(zg,10),(gb,12)]
abbrev Pc:=[(jj,11),(ks,10)]
abbrev Pd:=[(sj,10),(wk,9)]
abbrev Pe:=dd
abbrev Pf:=dh
abbrev Pg:=de
abbrev Ph:=dd
abbrev Pi:=dg
abbrev Pj:=[(rq,7),(ou,6),(im,9),(rd,5),(uk,9),(kj,9),(ks,9),(3185,5),(yo,6)]
abbrev Pk:=[(jy,11),(gb,12)]
abbrev Pl:=dh
abbrev Pm:=[(ik,12)]
abbrev Pn:=[(oq,9)]
abbrev Po:=[(gp,10)]
abbrev Pp:=[(wo,9)]
abbrev Pq:=[(nn,7),(ks,9),(oi,9),(gp,9),(kj,9),(uk,9),(sw,8),(im,9),(ag4,9),(79059,6),(tq,6),(ii,6),(ln,6),(xc,8),(oe,7),(oc,9),(jw,6),(wq,9),(nh,9)]
abbrev Pr:=dh
abbrev Ps:=[(ic,10),(pb,10)]
abbrev Pt:=[(xc,8),(ob,8),(ah9,9),(uk,9),(yj,9),(tg,9),(wq,9),(oi,9),(ni,9),(oc,9),(jm,9),(gp,9),(ix,11),(gr,9),(gu,11),(ja,11),(ij,11),(te,11),(gf,11),(gj,13),(gi,13),(kh,6),(ou,6),(jk,6),(wt,6),(xm,6),(kr,6),(ga,11),(gk,9),(nq,11)]
lemma c8:(((((((((((V (Z 0x8120769950d5d154f4ce59048c81f) jt jt eb ei)&&(V (Z 0x79f48d0013136191877a030e00249461a1887a349100531761d18b7a130f00349561b18959048c) ac1 jt ei eb))&&((V (Z 0x5f12040e88259471a2881638a140f10359571b28912201e) my xk dm dm)&&(V (Z 0x88d59371941f10128784f81151769d3a308520b78c) kq my dj dm)))&&((V (Z xr) kq kq dm dj)&&(V (Z 0x5508623ca6dc2440d60cf5494ce7e034865a1c205404d4c75d15cb5c548c486480) jc jx dk dj)))&&((V (Z 0x71b40f2898a1103595) jb jc dj dk)&&(V (Z 0x8ca7847d681c8505c748151954d18521d2516026ce0cc) jb jb dl dj)))&&(((((V (Z 0x81f0812073933544574163123d5699) jx jb dl dl)&&(V (Z 0x38109969f50d81320750239a52050e40511d72359189728b58341b12188f71528988459c42259030031831e48c) wu xk dt dm))&&((V (Z 0x3d454e8602486da0c231348d79f1876190014165523cc85e2466d80c0457) ah8 wu dk dt)&&(V (Z 0x70976168361564f69810615e08009204c2e22042161d08058177d15024ce4c1) ae9 ah8 du dk)))&&((V (Z 0x5811901d15a09c0db34c40d41140e1000810851024c658748b5c850a5495925135175947de89f8a38a0) ut ae9 dr du)&&(V (Z 0x7011025858844032807535948d64552d271a7dc35b1d88a03a121e40e24c288) ns ut dj dr)))&&((V (Z 0x61d7a331118b49700569981f38d20751308169b82138f209515083) ph ns dj dj)&&(V (Z 0x59c51a55b34c1c64d87de6520405dd) pg ph dj dj))))&&(((((V (Z 0x5ca48455c4d05224473013d939f18525d22378285a0d8) ml mn dv dj)&&(V (Z 0x4940027a061a30e188) kk ml dv dv))&&((V (Z 0x2e32611df19e2202a22c52431c1180202284) oq kk dv dv)&&(V (Z 0x5d675c4502ca8e2144) ol oq dv dv)))&&((V (Z 0x5025c55444c05834813944573d635241531324a1c63d034c6dc6588627de) rc ol dn dv)&&(V (Z 0x39039169c69d5045434c15855c24805e25614df5235a049e20a20b) sv rc dn dn)))&&((V (Z 0x78c88d84f7d080e8d15936067076c964a68874b7987d985b89c81a8dd101) kl sv dl dn)&&(ei.all (fun a=>dm.contains a)))))&&(((((ei.all (fun a=>dl.contains a))&&(V (Z 0x79f88d8017938598c732040e4028943da4480231114053170dd40b1a128f10301525b4094a259048479601c30a61e00c192) nh rx er ei))&&((V (Z 0x7c18028c58448837805566dc3d024a) uf ut dl dr)&&(V (Z 0x54e3c285a0d42486e05d15c58dd4d03447dc0561ca6620cf54304d4c148c480798) jc jk a5 a5)))&&((V (Z 0x4945935958c57828818007c384476362071f69e6616e261a30e40d40f188287289) ur jc a5 a5)&&(V (Z 0x1c12822452c418320059455755649535941a3dd45c31b3981df2e01a326222129e44e3113d030f24824b18a189) 10119552 ur a5 a5)))&&((V (Z 0x940531570120d5116) vh 10119552 a5 a5)&&(V (Z xu) ou vh a5 a5))))&&((((((((V (Z 0x10310228928871b71a40f40e8a18a0595594) ul ou a5 a5)&&(V (Z 0x8848968907c17d37cd8c58d78d180281480e78079278c84385584f) ln ul a5 a5))&&((V (Z 0x6dc8623d024a5560c46d885e3cc2465520c0) mi ln a5 a5)&&(V (Z 0x59c5905dd5d149979f60d18731300131848c55b54f51a50e) jh ln a5 a5)))&&((V (Z 0x8620c424a5566dc3d0) lq jh a5 a5)&&(dw.all (fun a=>dl.contains a))))&&((V (Z 0x55f2606de3e20e31d465235605768638a08b31c01d111) 11814043648 uf dk dl)&&(V (Z 0xc455c6d68623d024a0404d86527de34c1c651a5dd) ud ph dk dj)))&&(((((V (Z 0x64d8606ce0c25543da24875171060c) ot kp dm dm)&&(V (Z 0x49918700d60131379f3184805dd1515c559c11058455b0cf54351a08e502) sp ot dp dm))&&((V (Z 0x22351d68b09181738525e5586c60cc8523c01e14db64904f7d53436a281c50a3902160844e01da7c804e65434265f4c7) pr sp dk dp)&&(V (Z 0x24f29065a1ce3487e00424d42d118c) lk pr dk dk)))&&((V (Z 0x88940710870b58680338168550084f89084d80e6d154c8e17226df6a07635de7594d85d55d3) jl md dj ds)&&(V (Z 0x55052258a4dc5c449624f2214891db2c319548e4a018835a44231418d49f3074998c17933111a378b49d48561778c606480) kf jl dv dj)))&&((V (Z 0x8157928968548d77d320969b38f083) kf kf dl dv)&&(V (Z 0x6536d5694612716757) od kf dl dl))))&&(((((dw.all (fun a=>dk.contains a))&&(V (Z 0x18755b49951a5dd4d859c30d79f001) s2 vn dw dw))&&((V (Z pw) vo rn dw dw)&&(V (Z 0x8620c424a5566dc3d0) sc kl dl dl)))&&((V (Z og) ox sy dx dw)&&(V (Z 0x8428847837c08018c56da61b6583d441631535239345778e8907cf80c84d8d12481891c6) ac0 ut dl dr)))&&((V (Z 0x1c12027a331118549761d00b7a130f00349561b1897a231018449661c00a) xm vh a5 a5)&&(V (Z 0x2801c12021832442c55864c750848954a5cb40c40f71871b89e8a1) se xm a5 a5))))&&(((((V (Z 0x89440e5a028871a1027d37928558d7) mo se a5 a5)&&(V (Z 0x8a171b28940f595103) km od dl dl))&&((eb.all (fun a=>dl.contains a))&&(V (Z 0x8a189e59559228928671b71840f40c103100) jn kf dl dl)))&&((V (Z 0x6424c53447c31c07544568d52d239c81b21835f3a046342242129e3d024c24a) xe rb dm dr)&&(V (Z 0x89f28d5814131197077a018e48231401a6088a371140529759d10b7a160f30319549b00911028471629c00c180612198) wv xe dj dm)))&&((V (Z 0x419648a3107a261c0c02525463cc85e6d82551d32142d7) ai4 wv dp dj)&&(V (Z 0x3063473883c944b40a) tn ai4 dp dp)))))&&((((((((V (Z 0x54c2460c06d885e3d24cd5905d150e) tn tn dk dp)&&(V (Z 0x71588f28358942111b69280c20050639e09811670a09338d50168781f21921781168508b3a351d) km tn dj dk))&&((V (Z 0x59c51a55b4984d95dd) jn km dj dj)&&(V (Z 0x20a08481669c3905227d38d7792855) jn jn dt dj)))&&((eb.all (fun a=>dt.contains a))&&(V (Z 0x41c45d3593183db39a) ii ln a5 a5)))&&((V (Z 0x1748b30579119d62311358740188d29971f09408838280e81a31500978360f49b1a141610a884710792306600) ji kp dj dm)&&(V (Z 0x19024a21c2621d62c430e3c831a1a035444278f84919b7d58c360c65274064d7c75c17518cb) 453097152 lv ds dj)))&&(((((V (Z 0x84988a7c780878b8c68438847c18028c57803117a361d497) nn 453097152 dl ds)&&(ed.all (fun a=>dl.contains a)))&&((V (Z 0x1c11d31d98e044e2c21545da7487a331118501749d60b7a130f48361519b0097a231000449661c18a180192198) 145600 xk dm dm)&&(V (Z 0x29058424f54320e5022cd8df4477595c115318c480) rr tc dq dm)))&&((V (Z 0x15b2da8d945c5d80211a079f3225e349e2420013c454024f20e18d2102d150c5491c848718a5cb4c64d4496) yg vq a5 a5)&&(V (Z 0x10310228928835945d41b3da39c31838f40e8a18a0595594) xj yg a5 a5)))&&((V (Z 0x8009e04614c1180d26846a264a7506d68030a17c98cf69b0953853a334b39720121f213502) yh xj a5 a5)&&(V (Z 0x85f3cd6c15530d9247682745704600) os yh a5 a5))))&&(((((V (Z 0x71b88f4092a110359561c79030a1a200449680e8088d18cb61930d18779f00149378c786) mf ma dq dq)&&(V (Z 0x7d188b79d8578054073193d33817066d26802562043ce2488606da5545420d5) ro mf dl dq))&&((V (Z 0x86285e0c40c024a2465565526dc6d83d03cc) jc jb dl dl)&&(V (Z 0x79f8a16137156946526d675718728930d40f001103) lj jc dl dl)))&&((V (Z 0x1c624a0400c47de86234c3d05dd51a4d849955c59b) L7 sx dl dl)&&(V (Z 0x7101226cf0e168e0a064d05f75116360c01e) af7 rk dj dj)))&&((V (Z 0x49978718d30161301f00678c59d88b29140571712355c84a2503c46d60e255b3c90cf84351a80880e802) ab3 af7 dk dj)&&(V (Z 0x8db81578388f7c969760571164b39630434a69851250081e38c4c6094048053) rg ab3 dl dk))))&&(((((V (Z 0x75115764d05360c01271011668e0946cf0d5) rq rr dq dq)&&(V (Z 0x65b64f7097616836151dc1d02e220419605a04e1600147dd7d1797359313318) vj rq dl dq))&&((V (Z 0x81f88d8018d38597873a040e8824543da3088a31114054170dd00b12158f88341541b4895a271060a31e60c600612) jl xe dl dm)&&(V (Z 0x55b59c51a5dd49930d18779f001613) ju jc dk dk)))&&((V (Z 0x71b5951038a140f28971d5971058a341128b) lj ju dj dk)&&(V (Z 0x41f88d58111371928732078e48201461a1888a341110559771d28b7a130f00349561b18942258431e480) ts xk dj dm)))&&((V (Z 0x61d7a331118b497005) tr ns dj dj)&&(V (Z 0x1904a260a31c00479620f52168939b08381568e6881cd4df6472d15e374b60c606) kk kl dp dj)))))&&((((((((V (Z 0x30041e3c638c45835240484a8108dc7d638382138908f15b05508582338b21139d1d734134750d51920268e) ry kk dn dp)&&(V (Z 0x7d084f88d8d180e78c05c0db11915d09a0181ca4d6) mn ry dl dn))&&((V (Z 0x7c18028c5884843780) pl ut dl dr)&&(V (Z 0x65b64f7097616036951dc1d02e218421605a60e1881600020147dd7d1785797359301613480) zy rq dl dq)))&&((V (Z pw) 49085156160 L7 dl dl)&&(V (Z 0x6536947577166126d5) zf rg dl dl)))&&((V (Z 0x3e146342231e3a035f) kh ju dk dk)&&(V (Z 0x479618a6104a231c0437d51c964f4e135b08181320768d51f39981468e8d7751) jw lj dp dj)))&&(((((V (Z 0x6006de74670c6586927043e244a35c3966c38c97db8156457e364b35105d097647213682688) jk jw du dp)&&(en.all (fun a=>dk.contains a)))&&((en.all (fun a=>du.contains a))&&(V (Z 0x7576946136526d571600179f30d187) ju jc dw dw)))&&((V (Z 0x3e131e4223a046335f) kh ju ef dw)&&(V (Z 0x3cd6d385955f0c124739069681c52208420a30f61579b4a100318931149761d7a300518b81481a612798) ad2 vy dk dm)))&&((V (Z 0x59c51a55b4984d95dd) pc jk a5 a5)&&(V (Z 0xc46dc5563e285024a31e3a035f463) yn ph dk dj))))&&(((((V (Z 0x79f48d18101361930786054e2420d46da3c87a301130519761d48b0cf2557a219048431661c00a) wz vh a5 a5)&&(V (Z 0x2cd5d31414478df75918c24f29020e) kr wz a5 a5))&&((V (Z 0x10559728b41171d8a3) re kr a5 a5)&&(V (Z 0x84978688a8cb8087c7) jw re a5 a5)))&&((dk.all (fun a=>a==ft||ef.contains a))&&([ft,fh,fl].all (fun r=>(ft::[fh,fl]).contains r))))&&((dk.all (fun a=>a==fl||dw.contains a))&&([fh,fl].all (fun r=>(fl::[fh]).contains r)))))&&(((((dk.all (fun a=>a==fh||en.contains a))&&([fh].all (fun r=>(fh::[]).contains r)))&&((V (Z 0x3e234a31c4443967c979b8c38154c849a5c21992c101d) gw gw dl dk)&&(V (Z pw) ju jc dl dl)))&&((V (Z 0x1db21a2d925c29d1983613a045f3e242331e2c32022811c424518044f40d2892872ca4d55d35d6) kp jo a5 a5)&&(V (Z 0x8804749700b18531161d7a30c910a) yu kp a5 a5)))&&((V (Z 0x5935957456827016006436c44633a041f31e3613e26d971b3cd40f287289) 369188886 jo a5 a5)&&(V (Z 0x15801905d11a09c0db5cc48d4d158e51054f2c01811c52822042432884d25d38de8df8a0) so yu a5 a5)))))=AC:=by decide +kernel
abbrev q8V:=N (G (E (I c8)))
abbrev q8Z:=E c8
abbrev qa:=F c8
abbrev qj:=G c8
abbrev qk:=O (G (I q8Z))
abbrev qn:=I c8
abbrev q16:=O (E (F q8Z))
abbrev q1e:=G (F qa)
abbrev q1i:=N (I (G q8Z))
abbrev q29:=E q8Z
abbrev q2h:=I qa
abbrev q2o:=I qj
abbrev q2p:=F qj
abbrev q2q:=G q8Z
abbrev q2r:=I q8Z
abbrev q2s:=F q8Z
abbrev q2t:=G qn
abbrev q2u:=E qa
abbrev q2I:=G qj
abbrev q2J:=E qj
abbrev q2N:=I qn
abbrev q2O:=F qn
abbrev q2Q:=G qa
abbrev q3K:=E qn
abbrev q3T:=N q1e
abbrev q4d:=F qa
lemma b5:(((((((((((V (Z 0x34005e1c64cc7d86523c40e224a55085c6d64c33611c964f05b7d57c56631cb0514dd3573823a050e51a) sh oe a5 a5)&&(V (Z 0x1cc28d20f19024e2d12921932551d62142d72097d889981b79c85a8dd89e89f040101083) lv sh a5 a5))&&((V (Z 0x4d050a55c4a25c41ce25a1a02c234f1c935b3214d54437cc7d88c064d741751) tm lv a5 a5)&&(V (Z mu) 391999488 tm a5 a5)))&&((V (Z 0x1500e208a05c0162cf2612091db08319574e1e068865a04261444d2df7474591413138d174b79778c19e606) nl lc a5 a5)&&(V (Z 0x35935f0c23da6e084e55424845d46385b3e141c42231831e) 191406 nl a5 a5)))&&((V (Z 0x19400848260e31a7a01d304764d29710b58571141d8a311258628040c71889e29510958340f71b8a111610a710) uq 191406 a5 a5)&&(V (Z 0xc20033da41c31b39835945d55449530e30f8607a1248189) wt ur a5 a5)))&&(((((V (Z 0x8546ce5600c83da2427d364d0478d67505e214a45c2c45d244c8de2c67581408d775114b) kj yj a5 a5)&&(V (Z 0x59f50d4c15d349954712008e5c215401a0c84235d131d3cb2a10cf54319b11058479c00c480) tg kj a5 a5))&&((ed.all (fun a=>dq.contains a))&&(V (Z 0x19f48d78131301960762030e18249479a00802349160531719d78b7a130f00349561b1892a259028429c19e48c180198) ad5 jt es eb)))&&((V (Z 0x34a44840638b3c93077c48c288080584378179080e7cc8d184f88d66276071e6a36e161f6167546526976d5713) um jt eg eb)&&(V (Z 0x1918730d60149379f15d11c0db09a) um um ec eg)))&&((V (Z 0x41c35945d39a3183db) xl um ec ec)&&(V (Z 0x18c4802d05c415675c44a8e21d14c505765d34b7e324f5431cd4c120e502) ad5 xl fc ec))))&&(((((V (Z 0x31160b4a379d19700538d68751f8192130817864983d06ca56285c2560c43ce84826055a6d40c2) ii kh eh ef)&&(V (Z 0x7d036264a1dc0444d684f6c98ce4607482da1425d478c606) ii jx dm dj))&&((V (Z 0x3117a300561d49718b) rz my dm dm)&&(V (Z 0x5845435024c15c5480) rr tc dm dm)))&&((dm.all (fun a=>a==fl||ei.contains a))&&([4032,ft,fr,fl].all (fun r=>(fl::[4032,ft,fr]).contains r))))&&((dm.all (fun a=>a==ft||eh.contains a))&&([4032,ft,fr].all (fun r=>(ft::[4032,fr]).contains r)))))&&(((((dm.all (fun a=>a==fr||fc.contains a))&&([4032,fr].all (fun r=>(fr::[4032]).contains r)))&&((dm.all (fun a=>a==4032||es.contains a))&&([4032].all (fun r=>(4032::[]).contains r))))&&((V (Z 0x59054f50e48d79f1876190013135d1) ic ic dp dm)&&(V (Z 0x71068e6cf60c64d751) rj ic dp dp)))&&((er.all (fun a=>dp.contains a))&&(V (Z 0x44e8e02c875a1425d4) my kq dj dj))))&&((((((((V (Z 0x7167100406521c64cc7de3580433551c964f7e14db69468e757751) nz ji dj dj)&&(V (Z ui) ru nz dl dj))&&((V (Z og) rj pa dx dw)&&(V (Z 0x2df20d1c12532991874602023d441a3082c585789d78b7a130f18319511b0097a231000419619c48a480198) ve xk ds dm)))&&((ek.all (fun a=>ds.contains a))&&(V (Z 0x48d31f1810196137875503e22440dc6d684a6114a378519d01730b00c61e19250f3a120309b69580908e6a0214) kt nv dx ek)))&&((dx.all (fun a=>dl.contains a))&&(dx.all (fun a=>dj.contains a))))&&(((((V (Z 0xe13c301e30075c2ca1624445d68d04634450a038205f341) aa1 ah8 dk dk)&&(V (Z 0x31835945d39a41c3db4804c15c5502584543) 798912 ae9 dn du))&&((V (Z 0x7066526cc68075e1d62502042e27d785180554d501383) vk ku ds dj)&&(V (Z 0x28b28628724a1051001010c44233a045e31f3e23613d140c3cd3d071d7187196dc597592593556) ag3 vk ds ds)))&&((V (Z 0xcb3c86c654784a4427405c18c442071e59f68c50d5dd51a6584d959c55b4d2) rs lc dk ds)&&(V (Z 0x44e8e02c875a1425d4) su rs dk dk)))&&((V (Z 0x70940728858b88610a3d971a55d8580dc4535948d215640e7cc0508a0022102) rc wc dj ds)&&(V (Z 0x4cc3400526581c67de5503c40d66dc24a8625d15c50cf54304d4c150e502) ol rc dk dj))))&&(((((V (Z 0x41159710528b8a371d) oq ol dk dk)&&(V (Z xt) kk ol dk dk))&&((V (Z 0x61c2d71d32141962552920047a2310) wy ur a5 a5)&&(V (Z 0x7106cf68e64d75160c) jg lp dj dj)))&&((V (Z 0x47d38148d779685589261c31018a) tq ur a5 a5)&&(V (Z sr) mz nr dk dj)))&&((V (Z 0x7c77868cb84988a808) wl wz a5 a5)&&(dl.all (fun a=>a==fm||ei.contains a)))))&&((((([ff,fm,fi,fj,fg].all (fun r=>(fm::[ff,fi,fj,fg]).contains r))&&(dl.all (fun a=>a==fi||dw.contains a)))&&(([ff,fi,fj,fg].all (fun r=>(fi::[ff,fj,fg]).contains r))&&(dl.all (fun a=>a==fg||ed.contains a))))&&(([ff,fj,fg].all (fun r=>(fg::[ff,fj]).contains r))&&(dl.all (fun a=>a==fj||dx.contains a))))&&(([ff,fj].all (fun r=>(fj::[ff]).contains r))&&(dl.all (fun a=>a==ff||er.contains a))))))&&(((((((([ff].all (fun r=>(ff::[]).contains r))&&(V (Z 0x4063c045839e35210915b0a105540d2871012d921f29345070a14475c6a22d639168b0858dd823217688520) 45067 tn dn dp))&&((V (Z 0x39f4414133d93070a044e1421140da0081234115c559755d48b5a140f10389559b78912271660a01e480612) rf kp dn dm)&&(V (Z 0x3a036131e3e242345f44f3500880490060ca10b1474d54d64d76826436006c470574171b75c65d) vg ju dn dl)))&&((V (Z 0x3cd5536066c764970a68874b85f0c1) kh vg dn dn)&&(V (Z 0x6523404d81c604c7de6943826d53c3757445716404) md ai4 dm dp)))&&((V (Z 0x8a341110559771d28b) lx ki dm dm)&&(V (Z 0x2941ce1a025a2c241331f3d94414a255c5c48588c0743) nm lx dn dm)))&&(((((V (Z 0xc910a04708814b006) si nm dn dn)&&(V (Z 0x8914a0470c800b10600400568f75064d6ce61170c5215e24df5604a359e61c61d496497) ie kg du dn))&&((el.all (fun a=>du.contains a))&&(V (Z 0x6581c64d204c3407de6dc24a5560d03c486269d20b517091385823) ue ku dk dj)))&&((V (Z pv) ms km dk dj)&&(V (Z 0x84f89080e8d17cd78c) od ms dk dk)))&&((V (Z 0x24f29065a1ce3487e00424d465d3511cb7e30454d71cd18c) md ms dk dk)&&(V (Z 0x41c5a245d5e33594df31849e39b52168f209815083) nm kn dt dk))))&&(((((V (Z 0x10a04714b0880060c9) si nm dt dt)&&(V (Z 0x45f3814133d93071601140da00889785d78b71560948a) ra si dr dt))&&((V (Z 0x1c12022c5284180243) lx ra ds dr)&&(em.all (fun a=>ds.contains a))))&&((V (Z 0x418a61c3107a2496) yk ra dr dr)&&(ev.all (fun a=>dr.contains a))))&&((V (Z 0x3103e234a39c30445678f7c981b7838d560e64860275448d8df4c77594415d31915cb48500c) uu ny en eb)&&(V (Z 0x7594472cd1415d38df3066dc3ca2500c4556862388) rf so a5 a5))))&&(((((V (Z 0x70470a72268051208638c21e8186434d504934f1e17db7c164780268874574b763) uw rf a5 a5)&&(V (Z 0xc1807980501c44d67dc34a6620d124555785d3cb6e31cf3434d565b0497e104d1c108e20281a) yp jh a5 a5))&&((V (Z 0x8020638c51269881e) 3727374 rf a5 a5)&&(V (Z 0x51238c81e080206698) uc wl a5 a5)))&&((V (Z 0x4d44453423813003c34047e065a1c8) pr jo a5 a5)&&(V (Z 0x6df3cd8415530d924762030e78249401a18802331160549779d18b0e16c37a231000449661c18a61e600) xc ob a5 a5)))&&(([63,fh].all (fun r=>(fh::[63]).contains r))&&(dk.all (fun a=>a==63||ev.contains a))))))&&(((((((([63].all (fun r=>(63::[]).contains r))&&(V (Z 0x5e345d14b59e41810670c89228052139b08968f8152034df359047) ie kg dt dk))&&((V (Z 0x51154b5a34dd48568d6c771f60108c0c611e81084a3c8) ie ie dn dt)&&(fa.all (fun a=>dn.contains a))))&&((V (Z 0x4e4c265a3541c87e01515c50d05446dc3d624a86254f5434cd4c100c480) jx jc dx dw)&&(dj.all (fun a=>a==fl||dx.contains a))))&&(([4032,ft,fh,fl].all (fun r=>(fl::[4032,ft,fh]).contains r))&&(dj.all (fun a=>a==ft||fa.contains a))))&&((((([4032,ft,fh].all (fun r=>(ft::[4032,fh]).contains r))&&(dj.all (fun a=>a==4032||em.contains a)))&&(([4032,fh].all (fun r=>(4032::[fh]).contains r))&&(dj.all (fun a=>a==fh||el.contains a))))&&((V (Z ui) ie ie dl dj)&&(V (Z 0xc455624a3d06dc862) sp so a5 a5)))&&((V (Z 0x62331d48b01179718571e41858610c8922806a139b50908f81520312229c5903a009a38809465f3594c704d053) ji sp a5 a5)&&(V (Z 0x48d31300118779f6195d150f39508320982169b39051608420a82269c50e) vg wz a5 a5))))&&(((((V (Z sq) s5 sh a5 a5)&&(V (Z 0x8169981f20d39350750e2142d12d710371b8a128f41558959029618c192) ny ob a5 a5))&&((V (Z 0x3103623ca39c30445660f6616c969b38375518e1e06886022d448d4df7472d94415d37915e348500c) ad1 jz a5 a5)&&(V (Z 0x41b34f38946134331565068a76264461675a7ce8088e044279461d4d178b5e33054976191cd48779f78119378c480) ab2 os a5 a5)))&&((V (Z 0x2a22612201df2e319e) 6923904 ab2 a5 a5)&&(V (Z 0x5d65d445044e2ca2c88e28e014414275c75a) 11184768 6923904 a5 a5)))&&(([ff,fm,fk,fi,fj,fg].all (fun r=>(fg::[ff,fm,fk,fi,fj]).contains r))&&(dl.all (fun a=>a==fk||eb.contains a)))))&&((((([ff,fm,fk,fi,fj].all (fun r=>(fk::[ff,fm,fi,fj]).contains r))&&([ff,fm,fi,fj].all (fun r=>(fj::[ff,fm,fi]).contains r)))&&(([ff,fm,fi].all (fun r=>(fi::[ff,fm]).contains r))&&([ff,fm].all (fun r=>(fm::[ff]).contains r))))&&((h9 gz 13 14 ed)&&(V (Z 0x35931845d41c3db39a) xl um dy eg)))&&((V (Z 0x5845435024c15c5480) wn xl dy dy)&&(V (Z 0x120530d51160941570180590db11c09a15d01e05f0e11220a0163) xm vg dn dn)))))=AC:=by decide +kernel
abbrev q8U:=N (F (G (E b5)))
abbrev q8W:=F b5
abbrev zR:=I b5
abbrev zW:=E b5
abbrev zZ:=G b5
abbrev qr:=G q8W
abbrev qz:=E q8W
abbrev q13:=O (G (G zR))
abbrev q14:=O (E (E zZ))
abbrev q1n:=F zW
abbrev q1y:=N (E (F zZ))
abbrev q1z:=N (E (I zR))
abbrev q1F:=F q8W
abbrev q1P:=F (F zR)
abbrev q1Q:=O (G qr)
abbrev q1X:=G zW
abbrev q20:=I q8W
abbrev q2c:=N (G qz)
abbrev q2i:=E zR
abbrev q2v:=F zZ
abbrev q2w:=I zW
abbrev q2x:=O (F q1X)
abbrev q2R:=G zZ
abbrev q2S:=I zZ
abbrev q2U:=E zW
abbrev q2X:=N (E qz)
abbrev q2Y:=N (E qr)
abbrev q2Z:=N (I qr)
abbrev q3L:=E zZ
abbrev q3M:=G zR
abbrev q3N:=I zR
abbrev q3U:=N (F q1n)
abbrev q3V:=N (I q1n)
abbrev q3W:=O (I q1X)
abbrev q3X:=N (E q1n)
abbrev q3Y:=O (E q2i)
abbrev q3Z:=N (E q1F)
abbrev q4e:=F zR
lemma b3:(((((((((((V (Z 0x1001021035864c748850954a5cb40c40e40f55259471871a71b89e8a08a1) 5058579 xm dn dn)&&(V (Z 0x3d339945f30140725621c2e218451b5e148331149709d16300518b0a060201e) yo ii dn dm))&&((dy.all (fun a=>dn.contains a))&&(V (Z 0x60c68e6d064d75170f24a61e6a072265f7636e15560c46dc) oi oc eg dy)))&&((h9 oi 10 14 eg)&&(V (Z 0x46341e3e13623a031f5dd59855b4dc51a49944b3463c930a38840715110c0cf05008e00d4d24d6100044) uz nn dn dl)))&&((V (Z 0x75c2e24508ca5d61441df19e261220) rd jl dq dj)&&(dy.all (fun a=>dq.contains a))))&&(((((V (Z 0x79f48d60131301918786054e6c23d40da2485d1745590704) ag1 gp ep dy)&&(h9 ag1 10 14 ep))&&((h9 oc 10 14 dy)&&(V (Z 0x1c11d32022142c52d7243255284296180192) yw xe dm dm)))&&((V (Z 0x5cb5e34c74df48649e58a5a2508520549561) va yw dm dm)&&(V (Z 0x2001c11822432842c538c51269881e) 3728256 rf a5 a5)))&&((V (Z 0x4a6444d61dc7d036264764114b7458d108868280e00660078c0c96c384f) se jb dm dj)&&(V (Z 0x41b70f1095a188329531c61000a4a278419631a60e48802018279461d31118b7a30054973590474df4c131800649e480) sf lv dp dj))))&&(((((V (Z 0x59510371b28940f8a1) ya sf dp dp)&&(V (Z 0x4d81c665204c3407de55c24a6d60d03c48626dd24b5573d10c586355b0cf51a08e) sh ya dm dp))&&((V (Z 0x7d084a81c7848d634f7e134939b3034551ce7e034835a1822d464d6017536117a330b19d00501718c606480) rl ag2 du dm)&&(V (Z 0x8e25d62ca75c450144) ki lx ds ds)))&&((V (Z 0x45f3013d93934072e218425c21678585d8170d8092695) ii ii dn dm)&&(V (Z 0x39f4414133d93078c289485a7881170dd00b71560948a) vu ob a5 a5)))&&((V (Z 0x1408e1600c805a10261304d75f6c77011960d02e224a6dc24400c5de54654024f46115114b) sf tm a5 a5)&&(V (Z 0x7a379d84b8918177c561e6c670c69264072189b3c940f39534340a2161c46a03884c265f347) vm sf a5 a5))))&&(((((V (Z 0x6d28562543d70d368680a38b08785b71889c81a41d11989e32301f40c14d100) ai1 kf dk dv)&&(V (Z 0x5db7551438e144f2c959c4d86520407de34c1c651a) sg ai1 dq dk))&&((V (Z xu) ot kp a5 a5)&&(V (Z 0x4c15025c548458354055649561c61b7a27a131030f18a189) ah2 rb dv dr)))&&((V (Z 0x3d439545341635231725a21b2d929c1d819d30d44c1872c68608df8de0c2141140) rd ah2 dn dv)&&(dn.all (fun a=>a==fg||dy.contains a))))&&(([4032,fh,fg].all (fun r=>(fg::[4032,fh]).contains r))&&(V (Z 0x8df88d8017938598c746040e4023143da8887637113c56176dd84b3e110f40301541b70962259030449601c78a31e600192) nn s5 a5 a5))))&&((((((((dq.all (fun a=>a==fl||ed.contains a))&&(fa.all (fun a=>dj.contains a)))&&(([ft].all (fun r=>(ft::[]).contains r))&&(V (Z wm) lk jo a5 a5)))&&((a5.all (fun a=>a==fm||dm.contains a))&&([4032,ft,fh,fl,fm,fk,fi,fj,fg].all (fun r=>(fm::[4032,ft,fh,fl,fk,fi,fj,fg]).contains r))))&&((a5.all (fun a=>a==fj||dj.contains a))&&([4032,ft,fh,fl,fk,fi,fj,fg].all (fun r=>(fj::[4032,ft,fh,fl,fk,fi,fg]).contains r))))&&(((((a5.all (fun a=>a==fi||dk.contains a))&&([4032,ft,fh,fl,fk,fi,fg].all (fun r=>(fi::[4032,ft,fh,fl,fk,fg]).contains r)))&&((a5.all (fun a=>a==fk||dt.contains a))&&([4032,ft,fh,fl,fk,fg].all (fun r=>(fk::[4032,ft,fh,fl,fg]).contains r))))&&((a5.all (fun a=>a==fl||dl.contains a))&&([4032,ft,fh,fl,fg].all (fun r=>(fl::[4032,ft,fh,fg]).contains r))))&&((a5.all (fun a=>a==fg||dq.contains a))&&([4032,ft,fh,fg].all (fun r=>(fg::[4032,ft,fh]).contains r)))))&&(((((a5.all (fun a=>a==ft||dn.contains a))&&(a5.all (fun a=>a==4032||ds.contains a)))&&((a5.all (fun a=>a==fh||du.contains a))&&(V (Z 0x46238a3dc30435638f2e120921b1831d576068860265444d8df7472d97818d331116360b19d005797606480) s6 rn dz dw)))&&((V (Z 0xd002210a05c0841563210c935b3834551a00881da2d444d49f1474d92c15d33117a300b49d18579761e006) wd mg dr dj)&&(V (Z 0x31161d2842431c11852022c07a3497) zv wd ds dr)))&&((dz.all (fun a=>dq.contains a))&&(dz.all (fun a=>ds.contains a)))))&&(((((V (Z 0x69020a39c5228160846ce2483da5608540c26cf56160c49e64d4df7515e3) uy mw dz dz)&&(V (Z pv) 170601 ku dk dj))&&((ef.all (fun a=>dn.contains a))&&(ef.all (fun a=>dk.contains a))))&&((V (Z 0x4a00810608b0c91477c47828808058438c18107ce8cc89184f78d7a28e08de7e34d64944d24d765c61a65865d) wn jt eu eb)&&(V (Z 0x603614de7e21e365f08e08f50c05021168d0c808954668a08b6c70140154d601761310204360064468570171b65d) 2929355 s2 eh dw)))&&((dn.all (fun a=>a==fm||eh.contains a))&&([ff,fm,fi,fg].all (fun r=>(fm::[ff,fi,fg]).contains r))))))&&((((((((dn.all (fun a=>a==ff||eu.contains a))&&([ff,fi,fg].all (fun r=>(ff::[fi,fg]).contains r)))&&(([fi,fg].all (fun r=>(fg::[fi]).contains r))&&(dn.all (fun a=>a==fi||ef.contains a))))&&(([fi].all (fun r=>(fi::[]).contains r))&&(V (Z 0x29024f20e2cd8df4477591415d318c) gp gp ds dn)))&&((V (Z 0x10a0c908804714b006) tp km dj dj)&&(V (Z 0x15600a0d006209c2d224c1de2181435d52c95cf4e151b1414532c75cd5df3991428d42c844e5e05da7578d1) 3185 wv dr dj)))&&(((((eo.all (fun a=>dj.contains a))&&(eo.all (fun a=>dr.contains a)))&&((el.all (fun a=>dj.contains a))&&(V (Z 0x4974cb50549159d56319320118d29925f01400e11a0e031518900348f41b4a1616610622792) 3185 va ds dm)))&&((em.all (fun a=>dj.contains a))&&(V (Z 0x65c7e235004a1d64c461d7a331100b1974856d985f3cd0c7253541486012088094) mf vo dx dw)))&&((V (Z 0x8a171b28940f595103) 57797512512 vo dx dw)&&([63,4032,fh,fl].all (fun r=>(fl::[63,4032,fh]).contains r)))))&&((((([63,4032,fh].all (fun r=>(4032::[63,fh]).contains r))&&(dj.all (fun a=>a==63||eo.contains a)))&&((V (Z 0x1d428e1a02da24258d49f5d954155611002224a15c0c45520cc0de2464583c00e18db151163) gr gk dr dj)&&(V (Z 0x4973117a31852431c12c020228461d) gr gr ds dr)))&&((V (Z 0x1570530940d5116012) lw ag1 ec ep)&&(h9 lw 10 14 ec)))&&((V (Z xv) te gf a5 a5)&&(V (Z 0x25454e6e03c885a0c219348d61f3077990013161907a248a61c0042d25cc75e4468d81403d524f2d72d1) wq ni a5 a5))))&&(((((V (Z 0x7de8a15dd4d859b55c51a4991c628915104c10f0d008e00d1570120d5116094053) oc wq a5 a5)&&(V (Z 0x60c64d68e6cf710751) xz oc a5 a5))&&((V (Z 0x6dc8623d024a5560c4) oi xz a5 a5)&&(V (Z 0x8df7a32c12021852841c024318718b7536946177166526d561961d44d311) zo tm a5 a5)))&&((V (Z 0xc20c46536d47576967156123593da45d39c41b31835f3a04634223e131e3ce3d024824a) 12247086 zo a5 a5)&&(V (Z xr) jl jl dm dj)))&&((V (Z 0x2cd4537595df8c114719031661c4a278400a20f39569b5218030891512d71632c500e19461a32048278848c79201e180) 9701696 jl dq dm)&&(V (Z 0x10310228928835945d41b3da39c3187cd8d188f84e81078c595594) ri oh a5 a5)))))&&((((((((V (Z 0x18800230e7a061a494) vl ri a5 a5)&&(V (Z 0x71b88f4092a110359529088a80e8088d18cb7cd7c778c786) zw os a5 a5))&&((V (Z 0x418a61c3107a2496) wr oh a5 a5)&&(V (Z 0xb10808614704a0c97858828008c17c484362372069e75f6626e165160e74c70d6906cf497594592593) 53435433009 vs a5 a5)))&&((V (Z 0x61c31018a7a200449661930d18779f001493) 755159085 ma dq dq)&&(V (Z 0x10a0c908804714b006) th lc a5 a5)))&&((V (Z 0x8848437c18c5802780) rh oh a5 a5)&&(V (Z 0x3d024a8626dc5560c4) vp mf dq dq)))&&(((((V (Z mb) 1039650877 ow dq dq)&&(V (Z 0x3813c24454043433005135543d935a45d41c39b31881f860207248) mr mr ec eg))&&((V (Z 0x44551320738108d69981f3c3404300) mr mr dy ec)&&(V (Z 0x10a04700b18549761d3117a30880c9) yr yh a5 a5)))&&((V (Z 0x1985530c12596c73cd85f21a2dd29c) ym yr a5 a5)&&(V (Z 0x5d244c2431c12022c01852847588de) mr uv a5 a5)))&&((dq.all (fun a=>a==fh||eg.contains a))&&([63,4032,ft,fh].all (fun r=>(fh::[63,4032,ft]).contains r)))))&&(((((dq.all (fun a=>a==63||ec.contains a))&&([63,4032,ft].all (fun r=>(63::[4032,ft]).contains r)))&&((dq.all (fun a=>a==4032||dz.contains a))&&([4032,ft].all (fun r=>(4032::[ft]).contains r))))&&((dq.all (fun a=>a==ft||dy.contains a))&&(ep.all (fun a=>dv.contains a))))&&((V (Z 0x75b2c98e15c315544f48075c2ca8e21445d645069d20b8235050973914c1) 3185 ai1 dq dk)&&(V (Z 0x3d024a8626dc5560c43ce2488606da5540c2) 2665 3185 dq dq))))&&(((((V (Z 0x6c171f74d6936073c275a42044e4543085455a35d148b24361b2a148f31518918461c1a231049600a19e48c) 15445690 mv a5 a5)&&(V (Z 0x70169975f68d6136c710211a16070e0140c888589d89179784b40371b8a110f31510958401c7a261049630a300192) rm s5 a5 a5))&&((V (Z 0x31b3da35939c45d4184a15604df5225e359e00300200440f30e5894884c754a5cb506515594496) uz rm a5 a5)&&(V (Z 0x5f12216301e0e10a0) yo ii a5 a5)))&&(([63,4032,ft,fr].all (fun r=>(ft::[63,4032,fr]).contains r))&&(V (Z 0x1602e15de8e246375f08e20f50c15009168d0c85462ca0cb6c70145d601761310270171a75c) 10918505 s2 dz dw)))&&(([63,4032,fr].all (fun r=>(4032::[63,fr]).contains r))&&([63,fr].all (fun r=>(63::[fr]).contains r))))))=AC:=by decide +kernel
abbrev q8T:=E b3
abbrev zQ:=F b3
abbrev zS:=I b3
abbrev zV:=E q8T
abbrev zX:=G b3
abbrev qd:=I q8T
abbrev qm:=G q8T
abbrev q10:=O (E (G zX))
abbrev q15:=I zQ
abbrev q17:=O (E zV)
abbrev q18:=O (G zV)
abbrev q1f:=O (F zV)
abbrev q1g:=O (I qm)
abbrev q1h:=N (F qd)
abbrev q1j:=E zS
abbrev q1A:=N (F (G zX))
abbrev q1D:=O (I zV)
abbrev q1E:=O (F qm)
abbrev q1J:=F q8T
abbrev q1R:=O (E qd)
abbrev q1S:=N (G qd)
abbrev q1T:=O (G qd)
abbrev q1U:=G (I zS)
abbrev q1Y:=O (F (E zQ))
abbrev q23:=O (G q15)
abbrev q24:=O (E q15)
abbrev q25:=O (I q15)
abbrev q27:=G zS
abbrev q2j:=F zX
abbrev q2y:=N (F q1j)
abbrev q2A:=F zQ
abbrev q30:=E zX
abbrev q31:=I zX
abbrev q33:=O (G qm)
abbrev q35:=F zS
abbrev q36:=G zQ
abbrev q3O:=E zQ
abbrev q40:=N (I q2j)
abbrev q41:=O (I q27)
abbrev q42:=G q1j
abbrev q43:=O (E q1j)
abbrev q4f:=G zX
abbrev q4g:=I zS
lemma c6:(((((((((((dq.all (fun a=>a==fr||ep.contains a))&&([fr].all (fun r=>(fr::[]).contains r)))&&((V (Z 0x28910370f6d064d68e75160c6e172265f6a076361e71b595) 721423083 rc du dn)&&(V (Z 0x7416827056446c36007136946577566d56122d921a29d1dc25b1982df2202a31e226119e28d20e1d12d024f18c) sg rb du dr)))&&((V (Z 0x86385d88b7917d78056de85870684c6526800e181b10968f05508312211c1101d62046a008e35405f05904d) 251659215 nt du dp)&&(V (Z 0x86379d88b8517d78056de7066cc65268026171b28988f1d520322269c10a81005608422008e3541df04704d) nl nt du dp)))&&((V (Z wm) lk jo du du)&&(V (Z 0x2022442831801c12c56dc2142962551921d32d720e25028f18c1cd2d12202a226119e1df2e324a) xb rb ds dr)))&&(((((V (Z 0x89d84b7d17978057de4183c634c3523807e159b5494cf3555037e229c34a1d04d620421a50804e0543594c7) pb me ds dj)&&(V (Z 0x30d3134593c741f3817914178dd84b8a380500f39581b0c912108348e31441a4885a030219001611c30a32248460c792006) ub ko ds dj))&&((V (Z 0x25b29c21a1dd35164b7e30454d7198) jr jr ds du)&&(V (Z 0x8503e224a6dc0c455680f3a120969b08351580e7cd8d178c) xi mg dk dj)))&&((V (Z 0x44d4534193c731f3818d131789d84b7a380584f85529b1a120330e79459a1884a078249031611c18a02278400c798) mh ko ds dk)&&(V (Z 0x41331938745f3c131171761d68b6236c540f59549b50972158340e11401a0884a058229619c022012798006) it gk ds dj)))&&((V (Z 0x4731149761d00b7a31850c908810a) ga ga dr ds)&&(V (Z 0x39020a82269c516084) 2405 3185 dq dq))))&&(((((V (Z 0x41f44d3814533193c75a05ce50245449a5488a389158541779d84b2a128f54329519b12259001c01e00c480) mh ko dl dq)&&(V (Z 0x35f3a046342188f10359571b28931e) gr gk dk dj))&&((V (Z 0x3571d56520547d62cf74c14e8d02a171e1202036806c6) gr gr dt dr)&&(V (Z 0x46331e3e13a242035f45d3183db41c39a35920a3901570120d5096114053) lp ro dn dl)))&&((V (Z 0x60c68e71064d7516cf6126947166537576d5) jg lp du dn)&&(V (Z 0xc46dc55680e85088f78c7cd8d124a) ye jg du du)))&&((V (Z 0x6d06a270a65c7446160cf0a174905b14301508e6887da8c279414d8df04715944131375114b19700c606018) ag9 jl du dj)&&(V (Z 0x6d56127166947576533e131e4223a046335f) ms kf du dv))))&&(((((V (Z 0x8950768b38680a15b5d94588dc0553527d600f790121) yd wp a5 a5)&&(V (Z 0x8d086280a79c8447d62cf26120919b8031d514e08801a05444d2df1473198c14537511a300b61d785317498) jg ma a5 a5))&&((V (Z 0x1d40557d63526572da15b8dc45818e00f79008980a121) gr gr dq du)&&(V (Z 0x49931d01a79c19b5cd14e8d02cf50180420354784a7d6) gr gr dp du)))&&((V (Z px) 187245 yd a5 a5)&&(a5.all (fun a=>a==ff||dp.contains a))))&&(([ff,fk,fi,fg].all (fun r=>(ff::[fk,fi,fg]).contains r))&&([fk,fi,fg].all (fun r=>(fg::[fk,fi]).contains r)))))&&(((((((([fk,fi].all (fun r=>(fk::[fi]).contains r))&&(V (Z 0x89084f80e7cd8d178c) it gr a5 a5))&&((V (Z 0x35f64d6533e06ce0c285455a2484637517576e154f42271071631e60c612) mh uy dz dz)&&([63,4032,fh].all (fun r=>(fh::[63,4032]).contains r))))&&(([63,4032].all (fun r=>(63::[4032]).contains r))&&(V (Z 0x1c12027a331118549761d00b243284) ga ga dp dq)))&&((V (Z 0x65f6e03ce0c255485a24876372140f10359589b28972261e) it gk dt dj)&&(V (Z 0x6414d91d370459c2963117a360549d19700b4801986c355b25568251a214) 20401172499 ii dm dm)))&&(((((V (Z 0x19e2a22612e31df220) oq kk dp dp)&&(V (Z 0x4c4c03526581c67de1505c445675c2ca8e20d15453d76dd24b8634cd4c108e502) rc oq dm dp))&&((V (Z 0x64d65368e6947517578a170f10341559b28959071660c612) pb kc dm dm)&&(V (Z 0x5563d086224a6dc0c4) it gk dk dj)))&&((V (Z 0x7026846c364060174589a81c85b7d87998dd5944d240e34c8a07de2881c6) s6 jg dl du)&&(V (Z 0x8d17cd78c81020a3a269c51608484f) vt xj a5 a5)))&&((V (Z 0x880c900610a14b0476946d5612716757653) sd kf dl dl)&&(V (Z 0x7a361d00b1460c910a088047311497) ub mh dl dl))))&&(((((V (Z 0x6dc24a3d00c4556862) ah0 wy a5 a5)&&(V (Z 0x7868497c788a8cb808) ad3 ah0 a5 a5))&&((V (Z 0x15f00d0d309910776060e6d470879185788b7a130f00331561b4097a249000431661c30a18c) ae0 yh a5 a5)&&(V (Z sq) aa4 6923904 a5 a5)))&&((V (Z 0x61d7a32432021c12841852c024f20e1cd2902d118c18b497) 16357786560 rm a5 a5)&&([63,4032,fh,fl,ff,fm,fk,fi,fg].all (fun r=>(fl::[63,4032,fh,ff,fm,fk,fi,fg]).contains r))))&&(([63,4032,fh,ff,fm,fk,fi,fg].all (fun r=>(fi::[63,4032,fh,ff,fm,fk,fg]).contains r))&&([63,4032,fh,ff,fm,fk,fg].all (fun r=>(fm::[63,4032,fh,ff,fk,fg]).contains r)))))&&((((([63,4032,fh,ff,fk,fg].all (fun r=>(fk::[63,4032,fh,ff,fg]).contains r))&&([63,4032,fh,ff,fg].all (fun r=>(ff::[63,4032,fh,fg]).contains r)))&&(([63,4032,fh,fg].all (fun r=>(fg::[63,4032,fh]).contains r))&&(a5.all (fun a=>a==63||dr.contains a))))&&(([63,4032,fh].all (fun r=>(63::[4032,fh]).contains r))&&(V (Z 0x8a140f10359571b289) nq ga a5 a5)))&&((V (Z 0x5d15dd48d18779f31961300160c49859059c50e51a54f55b) jh ii dp dm)&&(V (Z 0x3d00c45566dc24a862) lq jh dp dp)))))&&((((((((V (Z 0x61b7950034a130f1898d769c81608452239020a7d3) vz ad2 dp dk)&&(V (Z 0xc7806dc24a5560d08443e21518c56d924755384d3c10df08e802) kr jh dp dp))&&((V (Z 0x19e2a22612e31df220) re jw dp dp)&&(V (Z 0x3c039e4064583522442222dc1d60a115b05508582320b39181d7d708169f20738d819813520) nv kt dn dp)))&&((eu.all (fun a=>dn.contains a))&&(dp.all (fun a=>a==ft||eu.contains a))))&&(([ft,fj].all (fun r=>(ft::[fj]).contains r))&&(V (Z 0x7e318c24f29020e1d12cd0454d765d) pu pu ea ef)))&&(((((V (Z xw) pu pu ev ea)&&(ew.all (fun a=>dv.contains a)))&&((V (Z 0x8502623ca6dc0c455624f26180e2208cd2df4477591415d32d12e378c19e) 45771 ku dk dj)&&(V (Z 0x1c144c5d22c01468de758243284202) 174762 45771 dk dk)))&&((dk.all (fun a=>a==fr||ew.contains a))&&([63,4032,ft,fr].all (fun r=>(fr::[63,4032,ft]).contains r))))&&((dk.all (fun a=>a==4032||ea.contains a))&&(V (Z 0xd61349979f3011871107160cf6d515175708e694) ks gp dk dk))))&&(((((V (Z px) lw ks dt dk)&&([ft,ff,fm,fk,fj].all (fun r=>(ft::[ff,fm,fk,fj]).contains r)))&&(([ft,ff,fm,fk,fj,fg].all (fun r=>(ft::[ff,fm,fk,fj,fg]).contains r))&&([ff,fm,fk,fj,fg].all (fun r=>(fg::[ff,fm,fk,fj]).contains r))))&&(([ff,fm,fk,fj].all (fun r=>(fm::[ff,fk,fj]).contains r))&&([ff,fk,fj].all (fun r=>(fk::[ff,fj]).contains r))))&&(([ff,fj].all (fun r=>(ff::[fj]).contains r))&&([fj].all (fun r=>(fj::[]).contains r)))))&&(((((V (Z 0x6016827456447036c04934964956d961c31f3a04633624213de3cd31018718a189) 654471207 zo a5 a5)&&(V (Z 0x88080684c8d87d208a0d015c05638945b35568b657507) gk gk dr dj))&&((ec.all (fun a=>dr.contains a))&&(V (Z 0x5951038a171b40f289) gk it a5 a5)))&&((V (Z 0x35f3a04633e231e4210c434738844b40a3063c95566dc3d0) af8 oy dn dl)&&(V (Z 0x2091ca18708304400168f65060d6ce75170c5214e249f5605e359e61c619496493) mv af8 du dn)))&&((eg.all (fun a=>du.contains a))&&(eg.all (fun a=>dq.contains a))))))&&((((((((V (Z 0x2502e219c2041d646131b38335516001a0545df49979d) gk gk ds dj)&&(V (Z 0x10228840e59471a8a0) xi 187245 a5 a5))&&(([fh,ff,fi,fj].all (fun r=>(fh::[ff,fi,fj]).contains r))&&([ff,fi,fj].all (fun r=>(fi::[ff,fj]).contains r))))&&((V (Z 0x75168f6ce60c2480c2) 620910949 ye dn du)&&([63,4032,ft,fh,fl].all (fun r=>(ft::[63,4032,fh,fl]).contains r))))&&((V (Z 0x60c48049e6cf54356164d4c14df7105845a27515c55e368e502520) yi xl ep ec)&&(V (Z 0x3204a119e1a202361f50f20c21009168d58928610b7075920d76d3100741718) pm sc dp dl)))&&(((((V (Z 0x7867c78088498cb88a) wk pm dp dp)&&(V (Z 0x79d84b8917d78056c670c65268028f1d52033563847e065a1c834e4d44c2053) wo wk du dp))&&((V (Z 0x4dd1da05c35b7d82d41564558d22824038808cb7c718888a3097867a03a130e) pk wo dm du)&&(V (Z 0x3906a220a81c0845166e165f76361e) gk gk dt dj)))&&((V (Z 0x48d79331901f1816075508563dc0e22446ca50f81539b0a120368979101749d1a360530b00e19479a620302488) jm gp dt dk)&&(V (Z vc) ks gp dr dn)))&&((V (Z px) lw ks dr dr)&&(V (Z 0x5025445c34805814c521a25c2db1982991dd5d64d580e8508cf78c88d7d18e27e12ca1c9) jm lw dv dr))))&&(((((a5.all (fun a=>a==fr||dv.contains a))&&([fr,ff,fm,fk,fj,fg].all (fun r=>(fr::[ff,fm,fk,fj,fg]).contains r)))&&(([ff,fm,fk,fj,fg].all (fun r=>(fj::[ff,fm,fk,fg]).contains r))&&([ff,fm,fk,fg].all (fun r=>(fk::[ff,fm,fg]).contains r))))&&(([ff,fm,fg].all (fun r=>(fm::[ff,fg]).contains r))&&([ff,fg].all (fun r=>(fg::[ff]).contains r))))&&((V (Z og) 51266718703 ig a5 a5)&&(V (Z 0x59c55b30e7a018849a00261430d79f1876190014935dd498) sw mv a5 a5))))&&(((((V (Z 0x5a341e2a112212071f49d31819b01c41a31950b38620908a1084075d15cc50f15058e48d4d7155056014103) 16510910 zj dq dn)&&(V (Z xt) nh wq a5 a5))&&((h9 ox 11 14 dx)&&(ej.all (fun a=>dj.contains a))))&&((V (Z 0x2a319e2e12622201df71d71b24b28941140f597595105103) 20724842496 yi ej ep)&&(V (Z 0x8a38a171d71b28b28941140f597595105103) 323749056 yi ej ep)))&&((V (Z 0x8c12d945f5cd15374780221a3a050e84525d3e35510d76cb88329b42158f11570978019831e48c) lw jm ez ej)&&(V (Z 0x9408868280e11358770188d29941f01748b60579119d32371210628040c59889e59528910340f71b8a111610a704890) jm lw el ez)))))=AC:=by decide +kernel
abbrev q90:=N (I (F (G c6)))
abbrev zU:=F c6
abbrev zY:=I c6
abbrev qf:=E c6
abbrev qh:=G c6
abbrev qu:=N (E (F zU))
abbrev q1c:=N (E (F qf))
abbrev q1d:=O (G (I zU))
abbrev q1B:=N (G (G qh))
abbrev q1I:=E zY
abbrev q1W:=F (F zY)
abbrev q28:=I zY
abbrev q2k:=G zU
abbrev q38:=G qh
abbrev q3a:=E qh
abbrev q3b:=I qh
abbrev q3d:=G qf
abbrev q3e:=E qf
abbrev q3f:=I qf
abbrev q3g:=G zY
abbrev q3i:=E zU
abbrev q3j:=I zU
abbrev q3P:=F qh
abbrev q3Q:=F qf
abbrev q3R:=F zU
abbrev q44:=O (F q1I)
abbrev q45:=O (I q1I)
abbrev q46:=N (G q1I)
abbrev q47:=N (F q28)
abbrev q48:=N (I q2k)
abbrev q4h:=F zY
lemma d4:(((((((((((h9 jm 10 14 el)&&(h9 jm 10 14 ej))&&((V (Z 0x1001035864c750848954a5cb40c40f55259571871b89e8a1) wt xm dn dn)&&(V (Z 0x30039e4063cc4583523c40a23ca0d015c0562213c92db1d538582308b21181d7d720169f38708d819813520) 24966 vz dn dp)))&&((V (Z 0x30e61a0022a22611df2e31a021e494) ad4 ry dn dn)&&(V (Z 0x30e61a0027a0188494) 20406153235 ry dn dn)))&&((h9 pf 11 14 fa)&&(V (Z 0x7106626ca69c74461668f36168939b44331560e4e030851a5c249464d6474d98c17936117a348b31d485197606480) pl kq du dj)))&&(((((V (Z 0x7de6613621e04e305f04c60f05018e49100d1c66891ca50b0876406c36046825456c16527156d66946d761375b65c) nx s2 et dw)&&(V (Z 0x8a341110559771d28b8a140f10359571b289) ag5 kp dm dm))&&((et.all (fun a=>dm.contains a))&&(et.all (fun a=>du.contains a))))&&((V (Z 0x6e160364f71568975b75e7407cc8928068d865f64141338745972388541159750b59d72258408a6a0682694) mn ol du dk)&&(V (Z 0x6e06a161e66276371f24e20f18c1d02d128d5544d60c2044) nz ru du dl)))&&((V (Z 0x31e3e13623a046341f6066c964a68874b7070444d6) iq iq em et)&&(h9 iq 10 14 em))))&&(((((V (Z 0x39b3da35931c41d4585215604df4a25a35de2032421c11842852c04503112ca18b5d6497) wj iq ex em)&&(V (Z 0x431c7964a261018a08339b81552168f2093597d345d8d7) 23997276182 wj eo ex))&&((h9 23997276182 10 14 eo)&&(V (Z 0x1220e10a005f16301e) uk kj a5 a5)))&&((V (Z 0x1c11852432c228420020b18861d61a31130e7a37a0497494) ag4 uk a5 a5)&&(V (Z 0x7c77868cb84988a808) vx ag4 a5 a5)))&&((V (Z 0x39052220a69c0848165614df5e349e) me me dt dj)&&(V (Z 0x5005585864cc5de3813d940745f0da10816070976188b) kc me dr dt))))&&(((((V (Z 0x68e75171060c6cf64d) nr kc dr dr)&&(V (Z 0x1df1c12a228426124331149761d1a378500b30e49461a020182788) 79059 ii a5 a5))&&((V (Z 0x69420e0887532cd8df1475d944171629010a5d214c8de4467582c06d524f0c9757) 46892497643 vr dr ds)&&(V (Z 0x2022842432c01c11857585d244c8de) gb gb ds dr)))&&((V (Z 0x41c31d7a361118b4970053593db39a) rz ns dj dj)&&(V (Z 0x39438231318748100d61979f45744501230041528958310f71b8a1116404) kc mz dj dk)))&&((V (Z 0x88a89078678c84984f7c77cd80880e8cb8d1) 18258067473 wv dj dj)&&(V (Z 0x41f88d5817131192873a05026948a341170511759d28b42188f10359571b28958471631e480612) wf xe dj dm))))&&((((((((dj.all (fun a=>a==fr||ej.contains a))&&(V (Z vc) ks gp a5 a5))&&((V (Z 0x64d4c17508e25c445c1562ca60c48068f82150339b095209) uo ks a5 a5)&&(V (Z mb) 528347167 te a5 a5)))&&((V (Z 0x7106cf68e64d75160c) zz rk dj dj)&&(V (Z 0xdb09a11905c15d0183e13a041f36246331e2432022811c42c5180287593) 23997186070 wx eo et)))&&((V (Z 0x2e32dd19e19826125b2a229c22021a1df1d9) 6657625 nt dp dp)&&(V (Z 0x31841c45d3593db39a) oe ya dp dp)))&&(((((V (Z 0x1500e210a01c0840562cf26108919b2031d544e2e014831a4423545cd1df0474995c18d114b79d78c19e006) mw ko du dp)&&(V (Z 0x3623ca39c30445634f7e17c981b7838d534e1e07c87da1822d444d4df8c72d94815d32e35dd60549e486498) 12249984 nx es eb))&&((V (Z 0x29b2cf1e120319511c15020a06208401609a74e66061415d363317059793018) 11717420 xi ds dk)&&(V (Z 0x3d024a55c8626d60c451a4984d95dd) kf km dk dj)))&&((V (Z sr) 45108341376 jg dk dj)&&(V (Z 0x55b56154359c5a258451a5205025dd5e35c54d94df4c149849e480) ai2 ms dk dk)))&&((V (Z 0x6907626ca60465620f2e11831d54603023545df481785) oz oz ds dk)&&(V (Z 0x80e84f7cd89078c8d1) 47256177452 11717420 ds ds))))&&(((((V (Z 0x1db20f2a12c319565c6901ca66274461635a3604423147dd3511cb66364579705901301801e) 58240 ms ds dk)&&(V (Z 0x1df26122019e2e22a31d32552141922962d72ca75c450144) rd jl ds dl))&&((ds.all (fun a=>a==fm||es.contains a))&&([fm,fg].all (fun r=>(fm::[fg]).contains r))))&&((ds.all (fun a=>a==fg||dz.contains a))&&([fg].all (fun r=>(fg::[]).contains r))))&&((V (Z 0x7105a26ce2483da5608540c260c49e64d4df7515e3) L3 kd ds ds)&&(V (Z 0x59510371b28940f8a1) il L3 ds ds))))&&(((((V (Z og) jb jc dx dw)&&([63,4032,fr,fh,fl].all (fun r=>(fl::[63,4032,fr,fh]).contains r)))&&(([63,4032,fr,fh].all (fun r=>(4032::[63,fr,fh]).contains r))&&([63,fr,fh].all (fun r=>(fh::[63,fr]).contains r))))&&((V (Z 0x5b35a7dc1dd4d81214202a359e3c224554054f30e4cd59019148c5494884c758a48b506497) rt th a5 a5)&&(h9 sy 11 14 dw)))&&((V (Z 0x9408868280e0d35476c184d2593df01748b60579119d3236d20c62403cc55885e11610a704890) oa lw en ez)&&(h9 oa 10 14 en)))))&&((((((((V (Z 0x14310544f4112c928b75b71d8e18a35d5597) oa jm ew ej)&&(h9 oa 10 14 ew))&&((ea.all (fun a=>ds.contains a))&&(ea.all (fun a=>dk.contains a))))&&((V (Z 0x7e065a44b3063c940a3483874d4042) kn kn ef ea)&&(h9 kn 9 14 ef)))&&((V (Z 0x19579631401761384a3c80cb6c77dc35a05d420123091) lx kn ea ea)&&(h9 lx 9 14 ea)))&&(((((V (Z 0xc910a04708814b006) 15267323918 kn ev ea)&&(h9 15267323918 9 14 ev))&&((V (Z 0x5951038a171b40f289) jb jc a5 a5)&&(V (Z 0x4c15028a341158511771d28b8a140f10359571b289584480) wu xk dm dm)))&&((V (Z 0x21b50f3896a10838151dc4d034a6620447d639a80e5085202dd5d15cb5e319948d30761f00179349848c78649e) ti lv dm dj)&&(V (Z 0x8546ce5602483da0c27d364d7966104a218a31c0048d7751) 16361779200 ab0 dm dm)))&&((V (Z 0x5984c654c5c051e64a6d07446a204b0d10a324d21f3a1) pm oq dv dp)&&(V (Z 0x19f20d2c11d32592873204422143da4087a331178519785d88b4a140f18329529b58902231078401619c78a61e480) ww ob a5 a5))))&&((((([4032,fr,fh].all (fun r=>(fr::[4032,fh]).contains r))&&([4032,fh].all (fun r=>(fh::[4032]).contains r)))&&((V (Z 0x70a34f7e16491db0434d568874b606) gn gn dm dk)&&(V (Z 0x7105a268f52120939b08381564d4df7515e360c49e) pp pp dt dk)))&&((V (Z 0x4df48d5c159351954756018e2c229421a2484a331130541719d3cb5a178f48389589b58942201030431679c48a49e60c180) ai0 kp dv dm)&&(V (Z 0x4d534f7e104374b6496c760668870a) 119304192 ai0 dv dv)))&&((V (Z 0xc16066c768864970a74b3cd55385f) uu ww a5 a5)&&(V (Z 0x81b7da85989c8dd7987e17e05034c25415845c54804cf54e50d5905d148c5495084c758a5cb4865154d4) ju ad3 a5 a5))))&&(((((V (Z 0x3e131e4223a046335f) kh ju a5 a5)&&([4032,ft,fr,ff,fm,fk,fi].all (fun r=>(fr::[4032,ft,ff,fm,fk,fi]).contains r)))&&(([4032,ft,ff,fm,fk,fi].all (fun r=>(ft::[4032,ff,fm,fk,fi]).contains r))&&([4032,ff,fm,fk,fi].all (fun r=>(4032::[ff,fm,fk,fi]).contains r))))&&(([ff,fm,fk,fi].all (fun r=>(fm::[ff,fk,fi]).contains r))&&([ff,fk,fi].all (fun r=>(fi::[ff,fk]).contains r))))&&(([ff,fk].all (fun r=>(fk::[ff]).contains r))&&([fl,ff,fm,fk,fi].all (fun r=>(fl::[ff,fm,fk,fi]).contains r))))))&&(((((((([ff,fm,fk,fi].all (fun r=>(fi::[ff,fm,fk]).contains r))&&([ff,fm,fk].all (fun r=>(fk::[ff,fm]).contains r)))&&((V (Z 0x3df84d0c16d32595473a069421a32379100561719d48b25525b7a231000419649c60a31e) 13962052416 kp dk dm)&&(V (Z 0x69851208081e38c206) ml kk dk dk)))&&((V (Z 0xc97581468de2c05d244c10a088047) rt su dk dk)&&(V (Z 0x400361c61b49649531030f7a27a118a189) ah3 rb dr dr)))&&((V (Z 0x80c38608021869e51284f84985b68d80708139921f51321068a08481c3a251639120b08569d82351780e80881a) 12888047628 tn dt dp)&&(V (Z 0x6d00e224a3dc84455668f0a120939b80351574e1602c845a8c25d464d05f60c01e) nl rs dt dk)))&&(((((V (Z 0x5456dd3d12570cb8634c11d350221448361b30f1950097a1584296) ag8 nl dt dt)&&(V (Z 0x59528910340f71b8a1) uq ag8 dt dt))&&((V (Z 0x1404e1201480da31341f4473d96163d072274a6dc0c461e5c65586e18c9763) yl uq dr dt)&&(V (Z 0x80e89084f78c7cd8d1) 14180155405 yl dr dr)))&&((ee.all (fun a=>dr.contains a))&&(ee.all (fun a=>dt.contains a))))&&((V (Z 0x70c64d68f6106ce7518927d38157968548d710604708900a0c814b) 32220243840 wi ea ee)&&(V (Z 0x69851208081e38c206) St aa1 dk dk))))&&((((([4032,fr,fl].all (fun r=>(fl::[4032,fr]).contains r))&&([4032,fr].all (fun r=>(4032::[fr]).contains r)))&&((h9 iq 10 14 eb)&&(V (Z 0x4c0860d811e15264f68972175538741f45345050a14475c5a25d680b5e3520) nm lx fe ea)))&&((h9 nm 9 14 fe)&&(V (Z 0x45f3cd3813133d94078e084e8c279445a8881630d101785d10b12124f88319541b28912261629c01e18c198) 12516288 wj fb ex)))&&((h9 12516288 10 14 fb)&&(h9 pf 11 14 ey))))&&(((((ey.all (fun a=>dn.contains a))&&(V (Z 0x71010a68f82108939b20351564d04775114b60c006) ra lx ee ea))&&((V (Z 0x20221441128571d11758b8a35842962432551c11d3180192) ki ra ek ee)&&(h9 ki 9 14 ek)))&&((h9 ra 9 14 ee)&&(V (Z 0x39020a69c8220965040d5012053157) 10385856 rc dt dj)))&&((V (Z 0x59728b10541171d8a359528910340f71b8a1) sv 10385856 dt dt)&&(V (Z mu) kl sv dt dt)))))=AC:=by decide +kernel
abbrev qb:=G d4
abbrev qc:=I d4
abbrev qg:=F d4
abbrev qi:=E d4
abbrev q12:=E (E qb)
abbrev q1a:=E (G qc)
abbrev q2l:=I qi
abbrev q2m:=E qg
abbrev q2B:=G qi
abbrev q2C:=G qg
abbrev q2D:=F qg
abbrev q2E:=I qg
abbrev q3l:=G qb
abbrev q3m:=I qb
abbrev q3n:=F qb
abbrev q3p:=E qi
abbrev q3q:=E qc
abbrev q3r:=I qc
abbrev q3s:=F qc
abbrev q3E:=F qi
abbrev q3I:=O q12
abbrev q49:=N q12
abbrev q4b:=N q1a
abbrev q4i:=E qb
abbrev q4j:=G qc
lemma d7:((((((((((V (Z 0x2c55dd2d118149900d61330779f20251a20e28359b10f7154098a130018c404290) ji jo ek ee)&&((ek.all (fun a=>dt.contains a))&&(V (Z 0x11b0da09905c15d0180611200df0a216301e2832422011c42c518058f54e50d4d05d148c4c958854750a5cb4864d5594) 15036112910 wx ee et)))&&((V (Z 0x1c11d920221a2c52dd24325b28429c180198) 15036113792 15036112910 ek ee)&&(V (Z 0x6976547536126d57166457426816006c37048237e02111ce2cd18c24f2901cb1c8) 45801974400 15036113792 eh ek)))&&((V (Z 0x61c76269060a6566c479d81178b7d784549950d48754131881e38c6865123c069b82120f38951538321a08e) 56922430784 aa0 fb eh)&&(V (Z 0x80e59388d41f28771910178c84f8d1) pg wu dt dt)))&&(((((dt.all (fun a=>a==ft||ey.contains a))&&([4032,ft,fr,fl].all (fun r=>(ft::[4032,fr,fl]).contains r)))&&((dt.all (fun a=>a==fl||eb.contains a))&&(dt.all (fun a=>a==fr||fb.contains a))))&&((dt.all (fun a=>a==4032||ek.contains a))&&(h9 rx 10 14 ei)))&&((h9 iq 10 14 et)&&(V (Z 0x50038168320480558640770988b4cc64f7d161579785d) xo pf dm dn))))&&(((((h9 xo 11 14 fc)&&(fc.all (fun a=>dm.contains a)))&&((h9 pf 11 14 eh)&&(eh.all (fun a=>dn.contains a))))&&((h9 xo 11 14 es)&&(es.all (fun a=>dm.contains a))))&&((h9 xo 11 14 ez)&&(ez.all (fun a=>dm.contains a)))))&&(((((h9 xo 11 14 dm)&&(h9 nh 10 14 er))&&((V (Z 0x5cc4468c015875e2d258f40988311b7212952cd5c77418d915f4534502ca14475c8e25d651138b80509d6a3217) oi rx fd ei)&&(h9 oi 10 14 fd)))&&((V (Z 0x30149979f00d61318738251a4455dd3c355b40459c) mz pb dp dm)&&(V (Z 0x6dd24b5573d10c58636d92475533cd0c185f) 6555200 af2 dp dp)))&&((h9 jj 11 14 (B 4023))&&((B 4023).all (fun a=>dp.contains a)))))&&((((((((h9 jj 11 14 eu)&&(eu.all (fun a=>dp.contains a)))&&((h9 jj 11 14 (B 4029))&&((B 4029).all (fun a=>dp.contains a))))&&((h9 wj 10 14 ex)&&(h9 yx 12 14 dp)))&&((h9 gz 13 14 dl)&&(eh.all (fun a=>dm.contains a))))&&(((((V (Z 0x29024f1ce7e034865a0424d42d118c) ll ll ef ea)&&(V (Z 0x7d036264a1dc4c405634f7e11c965b0434d580e6885028cd45f7472d95c115378c606480) 637692326 nx ey eb))&&((V (Z 0x20a08439082269c516) vh yo dn dn)&&(dn.all (fun a=>a==fk||ey.contains a))))&&(([fm,fk,fi,fg].all (fun r=>(fk::[fm,fi,fg]).contains r))&&([fm,fi,fg].all (fun r=>(fi::[fm,fg]).contains r))))&&((V (Z 0x71068f82120939b08351564d75160c) ia ia du dn)&&(V (Z 0x4d066234a05c7c41d61cf0614c97db64335534e7e01c865a0424d448d61f30701978119319102348b79d605317) sj iq dm dj))))&&(((((V (Z 0xd61330118779f4991517570cf6d511071608e694) sj sj dp dm)&&([63,ff,fm,fk,fi].all (fun r=>(63::[ff,fm,fk,fi]).contains r)))&&(([ff,fm,fk,fi].all (fun r=>(fk::[ff,fm,fi]).contains r))&&(V (Z 0x6230214a21a031f71d49811b59c29a41928b08950a38711100c0cf55008e0cd597155113043) af9 ss dp dl)))&&((V (Z 0x9f2236a239e5211c56443404c374a4465c96d63d2418) gw gw dt dl)&&(V (Z 0x89210041870658c29e29310159940788d71f71410289a58828e42041510329b88970f5a18d745d44b8d1) zx af9 dj dp)))&&((V (Z 0x18800249461a30e7a0) 52626395185 zx dj dj)&&(V (Z 0x4c059e5465cc5187c484a8d081c1c32cf21b34539d099) kt kt dv dp))))&&(((((er.all (fun a=>dl.contains a))&&([ff,fk,fj,fg].all (fun r=>(fj::[ff,fk,fg]).contains r)))&&(([ff,fk,fg].all (fun r=>(fk::[ff,fg]).contains r))&&(V (Z pv) 766958445 iy dn dl)))&&((V (Z 0x70c6ce61064d75168f28624859e5604a24df5e35211000c2) gw gw du dn)&&(V (Z 0xdf10d09301914756058e49a5c826329119d88f79b31c) gw gw dv dt)))&&((V (Z 0x84481c7d67908ca3c039835244609b0551496547485c7) nt rt dr dk)&&(V (Z 0x6dc78c7cd8d180e85088f0c47867c78cb80888a849556862) ab9 yl dr dr)))))&&((((((((V (Z 0x4df5cd5814935195475a014e10201411a0c85e340531741d3cb4a130f88379559b48902270461660a600192) vw nl dr dt)&&(V (Z 0x2ca2c714414145044d8e28df75c7595d65d3) 738380544 ag3 ds ds))&&((V (Z xw) ab1 ze dr ds)&&(V (Z 0x8300420918a35945d39b3da31c4184df5e35215604a259e) 494260253 ab1 dr dr)))&&((V (Z mb) oy sw a5 a5)&&([63,ft,fr,fh,fl,ff,fj,fg].all (fun r=>(fg::[63,ft,fr,fh,fl,ff,fj]).contains r))))&&(([63,ft,fr,fh,fl,ff,fj].all (fun r=>(fj::[63,ft,fr,fh,fl,ff]).contains r))&&([63,ft,fr,fh,fl,ff].all (fun r=>(ff::[63,ft,fr,fh,fl]).contains r))))&&((((([63,ft,fr,fh,fl].all (fun r=>(ft::[63,fr,fh,fl]).contains r))&&([63,fr,fh,fl].all (fun r=>(fl::[63,fr,fh]).contains r)))&&(([63,fr,fh].all (fun r=>(63::[fr,fh]).contains r))&&([fr,fh].all (fun r=>(fr::[fh]).contains r))))&&(([63,4032,ft,fr,fh,fl,ff,fk,fi,fj,fg].all (fun r=>(fh::[63,4032,ft,fr,fl,ff,fk,fi,fj,fg]).contains r))&&([63,4032,ft,fr,fl,ff,fk,fi,fj,fg].all (fun r=>(4032::[63,ft,fr,fl,ff,fk,fi,fj,fg]).contains r))))&&(([63,ft,fr,fl,ff,fk,fi,fj,fg].all (fun r=>(fl::[63,ft,fr,ff,fk,fi,fj,fg]).contains r))&&([63,ft,fr,ff,fk,fi,fj,fg].all (fun r=>(ft::[63,fr,ff,fk,fi,fj,fg]).contains r)))))&&((((([63,fr,ff,fk,fi,fj,fg].all (fun r=>(fg::[63,fr,ff,fk,fi,fj]).contains r))&&([63,fr,ff,fk,fi,fj].all (fun r=>(fr::[63,ff,fk,fi,fj]).contains r)))&&(([63,ff,fk,fi,fj].all (fun r=>(63::[ff,fk,fi,fj]).contains r))&&([ff,fk,fi,fj].all (fun r=>(fj::[ff,fk,fi]).contains r))))&&(([ff,fk,fi].all (fun r=>(fk::[ff,fi]).contains r))&&([ff,fi].all (fun r=>(ff::[fi]).contains r))))&&((V (Z 0x6d070f64d75160e68c0c40028627a024a188556494) 11998593035 ry du dn)&&(V (Z 0x1d02e224a25c20419634f4613491db38331504e16004805a01464d75f61375174b79760c606) pa ic du dm))))&&(((((V (Z 0x58055e4c65cc5184043e234a45039c5d63432611c92cf21b4d544536304b09d1df819382220) kr jw dv dp)&&(V (Z 0x31f48d1817930196074605ce2c28d415a7484a379160531719d00b32148f18379501b60942259028429c49e48c600198) oa gp dv dn))&&((V (Z 0x5df48d50155958716000e0da10879185d88b60f709190) ic ic dv dm)&&(h9 pf 11 14 dn)))&&((V (Z 0x22026119e2a22e31df) 436315776 ru ds dl)&&(V (Z 0x2801c12022432c41855864c75085495ca48b40c45071875c89e8e2) uo lw ds dr)))&&((V (Z 0x2c08de14644c7585d22842431c1202) ks ks ds dr)&&(V (Z 0x24a2441d621c1902e254754151948d5df84b84581d7913c818249439a30e7a00c62405520d824c85e6c93c3) mz me ds dj)))))&&((((((((V (Z 0x88085e8467cc8d88120e20ca05015c0962611cf2db21508522380b4d15dd51708181f20764d51969322050e) pk rc dr dj)&&(V (Z 0x35939a45d41c3db3181df2202e32a226119e) ad4 pk dr dr))&&((V (Z 0x79084a81c8c47d600f8e10c909b14305530e7a000831a44235448d0474995c119114b01d60c) 29451202587 tf dr dk)&&(V (Z 0x80e7cd5568503e224a6dc0c478c8d1) 3461965 we a5 a5)))&&((V (Z 0x5904a250a55c5c44d65cf0210890db14305504e62068815a74265448d79f6070198c17930111a314b61778c) 25088061463 tf dr dk)&&(V (Z xv) 25081939415 mw ex dz)))&&((V (Z og) 25087967255 wi ee ee)&&(V (Z 0x500e210a09c00415634f36104939b3034557ce36030835a7828d464d78760175379162300b31d185017480) 323749075 rc dr dj)))&&(((((dr.all (fun a=>a==fk||ee.contains a))&&(dr.all (fun a=>a==ff||ex.contains a)))&&(([ff,fm].all (fun r=>(ff::[fm]).contains r))&&(dr.all (fun a=>a==fm||ez.contains a))))&&(([fm].all (fun r=>(fm::[]).contains r))&&(V (Z 0x1d02e225c20419664f76168361504e16001445f313797) 54774414579 iv dr dt)))&&((V (Z mu) jm uo a5 a5)&&(V (Z 0x4a359d50b5d14d754531e4183864cc3523c03a129b20950f1d520352211c08a1d00562044e051a4c834e7d43421df4d904d) uy ko dr dj))))&&((((([63,4032,fr,fl].all (fun r=>(fr::[63,4032,fl]).contains r))&&([63,4032,fl].all (fun r=>(4032::[63,fl]).contains r)))&&(([63,fl].all (fun r=>(fl::[63]).contains r))&&(V (Z 0x2a359d88b1117174051de4d87c604c65234026155b0cf7e065a1c834e4d40421df4d904d) ti sf a5 a5)))&&(([63,4032,fh,fl].all (fun r=>(fh::[63,4032,fl]).contains r))&&([63,4032,fl].all (fun r=>(fl::[63,4032]).contains r))))&&(([63,4032].all (fun r=>(4032::[63]).contains r))&&([63,4032,ft,fr,fh,fl,ff,fm,fi,fj,fg].all (fun r=>(fh::[63,4032,ft,fr,fl,ff,fm,fi,fj,fg]).contains r)))))&&((((([63,4032,ft,fr,fl,ff,fm,fi,fj,fg].all (fun r=>(ft::[63,4032,fr,fl,ff,fm,fi,fj,fg]).contains r))&&([63,4032,fr,fl,ff,fm,fi,fj,fg].all (fun r=>(63::[4032,fr,fl,ff,fm,fi,fj,fg]).contains r)))&&(([4032,fr,fl,ff,fm,fi,fj,fg].all (fun r=>(fr::[4032,fl,ff,fm,fi,fj,fg]).contains r))&&([4032,fl,ff,fm,fi,fj,fg].all (fun r=>(fl::[4032,ff,fm,fi,fj,fg]).contains r))))&&(([4032,ff,fm,fi,fj,fg].all (fun r=>(4032::[ff,fm,fi,fj,fg]).contains r))&&([ff,fi,fj,fg].all (fun r=>(fg::[ff,fi,fj]).contains r))))&&(([ff,fi,fj].all (fun r=>(ff::[fi,fj]).contains r))&&([fi,fj].all (fun r=>(fi::[fj]).contains r))))))=AC:=by decide +kernel
abbrev ql:=E d7
abbrev qo:=G d7
abbrev qp:=I d7
abbrev qq:=F d7
abbrev q2F:=F ql
abbrev q2G:=I qo
abbrev q3t:=E qo
abbrev q3u:=F qo
abbrev q3v:=E ql
abbrev q3w:=I ql
abbrev q3x:=G qp
abbrev q3y:=E qp
abbrev q3z:=I qp
abbrev q3A:=F qp
abbrev q3B:=G qq
abbrev q3C:=I qq
abbrev q3D:=F qq
abbrev q3F:=G ql
abbrev q3G:=E qq
abbrev q3S:=G qo
lemma k6:((((((((d8 jt ac7 ae7 mq 0 0 7 iW)&&(d8 xk 8196 147490 255 0 0 4 iX))&&((d8 jx 17280540672 6710968320 lm 32 33 6 iY)&&(d8 mn 17281589248 6715686912 gx iw 0x8e3861 8 gU)))&&((d8 rx ac3 7806210048 gl ib 0x228a18e5 10 gV)&&(d8 jk 25836945408 vf lm 0 0 5 gY)))&&((d8 pa 8623753728 38279839936 ly jq 0x238a2 8 gZ)&&(d8 kp 100673792 537018496 lm 0 0 6 hD)))&&(((((d8 md 33595904 134217856 255 0 0 4 hE)&&(d8 vn 8690600704 41473278080 jv jq 0x23862 8 hH))&&((d8 rn 8590985984 40813199488 gx 2080 2210 7 hI)&&(d8 sy 8691911424 42574807232 gm gh 0x269a28e39228a2 11 hJ)))&&((d8 ny 17280541952 6710968448 jv iw 0x8e18e2 8 hQ)&&(d8 nx 17281582336 6715605120 jv 2080 2273 8 hU)))&&((d8 rb 100663316 268435458 255 0 0 4 hV)&&(d8 lv ac6 5372989504 gx 32 32 7 iA))))&&(((((d8 kj ab6 37446942848 fz iw 0x8638e3 9 iB)&&(d8 tc 10241 37581099234 0x7ffffff 32 33 6 iC))&&((d8 vq ad8 39325794336 lm 0 0 4 iD)&&(d8 oh 32792 939720736 mq 0 0 3 Qo)))&&((d8 ma 67141660 af6 gx 2080 2209 6 Qp)&&(d8 sx 17248292096 40563114048 fs jq 0x218a1 8 Qq)))&&((d8 rk 17179880448 36520525952 vi 32 32 6 Qr)&&(d8 ss 25769844736 36522622976 vi 32 33 6 Qs))))&&(((((d8 yz 25770893312 40817606656 0x3ffffffffffff jq 0x21861 8 Qt)&&(d8 kl 17281843200 7806124032 gx gc 0x8e3863863 8 Qu))&&((d8 zm ac3 42711339008 pt gq 0x8618e39638e3 10 Qv)&&(d8 jc 8691646464 6579290112 lm 2080 2210 7 Qx)))&&((d8 vy 25803358208 2550136832 511 0 0 4 Ra)&&(d8 oe 265233 12783712 gx 2080 2144 6 Rd)))&&((d8 lc ab5 vf gx 32 32 6 Re)&&(d8 yj 101982229 290017282 fz gc uh 8 Rf))))=AC:=by decide +kernel
abbrev q2H:=G k6
abbrev q2K:=E k6
abbrev q2M:=I k6
abbrev q2P:=F k6
lemma k7:((((((((d8 zd 25771151104 39743344704 fo iw 0x8e38a0 9 Rg)&&(d8 za 25838259968 40699646016 fu gg 0x862922921964925 11 Rh))&&((d8 af2 265216 12582976 511 0 0 4 Rm)&&(d8 F2 ad0 36520329344 mq 0 0 4 Rq)))&&((d8 nv 17179878677 7516278978 fs 2080 2274 8 Rr)&&(d8 ku ua 35433480288 lm 0 0 5 Ru)))&&((d8 lc ab5 vf gx 32 33 7 Rv)&&(d8 wc 17180927232 6447251584 gx jq 0x22861 7 Rw)))&&(((((d8 lp ua aa9 gx 2080 2144 6 Rx)&&(d8 nr 17213426705 38403047650 gl gq 0x8e28a28638a2 8 Ry))&&((d8 ki ah4 ag0 gx jq 0x23861 8 Se)&&(d8 kn ad6 ae5 gx gc 0x8e38628e1 8 Sg)))&&((d8 ob 8691687424 6579306496 jv iw 0x861861 7 Sk)&&(d8 ni ac5 ae1 gl gc uh 8 So)))&&((d8 oc 273425 13308130 gl ib 0x238e28e2 10 Ss)&&(d8 ag2 101754624 409550976 fz ib 0x218a0923 9 Sv))))&&(((((d8 yy 25870508032 41741926400 0x3fffffffffffff 2080 2144 8 Sy)&&(d8 ki ah4 ag0 gx iw 0x8a2861 7 Sz))&&((d8 rl 8690641664 41473425536 fz iw 0x8a1860 8 Td)&&(d8 ll xd ah1 mq 0 0 5 Tm)))&&((d8 mg ac9 39728447584 gx 32 33 7 To)&&(d8 mw 17280535828 41607495842 fz gc 0x8618e48e3 9 Tp)))&&((d8 pu 43529 135394 jv jq 0x228e3 8 Tq)&&(d8 yc 3089 822083680 lm 0 0 5 Tx))))&&(((((d8 jg ua 36255563872 gx 32 33 7 Ty)&&(d8 vs 2308 40802189474 mq 0 0 3 Ue))&&((d8 mv 25836945436 39594442784 fs gc 0x8228e38a1 7 Uf)&&(d8 zi 25769836569 36389982240 gl jq xf 6 Ug)))&&((d8 ow 25836945437 40684965920 gm ah7 ah6 9 Uh)&&(d8 mr 100704268 671236130 jv 0 0 8 Ui)))&&((d8 wp 67144460 671236128 gx 32 32 5 Un)&&(d8 uv xd 151015616 jv jq 0x21860 6 Uo))))=AC:=by decide +kernel
abbrev q2T:=G k7
abbrev q2V:=E k7
abbrev q32:=I k7
abbrev q34:=F k7
lemma k8:((((((((d8 nt 25770098713 1080102912 gx 2080 2208 7 Uy)&&(d8 jt ac7 ae7 mq 2080 2080 5 Vb))&&((d8 me 17180929280 40815509632 gl ib 0x218a28e2 8 Vc)&&(d8 ma 67141660 af6 gx 32 32 5 Vd)))&&((d8 kc ac8 aa8 gl gc 0x8229248a2 9 Vs)&&(d8 ae2 261 7516192962 mq 0 0 3 Vv)))&&((d8 zn tv 42698232000 jp 32 32 10 Vz)&&(d8 kt 25770102272 35448361024 fs gc 0x8a28a2922 9 Wb)))&&(((((d8 pu 43529 135394 jv jq 0x21861 7 Wg)&&(d8 zq po 40550748256 gm 32 32 10 Wp))&&((d8 oy 17248288789 40563114016 fs 32 33 8 Wr)&&(d8 rh 25769836544 35299459072 mq 0 0 4 Wz)))&&((d8 ox 17281846528 42711122112 gm 32 32 10 Xd)&&(d8 np ac4 lr jf 32 35 11 Xf)))&&((d8 np ac4 lr jf 32 32 11 Xg)&&(d8 zk pe aa9 fs 2080 2081 7 Xn))))&&(((((d8 zj 25770102297 35448361056 fx gc 0x8e38e2861 9 Xo)&&(d8 ji ac6 ae8 lm 32 34 7 Xq))&&((d8 jm 17281844480 7806124224 fs iw 0x8a28a3 10 Xr)&&(d8 pf 17181189397 7520997570 fo gh 0x218a28a49269a2 11 Xs)))&&((d8 ac2 17213424640 2415919232 511 0 0 4 Xt)&&(d8 ag6 33555456 273154176 255 0 0 4 Xu)))&&((d8 wx 101721344 273236096 jv iw 0x8e38e1 8 Xv)&&(d8 ag7 33562640 268500994 511 0 0 4 Xx))))&&(((((d8 vr 8590240265 37592109282 gm 32 32 10 Xy)&&(d8 L0 ad0 36507222144 511 0 0 3 Yc))&&((d8 kc ac8 aa8 gl 32 32 9 Ye)&&(d8 mx ty aa6 fs 32 33 9 Yh)))&&((d8 mx ty aa6 fs gh vd 9 Yi)&&(d8 zp 17180921108 40815296674 fs 2080 2275 8 Yj)))&&((d8 oz 8591026944 40813346944 fs ib 0x218a28e3 8 Yq)&&(d8 ab8 17180919040 6447169664 lm 32 32 5 Yu))))=AC:=by decide +kernel
abbrev q39:=G k8
abbrev q3h:=E k8
abbrev q3k:=I k8
abbrev q3o:=F k8
lemma o2:(((((((d8 ll xd ah1 mq jq xf 7 Yw)&&(d8 kn ad6 ae5 gx iz 0x21924924922 9 Yx))&&(d8 ab0 25871556608 6852001792 fs gg 0x9218e19249248e1 9 Yz))&&(d8 pp 8691688192 6579306624 mt ib 0x22824923 9 Zf))&&((((d8 tf 25771157248 7523094720 fo gg 0x9248e28a28a2861 10 Zq)&&(d8 wi 8691908621 7669809154 fz ib 0x21862924 9 Zt))&&(d8 ni ac5 ae1 gl iw 0x922861 9 Zy))&&((d8 aa0 8623532544 38268965056 gl 32 32 9 aA)&&(d8 yx 25771159296 41891352768 jf 32 32 12 aI))))&&((((d8 sd ad8 4429185024 255 0 0 4 aJ)&&(d8 zb pd 40699645952 pt 32 32 10 Nc))&&(d8 af5 af0 971182176 gm gc 0x8e28a38e0 10 Nf))&&((d8 zu ac9 39728664672 fs jq 0x23860 8 Ni)&&(d8 zr ty 39741247584 fo gc 0x8218e38e2 10 Nj))))&&((((d8 ze 25836949248 39594442752 fz jq 0x228a0 8 Oa)&&(d8 vv lu py fx gc uh 10 Ob))&&(d8 we 17181181205 ae8 vi 32 32 6 On))&&((d8 ah9 1352461 2642114 fs ib 0x228a2860 8 Oo)&&(d8 zg ab6 37462147200 gm ib 0x228a2822 9 Pa))))=AC:=by decide +kernel
lemma b8:((((((((i5 gz mm nd fq)&&(i5 iq wh xh mt))&&((i5 gw pd py gl)&&(i5 jo ad7 ae6 lm)))&&((i5 ic tz tb ly)&&(i5 ik rv rp ir)))&&((i5 jj ab7 aa7 gm)&&(i5 kg yv yq fs)))&&(((((i5 ie ab4 ae3 fs)&&(i5 jz tv aa3 fs))&&((i5 iu tk s8 fo)&&(i5 gp uj oo fs)))&&((i5 gf ld kx fx)&&(i5 gk po ta fz)))&&((i5 c9 ip ke fp)&&(i5 ia ps ov fs))))&&(((((i5 jy ai3 xn fo)&&(i5 ko af0 af1 fz))&&((i5 jr ah5 aa2 gl)&&(i5 ga lz kv fo)))&&((i5 gr ae4 yf fz)&&(i5 gv nj nf fu)))&&((i5 gy lg mj fv)&&(i5 im pe td fo))))&&(((((i5 ig pn lr fw)&&(i5 gb li la fw))&&((i5 il tu s4 fo)&&(i5 kd ad9 aa5 fo)))&&((i5 ij sk sn fo)&&(i5 gn ok oj fz)))&&((i5 iv tx s3 jp)&&(i5 ja vb ux fo))))=AC:=by decide +kernel
abbrev q8X:=E b8
abbrev q8Y:=F b8
abbrev zT:=I b8
abbrev qe:=G b8
abbrev qs:=O (I q8X)
abbrev qt:=N (G q8Y)
abbrev qv:=N (E q8X)
abbrev qw:=F q8X
abbrev qx:=N (E zT)
abbrev q11:=N (I q8Y)
abbrev q19:=N (I zT)
abbrev q1k:=O (G q8Y)
abbrev q1C:=O (G qe)
abbrev q1G:=O (I q8Y)
abbrev q1H:=F q8Y
abbrev q1O:=N (I qe)
abbrev q1V:=O (F zT)
abbrev q21:=O (E q8X)
abbrev q22:=N (I q8X)
abbrev q26:=O (E q8Y)
abbrev q2a:=O (E qe)
abbrev q2b:=O (I qe)
abbrev q2d:=O (G zT)
abbrev q2e:=N (F zT)
abbrev q2n:=O qw
abbrev q2z:=N qw
abbrev q2L:=N (G qe)
abbrev q2W:=N (F qe)
abbrev q37:=N (G zT)
abbrev q3c:=O (I zT)
abbrev q3H:=G q8X
abbrev q3J:=N q1H
abbrev q4a:=N (E q8Y)
abbrev q4c:=O q1H
lemma h6:((((i5 gi lf ky fy)&&((i5 iy tw s9 fx)&&(i5 gu lu ng fu)))&&(i5 js wg xg fx))&&((i5 ix tj s7 fv)&&(i5 gj lh kz fq)))=AC:=by decide +kernel
abbrev qy:=N (F h6)
abbrev q1b:=N (E h6)
abbrev q1Z:=G h6
abbrev q2f:=O (E h6)
abbrev q2g:=O (F h6)
lemma f7:((((((((((a9 gz 32 34 13 gW)&&(a9 gz 32 34 13 gX))&&(a9 gz 32 33 13 hM))&&(a9 gz 32 33 13 hP))&&((((a9 iq ib 0x25862865 10 hW)&&(a9 gz 32 34 13 hZ))&&(a9 gw jq xf 9 Qw))&&(a9 gw 32 33 9 Qy)))&&((((a9 gw 32 33 9 Qz)&&(a9 gw gq 0x8a49228e38e2 9 Rb))&&(a9 jo 0 0 5 Rc))&&(a9 gz gg 0x8629249e79e6923 13 Ri)))&&((((a9 ic 32 33 9 Rj)&&(a9 ic 32 33 9 Rk))&&(a9 ic 32 33 9 Rl))&&(a9 ic ib 0x249248a2 9 Rn)))&&(((((((a9 ic 32 33 9 Ro)&&(a9 ik 32 33 11 Rp))&&(a9 ik gh 0x268a29a69269a6 11 Rs))&&(a9 ik 32 33 11 Rt))&&((((a9 jj gh 0x248628a58a4924 10 Rz)&&(a9 ik 32 32 11 Sa))&&(a9 ik 32 33 11 Sb))&&(a9 jj iz 0x228e38e38e4 9 Sc)))&&((((a9 ik gq 0x8649a69a5963 11 Sd)&&(a9 kg ib 0x208a2923 9 Sf))&&(a9 ie 32 32 9 Sh))&&(a9 kg 32 32 9 Si)))&&((((a9 kg 32 32 9 Sj)&&(a9 kg iz 0x248e38e38a1 9 Sl))&&(a9 ie 32 33 9 Sm))&&(a9 ie gc 0x9248a28e4 9 Sn))))&&(((((((a9 jz ib 0x208628a2 8 Sp)&&(a9 iu gg 0x9249248e38e28a2 9 Sq))&&(a9 gz gg 0x8e39248e3924866 13 Sr))&&(a9 gp ib 0x258a48a2 10 Su))&&((((a9 gf 2080 2080 10 Sw)&&(a9 gf 2080 2145 10 Sx))&&(a9 gf iw 0x8a1963 10 Ta))&&(a9 gf 32 32 10 Tb)))&&((((a9 gf 32 32 10 Tc)&&(a9 gf gg 0x8e1961863924922 10 Te))&&(a9 gf 32 32 10 Tf))&&(a9 gf 32 32 10 Tg)))&&((((a9 gf 32 33 10 Th)&&(a9 jz 2080 2210 9 Ti))&&(a9 jz gq 0x9228a48e3923 9 Tj))&&(a9 gf 32 32 10 Tk))))&&(((((((a9 gf 32 33 10 Tl)&&(a9 gf gh 0x24924924862922 10 Tn))&&(a9 gp 32 32 9 Tr))&&(a9 gp 32 33 9 Ts))&&((((a9 gp 32 33 9 Tt)&&(a9 gp 32 32 9 Tu))&&(a9 gp gc 0x9249238e2 9 Tv))&&(a9 gk iw 0x921921 9 Tw)))&&((((a9 gk ib 0x23864924 9 Tz)&&(a9 gk iw 0x924861 9 Ua))&&(a9 gk gc 0x8618e4921 9 Ub))&&(a9 gk iw 0x8e1924 9 Uc)))&&((((a9 c9 gc 0x9a4924923 14 Ud)&&(a9 ia 32 32 9 Uj))&&(a9 ia 32 32 9 Uk))&&(a9 ia 32 32 9 Ul))))=AC:=by decide +kernel
abbrev q1l:=G f7
abbrev q1m:=E f7
abbrev q1o:=I f7
abbrev q1p:=F f7
lemma f8:((((((((((a9 ia 32 32 9 Um)&&(a9 ia gq 0x8639228e38e3 9 Up))&&(a9 jy 2080 2145 10 Uq))&&(a9 jy 32 34 10 Ur))&&((((a9 jy 32 34 10 Us)&&(a9 ko gc 0x8e38a18e2 8 Ut))&&(a9 gp gc 0x8e28a28a1 8 Uu))&&(a9 jy gg 0x861925924963862 10 Uv)))&&((((a9 jy 32 33 10 Uw)&&(a9 jr 2080 2275 8 Ux))&&(a9 jo 0 0 6 Uz))&&(a9 ga gc 0x8e38a2861 10 Va)))&&((((a9 ko ib 0x228628e3 8 Ve)&&(a9 ko 2080 2272 8 Vf))&&(a9 ga iz 0x20861861964 10 Vg))&&(a9 jr jq 0x23863 8 Vh)))&&(((((((a9 gr 32 31 8 Vi)&&(a9 gr 32 31 8 Vj))&&(a9 gr ib 0x228e3921 8 Vk))&&(a9 gr iz 0x229238e28a3 8 Vl))&&((((a9 ga gc 0x8e1861923 10 Vm)&&(a9 ga iz 0x23965864921 10 Vn))&&(a9 ga 32 32 10 Vo))&&(a9 ga 32 34 10 Vp)))&&((((a9 ga 32 34 10 Vq)&&(a9 ga 32 32 10 Vr))&&(a9 ga 32 32 10 Vt))&&(a9 ga 32 32 10 Vu)))&&((((a9 ga gh 0x268639a1965961 10 Vw)&&(a9 jr jq xf 7 Vx))&&(a9 ga af4 af3 10 Vy))&&(a9 gv 2080 2080 11 Wa))))&&(((((((a9 gv 32 33 11 Wc)&&(a9 gv 32 32 11 Wd))&&(a9 gp 32 32 9 We))&&(a9 gp 32 32 9 Wf))&&((((a9 gp gc 0x9238e3861 9 Wh)&&(a9 gp 32 32 9 Wi))&&(a9 gv 2080 2081 11 Wj))&&(a9 gv 2080 2144 11 Wk)))&&((((a9 gv 32 35 11 Wl)&&(a9 gv 32 32 11 Wm))&&(a9 gv 32 33 11 Wn))&&(a9 gv 32 32 11 Wo)))&&((((a9 gy 32 32 11 Wq)&&(a9 gy gh 0x248a49279228a2 11 Ws))&&(a9 gy 32 33 11 Wt))&&(a9 im 2080 2145 8 Wu))))&&(((((((a9 im 0 0 8 Wv)&&(a9 im 32 32 8 Ww))&&(a9 im 32 33 8 Wx))&&(a9 im 2080 2210 8 Wy))&&((((a9 gy gq 0x9a28a4924862 11 Xa)&&(a9 gy gq 0x9229248649e7 11 Xb))&&(a9 gy gg 0x8a48a48678a29a4 11 Xc))&&(a9 ig 2080 2080 11 Xe)))&&((((a9 ig 32 31 11 Xh)&&(a9 ig 2080 2208 11 Xi))&&(a9 ig 2080 2145 11 Xj))&&(a9 ig 2080 2209 11 Xk)))&&((((a9 ig 32 33 11 Xl)&&(a9 ig 32 32 11 Xm))&&(a9 c9 je xq 14 Xp))&&(a9 iq gh 0x238a3965961865 10 Xw))))=AC:=by decide +kernel
abbrev q1q:=G f8
abbrev q1r:=E f8
abbrev q1s:=I f8
abbrev q1t:=F f8
lemma f9:((((((((((a9 gb gg 0x8269629628a59a2 11 Xz)&&(a9 gb 32 34 11 Ya))&&(a9 gb 32 31 11 Yb))&&(a9 gb gh 0x279268a29a69a4 11 Yd))&&((((a9 gb 32 33 11 Yf)&&(a9 gb gq 0x8a58a28e5924 11 Yg))&&(a9 il gc 0x8659638e3 10 Yk))&&(a9 il 32 33 10 Yl)))&&((((a9 ko gc 0x9248a2861 9 Ym)&&(a9 il 32 32 10 Yn))&&(a9 kd 32 32 10 Yo))&&(a9 kd 32 33 10 Yp)))&&((((a9 kd gh 0x259659248e28a1 10 Yr)&&(a9 il 32 34 10 Ys))&&(a9 il iz 0x248e58e5925 10 Yt))&&(a9 c9 je xp 14 Yv)))&&(((((((a9 ij 2080 2145 10 Yy)&&(a9 gn 32 33 9 Za))&&(a9 gn 32 32 9 Zb))&&(a9 gn 32 32 9 Zc))&&((((a9 gn gh vd 9 Zd)&&(a9 ij 2080 2080 10 Ze))&&(a9 ij 32 32 10 Zg))&&(a9 ij 32 32 10 Zh)))&&((((a9 ij 32 33 10 Zi)&&(a9 gn 32 32 9 Zj))&&(a9 gn 32 32 9 Zk))&&(a9 gn gc 0x9249238a1 9 Zl)))&&((((a9 gn iw 0x8228a2 9 Zm)&&(a9 gn iw 0x8228a4 9 Zn))&&(a9 gn gg 0x8a39248e38e3861 9 Zo))&&(a9 ij 32 32 10 Zp))))&&(((((((a9 iu 32 33 10 Zr)&&(a9 jo 0 0 6 Zs))&&(a9 iu 32 32 10 Zu))&&(a9 iu iz 0x259248a28a2 10 Zv))&&((((a9 iu gg 0x9659659248a28a1 10 Zw)&&(a9 c9 0x20820820820820820 0x239249269a38e38e6 14 Zx))&&(a9 iv 32 32 10 Zz))&&(a9 iv 32 32 10 aB)))&&((((a9 iv 32 34 10 aC)&&(a9 iv 32 33 10 aD))&&(a9 iv gh 0x218a59658a3924 10 aE))&&(a9 c9 gg 0x9249a69a49638e3 14 aG)))&&((((a9 jj gg 0x9a69249218618a2 11 aH)&&(a9 ia 32 32 9 aK))&&(a9 ia 32 33 9 aL))&&(a9 ia 32 32 9 aM))))&&(((((((a9 ia gc 0x9238e38a2 9 aO)&&(a9 iq 32 31 9 aP))&&(a9 iq 32 32 9 aQ))&&(a9 ja 32 32 10 aR))&&((((a9 ja 32 32 10 aS)&&(a9 ja 2080 2080 10 aT))&&(a9 ja 2080 2145 10 aU))&&(a9 ja 32 33 10 aV)))&&((((a9 ja 32 32 10 aW)&&(a9 gi 2080 2146 12 Nd))&&(a9 gi 2080 2146 12 Ng))&&(a9 gi 2080 2210 12 Nh)))&&((((a9 gi 2080 2146 12 Nk)&&(a9 gi 32 34 12 Nl))&&(a9 gi 32 34 12 Nm))&&(a9 gi 32 32 12 Nn))))=AC:=by decide +kernel
abbrev q1u:=G f9
abbrev q1v:=E f9
abbrev q1w:=I f9
abbrev q1x:=F f9
lemma g5:((((((((a9 iy ib 0x238e3921 10 No)&&((a9 iy ib 0x21861923 10 Np)&&(a9 iy 32 32 10 Nq)))&&((a9 iy 32 32 10 Nr)&&((a9 iy gc 0x8e3964864 10 Ns)&&(a9 gi 32 33 12 Nt))))&&((a9 gi 32 34 12 Nu)&&((a9 gi 32 34 12 Nv)&&(a9 gi gc 0x8e38e59e7 12 Nw))))&&((((a9 gw iw 0x8628a2 8 Nx)&&(a9 gu 2080 2145 10 Ny))&&(a9 gu 32 32 10 Nz))&&(a9 gu 32 31 10 Oc)))&&(((((a9 gu 32 32 10 Od)&&((a9 gu 2080 2145 10 Oe)&&(a9 gu 32 35 10 Of)))&&((a9 gu 32 35 10 Og)&&((a9 gu 32 32 10 Oh)&&(a9 gu gc 0x8a2923924 10 Oi))))&&((a9 gi gh 0x269a38e39639a1 12 Oj)&&((a9 c9 gq 0x9259618e4924 14 Ok)&&(a9 c9 gh 0x249249659679e5 14 Ol))))&&((((a9 c9 0x820820820820820820 0x9668e39249278e38e4 14 Om)&&(a9 js 32 33 10 Op))&&(a9 js 32 32 10 Oq))&&(a9 js 32 32 10 Os))))&&(((((a9 js gh 0x228a59628a5923 10 Ot)&&((a9 c9 ai6 ai5 14 Ou)&&(a9 ix 2080 2146 10 Ov)))&&((a9 ix 32 32 10 Ow)&&((a9 ix 32 31 10 Ox)&&(a9 ix 32 33 10 Oy))))&&((a9 ix iz 0x249249238e2 10 Oz)&&((a9 gj gq 0x8229e38e38e7 12 Pb)&&(a9 gj 2080 2209 12 Pc))))&&((((a9 gj 2080 2274 12 Pd)&&(a9 gb 32 35 11 Pe))&&(a9 gb 32 33 11 Pf))&&(a9 gb 32 33 11 Pg))))&&(((((a9 gb 32 35 11 Ph)&&((a9 gb 32 35 11 Pi)&&(a9 gb gh 0x259a28a29a2964 11 Pj)))&&((a9 gj 2080 2081 12 Pk)&&((a9 gj 32 34 12 Pl)&&(a9 gj 32 32 12 Pm))))&&((a9 gj 32 35 12 Pn)&&((a9 gj 32 34 12 Po)&&(a9 gj 32 35 12 Pp))))&&((((a9 gj xy xx 12 Pq)&&(a9 gj 32 34 12 Pr))&&(a9 gj 2080 2210 12 Ps))&&(a9 c9 jd ug 14 Pt))))=AC:=by decide +kernel
abbrev q1K:=G g5
abbrev q1L:=E g5
abbrev q1M:=I g5
abbrev q1N:=F g5
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 jt ac7 ae7 mq 0 0 7 [] iW ei)&&(a7 xk 8196 147490 255 0 0 4 [] iX dm))&&(a7 jx 17280540672 6710968320 lm 32 33 6 [] iY dj))&&(a7 rx ac3 7806210048 gl ib 0x228a18e5 10 [] gV ei))&&((((a7 gz mm nd fq 32 34 13 [] gW er)&&(a7 gz mm nd fq 32 34 13 [ff] gX ei))&&(a7 jk 25836945408 vf lm 0 0 5 [] gY a5))&&(a7 pa 8623753728 38279839936 ly jq 0x238a2 8 [] gZ dw)))&&((((a7 kp 100673792 537018496 lm 0 0 6 [] hD dm)&&(a7 md 33595904 134217856 255 0 0 4 [] hE ds))&&(a7 vn 8690600704 41473278080 jv jq 0x23862 8 [] hH dw))&&(a7 rn 8590985984 40813199488 gx 2080 2210 7 [] hI dw)))&&((((a7 gz mm nd fq 32 33 13 [ff,fm] hM dw)&&(a7 gz mm nd fq 32 33 13 [ff,fm,fi] hP dx))&&(a7 ny 17280541952 6710968448 jv iw 0x8e18e2 8 [] hQ eb))&&(a7 nx 17281582336 6715605120 jv 2080 2273 8 [] hU eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 rb 100663316 268435458 255 0 0 4 [] hV dr)&&(a7 iq wh xh mt ib 0x25862865 10 [] hW eb))&&(a7 gz mm nd fq 32 34 13 [ff,fm,fi,fj] hZ eb))&&(a7 lv ac6 5372989504 gx 32 32 7 [] iA dj))&&((((a7 tc 10241 37581099234 0x7ffffff 32 33 6 [] iC dm)&&(a7 vq ad8 39325794336 lm 0 0 4 [] iD a5))&&(a7 oh 32792 939720736 mq 0 0 3 [] Qo a5))&&(a7 ma 67141660 af6 gx 2080 2209 6 [] Qp dq)))&&((((a7 sx 17248292096 40563114048 fs jq 0x218a1 8 [] Qq dl)&&(a7 rk 17179880448 36520525952 vi 32 32 6 [] Qr dj))&&(a7 ss 25769844736 36522622976 vi 32 33 6 [] Qs dl))&&(a7 yz 25770893312 40817606656 0x3ffffffffffff jq 0x21861 8 [] Qt ed)))&&((((a7 kl 17281843200 7806124032 gx gc 0x8e3863863 8 [] Qu dj)&&(a7 gw pd py gl jq xf 9 [] Qw en))&&(a7 jc 8691646464 6579290112 lm 2080 2210 7 [] Qx dw))&&(a7 gw pd py gl 32 33 9 [fh] Qy dw)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 gw pd py gl 32 33 9 [fh,fl] Qz ef)&&(a7 vy 25803358208 2550136832 511 0 0 4 [] Ra dm))&&(a7 jo ad7 ae6 lm 0 0 5 [] Rc a5))&&(a7 oe 265233 12783712 gx 2080 2144 6 [] Rd a5))&&((((a7 lc ab5 vf gx 32 32 6 [] Re a5)&&(a7 zd 25771151104 39743344704 fo iw 0x8e38a0 9 [] Rg dl))&&(a7 ic tz tb ly 32 33 9 [] Rj es))&&(a7 ic tz tb ly 32 33 9 [4032] Rk fc)))&&((((a7 ic tz tb ly 32 33 9 [4032,fr] Rl eh)&&(a7 af2 265216 12582976 511 0 0 4 [] Rm dp))&&(a7 ic tz tb ly 32 33 9 [4032,ft,fr] Ro ei))&&(a7 ik rv rp ir 32 33 11 [] Rp er)))&&((((a7 F2 ad0 36520329344 mq 0 0 4 [] Rq dx)&&(a7 nv 17179878677 7516278978 fs 2080 2274 8 [] Rr ek))&&(a7 ik rv rp ir 32 33 11 [ff,fj] Rt ed))&&(a7 ku ua 35433480288 lm 0 0 5 [] Ru dj)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u7:(((((a7 lc ab5 vf gx 32 33 7 [] Rv ds)&&((a7 wc 17180927232 6447251584 gx jq 0x22861 7 [] Rw ds)&&(a7 lp ua aa9 gx 2080 2144 6 [] Rx dj)))&&((((a7 nr 17213426705 38403047650 gl gq 0x8e28a28638a2 8 [] Ry dj)&&(a7 ik rv rp ir 32 32 11 [ff,fj,fg] Sa dw))&&(a7 ik rv rp ir 32 33 11 [ff,fi,fj,fg] Sb ei))&&(a7 jj ab7 aa7 gm iz 0x228e38e38e4 9 [] Sc dl)))&&((a7 ki ah4 ag0 gx jq 0x23861 8 [] Se dm)&&((a7 kg yv yq fs ib 0x208a2923 9 [] Sf dn)&&(a7 ie ab4 ae3 fs 32 32 9 [fh] Sh em))))&&((((a7 kg yv yq fs 32 32 9 [] Si ev)&&(a7 kg yv yq fs 32 32 9 [63] Sj en))&&(a7 ob 8691687424 6579306496 jv iw 0x861861 7 [] Sk a5))&&(a7 ie ab4 ae3 fs 32 33 9 [4032,ft,fh] Sm dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma H4:((((a7 jz tv aa3 fs ib 0x208628a2 8 [] Sp a5)&&((a7 iu tk s8 fo gg 0x9249248e38e28a2 9 [] Sq dl)&&(a7 ag2 101754624 409550976 fz ib 0x218a0923 9 [] Sv dm)))&&((a7 gf ld kx fx 2080 2080 10 [] Sw du)&&(a7 gf ld kx fx 2080 2145 10 [fh] Sx ds)))&&((a7 yy 25870508032 41741926400 0x3fffffffffffff 2080 2144 8 [] Sy dn)&&(a7 ki ah4 ag0 gx iw 0x8a2861 7 [] Sz dq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 gf ld kx fx iw 0x8a1963 10 [4032,fh] Ta dy)&&(a7 gf ld kx fx 32 32 10 [4032,fh,fg] Tb dn))&&(a7 gf ld kx fx 32 32 10 [4032,ft,fh] Tc ed))&&(a7 rl 8690641664 41473425536 fz iw 0x8a1860 8 [] Td dq))&&((((a7 gf ld kx fx 32 32 10 [4032,ft,fh,fg] Tf dl)&&(a7 gf ld kx fx 32 32 10 [4032,ft,fh,fl,fg] Tg dt))&&(a7 gf ld kx fx 32 33 10 [4032,ft,fh,fl,fk,fg] Th dk))&&(a7 jz tv aa3 fs 2080 2210 9 [] Ti fa)))&&((((a7 gf ld kx fx 32 32 10 [4032,ft,fh,fl,fk,fi,fg] Tk dj)&&(a7 gf ld kx fx 32 33 10 [4032,ft,fh,fl,fk,fi,fj,fg] Tl dm))&&(a7 ll xd ah1 mq 0 0 5 [] Tm a5))&&(a7 pu 43529 135394 jv jq 0x228e3 8 [] Tq ef)))&&((((a7 gp uj oo fs 32 32 9 [] Tr ef)&&(a7 gp uj oo fs 32 33 9 [fi] Ts dy))&&(a7 gp uj oo fs 32 33 9 [fi,fg] Tt eu))&&(a7 gp uj oo fs 32 32 9 [ff,fi,fg] Tu eh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 yc 3089 822083680 lm 0 0 5 [] Tx el)&&(a7 jg ua 36255563872 gx 32 33 7 [] Ty el))&&(a7 gk po ta fz gc 0x8618e4921 9 [63,4032,fh] Ub dx))&&(a7 vs 2308 40802189474 mq 0 0 3 [] Ue a5))&&((((a7 mv 25836945436 39594442784 fs gc 0x8228e38a1 7 [] Uf a5)&&(a7 zi 25769836569 36389982240 gl jq xf 6 [] Ug dq))&&(a7 ia ps ov fs 32 32 9 [] Uj dy))&&(a7 ia ps ov fs 32 32 9 [] Uk ds)))&&((((a7 ia ps ov fs 32 32 9 [4032,ft] Ul ec)&&(a7 ia ps ov fs 32 32 9 [63,4032,ft] Um eg))&&(a7 wp 67144460 671236128 gx 32 32 5 [] Un a5))&&(a7 uv xd 151015616 jv jq 0x21860 6 [] Uo a5)))&&((((a7 jy ai3 xn fo 2080 2145 10 [] Uq dv)&&(a7 jy ai3 xn fo 32 34 10 [fr] Ur ec))&&(a7 jy ai3 xn fo 32 34 10 [63,4032,fr] Us dy))&&(a7 ko af0 af1 fz gc 0x8e38a18e2 8 [] Ut dq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 jy ai3 xn fo 32 33 10 [63,fr] Uw dz)&&(a7 jr ah5 aa2 gl 2080 2275 8 [] Ux du))&&(a7 nt 25770098713 1080102912 gx 2080 2208 7 [] Uy dp))&&(a7 jo ad7 ae6 lm 0 0 6 [] Uz du))&&((((a7 ga lz kv fo gc 0x8e38a2861 10 [] Va du)&&(a7 jt ac7 ae7 mq 2080 2080 5 [] Vb dj))&&(a7 me 17180929280 40815509632 gl ib 0x218a28e2 8 [] Vc dj))&&(a7 ma 67141660 af6 gx 32 32 5 [] Vd a5)))&&((((a7 ko af0 af1 fz 2080 2272 8 [] Vf dk)&&(a7 ga lz kv fo iz 0x20861861964 10 [] Vg ds))&&(a7 jr ah5 aa2 gl jq 0x23863 8 [] Vh dq))&&(a7 gr ae4 yf fz 32 31 8 [] Vi dk)))&&((((a7 gr ae4 yf fz 32 31 8 [fi] Vj dt)&&(a7 ga lz kv fo 32 32 10 [] Vo dz))&&(a7 ga lz kv fo 32 34 10 [4032] Vp ec))&&(a7 ga lz kv fo 32 34 10 [63,4032] Vq eg)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a7 ga lz kv fo 32 32 10 [63,4032,fh,ff,fg] Vr dt)&&(a7 kc ac8 aa8 gl gc 0x8229248a2 9 [] Vs dm))&&(a7 ga lz kv fo 32 32 10 [63,4032,fh,ff,fk,fg] Vt dm))&&(a7 ga lz kv fo 32 32 10 [63,4032,fh,ff,fm,fk,fg] Vu dk))&&((((a7 ae2 261 7516192962 mq 0 0 3 [] Vv a5)&&(a7 jr ah5 aa2 gl jq xf 7 [] Vx a5))&&(a7 zn tv 42698232000 jp 32 32 10 [] Vz dj))&&(a7 gv nj nf fu 2080 2080 11 [] Wa dj)))&&((((a7 kt 25770102272 35448361024 fs gc 0x8a28a2922 9 [] Wb dp)&&(a7 gv nj nf fu 32 33 11 [fj] Wc eu))&&(a7 gv nj nf fu 32 32 11 [ft,fj] Wd dp))&&(a7 gp uj oo fs 32 32 9 [4032,ft] We ev)))&&((((a7 gp uj oo fs 32 32 9 [63,4032,ft] Wf ew)&&(a7 pu 43529 135394 jv jq 0x21861 7 [] Wg dk))&&(a7 gp uj oo fs 32 32 9 [ft] Wi ea))&&(a7 gv nj nf fu 2080 2081 11 [ff,fj] Wj dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a7 gv nj nf fu 2080 2144 11 [ff,fk,fj] Wk dm)&&(a7 gv nj nf fu 32 35 11 [ff,fm,fk,fj] Wl dy))&&(a7 gv nj nf fu 32 32 11 [ft,ff,fm,fk,fj] Wm dq))&&(a7 gv nj nf fu 32 33 11 [ff,fm,fk,fj,fg] Wn dn))&&((((a7 gv nj nf fu 32 32 11 [ft,ff,fm,fk,fj,fg] Wo a5)&&(a7 zq po 40550748256 gm 32 32 10 [] Wp dr))&&(a7 gy lg mj fv 32 32 11 [] Wq ec))&&(a7 oy 17248288789 40563114016 fs 32 33 8 [] Wr dl)))&&((((a7 gy lg mj fv 32 33 11 [63,fh] Wt dz)&&(a7 im pe td fo 2080 2145 8 [] Wu dj))&&(a7 im pe td fo 0 0 8 [fj] Wv dp))&&(a7 im pe td fo 32 32 8 [ff,fj] Ww dk)))&&((((a7 im pe td fo 32 33 8 [ff,fi,fj] Wx du)&&(a7 im pe td fo 2080 2210 8 [fh,ff,fi,fj] Wy a5))&&(a7 rh 25769836544 35299459072 mq 0 0 4 [] Wz ed))&&(a7 ox 17281846528 42711122112 gm 32 32 10 [] Xd dp)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a7 ig pn lr fw 2080 2080 11 [] Xe dp)&&(a7 np ac4 lr jf 32 35 11 [] Xf ep))&&(a7 np ac4 lr jf 32 32 11 [fr] Xg dq))&&(a7 ig pn lr fw 32 31 11 [ff] Xh dq))&&((((a7 ig pn lr fw 2080 2208 11 [ff,fg] Xi dm)&&(a7 ig pn lr fw 2080 2145 11 [ff,fm,fg] Xj dt))&&(a7 ig pn lr fw 2080 2209 11 [ff,fm,fk,fg] Xk dj))&&(a7 ig pn lr fw 32 33 11 [ff,fm,fk,fj,fg] Xl dv)))&&((((a7 ig pn lr fw 32 32 11 [fr,ff,fm,fk,fj,fg] Xm a5)&&(a7 zk pe aa9 fs 2080 2081 7 [] Xn dn))&&(a7 zj 25770102297 35448361056 fx gc 0x8e38e2861 9 [] Xo dn))&&(a7 ji ac6 ae8 lm 32 34 7 [] Xq ej)))&&((((a7 jm 17281844480 7806124224 fs iw 0x8a28a3 10 [] Xr ej)&&(a7 ac2 17213424640 2415919232 511 0 0 4 [] Xt du))&&(a7 ag6 33555456 273154176 255 0 0 4 [] Xu du))&&(a7 wx 101721344 273236096 jv iw 0x8e38e1 8 [] Xv et)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a7 ag7 33562640 268500994 511 0 0 4 [] Xx dr)&&(a7 vr 8590240265 37592109282 gm 32 32 10 [] Xy ds))&&(a7 gb li la fw 32 34 11 [63] Ya el))&&(a7 gb li la fw 32 31 11 [63,fh] Yb em))&&((((a7 L0 ad0 36507222144 511 0 0 3 [] Yc dx)&&(a7 kc ac8 aa8 gl 32 32 9 [] Ye dn))&&(a7 gb li la fw 32 33 11 [63,4032,fh,fl] Yf fa))&&(a7 mx ty aa6 fs 32 33 9 [] Yh ej)))&&((((a7 zp 17180921108 40815296674 fs 2080 2275 8 [] Yj ej)&&(a7 il tu s4 fo 32 33 10 [fr] Yl eo))&&(a7 ko af0 af1 fz gc 0x9248a2861 9 [] Ym dp))&&(a7 il tu s4 fo 32 32 10 [63,fr] Yn el)))&&((((a7 kd ad9 aa5 fo 32 32 10 [] Yo dz)&&(a7 kd ad9 aa5 fo 32 33 10 [fg] Yp es))&&(a7 oz 8591026944 40813346944 fs ib 0x218a28e3 8 [] Yq dk))&&(a7 il tu s4 fo 32 34 10 [63,4032,fr,fh] Ys dx)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a7 ab8 17180919040 6447169664 lm 32 32 5 [] Yu dj)&&(a7 ll xd ah1 mq jq xf 7 [] Yw ea))&&(a7 ij sk sn fo 2080 2145 10 [] Yy dp))&&(a7 gn ok oj fz 32 33 9 [] Za ea))&&((((a7 gn ok oj fz 32 32 9 [4032] Zb en)&&(a7 gn ok oj fz 32 32 9 [4032,fh] Zc ew))&&(a7 gn ok oj fz gh vd 9 [4032,fr,fh] Zd dk))&&(a7 ij sk sn fo 2080 2080 10 [ff] Ze dm)))&&((((a7 pp 8691688192 6579306624 mt ib 0x22824923 9 [] Zf dk)&&(a7 ij sk sn fo 32 32 10 [ff,fm] Zg dt))&&(a7 ij sk sn fo 32 32 10 [ff,fm,fk] Zh dk))&&(a7 ij sk sn fo 32 33 10 [ff,fm,fk,fi] Zi dl)))&&((((a7 gn ok oj fz 32 32 9 [] Zj dp)&&(a7 gn ok oj fz 32 32 9 [] Zk dt))&&(a7 gn ok oj fz iw 0x8228a2 9 [] Zm dn))&&(a7 gn ok oj fz iw 0x8228a4 9 [] Zn dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a7 ij sk sn fo 32 32 10 [fl,ff,fm,fk,fi] Zp a5)&&(a7 tf 25771157248 7523094720 fo gg 0x9248e28a28a2861 10 [] Zq dk))&&(a7 iu tk s8 fo 32 33 10 [] Zr ew))&&(a7 jo ad7 ae6 lm 0 0 6 [] Zs ee))&&((((a7 wi 8691908621 7669809154 fz ib 0x21862924 9 [] Zt ee)&&(a7 iu tk s8 fo 32 32 10 [fr] Zu ea))&&(a7 iu tk s8 fo iz 0x259248a28a2 10 [4032,fr] Zv dw))&&(a7 ni ac5 ae1 gl iw 0x922861 9 [] Zy ek)))&&((((a7 iv tx s3 jp 32 32 10 [] Zz ek)&&(a7 aa0 8623532544 38268965056 gl 32 32 9 [] aA eh))&&(a7 iv tx s3 jp 32 32 10 [4032] aB fb))&&(a7 iv tx s3 jp 32 34 10 [4032,fr] aC eb)))&&((((a7 iv tx s3 jp 32 33 10 [4032,fr,fl] aD ey)&&(a7 yx 25771159296 41891352768 jf 32 32 12 [] aI dp))&&(a7 sd ad8 4429185024 255 0 0 4 [] aJ du))&&(a7 ia ps ov fs 32 32 9 [fg] aK eh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 ia ps ov fs 32 33 9 [fm,fg] aL ef)&&(a7 ia ps ov fs 32 32 9 [fm,fi,fg] aM ey))&&(a7 iq wh xh mt 32 31 9 [] aP em))&&(a7 iq wh xh mt 32 32 9 [4032] aQ dj))&&((((a7 ja vb ux fo 32 32 10 [] aR dp)&&(a7 ja vb ux fo 32 32 10 [ff] aS dm))&&(a7 ja vb ux fo 2080 2080 10 [ff,fm] aT dk))&&(a7 ja vb ux fo 2080 2145 10 [ff,fm,fi] aU dt)))&&((((a7 ja vb ux fo 32 33 10 [ff,fm,fk,fi] aV dr)&&(a7 ja vb ux fo 32 32 10 [63,ff,fm,fk,fi] aW a5))&&(a7 zb pd 40699645952 pt 32 32 10 [] Nc dk))&&(a7 gi lf ky fy 2080 2146 12 [] Nd dk)))&&((((a7 gi lf ky fy 2080 2146 12 [fi] Ng dp)&&(a7 gi lf ky fy 2080 2210 12 [ff,fi] Nh dt))&&(a7 zu ac9 39728664672 fs jq 0x23860 8 [] Ni dj))&&(a7 gi lf ky fy 2080 2146 12 [ff,fk,fi] Nk dj)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 gi lf ky fy 32 34 12 [ff,fk,fi,fj] Nl dr)&&(a7 gi lf ky fy 32 34 12 [63,ff,fk,fi,fj] Nm dv))&&(a7 gi lf ky fy 32 32 12 [63,fr,ff,fk,fi,fj] Nn dq))&&(a7 iy tw s9 fx ib 0x238e3921 10 [] No er))&&((((a7 iy tw s9 fx 32 32 10 [ff,fg] Nq eb)&&(a7 iy tw s9 fx 32 32 10 [ff,fk,fg] Nr dx))&&(a7 gi lf ky fy 32 33 12 [63,fr,ff,fk,fi,fj,fg] Nt dn))&&(a7 gi lf ky fy 32 34 12 [63,ft,fr,ff,fk,fi,fj,fg] Nu dl)))&&((((a7 gi lf ky fy 32 34 12 [63,ft,fr,fl,ff,fk,fi,fj,fg] Nv ds)&&(a7 gw pd py gl iw 0x8628a2 8 [] Nx dn))&&(a7 gu lu ng fu 2080 2145 10 [] Ny du))&&(a7 gu lu ng fu 32 32 10 [fh] Nz dv)))&&((((a7 ze 25836949248 39594442752 fz jq 0x228a0 8 [] Oa ds)&&(a7 vv lu py fx gc uh 10 [] Ob dr))&&(a7 gu lu ng fu 32 31 10 [fr,fh] Oc dr))&&(a7 gu lu ng fu 32 32 10 [63,fr,fh] Od dl)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 gu lu ng fu 2080 2145 10 [63,fr,fh,fl] Oe dn)&&(a7 gu lu ng fu 32 35 10 [63,ft,fr,fh,fl] Of dp))&&(a7 gu lu ng fu 32 35 10 [63,ft,fr,fh,fl,ff] Og dj))&&(a7 gu lu ng fu 32 32 10 [63,ft,fr,fh,fl,ff,fj] Oh dq))&&((((a7 we 17181181205 ae8 vi 32 32 6 [] On a5)&&(a7 ah9 1352461 2642114 fs ib 0x228a2860 8 [] Oo a5))&&(a7 js wg xg fx 32 33 10 [] Op ez))&&(a7 js wg xg fx 32 32 10 [fm] Oq ex)))&&((((a7 js wg xg fx 32 32 10 [ff,fm] Os ee)&&(a7 ix tj s7 fv 2080 2146 10 [] Ov dr))&&(a7 ix tj s7 fv 32 32 10 [63] Ow dl))&&(a7 ix tj s7 fv 32 31 10 [63,fl] Ox ds)))&&((((a7 ix tj s7 fv 32 33 10 [63,4032,fl] Oy dv)&&(a7 zg ab6 37462147200 gm ib 0x228a2822 9 [] Pa dj))&&(a7 gj lh kz fq gq 0x8229e38e38e7 12 [] Pb dj))&&(a7 gj lh kz fq 2080 2209 12 [fj] Pc dk)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u6:(((((a7 gj lh kz fq 2080 2274 12 [fi,fj] Pd dp)&&((a7 gb li la fw 32 35 11 [] Pe ec)&&(a7 gb li la fw 32 33 11 [63] Pf dz)))&&((((a7 gb li la fw 32 33 11 [63,4032] Pg ed)&&(a7 gb li la fw 32 35 11 [63,4032,fl] Ph eg))&&(a7 gb li la fw 32 35 11 [63,4032,fh,fl] Pi dy))&&(a7 gj lh kz fq 2080 2081 12 [ff,fi,fj] Pk dq)))&&((a7 gj lh kz fq 32 34 12 [ff,fm,fi,fj,fg] Pl ds)&&((a7 gj lh kz fq 32 32 12 [4032,ff,fm,fi,fj,fg] Pm dl)&&(a7 gj lh kz fq 32 35 12 [4032,fl,ff,fm,fi,fj,fg] Pn dv))))&&((((a7 gj lh kz fq 32 34 12 [63,4032,fr,fl,ff,fm,fi,fj,fg] Po dn)&&(a7 gj lh kz fq 32 35 12 [63,4032,ft,fr,fl,ff,fm,fi,fj,fg] Pp du))&&(a7 gj lh kz fq 32 34 12 [4032,fr,fl,ff,fm,fi,fj,fg] Pr dr))&&(a7 gj lh kz fq 2080 2210 12 [ff,fi,fj,fg] Ps dm)))=AC:=by decide +kernel
lemma s0:U jt ei 7:=d9 (O (G q2H)) a6 (G (G q8))
lemma s1:U jt eb 7:=a3 (O (G q2I)) s0
lemma g9:U ac1 ei 7:=a3 (N (G q2I)) s1
lemma N5:U xk dm 4:=d9 (N (G q2H)) a6 (E (G q8))
lemma Ca:U my dm 4:=a3 (O (E q2I)) N5
lemma E9:U kq dj 4:=a3 (N (E q2I)) Ca
lemma iZ:U kq dm 4:=a3 (O (I q2I)) E9
lemma N6:U jx dj 6:=d9 (O (E q2H)) (H E9 a6) (I (G q8))
lemma Kd:U jc dk 6:=a3 (N (I q2I)) N6
lemma H8:U jb dj 6:=a3 (O (F q2I)) Kd
lemma Bk:U jb dl 6:=a3 (N (F q2I)) H8
lemma Jh:U jx dl 6:=a3 (O (G q2J)) Bk
lemma Ji:U wu dt 4:=a3 (N (G q2J)) N5
lemma Jj:U ah8 dk 4:=a3 (O (E q2J)) Ji
lemma Jk:U ae9 du 4:=a3 (N (E q2J)) Jj
lemma T4:U ut dr 4:=a3 (O (I q2J)) Jk
lemma H5:U ns dj 4:=a3 (N (I q2J)) T4
lemma M9:U ph dj 4:=a3 (O (F q2J)) H5
lemma Jl:U pg dj 4:=a3 (N (F q2J)) M9
set_option maxHeartbeats 0 in
lemma q8Q:a7 mn 17281589248 6715686912 gx iw 0x8e3861 8 [] gU dj=AC:=by decide +kernel
lemma iE:U mn dj 8:=d9 (N (E q2H)) (H N6 (H H8 (H E9 (H Jl a6)))) q8Q
lemma Bl:U ml dv 8:=a3 (O (G q2o)) iE
lemma iF:U kk dv 8:=a3 (N (G q2o)) Bl
lemma Jm:U oq dv 8:=a3 (O (E q2o)) iF
lemma Bm:U ol dv 8:=a3 (N (E q2o)) Jm
lemma Jn:U rc dn 8:=a3 (O (I q2o)) Bm
lemma Jo:U sv dn 8:=a3 (N (I q2o)) Jn
lemma Bn:U kl dl 8:=a3 (O (F q2o)) Jo
lemma Bo:U rx ei 10:=d9 (O (I q2H)) (H (c5 (N (F q2o)) iZ) (H (c5 (O (G q2p)) Jh) (H (c5 (O (G q2p)) Bn) (H g9 (H s0 a6))))) (F (G q8))
lemma iG:U nh er 10:=a3 (N (G q2p)) Bo
lemma Bp:U uf dl 4:=a3 (O (E q2p)) T4
lemma y9:d0 jk 5:=n2 (N (I q2H)) a6 (I (E q8))
lemma Jp:d0 jc 5:=d6 (a3 (N (E q2p)) (b7 y9))
lemma T5:d0 ur 5:=d6 (a3 (O (I q2p)) (b7 Jp))
lemma iH:d0 10119552 5:=d6 (a3 (N (I q2p)) (b7 T5))
lemma N0:d0 vh 5:=d6 (a3 (O (F q2p)) (b7 iH))
lemma E6:d0 ou 5:=d6 (a3 (N (F q2p)) (b7 N0))
lemma T6:d0 ul 5:=d6 (a3 (O (G q2q)) (b7 E6))
lemma B1:d0 ln 5:=d6 (a3 (N (G q2q)) (b7 T6))
lemma C6:d0 mi 5:=d6 (a3 (O (E q2q)) (b7 B1))
lemma x6:d0 jh 5:=d6 (a3 (N (E q2q)) (b7 B1))
lemma N1:d0 lq 5:=d6 (a3 (O (I q2q)) (b7 x6))
lemma iI:U pa dw 8:=d9 (O (F q2H)) (H (a8 3551 C6) (H (a8 3551 N1) (H (c5 q1i Bp) a6))) (F (E q8))
lemma Bq:U ud dk 4:=a3 (N (F q2q)) M9
lemma H6:U kp dm 6:=d9 (N (F q2H)) a6 (G (I q8))
lemma iJ:U ot dm 6:=a3 (O (G q29)) H6
lemma iK:U sp dp 6:=a3 (N (G q29)) iJ
lemma iL:U pr dk 6:=a3 (O (E q29)) iK
lemma Br:U lk dk 6:=a3 (N (E q29)) iL
lemma Jq:U md ds 4:=d9 (O (G q2K)) a6 (E (I q8))
lemma T7:U jl dj 4:=a3 (O (I q29)) Jq
lemma Jr:U kf dv 4:=a3 (N (I q29)) T7
lemma T8:U kf dl 4:=a3 (O (F q29)) Jr
lemma Js:U od dl 4:=a3 (N (F q29)) T8
lemma iM:U vn dw 8:=d9 (N (G q2K)) (H (a8 3551 C6) (H (c5 qk Br) (H (c5 q1i Js) a6))) (I (I q8))
lemma Bs:U s2 dw 8:=a3 (N (G q2r)) iM
lemma Bt:U rn dw 7:=d9 (O (E q2K)) (H (c5 qk Bq) (H (c5 q1i T8) a6)) (F (I q8))
lemma Jt:U vo dw 7:=a3 (O (E q2r)) Bt
lemma T9:U sc dl 8:=a3 (N (E q2r)) Bn
set_option maxHeartbeats 0 in
lemma q8R:a7 sy 8691911424 42574807232 gm gh 0x269a28e39228a2 11 [] hJ dw=AC:=by decide +kernel
lemma Ju:U sy dw 11:=d9 (N (E q2K)) (H (c5 q1i T9) (H iM (H Bs (H (c5 qk Br) (H Bt (H Jt (H iI (H (c5 qk Bq) (H (c5 qk (a3 (O (F q2q)) Bp)) a6))))))))) q8R
lemma iN:U ox dx 11:=a3 (O (I q2r)) Ju
lemma iO:U ac0 dl 4:=a3 (N (I q2r)) T4
lemma Bu:d0 xm 5:=d6 (a3 (O (F q2r)) (b7 N0))
lemma N2:d0 se 5:=d6 (a3 (N (F q2r)) (b7 Bu))
lemma C7:d0 mo 5:=d6 (a3 (O (G q2s)) (b7 N2))
lemma iP:U ny eb 8:=d9 (O (I q2K)) (H (a8 3807 C7) (H (c5 q16 (a3 (N (G q2s)) Js)) (H (c5 q16 Jh) (H (c5 q16 iO) a6)))) (I (F q8))
lemma Jv:U jn dl 4:=a3 (N (E q2s)) T8
lemma Jw:U nx eb 8:=d9 (N (I q2K)) (H (c5 q16 Bk) (H (c5 q16 Jv) a6)) (F (F q8))
lemma N3:U rb dr 4:=d9 (O (F q2K)) a6 (G (G q9))
lemma Bv:U xe dm 4:=a3 (O (I q2s)) N3
lemma N4:U wv dj 4:=a3 (N (I q2s)) Bv
lemma Jx:U ai4 dp 4:=a3 (O (F q2s)) N4
lemma Bw:U tn dp 4:=a3 (N (F q2s)) Jx
lemma iQ:U tn dk 4:=a3 (O (G q2t)) Bw
lemma B2:U km dj 4:=a3 (N (G q2t)) iQ
lemma E7:U jn dj 4:=a3 (O (E q2t)) B2
lemma iR:U jn dt 4:=a3 (N (E q2t)) E7
lemma iS:U iq eb 10:=d9 (b4 q2L (G (E q1l))) (H (c5 (O (I q2t)) iR) (H iP (H s1 (H Jw (H (c5 q16 iO) a6))))) (E (G q9))
lemma x7:d0 ii 5:=d6 (a3 (N (I q2t)) (b7 B1))
lemma Bx:U ji dj 6:=a3 (O (F q2t)) H6
lemma By:U lv dj 7:=d9 (N (F q2K)) (H Bx a6) (F (G q9))
lemma Jy:U nn dl 7:=a3 (O (G q3K)) (a3 (N (F q2t)) By)
set_option maxHeartbeats 0 in
lemma q8S:a7 kj ab6 37446942848 fz iw 0x8638e3 9 [] iB ed=AC:=by decide +kernel
lemma Bz:U kj ed 9:=d9 (O (G q2M)) (H (a8 2015 C6) (H (a8 2015 B1) (H (a8 2015 x7) (H (c5 q8V Jy) a6)))) q8S
lemma iT:U 145600 dm 4:=a3 (O (E q3K)) N5
lemma Jz:U tc dm 6:=d9 (N (G q2M)) (H iT a6) (G (E q9))
lemma iU:U rr dq 6:=a3 (N (E q3K)) Jz
lemma iV:d0 vq 4:=n2 (O (E q2M)) a6 (E (E q9))
lemma Ka:d0 yg 4:=d6 (a3 (O (I q3K)) (b7 iV))
lemma H7:d0 xj 4:=d6 (a3 (N (I q3K)) (b7 Ka))
lemma Kb:d0 yh 4:=d6 (a3 (O (F q3K)) (b7 H7))
lemma E8:d0 os 4:=d6 (a3 (N (F q3K)) (b7 Kb))
lemma E3:d0 oh 3:=n2 (N (E q2M)) a6 (I (E q9))
lemma K7:U ma dq 6:=d9 (O (I q2M)) (H (a8 2047 E8) (H (a8 2047 E3) a6)) (F (E q9))
lemma K8:U mf dq 6:=a3 (O (G q2N)) K7
lemma Q8:U ro dl 6:=a3 (N (G q2N)) K8
lemma Fc:U jc dl 6:=a3 (O (E q2N)) Bk
lemma K9:U lj dl 6:=a3 (N (E q2N)) Fc
lemma Fd:U sx dl 8:=d9 (N (I q2M)) (H K9 (H (a8 4063 x6) (H Q8 a6))) (G (I q9))
lemma aX:U L7 dl 8:=a3 (O (I q2N)) Fd
lemma Y8:U rk dj 6:=d9 (O (F q2M)) (H (a8 3071 x7) a6) (E (I q9))
lemma aY:U af7 dj 6:=a3 (N (I q2N)) Y8
lemma aZ:U ab3 dk 6:=a3 (O (F q2N)) aY
lemma Q9:U rg dl 6:=a3 (N (F q2N)) aZ
lemma R0:U rq dq 6:=a3 (O (G q2O)) iU
lemma Fe:U vj dl 6:=a3 (N (G q2O)) R0
lemma L1:U jl dl 4:=a3 (O (E q2O)) Bv
lemma Ff:U ss dl 6:=d9 (N (F q2M)) (H L1 a6) (I (I q9))
lemma Y9:U ju dk 6:=a3 (N (E q2O)) Kd
lemma Fg:U lj dj 6:=a3 (O (I q2O)) Y9
lemma Z0:U ts dj 4:=a3 (N (I q2O)) N5
lemma Z1:U tr dj 4:=a3 (O (F q2O)) H5
lemma Fh:U kl dj 8:=d9 (N (G q2P)) (H M9 (H H8 (H Z0 (H Fg (H Z1 (H Jl a6)))))) (G (F q9))
lemma Fi:U kk dp 8:=a3 (N (F q2O)) Fh
lemma R1:U ry dn 8:=a3 (O (G q2Q)) Fi
lemma Fj:U pl dl 4:=a3 (O (E q2Q)) T4
lemma bA:U zy dl 6:=a3 (N (E q2Q)) R0
set_option maxHeartbeats 0 in
lemma wZ:a7 zm ac3 42711339008 pt gq 0x8618e39638e3 10 [] Qv dl=AC:=by decide +kernel
lemma bB:U zf dl 6:=a3 (N (I q2Q)) Q9
lemma Z2:U kh dk 6:=a3 (O (F q2Q)) Y9
lemma H1:U jw dp 6:=a3 (N (F q2Q)) Fg
lemma Fk:U jk du 6:=a3 (O (G q2u)) H1
lemma Fl:U jc dw 7:=d9 (N (E q2P)) (H (c5 qk Bq) (H (c5 q1i Bp) a6)) (I (F q9))
lemma bC:U ju dw 7:=a3 (N (E q2u)) Fl
lemma bD:U kh ef 7:=a3 (O (I q2u)) bC
lemma bE:U vy dm 4:=d9 (O (I q2P)) a6 (E (G r3))
lemma bF:U ad2 dk 4:=a3 (N (I q2u)) bE
lemma L2:d0 pc 5:=d6 (a3 (O (F q2u)) (b7 y9))
lemma Fm:U yn dk 4:=a3 (N (F q2u)) M9
lemma L4:d0 wz 5:=d6 (a3 (O (G q2h)) (b7 N0))
lemma A7:d0 kr 5:=d6 (a3 (N (G q2h)) (b7 L4))
lemma R2:d0 re 5:=d6 (a3 (O (E q2h)) (b7 A7))
lemma L5:d0 jw 5:=d6 (a3 (N (E q2h)) (b7 R2))
set_option maxHeartbeats 0 in
lemma xA:a7 gw pd py gl gq 0x8a49228e38e2 9 [ft,fh,fl] Rb dk=AC:=by decide +kernel
lemma bG:U gw dk 9:=i6 (c4 fh (O q1e) (b6 (b4 q2a (I (E q1l))) (H (c5 (N (G q2u)) Z2) (H (c5 (O (E q2u)) Fk) (H (c5 (N (G q2u)) Y9) a6))) (E (F q9))) (c0 q3T (c4 fl (O (F q2h)) (b6 (b4 q2a (F (E q1l))) (H bC a6) (F (F q9))) (c0 (N (F q2h)) (c4 ft (O (I q2h)) (b6 (b4 q2a (G (I q1l))) (H bD a6) (G (G r3))) (c0 (N (I q2h)) (b6 (b4 q2a (E (I q1l))) (H Y9 (H (a8 3583 L5) (H (a8 3583 y9) (H (a8 3583 L2) (H Z2 (H Fm (H bF (H aZ a6)))))))) xA)))))))
lemma R3:U gw dl 9:=a3 (O (E q4d)) bG
lemma bH:U ju dl 6:=a3 (N (E q4d)) Fc
lemma R4:d0 jo 5:=n2 (b4 (N (E qe)) (I (I q1l))) a6 (I (G r3))
lemma L6:d0 kp 5:=d6 (a3 (O (I q4d)) (b7 R4))
lemma Fn:d0 yu 5:=d6 (a3 (N (I q4d)) (b7 L6))
lemma H2:d0 so 5:=d6 (a3 (N (F q4d)) (b7 Fn))
lemma H3:d0 oe 6:=n2 (N (I q2P)) (H H2 (H H7 a6)) (F (G r3))
lemma Fo:d0 sh 6:=d6 (a3 (O (G q2R)) (b7 H3))
lemma Fp:d0 lv 6:=d6 (a3 (N (G q2R)) (b7 Fo))
lemma Z3:d0 tm 6:=d6 (a3 (O (E q2R)) (b7 Fp))
lemma Fq:d0 lc 6:=n2 (O (F q2P)) (H y9 a6) (G (E r3))
lemma bI:d0 nl 6:=d6 (a3 (O (I q2R)) (b7 Fq))
lemma Fr:d0 191406 6:=d6 (a3 (N (I q2R)) (b7 bI))
lemma Fs:d0 wt 5:=d6 (a3 (N (F q2R)) (b7 T5))
set_option maxHeartbeats 0 in
lemma xB:a7 yj 101982229 290017282 fz gc uh 8 [] Rf a5=AC:=by decide +kernel
lemma bJ:d0 yj 8:=n2 (N (F q2P)) (H (d6 (a3 (N (E q2R)) (b7 Z3))) (H (d6 (a3 (O (F q2R)) (b7 Fr))) (H T5 (H (d6 (a3 (O (F q4d)) (b7 R4))) (H Fn (H Fs a6)))))) xB
lemma C4:d0 kj 8:=d6 (a3 (O (G q3L)) (b7 bJ))
lemma Z4:d0 tg 8:=d6 (a3 (N (G q3L)) (b7 C4))
set_option maxHeartbeats 0 in
lemma xC:a7 za 25838259968 40699646016 fu gg 0x862922921964925 11 [] Rh dl=AC:=by decide +kernel
abbrev wM:=l5 gz mm Ri ed
abbrev wP:=u5 gz mm nd fq gg
abbrev Ew:=u4 fq gg 0x8629249e79e6923 13 [ff,fm,fk,fi,fj] gz wM
abbrev Q7:=Ew.flatMap (fun s=>t6 gz fq gg 12 (AC,s))
abbrev Q3:=P9 gz mm nd fq gg 12
set_option maxHeartbeats 0 in
lemma oX:(Q7.take 9).all (Q3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oY:((Q7.drop 9).take 6).all (Q3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oZ:((Q7.drop 15).take 1).all (Q3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pA:(Q7.drop 16).all (Q3)=AC:=by decide +kernel
lemma qL:Q7.all (Q3)=AC:=U1 oX (C8 oY (C8 oZ pA))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xD:Ew.all (wP 13)=AC:=N7 gz mm nd fq gg 10 Ew (by decide +kernel) qL
lemma Z5:U um eg 7:=a3 (O (I q3L)) s1
lemma Ft:U um ec 7:=a3 (N (I q3L)) Z5
lemma Fu:U xl ec 7:=a3 (O (F q3L)) Ft
lemma L8:U ii dm 6:=a3 (N (G q2S)) N6
lemma bK:U af2 dp 4:=d9 (O (E q2T)) a6 (E (I r3))
lemma bM:U rz dm 4:=a3 (O (E q2S)) Ca
set_option maxHeartbeats 0 in
lemma xE:a7 ic tz tb ly ib 0x249248a2 9 [4032,ft,fr,fl] Rn dm=AC:=by decide +kernel
lemma R5:U ic dm 9:=i6 (c4 4032 (O (E q2v)) (b6 (b4 q2b (G (F q1l))) (H (a3 (N (E q3L)) s1) a6) (I (E r3))) (c0 q1y (c4 fr (O (G q2v)) (b6 (b4 q2b (E (F q1l))) (H (a3 (N (F q3L)) Fu) a6) (F (E r3))) (c0 (N (G q2v)) (c4 ft (O (F q2S)) (b6 (b4 q2b (I (F q1l))) (H (a3 (O (G q2S)) bD) a6) (G (I r3))) (c0 (N (F q2S)) (c4 fl (O (I q2S)) (b6 (b4 q2b (G (G q1m))) (H g9 a6) (I (I r3))) (c0 (N (I q2S)) (b6 (b4 q2b (F (F q1l))) (H L8 (H (a3 (N (E q2S)) Jz) (H Ca (H iT (H bM a6))))) xE)))))))))
lemma bN:U ic dp 9:=a3 (O (I q2v)) R5
lemma bO:U rj dp 9:=a3 (N (I q2v)) bN
lemma bP:U my dj 4:=a3 (N (F q2v)) E9
lemma Z6:U nz dj 6:=a3 (O (G q1X)) Bx
lemma R6:U ru dl 6:=a3 (N (G q1X)) Z6
lemma Z7:U ve ds 4:=a3 (N (E q1X)) N5
lemma xF:a7 ik rv rp ir gh 0x268a29a69269a6 11 [ff] Rs dx=AC:=by decide +kernel
lemma bQ:U aa1 dk 4:=a3 (O (G q2U)) Jj
lemma bS:U 798912 dn 4:=a3 (N (G q2U)) Jk
lemma A8:U ku dj 5:=d9 (N (I q2T)) a6 (F (F r3))
lemma Fv:U vk ds 5:=a3 (O (E q2U)) A8
lemma bT:U ag3 ds 5:=a3 (N (E q2U)) Fv
lemma Z8:U lc ds 7:=d9 (O (F q2T)) (H bT a6) (O (G u7))
lemma R7:U rs dk 7:=a3 (O (I q2U)) Z8
lemma Z9:U su dk 7:=a3 (N (I q2U)) R7
lemma bU:U wc ds 7:=d9 (N (F q2T)) (H (a8 4093 C7) (H (a8 4093 N2) (H Z7 a6))) (O (N (G u7)))
lemma R8:U rc dj 7:=a3 (O (F q2U)) bU
lemma Aa:U ol dk 7:=a3 (N (F q2U)) R8
lemma bV:U oq dk 7:=a3 (O (G q2w)) Aa
lemma Ab:U kk dk 7:=a3 (N (G q2w)) Aa
lemma Ac:d0 wy 5:=d6 (a3 (O (E q2w)) (b7 T5))
lemma Ad:U lp dj 6:=d9 (O (G q2V)) (H A8 (H (a8 3071 H7) a6)) (N (N (G u7)))
lemma R9:U jg dj 6:=a3 (N (E q2w)) Ad
lemma Ae:d0 tq 5:=d6 (a3 (O (I q2w)) (b7 T5))
lemma Fw:U nr dj 8:=d9 (N (G q2V)) (H A8 (H (a8 3071 B1) (H H5 (H R9 (H (a8 3071 Ac) (H (a8 3071 T6) (H (a8 3071 Ae) (H Z1 a6)))))))) (G (E u7))
lemma bW:U mz dk 8:=a3 (N (I q2w)) Fw
set_option maxHeartbeats 0 in
lemma xG:a7 jj ab7 aa7 gm gh 0x248628a58a4924 10 [] Rz dk=AC:=by decide +kernel
lemma Fx:U jj dk 10:=d9 (b4 (O (F qe)) (G (E q1m))) (H (a8 3583 L5) (H (a8 3583 R2) (H (a8 3583 A7) (H Z9 (H bQ (H bV (H Ab (H bW (H (a8 3583 N1) a6))))))))) xG
lemma Fy:d0 wl 5:=d6 (a3 (O (F q2w)) (b7 L4))
lemma bX:U jj dl 9:=d9 (b4 (O (F qe)) (F (E q1m))) (H L1 (H (a8 4063 Fy) (H (a8 4063 N1) (H (a8 4063 L5) (H (a8 4063 x6) (H (a8 4063 x7) (H bA a6))))))) (F (E u7))
set_option maxHeartbeats 0 in
lemma xH:a7 ik rv rp ir gq 0x8649a69a5963 11 [ff,fm,fi,fj,fg] Sd dl=AC:=by decide +kernel
lemma bY:U ik dl 11:=i6 (c4 ff q3U (b6 (b4 q1O (E (G q1m))) (H (c5 (O (F q2v)) bO) a6) (F (I r3))) (c0 q13 (c4 fj q3V (b6 (b4 q1O (I (G q1m))) (H (c5 q2x L1) (H (c5 q8U bP) (H (c5 q8U Z1) (H (c5 q2x R6) (H (d9 (N (E q2T)) a6 (G (F r3))) (H (c5 q8U Z0) (H (a3 (O (E q1X)) iI) (H (a3 (N (I q1X)) (d9 (O (I q2T)) (H (a8 3837 Bu) (H (c5 q3W Z7) a6)) (E (F r3)))) (H (c5 q2x Fj) a6))))))))) xF) (c0 (O (F q1n)) (c4 fg q3X (b6 (b4 q1O (F (G q1m))) (H Bz a6) (I (F r3))) (c0 (O (I q1n)) (c4 fi (N (G q1n)) (b6 (b4 q1O (E (E q1m))) (H (c5 qk Fx) a6) (E (E u7))) (c0 (O (E q1n)) (c4 fm (N (F q2w)) (b6 (b4 q1O (I (E q1m))) (H (c5 (N (F q2o)) R5) a6) (I (E u7))) (c0 (O (G q1n)) (b6 (b4 q1O (G (I q1m))) (H Jy (H (a8 4063 L5) (H (a8 4063 x6) (H Bp (H Fj (H L1 (H R6 (H bX a6)))))))) xH)))))))))))
lemma Fz:U 45067 dn 4:=a3 (N (G q3M)) Bw
lemma bZ:U rf dn 6:=a3 (O (E q3M)) H6
lemma Ga:U vg dn 6:=a3 (N (E q3M)) bH
lemma Gb:U kh dn 6:=a3 (O (I q3M)) Ga
lemma cA:U ki dm 8:=d9 (O (E q2V)) (H H6 (H iJ (H (a3 (N (I q3M)) Jx) a6))) (O (I u7))
lemma Gc:U lx dm 8:=a3 (O (F q3M)) cA
lemma cB:U nm dn 8:=a3 (N (F q3M)) Gc
lemma Gd:U ie du 9:=a3 (N (G q2i)) (d9 (b4 q2W (E (I q1m))) (H (a8 4091 Fn) (H Fz (H Gb (H bZ (H (a3 (O (G q2i)) cB) a6))))) (O (N (I u7))))
lemma Af:U ue dk 5:=a3 (N (E q2i)) A8
lemma E4:U ms dk 4:=a3 (O (I q2i)) B2
lemma cC:U od dk 4:=a3 (N (I q2i)) E4
lemma Ge:U md dk 4:=a3 (O (F q2i)) E4
lemma xI:a7 kn ad6 ae5 gx gc 0x8e38628e1 8 [] Sg dk=AC:=by decide +kernel
lemma Gf:U kn dk 8:=d9 (N (E q2V)) (H Br (H E4 (H Af (H iL (H cC (H Ge a6)))))) xI
lemma Gg:U nm dt 8:=a3 (N (F q2i)) Gf
lemma Gh:U si dt 8:=a3 (O (G q3N)) Gg
lemma Gi:U ra dr 8:=a3 (N (G q3N)) Gh
lemma Gj:U lx ds 8:=a3 (O (E q3N)) Gi
lemma Gk:U yk dr 8:=a3 (O (I q3N)) Gi
lemma cD:U uu en 8:=a3 (O (F q3N)) iP
lemma L9:d0 rf 5:=d6 (a3 (N (F q3N)) (b7 H2))
lemma S2:d0 uw 5:=d6 (a3 (O (G q4e)) (b7 L9))
lemma Gl:d0 yp 5:=d6 (a3 (N (G q4e)) (b7 x6))
lemma cE:d0 3727374 5:=d6 (a3 (O (E q4e)) (b7 L9))
lemma Ag:d0 uc 5:=d6 (a3 (N (E q4e)) (b7 Fy))
lemma cF:d0 pr 5:=d6 (a3 (O (I q4e)) (b7 R4))
lemma M0:d0 ob 7:=n2 (O (I q2V)) (H Ag (H Jp (H S2 (H cF a6)))) (I (F u7))
lemma Ah:d0 xc 7:=d6 (a3 (N (I q4e)) (b7 M0))
set_option maxHeartbeats 0 in
lemma xJ:a7 kg yv yq fs iz 0x248e38e38a1 9 [63,fh] Sl dk=AC:=by decide +kernel
lemma Gm:U kg dk 9:=i6 (c4 63 (N q1P) (b6 (b4 q2W (F (I q1m))) (H (c5 (N (I q3N)) Gk) a6) (G (F u7))) (c0 q1Q (c4 fh (O q1e) (b6 (b4 q2W (G (F q1m))) (H cD a6) (E (F u7))) (c0 (O q1P) (b6 (b4 q2W (E (F q1m))) (H (a8 3583 Ah) (H Z2 (H (a8 3583 L9) (H (a8 3583 S2) (H (a8 3583 cE) (H (a8 3583 Gl) (H Fm a6))))))) xJ)))))
lemma cG:U ie dt 9:=a3 (N (G qr)) Gm
lemma cH:U ie dn 9:=a3 (O (E qr)) cG
set_option maxHeartbeats 0 in
lemma xK:a7 ie ab4 ae3 fs gc 0x9248a28e4 9 [4032,ft,fh,fl] Sn dj=AC:=by decide +kernel
lemma cI:U ie dj 9:=i6 (c4 fh q2X (o8 [] (c5 q3Y Gd)) (c0 q3T (c4 4032 q2c (b6 (b4 (O q3H) (I (I q1m))) (H (c5 q1z Gj) a6) (N (N (I u7)))) (c0 (O (E qz)) (c4 ft (N (F qr)) (o8 [4032,fh] (c5 q2Y cH)) (c0 (O (G qz)) (c4 fl q2Z (b6 (b4 (O q3H) (I (F q1m))) (H (a3 (O (I qr)) Fl) a6) (F (F u7))) (c0 (O (F qr)) (b6 (b4 (O q3H) (F (F q1m))) (H B2 (H (a8 3071 y9) (H N6 (H Z6 (H T7 (H E9 a6)))))) xK)))))))))
lemma cJ:U ie dl 9:=a3 (O (I qz)) cI
lemma Gn:d0 sp 5:=d6 (a3 (N (I qz)) (b7 H2))
lemma Ai:d0 ji 5:=d6 (a3 (O (F qz)) (b7 Gn))
lemma cK:d0 vg 5:=d6 (a3 (N (F qz)) (b7 L4))
set_option maxHeartbeats 0 in
lemma xL:a7 ni ac5 ae1 gl gc uh 8 [] So a5=AC:=by decide +kernel
lemma Go:d0 ni 8:=n2 (N (I q2V)) (H Z3 (H Fp (H C7 (H N2 (H Ai (H cK a6)))))) xL
lemma Aj:d0 s5 6:=d6 (a3 (O (G q20)) (b7 Fo))
lemma cL:d0 ny 7:=d6 (a3 (N (G q20)) (b7 M0))
lemma cM:d0 jz 8:=n2 (b4 (N q3H) (G (G q1o))) (H B1 (H L6 (H x7 (H Aj (H cL a6))))) (G H4)
lemma cN:d0 ad1 8:=d6 (a3 (O (E q20)) (b7 cM))
lemma cO:d0 ab2 4:=d6 (a3 (N (E q20)) (b7 E8))
lemma cP:d0 6923904 4:=d6 (a3 (O (I q20)) (b7 cO))
lemma cQ:d0 11184768 4:=d6 (a3 (N (I q20)) (b7 cP))
lemma cR:U iu dl 9:=d9 (b4 q21 (E (G q1o))) (H Q9 (H Fe (H Ff (H (a8 4063 x7) (H (a8 4063 C7) (H (a8 4063 Ag) (H L1 (H Jv (H T8 (H (a8 4063 cQ) a6)))))))))) (O (E H4))
set_option maxHeartbeats 0 in
lemma xM:a7 gz mm nd fq gg 0x8e39248e3924866 13 [ff,fm,fk,fi,fj,fg] Sr dl=AC:=by decide +kernel
lemma cS:U gz dl 13:=i6 (c4 ff q3U (b6 (b4 q1C (G (G q1l))) (H iG a6) (G (E q8))) (c0 q13 (c4 fm (N (F q2w)) (b6 (b4 q1C (E (G q1l))) (H Bo a6) (E (E q8))) (c0 q3Z (c4 fi (N (G q1n)) (b6 (b4 q1C (I (G q1l))) (H Ju a6) (G (F q8))) (c0 (O (E q1F)) (c4 fj q3V (b6 (b4 q1C (F (G q1l))) (H iN a6) (E (F q8))) (c0 (N (G q1F)) (c4 fk (N (F q20)) (b6 (b4 q1C (E (E q1l))) (H iS a6) (I (G q9))) (c0 (O (G q1F)) (c4 fg q3X (b6 (b4 q1C (F (I q1l))) (H Bz (H (c5 q8V T9) (H (c5 q14 iU) (H (a8 2015 x6) (H (a8 2015 N1) (H (a8 2015 x7) (H (c5 q8V aX) (H (d9 (O (G q2P)) (H (c5 q8V Fe) (H (c5 q8V Q9) (H (c5 q8V Ff) a6))) (F (I q9))) (H (c5 q8V (d9 (O (E q2P)) (H K9 (H Jh (H Fe (H Fj (H Bk (H bA (H (a3 (N (G q2Q)) R1) (H Bn a6)))))))) wZ)) (H (c5 q8V (d9 (N (G q2T)) (H (a8 4063 x6) (H bB (H Q9 (H (a8 4063 N1) (H R3 (H K9 (H Fd (H bH (H (a3 (O (I q2Q)) aX) (H (d9 (O (G q2T)) (H (a8 4063 Z4) (H Q9 (H (a8 4063 N1) (H (a8 4063 x6) a6)))) (E (E r3))) a6)))))))))) xC)) a6)))))))))) xD) (c0 (O (F q20)) (b6 (b4 q1C (I (G q1o))) (H Fc (H bY (H T9 (H Bn (H R3 (H cJ (H (a8 4063 Go) (H (a8 4063 cN) (H bX (H cR a6)))))))))) xM)))))))))))))
lemma M1:U xl dy 7:=a3 (N (I q1F)) Z5
lemma Gp:U wn dy 7:=a3 (O (F q1F)) M1
lemma Gq:U xm dn 6:=a3 (N (F q1F)) Ga
lemma cT:U yo dn 6:=a3 (N (G q4f)) L8
set_option maxHeartbeats 0 in
lemma xN:a7 oc 273425 13308130 gl ib 0x238e28e2 10 [] Ss dy=AC:=by decide +kernel
lemma cU:U oc dy 10:=d9 (O (F q2V)) (H Gp (H (a8 2043 H3) (H M1 (H (c5 q10 cT) (H (c5 q10 (a3 (O (G q4f)) Gq)) a6))))) xN
lemma S3:U rd dq 4:=a3 (O (F q4f)) T7
set_option maxHeartbeats 0 in
lemma xO:a7 gp uj oo fs ib 0x258a48a2 10 [] Su dy=AC:=by decide +kernel
lemma cV:U ag1 ep 10:=a3 (O (G q30)) (d9 (b4 qv (F (G q1o))) (H Gp (H M1 (H (a8 2043 A7) (H (c5 q10 (a3 (N (I q4f)) Jy)) (H (c5 q1A S3) a6))))) xO)
lemma Gr:U yw dm 4:=a3 (N (E q30)) Bv
lemma S4:U va dm 4:=a3 (O (I q30)) Gr
lemma cW:d0 3728256 5:=d6 (a3 (N (I q30)) (b7 L9))
lemma cX:U sf dp 7:=a3 (N (F q30)) By
lemma Gs:U ya dp 7:=a3 (O (G q31)) cX
lemma cY:U ki ds 8:=a3 (N (E q31)) Gj
lemma cZ:U ii dn 6:=a3 (O (I q31)) L8
lemma Gt:d0 vu 7:=d6 (a3 (N (I q31)) (b7 M0))
lemma dB:d0 sf 6:=d6 (a3 (O (F q31)) (b7 Z3))
lemma Gu:d0 vm 6:=d6 (a3 (N (F q31)) (b7 dB))
lemma Gv:U ai1 dk 4:=a3 (O (G q2j)) Jr
lemma Gw:U sg dq 4:=a3 (N (G q2j)) Gv
lemma Ak:d0 ot 5:=d6 (a3 (O (E q2j)) (b7 L6))
lemma Al:U ki dq 7:=d9 (N (G q32)) (H (a8 2047 Ak) (H (a8 2047 L6) (H Gw (H S3 a6)))) (N (F H4))
lemma dC:U ah2 dv 4:=a3 (N (E q2j)) N3
lemma Gx:U rd dn 4:=a3 (O (I q2j)) dC
lemma dD:d0 nn 6:=d6 (a3 (N (F q2j)) (b7 Aj))
set_option maxHeartbeats 0 in
lemma xP:a7 gf ld kx fx gg 0x8e1961863924922 10 [4032,ft,fh,fl] Te dq=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma xQ:a7 jz tv aa3 fs gq 0x9228a48e3923 9 [ft] Tj dj=AC:=by decide +kernel
lemma dE:U jz dj 9:=i6 (c4 ft (N (F qr)) (b6 (b4 (N q3H) (E (F q1o))) (H (c5 (N (G qm)) N6) (H (c5 q2Y cZ) a6)) (F (E r4))) (c0 (O (E qm)) (b6 (b4 (N q3H) (I (F q1o))) (H (a8 3071 x7) (H B2 (H (a8 3071 C7) (H (a8 3071 B1) (H H5 (H N6 (H Z6 (H E9 a6)))))))) xQ)))
lemma dF:d0 lk 5:=d6 (a3 (N (E qm)) (b7 R4))
lemma Am:d0 ll 5:=n2 (N (E q32)) a6 (I (I r4))
set_option maxHeartbeats 0 in
lemma xR:a7 gf ld kx fx gh 0x24924924862922 10 [4032,ft,fh,fl,fm,fk,fi,fj,fg] Tn a5=AC:=by decide +kernel
lemma S5:d0 gf 10:=d6 (i6 (c4 fh q1R (b6 (b4 qs (G (E q1o))) (H Gd (H (a3 (O (E q31)) (d9 (N (F q2V)) (H (a8 3967 cW) (H S4 (H Gc (H (a3 (O (F q30)) H8) (H (a3 (N (G q31)) Gs) a6))))) (N (E H4)))) a6)) (O (I H4))) (c0 q3T (c4 4032 q1S (b6 (b4 qs (E (E q1o))) (H Gj (H cY a6)) (N (I H4))) (c0 (O (E qz)) (c4 ft q1T (c4 fg q40 (b6 (b4 qs (I (E q1o))) (H (c5 q10 cZ) (H (c5 q10 Gx) (H (c5 q10 (d9 (O (G q32)) (H (a8 4091 Gt) (H (a8 4091 Gu) a6)) (O (F H4)))) (H (c5 q1A Al) a6)))) (G (G r4))) (c0 (O (F q2j)) (b6 (b4 qs (F (E q1o))) (H cH a6) (E (G r4))))) (c0 (O (G qz)) (c4 fg q1f (c4 fl q33 (b6 (b4 qs (G (I q1o))) (H Bz a6) (I (G r4))) (c0 (O (F qr)) (b6 (b4 qs (E (I q1o))) (H Al (H (a8 2047 y9) (H (a8 2047 x7) (H (a8 2047 C6) (H (a8 2047 dD) (H (a8 2047 C4) (H (a8 2047 cM) (H S3 (H (d9 (O (E q32)) (H Al (H (a8 2047 Aj) (H (a8 2047 Gu) (H (a8 2047 C6) a6)))) (F (G r4))) (H (a8 2047 Gu) a6)))))))))) xP))) (c0 (N (F zV)) (c4 fl q1D (b6 (b4 qs (I (I q1o))) (H cJ a6) (G (E r4))) (c0 (N (I zV)) (c4 fk q17 (b6 (b4 qs (F (I q1o))) (H cG a6) (E (E r4))) (c0 (N (E zV)) (c4 fi q18 (b6 (b4 qs (G (F q1o))) (H Gf a6) (I (E r4))) (c0 (N (G zV)) (c4 fj q1E (b6 (b4 qs (F (F q1o))) (H dE a6) (G (I r4))) (c0 (N (F qm)) (c4 fm q1g (b6 (b4 qs (G (G q1p))) (H Gc a6) (E (I r4))) (c0 (N (I qm)) (b6 (b4 qs (E (G q1p))) (H (b7 cL) (H (b7 y9) (H (b7 Gt) (H (b7 C4) (H (b7 C6) (H (b7 Ak) (H (b7 dF) (H (b7 Am) (H (b7 C7) a6))))))))) xR))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma xS:a7 mg ac9 39728447584 gx 32 33 7 [] To dj=AC:=by decide +kernel
lemma E5:U mg dj 7:=d9 (O (I q32)) (H A8 a6) xS
lemma Gy:U wd dr 7:=a3 (O (I qd)) E5
lemma dG:U zv ds 7:=a3 (N (I qd)) Gy
set_option maxHeartbeats 0 in
lemma xT:a7 mw 17280535828 41607495842 fz gc 0x8618e48e3 9 [] Tp dz=AC:=by decide +kernel
lemma Gz:U mw dz 9:=d9 (N (I q32)) (H (a8 2045 B1) (H (a8 2045 T6) (H (c5 (O (F qd)) Gw) (H (c5 q1h Fv) (H (c5 q1h dG) (H (a3 (N (E qd)) Bt) a6)))))) xT
lemma Ha:U uy dz 9:=a3 (O (G q1J)) Gz
lemma Hb:U 170601 dk 5:=a3 (N (G q1J)) A8
lemma dH:U pu ef 8:=d9 (O (F q32)) (H (c5 (O (E q1J)) Fz) (H (c5 (O (E q1J)) Gx) (H (c5 (N (E q1J)) Hb) a6))) (F (I r4))
lemma dI:a4 gp ef 9 []:=b6 (b4 qv (I (G q1p))) (H dH a6) (G (F r4))
set_option maxHeartbeats 0 in
lemma xU:a7 gp uj oo fs gc 0x9249238e2 9 [ff,fm,fi,fg] Tv dn=AC:=by decide +kernel
lemma An:U gp dn 9:=i6 (c4 fi (N (E q27)) dI (c0 q41 (c4 fg q40 (b6 (b4 qv (F (G q1p))) (H Gp a6) (E (F r4))) (c0 (O (E q27)) (c4 ff (O (G q27)) (b6 (b4 qv (G (E q1p))) (H (a3 (O (I q1J)) s1) a6) (I (F r4))) (c0 (N (G q27)) (c4 fm (O (F q1J)) (b6 (b4 qv (E (E q1p))) (H (a3 (N (I q1J)) Bs) a6) (F (F r4))) (c0 (N (F q1J)) (b6 (b4 qv (I (E q1p))) (H bZ (H (a8 4091 A7) (H (a8 4091 L4) (H Gx (H bS (H Fz a6)))))) xU)))))))))
lemma dJ:U gp ds 9:=a3 (N (I q27)) An
lemma Ao:U tp dj 4:=a3 (O (F q27)) B2
lemma dK:U 3185 dr 4:=a3 (N (F q27)) N4
set_option maxHeartbeats 0 in
lemma xV:a7 gk po ta fz iw 0x921921 9 [] Tw eo=AC:=by decide +kernel
lemma dL:U yc el 5:=d9 (N (F q32)) a6 (G (G r5))
set_option maxHeartbeats 0 in
lemma xW:a7 gk po ta fz ib 0x23864924 9 [63] Tz el=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma xX:a7 gk po ta fz iw 0x924861 9 [63,fh] Ua em=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma xY:a7 gk po ta fz iw 0x8e1924 9 [63,4032,fh,fl] Uc dj=AC:=by decide +kernel
lemma x0:U gk dj 9:=i6 (c4 63 (N q1U) (b6 (b4 q22 (F (E q1p))) (H (c5 (O q42) E5) (H (c5 (O q42) Ao) (H (c5 (N q42) Gy) (H (c5 (N q42) dK) a6)))) xV) (c0 q1Q (c4 fh q2X (b6 (b4 q22 (G (I q1p))) (H (c5 q43 B2) (H (c5 q43 M9) (H (c5 q43 Ao) (H (d9 (O (G q34)) (H dL a6) (E (G r5))) (H dL a6))))) xW) (c0 (O q1P) (c4 4032 q2c (b6 (b4 q22 (E (I q1p))) (H (c5 q1z dG) (H (c5 (O (I q1j)) E5) (H (c5 (O (I q1j)) B2) (H (c5 q1z (a3 (N (E q1j)) S4)) a6)))) xX) (c0 (O q1U) (c4 fl q2Z (b6 (b4 q22 (I (I q1p))) (H (c5 q8U E5) (H (c5 q8U M9) (H (c5 q8U Ao) (H (c5 q8U A8) (H (a3 (N (I q1j)) Jt) (H (a3 (O (F q1j)) Jt) a6)))))) (I (G r5))) (c0 q2y (b6 (b4 q22 (F (I q1p))) (H Ao (H B2 (H E5 (H A8 a6)))) xY)))))))))
lemma Ap:U gr dr 9:=a3 (O (E q4g)) x0
lemma dM:U gr ds 9:=a3 (N (E q4g)) Ap
abbrev Qj:=l5 c9 ip Ud dz
abbrev wQ:=u5 c9 ip ke fp gc
abbrev zM:List g7:=[⟨0,BU 0x9a4924923 (g1 Qj),Qj⟩]
lemma xZ:zM.all (wQ 14)=AC:=by decide +kernel
lemma Aq:d0 te 10:=d6 (a3 (O (F q4g)) (b7 S5))
lemma Ar:d0 wq 8:=d6 (a3 (N (F q4g)) (b7 Go))
lemma M2:d0 oc 8:=d6 (a3 (O (G q35)) (b7 Ar))
lemma Hc:d0 xz 8:=d6 (a3 (N (G q35)) (b7 M2))
lemma Hd:d0 oi 8:=d6 (a3 (O (E q35)) (b7 Hc))
lemma dN:d0 zo 6:=d6 (a3 (N (E q35)) (b7 Z3))
lemma dP:d0 12247086 6:=d6 (a3 (O (I q35)) (b7 dN))
lemma dQ:U jl dm 4:=a3 (N (I q35)) T7
lemma S6:d0 ri 3:=d6 (a3 (N (F q35)) (b7 E3))
lemma He:d0 vl 3:=d6 (a3 (O (G q36)) (b7 S6))
lemma dR:d0 zw 4:=d6 (a3 (N (G q36)) (b7 E8))
lemma As:d0 wr 3:=d6 (a3 (O (E q36)) (b7 E3))
lemma dS:d0 vs 3:=n2 (N (G q34)) a6 (F (G r5))
lemma At:d0 th 6:=d6 (a3 (N (I q36)) (b7 Fq))
lemma Hf:d0 mv 7:=n2 (O (E q34)) (H y9 (H dR (H E3 (H S6 (H E8 (H At a6)))))) (G (E r5))
lemma Hg:U vp dq 6:=a3 (N (F q36)) K8
set_option maxHeartbeats 0 in
lemma yA:a7 ow 25836945437 40684965920 gm ah7 ah6 9 [] Uh dq=AC:=by decide +kernel
lemma S7:U ow dq 9:=d9 (O (I q34)) (H K8 (H (a8 2047 E3) (H (a8 2047 S6) (H (a8 2047 He) (H (a8 2047 (d6 (a3 (N (E q36)) (b7 dS)))) (H (a8 2047 Hf) (H (a8 2047 y9) (H Hg (H (a3 (O (I q36)) K7) (H K7 (H (a8 2047 (d6 (a3 (O (F q36)) (b7 E3)))) (H (d9 (N (E q34)) (H (a8 2047 E3) (H (a8 2047 He) (H (a8 2047 As) a6))) (E (E r5))) (H (a8 2047 dR) (H (a8 2047 As) a6)))))))))))))) yA
set_option maxHeartbeats 0 in
lemma yB:a7 mr 100704268 671236130 jv 0 0 8 [] Ui eg=AC:=by decide +kernel
lemma dT:U mr eg 8:=d9 (N (I q34)) a6 yB
lemma dU:U mr ec 8:=a3 (N (G q3O)) dT
lemma dV:a4 ia dy 9 []:=b6 (b4 q2z (E (F q1p))) (H (a3 (O (E q3O)) dU) a6) (I (E r5))
lemma dW:U ia ds 9:=d9 (b4 q2z (I (F q1p))) (H cY a6) (F (E r5))
lemma Hh:d0 wp 5:=n2 (O (F q34)) (H E8 a6) (I (I r5))
lemma Hi:d0 yr 4:=d6 (a3 (N (E q3O)) (b7 Kb))
lemma Hj:d0 ym 4:=d6 (a3 (O (I q3O)) (b7 Hi))
lemma Au:d0 uv 6:=n2 (N (F q34)) (H Am (H Hj (H Hi a6))) (F (I r5))
lemma dX:d0 mr 6:=d6 (a3 (N (I q3O)) (b7 Au))
set_option maxHeartbeats 0 in
lemma yC:a7 ia ps ov fs gq 0x8639228e38e3 9 [63,4032,ft,fh] Up dq=AC:=by decide +kernel
lemma Av:U 3185 dq 4:=a3 (O (F q15)) Gv
lemma Hk:U 2665 dq 4:=a3 (N (F q15)) Av
lemma dY:U ko dq 8:=d9 (b4 q37 (E (E q1q))) (H (a8 2047 A7) (H (a8 2047 H7) (H (a8 2047 H3) (H (a8 2047 H2) (H Av (H Hk a6)))))) (F (F r5))
lemma dZ:d0 15445690 7:=d6 (a3 (O (G q2A)) (b7 Hf))
lemma S8:d0 rm 6:=d6 (a3 (N (G q2A)) (b7 Aj))
lemma Hl:d0 uz 6:=d6 (a3 (O (E q2A)) (b7 S8))
lemma eA:d0 yo 5:=d6 (a3 (N (E q2A)) (b7 x7))
set_option maxHeartbeats 0 in
lemma yD:a7 gp uj oo fs gc 0x8e28a28a1 8 [] Uu a5=AC:=by decide +kernel
lemma S9:d0 gp 8:=n2 (b4 qv (I (E q1q))) (H Hl (H A7 (H L4 (H L9 (H Gn (H cQ a6)))))) yD
set_option maxHeartbeats 0 in
lemma yE:a7 jy ai3 xn fo gg 0x861925924963862 10 [63,4032,ft,fr] Uv dq=AC:=by decide +kernel
lemma eB:U jy dq 10:=i6 (c4 fr (O (G q38)) (o8 [] (c5 (N (I q15)) (d9 (b4 q2d (I (G q1q))) (H Jm (H Bm a6)) (G (F r5))))) (c0 q1B (c4 63 q23 (b6 (b4 q2d (F (G q1q))) (H Fu a6) (E (F r5))) (c0 (N (F q2A)) (c4 4032 q24 (b6 (b4 q2d (G (I q1q))) (H (a3 (N (I q2A)) Bs) a6) (G (G r6))) (c0 (O (F q2A)) (c4 ft q25 (b6 (b4 q2d (G (E q1q))) (H M1 a6) (I (F r5))) (c0 (O (I q2A)) (b6 (b4 q2d (F (E q1q))) (H (a8 2047 dZ) (H (a8 2047 M2) (H (a8 2047 Hl) (H Hk (H (a8 2047 eA) (H (a8 2047 Gn) (H S3 (H (a8 2047 A7) (H (a8 2047 S9) (H dY a6)))))))))) yE)))))))))
lemma eC:U jr du 8:=d9 (b4 (O (E zT)) (E (I q1q))) (H Jk (H (a3 (N (E q38)) N3) a6)) (E (G r6))
lemma Hm:U nt dp 7:=d9 (O (G q39)) (H H1 (H Bw a6)) (I (G r6))
lemma eD:U jo du 6:=d9 (b4 (N (E qe)) (I (I q1q))) a6 (F (G r6))
lemma Aw:U xb ds 4:=a3 (N (F q38)) N3
lemma eE:U jt dj 5:=d9 (N (G q39)) (H E9 (H Jl a6)) (E (E r6))
lemma Ax:U me dj 8:=d9 (O (E q39)) (H eE (H E7 (H (a8 3071 C7) (H (a8 3071 N2) (H Y8 a6))))) (I (E r6))
set_option maxHeartbeats 0 in
lemma yF:a7 ko af0 af1 fz ib 0x228628e3 8 [] Ve dj=AC:=by decide +kernel
lemma Hn:U ko dj 8:=d9 (b4 q37 (G (F q1q))) (H N4 (H (a8 3071 H7) (H (a8 3071 R2) (H (a8 3071 H3) (H (a8 3071 H2) a6))))) yF
lemma Ho:U xi dk 7:=a3 (N (E q3a)) E5
lemma eF:U ga ds 10:=d9 (b4 qx (I (F q1q))) (H (a8 4093 E6) (H Aw (H (a3 (O (G q3a)) Ax) (H (a3 (N (G q3a)) Hn) (H (a3 (O (E q3a)) eC) (H (a3 (O (I q3a)) (d9 (b4 q37 (E (F q1q))) (H Ho (H Jj a6)) (G (I r6)))) (H (a3 (N (I q3a)) x0) a6))))))) (E (I r6))
lemma eG:U 2405 dq 4:=a3 (N (F q3a)) Av
lemma eH:U jr dq 8:=d9 (b4 (O (E zT)) (F (F q1q))) (H eG (H R0 (H Gw a6))) (I (I r6))
lemma Hp:U mh dl 8:=a3 (O (G q3b)) dY
lemma eI:U gr dt 9:=a3 (O (E q3b)) Ap
lemma Hq:U lp dn 6:=a3 (N (E q3b)) Q8
lemma Ay:U jg du 6:=a3 (O (I q3b)) Hq
lemma Hr:U ye du 6:=a3 (N (I q3b)) Ay
lemma eJ:U ag9 du 4:=a3 (O (F q3b)) T7
lemma Hs:d0 yd 5:=d6 (a3 (O (G q3P)) (b7 Hh))
set_option maxHeartbeats 0 in
lemma yG:a7 gr ae4 yf fz ib 0x228e3921 8 [] Vk du=AC:=by decide +kernel
lemma Ht:U gr du 8:=d9 (b4 q3c (I (G q1r))) (H Hr (H (a8 4079 As) (H eJ (H (a3 (N (F q3b)) Jr) (H (a8 4079 Hs) a6))))) yG
lemma eK:U gr dq 8:=a3 (O (E q3P)) Ht
lemma eL:d0 187245 5:=d6 (a3 (O (I q3P)) (b7 Hs))
set_option maxHeartbeats 0 in
lemma yH:a7 gr ae4 yf fz iz 0x229238e28a3 8 [ff,fk,fi,fg] Vl a5=AC:=by decide +kernel
lemma T0:d0 gr 8:=d6 (i6 (c4 fi q18 (b6 (b4 q3c (G (G q1r))) (H (Kc (by decide) ((a3 (N (G q3b)) x0))) a6) (F (I r6))) (c0 q41 (c4 fk q17 (b6 (b4 q3c (E (G q1r))) (H (Kc (by decide) (eI)) a6) (G (F r6))) (c0 (O (G q3d)) (c4 fg q1f (o8 [fk,fi] eK) (c0 (N (F q3P)) (c4 ff q90 (o8 [fk,fi,fg] (a3 (N (E q3P)) Ht)) (c0 (O (F q3P)) (b6 (b4 q3c (F (G q1r))) (H (b7 E8) (H (b7 Hh) (H (b7 eL) (H (b7 Ka) (H (b7 Hj) (H (b7 As) (H (b7 Hs) a6))))))) yH))))))))))
lemma A9:d0 it 8:=d6 (a3 (N (G q3d)) (b7 T0))
set_option maxHeartbeats 0 in
lemma yI:a7 ga lz kv fo gc 0x8e1861923 10 [63,4032,fh] Vm ed=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma yJ:a7 ga lz kv fo iz 0x23965864921 10 [63,4032,fh,fl] Vn dq=AC:=by decide +kernel
lemma eM:a4 ga dq 10 [63,4032,fh]:=c4 fl q33 (b6 (b4 qx (G (E q1r))) (H (c5 q14 Hg) (H (a8 2015 C6) (H (a8 2015 A9) (H (c5 q14 eH) (H (c5 q8V Hp) (H (c5 q14 R0) a6)))))) yI) (c0 q2y (b6 (b4 qx (E (E q1r))) (H eH (H (a8 2047 C6) (H (a8 2047 E6) (H (a8 2047 A9) (H Hk (H eG (H (a8 2047 S8) a6))))))) yJ))
lemma eN:U it dt 9:=a3 (O (F q3d)) x0
lemma Hu:U oq dp 8:=a3 (O (G q3e)) Fi
lemma eO:U kc dm 9:=d9 (O (I q39)) (H Jz (H L8 (H bM (H Ca (H (a3 (N (F q3d)) L8) (H (a3 (N (G q3e)) Hu) a6)))))) (E (G r7))
lemma Hv:U pb dm 9:=a3 (O (E q3e)) eO
lemma Hw:U it dk 9:=a3 (N (E q3e)) x0
lemma Hx:d0 vt 4:=d6 (a3 (N (I q3e)) (b7 H7))
set_option maxHeartbeats 0 in
lemma yK:a7 ga lz kv fo gh 0x268639a1965961 10 [63,4032,fh,ff,fm,fk,fi,fg] Vw dl=AC:=by decide +kernel
lemma eP:d0 ah0 5:=d6 (a3 (O (G q3f)) (b7 Ac))
lemma eQ:d0 ad3 5:=d6 (a3 (N (G q3f)) (b7 eP))
lemma eR:d0 ae0 4:=d6 (a3 (O (E q3f)) (b7 Kb))
lemma eS:d0 aa4 4:=d6 (a3 (N (E q3f)) (b7 cP))
set_option maxHeartbeats 0 in
lemma yL:a7 ga lz kv fo af4 af3 10 [63,4032,fh,fl,ff,fm,fk,fi,fg] Vy a5=AC:=by decide +kernel
lemma eT:d0 ga 10:=d6 (i6 (c4 fh q1R (b6 (b4 qx (F (I q1q))) (H (a3 (O (E q38)) Jn) (H eC (H (a3 (O (I q38)) Hm) (H (a3 (N (I q38)) Hm) (H eD (H (a3 (O (F q38)) eD) a6)))))) (G (E r6))) (c0 q3T (c4 4032 q1S (o8 [fh] eF) (c0 (O (E qz)) (c4 63 q1c (o8 [4032,fh] (a3 (O (F q3a)) eF)) (c0 (O (I q3Q)) (c4 fg q1f eM (c0 (O (E q3Q)) (c4 ff q90 (o8 [63,4032,fh,fg] (a3 (N (I q3d)) (i6 (c4 4032 q24 (b6 (b4 qx (I (E q1r))) (H (a3 (O (E q3d)) Ha) a6) (E (F r6))) (c0 q1y (c4 63 q23 (b6 (b4 qx (F (E q1r))) (H Ft a6) (I (F r6))) (c0 (O (I q3d)) (c4 fh q1Y (b6 (b4 qx (G (I q1r))) (H Z5 a6) (F (F r6))) (c0 (N (E q3d)) eM))))))))) (c0 (N (G q3Q)) (c4 fk q17 (b6 (b4 qx (E (I q1r))) (H eN a6) (G (G r7))) (c0 (O (G q3Q)) (c4 fm q1g (b6 (b4 qx (I (I q1r))) (H Hv a6) (I (G r7))) (c0 (N (F q3f)) (c4 fi q18 (b6 (b4 qx (F (I q1r))) (H Hw a6) (F (G r7))) (c0 (O (F q3f)) (c4 fl q1D (b6 (b4 qx (G (F q1r))) (H (a8 4063 A9) (H (a8 4063 Hx) (H Js (H (a3 (O (F q3e)) T8) (H Hp (H (a8 4063 dS) (H (a3 (O (I q3e)) Ay) (H (a3 (N (F q3e)) Hp) (H (a8 4063 (n2 (N (I q39)) a6 (G (E r7)))) a6))))))))) yK) (c0 (N (I q3f)) (b6 (b4 qx (I (F q1r))) (H (b7 A9) (H (b7 (n2 (b4 (O (E zT)) (E (F q1r))) (H eS (H Hx (H eR a6))) (E (E r7)))) (H (b7 S8) (H (b7 bI) (H (b7 (d6 (a3 (O (I q3f)) (b7 S8)))) (H (b7 C6) (H (b7 E6) (H (b7 dF) (H (b7 eP) (H (b7 R4) (H (b7 eQ) (H (b7 Hx) (H (b7 Ka) (H (b7 eR) (H (b7 eS) a6))))))))))))))) yL))))))))))))))))))))
lemma x5:d0 nq 10:=d6 (a3 (N (I q3Q)) (b7 eT))
lemma Az:U jh dp 6:=a3 (O (F q3Q)) L8
lemma eU:U lq dp 6:=a3 (N (F q3Q)) Az
lemma Hy:U vz dp 4:=a3 (O (G q3g)) bF
lemma Hz:U kr dp 6:=a3 (N (G q3g)) Az
lemma Ia:U re dp 6:=a3 (O (E q3g)) H1
lemma Ba:U kt dp 9:=d9 (N (F q39)) (H eU (H Hy (H H1 (H Az (H Hz (H Ia a6)))))) (G (I r7))
lemma Ib:U nv dn 9:=a3 (N (E q3g)) Ba
lemma eV:U pu ea 8:=a3 (N (F q3g)) dH
lemma Ic:U 45771 dk 5:=a3 (O (E q1I)) A8
lemma eW:U 174762 dk 5:=a3 (N (E q1I)) Ic
set_option maxHeartbeats 0 in
lemma yM:a7 gp uj oo fs gc 0x9238e3861 9 [63,4032,ft,fr] Wh dk=AC:=by decide +kernel
lemma Id:U gp dk 9:=i6 (c4 ft (O (I q2h)) dI (c0 (O (E qm)) (c4 4032 q44 (b6 (b4 qv (E (E q1s))) (H eV a6) (I (F r7))) (c0 (N (E q15)) (c4 63 (N q1P) (b6 (b4 qv (I (G q1s))) (H (a3 (O (G q1I)) eV) a6) (F (I r7))) (c0 (N (G q15)) (c4 fr q45 (b6 (b4 qv (F (G q1s))) (H (c5 q46 Bm) a6) (G (F r7))) (c0 (N (I q1I)) (b6 (b4 qv (G (E q1s))) (H Aa (H (d9 (O (G q3h)) (H Hb (H Ic (H eW a6))) (E (F r7))) (H Hb (H Ic (H eW (H iQ a6)))))) yM)))))))))
lemma eX:U ks dk 9:=a3 (N (F q1I)) Id
lemma eY:d0 gv 11:=d6 (i6 (c4 fj q1E (b6 (b4 q19 (F (F q1r))) (H (a8 3071 x5) (H (d9 (O (F q39)) (H dE a6) (I (E r7))) a6)) (F (E r7))) (c0 q47 (c4 ff q90 (c4 ft (N (I q3g)) (b6 (b4 q19 (G (G q1s))) (H (c5 (O (I q3g)) Ib) a6) (E (I r7))) (c0 (O (F q3g)) (b6 (b4 q19 (E (G q1s))) (H (a8 4031 x5) a6) (I (I r7))))) (c0 (O (F q28)) (c4 fk q17 (b6 (b4 q19 (I (E q1s))) (H (a3 (O (G q28)) eX) (H (a8 3839 x5) a6)) (F (F r7))) (c0 (N (I q28)) (c4 fm q1g (b6 (b4 q19 (F (E q1s))) (H (a8 3967 x5) (H eO a6)) (G (G r8))) (c0 (O (I q28)) (c4 fg q1f (c4 ft q25 (b6 (b4 q19 (G (I q1s))) (H M1 a6) (E (G r8))) (c0 (N (G q28)) (b6 (b4 q19 (E (I q1s))) (H (a8 2047 x5) a6) (I (G r8))))) (c0 (N (E q28)) (c4 ft q1T (b6 (b4 q19 (I (I q1s))) (H Ib a6) (F (G r8))) (c0 (O (E q28)) (b6 (b4 q19 (F (I q1s))) (H (b7 x5) a6) (G (E r8))))))))))))))))
lemma C5:d0 gk 8:=d6 (a3 (N (E q4h)) (b7 A9))
lemma eZ:U oy dl 8:=d9 (O (E q3h)) (H K9 a6) (F (E r8))
lemma fB:U af8 dn 8:=a3 (O (I q4h)) eZ
lemma fC:U mv du 8:=a3 (N (I q4h)) fB
set_option maxHeartbeats 0 in
lemma yN:a7 gy lg mj fv gh 0x248a49279228a2 11 [63] Ws eg=AC:=by decide +kernel
lemma fD:U gk ds 9:=a3 (O (G q2k)) x0
lemma fE:d0 xi 5:=d6 (a3 (N (G q2k)) (b7 eL))
lemma Bb:d0 im 8:=d6 (i6 (c4 fj q1E (b6 (b4 q2e (F (F q1s))) (H R9 (H Ad a6)) (E (I r8))) (c0 q47 (c4 ff q90 (b6 (b4 q2e (G (G q1t))) a6 (I (I r8))) (c0 (O (F q28)) (c4 fi q18 (b6 (b4 q2e (E (G q1t))) (H Ho a6) (F (I r8))) (c0 (N (E q2k)) (c4 fh q1R (b6 (b4 q2e (I (G q1t))) (H Ay a6) (G (F r8))) (c0 (O (E q2k)) (b6 (b4 q2e (F (G q1t))) (H (b7 (d6 (a3 (N (G q3P)) (b7 (n2 (N (E q39)) (H E8 a6) (F (E r6))))))) (H (b7 fE) a6)) (E (F r8))))))))))))
abbrev wN:=l5 gy lg Xa ed
abbrev wR:=u5 gy lg mj fv gq
abbrev Ey:=u4 fv gq 0x9a28a4924862 11 [63,4032,fh] gy wN
abbrev Ep:=Ey.flatMap (fun s=>t6 gy fv gq 10 (AC,s))
abbrev Eg:=P9 gy lg mj fv gq 10
set_option maxHeartbeats 0 in
lemma pB:(Ep.take 16).all (Eg)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pC:(Ep.drop 16).all (Eg)=AC:=by decide +kernel
lemma qM:Ep.all (Eg)=AC:=U1 pB pC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yO:Ey.all (wR 11)=AC:=N7 gy lg mj fv gq 8 Ey (by decide +kernel) qM
abbrev wO:=l5 gy lg Xb dy
abbrev wS:=u5 gy lg mj fv gq
abbrev Ez:=u4 fv gq 0x9229248649e7 11 [63,4032,fh,fl] gy wO
abbrev Eq:=Ez.flatMap (fun s=>t6 gy fv gq 10 (AC,s))
abbrev Eh:=P9 gy lg mj fv gq 10
set_option maxHeartbeats 0 in
lemma pD:(Eq.take 17).all (Eh)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pE:(Eq.drop 17).all (Eh)=AC:=by decide +kernel
lemma qN:Eq.all (Eh)=AC:=U1 pD pE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yP:Ez.all (wS 11)=AC:=N7 gy lg mj fv gq 8 Ez (by decide +kernel) qN
set_option maxHeartbeats 0 in
lemma yQ:a7 gy lg mj fv gg 0x8a48a48678a29a4 11 [63,4032,ft,fh,fl] Xc dq=AC:=by decide +kernel
lemma fF:U gy dq 11:=i6 (c4 63 q23 (b6 (b4 q1V (G (F q1s))) (H (c5 (O (E q4h)) (d9 (N (G q3h)) (H (a3 (N (G q4h)) x0) a6) (E (E r8)))) a6) (I (E r8))) (c0 q1Q (c4 fh q1Y (b6 (b4 q1V (E (F q1s))) (H (a8 2031 C5) (H (c5 (O q1W) fC) (H (c5 (N q1W) eK) (H (c5 (N q1W) K7) (H (a8 2031 E3) (H (c5 (O q1W) Hr) (H (c5 (O q1W) Fk) (H (a8 2031 A9) (H (c5 (O q1W) Ay) a6))))))))) yN) (c0 (O q1P) (c4 4032 q24 (b6 (b4 q1V (I (F q1s))) (H (c5 q1h fD) a6) (G (I r8))) (c0 (O q1U) (c4 fl q33 (b6 (b4 q1V (G (E q1t))) (H (a8 2015 C5) (H (c5 q14 S7) (H (c5 q14 Hg) (H (c5 q14 K8) (H (c5 q8V bB) (H (a8 2015 A9) (H (a8 2015 Bb) (H (d9 (N (E q3h)) a6 (I (F r8))) a6)))))))) yO) (c0 q2y (c4 ft q25 (b6 (b4 q1V (E (E q1t))) (H (a8 2043 S6) (H (a8 2043 He) (H (c5 q1A K8) (H (c5 q1A S7) (H (c5 q10 Hq) (H (c5 q1A K7) (H (a8 2043 T0) (H (c5 q10 (a3 (O (I q2k)) Hr)) a6)))))))) yP) (c0 q48 (b6 (b4 q1V (I (E q1t))) (H (a8 2047 Fq) (H (a8 2047 iV) (H (a8 2047 C5) (H (a8 2047 T0) (H (a8 2047 S6) (H S7 (H K7 (H (a8 2047 Bb) (H K8 (H (a8 2047 A9) a6)))))))))) yQ)))))))))))
lemma Ie:U yi ep 7:=a3 (O (F q2k)) Fu
lemma If:U pm dp 8:=a3 (N (F q2k)) T9
lemma Ig:U wk dp 8:=a3 (O (G q3i)) If
lemma Bc:U wo du 8:=a3 (N (G q3i)) Ig
lemma fG:U pk dm 8:=a3 (O (E q3i)) Bc
lemma Ih:U gk dt 9:=a3 (N (E q3i)) x0
lemma fH:U jm dt 9:=a3 (O (I q3i)) Id
lemma Bd:U ks dr 9:=a3 (N (I q3i)) An
lemma Ii:U lw dr 9:=a3 (O (F q3i)) Bd
lemma Be:d0 sw 7:=d6 (a3 (N (F q3j)) (b7 Hf))
lemma Bf:d0 nh 8:=d6 (a3 (N (G q3R)) (b7 Ar))
abbrev Qk:=l5 c9 ip Xp dq
abbrev wT:=u5 c9 ip ke fp je
abbrev Fa:List g7:=[⟨0,BU xq (g1 Qk),Qk⟩]
abbrev K5:=Fa.flatMap (fun s=>t6 c9 fp je 13 (AC,s))
abbrev K3:=P9 c9 ip ke fp je 13
set_option maxHeartbeats 0 in
lemma pF:(K5.take 2).all (K3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pG:((K5.drop 2).take 4).all (K3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pH:((K5.drop 6).take 6).all (K3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pI:((K5.drop 12).take 1).all (K3)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pJ:(K5.drop 13).all (K3)=AC:=by decide +kernel
lemma qO:K5.all (K3)=AC:=U1 pF (C8 pG (C8 pH (C8 pI pJ)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yR:Fa.all (wT 14)=AC:=N7 c9 ip ke fp je 11 Fa (by decide +kernel) qO
lemma fI:U ji ej 7:=d9 (N (G q3k)) (H (c5 qu E7) a6) (F (I q1))
lemma Ij:U jm ej 10:=d9 (O (E q3k)) (H (c5 qu H8) (H (a3 (O (I q3R)) Ie) (H (a3 (N (I q3R)) Ie) (H fI a6)))) (G (F q1))
lemma fJ:U lw ez 10:=a3 (O (F q3R)) Ij
lemma fK:U 24966 dn 4:=a3 (N (E q3l)) Hy
set_option maxHeartbeats 0 in
lemma yS:a7 pf 17181189397 7520997570 fo gh 0x218a28a49269a2 11 [] Xs dn=AC:=by decide +kernel
lemma T1:U pf dn 11:=d9 (N (E q3k)) (H Jo (H bS (H fK (H (a3 (O (E q3l)) Gq) (H Gq (H (a3 (O (I q3l)) R1) (H (a3 (N (I q3l)) R1) (H R1 (H Ib a6))))))))) yS
lemma fL:U ag5 dm 6:=a3 (N (G q4i)) H6
lemma Ik:U wx et 8:=d9 (O (F q3k)) (H (c5 q3I fL) (H (c5 q3I S4) (H (c5 q49 (d9 (N (I q3k)) a6 (I (F q1)))) (H (c5 q3I Gr) a6)))) (F (F q1))
set_option maxHeartbeats 0 in
lemma yT:a7 iq wh xh mt gh 0x238a3965961865 10 [] Xw et=AC:=by decide +kernel
lemma fM:U iq et 10:=d9 (b4 q2L (F (F q1t))) (H (c5 q49 (d9 (O (I q3k)) a6 (E (F q1)))) (H (a3 (O (G q4i)) Bs) (H Ik (H (c5 q49 (a3 (N (F q3l)) E9)) (H (c5 q3I Gr) (H (c5 q3I S4) (H (c5 q3I fL) (H (c5 q49 (a3 (O (I q4i)) Aa)) (H (c5 q49 (a3 (N (I q4i)) R6)) a6))))))))) yT
lemma Il:U iq em 10:=a3 (O (F q4i)) fM
lemma Im:U wj ex 10:=a3 (O (G q3m)) Il
lemma T2:d0 uk 8:=d6 (a3 (N (E q3m)) (b7 C4))
lemma fN:d0 ag4 8:=d6 (a3 (O (I q3m)) (b7 T2))
lemma In:d0 vx 8:=d6 (a3 (N (I q3m)) (b7 fN))
lemma fP:U me dt 8:=a3 (O (F q3m)) Ax
lemma fQ:U kc dr 8:=a3 (N (F q3m)) fP
lemma fR:d0 79059 5:=d6 (a3 (N (G q3n)) (b7 x7))
lemma fS:U vr ds 10:=d9 (O (G q3o)) (H dJ a6) (E (G q2))
set_option maxHeartbeats 0 in
lemma yU:a7 gb li la fw gg 0x8269629628a59a2 11 [] Xz dr=AC:=by decide +kernel
lemma fT:U gb dr 11:=d9 (b4 qt (G (G q1u))) (H (a3 (O (G q3n)) fQ) (H dK (H (a8 4094 fR) (H (a8 4094 T2) (H fQ (H (a8 4094 Ac) (H (a8 4094 In) (H (a8 4094 Ae) (H (d9 (N (F q3k)) a6 (G (G q2))) (H (a3 (O (E q3n)) fS) a6)))))))))) yU
set_option maxHeartbeats 0 in
lemma yV:a7 gb li la fw gh 0x279268a29a69a4 11 [63,4032,fh] Yd dx=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma yW:a7 gb li la fw gq 0x8a58a28e5924 11 [63,4032,ft,fh,fl] Yg dj=AC:=by decide +kernel
lemma fU:U gb dj 11:=i6 (c4 63 (N q1U) (o8 [] (c5 (N q42) fT)) (c0 q1Q (c4 fh q2X (b6 (b4 qt (E (G q1u))) (H (c5 q3Y Bc) a6) (I (G q2))) (c0 (O q1P) (c4 4032 q2c (b6 (b4 qt (I (G q1u))) (H (c5 q1z (a3 (N (E q3n)) fT)) a6) (F (G q2))) (c0 (O q1U) (c4 fl q2Z (b6 (b4 qt (F (G q1u))) (H (c5 q8U R9) (H (c5 q8U H5) (H (c5 q8U (a3 (O (I q3n)) H5)) (H (c5 q8U Z1) (H (c5 q8U (a3 (N (I q3n)) bW)) (H (c5 q8U Fw) (H (c5 q8U bP) (H (c5 q2x R6) (H (d9 (N (G q3o)) a6 (G (E q2))) a6))))))))) yV) (c0 q2y (c4 ft (N (F qr)) (b6 (b4 qt (G (E q1u))) (H (c5 q2Y (d9 (O (E q3o)) (H Jn a6) (E (E q2)))) a6) (I (E q2))) (c0 q48 (b6 (b4 qt (E (E q1u))) (H Ad (H R9 (H (a8 3071 T6) (H R8 (H Fw (H (a8 3071 C4) (H (a8 3071 Ac) (H (a8 3071 In) a6)))))))) yW)))))))))))
lemma Io:U wf dj 4:=a3 (N (F q3n)) Bv
set_option maxHeartbeats 0 in
lemma yX:a7 mx ty aa6 fs gh vd 9 [fr] Yi dj=AC:=by decide +kernel
lemma fV:U mx dj 9:=i6 (c4 fr (O (G q2B)) (b6 (N (E q3o)) (H fI a6) (F (E q2))) (c0 q1B (b6 (O (I q3o)) (H E5 (H Bx (H (a8 3071 x6) (H A8 (H (a8 3071 H2) (H E7 (H N4 (H (a3 (O (F q3n)) N4) (H Io a6))))))))) yX)))
lemma Ip:d0 ks 8:=d6 (a3 (N (G q2B)) (b7 S9))
lemma fW:d0 uo 8:=d6 (a3 (O (E q2B)) (b7 Ip))
lemma fX:U zz dj 6:=a3 (O (I q2B)) Y8
set_option maxHeartbeats 0 in
lemma yY:a7 il tu s4 fo gc 0x8659638e3 10 [] Yk ej=AC:=by decide +kernel
lemma fY:U ko dp 9:=d9 (b4 q37 (G (I q1u))) (H (a3 (N (F q2B)) Gs) (H (a3 (O (F q2B)) Hm) (H Hz (H iK (H bK (H Jx a6)))))) (I (I q2))
lemma fZ:U mw du 9:=a3 (O (G q3p)) fY
lemma gA:U 11717420 ds 7:=a3 (O (E q3p)) Ho
lemma gB:U kf dk 4:=a3 (N (E q3p)) B2
lemma Iq:U ai2 dk 4:=a3 (N (I q3p)) E4
lemma gC:U oz dk 8:=d9 (O (F q3o)) (H gB (H Iq (H (a8 3583 Ag) (H Af (H (a3 (O (I q3p)) R9) a6))))) (I (F q2))
lemma Ir:U 58240 ds 4:=a3 (O (G q2l)) E4
set_option maxHeartbeats 0 in
lemma yZ:a7 kd ad9 aa5 fo gh 0x259659248e28a1 10 [fm,fg] Yr ds=AC:=by decide +kernel
lemma Is:U kd ds 10:=i6 (c4 fg (O (I q2l)) (b6 (b4 q4a (I (I q1u))) (H Ha a6) (G (F q2))) (c0 (N (I q2l)) (c4 fm (O (E q2l)) (b6 (b4 q4a (F (I q1u))) (H (a3 (N (G q3p)) Jw) a6) (E (F q2))) (c0 (N (E q2l)) (b6 (b4 q4a (G (F q1u))) (H (a3 (O (F q3p)) gC) (H gA (H (a3 (N (F q3p)) gA) (H (a8 4093 Fr) (H (a8 4093 N0) (H (a8 4093 iH) (H Ir (H Z7 (H (a3 (N (G q2l)) L1) a6))))))))) yZ)))))
lemma gD:U L3 ds 10:=a3 (O (F q2l)) Is
set_option maxHeartbeats 0 in
lemma zA:a7 il tu s4 fo iz 0x248e58e5925 10 [63,4032,fr,fh,fl] Yt dj=AC:=by decide +kernel
abbrev Ql:=l5 c9 ip Yv dj
abbrev wU:=u5 c9 ip ke fp je
abbrev zN:List g7:=[⟨0,BU xp (g1 Ql),Ql⟩]
set_option maxHeartbeats 0 in
lemma zB:zN.all (wU 14)=AC:=by decide +kernel
lemma It:U ll ea 7:=d9 (G (G o2)) (H (c5 (O q1a) Jq) (H (c5 q4b E4) (H (c5 (O q1a) Aw) a6))) (E (G q3))
set_option maxHeartbeats 0 in
lemma zC:a7 kn ad6 ae5 gx iz 0x21924924922 9 [] Yx ea=AC:=by decide +kernel
lemma Iu:U kn ea 9:=d9 (E (G o2)) (H (c5 q4b Br) (H (c5 (O q1a) Ir) (H (c5 q4b Ge) (H (c5 q4b E4) (H (c5 q4b cC) (H (c5 (O q1a) Aw) (H It a6))))))) zC
lemma Iv:U lx ea 9:=a3 (O (F q4j)) Iu
set_option maxHeartbeats 0 in
lemma zD:a7 ab0 25871556608 6852001792 fs gg 0x9218e19249248e1 9 [] Yz dm=AC:=by decide +kernel
lemma Iw:U pm dv 8:=a3 (O (F q3q)) Hu
lemma M3:d0 ww 7:=d6 (a3 (N (F q3q)) (b7 M0))
lemma Ix:U gn dk 9:=i6 (c4 4032 q44 (b6 (b4 q11 (E (G q1v))) (H It a6) (F (G q3))) (c0 q1y (c4 fh (O q1e) (b6 (b4 q11 (I (G q1v))) (H cD a6) (G (E q3))) (c0 (N (G q3r)) (c4 fr q45 (b6 (b4 q11 (F (G q1v))) (H (c5 q46 Iw) a6) (E (E q3))) (c0 (O (G q3r)) (b6 (b4 q11 (G (E q1v))) (H (a8 3583 M3) (H Z2 (H (a8 3583 S2) (H (a8 3583 Gl) (H (a8 3583 cW) (H Gv (H E4 (H Ge (H Fm a6))))))))) (I (E q3)))))))))
lemma gE:U gn dm 9:=a3 (O (E q3r)) Ix
lemma gF:U pp dk 9:=d9 (F (G o2)) (H (a8 3583 S2) (H Iq (H Bq (H Gf (H Kd a6))))) (G (I q3))
set_option maxHeartbeats 0 in
lemma zE:a7 gn ok oj fz gc 0x9249238a1 9 [ff,fm,fk,fi] Zl ds=AC:=by decide +kernel
lemma Iy:U ai0 dv 6:=a3 (O (I q3r)) H6
lemma gG:d0 ju 5:=d6 (a3 (N (F q3r)) (b7 eQ))
lemma Iz:d0 kh 5:=d6 (a3 (O (G q3s)) (b7 gG))
set_option maxHeartbeats 0 in
lemma zF:a7 gn ok oj fz gg 0x8a39248e38e3861 9 [4032,ft,fr,ff,fm,fk,fi] Zo a5=AC:=by decide +kernel
lemma gH:d0 gn 9:=d6 (i6 (c4 ff q90 (o8 [] (d9 (b4 q11 (E (I q1v))) (H If a6) (G (F q3)))) (c0 q13 (c4 fk q17 (o8 [ff] (d9 (b4 q11 (I (I q1v))) (H Gg a6) (E (F q3)))) (c0 (O (F q3s)) (c4 fi q18 (o8 [ff,fk] Ix) (c0 (N (I q3s)) (c4 fm q1g (o8 [ff,fk,fi] gE) (c0 (O (I q3s)) (c4 4032 q1S (b6 (b4 q11 (F (I q1v))) (H (a8 4093 M3) (H (a8 4093 Au) (H (a8 4093 L4) (H Aw (H Jq (H Ir a6)))))) zE) (c0 (N (E q3s)) (c4 ft q1T (o8 [4032,ff,fm,fk,fi] (d9 (b4 q11 (G (F q1v))) (H (a8 4091 Au) (H Ga (H Gb (H cB a6)))) (I (F q3)))) (c0 (O (E q3s)) (c4 fr q1d (o8 [4032,ft,ff,fm,fk,fi] (d9 (b4 q11 (E (F q1v))) (H dC (H Iy (H (a3 (N (I q3r)) Iy) (H Iw a6)))) (F (F q3)))) (c0 (N (G q3s)) (b6 (b4 q11 (I (F q1v))) (H (b7 (d6 (a3 (O (F q3r)) (b7 M3)))) (H (b7 M3) (H (b7 S2) (H (b7 Am) (H (b7 Iz) (H (b7 cK) (H (b7 Hi) (H (b7 Hj) (H (b7 Gl) (H (b7 Au) a6)))))))))) zF))))))))))))))))
lemma Bg:d0 ij 10:=d6 (i6 (c4 ff q90 (b6 (b4 q1G (G (G q1v))) (H If (H Ig a6)) (I (G q3))) (c0 q13 (c4 fm q1g (b6 (b4 q1G (E (E q1v))) (H gE (H (a3 (N (I q3q)) (d9 (I (G o2)) (H (a8 3967 Gt) (H (a8 3967 cF) (H dQ (H iZ (H (a3 (N (E q3q)) N5) (H S4 (H (a3 (O (I q3q)) By) (H (a8 3967 (d6 (a3 (O (E q3q)) (b7 Jp)))) (H (a8 3967 M0) (H bE a6)))))))))) zD)) a6)) (F (E q3))) (c0 q3Z (c4 fk q17 (b6 (b4 q1G (I (E q1v))) (H (a3 (N (E q3r)) gF) a6) (E (I q3))) (c0 (N (G q2C)) (c4 fi q18 (b6 (b4 q1G (F (E q1v))) (H gF a6) (I (I q3))) (c0 (O (G q2C)) (c4 fl q1D (b6 (b4 q1G (G (I q1v))) (H T9 a6) (F (I q3))) (c0 (N (F q3s)) (b6 (b4 q1G (F (F q1v))) (H (b7 gH) a6) (G (G q4))))))))))))))
lemma Ja:U ml dk 7:=a3 (N (E q2C)) Ab
lemma Jb:U tf dk 10:=d9 (G (E o2)) (H (a8 3583 Z4) (H (a8 3583 cN) (H (a8 3583 M3) (H R7 (H Ab (H Ja (H bV (H (a3 (O (E q2C)) H6) (H (a8 3583 Fy) (H Af a6)))))))))) (E (G q4))
lemma gI:U rt dk 7:=a3 (O (I q2C)) Z9
lemma gJ:U ah3 dr 4:=a3 (N (I q2C)) N3
lemma gK:U jo ee 6:=d9 (b4 (N (E qe)) (E (G q1w))) a6 (F (G q4))
lemma Jc:U nl dt 7:=a3 (N (F q2C)) R7
lemma gL:U ag8 dt 7:=a3 (O (G q2m)) Jc
lemma gM:U uq dt 7:=a3 (N (G q2m)) gL
lemma Jd:U yl dr 7:=a3 (O (E q2m)) gM
lemma gN:U wi ee 9:=d9 (E (E o2)) (H (c5 (O (I q2m)) gJ) (H (c5 (N (I q2m)) (a3 (O (F q2C)) Bw)) (H gK (H (c5 (O (I q2m)) (a3 (N (E q2m)) Jd)) (H (c5 (N (I q2m)) gL) a6))))) (G (E q4))
lemma gO:U St dk 4:=a3 (N (F q2m)) bQ
set_option maxHeartbeats 0 in
lemma zG:a7 iu tk s8 fo gg 0x9659659248a28a1 10 [4032,fr,fl] Zw dk=AC:=by decide +kernel
abbrev Qm:=l5 c9 ip Zx dk
abbrev wV:=u5 c9 ip ke fp 0x20820820820820820
abbrev zO:List g7:=[⟨0,BU 0x239249269a38e38e6 (g1 Qm),Qm⟩]
lemma zH:zO.all (wV 14)=AC:=by decide +kernel
lemma gP:U ra ee 9:=a3 (N (G q2D)) Iv
lemma gQ:U 10385856 dt 7:=a3 (N (I q2D)) R8
lemma Je:U sv dt 7:=a3 (O (F q2D)) gQ
set_option maxHeartbeats 0 in
lemma zI:a7 iv tx s3 jp gh 0x218a59658a3924 10 [4032,ft,fr,fl] aE dt=AC:=by decide +kernel
lemma gR:U iv dt 10:=i6 (c4 4032 (O (I q3t)) (b6 (b4 q4c (I (E q1w))) (H (d9 (I (E o2)) (H (c5 q3W bU) (H (c5 (O (E q3S)) Je) (H (a3 (G q3S) gK) (H (c5 q3W Z7) a6)))) (F (E q4))) a6) (G (I q4))) (c0 q1y (c4 fr (N (E q3t)) (b6 (b4 q4c (F (E q1w))) (H (a3 (O (F q3S)) (d9 (O (F (E o2))) (H (a3 (N (I q3S)) (a3 (O (I q3S)) (a3 (N (E q3S)) Ik))) a6) (E (I q4)))) a6) (I (I q4))) (c0 (N (G q2v)) (c4 fl (O (E q3t)) (b6 (b4 q4c (G (I q1w))) (H s1 a6) (F (I q4))) (c0 (O (G q2E)) (c4 ft (O (G q3t)) (b6 (b4 q4c (E (I q1w))) (H (c5 (O (G q2D)) Jo) a6) (G (F q4))) (c0 (N (G q3t)) (b6 (b4 q4c (I (I q1w))) (H (a8 3839 N2) (H (a8 3839 C7) (H (a8 3839 Fp) (H Je (H (a3 (N (F q3S)) Ji) (H Ji (H iR (H gQ (H fP a6))))))))) zI)))))))))
abbrev Qn:=l5 c9 ip aG dt
abbrev wW:=u5 c9 ip ke fp gg
abbrev zP:List g7:=[⟨0,BU 0x9249a69a49638e3 (g1 Qn),Qn⟩]
set_option maxHeartbeats 0 in
lemma zJ:zP.all (wW 14)=AC:=by decide +kernel
lemma Bh:U xo dm 11:=a3 (N (F q3t)) T1
set_option maxHeartbeats 0 in
lemma zK:a7 jj ab7 aa7 gm gg 0x9a69249218618a2 11 [] aH dp=AC:=by decide +kernel
lemma Bi:U jj dp 11:=d9 (b4 (O (F qe)) (G (F q1w))) (H Hu (H Fi (H bN (H (a3 (O (I q3u)) Hv) (H Ba (H Ia (H H1 (H eU (H (a3 (N (I q3u)) bK) (H Hy a6)))))))))) zK
set_option maxHeartbeats 0 in
lemma zL:a7 ia ps ov fs gc 0x9238e38a2 9 [fm,fk,fi,fg] aO dn=AC:=by decide +kernel
lemma gS:U sj dm 9:=a3 (N (F q3v)) (i6 (c4 4032 q2c (b6 (b4 q2L (E (G q1x))) (H (Kc (by decide) (Il)) a6) (I (G q5))) (c0 q1y (b6 (b4 q2L (I (G q1x))) (H iE a6) (F (G q5))))))
lemma gT:U sj dp 9:=a3 (O (G q3w)) gS
lemma Pv:d0 ja 10:=d6 (i6 (c4 ff q90 (b6 (b4 q3J (F (G q1x))) (H gT a6) (G (E q5))) (c0 q13 (c4 fm q1g (b6 (b4 q3J (G (E q1x))) (H gS a6) (E (E q5))) (c0 q3Z (c4 fi q18 (b6 (b4 q3J (E (E q1x))) (H Gm (H Ix a6)) (I (E q5))) (c0 (O (E q1F)) (c4 fk q17 (b6 (b4 q3J (I (E q1x))) (H Gh (H Gg a6)) (F (E q5))) (c0 (O (E q3w)) (c4 63 q1c (b6 (b4 q3J (F (E q1x))) (H Gk a6) (G (I q5))) (c0 (N (G q3w)) (b6 (b4 q3J (G (I q1x))) (H (b7 gH) a6) (E (I q5))))))))))))))
lemma Pw:U af9 dp 6:=a3 (N (E q3w)) Ff
set_option maxHeartbeats 0 in
lemma pV:a7 af5 af0 971182176 gm gc 0x8e28a38e0 10 [] Nf dp=AC:=by decide +kernel
lemma Px:U gw dt 9:=a3 (O (I q3w)) R3
lemma Py:U zx dj 6:=a3 (N (I q3w)) Pw
set_option maxHeartbeats 0 in
lemma pW:a7 zr ty 39741247584 fo gc 0x8218e38e2 10 [] Nj dj=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pX:a7 iy tw s9 fx ib 0x21861923 10 [ff] Np ed=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pY:a7 iy tw s9 fx gc 0x8e3964864 10 [ff,fk,fj,fg] Ns dl=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pZ:a7 gi lf ky fy gc 0x8e38e59e7 12 [63,4032,ft,fr,fl,ff,fk,fi,fj,fg] Nw du=AC:=by decide +kernel
lemma Pz:U gw dn 8:=d9 (b4 q2a (G (F q1K))) (H (a8 4091 L5) (H (a8 4091 L2) (H (a8 4091 y9) (H Gb a6)))) (E (I q6))
lemma Qa:U gw dv 9:=a3 (N (I q2F)) Px
lemma Qb:U ab9 dr 7:=a3 (N (F q2F)) Jd
lemma Ej:U vw dr 7:=a3 (O (G q3x)) Jc
lemma Qc:U ab1 dr 8:=a3 (O (E q3x)) (d9 (G (F o2)) (H Z8 (H (a3 (N (G q3x)) bT) (H Fv a6))) (G (F q6)))
lemma Qd:U vv dr 10:=d9 (E (F o2)) (H (a3 (N (E q3x)) Qc) (H Qc (H Qb (H Ej (H (a3 (O (F q2F)) gI) (H Jd a6)))))) (E (F q6))
set_option maxHeartbeats 0 in
lemma qA:a7 gu lu ng fu gc 0x8a2923924 10 [63,ft,fr,fh,fl,ff,fj,fg] Oi a5=AC:=by decide +kernel
lemma Qe:d0 gu 10:=d6 (i6 (c4 fh q1R (b6 (b4 q1b (E (F q1K))) (H fC (H (a3 (O (I q2F)) Pz) a6)) (I (I q6))) (c0 q3T (c4 fr q1d (b6 (b4 q1b (I (F q1K))) (H Qa a6) (F (I q6))) (c0 (N (E q3y)) (c4 63 q1c (b6 (b4 q1b (F (F q1K))) (H Qd a6) (I (F q6))) (c0 (O (E q3y)) (c4 fl q1D (b6 (b4 q1b (O (G q1L))) (H R3 a6) (F (F q6))) (c0 (N (G q3y)) (c4 ft q1T (b6 (b4 q1b (O (N (G q1L)))) (H fB (H Pz a6)) (G (G q7))) (c0 (O (G q3y)) (c4 ff q90 (b6 (b4 q1b (N (N (G q1L)))) (H H1 a6) (E (G q7))) (c0 (N (F q3x)) (c4 fj q1E (b6 (b4 q1b (O (E q1L))) (H Fg a6) (I (G q7))) (c0 (O (F q3x)) (c4 fg q1f (b6 (b4 q1b (O (N (E q1L)))) (H S7 a6) (F (G q7))) (c0 (N (I q3x)) (b6 (b4 q1b (N (N (E q1L)))) (H (b7 Iz) (H (b7 gG) (H (b7 At) (H (b7 L2) (H (b7 Be) (H (b7 (d6 (a3 (O (I q3x)) (b7 Be)))) a6)))))) qA))))))))))))))))))
set_option maxHeartbeats 0 in
lemma qB:a7 gi lf ky fy gh 0x269a38e39639a1 12 [63,4032,ft,fr,fh,fl,ff,fk,fi,fj,fg] Oj a5=AC:=by decide +kernel
lemma tD:a4 gi a5 12 [ff,fk,fi]:=c4 fj q1E (b6 (b4 q1Z (G (F q1x))) (H x0 (H (d9 (N (F (I o2))) (H By (H (a3 (O (F q3w)) Py) (H Py (H (a8 3071 H3) (H (d9 (O (F (I o2))) (H E5 (H Ad (H (a8 3071 H7) a6))) (I (F q5))) (H fV a6)))))) pW) a6)) (F (F q5))) (c0 (N (E q3z)) (c4 63 q1c (b6 (b4 q1Z (E (F q1x))) (H Ap a6) (G (G q6))) (c0 (O (E q3z)) (c4 fr q1d (b6 (b4 q1Z (I (F q1x))) (H (a3 (N (F q3w)) Ba) a6) (E (G q6))) (c0 (N (G q3z)) (c4 fg q1f (b6 (b4 q1Z (F (F q1x))) (H fF a6) (I (G q6))) (c0 (O (G q3z)) (c4 ft q1T (b6 (b4 q1Z (N (N (E q1K)))) (H (a3 (N (E q2F)) (i6 (c4 ff q3U (b6 (b4 q2f (O (G q1K))) (H (a8 3999 C5) (H (a8 3999 Ai) (H (c5 (O (G q2F)) K9) (H (c5 (O (F q2v)) Az) (H (c5 (O (G q2F)) Q8) a6))))) (F (G q6))) (c0 q13 (c4 fg q3X (b6 (b4 q2f (O (N (G q1K)))) (H (c5 q8V Q8) (H (a8 2015 x6) (H (a8 2015 C5) (H (c5 q8V eZ) (H (c5 q8V Fd) a6))))) pX) (c0 (N (I q3j)) (c4 fk (N (F q20)) (b6 (b4 q2f (N (N (G q1K)))) (H (c5 (O (I q2t)) Ih) a6) (G (E q6))) (c0 (O (E q2F)) (c4 fj q3V (b6 (b4 q2f (O (E q1K))) (H (c5 q8U x0) a6) (E (E q6))) (c0 (N (G q2F)) (b6 (b4 q2f (O (N (E q1K)))) (H (a8 4063 x6) (H (a8 4063 C5) (H (a8 4063 Ai) (H Jv (H K9 (H Q8 a6)))))) pY))))))))))) a6) (I (E q6))) (c0 (N (F q3y)) (c4 fl q1D (b6 (b4 q1Z (O (I q1K))) (H R3 a6) (F (E q6))) (c0 (O (F q3y)) (c4 4032 q1S (b6 (b4 q1Z (O (N (I q1K)))) (H fD a6) (G (I q6))) (c0 (N (I q3y)) (c4 fh q1R (b6 (b4 q1Z (N (N (I q1K)))) (H (d9 (G (I o2)) a6 (I (F q4))) (H eJ (H Fk (H Ht (H (a8 4079 A9) (H (a8 4079 C5) a6)))))) pZ) (c0 (O (I q3y)) (b6 (b4 q1Z (O (I q1L))) (H (b7 Qe) (H (b7 R2) (H (b7 C5) (H (b7 At) (H (b7 A9) (H (b7 T0) (H (b7 Z4) (H (b7 A7) (H (b7 H2) a6))))))))) qB))))))))))))))))
lemma Qf:d0 gi 12:=d6 (i6 (c4 fi q18 (b6 (b4 q1Z (E (I q1x))) (H Hw (H (d9 (E (I o2)) (H bG a6) (I (I q5))) a6)) (F (I q5))) (c0 q41 (c4 ff q90 (b6 (b4 q1Z (I (I q1x))) (H Ba (H (d9 (I (I o2)) (H fY (H Hz (H Ia (H Gs (H cX (H Pw a6)))))) pV) a6)) (G (F q5))) (c0 (N (I q3z)) (c4 fk q17 (b6 (b4 q1Z (F (I q1x))) (H Px (H Ih a6)) (E (F q5))) (c0 (O (I q3z)) tD)))))))
abbrev Mx:=l5 c9 ip Ok du
abbrev pO:=u5 c9 ip ke fp gq
abbrev qP:List g7:=[⟨0,BU 0x9259618e4924 (g1 Mx),Mx⟩]
set_option maxHeartbeats 0 in
lemma qC:qP.all (pO 14)=AC:=by decide +kernel
abbrev My:=l5 c9 ip Ol dv
abbrev pP:=u5 c9 ip ke fp gh
abbrev qQ:List g7:=[⟨0,BU 0x249249659679e5 (g1 My),My⟩]
set_option maxHeartbeats 0 in
lemma qD:qQ.all (pP 14)=AC:=by decide +kernel
lemma Ek:U ks ds 9:=a3 (O (F q3A)) Bd
abbrev Mz:=l5 c9 ip Om ds
abbrev pQ:=u5 c9 ip ke fp 0x820820820820820820
abbrev qR:List g7:=[⟨0,BU 0x9668e39249278e38e4 (g1 Mz),Mz⟩]
lemma qE:qR.all (pQ 14)=AC:=by decide +kernel
lemma Qg:U pk dr 7:=a3 (O (G q3B)) R8
lemma Qh:d0 we 6:=n2 (I (F o2)) (H Ai a6) (G (E q7))
lemma Qi:d0 ah9 8:=n2 (O (F (F o2))) (H M3 (H (d6 (a3 (N (E q3B)) (b7 Qh))) (H Bu (H L9 (H cE a6))))) (E (E q7))
set_option maxHeartbeats 0 in
lemma qF:a7 js wg xg fx gh 0x228a59628a5923 10 [ff,fm,fk] Ot dr=AC:=by decide +kernel
abbrev Na:=l5 c9 ip Ou dr
abbrev pR:=u5 c9 ip ke fp ai6
abbrev qS:List g7:=[⟨0,BU ai5 (g1 Na),Na⟩]
set_option maxHeartbeats 0 in
lemma qG:qS.all (pR 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qH:a7 ix tj s7 fv iz 0x249249238e2 10 [63,4032,fr,fl] Oz a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qI:a7 gb li la fw gh 0x259a28a29a2964 11 [63,4032,ft,fh,fl] Pj dq=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qJ:a7 gj lh kz fq xy xx 12 [63,4032,ft,fr,fh,fl,ff,fm,fi,fj,fg] Pq a5=AC:=by decide +kernel
lemma wK:d0 gj 12:=d6 (i6 (c4 fj q1E (o8 [] (d9 (b4 qy (O (N (I q1M)))) (H N4 (H Hn (H (a8 3071 M2) (H (a8 3071 Hc) (H (a8 3071 Bf) (H Z0 (H (d9 (N (F (F o2))) (H (a8 3071 Fo) (H (a8 3071 C4) (H Y8 (H fX (H (a8 3071 (d6 (a3 (N (E q3C)) (b7 dB)))) a6))))) (E (F q7))) (H fU a6)))))))) (I (F q7)))) (c0 q47 (c4 fi q18 (b6 (b4 qy (N (N (I q1M)))) (H Fx (H eX a6)) (F (F q7))) (c0 (N (F q3D)) (c4 ff q90 (b6 (b4 qy (G (F q1M))) (H gT (H Ig a6)) (O (G u6))) (c0 (O (F q3D)) (c4 fg q1f (b6 (b4 qy (O (E q1N))) (H eB (H (i6 (c4 63 q23 (b6 (b4 qt (E (F q1M))) (H Ft a6) (O (N (G u6)))) (c0 q1Q (c4 4032 q24 (b6 (b4 qt (I (F q1M))) (H (c5 q1h Ek) a6) (N (N (G u6)))) (c0 (O (F q3C)) (c4 fl q33 (b6 (b4 qt (F (F q1M))) (H Bz a6) (G (E u6))) (c0 (N (I q3C)) (c4 fh q1Y (b6 (b4 qt (O (G q1N))) (H Z5 a6) (E (E u6))) (c0 (O (I q3C)) (c4 ft q25 (b6 (b4 qt (O (N (G q1N)))) (H M1 a6) (I (E u6))) (c0 q48 (b6 (b4 qt (N (N (G q1N)))) (H R0 (H (a8 2047 E6) (H (a8 2047 Bb) (H S3 (H (a8 2047 T2) (H (a8 2047 C4) (H (a8 2047 Ip) (H Av (H (a8 2047 eA) a6))))))))) qI)))))))))))) a6)) (F (E u6))) (c0 (N (I q3D)) (c4 fm q1g (b6 (b4 qy (I (F q1N))) (H R5 (H Hv a6)) (F (F u6))) (c0 (O (G q1n)) (c4 4032 q1S (b6 (b4 qy (O (N (E q1N)))) (H Ek a6) (O (I u6))) (c0 (O (I q3D)) (c4 fl q1D (b6 (b4 qy (N (N (E q1N)))) (H bY a6) (O (N (I u6)))) (c0 (N (E q3D)) (c4 fr q1d (b6 (b4 qy (O (I q1N))) (H Jm a6) (N (N (I u6)))) (c0 (O (E q3D)) (c4 63 q1c (b6 (b4 qy (E (F q1N))) (H Bd a6) (I (F u6))) (c0 (N (G q3D)) (c4 ft q1T (b6 (b4 qy (O (N (I q1N)))) (H An a6) (G (F u6))) (c0 (O (G q3D)) (c4 fh q1R (b6 (b4 qy (N (N (I q1N)))) (H Bc a6) (E (F u6))) (c0 (N (F q3C)) (b6 (b4 qy (G (F q1N))) (H (b7 dD) (H (b7 Ip) (H (b7 Hd) (H (b7 S9) (H (b7 C4) (H (b7 T2) (H (b7 Be) (H (b7 Bb) (H (b7 fN) (H (b7 fR) (H (b7 Ae) (H (b7 x7) (H (b7 B1) (H (b7 Ah) (H (b7 H3) (H (b7 M2) (H (b7 L5) (H (b7 Ar) (H (b7 Bf) a6))))))))))))))))))) qJ))))))))))))))))))))))))
abbrev Nb:=l5 c9 ip Pt (B 4095)
abbrev pS:=u5 c9 ip ke fp jd
abbrev Ei:List g7:=[⟨0,BU ug (g1 Nb),Nb⟩]
abbrev G7:=Ei.flatMap (fun s=>t6 c9 fp jd 13 (AC,s))
abbrev G5:=P9 c9 ip ke fp jd 13
set_option maxHeartbeats 0 in
lemma oN:(G7.take 8).all (G5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oO:((G7.drop 8).take 6).all (G5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oP:((G7.drop 14).take 3).all (G5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oQ:((G7.drop 17).take 6).all (G5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oR:((G7.drop 23).take 9).all (G5)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma oS:(G7.drop 32).all (G5)=AC:=by decide +kernel
lemma pL:G7.all (G5)=AC:=U1 oN (C8 oO (C8 oP (C8 oQ (C8 oR oS))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qK:Ei.all (pS 14)=AC:=N7 c9 ip ke fp jd 11 Ei (by decide +kernel) pL
abbrev nY:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oC:d8 c9 i0 ke fp 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mU:(u4 fp 0 0 14 [] c9 (l5 c9 i0 [] a5)).all (fun s=>nY.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mY:d0 c9 14:=mW oC i2 mU (H (i7 i2 i8 (O (I q1F)) (c5 q8V cS)) (H (i7 i2 i8 (O (I q4f)) (a3 (N (E q4f)) cU)) (H (i7 i2 i8 (N (G q30)) cV) (H (i7 i2 i8 (O (E q30)) cU) (H (z4 (b4 q2n (G (F q1p))) (H (a8 2045 S5) (H Gz (H Ha (H (c5 q1h dJ) (H (c5 q1h dM) (H (c5 q1h Z8) a6)))))) xZ) (H (i7 i2 i8 (N (I q4g)) (a3 (O (I q4g)) cV)) (H (z4 (b4 q2n (I (F q1t))) (H (a8 2047 Aq) (H (a8 2047 Hd) (H (a8 2047 M2) (H (a8 2047 E6) (H (a8 2047 N0) (H (a8 2047 S5) (H (a3 (O (F q35)) dQ) (H (a3 (O (G q3O)) S7) (H (i6 (c4 ft q25 dV (c0 (O (E qm)) (c4 4032 q24 (o8 [ft] (c5 q1h dW)) (c0 (N (E q15)) (c4 63 q23 (b6 (b4 q2z (F (F q1p))) (H dU a6) (G (I r5))) (c0 (N (G q15)) (c4 fh q1Y (b6 (b4 q2z (G (G q1q))) (H dT a6) (E (I r5))) (c0 (N (F q3O)) (b6 (b4 q2z (E (G q1q))) (H (a8 2047 E6) (H (a8 2047 N0) (H (a8 2047 L6) (H (a8 2047 Ak) (H (a8 2047 dX) (H (a8 2047 E8) (H (a8 2047 Hh) (H Al a6)))))))) yC)))))))))) (H eB (H (a8 2047 eY) (H fF (H (a8 2047 (d6 (a3 (O (F q3j)) (b7 (d6 (i6 (c4 ff q90 (b6 (b4 q1k (F (E q1t))) (H (a8 4031 x5) (H (d9 (O (I q3h)) (H bO a6) (F (F r8))) a6)) (G (G q1))) (c0 q13 (c4 fg q1f (b6 (b4 q1k (G (I q1t))) (H (i6 (c4 fr (O (G q38)) (b6 (N (I q3h)) (H Ie a6) (E (G q1))) (c0 q1B (b6 (O (F q3h)) (H (a8 2047 x5) a6) (I (G q1)))))) a6) (F (G q1))) (c0 (N (I q3j)) (c4 fm q1g (b6 (b4 q1k (E (I q1t))) (H (a8 3967 x5) (H fG a6)) (G (E q1))) (c0 (O (I q3j)) (c4 fk q17 (b6 (b4 q1k (I (I q1t))) (H Ih (H fH a6)) (E (E q1))) (c0 (N (E q3j)) (c4 fj q1E (b6 (b4 q1k (F (I q1t))) (H x0 (H Fh a6)) (I (E q1))) (c0 (O (E q3j)) (c4 fr q1d (b6 (b4 q1k (G (F q1t))) (H (a3 (N (F q3i)) Ii) a6) (F (E q1))) (c0 (N (G q3j)) (b6 (b4 q1k (E (F q1t))) (H (b7 x5) a6) (G (I q1))))))))))))))))))))) (H (a8 2047 S9) (H (a3 (O (G q3R)) (d9 (O (G q3k)) (H (a8 4091 Be) (H (d9 (N (F q3h)) (H (a8 4091 fE) (H Hq a6)) (E (I q1))) (H (a8 4091 H3) (H (a8 4091 A7) (H (a8 4091 R2) (H (a8 4091 x6) a6)))))) (I (I q1)))) (H (a8 2047 (d6 (a3 (O (G q4h)) (b7 dN)))) (H (a8 2047 Hl) (H (a8 2047 Bf) (H (a8 2047 dP) (H (a8 2047 S8) a6)))))))))))))))))))) yR) (H (i7 i2 i8 (O (E q3R)) iN) (H (i7 i2 i8 (O (G q3l)) (a3 (N (F q3R)) fJ)) (H (i7 i2 i8 (N (G q3l)) Ij) (H (i7 i2 i8 (O (F q3l)) (c5 q2Y T1)) (H (i7 i2 i8 (N (F q4i)) Il) (H (i7 i2 i8 (O (E q3m)) (a3 (N (G q3m)) Im)) (H (z4 (b4 q2n (F (F q1u))) (H (a8 3071 Hc) (H fU (H (a8 3071 eY) (H Bx (H cI (H (a8 3071 Bf) (H fV (H x0 (H (a8 3071 fW) (H Fh (H (a8 3071 C4) (H (a8 3071 In) (H (a8 3071 (d6 (a3 (N (E q2B)) (b7 Aq)))) (H Ax (H (i6 (c4 fr (O (G q2B)) (b6 (b4 q26 (I (E q1u))) (H (c5 qu aY) (H (c5 qu fX) (H (c5 qu H8) (H (c5 qu Io) (H (c5 qu E7) (H (d9 (N (I q3o)) (H (c5 qu E7) (H (c5 qu Io) a6)) (G (I q2))) a6)))))) yY) (c0 q1B (c4 63 (N q1U) (b6 (b4 q26 (F (E q1u))) (H (a3 (N (I q2B)) Ik) a6) (E (I q2))) (c0 (N (F q2A)) (c4 fh q2X (b6 (b4 q26 (E (I q1u))) (H (c5 q3Y fZ) a6) (F (I q2))) (c0 (N (E q3E)) (c4 4032 q2c (o8 [63,fr,fh] (c5 q1z (a3 (N (F q2l)) gD))) (c0 (O (E q3E)) (c4 fl q2Z (b6 (b4 q26 (E (F q1u))) (H (a3 (O (G q3E)) Fl) a6) (F (F q2))) (c0 (N (G q3E)) (b6 (b4 q26 (I (F q1u))) (H B2 (H (a8 3071 B1) (H E7 (H Z6 (H H5 (H H8 (H (a8 3071 T6) a6))))))) zA)))))))))))) (H (d9 (N (F q3o)) (H E7 a6) (G (G q3))) (H (a8 3071 N2) (H (a8 3071 (d6 (a3 (O (I q3E)) (b7 At)))) (H eE (H Z0 a6)))))))))))))))))))) zB) (H (i7 i2 i8 (N (I q3E)) Ju) (H (i7 i2 i8 (N (F q3E)) (a3 (O (F q3E)) fJ)) (H (i7 i2 i8 (N (G q4j)) (a3 (O (G q4j)) Ij)) (H (i7 i2 i8 (N (I q4j)) (a3 (O (I q4j)) Iu)) (H (i7 i2 i8 (N (F q4j)) Iv) (H (i7 i2 i8 (N (G q3q)) (a3 (O (G q3q)) Iu)) (H (z4 (b4 q2n (E (E q1w))) (H (a8 3583 Ah) (H (a8 3583 Bg) (H Fx (H Jb (H (a8 3583 Aq) (H gI (H Ab (H Gm (H Hw (H Id (H (i6 (c4 fr q45 (b6 (b4 q21 (G (G q1w))) (H (c5 q46 Bl) a6) (I (G q4))) (c0 q1B (c4 4032 q44 (b6 (b4 q21 (I (G q1w))) (H (a3 (O (F q2m)) gN) a6) (E (E q4))) (c0 (N (G q2E)) (c4 fl (O (F q2h)) (b6 (b4 q21 (F (G q1w))) (H (c5 qk Z9) (H Bt (H (c5 qk R7) (H (c5 qk Ja) (H (a8 3551 L2) (H (a8 3551 Ag) (H (c5 qk gO) a6))))))) (I (E q4))) (c0 (O (G q2E)) (b6 (b4 q21 (G (E q1w))) (H gC (H Z9 (H R7 (H Ja (H (a8 3583 L2) (H Af (H Iq (H (a8 3583 cO) (H gB (H gO a6)))))))))) zG)))))))) a6))))))))))) zH) (H (i7 i2 i8 (O (E q2E)) iS) (H (i7 i2 i8 (O (I q2E)) (a3 (N (E q2E)) Iv)) (H (i7 i2 i8 (O (F q2E)) (a3 (N (I q2E)) Im)) (H (i7 i2 i8 (N (F q2E)) (c5 (O (G q2D)) T1)) (H (i7 i2 i8 (N (E q2D)) (a3 (O (E q2D)) gP)) (H (i7 i2 i8 (O (I q2D)) gP) (H (z4 (b4 q2n (F (I q1w))) (H (a8 3839 S5) (H gR (H (a8 3839 Bg) (H Gh (H fH (H Jc (H gM (H (a3 (N (F q2D)) Je) (H eN (H eI a6)))))))))) zJ) (H (i7 i2 i8 (N (I q3t)) Bo) (H (i7 i2 i8 (O (F q3t)) fM) (H (i7 i2 i8 (O (G q2G)) (c5 (N (G q2G)) Bh)) (H (i7 i2 i8 (O (E q2G)) (c5 (N (E q2G)) T1)) (H (i7 i2 i8 (O (I q2G)) (c5 (N (I q2G)) Bh)) (H (i7 i2 i8 (O (F q2G)) (c5 (N (F q2G)) Bh)) (H (i7 i2 i8 (O (G q3u)) Bh) (H (i7 i2 i8 (N (G q3u)) iG) (H (i7 i2 i8 (N (E q3u)) (a3 (O (E q3u)) Bo)) (H (i7 i2 i8 (O (F q3u)) (c5 (N (F q3u)) Bi)) (H (i7 i2 i8 (O (G q3F)) (c5 (N (G q3F)) Bi)) (H (i7 i2 i8 (O (E q3F)) (c5 (N (E q3F)) Bi)) (H (i7 i2 i8 (O (I q3F)) Im) (H (i7 i2 i8 (N (I q3F)) (d9 (N (F (E o2))) (H Bi a6) (E (F q4)))) (H (i7 i2 i8 (O (F q3F)) cS) (H (z4 (b4 q2n (O (N (I q1L)))) (H fZ (H (a3 (O (F q3v)) (i6 (c4 fg q40 dV (c0 (N (I q2l)) (c4 fm (O (F q1J)) (b6 (b4 q2z (E (F q1w))) (H (c5 (N (F q3F)) cA) a6) (F (F q4))) (c0 (N (E q2l)) (c4 fi (N (E q27)) (b6 (b4 q2z (I (F q1w))) (H (a3 (O (G q3v)) It) a6) (G (G q5))) (c0 (N (I q3v)) (c4 fk (N (E q3v)) (b6 (b4 q2z (F (F q1w))) (H (a3 (N (G q3v)) Jw) a6) (E (G q5))) (c0 (O (I q3v)) (b6 (b4 q2z (G (G q1x))) (H (a8 4091 dX) (H (a3 (O (E q3v)) cT) (H (a8 4091 L6) (H (a8 4091 Ak) (H (a8 4091 Am) (H fK a6)))))) zL))))))))))) (H Gd (H (a8 4079 Pv) (H (a8 4079 Qf) (H Bc (H (a3 (O (F q3z)) R1) (H (a3 (N (F q3z)) R5) a6)))))))) qC) (H (z4 (b4 q2n (N (N (I q1L)))) (H Iw (H (a3 (O (G q3A)) H1) (H Iy (H iF (H Bm (H Bl (H (a3 (N (G q3A)) An) (H (a3 (O (E q3A)) R5) (H Qa a6))))))))) qD) (H (i7 i2 i8 (N (E q3A)) T1) (H (z4 (b4 q2n (G (F q1L))) (H dW (H (a8 4093 x5) (H (a8 4093 Bg) (H fS (H (a3 (O (I q3A)) R6) (H (a3 (N (I q3A)) Ii) (H Ek (H dM (H gD (H Is (H Z8 (H (a3 (N (F q3A)) Ax) a6)))))))))))) qE) (H (z4 (b4 q2n (O (N (G q1M)))) (H Gi (H (a8 4094 Qi) (H Gk (H Bd (H Ej (H (a3 (N (G q3B)) Qg) (H Ii (H Ap (H (a3 (O (I q3B)) Jb) (H (a3 (O (E q3B)) Jb) (H Qd (H (i6 (c4 fm (N (E q3G)) (b6 (b4 (I h6) (E (F q1L))) (H (c5 (N (F q2G)) fG) a6) (I (E q7))) (c0 (O (I q3G)) (c4 ff (N (G q3G)) (b6 (b4 (I h6) (I (F q1L))) (H (a3 (N (I q3B)) Gz) a6) (F (E q7))) (c0 (O (E q3G)) (c4 fk (O (G q3G)) (b6 (b4 (I h6) (F (F q1L))) (H (a3 (O (F q3B)) gN) a6) (G (I q7))) (c0 (N (G q2C)) (b6 (b4 (I h6) (O (G q1M))) (H (a8 4094 Qh) (H (a8 4094 Ae) (H gJ (H Gy (H Qb (H N3 (H T4 (H Qg (H (a3 (N (F q3B)) R8) a6))))))))) qF)))))))) (H (a3 (N (I q3G)) gR) a6))))))))))))) qG) (H (z4 (b4 q2n (F (F q1N))) (H (a8 4095 Ah) (H (a8 4095 M0) (H (a8 4095 Qi) (H (a8 4095 T2) (H (a8 4095 bJ) (H (a8 4095 Z4) (H (a8 4095 Ar) (H (a8 4095 Hd) (H (a8 4095 Go) (H (a8 4095 M2) (H (a8 4095 (d6 (a3 (O (F q3G)) (b7 fW)))) (H (a8 4095 S9) (H (a8 4095 (d6 (i6 (c4 63 q1c (b6 (b4 q2g (N (N (G q1M)))) (H Ej (H (a3 (N (F q3G)) Hn) a6)) (E (I q7))) (c0 q1Q (c4 fl q1D (b6 (b4 q2g (O (E q1M))) (H cR a6) (I (I q7))) (c0 (O (E q3C)) (c4 4032 q1S (b6 (b4 q2g (O (N (E q1M)))) (H Is a6) (F (I q7))) (c0 (N (G q3C)) (c4 fr q1d (b6 (b4 q2g (N (N (E q1M)))) (H Bl a6) (G (F q7))) (c0 (O (G q3C)) (b6 (b4 q2g (O (I q1M))) (H (b7 dZ) (H (b7 Fr) (H (b7 dP) (H (b7 x7) (H (b7 C7) (H (b7 L2) (H (b7 Fs) a6))))))) qH)))))))))))) (H (a8 4095 T0) (H (a8 4095 Qe) (H (a8 4095 Pv) (H (a8 4095 Bg) (H (a8 4095 Aq) (H (a8 4095 S5) (H (a8 4095 wK) (H (a8 4095 Qf) (H (a8 4095 Iz) (H (a8 4095 E6) (H (a8 4095 y9) (H (a8 4095 Fs) (H (a8 4095 Bu) (H (a8 4095 A7) (H (a8 4095 eT) (H (a8 4095 C5) (H (a8 4095 x5) a6)))))))))))))))))))))))))))))) qK) a6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Y2:List (Nat×Nat):=[(25,31),(1,2),(19,20),(13,14),(25,8),(25,26),(7,32),(20,10),(19,28),(10,34),(16,21),(14,9),(13,27),(9,33),(2,0),(10,18),(9,12),(8,6),(7,24),(6,30),(4,23),(3,17),(2,11),(1,29),(0,35)]
abbrev D1:Nat:=11653274628
lemma Lq:D1≠0/\D1≠c9:=by decide +kernel
lemma lU:y8 (Mq.map (fun p=>(D1:ℕ).testBit (6*p.1.val+p.2.val)))=D1:=by decide +kernel
lemma nG:m6 Y2 c9=c9:=by decide +kernel
lemma mS:m6 Y2 D1=i0&&&c9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mR:(M5 c9).image (m6 Y2)=M5 c9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Dz g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11653274628:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j4 c9 (M5 c9) (h7 C3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp oD i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h7 C3 i=0
      . exact Or.inl hx0
      . by_cases hx1:h7 C3 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (nC Mt (Nat.le_of_not_lt h))
 have hfin:h7 (Q0 C.gates C3) C.output=D1:=by
  rw [← lU,h7,nJ,List.map_map]
  congr 1;unfold C3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O5 (nu2:=1) (nK D1 C.gates hF Lq.1 Lq.2 12 C3 (M5 c9) Mt oW hinv C.output hfin) hs (by rw [jK];exact hN)
 have moved:=Ku Y2 c9 D1 14 1 (M5 c9) hb
 rw [nG,mS,mR] at moved
 exact mY moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem pT (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11653274628:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125148__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ec:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,7]⟩,⟨.or,[4,9]⟩,⟨.or,[8,12]⟩,⟨.or,[5,10]⟩,⟨.and,[13,14]⟩,⟨.or,[15,16]⟩,⟨.or,[1,13]⟩,⟨.or,[7,18]⟩,⟨.or,[11,17]⟩,⟨.or,[15,19]⟩,⟨.not,[21]⟩,⟨.or,[3,14]⟩,⟨.and,[22,23]⟩,⟨.and,[19,20]⟩,⟨.or,[24,25]⟩],26⟩
theorem pN:PEqualNP.MetaComplexity.FanInTwo Ec:=by
 intro g hg
 simp only [Ec,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125148__k15_aux
open PEqualNP.Outside.V_meta_125148__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125148__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11653274628 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11653274628 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ec, pN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => pT C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
