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
namespace PEqualNP.Outside.V_meta_124705__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, or_eq_false_iff → BP, toNat_true → BQ, and_self → CB
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BE, any_eq_false → BG, getElem?_eq_none → BH, mem_append_right → BJ, mem_flatMap → BK, filter_cons → BL, reverse_nil → BM, perm_middle → BN, reverse → BU, toFinset_cons → BW, mem_singleton → BX, getElem?_map → BZ
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, testBit_shiftRight → BF, sub → BO, le_succ_of_le → BY, xor_assoc → CA, mul → CC, pow → CD
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AQ, union_subset_union_right → AR, mem_image_of_mem → AU, disjoint_empty_right → AW, filter_insert → AX, singleton_injective → AY, mem_union → AZ, insert_erase → BR, notMem_empty → BS, empty_subset → BT, insert_comm → BV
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
def n4:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def Pv (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t6 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Pv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j1:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t6 bop uop AB s z s'/\j1 nu zs s') \/
   (0 < nu/\t6 bop uop AC s z s'/\j1 (nu - 1) zs s')
variable {bop uop goal}
lemma E3 {k e d:ℕ} {o:ac α} (h:l6 bop uop goal k e o) (g:e<=d):l6 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma O6 {k n c nu2:ℕ} {f:ac α} (h:l6 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l6 bop uop goal n nu2 f:=by
 have i:l6 bop uop goal k nu2 f:=E3 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma J3 {k nu:ℕ} {f e:ac α} (h:l6 bop uop goal k nu f) (c:f ⊆ e):l6 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Ev {u un:ℕ} {d j i:ac α} (h:n4 bop uop u un d j) (f:i ⊆ j):n4 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Ok {u un m f:ℕ} {d r:ac α} (p:n4 bop uop u un d r) (s:l6 bop uop goal m f r):l6 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using E3 (J3 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Nx {u un:ℕ} {c d:ac α} (h:n4 bop uop u un c d):n4 bop uop (u+1) un c d:=inl h
lemma Nz {u un:ℕ} {d g:ac α} (h:n4 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n4 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Oa {u un:ℕ} {d m:ac α} (h:n4 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n4 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Nv {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n4 bop uop u un h s) (p:t6 bop uop e s z m):n4 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Ev (Nz o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Ev (Oa o l i) (bR z d)
lemma Nw {d c:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal d g s) (i:d<=c):j1 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Oi {k nu:ℕ} {l:ac α} (h:l6 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j1 bop uop goal nu m s:=by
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
      simpa[c,BR f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BY d,t,sub,Nw g (by omega)⟩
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
      simpa[c,BR f] using g
lemma No {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):l6 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,J3 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,J3 m e⟩)
lemma p6 {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma oZ (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:j1 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma pA (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:j1 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Fd (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:j1 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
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
def O3 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Pv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n2:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (O3 bop uop AB ls s z s'/\n2 nu z zs s') \/
   (0 < nu/\O3 bop uop AC ls s z s'/\n2 (nu - 1) z zs s')
variable {bop uop goal}
lemma o3 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:n2 bop uop goal nu p j s):j1 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma pH {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:n2 bop uop goal nu m i s) (l:s.card=i.length+1):n2 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=p6 (o3 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma qO {o m:aa} {s0 s1 s2:ac ℕ} {c j:ℕ} (h1:t6 bop uop o s0 c s1) (h2:t6 bop uop m s1 j s2) (b2:¬ O3 bop uop m c s1 j s2):(∃ d2 ⊆ s0,t6 bop uop o d2 c s2)\/(j < c/\∃ sm,t6 bop uop m s0 j sm/\t6 bop uop o sm c s2):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ cb _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cs (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ cb _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BR z).symm;have r:c ∉ r1:=fun t=>i (l ▸ br _ t)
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
def K4:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\K4 xs ys)
 | _,_=>False
lemma pG (c:W ℕ) {e d:W ℕ} (h:K4 e d):K4 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma rE:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ K4 m h:=by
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
def u4 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t6 bop uop AB s0 z sm/\u4 bop uop un zs sm s) \/
   (0 < un/\t6 bop uop AC s0 z sm/\u4 bop uop (un - 1) zs sm s)
lemma pU {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:u4 bop uop d p f l) (s:u4 bop uop e q l j):u4 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma qP {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:u4 bop uop un p f e) (g:t6 bop uop c e z d):u4 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply pU h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma oP {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:u4 bop uop d p f j) (r:j1 bop uop goal e q j):j1 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma pD {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:u4 bop uop un p r s):n4 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n4 bop uop u d f o->u4 bop uop c p o l ->
   n4 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Nv q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Nv q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma oV:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),u4 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\u4 bop uop c L e d/\t6 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BQ];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma pS {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j1 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j1 bop uop goal o ys l3)->¬ K4 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->u4 bop uop h m s0 s->j1 bop uop goal f l s->n2 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    t6 bop uop p s z2 c ->
    j1 bop uop goal i l c ->
    O3 bop uop p (m.getLastD 0) s z2 c /\
    n2 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:O3 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,s2,hz,hs,s1⟩;exact ⟨A,m0,s2,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BU h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      oV d.reverse h z1 s0 s (hp ▸ b0)
     rcases qO o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n4 bop uop d.reverse.length e1 d3 l3 :=
        Ev (pD p0 a0) e4
       have a2:j1 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BQ];omega,q,by simpa using e⟩⟩
       have l1:l6 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using No a2
       have h0:l6 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        E3 (Ok k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Oi h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,bc,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:j1 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:j1 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BQ];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BQ];omega,d1,by simpa using h1⟩⟩
       have e3:j1 bop uop goal o ys s0 :=
        Nw (oP a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:K4 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact pG d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u4 bop uop (h+p.toNat) (m++[z2]) s0 c:=qP b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma qR {k nu:ℕ} {g:ac ℕ} (h:l6 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n2 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Oi h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j1 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j1 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  rE t (fun xs=>∃ s ⊆ g,j1 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=pS y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma sX {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma tL {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma Ep {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 sX L f c e d
lemma E0 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 tL L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma sZ {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma X1 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma tJ {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma i5 (a b:ℕ):land a b=a&&&b:=rfl
lemma i2 (a b:ℕ):lor a b=a|||b:=rfl
lemma x0 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i7 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Z3 (x l:ℕ):d7 x l=(x/64^l) % 64:=by
 unfold d7;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma p9 (x:ℕ):d7 x 0=x % 64:=by rw[Z3];simp
lemma p8 (x l:ℕ):d7 x (l+1)=d7 (x/64) l:=by rw[Z3,Z3,Nat.div_div_eq_div_mul,ch,ci]
lemma x7 (x y l:ℕ):d7 (x&&&y) l=d7 x l&&&d7 y l:=by unfold d7;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma w3 (x y l:ℕ):d7 (x|||y) l=d7 x l|||d7 y l:=by unfold d7;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fa:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 x l+d7 y l < 64)->x+y < 64^L/\∀ l < L,d7 (x+y) l=d7 x l+d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[p9] using c 0 (AG L)
  have d:∀ l < L,d7 (x/64) l+d7 (y/64) l < 64:=fun l h=>by
   simpa[p8] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[p9,p9,p9,f]
    | succ l=>rw[p8,p8,p8,g];exact e l (cw h)
lemma n3:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 y l<=d7 x l)->x - y < 64^L/\∀ l < L,d7 (x - y) l=d7 x l - d7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[p9] using g 0 (AG L)
  have c:∀ l < L,d7 (y/64) l<=d7 (x/64) l:=fun l e=>by
   simpa[p8] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d7 b l<=d7 a l)->b<=a:=by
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
def g7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g7 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma v9:∀ (L x:ℕ),x < 64^L->(x&&&g7 L=g7 L<->∀ l < L,32<=d7 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g7]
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
  rw[d];unfold g7;have t:(32+64*g7 L) % 64=32:=by omega
  have y:(32+64*g7 L)/64=g7 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[p9];exact z
    | succ l=>rw[p8];exact m l (cw p)
  . intro h;exact ⟨by simpa[p9] using h 0 (AG L),
     fun l p=>by simpa[p8] using h (l+1) (BA p)⟩
lemma X4 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d7 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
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
lemma v8 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Gi {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Z9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma rM {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma qD {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma qQ {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma rN {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma rV {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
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
lemma qV (L:ℕ):o5 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold o5;rw[ch,ci];omega
lemma Ey (L l:ℕ) (e:l < L):d7 (o5 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold o5;cases l with
  | zero=>rw[p9];omega
  | succ l =>
   rw[p8];have c:(1+64*o5 L)/64=o5 L:=by omega
   rw[c];exact d l (cw e)
lemma oU (L:ℕ):g7 L=32*o5 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g7 o5;rw[c];omega
lemma qI (L:ℕ):shiftRight (g7 L) 5=o5 L:=by
 change (g7 L)>>>5=o5 L;rw[Nat.shiftRight_eq_div_pow,oU];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Fz (x y l:ℕ):d7 (x^^^y) l=d7 x l^^^d7 y l:=by unfold d7;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma qE:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d7 x l=d7 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[p9] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[p8] using c (l+1) (BA h))
  omega
lemma rW {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma sH {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Y6 (a b:ℕ):a<=a|||b:=by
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
lemma I7 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Y6 (a&&&b) a
lemma Fe (a b:ℕ):a&&&b<=b:=by rw[bj];exact I7 b a
lemma Gc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Y6 a b
end BitPacked
section MaskOps
def f7 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g8 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j4 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma tB (M a b:ℕ):f7 M a b=f7 M b a:=by simp[f7,bj,bh,Finset.pair_comm]
lemma C4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma E9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma O5 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma O4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ob {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j4 c o (a&&&c)) (p:j4 c o (b&&&c)) (q:z ∈ f7 M a b):j4 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f7 c t s):=by
 simp only[f7,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[C4] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,C4];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[E9] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,O4 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,O4 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Oc {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j4 c h (a&&&c)) (i:z ∈ g8 M a):j4 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g8 c o):=by
 simp only[g8,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[O5 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def h7 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma A6 (c w:ℕ):h7 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h7;simp
lemma Fw {d x y:ℕ} {c:ac ℕ} (h:j4 d c y):j4 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma X3 {c a b z:ℕ} {h:ac ℕ} (d:h7 c a=AC) (e:j4 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j4 c h (z&&&c):=by
 rcases (A6 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[C4,g];exact inl (by simp)
 . rw[E9,g,Nat.zero_or];exact e
 . rw[C4,f,bj,bi,cg];exact e
 . rw[E9,f,bh,O4 (by rw[bi,cg])];exact inr (inl rfl)
lemma Nj {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),j1 (f7 M) (g8 M) f nu zs s->(∀ w ∈ s,j4 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h7 d w=AC)).card<=zs.length/\l6 (f7 d) (g8 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h7 d f=AB:=by cases h:h7 d f;rfl;exact ((A6 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>h7 d w=AC)=∅:=by ext x;simp only[be,bf,BS,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j4 d t (w&&&d))->∀ w ∈ insert z c,j4 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Fw (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>h7 d w=AC)).card <= (c.filter (fun w=>h7 d w=AC)).card+(if h7 d a=AC then 1 else 0)+(if h7 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>h7 d w=AC)) (c.filter (fun w=>h7 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>h7 d w=AC)).card <= (if h7 d a=AC then 1 else 0)+(if h7 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h7 d w=AC)).card=(c.filter (fun w=>h7 d w=AC)).card+(if h7 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f7] using (be.mp hz).1
    have v:h7 d a=AC->h7 d b=AC->h7 d z=AC:=fun j l=>by
     rw[A6] at j l ⊢;rcases d3 with rfl | rfl
     . rw[C4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[E9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h7 d a=AC\/h7 d b=AC\/h7 d z=AC
    . have i:j4 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact X3 j a1 d3
       . exact X3 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((A6 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:h7 d a<;>cases l:h7 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ob t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j4 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:h7 d z=h7 d a:=by
     rw[e3,Bool.eq_iff_iff,A6,A6,O5 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h7 d w=AC)).card <= (c.filter (fun w=>h7 d w=AC)).card+(if h7 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if h7 d a=AC then {a} else ∅) (c.filter (fun w=>h7 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h7 d w=AC)).card=(c.filter (fun w=>h7 d w=AC)).card+(if h7 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:h7 d a=AC
    . have i:j4 d t (z&&&d):=((A6 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E3 r (by omega)⟩
    . rcases Oc c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,E3 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def y7:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*y7 l
lemma Ga (l:W aa) (i:ℕ):(y7 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[y7]
 | cons b l c =>
  cases i with
  | zero=>simp only[y7,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[y7];cases b
   . simp
   . simp;omega
lemma Am (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def t9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def t8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma q3k (c:W (ℕ×ℕ)) (w:ℕ):t9 c w=y7 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t9 e w))) (CC 2 (t9 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[Am,f,bu,y7];cases w.testBit d.1<;>simp
lemma q3j (c:W (ℕ×ℕ)) (w:ℕ):t8 c w=y7 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (t8 e w))) (CC 2 (t8 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[Am,f,bu,y7];cases w.testBit d.2<;>simp
lemma Ou {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BZ];by_cases h:r < l.length<;>simp[h]
lemma v4 (c:W (ℕ×ℕ)) (w r:ℕ):(t9 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[q3k,Ga,Ou]
lemma v3 (c:W (ℕ×ℕ)) (w r:ℕ):(t8 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[q3j,Ga,Ou]
lemma tS (c:W (ℕ×ℕ)) (a b:ℕ):t9 c (a&&&b)=t9 c a&&&t9 c b:=by apply au;intro r;rw[aq,v4,v4,v4];split_ifs<;>simp
lemma uK (c:W (ℕ×ℕ)) (a b:ℕ):t9 c (a|||b)=t9 c a|||t9 c b:=by apply au;intro r;rw[ar,v4,v4,v4];split_ifs<;>simp
lemma tQ (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a&&&b)=t8 c a&&&t8 c b:=by apply au;intro r;rw[aq,v3,v3,v3];split_ifs<;>simp
lemma tY (c:W (ℕ×ℕ)) (a b:ℕ):t8 c (a|||b)=t8 c a|||t8 c b:=by apply au;intro r;rw[ar,v3,v3,v3];split_ifs<;>simp
lemma tT {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):t9 c (M^^^a)=(2^c.length - 1)^^^t9 c a:=by
 apply au;intro r;rw[ax,aw,v4,v4];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma tR {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):t8 c (M^^^a)=(2^c.length - 1)^^^t8 c a:=by
 apply au;intro r;rw[ax,aw,v3,v3];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def P1 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Gd (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v7 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Gd (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Gd (p,q)).map fun q=>(p,q))
lemma Fj (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v7 M c d<->g ∈ P1 M c d:=by
 simp only[v7,P1,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Gd (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Ft (M c:ℕ) (e:W ℕ):∀ f ∈ v7 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Fj] at d;simp only[P1,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
inductive j9 where
 | nil:j9
 | cons:J->ℕ->ℕ->j9->j9
inductive g5 where
 | nil:g5
 | cons:J->ℕ->ℕ->ℕ->g5->g5
inductive f0 where
 | nil:f0
 | cons:J->aa->ℕ->ℕ->f0->f0
section FastEval
def y8 (n:ℕ) (f:ℕ->aa):aa:=f n
def W0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j5 (n:ℕ) (f:ℕ->aa):y8 n f=f n:=rfl
lemma Gx {α:Type} (n:ℕ) (f:ℕ->α):W0 n f=f n:=rfl
lemma g2 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma P7 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f6 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g6 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j3 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def F7 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma tU (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j3 c a b s=AC:=by
 unfold j3;simp only[i7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma tF (c a s:ℕ) (h:c=0\/c=a\/c < s):F7 c a s=AC:=by
 unfold F7;simp only[i7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma C8 (c a b s:ℕ):j3 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
 unfold j3;simp only[i7];by_cases i:beq c 0=AC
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
def c6 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma y3 (d:aa):c6 d []=0:=rfl
lemma o6 (d:aa) (w:J) (c:W J):c6 d (w::c)=(e7 d w)|||c6 d c:=rfl
lemma A7 (d:aa) (c e:W J):c6 d (c++e)=c6 d c|||c6 d e:=by
 induction c with
 | nil=>simp[y3]
 | cons x xs f=>simp[o6,f,bg]
lemma y9 (d:aa) (l:W J):c6 d l.reverse=c6 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,A7,c,o6,o6,y3,co,bh]
lemma n1 (d:aa) (c:W J) (r:ℕ):(c6 d c).testBit r=c.any (fun w=>(e7 d w).testBit r):=by
 induction c with
 | nil=>simp[y3]
 | cons w c e=>simp[o6,e]
def c9 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def K7 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=K7 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,s2::_=>lor (e7 d w2) s2::e
  | _,[]=>[0]
lemma sL (d:aa):∀ c:W J,K7 d c=match c with | []=>[] | _::e=>c6 d e::K7 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold K7
   simp only[f];rfl
lemma h5 (c:W J):c9 c=c6 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c9 c)=lor w.s0 (c6 AB c);rw[d]
lemma k5 (c:W J):e8 c=c6 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e8 c)=lor w.s1 (c6 AC c);rw[d]
def i8:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i8 tl)
lemma W6 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(i8 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[i8,i2,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma On {w:J} {ws:W J} (d:w ∈ ws):w.tt<=i8 ws :=
 Gc (fun _ c=>W6 d c)
lemma qT {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (i8 ws) :=
 Gc fun r h=>by
  simp only[i2,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (W6 e d)
lemma qU {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=i8 ws :=
 Gc fun r h=>by
  simp only[i2,ar,ae] at h
  rcases h with f | e
  . exact W6 d f
  . exact W6 c e
def f3:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma J5 (c:W J):AV (f3 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma rO (d:aa) (c:W J):c6 d (f3 c)=c6 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f3,o6,y9]
lemma E4 (c:W J):c9 (f3 c)=c9 c:=by rw[h5,h5,rO]
def j7:W J->j9
 | []=>.nil
 | w::tl=>.cons w (c9 tl) (lor w.tt (i8 tl)) (j7 tl)
def e5:W J->g5
 | []=>.nil
 | w::tl=>.cons w (e8 tl) (c9 tl) (lor w.tt (i8 tl)) (e5 tl)
def f4 (ck:J->aa):W J->f0
 | []=>.nil
 | w::tl=>.cons w (ck w) (e8 tl) (lor w.tt (i8 tl)) (f4 ck tl)
def P5 (l:j9):W J:=j9.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m9 (l:g5):W J:=g5.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m5 (l:f0):W J:=f0.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma qS (c:W J):P5 (j7 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::P5 (j7 d)=w::d;rw[e]
lemma k4 (c:W J):m9 (e5 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m9 (e5 d)=w::d;rw[e]
lemma o4 (e:J->aa) (c:W J):m5 (f4 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m5 (f4 e d)=w::d;rw[f]
def Z5 (ws:W J) (s0 tt:ℕ) (sl:j9) (k:ℕ->ℕ->j9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j9->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def Z6 (ws:W J) (s0 s1 tt:ℕ) (sl:g5) (k:ℕ->ℕ->ℕ->g5->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g5->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def Y7 (ws:W J) (s0 s1 tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def X5 (ws:W J) (s0 s1 dup tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def O8 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:f0) (k:ℕ->ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->f0->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def Q2 (ws:W J) (k:ℕ->g5->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Z6 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Gu (pz d:ℕ) (ws:W J) (k:ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>O8 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Pk (ws:W J) (k:ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Y7 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Ow (ws:W J) (k:ℕ->ℕ->f0->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>X5 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Gw (ws:W J) (k:ℕ->j9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Z5 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma rP (d:W J):∀ c k,Z5 d (c9 c) (i8 c) (j7 c) k=k (c9 (d.reverse++c)) (i8 (d.reverse++c)) (j7 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Z5 e (c9 (w::c)) (i8 (w::c)) (j7 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma rQ (d:W J):∀ c k,Z6 d (c9 c) (e8 c) (i8 c) (e5 c) k=k (c9 (d.reverse++c)) (e8 (d.reverse++c)) (i8 (d.reverse++c)) (e5 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Z6 e (c9 (w::c)) (e8 (w::c)) (i8 (w::c)) (e5 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma qA (d:W J):∀ c k,Y7 d (c9 c) (e8 c) (i8 c) (f4 (fun _=>AB) c) k=k (c9 (d.reverse++c)) (e8 (d.reverse++c)) (i8 (d.reverse++c)) (f4 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Y7 e (c9 (w::c)) (e8 (w::c)) (i8 (w::c)) (f4 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma rH (e c:ℕ) (f:W J):∀ d k,O8 e c f (c9 d) (e8 d) (i8 d) (f4 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c9 (f.reverse++d)) (e8 (f.reverse++d)) (i8 (f.reverse++d)) (f4 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f4 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f4,j]
  change AA (motive:=fun _=>aa)
   (O8 e c g (c9 (w::d)) (e8 (w::d)) (i8 (w::d)) (.cons w AB (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (O8 e c g (c9 (w::d)) (e8 (w::d)) (i8 (w::d)) (.cons w AC (e8 d) (lor w.tt (i8 d)) (f4 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma Aa (c:W J) (k:ℕ->j9->aa):Gw c k=k (c9 c) (j7 (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Z5 d (c9 []) (i8 []) (j7 []) _=_;rw[rP];simp only[AK,f3,j7];congr 1;change lor a.s0 (c9 d.reverse)=lor a.s0 (c9 d);rw[h5,h5,y9]
lemma F4 (c:W J) (k:ℕ->g5->aa):Q2 c k=k (c9 c) (e5 (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Z6 d (c9 []) (e8 []) (i8 []) (e5 []) _=_;rw[rQ];simp only[AK,f3,e5];congr 1;change lor a.s0 (c9 d.reverse)=lor a.s0 (c9 d);rw[h5,h5,y9]
lemma Z4 (e c:ℕ) (d:W J) (k:ℕ->f0->aa):Gu e c d k=k (c9 d) (f4 (fun w=>beq (land (sub e w.c) c) c) (f3 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change O8 e c f (c9 []) (e8 []) (i8 []) (f4 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[rH];simp only[AK,f3,f4];congr 1;change lor a.s0 (c9 f.reverse)=lor a.s0 (c9 f);rw[h5,h5,y9]
lemma Ox (c:W J) (k:ℕ->f0->aa):Pk c k=k (c9 c) (f4 (fun _=>AB) (f3 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Y7 d (c9 []) (e8 []) (i8 []) (f4 (fun _=>AB) []) _=_;rw[qA];simp only[AK,f3,f4];congr 1;change lor a.s0 (c9 d.reverse)=lor a.s0 (c9 d);rw[h5,h5,y9]
def f2:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f2 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f2 tl)|||d9 tl
lemma O7 (c d:W J):f2 (c++d)=f2 c|||f2 d:=by
 induction c with
 | nil=>simp[f2]
 | cons w tl e=>simp[f2,e,bg]
lemma Z1 (d c:W J):d9 (d++c)=(f2 d&&&f2 c)|||d9 d|||d9 c:=by
 induction d with
 | nil=>simp[f2,d9]
 | cons w e f=>simp only[cd,d9,f2,O7,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f2 e).testBit r<;>cases (f2 c).testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>rfl
lemma J4 (l:W J):f2 l.reverse=f2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,O7,c];simp[f2,bh]
lemma Ol (c:W J):f2 c=e8 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f2 d=lor w.s1 (e8 d);rw[e];rfl
lemma O2 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,Z1,J4,c];simp only[f2,d9,co,Nat.and_zero];rw[bj,bh]
lemma Fv (c:W J):d9 (f3 c)=d9 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f3,d9,J4,O2]
lemma pB (d:W J):∀ c k,X5 d (c9 c) (e8 c) (d9 c) (i8 c) (f4 (fun _=>AB) c) k=k (c9 (d.reverse++c)) (e8 (d.reverse++c)) (d9 (d.reverse++c)) (i8 (d.reverse++c)) (f4 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (d9 c) (land w.s1 (e8 c))=d9 (w::c):=by
   rw[<- Ol];change d9 c|||(w.s1&&&f2 c)=(w.s1&&&f2 c)|||d9 c;exact bh _ _
  change X5 e (c9 (w::c)) (e8 (w::c)) (lor (d9 c) (land w.s1 (e8 c))) (i8 (w::c)) (f4 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Oe (d:W J) (k:ℕ->ℕ->f0->aa):Ow d k=k (c9 d) (d9 d) (f4 (fun _=>AB) (f3 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change X5 c (c9 []) (e8 []) (d9 []) (i8 []) (f4 (fun _=>AB) []) _=_;rw[pB];simp only[AK,f3,f4]
  have e:lor a.s0 (c9 c.reverse)=c9 (a::c):=by
   change lor a.s0 (c9 c.reverse)=lor a.s0 (c9 c);rw[h5,h5,y9]
  have f:lor (d9 c.reverse) (land a.s1 (e8 c.reverse))=d9 (a::c):=by
   rw[<- Ol,J4,O2];change d9 c|||(a.s1&&&f2 c)=(a.s1&&&f2 c)|||d9 c;exact bh _ _
  rw[e,f]
lemma Fx (c:W J) (r:ℕ):(f2 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f2]
 | cons w tl d=>simp[f2,d]
lemma I5 (i:W J) (r:ℕ):(d9 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[d9,ar,aq,BP,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f2 q).testBit r=AC:=by
     rw[Fx,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f2 q).testBit r=AC:=by
     rw[Fx,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w5 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma z3 (c:W J):∀ s d k,w5 c s d k=k (s|||f2 c) (d|||(s&&&f2 c)|||d9 c):=by
 induction c with
 | nil=>intro s d k;simp[w5,f2,d9]
 | cons w e f =>
  intro s d k;change w5 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f2,i2,bg]
  . simp only[f2,d9,i2,i5];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f2 e).testBit r<;>cases (d9 e).testBit r<;>rfl
def Pm (ws:g5) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g5.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma rZ (c:g5):∀ s d k,Pm c s d k=w5 (m9 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def l7 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z7 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n0 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>z7 d w|||n0 d tl
lemma Y4 (c:ℕ) (d e:W J):n0 c (d++e)=n0 c d|||n0 c e:=by
 induction d with
 | nil=>simp[n0]
 | cons w tl f=>simp[n0,f,bg]
lemma Fi (c:ℕ) (l:W J):n0 c l.reverse=n0 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,Y4,d];simp[n0,bh]
lemma qY (c:ℕ) (d:W J) (r:ℕ):(n0 c d).testBit r=d.any (fun w=>(z7 c w).testBit r):=by
 induction d with
 | nil=>simp[n0]
 | cons w tl e=>simp[n0,e]
def o7 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Z0 (c:ℕ) (e:W J):∀ d k,o7 c e d k=(e.all (l7 c)&&k (d|||n0 c e)):=by
 induction e with
 | nil=>intro d k;simp[o7,n0]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (o7 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (o7 c f (lor d w.a0) k) (o7 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i7,g,all_cons,l7,z7,n0,i2,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def P4 (d:ℕ) (ws:g5) (e:ℕ) (k:ℕ->aa):aa:=g5.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma rY (c:ℕ) (e:g5):∀ d k,P4 c e d k=o7 c (m9 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (P4 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (P4 c f (lor d w.a0) k) (P4 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def l4 (f:ℕ) (ws:W J):aa:=w5 ws 0 0 fun _ d=>let e:=xor f d;o7 e ws 0 fun g=>beq g f
lemma E8 (c:ℕ) (d:W J):l4 c d=(d.all (l7 (c^^^d9 d))&&beq (n0 (c^^^d9 d) d) c):=by unfold l4;rw[z3,Z0];simp
def Fm (k h g f:ℕ) (i j:W J) (e:g5):aa :=
 w5 i g 0 fun s1 d1 =>
 w5 j s1 d1 fun s2 d2 =>
 Pm e s2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    o7 d i l fun c1 =>
    o7 d j c1 fun c2 =>
    P4 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A3 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma X2 (g:ℕ) (f:J) (d e:W J) (c:g5):Fm g f.s0 f.s1 f.a0 d e c=l4 g (f::f5 d e (m9 c)):=by
 unfold Fm;rw[z3,z3,rZ,z3,E8]
 have i :
   ((((0|||(f.s1&&&f2 d)|||d9 d) |||
    ((f.s1|||f2 d)&&&f2 e)|||d9 e) |||
    (((f.s1|||f2 d)|||f2 e)&&&f2 (m9 c))|||d9 (m9 c))) =
   d9 (f::f5 d e (m9 c)):=by
  simp only[f5,d9,Z1,O7,O2,J4];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f2 d).testBit r<;>cases (d9 d).testBit r <;>
  cases (f2 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f2 (m9 c)).testBit r<;>cases (d9 (m9 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (f::f5 d e (m9 c)) from congrArg (g^^^·) i];set h:=g^^^d9 (f::f5 d e (m9 c))
 simp only[i7,rY,Z0,f5,all_cons,all_append,all_reverse,
  l7,z7,n0,Y4,Fi,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Gb (ws:f0) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=f0.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Os (c:f0):∀ s d k,Gb c s d k=w5 (m5 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def C6 (d:ℕ) (ws:f0) (e:ℕ) (k:ℕ->aa):aa:=f0.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Oq (c:ℕ) (e:f0):∀ d k,C6 c e d k=o7 c (m5 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (C6 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (C6 c f (lor d w.a0) k) (C6 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def I4 (j m k l:ℕ) (e:J) (h i:W J) (f:f0):aa :=
 w5 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w5 i s1 d1 fun s2 d2 =>
 Gb f s2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (o7 d h (lor g e.s0) fun c1 =>
      o7 d i c1 fun c2 =>
      C6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o7 d h (lor g e.a0) fun c1 =>
      o7 d i c1 fun c2 =>
      C6 d f c2 fun c3=>beq c3 j)
     (o7 d h (lor g e.s1) fun c1 =>
      o7 d i c1 fun c2 =>
      C6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Nl (i:ℕ) (h c:J) (e f:W J) (d:f0):I4 i h.s0 h.s1 h.a0 c e f d=l4 i (h::c::f5 e f (m5 d)):=by
 unfold I4;rw[z3,z3,Os,z3,E8]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f2 e)|||d9 e) |||
    ((lor h.s1 c.s1|||f2 e)&&&f2 f)|||d9 f) |||
    (((lor h.s1 c.s1|||f2 e)|||f2 f)&&&f2 (m5 d))|||d9 (m5 d))) =
   d9 (h::c::f5 e f (m5 d)):=by
  simp only[f5,d9,f2,Z1,O7,O2,J4,i5,i2];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f2 e).testBit r <;>
  cases (d9 e).testBit r<;>cases (f2 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f2 (m5 d)).testBit r<;>cases (d9 (m5 d)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (h::c::f5 e f (m5 d)) from congrArg (i^^^·) j];set g:=i^^^d9 (h::c::f5 e f (m5 d))
 simp only[i7,Oq,Z0,f5,all_cons,all_append,all_reverse,
  l7,z7,n0,Y4,Fi,i2,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def W7 (k h g f:ℕ) (i j:W J) (e:f0):aa :=
 w5 i g 0 fun s1 d1 =>
 w5 j s1 d1 fun s2 d2 =>
 Gb e s2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   o7 d i l fun c1 =>
   o7 d j c1 fun c2 =>
   C6 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma W3 (g:ℕ) (f:J) (d e:W J) (c:f0):W7 g f.s0 f.s1 f.a0 d e c=l4 g (f::f5 d e (m5 c)):=by
 unfold W7;rw[z3,z3,Os,z3,E8]
 have i :
   ((((0|||(f.s1&&&f2 d)|||d9 d) |||
    ((f.s1|||f2 d)&&&f2 e)|||d9 e) |||
    (((f.s1|||f2 d)|||f2 e)&&&f2 (m5 c))|||d9 (m5 c))) =
   d9 (f::f5 d e (m5 c)):=by
  simp only[f5,d9,Z1,O7,O2,J4];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f2 d).testBit r<;>cases (d9 d).testBit r <;>
  cases (f2 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f2 (m5 c)).testBit r<;>cases (d9 (m5 c)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (f::f5 d e (m5 c)) from congrArg (g^^^·) i];set h:=g^^^d9 (f::f5 d e (m5 c))
 simp only[i7,Oq,Z0,f5,all_cons,all_append,all_reverse,
  l7,z7,n0,Y4,Fi,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Go (d:ℕ) (ws:W J)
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
lemma Oy (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Go c s r q p o=match s.filter (fun w=>!l7 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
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
       . have:=i [d,w] (succ d.tt) (succ w.tt) (inr (inr ⟨d,w,rfl,rfl,rfl⟩));simpa only[cd,cl,Nat.beq,i7,↓reduceIte] using this
       . simp only[cd,Nat.beq,i7];rfl
     . simp only[an,ah,ad,↓reduceIte];exact i g e h f
   . simp only[al,ah,ad,↓reduceIte];exact i g e h f
 unfold Go;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Ph (d:ℕ) (ws:f0)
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
lemma Op (d:ℕ) (m:f0) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Ph d m j i h g=Go d (m5 m) j i h g:=by
 have o:∀ (l:f0) (c e:ℕ),
   f0.rec (motive:=fun _=>ℕ->ℕ->aa)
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
def G1 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma uL (z:ℕ) (c:W J):G1 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (G1 z d) AC (beq z x.tt)=_;rw[i7,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w6 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (G1 z ws)) AB (beq z d)) AB (beq z 0)
def n9 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (G1 z ws)) AB (beq z 0)
def o2 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (G1 z ws)) AB (beq z d)
lemma Ov {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):w6 c z d=AC:=by
 unfold w6;simp only[i7,uL]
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
lemma pE {c z:ℕ} {d:W J} (h:w6 c z d=AC):n9 z d=AC:=by unfold w6 at h;unfold n9;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G1 z d<;>simp_all
lemma pN {c z:ℕ} {d:W J} (h:w6 c z d=AC):o2 c z d=AC:=by unfold w6 at h;unfold o2;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G1 z d<;>simp_all
def Ig (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Pu (d:W J):∀ c k,Ig d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Ig d (x::c) k=_;rw[e];simp
def Gy (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Pq (d c:W J):∀ k,Gy d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Gy e c (fun r=>k (x::r))=_;rw[f];rfl
def Gj (l:j9) (d:W J) (k:W J->aa):aa :=
 j9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Gk (l:g5) (d:W J) (k:W J->aa):aa :=
 g5.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Ge (l:f0) (d:W J) (k:W J->aa):aa :=
 f0.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Pd (l:j9):∀ c k,Gj l c k=k ((P5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Gj d (w::c) k=_;rw[e];simp[P5]
lemma Pe (l:g5):∀ c k,Gk l c k=k ((m9 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Gk d (w::c) k=_;rw[e];simp[m9]
lemma Pc (l:f0):∀ c k,Ge l c k=k ((m5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Ge d (w::c) k=_;rw[e];simp[m5]
def t5:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t5 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Fk (c:W J) (h:J):t5 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t5 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def m3 (f e d:W J):W J :=
 match t5 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma sF (c:W J) (h:J) (e d:W J):m3 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[m3,Fk]
lemma A8 (f e c:W J):AV (m3 f e c) (f5 f e c):=by
 unfold m3 f5;cases f with
 | nil=>simp only[t5,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Fk,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def O1 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Gy e initP fun m=>k hasH h m)
lemma Fh (f g:W J) (k:aa->J->W J->aa):O1 f g k=match t5 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c AC x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match t5 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,t5 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t5 i).trans (Fk _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t5,r])
 unfold O1;rw[v];cases t5 f with
 | none=>simp[Pq]
 | some p=>simp[Pq]
def Af (e f:W J) (d:j9) (k:W J->aa):aa :=
 O1 e f fun hasH h m=>Gj d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z8 (e f:W J) (d:g5) (k:W J->aa):aa :=
 O1 e f fun hasH h m=>Gk d m fun r0=>AA (k r0) (k (h::r0)) hasH
def z6 (e f:W J) (d:f0) (k:W J->aa):aa :=
 O1 e f fun hasH h m=>Ge d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma sT (d e:W J) (c:j9) (k:W J->aa):Af d e c k=k (m3 d e (P5 c)):=by
 unfold Af m3;rw[Fh];cases t5 d with
 | none=>simp[Pd]
 | some p=>simp[Pd]
lemma t4 (d e:W J) (c:g5) (k:W J->aa):z8 d e c k=k (m3 d e (m9 c)):=by
 unfold z8 m3;rw[Fh];cases t5 d with
 | none=>simp[Pe]
 | some p=>simp[Pe]
lemma z4 (d e:W J) (c:f0) (k:W J->aa):z6 d e c k=k (m3 d e (m5 c)):=by
 unfold z6 m3;rw[Fh];cases t5 d with
 | none=>simp[Pc]
 | some p=>simp[Pc]
lemma tD {f e:W J} (h:AV f e):f2 f=f2 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f2,g]
 | swap x y l=>simp[f2,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma tC {f e:W J} (h:AV f e):d9 f=d9 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=tD ‹_›;simp[d9,i,g]
 | swap x y l=>simp only[d9,f2];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f2 l).testBit r<;>cases (d9 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma rX (c:ℕ) {g f:W J} (h:AV g f):n0 c g=n0 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[n0,i]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Ot (c:ℕ) {e d:W J} (h:AV e d):l4 c e=l4 c d:=by
 rw[E8,E8,tC h,rX _ h]
 have f:e.all (l7 (c^^^d9 d))=d.all (l7 (c^^^d9 d)):=by
  cases i:e.all (l7 (c^^^d9 d))<;>cases g:d.all (l7 (c^^^d9 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (l7 (c^^^d9 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (l7 (c^^^d9 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma C2 (f:ℕ) (g:J) (d e c:W J):l4 f (g::m3 d e c)=l4 f (g::f5 d e c) :=
 Ot f (List.Perm.cons g (A8 d e c))
lemma W4 (g:ℕ) (h c:J) (e f d:W J):l4 g (h::c::m3 e f d)=l4 g (h::c::f5 e f d) :=
 Ot g (List.Perm.cons h (List.Perm.cons c (A8 e f d)))
lemma J8 (d:aa) {g f:W J} (h:AV g f):c6 d g=c6 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[o6,i]
 | swap x y l=>simp[o6,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def w7 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Pi (c:ℕ) (d:W J):w7 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w7];rfl
  | cons _ _=>simp[w7]
def w8 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def B5 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h9 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y5 (c:W J):h9 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h9 _+1=_+1;rw[d]
def j6 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j8 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Gp (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c9 l) (c9 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Ig l j fun r =>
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
     (w6 k tt ws))
    (beq (land f d) d))
  (F7 ls a.tt tt)
def u5 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (Gp k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev t1:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g5->ℕ->aa
abbrev u8:=J->aa->J->aa->ℕ->ℕ->W J->W J->f0->ℕ->aa
abbrev M9:=J->J->W J->W J->j9->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def A5 (j m:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def N3 (ls:ℕ) (m j:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def N2 (ls:ℕ) (g m:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def D2 (ls:ℕ) (j:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def D0 (j:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def D1 (ls:ℕ) (m j:t1) (a:J) (k:W J) (l:g5) (m0:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (D0 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def D3 (f i:t1) (l2:g5) (d:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (A5 f i a h g [] e d))
  l2 d p1 p0
def L1 (ls:ℕ) (e h:t1) (l2:g5) (d:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (N2 ls e h a i g [] f d) (N3 ls e h a i g [] f d) (ble a.tt ls))
     (A5 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def D4 (ls:ℕ) (i g:t1) (l2:g5) (d:W J) (p1 p0:ℕ):aa :=
 g5.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (D1 ls i g a2 h e [] f d) (D2 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def o9 (ls:ℕ) (d e:t1) (l2:g5):aa :=
 AA
  (g5.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (L1 ls d e l2 [] 0 0)
     (AA (D4 ls d e f [a] a.s1 a.s0) AC (A5 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (D3 d e l2 [] 0 0)
  (beq ls 0)
def X6 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j9) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j6 d tt k l h g m a b fun nw =>
     Af n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (n9 tt ws))
  (beq (land f e) e)
def Y2 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j9) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j8 d tt l m h g n a b fun nw =>
     Af o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o2 k tt ws))
  (beq (land f e) e)
def E6 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j9) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (X6 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def A9 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j9) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (Y2 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Du (m:ℕ) (dA dO:M9) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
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
def Hv (n ls:ℕ) (dO:M9) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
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
def Gr (n:ℕ) (dO:M9) (a:J) (zt zl zh:ℕ) (m:W J) (l:j9) (m0:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Hu (m ls:ℕ) (dA dO:M9) (a:J) (zt zl zh:ℕ) (l:W J) (n:j9) (m0:W J) (p0:ℕ):aa :=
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
    (AA (Gr m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Hx (g ls:ℕ) (dA dO:M9) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Hu g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Hv g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Hw (g:ℕ) (dA dO:M9) (l1:j9) (d:W J) (p0:ℕ):aa :=
 j9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Du g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def E7 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j9):aa :=
 let dA:=X6 e d pz f ws
 let dO:=Y2 k e d pz f ws
 AA
  (j9.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (Q2 ws fun _ l2 =>
      o9 ls
       (fun a b _ _ m g l n h tt=>E6 i e d pz f ws a b m g l n (j7 (m9 h)) tt)
       (fun a b _ _ m g l n h tt=>A9 k i e d pz f ws a b m g l n (j7 (m9 h)) tt)
       l2)
     (AA (Hx i ls dA dO j [a] a.s0) AC (Du i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Hw i dA dO o [] 0)
  (beq ls 0)
def Ac (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g5) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j6 e tt n u m l x a b fun nw=>z8 v z s fun r=>k nw r)
     (j8 e tt n u m l x a b fun nw=>z8 v z s fun r=>k nw r)
     t)
   (AA (n9 tt ws) (o2 z0 tt ws) t)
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
def O9 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g5):aa :=
 o9 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (Ac k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (Ac k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def V0 (h j:u8) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Md (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Mc (ls:ℕ) (f j:u8) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Ia (ls:ℕ) (h:u8) (a:J) (ka:aa) (j:W J) (i:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Gt (h:u8) (a:J) (ka:aa) (j:W J) (i:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Hz (ls:ℕ) (j h:u8) (a:J) (ka:aa) (i:W J) (k:f0) (m0:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Gt h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Ib (e i:u8) (l1:f0) (g:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (V0 e i a ka h f [] d))
  l1 g p1
def Ic (ls:ℕ) (d g:u8) (l1:f0) (i:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Mc ls d g a ka h f [] e) (Md ls d g a ka h f [] e) (ble a.tt ls))
     (V0 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Id (ls:ℕ) (h f:u8) (l1:f0) (i:W J) (p1:ℕ):aa :=
 f0.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Hz ls h f a2 ka2 g d [] e) (Ia ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def y0 (ls:ℕ) (d e:u8) (l1:f0):aa :=
 AA
  (f0.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (Ic ls d e l1 [] 0)
     (AA (Id ls d e f [a] a.s1) AC (V0 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Ib d e l1 [] 0)
  (beq ls 0)
def P0 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:f0) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j6 d tt f i h e l a b fun nw=>z6 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n9 tt ws)
def P3 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:f0) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j8 d tt f i h e m a b fun nw=>z6 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o2 l tt ws)
def F0 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:f0) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j6 e tt m s h g l a b fun nw=>z6 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (n9 tt ws)) (I4 q h g l d n p k)) (A3 q j h l d.s0 d.a0)) (beq (land i f) f)
def F3 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:f0) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j8 e tt m t h g l a b fun nw=>z6 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o2 s tt ws)) (I4 q h g l d n p k)) (A3 q j h l d.s0 d.a0)) (beq (land i f) f)
def Fu (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:f0) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j6 e tt i n h g o a b fun nw=>z6 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (n9 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Fy (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:f0) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j8 e tt i o h g p a b fun nw=>z6 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o2 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def I9 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:f0) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (P0 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def J2 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:f0) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (P3 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def Y0 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:f0) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (F0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (P0 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def Y3 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:f0) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (F3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (P3 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p5 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:f0) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Fu j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (F0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (F0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (P0 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p7 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:f0) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Fy j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (F3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (F3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (P3 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def P8 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:f0) (tt:ℕ):aa :=
 AA
  (AA (I9 l e d pz h ws a b j f i k g tt)
       (Y0 l e d pz h ws a b b j f i k g tt) kb)
  (AA (Y0 l e d pz h ws a b a j f i k g tt)
       (p5 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def Q1 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:f0) (tt:ℕ):aa :=
 AA
  (AA (J2 i m e d pz h ws a b k f j l g tt)
       (Y3 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (Y3 i m e d pz h ws a b a k f j l g tt)
       (p7 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Fo (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:f0):aa :=
 y0 ls (fun a _ b _=>I9 g e d pz f ws a b)
        (fun a _ b _=>J2 h g e d pz f ws a b) l1
def Gl (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Gu pz e ws fun _ i =>
  y0 ls (P8 g e d pz f ws) (Q1 h g e d pz f ws) i
def Gm (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I9 l e d pz k ws
 let drO:=J2 m l e d pz k ws
 let doA:=P8 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y0 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Gn (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=I9 l e d pz k ws
 let drO:=J2 m l e d pz k ws
 let doA:=P8 l e d pz k ws
 let doO:=Q1 m l e d pz k ws
 y0 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def K9 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:f0):aa :=
 AA
  (Ph (xor i dup) l1d
   (AA (u5 g i e h ls pz AC j ws ws []) AC (Gl g i e d ls pz f ws))
   (fun v1=>AA (u5 g i e h ls pz AC j ws ws []) AC (Gm g i e d ls pz f ws l1d v1))
   (Gn g i e d ls pz f ws l1d)
   (Fo g i e d ls pz f ws l1d))
  (AA (u5 g i e h ls pz AC j ws ws []) AC
   (Gu pz e ws fun _ k =>
    y0 ls (p5 i e d pz AC f ws) (p7 g i e d pz AC f ws) k))
  (beq h i)
def Fl (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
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
        z6 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (n9 tt ws))
      (W7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Fp (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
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
        z6 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o2 t tt ws))
      (W7 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Gh (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g5):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g5) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j6 g tt w z0 j i p a b fun nw=>z8 n o f fun r=>k nw r)
     (j8 g tt w z0 j i p a b fun nw=>z8 n o f fun r=>k nw r)
     z)
    (AA (n9 tt ws) (o2 zb tt ws) z)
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
       (Fm q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g5) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g5) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 o9 ls z2 za l2
def Q4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:f0):aa :=
 AA
  (y0 ls (fun a _ b _=>Fl h e d pz f ws a b)
          (fun a _ b _=>Fp i h e d pz f ws a b) j)
  (Q2 ws fun _ l2=>Gh i h e d ls pz f ws l2)
  (beq g h)
def Q5 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g5):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g5) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j6 g tt h l w p z a b fun nw=>z8 m o f fun r=>k nw r)
      (j8 g tt h l w p z a b fun nw=>z8 m o f fun r=>k nw r)
      v)
    (AA (n9 tt ws) (o2 za tt ws) v)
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
 let x (a b:J) (s i _ _:ℕ) (m o:W J) (f:g5) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (let h:=land a.lo b.lo;let l:=land a.hi b.hi;bOneG AB a b s i m o f tt e h l) (beq (land e d) d)
 let z2 (a b:J) (s i _ _:ℕ) (m o:W J) (f:g5) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;bOneG AC a b s i m o f tt e h l) (beq (land e d) d)
 o9 ls x z2 l2
def Z7 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h9 ws;let d:=succ nk
 AA (AA AB
  (AA
   (Q2 ws fun f l2=>AA AB (O9 k j h e d sz ls pz g ws l2) (beq f j))
   (Gw ws fun f l0=>AA AB (E7 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (w7 i ws)
def Ab (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h9 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (Q2 ws fun d l2=>AA (u5 h k g d ls pz AC i ws ws []) AC (Q5 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Ow ws fun d dup l1d=>K9 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Pk ws fun d m=>AA (u5 h k g d ls pz AB i ws ws []) AC (Q4 h k g f d ls pz j ws m)) (beq sz e))
  (Gw ws fun d l0=>AA AB (E7 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (w7 l ws)
def x9 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w7 d ws,fun _ _ ws=>w7 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>w8 AB d f ws,fun _ _ ws=>w8 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>B5 AB h d f ws,fun _ _ ws=>B5 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(Z7 h d i g e (succ (succ k2)) ih0,Ab h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l8 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (x9 g d e h f k).2 ls pz ws else (x9 g d e h f k).1 ls pz ws
lemma X8 (e d f g c k:ℕ):x9 e d f g c (k+3)=(Z7 e d g c (shiftRight c 5) (k+2) (x9 e d f g c (k+2)).1,Ab e d g c (shiftRight c 5) (k+2) (x9 e d f g c (k+2)).1 (x9 e d f g c (k+2)).2):=by rfl
def v6 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W g9:=if chkT then (if beq (c6 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def t7 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W g9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o2 v tt ws else n9 tt ws) then [] else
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
 let other:=lor pmCut (c6 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n a.s0 a.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n b.s0 b.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def C7 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g9
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=f5 j k g
  t7 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  t7 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  C7 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def k9 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g9
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  C7 g i f d e sz ls pz ws a sa h rest [] preCut ++
  k9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def K0 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g9 :=
 let tt:=xor h a.tt
 if !F7 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !w6 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c6 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w9 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g9
 | [],_,_=>[]
 | a::post,h,d =>
  K0 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w9 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u6 (f g e nk:ℕ) (p:aa×g9):W (aa×g9) :=
 let sz:=h9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c6 AB p.2.ws) g then
   (k9 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (k9 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (w9 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma n7 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma n8 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:g9->aa):(v6 d e g i h c).any f=if e then (beq (c6 AB c) d&&f ⟨i,h,c⟩) else if g then (l4 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold v6;cases e<;>cases g<;>cases beq (c6 AB c) d<;>cases l4 d c<;>simp
lemma pQ (f a b:J) (d e c:W J):c6 AB (f::a::b::f5 d e c)=lor (c9 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f5,h5,o6,A7,y9,e7,i2];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
lemma pW (f a:J) (d e c:W J):c6 AB (f::a::f5 d e c)=lor (lor (lor (lor (c9 d) (c9 e)) (c9 c)) f.s0) a.s0:=by
 simp only[f5,h5,o6,A7,y9,e7,i2];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
def l9 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W g9 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o2 w tt ws else n9 tt ws) then [] else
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
 let other:=lor pmCut (c6 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v6 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n a.s0 a.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n b.s0 b.a0)
  then v6 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v6 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma oR (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:g9->aa):(l9 i j g d f o q p m a b (e7 d a) (e7 d b) (lor (c6 d []) (c6 d e)) [] e c h).any P=(t7 i j g d f o q p m a b (e7 d a) (e7 d b) (lor (c6 d []) (c6 d c)) (f5 [] c e) e h).any P:=by
 have l:lor (lor (c6 d []) (c6 d e)) (c6 d c)=lor (lor (c6 d []) (c6 d c)) (c6 d e):=by
  simp only[y3,i2,Nat.zero_or];exact bh _ _
 have r:m3 [] e c=f5 [] c e:=by simp[m3,f5,t5]
 unfold l9 t7;simp only[l,r,List.isEmpty_nil]
lemma P9 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma oN (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:g9->aa):(l9 l s i d j sz m p ws a b (e7 d a) (e7 d b) (lor (c6 d (e++[h])) (c6 d g)) (e++[h]) g f c).any P=(t7 l s i d j sz m p ws b a (e7 d b) (e7 d a) (lor (c6 d (f++[h])) (c6 d g.reverse)) (f5 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (c6 d (e++[h])) (c6 d g)) (c6 d f) =
   lor (lor (c6 d (f++[h])) (c6 d g.reverse)) (c6 d e):=by
  simp only[A7,o6,y3,y9,i2,co];apply au;intro r;simp only[ar];cases (c6 d e).testBit r<;>cases (e7 d h).testBit r<;>cases (c6 d g).testBit r<;>cases (c6 d f).testBit r<;>rfl
 have hr:m3 (e++[h]) g f=f5 (f++[h]) g.reverse e:=by simp[sF,f5]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j3 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[P9 c a.tt b.tt];cases h1:j3 m a.tt b.tt _<;>cases h2:j3 m b.tt a.tt _
  . rfl
  . exfalso;rw[C8] at h2;rw[(C8 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[C8] at h1;rw[(C8 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l9 t7;dsimp only;rw[v]
 simp only[y,hr,a1,P9 c a.tt b.tt,t,a0,P9 c a.b b.b,
  P9 c a.lo b.lo,P9 c a.hi b.hi,q]
 cases j3 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then o2 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else n9 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma E5 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BU d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BU d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma u9 {c a b z:ℕ} (h:j3 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (C8 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma K3 {c a b z:ℕ} (h:c < z):j3 c a b z=AC:=(C8 ..).mpr (inr (inr (inr h)))
lemma Po {c a b z:ℕ} (h:b=c):j3 c a b z=AC:=(C8 ..).mpr (inr (inr (inl h)))
lemma oQ (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:g9->aa):∀ j g,(C7 q v i d e sz ls pz ws a (e7 d a) l j g (lor (c6 d l) (c6 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(t7 q v i d e sz ls pz ws a b (e7 d a) (e7 d b) (lor (c6 d l) (c6 d (o++g))) (f5 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (c6 d p) (c6 d m)) (e7 d b)=lor (c6 d p) (c6 d (b::m)):=fun p m b=>by
  change (c6 d p|||c6 d m)|||e7 d b=c6 d p|||(e7 d b|||c6 d m);rw[bg,bh (c6 d m) (e7 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[C7,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[C7,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases E5 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma oS (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:g9->aa):∀ l f,(k9 p r j d i sz ls pz ws l f (c6 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(t7 p r j d i sz ls pz ws a b (e7 d a) (e7 d b) (lor (c6 d (m++f)) (c6 d g)) (f5 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (c6 d v) (e7 d x)=c6 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,c6 d f=lor (c6 d f) (c6 d []):=fun f=>by change c6 d f=c6 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[k9,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[k9,ap,ae,q,ih (a::f)];rw[h0 f,oQ];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases E5 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Nd (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:g9->aa):(k9 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f3 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l9 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c6 d g) (c6 d e)) g e c s).any P=AC:=by
 have o:=oS j m i d f y ls z p P p [];simp only[y3,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then t7 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c6 d g) (c6 d e)) (f5 g e c) c s
   else l9 j m i d f y ls z p a b (e7 d a) (e7 d b) (lor (c6 d g) (c6 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases E5 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BU t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,oR] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BU t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,oN,AO] using r
 cases p with
 | nil=>simp only[f3];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f3];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma Aj (x:J) (c:W J):lor (e8 c) x.s1=e8 (x::c):=bh _ _
lemma G0 (x:J) (c:W J):lor (c9 c) x.s0=c9 (x::c):=bh _ _
lemma z9 (p m:W J) (x:J):lor (lor (e8 p) (e8 m)) x.s1=lor (e8 p) (e8 (x::m)):=by change (e8 p|||e8 m)|||x.s1=e8 p|||(x.s1|||e8 m);rw[bg,bh (e8 m) x.s1]
lemma q0 (p m:W J) (x:J):lor (lor (c9 p) (c9 m)) x.s0=lor (c9 p) (c9 (x::m)):=by change (c9 p|||c9 m)|||x.s0=c9 p|||(x.s0|||c9 m);rw[bg,bh (c9 m) x.s0]
lemma Ai (p:W J):e8 p=lor (e8 p) (e8 []):=by change e8 p=e8 p|||0;simp
lemma F9 (p:W J):c9 p=lor (c9 p) (c9 []):=by change c9 p=c9 p|||0;simp
lemma vJ (a:J):a.s1=e8 [a]:=by change a.s1=a.s1|||0;simp
lemma Ul (a:J):a.s0=c9 [a]:=by change a.s0=a.s0|||0;simp
lemma F5 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma B3 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma z5 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma K1 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Np (o:ℕ) (k2:W J) (y v:t1):let S1 p m:=lor (e8 p) (e8 m)
  let S0 p m:=lor (c9 p) (c9 m)
  let Hit a b e c d :=
   (j3 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e8 d) (S0 e c) (c9 d) e c (e5 d) (land a.tt b.tt)=AC) \/
   (j3 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e8 d) (S0 e c) (c9 d) e c (e5 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (o9 o y v (e5 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->o9 o y v (e5 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases E5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases E5 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (A5 y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[A5,e5,d2]
  | cons b d ih =>
   intro c o0;unfold A5 at ih ⊢;dsimp only[e5];rw[g2,g2,ae,ae,s];dsimp only[S1,S0];rw[z9,q0,ih (b::c) o0];have hp:∀ t,j3 o a.tt b.tt t=AC:=fun t=>(C8 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (N3 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N3,e5,d2]
  | cons b d ih =>
   intro c g l e1;unfold N3 at ih ⊢;dsimp only[e5];rw[g2,ae,s];dsimp only[S1,S0];rw[z9,q0,ih (b::c) g l e1];apply or_congr_left;simp only[i7,P7,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Po (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,K3 (F5 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I7 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (I7 a.tt b.tt) e1))
       . exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (N2 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[N2,e5,d2]
  | cons b d ih =>
   intro c g l e3;unfold N2 at ih ⊢;dsimp only[e5];rw[g2,g2,ae,ae,s];dsimp only[S1,S0];rw[z9,q0,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j3 o a.tt b.tt (lor a.tt b.tt)=AC:=K3 (lt_of_lt_of_le e3 (Y6 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i7];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Po (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,K3 (F5 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (u9 i g l e2) (Nat.not_lt.mpr (le_trans (Fe a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (D2 o v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D2 o v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D2;simp only[e5];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (i8 d))) o
     . simp only[c3,g2,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i7] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨K3 (F5 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[z9,q0] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (I7 a.tt c2.tt) e1))
      . exact u9 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (i8 d))) o=AB:=B3 (lt_of_lt_of_le m0 (qT (ws:=b::d) b2));simp only[c3,g2,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i7];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (u9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (I7 a.tt b.tt) e1))
       . simp only[B3 (u9 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[z9,q0];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (D0 v a e (e5 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e8 d) (S0 e (m1++c)) (c9 d) e (m1++c) (e5 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[D0,e5,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold D0 at ih ⊢;dsimp only[e5];rw[g2,ae];dsimp only[S1,S0];rw[z9,q0,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases E5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (D1 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->D1 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j3 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>K3 (lt_of_lt_of_le e3 (Y6 a.tt x.tt));unfold D1;simp only[e5];constructor
   . intro h;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[c3,g2,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i7] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨K3 (F5 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[z9,q0] at h3;exact inr (ih1 h3)
     . simp only[c3,g2,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[z9,q0] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[g2,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i7];have s1:=u9 i g l (b1 b (by simp));simp only[B3 (lt_of_lt_of_le s1 (Fe a.tt b.tt)),B3 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[z9,q0];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (On (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e8 j) (S0 e (m1++c)) (c9 j) e (m1++c) (e5 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (u9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Fe a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g2,ae];rcases E5 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[z9,q0];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(D3 y v (e5 f) r (e8 r) (c9 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[D3,e5,d1]
  | cons a a1 ih=>intro r o0;unfold D3 at ih ⊢;dsimp only[e5];rw[g2,ae,b0,Aj,G0,ih (a::r) o0,Ai r,F9 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(L1 o y v (e5 f) r (e8 r) (c9 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[L1,e5,d1]
  | cons a a1 ih =>
   intro r g;unfold L1 at ih ⊢;dsimp only[e5];rw[g2,ae,b0,Aj,G0,ih (a::r) g,Ai r,F9 r,i7];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (F5 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (D4 o y v (e5 f) r (e8 r) (c9 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->D4 o y v (e5 f) r (e8 r) (c9 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D4;simp only[e5];constructor
   . intro h;cases c3:ble (lor a2.tt (i8 a0)) o
     . simp only[c3,g2,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Ai r,F9 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (F5 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[Aj,G0] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (i8 a0)) o=AB:=by
      apply B3;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (I7 r1.tt c2.tt) (On (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (u9 i g (b1 r1 k0) (b1 c2 k3)) (qU (ws:=a2::a0) k0 k3)
     simp only[c3,g2,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with s2 | s0
     . left;rw[Ai r,F9 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (F5 q)).2 (fun z hz=>b1 z (by simp[hz])) s2
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) s2
     . right;rw[Aj,G0];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold o9;rw[i7];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e5];rw[i7];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[g2,ae,<- r0,b0,vJ,Ul];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma qM (p:J->aa) (r:ℕ) (h j:u8) (l o:t1) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e8 g) c e (f4 p g) tt=l a b f (e8 g) (lor (c9 c) (c9 e)) (c9 g) c e (e5 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e8 g) c e (f4 p g) tt=o a b f (e8 g) (lor (c9 c) (c9 e)) (c9 g) c e (e5 g) tt) (ws:W J):y0 r h j (f4 p ws)=o9 r l o (e5 ws):=by
 have t:∀ a c d e f,V0 h j a (p a) c (f4 p d) e f=A5 l o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[V0,A5,f4,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Md r h j a (p a) c (f4 p d) e f=N3 r l o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Md,N3,f4,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Mc r h j a (p a) c (f4 p d) e f=N2 r l o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Mc,N2,f4,e5] at m ⊢;rw[hA,hO,q0,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Ia r j a (p a) c (f4 p d) e f=D2 r o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Ia,D2,f4,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Gt j a (p a) c (f4 p d) e f=D0 o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Gt,D0,f4,e5] at m ⊢;rw[hO,q0,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Hz r h j a (p a) c (f4 p d) e f=D1 r l o a c (e5 d) e f (lor (c9 c) (c9 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Hz,D1,f4,e5] at m ⊢;rw[hA,hO,q0,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Ib h j (f4 p d) c i=D3 l o (e5 d) c i (c9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Ib,D3,f4,e5] at m ⊢;rw[G0,m,F9 c,t]
 have y:∀ d c i,Ic r h j (f4 p d) c i=L1 r l o (e5 d) c i (c9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Ic,L1,f4,e5] at m ⊢;rw[G0,m,F9 c,b1,b0,t]
 have v:∀ d c i,Id r h j (f4 p d) c i=D4 r l o (e5 d) c i (c9 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Id,D4,f4,e5] at m ⊢;rw[G0,m,F9 c,a1,a0]
 unfold y0 o9;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f4,e5] at hg ⊢;rw[Ul a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Nc (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):E7 r m i d t pz k s (j7 (f3 s))=o9 t (fun a b _ _ f o c g h tt=>E6 m i d pz k s a b f o c g (j7 (m9 h)) tt) (fun a b _ _ f o c g h tt=>A9 r m i d pz k s a b f o c g (j7 (m9 h)) tt) (e5 (f3 s)):=by
 let dA:=X6 i d pz k s;let z:=Y2 r i d pz k s;let fA:t1:=fun a b _ _ f o c g h tt=>E6 m i d pz k s a b f o c g (j7 (m9 h)) tt;let v:t1:=fun a b _ _ f o c g h tt=>A9 r m i d pz k s a b f o c g (j7 (m9 h)) tt
 have hF:∀ a c e g j f,Du m dA z a a.tt a.lo a.hi c (j7 e) g f=A5 fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Du,A5,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,E6,A9];rw[k4]
 have c2:∀ a c e g j f,Hv m t z a a.tt a.lo a.hi c (j7 e) g f=D2 t v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Hv,D2,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A9];rw[k4]
 have a0:∀ a c e g j f,Gr m z a a.tt a.lo a.hi c (j7 e) g f=D0 v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Gr,D0,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,A9];rw[k4]
 have c3:∀ a c e g j f,Hu m t dA z a a.tt a.lo a.hi c (j7 e) g f=D1 t fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Hu,D1,j7,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,E6,A9];rw[k4]
 have c1:∀ e c p l,Hw m dA z (j7 e) c l=D3 fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[Hw,D3,j7,e5] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Hx m t dA z (j7 e) c l=D4 t fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Hx,D4,j7,e5] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change E7 r m i d t pz k s (j7 (f3 s))=o9 t fA v (e5 (f3 s));unfold E7;cases h0:beq t 0
 . cases b1:f3 s with
   | nil=>unfold o9;simp only[h0,j7,e5]
   | cons a y =>
    dsimp only[j7];cases b2:beq a.tt t
    . rw[F4,b1]
    . unfold o9;simp only[h0,e5,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold o9;simp only[h0];exact c1 (f3 s) [] 0 0
lemma I6 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:t1) (v:∀ a b e f c,f3 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e8 e) (e8 f)) (e8 c) (lor (c9 e) (c9 f)) (c9 c) e f (e5 c) (land a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e7 d a) (e7 d b) (lor (c6 d e) (c6 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f3 o=e.reverse++a::(f.reverse++b::c)->j3 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e8 e) (e8 f)) (e8 c) (lor (c9 e) (c9 f)) (c9 c) e f (e5 c) (lor a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e7 d a) (e7 d b) (lor (c6 d e) (c6 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):o9 q j l (e5 (f3 o))=AC->(k9 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Np q (f3 o) j l).1 h;rw[Nd];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma I3 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:t1) (v:∀ a b e f c,f3 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e7 d a) (e7 d b) (lor (c6 d e) (c6 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e8 e) (e8 f)) (e8 c) (lor (c9 e) (c9 f)) (c9 c) e f (e5 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f3 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e7 d a) (e7 d b) (lor (c6 d e) (c6 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j3 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e8 e) (e8 f)) (e8 c) (lor (c9 e) (c9 f)) (c9 c) e f (e5 c) (lor a.tt b.tt)=AC):(k9 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->o9 r i m (e5 (f3 p))=AC:=by
 intro l;rw[Nd] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Np r (f3 p) i m).2 (((J5 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma X9 (g:J->aa) (o:ℕ) (c f:u8) (l:W J):y0 o c f (f4 g l)=o9 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f4 g (m9 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f4 g (m9 e)) m) (e5 l) :=
 qM g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[k4]) (fun _ _ _ _ _ _ _=>by simp only[k4]) l
lemma X7 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then A9 l h d (shiftRight d 5) q k p a b g (c9 e) m o (j7 e) (lor a.tt b.tt) else E6 h d (shiftRight d 5) q k p a b g (c9 e) m o (j7 e) (land a.tt b.tt)) (j3 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l9 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=B3 (by omega);have i:ble (succ (succ c)) c=AB:=B3 (by omega)
 cases f<;>(
  unfold E6 X6 A9 Y2 j6 j8 l9;simp only[i7,sT,qS,h5,ak,ad,↓reduceIte];first
  | (cases j3 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c6 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases n9 (land a.tt b.tt) p<;>simp[j,i,n8])
  | (cases j3 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c6 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases o2 l (lor a.tt b.tt) p<;>simp[j,i,n8]))
lemma Oh (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):E7 e f d (shiftRight d 5) r q k o (j7 (f3 o))=AC->(k9 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Nc] at h;refine I6 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[k4] at p
 all_goals first
  | (have g:=X7 e f d c r q k o AB a b (lor (c9 i) (c9 j)) i j l;simp only[ad,↓reduceIte,e7,h5] at g ⊢;rw[<- g];exact g6 m p)
  | (have g:=X7 e f d c r q k o AC a b (lor (c9 i) (c9 j)) i j l;simp only[↓reduceIte,e7,h5] at g ⊢;rw[<- g];exact g6 m p)
lemma Nq (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(k9 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->E7 e f d (shiftRight d 5) q p k j (j7 (f3 j))=AC:=by
 intro m;rw[Nc];refine I3 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=X7 e f d c q p k j AB a b (lor (c9 h) (c9 i)) h i l;simp only[ad,↓reduceIte,e7,h5] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f6 o;exact ⟨r,by simpa only[k4,h5] using v⟩)
  | (have g:=X7 e f d c q p k j AC a b (lor (c9 h) (c9 i)) h i l;simp only[↓reduceIte,e7,h5] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f6 o;exact ⟨r,by simpa only[k4,h5] using v⟩)
lemma Y1 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (Ac i a0 d (shiftRight d 5) e p r k ws f a b y (c9 g) t z (e5 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j3 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l9 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=K1 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold Ac j6 j8 l9
 simp only[i7,P7,t4,k4,h5,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j3 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases n9 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j3 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o2 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,n7,n8];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma rB (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):O9 e f d (shiftRight d 5) c p r q k o (e5 (f3 o))=AC->(k9 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold O9 at h;refine I6 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=Y1 e f d c p r q k o t AB a b (lor (c9 i) (c9 j)) i j l;simp only[ad,↓reduceIte,e7,h5] at g ⊢;rw[<- g];exact g6 m v)
  | (have g:=Y1 e f d c p r q k o t AC a b (lor (c9 i) (c9 j)) i j l;simp only[↓reduceIte,e7,h5] at g ⊢;rw[<- g];exact g6 m v)
lemma pK (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(k9 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->O9 e f d (shiftRight d 5) c o r q k j (e5 (f3 j))=AC:=by
 intro m;unfold O9;refine I3 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=Y1 e f d c o r q k j t AB a b (lor (c9 h) (c9 i)) h i l;simp only[ad,↓reduceIte,e7,h5] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f6 p;exact ⟨v,by simpa only[h5] using z⟩)
  | (have g:=Y1 e f d c o r q k j t AC a b (lor (c9 h) (c9 i)) h i l;simp only[↓reduceIte,e7,h5] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f6 p;exact ⟨v,by simpa only[h5] using z⟩)
lemma Fs (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,u5 l o g i ls pz c f z m e=AC->(w9 l o g d y ls pz z m e (c9 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (u5 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[g2,ae] at h;simp only[w9,ap,ae];rcases h with j | h2
  . left;unfold K0;simp only[Gp,Pu,h5] at j;obtain ⟨_,j⟩:=f6 j;obtain ⟨hp,j⟩:=f6 j;obtain ⟨hg,j⟩:=f6 j;obtain ⟨hf,j⟩:=f6 j;rw[g2,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,n7,List.any_cons,any_nil,bl,q,aj,<- a2,h5,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f6 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f6 p;obtain ⟨t,p⟩:=f6 p;obtain ⟨a1,p⟩:=f6 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c9 (a::e)=lor (c9 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma E1 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:f0) (o:ℕ):I9 h d c l k m a b g e i j f o=p5 h d c l AB k m a AB b AB g e i j f o:=by
 unfold I9 p5;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i7]
lemma E2 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:f0) (p:ℕ):J2 g i d c m k o a b h e j l f p=p7 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold J2 p7;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i7]
lemma J6 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:f0) (p:ℕ):P8 j d c q k o a m b l h e g i f p=p5 j d c q AB k o a m b l h e g i f p:=by
 unfold P8;cases m<;>cases l
 . exact E1 ..
 . simp[Y0,p5,i7]
 . simp[Y0,p5,i7]
 . rfl
lemma J9 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:f0) (q:ℕ):Q1 g l d c r k p a o b m i e h j f q=p7 g l d c r AB k p a o b m i e h j f q:=by
 unfold Q1;cases o<;>cases m
 . exact E2 ..
 . simp[Y3,p7,i7]
 . simp[Y3,p7,i7]
 . rfl
lemma Ew {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:f0} {q:ℕ}:p5 l d c o m k p a AB b AB i e g j f q=AC->p5 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p5;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i7]<;>tauto
lemma Ez {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:f0} {r:ℕ}:p7 g m d c p o k q a AB b AB j e i l f r=AC->p7 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold p7;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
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
abbrev F1 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 y8 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (y8 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    y8 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    y8 (xor zlo zhi) fun zs1 =>
    y8 (lor (lor (lor (e8 pre) (e8 mid)) (e8 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (y8 (land zlo zs1) fun zs0=>y8 (xor zs1 zs0) fun za0=>AA (j6 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z8 pre mid (e5 post) fun r=>k nw r) (j8 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>z8 pre mid (e5 post) fun r=>k nw r) isOr) (AA (n9 tt ws) (o2 cell tt ws) isOr)
     AA (AA (AA (y8 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (l4 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (y8 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (y8 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Nm (f a b:J) (d e c:W J):c6 AB (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)=lor (c9 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)
   (f::a::b::f5 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A8 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (A8 d e c)))
 rw[J8 AB g];exact pQ f a b d e c
lemma C1 (f a:J) (d e c:W J):c6 AB (f::a::m3 d e c)=lor (lor (lor (lor (c9 d) (c9 e)) (c9 c)) f.s0) a.s0:=by rw[J8 AB (List.Perm.cons f (List.Perm.cons a (A8 d e c)))];exact pW f a d e c
lemma W8 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l9 g t c d f y p o j a b (e7 d a) (e7 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j3 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then o2 g (lor a.tt b.tt) j else n9 (land a.tt b.tt) j)=AC:=by
 unfold l9 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:n9 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j3 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o2 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma W2 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\F1 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(l9 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e8 b0) (e8 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=K1 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=z5 (by omega);have y:beq (succ sz) c=AB:=z5 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[F1,ad,↓reduceIte] at d h;rw[j5] at h;obtain ⟨q,h⟩:=f6 h;rw[j5,j5,j5,j5,g2,g2,g2,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,k5];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f6 h1;obtain ⟨j,h1⟩:=f6 h1;simp only[k5] at f;rw[j5,j5] at h1
      (first | unfold j6 at h1 | unfold j8 at h1);simp only[t4,k4] at h1
      simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f6 m;simp only[k5] at f;rw[j5] at m;obtain ⟨p,m⟩:=f6 m;obtain ⟨j,m⟩:=f6 m;rw[j5,j5] at m;(first | unfold j6 at m | unfold j8 at m);simp only[t4,k4] at m;simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f6 l;simp only[k5] at f;rw[j5] at l;obtain ⟨o,l⟩:=f6 l;obtain ⟨j,l⟩:=f6 l;rw[j5,j5] at l;(first | unfold j6 at l | unfold j8 at l);simp only[t4,k4] at l;simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j5] at g;obtain ⟨i,g⟩:=f6 g;obtain ⟨j,g⟩:=f6 g;rw[j5,j5] at g
      (first | unfold j6 at g | unfold j8 at g);simp only[t4,k4] at g
      simp only[j,ah,ad,↓reduceIte,ap,n7,n8,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f6 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=W8 (by simpa only[e7] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l9 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,k5,ap,n7,n8,ae] at h;refine ⟨d,?_⟩;simp only[F1,ad,↓reduceIte];rw[j5];apply g6 q;rw[j5,j5,j5,j5,g2,g2,g2,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- k5] at f;apply g6 f;apply g6 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- k5] at f;apply g6 f;rw[j5];apply g6 p;apply g6 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- k5] at f;apply g6 f;rw[j5];apply g6 o;apply g6 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j5];apply g6 i;apply g6 j;rw[j5,j5];(first | unfold j6 | unfold j8);simp only[t4,k4]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g6 b2 hn)
lemma tH (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):K9 p j c (shiftRight c 5) (c9 m) (d9 m) ls pz a1 i m (f4 (fun _=>AB) (f3 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/u5 p j c (c9 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=K1 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=z5 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=z5 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f3 m=f.reverse++a::(g.reverse++b::e) ->
   j3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then p7 p j c (shiftRight c 5) pz (beq (c9 m) j) i m a (ck a) b (ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 o e) (lor a.tt b.tt)
    else p5 j c (shiftRight c 5) pz (beq (c9 m) j) i m a (ck a) b (ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 o e) (land a.tt b.tt))=AC ->
   (l9 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e8 f) (e8 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,I4 j (f1 c l a b).s0 (f1 c l a b).s1 (f1 c l a b).a0 kw f g (f4 o e)=l4 j (f1 c l a b::kw::m3 f g e):=fun kw=>by
   rw[Nl,o4,<- W4]
  have d1:c6 AB (AA (f1 c l a b::b::a::m3 f g e) (f1 c l a b::a::b::m3 f g e) f.isEmpty)=lor (c9 (f3 m)) (f1 c l a b).s0:=by
   rw[Nm,<- a2]
  cases l<;>(
   simp only[p5,p7,ad,↓reduceIte] at c3 h;simp only[f1,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f6 h;rw[g2,g2,g2,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,k5];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f6 h1;(first | unfold P0 at h1 | unfold P3 at h1);obtain ⟨hf,h1⟩:=f6 h1;simp only[k5] at q
     (first | unfold j6 at h1 | unfold j8 at h1);simp only[z4,o4] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f6 v;obtain ⟨q,v⟩:=f6 v;simp only[k5] at q;(first | unfold F0 at v | unfold F3 at v);obtain ⟨l1,v⟩:=f6 v;obtain ⟨b0,v⟩:=f6 v;simp only[k5] at b0;obtain ⟨c1,v⟩:=f6 v;obtain ⟨hf,v⟩:=f6 v
     (first | unfold j6 at v | unfold j8 at v);simp only[z4,o4] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f6 t;obtain ⟨q,t⟩:=f6 t;simp only[k5] at q;(first | unfold F0 at t | unfold F3 at t);obtain ⟨l0,t⟩:=f6 t;obtain ⟨b0,t⟩:=f6 t;simp only[k5] at b0;obtain ⟨c1,t⟩:=f6 t;obtain ⟨hf,t⟩:=f6 t
     (first | unfold j6 at t | unfold j8 at t);simp only[z4,o4] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f6 h4;have e1:c9 (f3 m)=j:=by rw[E4];exact beq_eq.mp k3
     (first | unfold Fu at h4 | unfold Fy at h4);obtain ⟨d2,h4⟩:=f6 h4;obtain ⟨k2,h4⟩:=f6 h4;obtain ⟨hf,h4⟩:=f6 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j6 at h4 | unfold j8 at h4);simp only[z4,o4] at h4;simp only[hf,ah,ad,↓reduceIte,ap,n7,n8,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:u8),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p5 j c (shiftRight c 5) pz (beq (c9 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->p7 p j c (shiftRight c 5) pz (beq (c9 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   y0 ls fA fO (f4 o (f3 m))=AC->(k9 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[X9] at c2
  exact I6 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e7,k5] using b1 o AB a b f g e a2 hp (by simpa only[k4,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e7,k5] using b1 o AC a b f g e a2 hp (by simpa only[k4,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold K9;cases r:beq (c9 m) j
 . rw[Op,o4,Oy];cases (f3 m).filter (fun w=>!l7 (xor j (d9 m)) w) with
   | nil =>
    rw[g2,ae];rintro (q | hu)
    . left;unfold Gl at q;rw[Z4] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,J6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,J9];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g2,ae];rintro (q | hu)
     . left;unfold Gm at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J6] at h;exact h) | (rw[E1] at h;exact Ew h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[J9] at h;exact h) | (rw[E2] at h;exact Ez h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Gn at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J6] at h;exact h) | (rw[E1] at h;exact Ew h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[J9] at h;exact h) | (rw[E2] at h;exact Ez h)) q
     | cons _ _=>intro q;left;unfold Fo at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E1] at h;exact Ew h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[E2] at h;exact Ez h) q
 . rw[g2,ae];rintro (q | hu)
   . left;rw[Z4] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma tG (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):Q4 o i d (shiftRight d 5) (c9 ws) ls pz k ws (f4 (fun _=>AB) (f3 ws))=AC->(k9 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=K1 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=B3 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=z5 (by omega);unfold Q4;cases beq (c9 ws) i
 . intro a2;rw[X9] at a2;refine I6 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Fl,Fp] at h;simp only[k4] at h;obtain ⟨hb,h⟩:=f6 h;obtain ⟨b0,h⟩:=f6 h;obtain ⟨j,h⟩:=f6 h;obtain ⟨l,h⟩:=f6 h;obtain ⟨hf,h⟩:=f6 h;simp only[k5] at hb j;rw[g2] at j;(first | unfold j6 at h | unfold j8 at h);simp only[z4,o4] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,n7,n8,ae,bl,e7];first
    | (have r:=W3 i (f1 d AB a b) f g (f4 (fun _=>AB) e);simp only[o4,<- C2,f1,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=W3 i (f1 d AC a b) f g (f4 (fun _=>AB) e);simp only[o4,<- C2,f1,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[F4];unfold Gh;refine I6 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f6 h;rw[g2,ae] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e7];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f6 p;simp only[k5] at hb;obtain ⟨j,p⟩:=f6 p;simp only[k5] at j;obtain ⟨l,p⟩:=f6 p;obtain ⟨hf,p⟩:=f6 p
      (first | unfold j6 at p | unfold j8 at p);simp only[t4,k4] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
      | (have r:=X2 i (f1 d AB a b) f g (e5 e);simp only[k4,<- C2,f1,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=X2 i (f1 d AC a b) f g (e5 e);simp only[k4,<- C2,f1,↓reduceIte] at r;rw[r] at l)
      rw[g2] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g2,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f6 h2;obtain ⟨b2,h2⟩:=f6 h2;obtain ⟨hf,h2⟩:=f6 h2
        (first | unfold j6 at h2 | unfold j8 at h2);simp only[t4,k4] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
        | (have t:=(C1 (f1 d AB a b) a f g e).symm;simp only[f1,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C1 (f1 d AC a b) a f g e).symm;simp only[f1,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f6 h3;obtain ⟨b1,h3⟩:=f6 h3;obtain ⟨hf,h3⟩:=f6 h3
        (first | unfold j6 at h3 | unfold j8 at h3);simp only[t4,k4] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,n7,n8,ae,bl];first
        | (have t:=(C1 (f1 d AB a b) b f g e).symm;simp only[f1,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(C1 (f1 d AC a b) b f g e).symm;simp only[f1,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma tI (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):Q5 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e5 (f3 j))=AC->(k9 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold Q5
 exact I6 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e7,k5] using (W2 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[F1,j5,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e7,k5] using (W2 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[F1,j5,↓reduceIte] using h⟩)
lemma sU (e i r g d f:ℕ) (p:aa×g9):l8 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(w7 i p.2.ws||(u6 e g d (succ (succ f)) p).any (fun q=>l8 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold l8 u6;simp only[z,ad,↓reduceIte,ai,al,X8];unfold Z7;simp only[g2,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f6 c;cases s:beq (h9 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[F4,h5] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h9 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h9 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact rB e g d (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[Aa,h5] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Oh e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold l8 u6;simp only[z,↓reduceIte,ah,an,X8];unfold Ab;simp only[g2,Aa,F4,Ox,Oe,h5,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f6 c;have a0:h9 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h9 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h9 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h9 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h9 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h9 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h9 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h9 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact tI e g d (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Fs e g d (c6 AB p.2.ws) (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h9 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases tH e g d (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[h5] using c) with hb | y
           . exact inl hb
           . exact inr (Fs e g d (c6 AB p.2.ws) (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[h5] using y))
       . rw[m] at c;rw[ae] at c;have a2:h9 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact tG e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[h5] using hb)
         . right
           have c1:AB=ble (succ (h9 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h9 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Fs e g d (c6 AB p.2.ws) (succ (succ (succ f))) (h9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f6 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Oh e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma pI (e c f g d m:ℕ) (o:W (aa×g9)) (j:o.all (fun p=>!w7 c p.2.ws)=AC) (i:(o.flatMap (u6 e g d (succ (succ m)))).all (fun q=>!l8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:w7 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=sU e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (u6 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma X0 (f c e g d l:ℕ) (j:W g9) (i:j.all (fun s=>!w7 c s.ws)=AC) (h:(j.flatMap (fun s=>u6 f g d (succ (succ l)) (AC,s))).all (fun q=>!l8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!l8 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=pI f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g3 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def A0 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g3 l)) d) d&&beq (c6 (!beq l.length (k+1)) l) f&&(if beq l.length k then l4 f l else AC)
end FastEval
section Soundness
def P6 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d7 x l<=1/\(d7 x l=1->P l)
structure e9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t9 pairs w.tt
 hhi:w.hi=t8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:P6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:P6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o5 lanes.length^^^w.c
lemma o8 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e9 M d c w):P6 w.c c.length (fun l=>h7 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ v0 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,w3];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Gi p n;refine ⟨m,fun g=>(A6 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma n6 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma x6 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,v4,v3];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma rU {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma tW {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e9 M d c a) (f:e9 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e9 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[C4,e.sub,f.sub]
 . rw[e.hlo,f.hlo,tS]
 . rw[e.hhi,f.hhi,tQ]
 . refine ⟨v0 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[w3];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Gi u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[C4];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v8 e.hb.1,fun l g=>?_⟩;rw[x7];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Z9 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[C4,uP (j i).1,vP (j i).2,cg]
lemma uM {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e9 M d c a) (f:e9 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e9 M d c ⟨y,o,v,t,m,z,s,r,q,o5 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[E9,e.sub,f.sub]
 . rw[e.hlo,f.hlo,uK]
 . rw[e.hhi,f.hhi,tY]
 . refine ⟨v8 e.ha.1,fun l g=>?_⟩;rw[x7];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Z9 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E9,uP (j i).1,vP (j i).2];rfl
 . refine ⟨v0 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[w3];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Gi u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E9];rcases j i with h | h
   . rw[uP h,bh,O4 (by rw[bi,cg])]
   . rw[vP h,O4 (by rw[bi,cg])]
lemma tX {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e9 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e9 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,tT (fun o h=>(j o h).1)]
 . rw[e.hhi,tR (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,v4,v3];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O5 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[O5 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma sJ {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e9 M j c a) (q:e9 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d7 r l) (a0:∀ l < c.length,d7 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e9 M j c w->∀ l < c.length,¬(d7 w.a l=1/\d7 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Fa c.length r (a.c&&&b.c) o (v8 (o8 i).1) (fun l e=>by
  rw[x7];have h0:=a0 l e;have h1:=((o8 i).2 l e).1;have h2:=((o8 q).2 l e).1;have h3:=(Z9 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d7 d l<=1/\d7 d l+d7 (a.c&&&b.c) l=d7 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n3 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n3 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact qE c.length _ _ t.1 s.1 (fun l e=>by
   change d7 (r - d) l=d7 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d7 a.nc l=1^^^(d7 a.a l|||d7 a.b l)/\d7 b.nc l=1^^^(d7 b.a l|||d7 b.b l) /\
   d7 a.c l=d7 a.a l|||d7 a.b l/\d7 b.c l=d7 b.a l|||d7 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Fz,Ey _ _ e,w3],
   by rw[q.hnc,q.hc,Fz,Ey _ _ e,w3],
   by rw[i.hc,w3],by rw[q.hc,w3]⟩
 cases m<;>simp only[↓reduceIte,ad,i5,i2]
 . exact b0 _ _ (v0 (v8 i.ha.1) (v8 q.ha.1))
    (v0 (v0 i.ha.1 q.ha.1) (v8 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w3,x7,e1,e2,e3,e4] using rW (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (v0 (v8 i.hb.1) (v8 q.hb.1))
    (v0 (v8 i.ha.1) (v0 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w3,x7,e1,e2,e3,e4] using sH (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma pL {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e9 M d c a) (g:e9 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d7 (a.c&&&b.c) l<=d7 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,x7,w3]
 . exact qD o m j i
 . exact qQ o m j i
lemma tN (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma tV (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g8 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g8,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma K2 (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma tA (M p q a b z:ℕ) (c:z ∈ f7 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f7,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma O0 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e9 M c g w) (h:j1 (f7 M) (g8 M) e nu s (m.map J.tt).toFinset):c6 AC m=2^c.length - 1:=by
 apply au;intro r;rw[n1,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=oZ (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (tN M c[r].1 c[r].2) (tV M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[n6 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[n6 (j w p)] at i;simp[l] at i
lemma Ff {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e9 M c f w) (h:j1 (f7 M) (g8 M) e 0 v (m.map J.tt).toFinset):c6 AB m=2^c.length - 1:=by
 apply au;intro r;rw[n1,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=pA (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (K2 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n5 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n5 (i w p)] at g;simp[j] at g
lemma I8 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e9 M c f w) (h:j1 (f7 M) (g8 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):c6 AB i=2^c.length - 1:=by
 have e:=p6 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[n1,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Fd (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (K2 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n5 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n5 (l w s)] at g;simp[m] at g
lemma Nh {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),j1 (f7 M) (g8 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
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
      refine ⟨s,∅,cy _,BT _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Fd (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (K2 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (K2 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (K2 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (tA M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=p6 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Fd (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (K2 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Ny {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e9 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):l4 (2^c.length - 1) ws=AC:=by
 rw[E8,ag];set c2:=2^c.length - 1;set d:=c2^^^d9 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i5,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(d9 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n5 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[n6 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (I5 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=I5 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[x6 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[n6 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=I5 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (I5 ws r (s h) w j a2 o m (by rw[n6 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold l7;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[qY,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold z7;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[n6 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n5 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold z7;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[n6 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[x6 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(z7 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold z7 at t;split_ifs at t
       . rw[n6 (f w j)] at t;simp[h] at t
       . rw[x6 (f w j)] at t;simp[h] at t
       . rw[n5 (f w j)] at t;simp[h] at t
lemma Fb {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e9 M e l w) (h:j1 (f7 M) (g8 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):l4 (2^e.length - 1) i=AC:=by
 have f:=p6 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=I8 hp m j h (Nat.le_refl _) (by omega);refine Ny i j (i.map J.tt).toFinset ∅ (cy _) (BT _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n1,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n5 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Nh hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact Ny i j R S hR hS o t
lemma Nk {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e9 M c l w) (h:j1 (f7 M) (g8 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=p6 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=I8 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BT _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n1,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n5 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Nh y q nu _ h (by rw[bv m,bx,z];omega)
lemma qZ {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e9 M c l w) (h:j1 (f7 M) (g8 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (c6 AC r) j.s0) (2^c.length - 1)||beq (lor (c6 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Nk hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e9 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (c6 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i2,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n5 d];simp[q,p,o]
      . left;rw[n1,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n6 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[x6 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[n1,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[n6 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(c6 AC r).testBit i=AB:=by rw[n1,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[n6 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[x6 d];simp[q]
    . rw[n5 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma rA {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e9 M e t w) (h:j1 (f7 M) (g8 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):A3 (2^e.length - 1) (c6 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Nk hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e9 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (c6 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i2,i2,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n5 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n5 d];simp[p,o,m]
        . left;left;rw[n1,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n6 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[x6 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[x6 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[n1,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[n6 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(c6 AC r).testBit i=AB:=by rw[n1,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[n6 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[x6 c,x6 d];simp[p]
    . rw[x6 c,n5 d];simp[p]
    . rw[n5 c,x6 d];simp[p]
    . rw[n5 c,n5 d];simp[p]
 unfold A3;simp only[g2,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Fg {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j1 (f7 M) (g8 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):w8 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=X1 i h;simp[w8,ha]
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
     . rcases r.1 with s | s<;>simp[w8,g2,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[w8,g2,ae,beq_eq,i5];left;rw[l,j,bj,<- s]
       . simp only[w8,g2,ae,beq_eq,i2];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=X1 i hs';simp only[g8,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm
     simp[w8,g2,hx,b2]
lemma Of {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j1 (f7 M) (g8 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):B5 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f7 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f7] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Fg u3 h h1;cases ws with
   | nil=>simp[w8] at l1
   | cons a t=>cases t with
    | nil=>simpa[B5,w8] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[w8,B5,g2,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[w8] at l1
 . have l3:zs.length=2:=by omega
   have b2:=p6 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 s2,a1.toNat+o.toNat<=nb.toNat /\
      t6 (f7 M) (g8 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      t6 (f7 M) (g8 M) o s1 z2 s2/\s2={e}:=by
     rcases h with ⟨s1,⟨d1,⟨s2,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨s2,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,s2,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,s2,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,s2,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,s2,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,s2,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
    have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ br _ hm)
    have o1:ws≠[]:=fun he=>by
     subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1
     . rcases a0 with ⟨a,_,_,rfl,_⟩;exact BS a (d3 ▸ bs _ (by simp))
     . rcases a0 with ⟨a,rfl,_⟩;exact BS a (d3 ▸ bs _ (by simp))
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
       simp only[B5,g2,ae,beq_eq,i5,i2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[B5,g2,ae,beq_eq,i5,i2,x0];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[B5,g2,ae,beq_eq,i5,i2,x0];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[B5,g2,ae,beq_eq,i5,i2];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def i4 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d7 w.c l).sum
lemma pT {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e9 M d c w) {l:ℕ} (y:l < c.length):i4 h l<=((h.map J.tt).toFinset.filter (fun t=>h7 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i4]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e9 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(o8 f).2 l y;simp only[i4,bu,cu,BW,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h7 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:h7 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i4 at i;omega
  . have q:d7 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p3 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n4 (f7 e) (g8 e) u un (f e) av /\
   (∀ w ∈ ws,j4 e av (w.tt&&&e)) /\
   d7 pz l+lb_l+i4 ws l=32+u+k
lemma qH {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p3 c d k e o m) (hle:f<=e):p3 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma J0 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e9 M j c w) (i:p3 avM_fn c k nu pz v) (b0:j1 (f7 M) (g8 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g7 c.length=g7 c.length:=by
 rw[v9 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j4 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Nj e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Ok r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (O6 f (by omega) a2)
 have hfc:=pT b2 a1 hl;omega
lemma pO {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:g9),(c ∈ t7 l o i d g s v t r a b (e7 d a) (e7 d b) (lor e (c6 d p)) (f5 m (p.reverse++j) f) f AB\/c ∈ t7 l o i d g s v t r a b (e7 d a) (e7 d b) (lor e (c6 d p)) (f5 m (p.reverse++j) f) f AC)->c ∈ C7 l o i d g s v t r a (e7 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,C7,bk,BM,y3,i2,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,C7,bk];right;apply z (y::j) (lor e (e7 d y)) f c;simpa[ba,aN,o6,i2,bg] using q
lemma pP {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:g9),(c ∈ t7 j m h d g r t s q a b (e7 d a) (e7 d b) (lor (lor e (c6 d o)) (c6 d l)) (f5 (o.reverse++i) l.reverse f) f AB\/c ∈ t7 j m h d g r t s q a b (e7 d a) (e7 d b) (lor (lor e (c6 d o)) (c6 d l)) (f5 (o.reverse++i) l.reverse f) f AC)->c ∈ k9 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,k9,bk,BM,y3,i2,co] at p ⊢;left;exact pO l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,k9,bk];right;apply v (y::i) (lor e (e7 d y)) l f c;simpa[ba,aN,o6,i2,bg] using p
lemma rF {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:g9),c ∈ K0 i j g f p r q o a (lor d (c6 AB l)) ((l.reverse++h).reverse++e) e->c ∈ w9 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,w9,bk,BM,y3,i2,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,w9,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,o6,e7,i2,bg] using m
lemma Oz {d c:W J} (e:d.Perm c) (l:ℕ):i4 d l=i4 c l :=
 (e.map _).sum_eq
lemma oY {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e9 M k1 c a) (m:e9 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f7 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p3 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d7 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p3 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d7 b1 l<=62/\d7 b1 l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l):=by
 have f:=o8 i;have g:=o8 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact v0 (v0 i.ha.1 m.ha.1) (v8 i.hb.1)
  . exact v0 (v8 i.ha.1) (v0 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d7 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,x7,w3]
  . exact rN (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact rV (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d7 (a.c&&&b.c) l<=1:=fun l e=>by rw[x7];exact (Z9 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Fa c.length pz (a.c&&&b.c) e2.1 (v8 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n3 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=pL i m t
 have d:∀ l < c.length,d7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d7 ((pz+(a.c&&&b.c)) - nw.c) l+d7 nw.c l=d7 pz l+d7 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d7 (a.c&&&b.c) l<=d7 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n4 (f7 za) (g8 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j4 za q (w.tt&&&za))/\d7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i4 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i4 ws l=d7 a.c l+d7 b.c l+i4 r l:=by rw[Oz y l];simp only[i4,bu,cu];omega
  have s0:i4 (nw::r) l=d7 nw.c l+i4 r l:=by simp only[i4,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j4 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j4 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d7 a.c l=0/\d7 b.c l=0
  . have z1:d7 (a.c&&&b.c) l=0:=by rw[x7,h0.1,h0.2];rfl
    rcases Ob av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Nx c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Nz c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Fw (j w hw)),by omega⟩
  . have o1:d7 a.c l=1\/d7 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>X3 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>X3 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(rM u2 t3).2 o1;rw[x7] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d7 x.c l<=1)->(x=a\/x=b) ->
   p3 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have s2:=n3 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨s2.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[s2.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i4 (nw::x::r) l=d7 x.c l+i4 (nw::r) l:=by simp only[i4,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n3 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n3 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i4 (nw::a::b::r) l=d7 a.c l+d7 b.c l+i4 (nw::r) l:=by simp only[i4,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma pF {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e9 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g8 M a.tt) (y:ws.Perm (a::r)) (q:p3 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d7 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p3 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d7 a1 l<=62/\d7 a1 l=d7 pz l - d7 a.c l):=by
 have e:=o8 d3;have d:=n3 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n4 (f7 n) (g8 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j4 n j (w.tt&&&n))/\d7 (pz - a.c) l+h4+i4 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i4 ws l=d7 a.c l+i4 r l:=by rw[Oz y l];simp only[i4,bu,cu]
  have h3:i4 (nw::r) l=d7 a.c l+i4 r l:=by simp only[i4,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j4 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j4 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d7 a.c l=0
  . rcases Oc (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Nx v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Oa v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Fw (i w hw)),by omega⟩
  . have t:j4 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,O5 (z _ c3)];rcases (A6 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n3 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i4 (nw::a::r) l=d7 a.c l+i4 (nw::r) l:=by simp only[i4,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Fc {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e9 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(w9 M (2^c.length - 1) g e sz ls pz o p f (c9 f)).any (fun s=>l s.ls s.pz s.ws)=AC->u5 M (2^c.length - 1) g (c9 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[w9,ap,ae] at h;change AA (motive:=fun _=>aa) (u5 M (2^c.length - 1) g (c9 o) ls pz d l o m (a::f)) AC _=AC;rw[g2,ae];rcases h with v | h2
  . left;unfold K0 at v;dsimp only at v;cases t:F7 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:w6 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,n7,List.any_cons,any_nil,bl,b2,aj,<- e1,h5,ae] at v;simp only[Gp,i7,P7,Pu,h5]
    have y:beq (lor (c6 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (c6 AB f) (c6 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (c6 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i2,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i2,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:c6 AB o|||a.s1=((c6 AB f|||c6 AB m)|||a.a0)|||a.s0:=by
         rw[b0,A7,y9,o6,<- rU q];apply au;intro j;simp only[ar,e7];cases (c6 AB f).testBit j<;>cases (c6 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,n1,n6 q];have h0:o.any (fun w=>(e7 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n5 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c9 (a::f)=lor (c9 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma W5 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d7 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d7 δ l<=1) (o:c < 64^L) (p:∀ l < L,d7 c l<=1) (s:beq (land (sub pz δ) (g7 L)) (g7 L)=AC) (r:beq (land (sub (sub pz δ) c) (g7 L)) (g7 L)=AC):beq (land (sub pz c) (g7 L)) (g7 L)=AC:=by
 have d:=n3 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d7 (pz - δ) l :=
  (v9 L (pz - δ) d.1).mp (by simpa[i5,beq_eq] using s)
 have g:=n3 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d7 (pz - δ - c) l :=
  (v9 L (pz - δ - c) g.1).mp (by simpa[i5,beq_eq] using r)
 have f:=n3 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((v9 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Od {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d7 g l<=1) (i:e < 64^L/\∀ l < L,d7 e l<=1) (j:f < 64^L/\∀ l < L,d7 f l<=1) (h:d < 64^L/\∀ l < L,d7 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d7 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i2,i5,w3,x7];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma Z8 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e9 M d c w):w.nc < 64^c.length/\∀ l < c.length,d7 w.nc l<=1:=by
 have h:=o8 f;have i:o5 c.length < 64^c.length:=qV c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Fz,Ey c.length l g];have hcl:=(h.2 l g).1
 interval_cases d7 w.c l<;>decide
lemma Nu {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e9 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c9 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c9 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i2,i5,x0,ar,aq,ax] at f;rw[<- f];cases c:(c9 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c9 i).testBit r=AC:=by
     rw[h5,n1,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c9 i).testBit r=AC:=by
     rw[h5,n1,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i5,i2,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma rK {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e9 M c d a) (h:e9 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i5,i2,x0,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma rL {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e9 M c d a) (h:e9 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i5,i2,x0,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Y5 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f5 d e c):w ∈ g:=by rw[f];unfold f5 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma W9 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e9 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:c6 AB (f1 guard isOr a b::k::f5 h i g)=2^c.length - 1):c9 q=2^c.length - 1:=by
 rw[h5];have ha:e9 M c e a:=j a (f ▸ by simp)
 have hb:e9 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,n1];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(c6 AB (f1 guard isOr a b::k::f5 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[n1,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases rK ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,Y5 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n5 (j w y)];simp[p]
lemma oT (m:W J) (r:ℕ):(d9 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[d9,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[d9,ar,aq,ae,ag,Fx,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Nb {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e9 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f5 j l c) (y:l7 ((2^d.length - 1)^^^d9 ws) w=AB):l4 (2^d.length - 1) (f1 o q a b::g::f5 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e9 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e9 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=Y5 a1 v;have t:e9 M d s w:=e2 w c3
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
  rw[oT] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>I5 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f1 o q a b).s1.testBit r=AB:=by
   cases h:(f1 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases rL ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f1 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f5 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Y5 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (Y5 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l7 (p^^^d9 f) w=AB:=by
  unfold l7 at y ⊢;simp only[BP] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^d9 ws) e) 0=AB->beq (land (p^^^d9 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^d9 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^d9 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d9 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i5,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=n6 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^d9 f)&&&e).testBit r=AB:=by rw[<- i5,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(d9 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[E8]
 have d3:f.all (l7 (p^^^d9 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma J1 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f5 d e c:=by
 rw[f] at j;unfold f5;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Nn {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma qG {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f5 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,J1 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,J1 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BX] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Nn f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Nn f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma qF {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f5 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,J1 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,J1 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,J1 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Pl {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e9 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v4,v3];have f:¬ r < c.length:=by omega
 simp[f]
lemma oM {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e9 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:l7 ((2^c.length - 1)^^^d9 d) u1=AB) (d2:l7 ((2^c.length - 1)^^^d9 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->u5 d1 (2^c.length - 1) a2 (c9 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,l7 (e^^^d9 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c9 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l7 at hv;simp only[BP] at hv
  have h4:∃ r,(land (e^^^d9 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^d9 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^d9 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i5,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Pl j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(d9 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(d9 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (I5 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[h5,n1];cases h:d.any (fun w=>(e7 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e7,g.2])
    . have b1:=b2 a ha;rw[e7,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c9 d) a.s1) e=AB:=fun a ha=>z5 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i2,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i2,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (u5 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c9 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma rS {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e9 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d7 pz l) (z2:succ sz=i):((k9 M (2^a2.length - 1) (g7 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/u5 M (2^a2.length - 1) (g7 o.length) (c9 p) ls pz AC d1 p p []=AC)->K9 M (2^a2.length - 1) (g7 o.length) (shiftRight (g7 o.length) 5) (c9 p) (d9 p) ls pz d1 q p (f4 (fun _=>AB) (f3 p))=AC:=by
 let d:=g7 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f3 p).map J.tt).Nodup:=((J5 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f3 p,e9 M a2 o w:=fun w hw=>x1 w ((J5 p).subset hw);have t2:ble (sub sz 1) i=AC:=K1 (by omega);have s2:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=z5 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=z5 (by omega)
 have v:∀ {j a b f g e w},f3 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f5 f g e->l7 (m^^^d9 (f3 p)) w=AB ->
   ¬ (l4 m (f1 d j a b::a::f5 f g e)=AC\/l4 m (f1 d j a b::b::f5 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Nb hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Nb hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f3 p=f.reverse++a::(g.reverse++b::e) ->
   ((l4 m (f1 d j a b::a::f5 f g e)=AC \/
    l4 m (f1 d j a b::b::f5 f g e)=AC)->c a b=AC) ->
   (l9 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e8 f) (e8 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j3 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then p7 M m d (shiftRight d 5) pz (beq (c9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 b0 e) (lor a.tt b.tt)
    else p5 m d (shiftRight d 5) pz (beq (c9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e8 f) (e8 g)) (e8 e) f g (f4 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f3 p:=r ▸ by simp
  have h0:b ∈ f3 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d7 a.c l<=1:=⟨(o8 a0).1,fun l hl=>((o8 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d7 b.c l<=1:=⟨(o8 z).1,fun l hl=>((o8 z).2 l hl).1⟩;have hδ_and:=Od ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (Z8 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (Z8 a0);have hδ_or:=Od ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (Z8 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (Z8 a0)
  have s0:∀ kw:J,I4 m (f1 d j a b).s0 (f1 d j a b).s1 (f1 d j a b).a0 kw f g (f4 b0 e)=l4 m (f1 d j a b::kw::m3 f g e):=fun kw=>by
   rw[Nl,o4,<- W4]
  have r0:c6 AB (AA (f1 d j a b::b::a::m3 f g e) (f1 d j a b::a::b::m3 f g e) f.isEmpty)=lor (c9 (f3 p)) (f1 d j a b).s0:=by
   rw[Nm,<- r]
  obtain ⟨m1,e3,hf⟩:=W8 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f1,ad,↓reduceIte] at s0 r0;unfold l9 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,s2,s1,v2,v1,t3,ah,ai,aj,al,an,ao,k5,ap,n7,n8,ae] at h;refine ⟨m1,?_⟩;simp only[p5,p7,ad,↓reduceIte];apply g6 e3;rw[g2,g2,g2,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- k5] at hb;apply g6 hb;(first | unfold P0 | unfold P3);apply g6 hf;(first | unfold j6 | unfold j8);simp only[z4,o4];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- W4];simpa[f1] using e4));have n:ck a=AC:=by first | exact W5 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact W5 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g6 (by simp[w0,n]);simp only[<- k5] at hb;apply g6 hb;(first | unfold F0 | unfold F3);apply g6 m0;simp only[<- k5] at l0;apply g6 l0;rw[<- s0 a] at e4;apply g6 e4;apply g6 hf;(first | unfold j6 | unfold j8);simp only[z4,o4];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- W4];simpa[f1] using e4));have k:ck b=AC:=by first | exact W5 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact W5 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g6 (by simp[w0,k]);simp only[<- k5] at hb;apply g6 hb;(first | unfold F0 | unfold F3);apply g6 l2;simp only[<- k5] at l0;apply g6 l0;rw[<- s0 b] at e4;apply g6 e4;apply g6 hf;(first | unfold j6 | unfold j8);simp only[z4,o4];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Nu AB hwf' k0 h0 (beq_eq.mp k1);rw[E4] at y;apply g6 (beq_eq.mpr y);unfold Fu;apply g6 l3;rw[E4,y] at k1;apply g6 k1)
     | (have y:=Nu AC hwf' k0 h0 (beq_eq.mp k1);rw[E4] at y;apply g6 (beq_eq.mpr y);unfold Fy;apply g6 l3;rw[E4,y] at k1;apply g6 k1)
     apply g6 hf;(first | unfold j6 | unfold j8);simp only[z4,o4];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:u8),
   (∀ j a b f g e,f3 p=f.reverse++a::(g.reverse++b::e) ->
    (l4 m (f1 d j a b::a::f5 f g e)=AC\/l4 m (f1 d j a b::b::f5 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p5 m d (shiftRight d 5) pz (beq (c9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,p7 M m d (shiftRight d 5) pz (beq (c9 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->y0 ls fA fO (f4 b0 (f3 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[X9]
  exact I3 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e7,k5] using h);exact ⟨hp,by simpa only[k4] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e7,k5] using h);exact ⟨hp,by simpa only[k4] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change K9 M m d (shiftRight d 5) (c9 p) (d9 p) ls pz d1 q p (f4 (fun _=>AB) (f3 p))=AC;unfold K9;cases c2:beq (c9 p) m
 . rw[Op,o4,Oy,show xor m (d9 p)=m^^^d9 (f3 p) from by rw[Fv];rfl]
   cases hf:(f3 p).filter (fun w=>!l7 (m^^^d9 (f3 p)) w) with
   | nil =>
    rw[g2,ae];rcases d3 with t | hu
    . left;unfold Gl;rw[Z4];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,J9];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g2,ae];rcases d3 with t | hu
     . left;unfold Gm
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (J1 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J6,E1];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,J9,E2];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:u5 M m d (c9 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact oM x1 ((J5 p).subset z0.1) ((J5 p).subset y2.1) o0
       (by rw[<- Fv];simpa using z0.2) (by rw[<- Fv];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(k9 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Gn
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=qG hnd' r (fun w=>!l7 (m^^^d9 (f3 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J6,E1];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,J9,E2];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Fo
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=qF hnd' r (fun w=>!l7 (m^^^d9 (f3 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E1];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,E2];exact id) t
 . rw[g2,ae];rcases d3 with t | hu
   . left;rw[Z4];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma rR {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e9 M i t w):(k9 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q4 M (2^i.length - 1) guard (shiftRight guard 5) (c9 r) ls pz k r (f4 (fun _=>AB) (f3 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f3 r,e9 M i t w:=fun w hw=>d3 w ((J5 r).subset hw);have a2:ble (sub c 1) c=AC:=K1 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=B3 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=z5 (by omega);intro v;unfold Q4;cases c1:beq (c9 r) l
 . rw[X9];refine I3 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=W8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e7,ap,any_nil,n7,n8,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Fl | unfold Fp);simp only[k4];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g2] at o;apply g6 hb;apply g6 p;apply g6 o;first
      | (have z:=W3 l (f1 guard AB a b) e f (f4 (fun _=>AB) d);simp only[o4,<- C2,f1,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=W3 l (f1 guard AC a b) e f (f4 (fun _=>AB) d);simp only[o4,<- C2,f1,↓reduceIte] at z;rw[<- z] at q)
      apply g6 q;apply g6 hf;(first | unfold j6 | unfold j8);simp only[z4,o4];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c9 (f3 r)=l:=by
       first
       | exact W9 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- J8 AB (List.Perm.cons _ (List.Perm.cons a (A8 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
       | exact W9 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- J8 AB (List.Perm.cons _ (List.Perm.cons a (A8 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
      rw[E4] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c9 (f3 r)=l:=by
       first
       | exact W9 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- J8 AB (List.Perm.cons _ (List.Perm.cons b (A8 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
       | exact W9 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- J8 AB (List.Perm.cons _ (List.Perm.cons b (A8 e f d)))];exact beq_eq.mp (by simpa[f1] using g))
      rw[E4] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[F4];unfold Gh;refine I3 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=W8 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e7,ap,any_nil,n7,n8,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g6 p;rw[g2,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g2] at o;apply g6 hb;apply g6 o;first
      | (have z:=X2 l (f1 guard AB a b) e f (e5 d);simp only[k4,<- C2,f1,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=X2 l (f1 guard AC a b) e f (e5 d);simp only[k4,<- C2,f1,↓reduceIte] at z;rw[<- z] at q)
      apply g6 q;apply g6 hf;(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn
    . right;rw[g2,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C1 (f1 guard AB a b) a e f d).symm;simp only[f1,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C1 (f1 guard AC a b) a e f d).symm;simp only[f1,↓reduceIte] at hc;rw[<- hc] at g)
      apply g6 g;apply g6 d1;apply g6 hf;(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn
    . right;rw[g2,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(C1 (f1 guard AB a b) b e f d).symm;simp only[f1,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(C1 (f1 guard AC a b) b e f d).symm;simp only[f1,↓reduceIte] at hc;rw[<- hc] at g)
      apply g6 g;apply g6 c3;apply g6 hf;(first | unfold j6 | unfold j8);simp only[t4,k4];exact hn)
lemma rT (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(k9 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q5 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e5 (f3 i))=AC:=by
 unfold Q5
 exact I3 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(W2 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e7,k5] using h);exact ⟨hp,by simpa only[F1,j5,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(W2 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e7,k5] using h);exact ⟨hp,by simpa only[F1,j5,↓reduceIte] using hd⟩)
lemma rJ {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:g9) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e9 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d7 c.pz l) (a1:c.ws.length<=k+4):(w7 target c.ws||(u6 M (2^pairs.length - 1) (g7 lanes.length) (k+2) (nb,c)).any (fun q=>l8 M target g (2^pairs.length - 1) (g7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->l8 M target g (2^pairs.length - 1) (g7 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (h9 c.ws) (succ (succ (k+2)))=AC:=by rw[y5];exact ble_eq.mpr a1
 cases nb
 . unfold l8 u6;simp only[ad,↓reduceIte,ai,al,X8];unfold Z7;simp only[i7,P7,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (c6 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h9 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,F4,h5,v]
         have b2:h9 c.ws<=succ (k+2):=by
          rw[y5] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact pK M (2^pairs.length - 1) (g7 lanes.length) (succ (k+2)) (h9 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,Aa,h5,v];rw[beq_eq.mp o] at d;exact Nq M (2^pairs.length - 1) (g7 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold l8 u6;simp only[↓reduceIte,ah,an,X8];unfold Ab;simp only[i7,P7,Aa,F4,Ox,Oe,h5,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h9 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h9 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[y5] at a0;cases m:beq (h9 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[y5,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h9 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[y5,beq_eq.mpr t] at j;cases j
           have b1:succ (h9 c.ws) < succ (k+2):=by rw[y5];omega
           rcases d with y | z
           . left;exact rT M (2^pairs.length - 1) (g7 lanes.length) (succ (k+2)) (h9 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- h5];exact Fc (g7 lanes.length) (succ (k+2)) (h9 c.ws) c.ls c.pz AC _ c.ws i (by rw[y5];omega) (ble_eq.mpr (by rw[y5];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h9 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- h5];apply rS (succ (k+2)) (h9 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Fc (g7 lanes.length) (succ (k+2)) (h9 c.ws) c.ls c.pz AC _ c.ws i (by rw[y5];omega) (ble_eq.mpr (by rw[y5];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h9 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- h5];exact rR (g7 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (h9 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h9 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- h5];exact Fc (g7 lanes.length) (succ (k+2)) (h9 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (c6 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Nq M (2^pairs.length - 1) (g7 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma sM {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e9 M q f w) (z2:p3 m0 f (k+3) nb.toNat pz t) (xd:n2 (f7 M) (g8 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:g9) (nb':aa),(if !nb||beq t.length (k+4) then c6 AB t=2^q.length - 1/\nb'=AB/\c ∈ k9 M (2^q.length - 1) (g7 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ k9 M (2^q.length - 1) (g7 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ w9 M (2^q.length - 1) (g7 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w)/\p3 m0 f (k+2) nb'.toNat c.pz c.ws/\n2 (f7 M) (g8 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o3 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=X1 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g7 f.length;have x4:∀ l < f.length,32<=d7 pz l:=(v9 f.length pz z2.1).mp (J0 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:j1 (f7 M) (g8 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ v6 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold v6;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Fb hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[I8 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),c6 d (nw::x::r)=y->beq (lor (e7 d nw|||c6 d r) (e7 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i2,<- hc,o6,o6];apply au;intro i;simp only[ar];cases (e7 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (e7 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o3 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n2 (f7 M) (g8 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m->c6 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w) /\
        p3 m0 f (k+2) nu_out c.pz c.ws/\n2 (f7 M) (g8 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o3 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e9 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:w6 M z t=AC:=Ov b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j3 ls a.tt b.tt z=AC:=tU ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=f1 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e9 M q f nw:=by
      have yh:shiftRight gd 5=o5 f.length:=qI f.length;cases e<;>(simp only[nw,f1,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact tW d2 p0 | exact uM d2 p0)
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
       have ha':=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at ha' hb';simp only[g,c2,l2,bu,BW,bd,az,y2,v2];constructor
       . rintro (rfl | h)
         . exact inl rfl
         . try (rcases h with rfl | h;exact inr ha')
           try (rcases h with rfl | h;exact inr hb')
           exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv ha' | exact inr (inl rfl))
         by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩)))
     have zj:=oY (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (qH z2 xr) x4 s k1;have a2:p3 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=J0 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[v9 f.length d1 e2];intro l hl;have zr:=(v9 f.length b0 a2.1).mp c1 l hl;have e4:=o8 d2;have w0:=o8 p0
      have xw:∀ j < f.length,31<=d7 d1 j:=fun j hj=>by
       have hq:d7 d1 j+d7 nw.c j=d7 pz j+d7 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((o8 e3).2 j hj).1;omega
      have hsub_le:d7 b0 l<=d7 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n3 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n3 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n3 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n3 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:c6 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)=c6 d r:=by simp[r,A7,bg]
     have xz:⟨z,b0,g⟩ ∈ t7 M y gd d (k+3) t.length ls pz t a b (e7 d a) (e7 d b) (lor (lor 0 (c6 d l0)) (c6 d l1)) r a1 e:=by
      unfold t7;have hpor':j3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i5,i2,<- o0] using xp
      have hfr':(if e then o2 M z t else n9 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact pE xt;exact pN xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=sJ (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f1] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e7 d nw|||c6 d r:=by
       rw[k2,i2,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e7 d nw|||c6 d r) (e7 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||A3 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0) then v6 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have s2:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||A3 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact rA hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,s2,yf,Bool.or_true,CB,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have s2:beq (e7 d nw|||c6 d r) y=AC:=by simpa[beq_eq,o6] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (c6 d r) nw.s0) y||beq (lor (c6 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact qZ hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,s2,yg,CB,↓reduceIte]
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
       apply pP l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f5 (l0.reverse++[]) l1.reverse a1=r from by simp[f5,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n2 (f7 M) (g8 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e9 M q f w)->(g.map J.tt).toFinset=insert z m->c6 d g=y) ->
      ∃ c ∈ k9 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e9 M q f w) /\
        p3 m0 f (k+2) nu_out c.pz c.ws/\n2 (f7 M) (g8 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=tJ xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (tB M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:c6 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Ff hp zf ya;simp at hnb0
       . exact I8 hp zi zf ya yc (beq_eq.mp zb)
      have h4:n2 (f7 M) (g8 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact pH k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Ff hp a0 (e1 ▸ o3 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>O0 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:n2 (f7 M) (g8 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o3 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=p6 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:w6 M z t=AC:=Ov b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:F7 ls a.tt z=AC:=tF ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e9 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e9 M q f nw:=by subst z1;exact tX (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=pF (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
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
       have ha':=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at ha';simp only[g,c2,↓reduceIte,ad,bu,BW,bd,az,y2,nw];constructor
       . rintro (rfl | h);exact inl rfl;try rcases h with rfl | h
         all_goals first | exact inr ha' | exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv ha' | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩))
     have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv zh,e1,bq ze];omega
     have c1:b0&&&gd=gd:=J0 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[v9 f.length (pz - a.c) e2];intro l hl;have zr:=(v9 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=o8 d2;have xa:=n3 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:c6 AB g=y:=Ff hp a0 (e1 ▸ x1);have k2:lor (lor 0 (c6 AB l0)) (c6 AB a1)=c6 AB r:=by simp[r,A7]
     have yk:⟨z,b0,g⟩ ∈ K0 M y gd (k+3) t.length ls pz t a (lor 0 (c6 AB l0)) r a1:=by
      unfold K0
      simp only[show F7 ls a.tt (xor M a.tt)=AC from by simpa[x0,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show w6 M (xor M a.tt) t=AC from by simpa[x0,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (c6 AB l0)) (c6 AB a1)) a.a0=e7 AB nw|||c6 AB r from by rw[k2,i2,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e7 AB nw|||c6 AB r) y=AC from by simpa[beq_eq,o6] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have s2:beq (lor (e7 AB nw|||c6 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,s2,CB,↓reduceIte,BX];rfl
     have xg:⟨z,b0,g⟩ ∈ w9 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ w9 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=rF l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=z5 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Oj {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e9 M pairs lanes w)->p3 avM_fn lanes k r.toNat pz i->n2 (f7 M) (g8 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->l8 M target (M^^^target) (2^pairs.length - 1) (g7 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=X1 e d;cases r<;>simp[l8,x9,Pi,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold l8 x9;simp only[ad,↓reduceIte];exact Fg e (o3 d) f
   . unfold l8 x9;simp only[↓reduceIte];exact Fg e (o3 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold l8 x9;simp only[ad,↓reduceIte];exact Of e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
    . unfold l8 x9;simp only[↓reduceIte];exact Of e (fun w hw=>(o w hw).sub) c1 b2 (o3 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=p6 (o3 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d7 pz l :=
     (v9 lanes.length pz m.1).mp (J0 a0 e o m (o3 d) f)
    apply rJ (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Pi,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=sM hp a0 e o m d f hg;unfold u6;simp only[y5];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (c6 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def B1 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B1 tt rest
def B2 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B2 tt rest
lemma pX (e:ℕ) (c:W (ℕ×ℕ)):P6 (B1 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[B1],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B1;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*B1 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i5] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*B1 e d)/64 =
       B1 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma pY (e:ℕ) (c:W (ℕ×ℕ)):P6 (B2 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[B2],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold B2;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*B2 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i5] using j
    | succ l =>
     rw[p8]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*B2 e d)/64 =
       B2 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma P2 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e9 M f c w) (h:g.length<=63):g3 g < 64^c.length/\∀ l < c.length,d7 (g3 g) l=i4 g l/\i4 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g3,i4,Z3],by simp[i4]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e9 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=o8 m
  have j:=Fa c.length w.c (g3 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d7 (w.c+g3 d) l=d7 w.c l+i4 d l /\
   d7 w.c l+i4 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j2:ℕ:=36
def d0:ℕ:=68719476735
def i1:ℕ:=67224603283
lemma tE:d0=2^j2 - 1:=by decide +kernel
lemma C5 (r:ℕ):d0.testBit r=decide (r < j2):=by rw[tE,aw]
def Pp:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def uX (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def B6:W (W aa):=Pp.map uX
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def N0 (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ l6 (f7 M) (g8 M) (i1&&&M) k 1 (N0 M)
def K5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t9 e w.tt)&&beq w.hi (t8 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B1 w.tt d)&&beq w.b (B2 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o5 d.length) w.c)
def N1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t9 e w
 let hi:=t8 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B1 w d
 let b:=B2 w d
 let c:=lor a b
 let nc:=xor (o5 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w4:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w4 xs d else w4 xs (x::d)
lemma Z2 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:K5 M d c w=AC):e9 M d c w:=by
 unfold K5 at h;simp only[ag,ce,beq_eq,i5,i2,x0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact pX w.tt c
 . rw[p];exact pY w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h8 (J:W (W aa)) (i:ℕ):ℕ:=y7 (J.map fun w=>w.getD i AB)
lemma sA (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BZ];cases J[r]?<;>simp
lemma x8 (J:W (W aa)) (i r:ℕ):(h8 J i).testBit r=(J.getD r []).getD i AB:=by rw[h8,Ga,sA]
lemma Gg {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Gf {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma sC {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma sB {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Pf (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BZ];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Gq {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h8 (J.map (fun w=>step w g)) i=h8 J i:=by
 apply au;intro r;rw[x8,x8,Pf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[sC (by rw[c _ (Gg h)];exact d)]
 . simp only[h,↓reduceIte];rw[Gf (cs h)]
lemma sO {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h8 J i=0:=by
 apply au;intro r;rw[x8,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Gg h)];exact d)
 . rw[Gf (cs h)];rfl
lemma tM {J:W (W aa)} (hN:J.length=j2) (i r:ℕ) (hr:j2<=r):(h8 J i).testBit r=AB:=by rw[x8,Gf (by omega)];rfl
lemma Pn {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x&&&d0=x:=by apply au;intro r;rw[aq,C5];by_cases h:r < j2<;>simp[h];exact c r (cs h)
lemma Pr {x:ℕ} (c:∀ r,j2<=r->x.testBit r=AB):x|||d0=d0:=by apply au;intro r;rw[ar,C5];by_cases h:r < j2<;>simp[h];exact c r (cs h)
def Gs (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B4 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j2) (g:Gate) (z:ℕ) (c:∀ r,(r < j2->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j2<=r->z.testBit r=AB)):h8 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[x8,Pf];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=sB (w:=J.getD r []) (g:=g);rw[d _ (Gg h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Pt:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def y4 (gs:W Gate):ℕ:=(gs.filter fun g=>Pt g.op).length
lemma oW (C:Circuit):y4 C.gates=PEqualNP.NotBracket.notCount C:=by unfold y4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma sQ {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j2) (av:ac ℕ) (c:∀ i,j4 d0 av (h8 J i)) (g:Gate) (hg:Gs g):∃ z,(j4 d0 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f7 d0 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g8 d0 a))/\h8 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=tM o;have s:∀ r,j2<=r->d0.testBit r=AB:=fun r f=>by rw[C5];simp;omega
 have hmk':∀ r,r < j2->d0.testBit r=AC:=fun r f=>by rw[C5];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨d0,inl (inr (inl rfl)),B4 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨d0,inl (inr (inl rfl)),B4 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h8 J i,inl (c i),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],m i r⟩
  . refine ⟨h8 J i,inl (c i),B4 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],m i r⟩
  . refine ⟨d0^^^h8 J i,?_,B4 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:d0^^^h8 J i=0
        . exact inl (inl e)
        . by_cases d:d0^^^h8 J i=d0
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h8 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h8 J i&&&h8 J j,?_,B4 t o _ _ ?_⟩
    . by_cases e:h8 J i&&&h8 J j=0
      . exact inl (inl e)
      . by_cases d:h8 J i&&&h8 J j=d0
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Pn (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Pn (m i)];exact c i
            . by_cases he:h8 J i=h8 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h8 J i|||h8 J j,?_,B4 t o _ _ ?_⟩
    . by_cases e:h8 J i|||h8 J j=0
      . exact inl (inl e)
      . by_cases d:h8 J i|||h8 J j=d0
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Pr (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Pr (m i)] at d;exact absurd rfl d
            . by_cases he:h8 J i=h8 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x8,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨d0^^^h8 J i,?_,B4 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:d0^^^h8 J i=0
        . exact inl (inl e)
        . by_cases d:d0^^^h8 J i=d0
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h8 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,x8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def Q0 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma sV (c:W Gate):∀ J,Q0 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[Q0]
 | cons g c d=>intro J;show Q0 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma sW (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Gs g)
  (m:tgt≠0) (l:tgt≠d0) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=j2 ->
   (∀ i,j4 d0 av (h8 J i))->∀ o,h8 (Q0 gs J) o=tgt ->
   l6 (f7 d0) (g8 d0) tgt gs.length (y4 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=sQ hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j2:=by simp[hN]
  have e:y4 gs<=y4 (g::gs):=by
   unfold y4;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j4 d0 av (h8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Gq hl g hi];exact d i
    exact inl (E3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j4 d0 (insert z av) (h8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Gq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E3 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j4 d0 (insert z av) (h8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Gq hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:y4 (g::gs)=y4 gs+1:=by
     unfold y4;rw[BL,ite_eq_left (by simp[Pt,j])];simp
    have h:y4 (g::gs) - 1=y4 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma uN:B6.length=j2:=by decide +kernel
lemma Ps:∀ w ∈ B6,w.length=12:=by decide +kernel
lemma Om:i1≠0/\i1≠d0/\i1&&&d0=i1:=by decide +kernel
lemma tP:(AH 12).all (fun i=>let x:=h8 B6 i
 beq x 0||beq x d0||(a5.map (fun u=>land u d0)).contains x)=AC:=by decide +kernel
def Y9 (i j w:Nat):Nat:=W0 (CD 2 i) fun pi=>W0 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma qbr (i j w:Nat):Y9 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Y9;rw[Gx,Gx,Am,Am];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma qN (i j w k:Nat):(Y9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[qbr];by_cases e:i=j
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
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Y9 i j (m8 xs w)
def Fr:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Fr xs)
lemma N9 (c:W (Nat×Nat)) (w k:Nat):(m8 c w).testBit k=w.testBit (Fr c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (qN i j _ k).trans (e _)
lemma qK (c:W (Nat×Nat)):Function.Injective (m8 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Fr c).surjective k;simpa only[N9] using congrArg (fun z:Nat=>z.testBit j) d
lemma qJ (c:W (Nat×Nat)) (a b:Nat):m8 c (a&&&b)=m8 c a&&&m8 c b:=by apply au;intro j;simp only[N9,aq]
lemma qW (c:W (Nat×Nat)) (a b:Nat):m8 c (a|||b)=m8 c a|||m8 c b:=by apply au;intro j;simp only[N9,ar]
lemma qL (c:W (Nat×Nat)) (a b:Nat):m8 c (a^^^b)=m8 c a^^^m8 c b:=by apply au;intro j;simp only[N9,ax]
lemma pZ (c:W (Nat×Nat)):m8 c 0=0:=by apply au;intro j;simp[N9]
lemma Ns (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):l6 (f7 m) (g8 m) g k nu s->l6 (f7 (m8 i m)) (g8 (m8 i m)) (m8 i g) k nu (s.image (m8 i)):=by
 let f:=m8 i;have t:Function.Injective f:=qK i;have z0:f 0=0:=pZ i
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
      . exact bd.mpr (inl (qJ i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (qW i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (qL i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def m4 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (f7 M) (g8 M) (i1&&&M) k 1 (m4 M A)
def C9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::C9 xs (am/2) else C9 xs (am/2)
def B (am:ℕ):W ℕ:=C9 a5 am
lemma qC {M k:ℕ} (h:c5 M k):U M a5 k:=h
lemma Og {M k:ℕ} (h:U M a5 k):c5 M k:=h
lemma sY {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):m4 M A ⊆ m4 M d:=by intro x c;simp only[m4,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Nt {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (J3 d (sY h))
lemma pR {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Nt (fun a d=>bp.mp (bo.mp h a d)) e
lemma Y8 (L:W ℕ):∀ (d a:ℕ),a ∈ C9 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[C9] at c
 | cons x xs e =>
  intro d a c;simp only[C9] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma oX (c:ℕ) {M k:ℕ} (h:c5 M k):U M (B c) k :=
 Nt (fun a d=>Y8 a5 c a d) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ m4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n2 (f7 M) (g8 M) (i1&&&M) 1 0 zs S
lemma Et {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=qR g;exact h e S d i (fun _ f=>nomatch f) c
lemma rI (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a4 M s K e) (z:a4 M A K (w::e)):a4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[m4,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def Q3 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def l5 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v7 M d (AH j2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w4 raw []).map (N1 e f)
def B0 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=v7 M d (AH j2)
 beq (land M d0) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g7 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (K5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=v7 M d (AH j2)
 beq (land M d0) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g7 e.length) &&
 beq i (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i0 (M d f g:ℕ):aa :=
 let e:=v7 M d (AH j2)
 beq (land M d0) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b3 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g7 d.length) &&
 beq f (m2 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:i0 M c d j=AC) (i:b3 M f g K e=AC):d8 M c d j f g K e=AC:=by unfold d8;unfold i0 at h;unfold b3 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma rC (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):B0 M c f i g h K e d A=(d8 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (K5 M (v7 M c (AH j2)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Pb:∀ (d c:W ℕ) (y:ℕ),y ∈ w4 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[w4]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[w4,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[w4,ite_eq_right e,f,aF,aF];tauto
lemma rD:∀ (d c:W ℕ),c.Nodup->(w4 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[w4];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[w4,ite_eq_left e];exact f c h
  . rw[w4,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma uU (c d:W (ℕ×ℕ)) (w:ℕ):(N1 c d w).tt=w:=rfl
lemma sR (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (N1 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,uU]
lemma Pj (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(l5 M c d A).map J.tt=w4 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 sR _ _ _
lemma sP {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):K5 M c d (N1 c d y)=AC:=by unfold K5 N1;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Pg {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ l5 M c d A):∃ x ∈ A,w=N1 (v7 M c (AH j2)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[l5,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Pb _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Fq {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:d8 M c e i f g K d=AC):B0 M c e i f g K d (l5 M c d A) A=AC:=by
 rw[rC,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Pj];exact rD _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Pg l;exact sP (by rw[i5,i5,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((l5 M c d A).map J.tt).contains (land x M))=AC
   rw[Pj];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Pb _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Pg l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=sZ d c
lemma pC {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e :=
 fun f=>h (O6 f c (le_refl 1))
lemma qB {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma oO {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a4 M A K d:=by intro zs S e f _ c;exact h (J3 (O6 (No (o3 c)) e (le_refl 1)) f)
lemma Pa {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:B0 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>Q3 M k0 l&&A0 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n2 (f7 M) (g8 M) c 1 0 zs (l.map J.tt).toFinset):a4 M A K k0:=by
 unfold B0 at h2
 simp only[ag,ce,beq_eq,ble_eq,i5,x0,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=v7 M c (AH j2)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Ft M c (AH j2)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i1&&&p.1:=by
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
  Z2 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[m4,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n2 (f7 M) (g8 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o3 hpor'
 have h3:l.length<=K+1:=by
  have:=p6 htr';rw[bv b0,bx] at this;omega
 have t2:=X4 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=P2 i (by omega)
 have b1:=n3 d.length (m2 K d) (g3 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p3 (fun M'=>m4 M' A) d K 1 (o - g3 l) l:=by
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
 have s2:(o - g3 l)&&&m=m:=by
  rw[l2];exact J0 (avM_fn:=fun M'=>m4 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=O0 v i htr';rw[hl,y3] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < j2
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,C5] at this;simp[h4] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,C5] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Fj,P1,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:A0 k1 m o K l=AC:=by
  unfold A0;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i5];refine ⟨⟨⟨h3,s2⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact O0 v i htr'
    . simp only[ah];exact I8 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Fb v b0 i htr' t h
    . rfl
 have k2:Q3 M k0 l=AC:=by
  simp only[Q3,bo,i5,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>Q3 M k0 l&&A0 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma pJ {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:B0 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:A0 e1 m g K e=AC->!l8 M c b1 e1 m K AC 0 (sub g (g3 e)) e=AC):a4 M A K A:=by
 unfold B0 at h4
 simp only[ag,ce,beq_eq,ble_eq,i5,x0,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have s2:c≠M:=fun he=>by simp[he] at m1
 let r:=v7 M c (AH j2)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Ft M c (AH j2)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i1&&&p.1:=by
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
 have j:∀ w ∈ e,e9 M r d w:=fun w hw=>Z2 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[m4,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n2 (f7 M) (g8 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o3 hpor'
 have k0:e.length<=K+1:=by
  have:=p6 htr';rw[bv k,bx] at this;omega
 have r1:=X4 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=P2 j (by omega)
 have b0:=n3 d.length (m2 K d) (g3 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p3 (fun v2=>m4 v2 A) d K 1 (g - g3 e) e:=by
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
 have r0:(g - g3 e)&&&m=m:=by
  rw[d1];exact J0 (avM_fn:=fun v2=>m4 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=O0 o j htr';rw[hl,y3] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j2,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,C5] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < j2,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply s2;apply au;intro b;by_cases k1:b < j2
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,C5] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Fj,P1,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:A0 e1 m g K e=AC:=by
  unfold A0;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i5];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact O0 o j htr'
    . simp only[ah];exact I8 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Fb o k j htr' y h
    . rfl
 have h1:=Oj (avM_fn:=fun v2=>m4 v2 A) t2 s2 o t K AC 0
  (g - g3 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !l8 M c b1 e1 m K AC 0 (g - g3 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma x5 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g3 (l5 M c d A)),l5 M c d A⟩]:W g9).all (fun s=>!l8 M c e i f K AC s.ls s.pz s.ws)=AC):a4 M A K A :=
 pJ (Fq j) l (fun _=>by simpa using h)
lemma pM {K m:ℕ} (d:a5.all (fun x=>(land x d0==x)&&(x != 0)&&(x != d0))=AC) (h:a4 d0 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n2 (f7 d0) (g8 d0) i1 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&d0=x/\x≠0/\x≠d0:=by
  have f:=bo.mp d x (Y8 a5 m x e);simpa[ag,i5,and_assoc] using f
 have j:i1&&&d0=i1:=Om.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma b8 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=pR h d
lemma a8 (c:ℕ) {M k:ℕ} (h:c5 M k):U M (B c) k:=oX c h
lemma V9 {M e d:ℕ} {A:W ℕ} (c:e<=d) (h:U M A d):U M A e:=pC c h
lemma a9 {M k:ℕ} (h:c5 M k):U M a5 k:=h
lemma d5 {M k:ℕ} (h:U M a5 k):c5 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a4 M d K c) (f:a4 M A K (w::c)):a4 M A K c:=rI w e g f
lemma c0 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d:=qB e h
lemma m7 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a4 M A K c:=oO c h
lemma h6 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=Et h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def Ag (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ni {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Ag M A<->x ∈ m4 M A:=by
 simp only[Ag,m4,bw,ay,be,az,
  ag,ce,i5]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m8 xs M) M'&&beq (m8 xs (land i1 M)) (land i1 M')&&(Ag M A).all (fun x=>(Ag M' A').contains (m8 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=AC) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,i5,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Ns e M (i1&&&M) k 1 (m4 M A) l;rw[o,m] at hb';apply h;apply J3 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Ni.mp (d x (Ni.mpr j))
lemma Fn:∀ (c:W ℕ) (m:ℕ),c.Nodup->(C9 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold C9
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (Y8 c (m/2) x d),Fn c (m/2) e.2⟩
  . exact Fn c (m/2) e.2
def i3 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub d0) M_sub&&!beq (land i1 M_sub) 0&&!beq (land i1 M_sub) M_sub&&ble K ((A.filter (fun u=>h7 M_sub u)).length+K_sub)
lemma i9 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x d0==x)&&(x != 0)&&(x != d0))=AC) (c3:a5.Nodup) (c:i3 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):a4 d0 (B m) K (B m):=by
 unfold i3 at c;simp only[ag,ce,beq_eq,ble_eq,i5] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i1&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i1&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i1&&&d0=i1:=Om.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&d0=x/\x≠0/\x≠d0:=by
  have hp:=bo.mp s x (Y8 a5 m x hx);simpa[ag,i5,and_assoc] using hp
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
 obtain ⟨mc,b1,d1⟩:=Nj j c2 c1 zs 1 (B m).toFinset (m4 M_sub (B m)) b2 g;have v:(B m).Nodup:=Fn a5 m c3
 have f:((B m).toFinset.filter (fun w=>h7 M_sub w=AC)) =
   ((B m).filter (fun w=>h7 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h7 M_sub w=AC)).card =
   ((B m).filter (fun w=>h7 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (O6 d1 d (le_refl 1))
def J7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g9
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g9) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g9) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (l4 e l) (beq len K))
       (beq (c6 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W g9) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g9)
       (AA (motive:=fun _=>W g9) []
        (J7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g9) []
       (W0 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g9) []
         (W0 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g9) []
           (J7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def v5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g9:=J7 h e K g M d (K7 AC d) 0 f 0 []
lemma sN (d c:W J):g3 (d++c)=g3 d+g3 c:=by
 induction d with
 | nil=>simp[g3]
 | cons w e ih=>change w.c+g3 (e++c)=(w.c+g3 e)+g3 c;omega
lemma Eu {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e9 M c e w) (r:ℕ) (j:c.length<=r):(c6 d g).testBit r=AB:=by
 rw[n1];simp only[BG];intro w h;have i:=Pl (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Nr {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e9 M c e w) (h:c6 AB g=2^c.length - 1):c6 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,n1,bt] at o;obtain ⟨w,j,d⟩:=o;rw[n1,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Eu f r i,aw];simp[l]
lemma Nf {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e9 M c d w) (g:∀ w ∈ f,e9 M c d w) (e:c6 AC (l++p)=2^c.length - 1):lor (c6 AC l) (c6 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((c6 AC l)|||(c6 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,A7,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[n1,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(c6 AC f).testBit r=AC:=by
      rw[n1,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Eu h r j,Eu g r j,aw];simp[q]
lemma pV {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e9 M l c w) (s:∀ w ∈ q,e9 M l c w) (v:(p++q).length<=K+1) (hg:(m2 K c - g3 (p++q))&&&g7 c.length=g7 c.length):(m2 K c - g3 p)&&&g7 c.length=g7 c.length:=by
 have y:=X4 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e9 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=P2 o (by omega);have i:=P2 m (by simp at v;omega)
 have h:=n3 c.length (m2 K c) (g3 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n3 c.length (m2 K c) (g3 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[v9 c.length _ h.1] at hg;rw[v9 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i4 p e<=i4 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i4]
  | cons w ws ih=>simp only[cd,i4];exact Nat.add_le_add_left ih _
 omega
lemma Ng {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e9 M d lanes w)->Q3 M c3 (c.reverse++l2)=AC->A0 (2^d.length - 1) (g7 lanes.length) (m2 K lanes) K (c.reverse++l2)=AC->(⟨0,m2 K lanes - g3 (c.reverse++l2),c.reverse++l2⟩:g9) ∈ J7 (2^d.length - 1) (g7 lanes.length) K c3 M s (K7 AC s) c.length (m2 K lanes - g3 c.reverse) (c6 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold A0 at v;simp only[ag,ce,ble_eq,beq_eq,i5] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:c6 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Nr t l
  unfold J7
  have h0:(!c.isEmpty&&beq (c6 AC c.reverse) (2^d.length - 1))=AC:=by
   simp[c1,l1]
  have e4:AA
    (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (c6 AB c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=AC:=by
   cases h1:c.length.beq (K+1)
   . simp only[i7];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,m2 K lanes - g3 c.reverse,c.reverse⟩:g9) ∈
   AA (motive:=fun _=>W g9) [] [⟨0,m2 K lanes - g3 c.reverse,c.reverse⟩]
    (AA
     (AA AC (l4 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (c6 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e9 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e9 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e9 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e9 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold A0 at h;simp only[ag,ce,ble_eq,beq_eq,i5] at h
  have m:c6 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Nr k1 l
  rw[sL AC (w::s)];unfold J7;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (c6 AC c.reverse) (c6 AC s)=2^d.length - 1 :=
    Nf hsub' g i m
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
   have d3:g3 (w::c).reverse=g3 c.reverse+w.c:=by
    rw[ba,sN];change g3 c.reverse+(w.c+0)=_;omega
   have e2:sub (m2 K lanes - g3 c.reverse) w.c =
     m2 K lanes - g3 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e9 M d lanes x:=fun x hx=>by
    rw[ba,bk,BX] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e9 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m2 K lanes - g3 (w::c).reverse)&&&g7 lanes.length =
     g7 lanes.length:=by
    apply pV o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (c6 AC c.reverse) w.s1=c6 AC (w::c).reverse:=by
    rw[ba,A7];change (c6 AC c.reverse)|||w.s1=(c6 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (c6 AC (w::c).reverse) (c6 AC s)=2^d.length - 1:=by
    apply Nf hsub' o i;rw[q];exact m
   simp only[y,i7,↓reduceIte,Gx,e2,i5,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e9 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma qX {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:B0 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(v5 c2 j f K k2 M m).all (fun s=>!l8 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a4 M A K k2:=by
 have m1:=b2;unfold B0 at b2
 simp only[ag,ce,beq_eq,ble_eq,i5,x0,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=v7 M d (AH j2)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Ft M d (AH j2)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f7 p.1) (g8 p.1) (d&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i1&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e9 M a1 c w:=fun w hw=>Z2 (x w hw);apply Pa m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g3 l,l⟩:g9) ∈ v5 c2 j f K k2 M m:=by
  unfold v5;rw[d3,r,t]
  have h1:=Ng p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g3,c6] using h1
 have c3:∀ w ∈ l,e9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o3 d2
 have p1:l.length<=K+1:=by
  have:=p6 htr';rw[bv e1,bx] at this;omega
 have o0:=X4 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=P2 c3 (by omega)
 have z:=n3 c.length (m2 K c) (g3 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p3 (fun t2=>m4 t2 A) c K 1 (f - g3 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have s2:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,m4 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,s2.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Oj (avM_fn:=fun t2=>m4 t2 A) s0 r2 h3 o K AC 0
  (f - g3 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g3 l,l⟩ c1;change !l8 M d a2 c2 j K AC 0 (f - g3 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b5 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:d8 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(v5 i e g K j M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):a4 M A K j :=
 qX (Fq l) m h
lemma e0 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d8 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(v5 i e g K [] M (l5 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 Et (b5 j l h)
lemma m6 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:d8 M c f i e g K d=AC) (m:∀ p ∈ d,c5 p.1 (p.2 - 1)) (h:(v5 i e g K [] M (l5 M c d a5)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):c5 M K :=
 Og (e0 j (fun p l=>qC (m p l)) h)
abbrev u7 (cell target ngoal m60 guard k:ℕ) (s:g9):aa :=
 !l8 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev Ae (cell target ngoal m60 guard k:ℕ) (q:aa×g9):aa :=
 !l8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (v5 M60 GD BI K req M (l5 M T L A)).all (u7 M T NG M60 GD K)
lemma sI {K v t:ℕ} {g:W ℕ} (b0:d8 d0 i1 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x d0==x)&&(x != 0)&&(x != d0))=AC) (a2:(v5 v 0 0 K [] d0 (l5 d0 i1 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a4 d0 (B m) K (B m)):c5 d0 K:=by
 have c:=Fq (A:=a5) b0;have a0:=c;unfold B0 at c
 simp only[ag,ce,beq_eq,ble_eq,i5,x0,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=v7 d0 i1 (AH j2)
 have i:∀ w ∈ l5 d0 i1 [] a5,e9 d0 r [] w :=
  fun w hw=>Z2 (k w hw)
 apply Og;apply Et;apply Pa a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (l5 d0 i1 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g3 l,l⟩:g9) ∈
   v5 v 0 0 K [] d0 (l5 d0 i1 [] a5):=by
  unfold v5
  have h1:=Ng (lanes:=[]) b1 (fun _ h=>by cases h)
   (l5 d0 i1 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g7,m2] using z)
  rw[q];simpa[g3,c6,g7,m2] using h1
 have h:=bo.mp a2 ⟨0,0 - g3 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact pM y (a1 m hm) zs hz hp
abbrev da:=[(30534534940,9)]
abbrev db:=[(218104653,8)]
abbrev dc:=[(57811619893,11)]
abbrev dd:=[(16110059535,9)]
abbrev de:=[(2929355,9)]
abbrev df:=[(469763868,8)]
abbrev dg:=[(9177315,8)]
abbrev dh:=[(16361717775,10),(25087967255,10)]
abbrev di:=[(57811402805,10)]
abbrev dj:=[(46182346795,10)]
abbrev dk:=[(31625172829,11)]
abbrev dl:=[(31625054045,10)]
abbrev dm:=[(16361717775,10)]
abbrev dn:=[(41886154791,9),(16110059535,9)]
abbrev dp:=[(37590282275,9)]
abbrev dq:=[(14176748365,9)]
abbrev dr:=[(771943342,10)]
abbrev ds:=[(15445690,10)]
abbrev dt:=B 4031
abbrev du:=B 3583
abbrev dv:=B 4063
abbrev dw:=B 3839
abbrev dx:=B 4091
abbrev dy:=B 2047
abbrev dz:=B 3071
abbrev ea:=B 4093
abbrev eb:=B 3967
abbrev ec:=B 4094
abbrev ed:=B 4079
abbrev ee:=B 4087
abbrev ef:=B 3067
abbrev eg:=B 3579
abbrev eh:=B 3963
abbrev ei:=B 4029
abbrev ej:=B 3581
abbrev ek:=B 3039
abbrev el:=B 3551
abbrev em:=B 3965
abbrev en:=B 4015
abbrev eo:=B 4027
abbrev ep:=B 3567
abbrev er:=B 3069
abbrev es:=B 3055
abbrev et:=B 3837
abbrev eu:=B 3807
abbrev ev:=B 3582
abbrev ew:=B 2046
abbrev ex:=B 2045
abbrev ey:=B 4023
abbrev ez:=B 3999
abbrev fa:=B 3823
abbrev fb:=B 4030
abbrev fc:=B 2043
abbrev fd:=B 2039
abbrev fe:=B 3831
abbrev ff:=B 2031
abbrev fg:=B 2015
abbrev fh:=B 3575
abbrev fi:=B 3070
abbrev fj:=B 3838
abbrev fk:=B 3835
abbrev fl:=B 3063
abbrev fm:=B 3966
abbrev fo:=B 3935
abbrev fp:=B 3959
abbrev fq:=67645734912
abbrev fr:=1056964608
abbrev fs:=4363141380
abbrev ft:=2181570690
abbrev fu:=8726282760
abbrev fv:=1090785345
abbrev fw:=16515072
abbrev fx:=17452565520
abbrev fy:=0xfffffffffffffffffffffffffffffffffffffff
abbrev fz:=0x7ffffffffffffffffffffffff
abbrev ga:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gb:=34905131040
abbrev gc:=0x7fffffffffffffff
abbrev gf:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gg:=31625054045
abbrev gh:=0xfffffffffffffffffffffffff
abbrev gi:=258048
abbrev gj:=0xffffffffffffffffffffffff
abbrev gk:=0xffffffffffffffff
abbrev gl:=66521665405
abbrev gm:=57811402805
abbrev gn:=0x820820820
abbrev gp:=255591375
abbrev gq:=788724719
abbrev gr:=51266908207
abbrev gu:=33814216735
abbrev gv:=771943342
abbrev gw:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gx:=63366479611
abbrev gy:=59993190455
abbrev gz:=50478382063
abbrev ia:=0x7ffffffff
abbrev ib:=0x20820820
abbrev ic:=0xfffffffffffffff
abbrev ie:=16361717775
abbrev ig:=11451115
abbrev ii:=41886157287
abbrev ij:=0x820820820820
abbrev ik:=16357848015
abbrev il:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev im:=54774205683
abbrev ip:=33806219231
abbrev iq:=0x820820820820820
abbrev ir:=31632654365
abbrev it:=0x20820820820820
abbrev iu:=0x20820820820820820820820820820820820820820820820820820
abbrev iv:=0x20820820820
abbrev iw:=33814218719
abbrev ix:=68719218687
abbrev iy:=67224603283
abbrev iz:=54774414579
abbrev ja:=16361718720
abbrev jb:=0x820820
abbrev jc:=66537902141
abbrev jd:=33814218688
abbrev je:=22906404864
abbrev jf:=801045487
abbrev jg:=251720655
abbrev jh:=0x20820820820820820820820820820820820820820820
abbrev ji:=29451093696
abbrev jj:=59070221815
abbrev jk:=52613550129
abbrev jl:=25087967255
abbrev jm:=0x7ffffffffffffffffffffff
abbrev jn:=50478379055
abbrev jo:=30131880465
abbrev jp:=64356093691
abbrev jq:=39738146853
abbrev jr:=22906490880
abbrev js:=16110060495
abbrev jt:=16110059535
abbrev ju:=14176748365
abbrev jv:=221511693
abbrev jw:=48330362925
abbrev jx:=46182346795
abbrev jy:=0xffffffffffffffffffffffffffffffffffff
abbrev jz:=0x820820820820820820820820820820820820820820820
abbrev kc:=0xfffffffff
abbrev kd:=187433675
abbrev ke:=0x20820
abbrev kf:=14176747533
abbrev kg:=0x820820820820820820820820820820820820820
abbrev kh:=49085337645
abbrev ki:=39728599077
abbrev kj:=28998219483
abbrev kk:=26843547225
abbrev kl:=14180155392
abbrev km:=13962104845
abbrev kn:=13962051597
abbrev ko:=218104653
abbrev kp:=9320675
abbrev kq:=0x20820820820820820820820820820
abbrev kr:=44023582761
abbrev ks:=22900899861
abbrev kt:=1493173580
abbrev ku:=630456357
abbrev kv:=52613352561
abbrev kx:=37590282275
abbrev ky:=30534534940
abbrev kz:=14180208653
abbrev la:=14180208640
abbrev lc:=13962051584
abbrev ld:=255591360
abbrev lf:=238551054
abbrev lg:=1494873452
abbrev lh:=65028491793
abbrev li:=54761045235
abbrev lj:=31632773149
abbrev lk:=29451093723
abbrev ll:=29444126427
abbrev lm:=221512512
abbrev ln:=14180155405
abbrev lp:=11998593024
abbrev lq:=754977645
abbrev lr:=119275968
abbrev lu:=65431392060
abbrev lv:=61069069880
abbrev lw:=55630049331
abbrev lx:=41886154791
abbrev ly:=31632656192
abbrev lz:=31625172829
abbrev ma:=13958644557
abbrev mb:=11814088715
abbrev md:=9177315
abbrev me:=0x20820820820820820820820
abbrev mf:=1493173612
abbrev mg:=103023235
abbrev mh:=60129775160
abbrev mi:=56706993460
abbrev mj:=26843649625
abbrev ml:=22900985877
abbrev mm:=13086229248
abbrev mn:=0xfffff
abbrev mo:=0x820820820820820820820
abbrev mq:=62292101779
abbrev mr:=58632568851
abbrev ms:=57811619893
abbrev mt:=52344913968
abbrev mu:=51539610672
abbrev mv:=50040537091
abbrev mw:=49403005571
abbrev mx:=35442130977
abbrev my:=32319471635
abbrev mz:=28998108891
abbrev nd:=27262977625
abbrev nf:=22554169344
abbrev ng:=21810380820
abbrev nh:=20406154432
abbrev ni:=13089374208
abbrev nj:=620759397
abbrev nl:=234881920
abbrev nm:=218157901
abbrev nn:=152568140
abbrev np:=1006636860
abbrev nq:=620908581
abbrev nr:=238551936
abbrev ns:=234939264
abbrev nt:=119275527
abbrev nv:=61203521145
abbrev nx:=56922210357
abbrev ny:=52613349425
abbrev nz:=30138433553
abbrev oa:=2929355
abbrev ob:=22548664341
abbrev oc:=21815623680
abbrev od:=11998638080
abbrev oe:=170601
abbrev og:=1494745100
abbrev oh:=145635
abbrev oi:=1360621604
abbrev oj:=1226371116
abbrev ok:=1075376492
abbrev ol:=1074377832
abbrev oo:=234939278
abbrev oq:=0x7fffffffffffff
abbrev os:=0x5845024807e365d4c5057
abbrev ot:=53435433009
abbrev ou:=51539804208
abbrev ov:=32312918675
abbrev ow:=26843648025
abbrev ox:=22554083328
abbrev oy:=20724842496
abbrev oz:=20401173696
abbrev pa:=15270936590
abbrev pb:=15133049475
abbrev pc:=51118083
abbrev pd:=738200320
abbrev pe:=687868521
abbrev pf:=637667971
abbrev pg:=151056748
abbrev ph:=9666035721
abbrev pk:=7518027783
abbrev pl:=65514491965
abbrev pm:=65431146300
abbrev pn:=56451399697
abbrev po:=52626395185
abbrev pp:=44711280681
abbrev pr:=39738146816
abbrev ps:=37581107235
abbrev pt:=37580963875
abbrev pu:=30541873180
abbrev pv:=16110121935
abbrev pw:=16106189775
abbrev px:=1224798540
abbrev py:=11811160075
abbrev ra:=10907811840
abbrev rb:=10881667
abbrev rc:=0xffffffff
abbrev rd:=477102108
abbrev re:=238609280
abbrev rf:=117469191
abbrev rg:=1493300556
abbrev rh:=1360003108
abbrev ri:=886046772
abbrev rj:=648415875
abbrev rk:=62292471482
abbrev rl:=54774411315
abbrev rm:=49085153325
abbrev rn:=49085153280
abbrev ro:=37590138915
abbrev rp:=31146233885
abbrev rq:=221512525
abbrev rr:=187433664
abbrev rs:=184595147
abbrev rt:=15270937472
abbrev ru:=150995529
abbrev rv:=11995754507
abbrev rx:=8785953
abbrev ry:=2884299
abbrev rz:=755161965
abbrev sc:=7518028224
abbrev sd:=7516192775
abbrev se:=732692523
abbrev sf:=704817834
abbrev sg:=630456320
abbrev sh:=562298913
abbrev si:=255652800
abbrev sj:=170394240
abbrev sk:=152629612
abbrev sn:=119304199
abbrev so:=4719762
abbrev sp:=2359881
abbrev sq:=67224472211
abbrev sr:=65043562513
abbrev ss:=62159588985
abbrev su:=53699938451
abbrev sv:=53448278065
abbrev sw:=48330362880
abbrev sx:=40810842243
abbrev sy:=32319472275
abbrev s3:=32319472256
abbrev s4:=30534534912
abbrev s5:=29451091995
abbrev s6:=28991141595
abbrev s7:=25769805336
abbrev s8:=22900985856
abbrev s9:=22548578325
abbrev ta:=20724920320
abbrev tb:=19332072576
abbrev tc:=15445690
abbrev td:=15135408131
abbrev te:=14176748352
abbrev tf:=11995754496
abbrev tg:=0x820820820820820820
abbrev th:=0x279e79a39279e79e79e79e69a69a69a6924965924924924921861
abbrev ti:=178923
abbrev tj:=0x20820820820820820
abbrev tk:=9318435
abbrev tm:=8915106
abbrev tn:=2883595
abbrev tp:=721599211
abbrev tq:=664537575
abbrev tr:=654473703
abbrev ts:=637667970
abbrev tu:=477103872
abbrev tv:=469763868
abbrev tw:=335545620
abbrev tx:=255590415
abbrev ty:=201376512
abbrev tz:=187478720
abbrev ua:=187432971
abbrev ub:=134275372
abbrev uc:=117469639
abbrev ud:=1494746476
abbrev ue:=1494746444
abbrev uf:=1494746432
abbrev ug:=1494339628
abbrev uh:=1494220812
abbrev ui:=141474
abbrev uj:=1226309644
abbrev uk:=11182122
abbrev ul:=1075315044
abbrev um:=1074267232
abbrev uo:=0x10040c592286
abbrev uq:=8652897
abbrev ur:=62862396051
abbrev ut:=59070218295
abbrev uu:=57797512565
abbrev uv:=56922427445
abbrev uw:=56720621620
abbrev ux:=55834578228
abbrev uy:=49403002883
abbrev uz:=3933135
abbrev va:=36507361314
abbrev vb:=29444126400
abbrev vc:=27957396096
abbrev vd:=26843649600
abbrev ve:=23628088704
abbrev vf:=20719939584
abbrev vg:=16110121920
abbrev vh:=15135408768
abbrev vi:=13958697792
abbrev vj:=12954370049
abbrev vk:=11998593035
abbrev vl:=10740039690
abbrev vm:=0x9279e79e79269e59e79e79e69e28a39238e39249259a9
abbrev vn:=0x26119b2031d526279c8047d61e049a5024d419e480652
abbrev vo:=0x116094012
abbrev vp:=0x238e59649a79e79e48a49e79a69679e78e79229e29e6
abbrev vq:=920125494
abbrev vr:=872418612
abbrev vs:=620757029
abbrev vt:=469878556
abbrev vu:=218104640
abbrev vv:=201327372
abbrev vw:=13315250
abbrev vx:=117469632
abbrev vy:=0x5a170328f8954a060218e79468020c8a36c5251597
abbrev vz:=0x3fffffffffffff
abbrev wc:=786627
abbrev wd:=7516221895
abbrev we:=6923930
abbrev wf:=569448
abbrev wg:=3670926
abbrev wh:=1493697640
abbrev wi:=1075376172
abbrev wj:=0x8a28a38e28e48e5965965965966a259269a5965
abbrev wk:=66537656189
abbrev wl:=57994905747
abbrev wm:=57797726261
abbrev wn:=56707203124
abbrev wo:=55848209716
abbrev wp:=54774414528
abbrev wq:=53700069523
abbrev wr:=49085337600
abbrev wt:=47983020800
abbrev wu:=47859499009
abbrev wv:=46892494891
abbrev ww:=39728449893
abbrev wx:=31146115101
abbrev wy:=30534533148
abbrev wz:=30064772892
abbrev xb:=28998219456
abbrev xc:=25082033600
abbrev xd:=20406153216
abbrev xe:=167977
abbrev xf:=16357785615
abbrev xg:=158118
abbrev xh:=14176800768
abbrev xi:=12586032
abbrev xj:=12516335
abbrev xk:=11983725
abbrev xl:=11814043648
abbrev xm:=11811205131
abbrev xn:=0x8630c555724b
abbrev xo:=0x82121b08368929c198
abbrev xp:=0x81a7988dd
abbrev xq:=0x7fffffffffffffffffffffffffffffffffff
abbrev xr:=0x35b38344905a148747
abbrev xt:=0x26119e1df
abbrev xu:=954207800
abbrev xv:=886046720
abbrev xw:=738200364
abbrev xx:=721596459
abbrev xy:=570564642
abbrev xz:=553650273
abbrev ya:=511182750
abbrev yc:=469763840
abbrev yd:=436315802
abbrev ye:=402654508
abbrev yf:=369188886
abbrev yg:=3408717
abbrev yh:=218103821
abbrev yi:=184595136
abbrev yj:=103023232
abbrev yk:=0x3ffff
abbrev yl:=0x6109b0156606144de
abbrev ym:=0x8a79e79e79e69269a28e79e28a28a2966
abbrev yn:=0x820820820820820820820820820820820
abbrev yo:=7516221888
abbrev yp:=1225838636
abbrev yq:=1075316068
abbrev yr:=1074345056
abbrev yu:=2884288
abbrev yv:=13312050
abbrev yw:=12779568
abbrev yx:=12250030
abbrev yy:=11980845
abbrev yz:=11714604
abbrev za:=11184810
abbrev zb:=0x9e79e69a68e39269a69a69a49668a5
abbrev zd:=0x820820820820820820820820820820
abbrev ze:=0x35b4c30551c93184804595c11532c7
abbrev zf:=0x18320f1d508c05250d7858117d784b
abbrev zg:=0x268a18e49249a8a28a268e3a25928
abbrev zi:=0x259659649249248e38e28a28a1860
abbrev zj:=0x219238e49269a69a69a68648a18a3
abbrev zk:=988524218
abbrev zm:=939527736
abbrev zn:=886259764
abbrev zo:=851968050
abbrev zp:=817889328
abbrev zq:=771940398
abbrev zr:=766955565
abbrev zu:=766774125
abbrev zv:=738380588
abbrev zw:=721423083
abbrev zx:=715653162
abbrev zy:=704815146
abbrev zz:=664535079
abbrev F2:=587345955
abbrev L0:=511182720
abbrev L3:=511180830
abbrev St:=369190294
abbrev aa0:=357826560
abbrev aa1:=251720640
abbrev aa2:=238551040
abbrev aa3:=234938382
abbrev aa4:=151056716
abbrev aa5:=100663939
abbrev aa6:=67662508095
abbrev aa7:=67612184510
abbrev aa8:=65431392000
abbrev aa9:=65028622864
abbrev ab0:=65028491792
abbrev ab1:=64439582737
abbrev ab2:=62291839634
abbrev ab3:=62159585337
abbrev ab4:=60129675793
abbrev ab5:=57811402752
abbrev ab6:=56451530769
abbrev ab7:=55629840435
abbrev ab8:=54526156850
abbrev ab9:=53700403250
abbrev ac0:=53687299250
abbrev ac1:=53687224467
abbrev ac2:=50466061295
abbrev ac3:=47255519233
abbrev ac4:=45771
abbrev ac5:=45108338730
abbrev ac6:=41886314535
abbrev ac7:=41886157248
abbrev ac8:=40802347430
abbrev ac9:=39728447525
abbrev ad0:=37590138880
abbrev ad1:=31632774976
abbrev ad2:=31625052189
abbrev ad3:=30541874944
abbrev ad4:=30138434048
abbrev ad5:=30131880464
abbrev ad6:=29451204288
abbrev ad7:=28998108864
abbrev ad8:=28991031003
abbrev ad9:=27957396115
abbrev ae0:=27950842515
abbrev ae1:=27923841683
abbrev ae2:=25088062912
abbrev ae3:=25087968704
abbrev ae4:=23997187456
abbrev ae5:=22900901205
abbrev ae6:=20406076608
abbrev ae7:=16361780160
abbrev ae8:=16361718735
abbrev ae9:=16357847055
abbrev af0:=16110060480
abbrev af1:=15034745475
abbrev af2:=14180156237
abbrev af3:=14176801600
abbrev af4:=12952011265
abbrev af5:=12887261185
abbrev af6:=11998593728
abbrev af7:=11814043659
abbrev af8:=0x9659659659649238e28a28a1860
abbrev af9:=0x8626dc556
abbrev ag0:=0x820820820820820820820820820
abbrev ag1:=0x7e065a4d4
abbrev ag2:=0x7867c78cb
abbrev ag3:=0x61c004496
abbrev ag4:=0x218e39249629659649648e4964
abbrev ag5:=0x20820820820820820820820820
abbrev ag6:=9850917
abbrev ag7:=9701733
abbrev ag8:=8652931
abbrev ag9:=3728256
abbrev ah0:=3461133
abbrev ah1:=2929344
abbrev ah2:=0x228a2
abbrev ah3:=83886405
abbrev ah4:=7518056455
abbrev ah5:=233016
abbrev ah6:=191406
abbrev ah7:=151589
abbrev ah8:=1494339596
abbrev ah9:=1493697608
abbrev ai0:=1493697600
abbrev ai1:=1493292364
abbrev ai2:=1493283912
abbrev ai3:=1360089124
abbrev ai4:=1226309952
abbrev ai5:=1225838604
abbrev ai6:=1224737100
abbrev ai7:=10918505
abbrev ai8:=1075376460
abbrev ai9:=1075314724
abbrev aj0:=1074909228
abbrev aj1:=1074843692
abbrev aj2:=1074790436
abbrev aj3:=1074377800
abbrev aj4:=1073845352
abbrev aj5:=1073820768
abbrev aj6:=1040445374
abbrev aj7:=10226151
abbrev aj8:=1022365440
abbrev aj9:=0xc555724b
abbrev ak0:=0x8497867c78cb
abbrev ak1:=0x7e065a34e4d4
abbrev ak2:=0x71810040c286
abbrev ak3:=0x70a60664774b
abbrev ak4:=0x238e38e1
abbrev ak5:=0x269e69e39638a28a39649a5
abbrev ak6:=0x248618649259659668a38e5
abbrev ak7:=0x219a69a69a68a29a1924926
abbrev ak8:=988282938
abbrev ak9:=872628276
abbrev al0:=851968000
abbrev al1:=771943296
abbrev al2:=732695275
abbrev al3:=715655850
abbrev al4:=687865897
abbrev al5:=604113409
abbrev al6:=603982337
abbrev al7:=596377635
abbrev al8:=469762076
abbrev al9:=443131520
abbrev am0:=443025050
abbrev am1:=436315776
abbrev am2:=402769196
abbrev am3:=402654476
abbrev am4:=374867328
abbrev am5:=269484068
abbrev am6:=255652815
abbrev am7:=187478027
abbrev am8:=152568128
abbrev am9:=151048556
abbrev an0:=150995308
abbrev an1:=135790604
abbrev an2:=117440519
abbrev an3:=0x9a29659628e28a28e3965
abbrev an4:=0x9249249249248e38e2861
abbrev an5:=0x8e38e69a59659658a28a2
abbrev an6:=0x21b08338f6891981d92dd
abbrev an7:=9177280
abbrev an8:=6923904
abbrev an9:=4981952
abbrev ao0:=3994560
abbrev ao1:=3461952
abbrev ao2:=1835463
abbrev ao3:=174762
abbrev ao4:=162279
abbrev ao5:=0x249659659659628a28a5
abbrev ao6:=0x20820820820820820820
lemma i6:a5.all (fun x=>(Nat.land x d0==x)&&(x != 0)&&(x != d0))=AC:=by decide +kernel
lemma j0:a5.Nodup:=by decide +kernel
abbrev oK:List (ℕ×ℕ):=[]
abbrev oL:List (ℕ×ℕ):=[]
abbrev nA:List (ℕ×ℕ):=[]
abbrev nB:List (ℕ×ℕ):=[]
abbrev nC:List (ℕ×ℕ):=[]
abbrev nD:=[(845,5),(ru,5)]
abbrev nE:List (ℕ×ℕ):=[]
abbrev nF:=[(xv,5),(zp,5)]
abbrev nG:List (ℕ×ℕ):=[]
abbrev nH:=[(rf,6)]
abbrev nI:=[(lf,7),(ni,5),(vl,5)]
abbrev nJ:=[(je,6),(ot,6),(xv,5),(zp,5),(tv,8),(tu,7),(ri,8),(nd,8),(xu,8)]
abbrev nK:=[(ua,6),(zx,6),(tn,5)]
abbrev nL:List (ℕ×ℕ):=[]
abbrev nM:=[(ri,6)]
abbrev nN:List (ℕ×ℕ):=[]
abbrev Vs:=[(jk,6),(po,7),(ab9,7),(tk,6),(xd,5),(ps,6),(yv,6),(ro,6)]
abbrev Vt:=[(rl,9),(nh,8),(vw,8),(ou,5),(jk,6),(oh,6),(yv,6),(yw,5)]
abbrev Vu:List (ℕ×ℕ):=[]
abbrev Vv:=[(kn,6),(ah0,4)]
abbrev Vw:=[(jk,6),(oz,4),(oh,6)]
abbrev Vx:=[(oz,4),(rx,5),(jk,6),(nh,7),(kx,8),(kp,8),(li,9)]
abbrev Vy:=[(sj,5),(ra,5)]
abbrev Vz:=[(ra,5),(sj,5),(ad7,7),(af6,7)]
abbrev Wa:=[(lc,5)]
abbrev Wb:=[(nr,7),(sj,5)]
abbrev Wc:=[(2275,5),(an7,5),(tm,5)]
abbrev Wd:=[(ro,8)]
abbrev We:=dg
abbrev Wf:=dg
abbrev Wg:=[(kv,8)]
abbrev Wh:List (ℕ×ℕ):=[]
abbrev Wi:=[(sg,5),(vs,5),(sh,5)]
abbrev Wj:=[(2275,5),(uq,5),(mx,5),(mu,5),(pt,5),(kv,7)]
abbrev Wk:=[(ua,6),(mz,10),(s5,9),(ra,5),(sj,5),(nd,8),(ji,9)]
abbrev Wl:=[(ui,5),(rx,5),(uq,5),(tm,5),(oh,7),(tk,7),(9175075,5),(2275,5)]
abbrev Wm:=[(kp,9)]
abbrev Wn:List (ℕ×ℕ):=[]
abbrev Wo:=[(sw,6),(la,7),(rn,7)]
abbrev Wp:=[(nh,7),(xd,5),(kx,8),(wp,8),(jk,6),(ps,6),(yv,6),(ou,5),(vw,8),(oz,4)]
abbrev Wq:=[(845,5),(vu,5)]
abbrev Wr:=[(vt,7),(ob,6),(mj,8),(ow,6),(ml,8)]
abbrev Ws:=df
abbrev Wt:=[(1820,5),(ks,7),(kk,7),(tw,5),(ng,5)]
abbrev Wu:=[(ae5,7),(ng,5),(s7,5),(nd,7),(al8,5),(1820,5)]
abbrev Wv:=[(mm,5),(ng,5)]
abbrev Ww:=da
abbrev Wx:=df
abbrev Wy:=dl
abbrev Wz:=[(ac4,6)]
abbrev Xa:=[(re,8),(tz,8)]
abbrev Xb:=[(ta,8),(am4,7),(jr,8),(nh,8)]
abbrev Xc:=[(iz,11),(lz,11),(we,9),(511303710,10),(ae2,11),(lw,11)]
abbrev Xd:=[(wk,13)]
abbrev Xe:=[(ng,5),(oc,5),(ni,5)]
abbrev Xf:=[(ky,9),(mu,5),(mt,5),(mi,9),(lv,9)]
abbrev Xg:=[(pm,11)]
abbrev Xh:=[(aa7,12)]
abbrev Xi:=[(kn,7),(ph,5),(af7,8),(xl,5),(lc,5),(vl,5),(py,5)]
abbrev Xj:=[(ak8,10)]
abbrev Xk:=[(ko,8),(2665,5),(xz,4),(uq,5),(sp,5),(pe,7),(nj,7),(2405,5),(ru,5)]
abbrev Xl:=[(1022365500,11)]
abbrev Xm:=[(ui,5),(2275,5)]
abbrev Xn:=[(oh,7),(2275,5),(ui,5),(an7,5),(tm,5),(md,8),(798912,5),(wc,5)]
abbrev Xo:=[(am0,10)]
abbrev Xp:=[(yh,5),(845,5),(2405,5),(al4,5),(pe,7),(nj,7)]
abbrev Xq:=[(rq,9),(kd,8),(nt,7),(nr,7),(ah3,5)]
abbrev Xr:=[(jq,7),(mx,5),(pr,5),(pk,7),(sd,5),(pt,5),(ad0,5)]
abbrev Xs:=[(md,6),(ag7,5),(ao2,5)]
abbrev Xt:=[(uz,7),(lr,7),(lf,7),(kd,9)]
abbrev Xu:=[(kd,9),(gp,10)]
abbrev Xv:=[(kd,9)]
abbrev Xw:=[(ry,8)]
abbrev Xx:=db
abbrev Xy:=db
abbrev Xz:=db
abbrev Ya:=[(kf,7),(yh,5),(845,5),(ma,7)]
abbrev Yb:=[(rq,9)]
abbrev Yc:=[(xz,4)]
abbrev Yd:=[(jv,6),(kn,6),(kl,6),(kf,6)]
abbrev Ye:=[(jv,6),(lr,6),(ua,6),(ry,6),(uz,7),(yg,5),(wg,5),(tx,8)]
abbrev Yf:=[(kd,9)]
abbrev Yg:=[(rq,9)]
abbrev Yh:=[(ld,8),(tx,8),(nt,7),(jv,6),(ry,6),(pc,5),(845,5),(wc,5),(yh,5)]
abbrev Yi:=[(ld,8),(tx,8),(lf,7),(jv,6),(ua,6),(ry,6),(715,5),(sp,5),(sj,5),(845,5),(nl,5),(vu,5),(tn,5),(3670030,5)]
abbrev Yj:=[(tx,8),(ld,8),(jv,6),(ry,6),(ua,6),(lf,6),(rr,6),(yg,5),(lr,6),(ao2,5),(wg,5),(uz,7)]
abbrev Yk:=[(km,7),(kr,6),(ph,5),(ag6,5),(sw,6)]
abbrev Yl:=[(mu,5),(mt,5),(s7,5),(np,9),(lv,8),(ng,5)]
abbrev Ym:=[(lk,11)]
abbrev Yn:=[(jq,7),(s9,5),(ny,5),(ox,5)]
abbrev Yo:=[(jk,7),(kv,7),(va,5),(ac0,8),(oh,7),(200753,5)]
abbrev Yp:=[(ji,10)]
abbrev Yq:=[(kf,6)]
abbrev Yr:=[(mj,7),(mh,7),(oe,6),(jk,6),(kr,6),(kk,6),(kv,6),(ah5,6),(vd,4),(2665,4)]
abbrev Ys:=[(xi,5),(mu,5),(tb,5),(so,5)]
abbrev Yt:=[(tb,5)]
abbrev Yu:=[(s7,5),(xu,8),(al0,5),(3250,5),(so,5),(ss,9),(im,9),(ji,9),(xi,5)]
abbrev Yv:=[(lv,9)]
abbrev Yw:=[(s5,9),(im,9),(lv,8),(xu,8),(ad7,7),(oy,6),(zo,6),(s7,5),(mt,5),(so,5)]
abbrev Yx:=de
abbrev Yy:=[(ry,8)]
abbrev Yz:=[(oe,7),(2665,5),(2275,5),(715,5),(37449,5)]
abbrev Za:=[(ti,9)]
abbrev Zb:=[(oe,7),(oa,7),(oh,6),(tk,6),(md,6),(2665,5)]
abbrev Zc:=dg
abbrev Zd:=[(im,10),(ii,10)]
abbrev Ze:=[(yw,5),(ob,6),(nf,6)]
abbrev Zf:=[(im,9),(so,5),(5768576,5),(xi,5),(24702092759,9),(3380,5),(22548579669,6),(56922213749,9)]
abbrev Zg:=[(ox,5),(s9,5),(ny,5),(20406075392,5),(lx,9),(nx,8),(24702091287,8)]
abbrev Zh:=[(ut,10)]
abbrev Zi:=[(nx,7),(tb,5),(mu,5),(so,5),(xi,5),(im,9)]
abbrev Zj:=[(so,5),(s5,9),(xu,8),(mt,5),(ya,10),(gg,10),(am4,7),(tb,5),(al0,5),(oc,5),(13110400,5),(vr,7),(vq,9),(np,9),(ly,9),(pm,10),(jp,12),(jj,11),(aj8,7)]
abbrev Zk:=[(kn,8)]
abbrev Zl:=[(aa2,5),(3670030,5)]
abbrev Zm:=[(kf,8)]
abbrev Zn:=[(kf,7),(kl,6),(je,6),(jv,7)]
abbrev Zo:=[(kf,7),(kn,7),(kl,6),(ph,5),(yh,5),(ox,5)]
abbrev Zp:=[(jv,6),(ph,5),(kn,7),(je,7)]
abbrev Zq:=[(kl,6),(kd,8),(lm,7),(ju,9),(pc,5),(ja,10),(nt,8)]
abbrev Zr:=[(tu,7),(lm,7),(lc,5),(ni,5),(kl,8),(je,8),(340788480,5),(aa0,5)]
abbrev Zs:=[(jw,11)]
abbrev Zt:=[(kx,10)]
abbrev Zu:=[(jq,7),(ki,7),(km,8),(xe,5),(pr,5),(rx,5),(mx,5),(44034330665,8)]
abbrev Zv:=[(ps,6),(ah7,5),(rx,5),(ki,7),(lx,9),(ah4,8)]
abbrev Zw:=[(10383399,7),(mb,9),(jw,10),(ki,7),(xe,5),(ac6,10)]
abbrev Zx:=[(pt,5),(kr,7),(ki,7),(jq,7),(jw,10),(ad0,5),(jt,9),(lx,9),(mx,5),(ah7,5),(ac9,5),(sd,5),(py,5),(lc,5),(jx,10)]
abbrev Zy:=[(md,8),(sc,8),(jq,7),(mx,5),(ro,6)]
abbrev Zz:=[(jx,11)]
abbrev aA:=[(kd,10)]
abbrev aB:=[(al2,11)]
abbrev aC:=[(kp,10)]
abbrev aD:=[(lm,6),(yu,5),(lr,7)]
abbrev aE:=[(lr,6),(vv,5),(nl,5),(ko,8),(uz,9),(ld,9),(wg,5)]
abbrev aG:=[(gp,11)]
abbrev aH:=[(am6,12)]
abbrev aI:=[(zu,11)]
abbrev aJ:List (ℕ×ℕ):=[]
abbrev aK:=[(ux,6)]
abbrev aL:=[(yu,5)]
abbrev aM:=[(lx,9)]
abbrev aO:=[(ii,10)]
abbrev aP:=[(39738149221,9)]
abbrev aQ:=dg
abbrev aR:=[(ac7,8),(2275,5),(mx,5),(uq,5),(tm,5)]
abbrev aS:=[(ai7,7),(ao1,4),(ag6,5),(oe,6),(yg,5),(yz,4)]
abbrev aT:=[(ux,6)]
abbrev aU:=[(vv,5),(ty,5)]
abbrev aV:=[(sf,8),(ty,5),(pd,5),(ao3,6),(oo,8),(zv,8)]
abbrev aW:=[(pd,5),(sf,8),(ui,5),(al1,8)]
abbrev aX:=[(nl,5),(ao3,6),(sf,8),(pd,5)]
abbrev aY:=[(ns,6)]
abbrev aZ:=[(vv,5),(nl,5),(ty,5),(xg,6),(ah6,8)]
abbrev bA:=[(sf,8),(nl,5),(ui,5),(771754926,8)]
abbrev bB:=[(aa1,7),(nl,5),(ru,5),(715,5),(vv,5)]
abbrev bC:=[(pd,5),(ru,5),(nj,6),(oe,6),(ty,5)]
abbrev bD:=[(lr,6),(uq,5),(gp,10),(pd,5),(gv,10),(sf,8),(nl,5),(jg,9),(sp,5),(yu,5),(715,5),(al3,7),(nj,6),(lm,6),(an7,5),(2275,5),(xk,8),(ig,10),(ld,8),(37449,5),(ru,5),(wc,5),(ty,5),(ao3,6),(za,8),(ao0,7),(aa1,7),(tr,9),(rz,9)]
abbrev bE:=[(kp,10)]
abbrev bF:=[(jn,12)]
abbrev bG:=[(kk,6)]
abbrev bH:List (ℕ×ℕ):=[]
abbrev bI:=[(28360312448,8),(kd,9),(ji,10),(vk,9),(lp,7),(mz,10),(pc,5),(an9,5),(ra,5),(19634061312,5),(3222011907,5),(wc,5),(so,5),(rr,7),(oy,7),(29444014107,8),(20406076627,8),(ad8,7),(28360312474,10)]
abbrev bJ:=[(208050,8),(jk,8),(kv,8),(oh,7)]
abbrev bK:=[(ko,8),(204472332,5),(mm,5),(14180156224,9),(ln,9)]
abbrev bM:=[(af2,11)]
abbrev bN:=[(jt,10)]
abbrev bO:=[(jt,10)]
abbrev bP:=[(kd,10)]
abbrev bQ:=[(tv,8),(ko,8),(kk,8)]
abbrev bS:=[(gg,11)]
abbrev bT:=df
abbrev bU:=da
abbrev bV:=[(oh,7),(ui,5),(xe,5)]
abbrev bW:=[(31138514781,9)]
abbrev bX:=[(kk,7),(ma,6),(kf,6),(mm,5),(1625,5),(845,5)]
abbrev bY:=db
abbrev bZ:=[(ln,9)]
abbrev cA:=[(lf,7),(jv,6),(ph,5),(py,5),(aa2,5),(ra,5),(ln,8),(vl,5),(tn,5),(pa,8)]
abbrev cB:=[(nr,7),(nl,5),(vu,5),(yu,5),(rr,7)]
abbrev cC:=[(ld,9)]
abbrev cD:=[(mm,5),(lp,7),(kl,7),(rt,8),(af0,8)]
abbrev cE:=[(nr,7),(lm,6),(af0,8),(lp,6),(sj,5),(mm,5),(ni,5),(aa2,5)]
abbrev cF:=[(kf,6),(wx,7),(ya,10),(mz,10),(gp,10),(ie,10),(ja,10),(mm,5),(vu,5),(ji,9),(gg,10),(lp,6),(kl,6),(ln,8),(jv,6),(sp,5),(1690,5),(1820,5),(715,5),(vl,5),(yc,5),(js,10)]
abbrev cG:=[(km,8),(la,8)]
abbrev cH:=de
abbrev cI:=de
abbrev cJ:=[(ti,9)]
abbrev cK:=[(11451072,6),(oa,7),(oe,6),(oh,6),(uk,6),(tk,6),(kp,8),(ah1,5)]
abbrev cL:=[(ns,6),(rf,6),(ac4,6),(rs,8),(oo,8),(uc,8)]
abbrev cM:=[(jg,10)]
abbrev cN:=dk
abbrev cO:=[(ml,8),(nm,7),(vt,7),(af3,7),(gg,10)]
abbrev cP:=dk
abbrev cQ:=[(ag6,5),(yz,4),(ah0,4)]
abbrev cR:=[(715,5),(nm,7),(nl,5)]
abbrev cS:=[(ma,7)]
abbrev cT:=[(wd,7),(tf,4),(jg,9),(yo,4),(ju,9),(pw,9),(ae9,9),(rv,7)]
abbrev cU:=[(ik,11)]
abbrev cV:=dk
abbrev cW:=[(oz,4),(vx,4),(vf,4),(s8,4)]
abbrev cX:=[(rs,8)]
abbrev cY:=[(mj,8)]
abbrev cZ:=[(km,7),(ow,5),(nf,5),(wx,7)]
abbrev dB:=[(rs,7),(oz,4),(vb,7),(rv,7),(yd,7),(mj,7),(s6,8),(xm,5),(108186,5)]
abbrev dC:=[(ae9,9),(ma,7)]
abbrev dD:=[(mm,5),(kf,6),(py,5),(jg,9)]
abbrev dE:=[(ma,6),(jg,9),(mm,5),(sd,5)]
abbrev dF:=[(jg,9)]
abbrev dG:=[(xh,4),(ns,5),(yi,4),(vx,4),(58254,4),(ma,6),(oo,7),(wd,7),(rv,7)]
abbrev dH:=[(16106128335,8)]
abbrev dI:=[(nj,6),(pe,6),(xw,5)]
abbrev dJ:=[(ju,8)]
abbrev dK:=[(rf,5),(ns,5),(ac4,5)]
abbrev dL:=[(te,5),(ma,6),(xf,7),(jg,8)]
abbrev dM:=[(25082033623,10),(ik,10),(ll,10),(ml,7),(mj,7),(wd,7),(St,7),(rs,7),(rv,7),(oo,7),(kf,6),(ma,6),(vb,7),(xc,7),(ac4,5),(ow,5),(ob,5),(xm,5),(yf,5),(108186,5),(ns,5),(58254,4),(yo,4),(vd,4),(oz,4),(tf,4),(s8,4),(vi,4),(xh,4),(yd,7),(s6,8),(rf,5),(vf,4),(am1,4),(aa3,4)]
abbrev dN:=[(ip,12),(kz,10),(tc,10),(oa,9),(od,8),(si,10)]
abbrev dP:=[(jv,8),(aa0,5),(oc,5),(je,7),(ad2,9),(rd,8)]
abbrev dQ:=[(ly,10),(jr,8),(la,8),(lm,7),(tu,7),(af3,7)]
abbrev dR:=[(ku,8)]
abbrev dS:=[(jq,7),(ku,7),(je,6),(ks,6),(ot,6),(sg,5),(vs,5),(mx,5),(pr,5),(ac9,5),(sh,5),(ox,5)]
abbrev dT:=[(gm,10),(jl,10)]
abbrev dU:=[(jl,10),(ab7,10)]
abbrev dV:=di
abbrev dW:=[(ot,7),(ny,5),(mt,5),(pr,5),(jq,7)]
abbrev dX:=[(sv,8),(jq,7),(ku,7),(je,7),(uw,7)]
abbrev dY:=di
abbrev dZ:=[(sv,8),(ot,7),(sh,5),(mx,5),(mt,5)]
abbrev eA:=[(kx,9),(jl,10)]
abbrev eB:=[(lw,11)]
abbrev eC:=[(ri,6)]
abbrev eD:=[(nq,6),(ki,6),(zn,7),(jr,8),(ml,8),(gm,10)]
abbrev eE:=dc
abbrev eF:=dp
abbrev eG:=[(lw,11)]
abbrev eH:=[(jk,6),(yw,5),(ak9,7),(jr,8),(uv,9),(ml,8)]
abbrev eI:=di
abbrev eJ:=dc
abbrev eK:=[(lx,9)]
abbrev eL:=[(jq,6),(ku,6),(ri,6),(ks,6),(ot,6),(je,6),(uw,7),(sv,7),(ab5,7),(nx,7)]
abbrev eM:=[(yv,6),(rl,9),(jl,9),(gm,9),(wm,9),(oy,6),(al7,6),(pk,6),(ps,6),(tk,6),(839065650,6),(zo,6),(ab8,7)]
abbrev eN:=[(ut,10)]
abbrev eO:=dd
abbrev eP:=[(jt,9),(kf,7),(nt,7),(kl,6),(lp,6),(pc,5)]
abbrev eQ:=[(jv,8)]
abbrev eR:=[(pk,6),(an2,5),(lc,5),(ni,5),(jv,7),(kl,7),(jt,8)]
abbrev eS:=[(ie,10),(zz,9)]
abbrev eT:=dn
abbrev eU:=[(se,9),(ie,10)]
abbrev eV:=[(ie,10),(kx,9)]
abbrev eW:=[(xy,5),(tf,4),(xm,5),(xx,7),(kr,6),(rv,7),(ps,6)]
abbrev eX:=[(jv,7),(yy,7),(nq,6),(yz,4)]
abbrev eY:=[(km,7),(nq,6),(ki,6),(la,8),(jw,9),(jv,7),(zr,9),(rm,10)]
abbrev eZ:=[(kh,11)]
abbrev fB:=dj
abbrev fC:=dp
abbrev fD:=dm
abbrev fE:=dd
abbrev fF:=[(oe,6),(uk,6),(oh,6),(tk,6),(md,6),(ry,6),(oa,7),(ai7,7)]
abbrev fG:=[(od,7),(ps,6),(ro,6),(tx,8),(ln,8),(jx,9),(pp,6),(lf,6),(uk,6),(ki,6)]
abbrev fH:=[(vk,9)]
abbrev fI:=dn
abbrev fJ:=[(ii,10),(js,10)]
abbrev fK:=de
abbrev fL:=[(js,10)]
abbrev fM:=[(xj,11)]
abbrev fN:=[(kx,9),(js,10)]
abbrev fP:=[(ig,10)]
abbrev fQ:=[(ao4,7),(ki,6),(ww,6),(ah6,7),(pw,8)]
abbrev fR:=[(ig,9),(xk,8),(yx,8),(uz,7),(ao4,7),(aj7,7),(10383399,7),(oe,6),(uk,6),(11451072,6),(yg,5),(wg,5),(ah1,5),(ag7,5),(ao2,5),(2665,4),(ao1,4),(ag9,4),(ah0,4)]
abbrev fS:=[(ah6,7),(vg,8),(jw,9),(ki,6),(ii,10),(js,10),(ac2,10),(xj,10),(ag9,4)]
abbrev Qf:=dj
abbrev Qg:=[(js,10)]
abbrev Qh:=[(kp,9)]
abbrev Qi:=dd
abbrev Qj:=[(ig,9),(jx,9),(ii,9),(js,9),(oe,6),(ma,6),(uk,6),(md,6),(sc,6),(wg,5),(ah1,5),(vg,8),(xk,8),(yx,8)]
abbrev Qk:=[(lq,9),(xe,5),(oe,7),(ah7,5),(nq,7),(nm,7)]
abbrev Ql:=[(rz,10)]
abbrev Qm:=dr
abbrev Qn:=[(lq,9),(tp,10)]
abbrev Qo:=dr
abbrev Qp:=[(zq,7),(nl,5),(xg,5),(zy,5),(aa3,4),(58254,4),(pd,5)]
abbrev Qq:=[(jg,9),(oe,6),(zq,7),(nm,7),(tp,9),(gv,9)]
abbrev Qr:=[(tp,10)]
abbrev Qs:=[(ns,5),(xw,5),(xg,5),(zy,5),(aa3,4)]
abbrev Qt:=[(xx,7),(oe,6),(pe,6),(jg,9),(nl,5),(vu,5),(gv,9)]
abbrev Qu:=[(rz,10)]
abbrev Qv:=dr
abbrev Qw:=[(ns,5),(yi,4),(vx,4),(gv,9),(tr,9),(xy,5),(ui,5),(uc,7),(rs,7),(tp,9)]
abbrev Qx:=[(F2,6),(zy,5),(nj,6),(ao4,7),(nq,6),(rf,5),(pe,6),(ac4,5),(xw,5),(ns,5),(jg,8),(xg,5),(oh,6),(oe,6),(zw,7),(xx,7),(gv,9)]
abbrev Qy:=[(rq,9),(jr,8),(js,10),(jg,9),(ad1,11),(gy,12),(gr,12),(gz,12),(lz,11),(1022607420,9),(aj6,11),(sn,7),(rp,8),(nm,7),(pw,8)]
abbrev Qz:=[(jt,9),(lc,5),(ks,7),(s9,5),(je,7),(pu,9),(jl,10)]
abbrev Ra:=dq
abbrev Rb:=[(wy,6),(s4,6),(wz,6)]
abbrev Rc:=[(ju,8),(ky,8),(s4,6),(wy,6),(wz,6),(s9,5)]
abbrev Rd:=da
abbrev Re:=[(ny,5),(ww,6),(pp,6),(mi,8),(lv,8),(gg,10)]
abbrev Rf:=[(lq,9),(np,9)]
abbrev Rg:=dl
abbrev Rh:=dl
abbrev Ri:=[(np,9)]
abbrev Rj:=[(nj,6),(ot,7),(kv,7),(np,8),(lq,8)]
abbrev Rk:=[(lq,9)]
abbrev Rl:=dq
abbrev Rm:=[(nd,8)]
abbrev Rn:=[(ky,8)]
abbrev Ro:=[(ks,6),(ma,6),(kf,6),(kk,6),(te,5)]
abbrev Rp:=[(ss,9),(gg,9),(ww,6),(nj,6),(te,5),(uu,9),(pp,6),(xw,5),(vr,6),(mi,7)]
abbrev Rq:=df
abbrev Rr:=[(ad2,9)]
abbrev Rs:=db
abbrev Rt:=[(ab3,9)]
abbrev Ru:=dq
abbrev Rv:=[(pe,6),(zm,6),(gg,9),(ks,6),(ss,9),(pp,6),(ah3,5),(tw,5),(uu,9)]
abbrev Rw:=[(gr,12),(rd,7),(gl,11),(rq,9),(jw,9),(je,7),(920128950,10),(js,10),(ly,10),(lc,5)]
abbrev Rx:=[(gv,10),(iz,11),(mb,9),(si,10)]
abbrev Ry:=dh
abbrev Rz:=[(jt,9),(jl,10)]
abbrev Sa:=dh
abbrev Sb:=[(jl,10),(ie,10)]
abbrev Sc:=[(vk,9)]
abbrev Sd:=[(jl,10)]
abbrev Se:=dm
abbrev Sf:=dm
abbrev Sg:=dd
abbrev Sh:=[(tx,8),(L3,8),(pk,6),(ks,6),(ln,8),(oy,6),(jl,9),(s5,9)]
abbrev Si:=[(kd,8),(gu,11),(gl,11),(zz,9),(rq,9),(lm,7),(ja,10),(tu,7),(vq,9),(gm,10),(lk,11)]
abbrev Sj:=[(od,7),(an8,5),(ah1,5),(nh,7),(vd,4),(vb,7),(xb,8),(ta,7),(tz,7),(al9,7)]
abbrev Sk:=[(ln,8),(ku,6),(pp,6),(rn,7),(jq,6)]
abbrev Sl:=[(ja,9),(ld,8),(vg,8),(od,7),(la,7),(re,7),(tz,7),(lr,6),(sc,6),(ns,5),(te,5),(vi,4),(vx,4),(yi,4),(yo,4),(tf,4),(ag9,4),(xh,4)]
abbrev Sm:=ds
abbrev Sn:=ds
abbrev So:=dc
abbrev Sp:=dc
abbrev Sq:=[(56908533813,9)]
abbrev Sr:=[(kz,10)]
abbrev Ss:=[(kh,11)]
abbrev Su:=[(la,8)]
abbrev Sv:=[(ln,8)]
abbrev Sw:=[(kz,9)]
abbrev Sx:=[(la,7),(nq,6),(ki,6),(kr,6),(km,7),(rm,9)]
abbrev Sy:=[(km,8)]
abbrev Sz:=[(rp,8),(nf,5),(ou,5),(ki,6),(yw,5)]
abbrev Ta:=[(kf,7),(km,8)]
abbrev Tb:=[(kz,9)]
abbrev Tc:=[(ir,9),(ow,5),(km,7),(jr,7),(rd,6),(nf,5),(7454748,4),(ml,7),(rp,8)]
abbrev Td:=[(sw,6),(wr,8),(rp,8),(wm,9),(nf,5),(ki,6),(nq,6),(jk,6),(kr,6),(jr,7),(ml,7),(pl,10),(kh,10),(lj,10),(zn,7)]
abbrev Te:=[(jw,10)]
abbrev Tf:=[(nh,7),(we,7),(mb,7),(oa,7),(mj,7),(6922266,5),(s6,8),(xb,8)]
abbrev Tg:=[(ou,5),(852172850,8),(nv,9),(gp,10),(ad6,10),(ae7,10),(rk,11),(46903767083,11),(zk,11),(ig,10),(iz,11),(jc,12),(ip,12),(jr,7),(vg,8),(am7,7),(oa,7),(vb,7),(yd,7),(sn,7),(wv,9),(nh,7),(wp,8),(lj,10),(re,7),(mb,7),(od,7),(tz,7),(rv,7),(kj,10)]
abbrev Th:=de
abbrev Ti:=[(mz,10)]
abbrev Tj:=[(kj,11)]
abbrev Tk:=[(jx,10),(ig,10)]
abbrev Tl:=[(kj,11)]
abbrev Tm:=ds
abbrev Tn:=dj
abbrev To:=[(im,10)]
abbrev Tp:=[(ig,10)]
abbrev Tq:=[(li,10)]
abbrev Tr:=[(ry,6),(uk,6),(s6,8),(xb,8),(ig,9),(nv,9),(rl,9),(wp,8),(tc,9),(kk,6),(ae6,6),(6817434,6),(jx,9),(6922266,5)]
abbrev Ts:=dp
abbrev Tt:=[(tb,5),(s7,5),(mu,5),(ou,5),(tc,10),(mh,8)]
abbrev Tu:=[(rk,11)]
abbrev Tv:=da
abbrev Tw:=da
abbrev Tx:List (ℕ×ℕ):=[]
abbrev Ty:=[(s4,6),(wt,6)]
abbrev Tz:=[(wy,6),(s4,6),(wz,6),(ky,8),(wn,8),(lv,8),(mh,8),(wt,6),(aa8,8)]
abbrev Ua:=[(24702092736,9)]
abbrev Ub:=[(ly,10)]
abbrev Uc:=[(ja,10)]
abbrev Ud:=[(ji,10)]
abbrev Ue:=[(ad3,8),(ae3,9),(ja,9),(s4,6),(ve,6),(ji,9)]
abbrev Uf:=[(ae4,9)]
abbrev Ug:=[(jt,9),(gx,12),(ju,8),(ja,9),(gg,10),(wn,8),(ad3,8),(pu,8),(pa,8),(ac5,8),(ac8,8),(gm,10),(lu,11),(jd,11),(wo,8),(lv,8),(mh,8),(rn,7),(rt,7),(kn,7)]
abbrev Uh:=[(kk,7),(kv,7),(jk,7),(ah5,7),(kr,7),(oe,7)]
abbrev Ui:=[(np,9),(mz,10),(gm,10),(lq,9),(kx,9),(nv,10)]
abbrev Uj:=[(ab7,10),(gu,11),(tq,10),(js,10),(ya,10),(L0,8),(ji,10),(gm,10),(rt,7),(aj8,7),(ja,9)]
abbrev Uk:=[(wm,9),(ir,9),(rl,9),(L3,8),(L0,8),(ik,10),(nv,9),(rr,6),(ld,8),(ss,9),(ae3,9),(s5,9),(ii,9),(tc,9),(js,9),(tq,9),(gg,9),(gu,11),(ya,10),(gl,11),(gx,12),(aj6,11),(gq,11),(gy,12),(gr,12),(gz,12)]
lemma d4:(((((((((((V (Z 0x1580c62dd0c524b) 2665 xz a5 a5)&&(V (Z 0x6a061e763) ku jq a5 a5))&&((V (Z 0x81a5027984807dd4c5057) pk ku a5 a5)&&(V (Z 0x5606c20d44de6400525df741153) zx pk a5 a5)))&&((V (Z 0xdb05901d605497) ua zx a5 a5)&&(V (Z 0x61b7834958407c1) lp ua a5 a5)))&&((V (Z 0x81f699513) kl lp a5 a5)&&(V (Z 0x8a171b595) je kl a5 a5)))&&(((((V (Z 0x61b303015759441153345457) F2 zx a5 a5)&&(V (Z 0x1981d92dd) oh F2 a5 a5))&&((V (Z ag2) ps oh a5 a5)&&(V (Z 0x89f10140d) jk ps a5 a5)))&&((V (Z 0x71060c751) ot jk a5 a5)&&(V (Z 0x1e204419e2630c5) 715 ny du dy)))&&((V (Z 0x100286) 1690 715 du du)&&(V (Z 0x6c368420a7412c7) pd 1690 du du))))&&(((((V (Z 0x61b4895085cb) sg pd dt du)&&(V (Z 0x718592) xv sg dz dt))&&((V (Z 0x5e115b7554a001a614) sh ni dy du)&&(V (Z 0x71810089269d085817) ng sh dw dy)))&&((V (Z 0x7e235c0448e045a142) va ng dy dw)&&(V (Z 0x1df4cd2e35d1) tm va dy dy)))&&((V (Z 0x5c11532c7) tm tm eb dy)&&(V (Z 0x64164760549700b) pc tm eb eb))))&&(((((V (Z 0x4d8040652) pc pc dt eb)&&(V (Z 0x1981d9) wc pc dt dt))&&((V (Z 0x1c02d2153) 2275 wc ea dt)&&(V (Z 0x4876065c12c0740) sh 2275 dt ea)))&&((V (Z 0x718100592) zp sh dz dt)&&(V (Z 0x38308f44014c) ah7 xe dt dy)))&&((V (Z 0x20e18c2d1) 2405 ah7 dt dt)&&(V (Z 0xc524b) 845 2405 dt dt))))&&((((((((V (Z 0x100286) 1820 845 dz dt)&&(V (Z 0x283109202) 1820 1820 du dz))&&((V (Z 0x6c368420a702) yc 1820 du du)&&(V (Z 0x71b1090ca088) al8 yc dz du)))&&((V (Z 0x29b203684) tw al8 ed dz)&&(V (Z 0x9c68420a) tw tw ec ed)))&&((V (Z 0x9c68420a01a602188) ah3 tw ed ec)&&(V (Z 0x25a0c26c8198) ru ah3 ea ed)))&&(((((ei.all (fun a=>dt.contains a))&&(ei.all (fun a=>ea.contains a)))&&((V (Z 0x21b083689298100706) tv ko es ei)&&(V (Z 0x26119e2e3) oe kr ec ec)))&&((V (Z 0x8f04954050c4c66c569164b) lf oe du ec)&&(V (Z 0x15b11545a3c24142d9241293) ah5 lf ec du)))&&((V (Z 0x8308f1096846d070a50555158b) rd ah5 dw ec)&&(V (Z ag3) jv rd dw dw))))&&(((((V (Z 0x61b183495202240) lm jv dw dw)&&(V (Z 0x51b489608) lm lm ed dw))&&((V (Z 0x718592286) tu lm ed ed)&&(es.all (fun a=>dz.contains a))))&&((V (Z vo) ob nf ef ef)&&(V (Z 0x6620443506a061e) rf ob eh ef)))&&((V (Z 0x81a5027984808595413cd0d3) km sn eg eh)&&(V (Z 0x12128340f89502018230e79429e24040c112) mj km ef eg))))&&(((((V (Z 0x6cf71060c) nd mj es ef)&&(V (Z 0x4cd8630c5551) vl va du dy))&&((V (Z 0x8a129b4031158a025a3c24148df2d9441153) mh pa dz du)&&(V (Z 0x6cf710751) lv mh dz dz)))&&((V (Z 0x5615a25e3) xu lv dz dz)&&(es.all (fun a=>ed.contains a))))&&((i3 wk 12 14 es)&&(V (Z 0x7e14c334f1c9584480) nh mj ef ef)))))&&((((((((V (Z 0x1432c9) 2275 715 dy du)&&(V (Z 0x404c64875cb) 9175075 2275 dy dy))&&((V (Z 0xc5557) tn 9175075 du dy)&&(V (Z 0x60365505225d1851d7) kd se ed du)))&&((V (Z ze) kp kd dx ed)&&(V (Z uo) vw kp dx dx)))&&((V (Z 0x4034c4c64875cb) tk oh a5 a5)&&(V (Z 0x10040c592) yv tk a5 a5)))&&(((((V (Z aj9) yg ag7 a5 a5)&&(V (Z 0x1435d5449388306) ag6 yg a5 a5))&&((V (Z 0x21404034c1d22d7) xg ag6 a5 a5)&&(V (Z 0x30240800130d10778581188b) ob xg a5 a5)))&&((V (Z 0x8600c23ce) ow ob a5 a5)&&(V (Z 0x82150338f584480) nf ow a5 a5)))&&((V (Z 0x7e034e4d4) xd nf a5 a5)&&(V (Z 0x718100592) ri ku a5 a5))))&&(((((V (Z 0x81d8978575957146d4785484602) rn uw a5 a5)&&(V (Z 0x2611e065a4d419e2e3) 732695232 rn a5 a5))&&((V (Z 0x6557495c7185603481) al3 732695232 a5 a5)&&(V (Z 0x71b4031158897594411538c73454577cb) ab8 al3 a5 a5)))&&((V (Z 0x7e24dc0443505995dd) ab9 ab8 a5 a5)&&(V (Z 0x5a249f00130d7935e3) po ab9 a5 a5)))&&((V (Z aj9) ry md a5 a5)&&(V (Z 0x100592286) 6817434 ry a5 a5))))&&(((((V (Z 0x1435d574970a647) zo 6817434 a5 a5)&&(V (Z ag3) al7 zo a5 a5))&&((V (Z 0x7987d98dd) ro al7 a5 a5)&&(V (Z 0x15c4445d601d305497) rx zp dy dz)))&&((V (Z 0x44014c5d2) rx rx dt dy)&&(V (Z 0x10028c5922d1) xi rx dz dt)))&&((V (Z 0x8968d7) mu xi dz dz)&&(V (Z 0x70a74b) mt mu dz dz)))))&&((((((((V (Z 0x41c45d) ou mt dz dz)&&(V (Z 0x11a15441845259d) yw sg dx dt))&&((ef.all (fun a=>dx.contains a))&&(ef.all (fun a=>dz.contains a))))&&((V (Z ag2) kx kp dx dx)&&(V (Z 0x81789579469170f385605403302) yz s8 a5 a5)))&&((V (Z 0x8578157944492053c5183383302) vi yz a5 a5)&&(V (Z 0x8a040e288) vd vi a5 a5)))&&(((((V (Z 0x7e134f1c9) oz vd a5 a5)&&(V (Z 0x8630c5557) kn jq a5 a5))&&((V (Z 0x5614a030e18851e) ao1 vi a5 a5)&&(V (Z 0x30f4950090880c6) ah0 ao1 a5 a5)))&&((V (Z 0x6614c334f0556a050261e480) sn km a5 a5)&&(V (Z 0x2026d82403cc5521c1) re sn a5 a5)))&&((V (Z 0xdb0cf25584901a60e19478811970d293887) nd re a5 a5)&&(V (Z 0x3db41c318) mj nd a5 a5))))&&(((((V (Z 0x85f3cd2475844c3480) nh mj a5 a5)&&(eo.all (fun a=>dt.contains a)))&&((eo.all (fun a=>dx.contains a))&&(V (Z 0x58471048060c85f5416cd0d38630c5651557) s5 rl a5 a5)))&&((V (Z 0x82369d085) ng mt dz dz)&&(V (Z 0x584502) oc ng dz dz)))&&((V (Z 0x2626dc5561e065a4d4) sj oc du dz)&&(V (Z 0x8497c7) ra sj du du))))&&(((((V (Z 0x8a171b595) ab5 rn a5 a5)&&(V (Z 0x29c7e01da4d419886325d557) ad7 ab5 a5 a5))&&((V (Z 0x584502) oc ng dw dw)&&(V (Z 0x8607da895794713592) xl oc dv dw)))&&((V (Z 0x81f513) lc xl dv dv)&&(V (Z 0x8e11435d5) jq kn dv dv)))&&((V (Z 0x6a050261e4806634c5057) nt jq ed dv)&&(V (Z 0x2026d82405521c1) nr nt ed ed)))))=AC:=by decide +kernel
abbrev q4l:=H (F (F d4))
abbrev q4p:=G d4
abbrev q4B:=N (H (I q4p))
abbrev q4L:=F d4
abbrev q4O:=F (H q4p)
abbrev q4Q:=H d4
abbrev q4R:=I d4
abbrev q5x:=N (F (I q4L))
abbrev q6k:=I q4p
abbrev q6t:=O q4l
abbrev q6u:=N q4l
abbrev q6v:=G q4L
abbrev q6J:=H q4Q
abbrev q6K:=F q4Q
abbrev q6L:=I q4Q
abbrev q6M:=G q4Q
abbrev q6N:=H q4L
abbrev q6O:=H q4R
abbrev q6P:=F q4R
abbrev q6Q:=I q4R
abbrev q6R:=G q4R
abbrev q6S:=F q4p
abbrev q6T:=G q4p
abbrev q7s:=I q4L
abbrev q7w:=N q4O
abbrev q7y:=O (F q6k)
abbrev q8a:=F q4L
abbrev q8b:=H q4p
abbrev q8e:=O q4O
lemma b7:(((((((((((V (Z 0x6956494c8) nr nr du ed)&&(V (Z 0x6135136d369255265238c3cc34c809788847) la re dw du))&&((V (Z 0x8a171b40f595) jr la dw dw)&&(V (Z 0x8606ce70a40a689606306584503480) nd jr du dw)))&&((V (Z xt) yu xl ea dv)&&(V (Z 0x5d52c9) an7 yu ea ea)))&&((em.all (fun a=>ea.contains a))&&(em.all (fun a=>eb.contains a))))&&(((((V (Z 0x4805c11532c7) md md ex em)&&(V (Z 0x7867c70c555784b) af7 md el ex))&&((V (Z 0x8e11435d5) ro af7 fg el)&&(V (Z 0x1c00524c62c11535c7) md md fd em)))&&((V (Z 0x718592100) ku ri en es)&&(V (Z 0x1a1827941582c08d211d285897) kv ku ew en)))&&((V (Z 0x7e2044) pt ny dy dy)&&(V (Z 0x18c2d1) uq rx dy dy))))&&(((((V (Z 0x18c0c5251557) sp rx du dy)&&(V (Z 0x1435d58c9786) mx sp dy du))&&((V (Z 0x8d58922c9286143100) mu sp dy du)&&(V (Z 0x40a4473064c5584480) 200753 an9 dy eb)))&&((V (Z 0x29018c0c5251) 1625 200753 du dy)&&(V (Z 0x70a689606584503480) aa0 1625 dw du)))&&((V (Z 0x9c69601a614158752) vs aa0 dt dw)&&(V (Z 0x1a60279481211d705897) ks ku dw dt))))&&(((((V (Z 0x41c8e045a142318) jk ks dy dw)&&(V (Z 0x29018c2d1) kv jk dy dy))&&((dy.all (fun a=>a==63||ew.contains a))&&([63,4032,fw,fq].all (fun r=>(63::[4032,fw,fq]).contains r))))&&((dy.all (fun a=>a==4032||ex.contains a))&&([4032,fw,fq].all (fun r=>(4032::[fw,fq]).contains r))))&&((dy.all (fun a=>a==fw||fd.contains a))&&([fw,fq].all (fun r=>(fw::[fq]).contains r)))))&&((((((((dy.all (fun a=>a==fq||fg.contains a))&&([fq].all (fun r=>(fq::[]).contains r)))&&((V (Z xn) mz im du dy)&&(V (Z 0x7e135b4c30551c941c5843184808df4595c11532c7) iz lk eb du)))&&((eh.all (fun a=>eb.contains a))&&(V (Z 0x1e204435019e2e3) oh jk dy dy)))&&((V (Z 0x1df2e3) ui va dy dy)&&(V (Z 0x4034c4c64875cb) tk oh dy dy)))&&(((((fc.all (fun a=>dy.contains a))&&(V (Z 0x5a15435845265d657) xy sg dx dt))&&((V (Z 0x89910140d8dd) ou xy dx dx)&&(V (Z xo) ae5 nd a5 a5)))&&((V (Z 0x58440a502388480306) jr ae5 a5 a5)&&(V (Z 0x8626dc3d0556) la jr a5 a5)))&&((V (Z 0x8a129b40f5957e01da34e4d41982dd) wp wr a5 a5)&&(dx.all (fun a=>a==gb||fc.contains a)))))&&((((([fv,ft,fx,gb].all (fun r=>(gb::[fv,ft,fx]).contains r))&&(dx.all (fun a=>a==ft||eh.contains a)))&&(([fv,ft,fx].all (fun r=>(ft::[fv,fx]).contains r))&&(dx.all (fun a=>a==fv||eo.contains a))))&&(([fv,fx].all (fun r=>(fv::[fx]).contains r))&&(dx.all (fun a=>a==fx||ef.contains a))))&&(([fx].all (fun r=>(fx::[]).contains r))&&(V (Z 0x418a) 845 1820 du du))))&&(((((V (Z 0x61c18a) vu yc du du)&&(V (Z 0x61b18330f009202) nm nm dt du))&&((V (Z ak2) vt nm dz dt)&&(V (Z 0x8600c23ce) ow ob ef ef)))&&((V (Z 0x70a606647) ta nh ef ef)&&(V (Z 0x81f69938d513) jr ta ef ef)))&&((V (Z vo) ml jr ef ef)&&(V (Z 0x718100286) tv ko er ei)))))&&((((((((V (Z 0x79c80401a) ks ks ec dw)&&(V (Z 0x29c86025a0c2198) kk ks ec ec))&&((fi.all (fun a=>dz.contains a))&&(fi.all (fun a=>ec.contains a))))&&((V (Z 0x8630c524b) s7 mu dz dz)&&(dz.all (fun a=>a==63||fi.contains a))))&&(([63,4032,fr,fq].all (fun r=>(63::[4032,fr,fq]).contains r))&&(V (Z 0x2981005921d9) so pc dz dt)))&&(((((V (Z 0x6966d3288247804841) mm so dw dz)&&(eu.all (fun a=>dw.contains a)))&&((V (Z 0xdb82209c68420a) ky ky ek eu)&&(dz.all (fun a=>a==fq||ek.contains a))))&&(([4032,fr,fq].all (fun r=>(fq::[4032,fr]).contains r))&&(dz.all (fun a=>a==fr||es.contains a))))&&(([4032,fr].all (fun r=>(fr::[4032]).contains r))&&(dz.all (fun a=>a==4032||er.contains a)))))&&((((([4032].all (fun r=>(4032::[]).contains r))&&(dz.all (fun a=>a==gi||ef.contains a)))&&(([gi].all (fun r=>(gi::[]).contains r))&&(V (Z 0x2611e204435019e) ac4 ow eh ef)))&&((V (Z 0x25504034c1d24c610140d293587) we oa ef eh)&&(V (Z 0x8626dc3d0556) la jr eg ef)))&&((V (Z ak1) od la eg eg)&&(V (Z xt) tz od eg eg))))&&(((((eg.all (fun a=>du.contains a))&&(V (Z 0x71b40f59510908871840c5920c6047) 511303710 si ef eg))&&((V (Z 0x61b1834952021c1) lr lf dt du)&&(V (Z 0x718592286) am4 lr dz dt)))&&((V (Z ak3) lw iz dx dx)&&(V (Z af9) ni oc dw dw)))&&((V (Z 0x82151b2036957e24dc1c46567e065a2824d4) ae4 pu ek eu)&&(V (Z 0x1160948df7591532c7) mi ae4 ek ek)))))&&((((((((V (Z 0x29c86025a0c26c82dd) lv mi ek ek)&&(ek.all (fun a=>dz.contains a)))&&((V (Z 0x849786) ph sp du du)&&(V (Z 0x8550407d2793) py tn du du)))&&((el.all (fun a=>dv.contains a))&&(el.all (fun a=>du.contains a))))&&((V (Z 0x2e11831d546030235415e0525df) kp jt ex el)&&(V (Z 0x6406cc7527060cd15310755158b) ak8 kp fl ex)))&&(((((V (Z 0x85a8d97983c84473064c5503480) kr lr dt dt)&&(V (Z 0x26119e2e3) oe kr dt dt))&&((V (Z 0x6cf60c751) pe oe dt dt)&&(V (Z 0x21b0836891982dd) nj pe dt dt)))&&((V (Z 0x25a0c21982dd) 2665 vs dt dt)&&(V (Z 0x4a20041905e32d1) uq ou ea dx)))&&((V (Z aj9) sp uq ea ea)&&(V (Z 0x718100592286) 1022365500 zu er ei))))&&(((((V (Z 0x353457) ui tm eb eb)&&(V (Z 0x35b4c31c9318480) 798912 ru ea ea))&&((V (Z 0x4c31830401c0240480) wc 715 ea du)&&(V (Z 0x48060c5416cd0d32470c565155724b) kd kp ej em)))&&((V (Z 0x71b2835951097181005922861c1) am0 kd fi ej)&&(V (Z 0x1852036036c2240740) al4 845 dt du)))&&((V (Z 0x69d085) yh al4 dt dt)&&(V (Z 0x19b20301a49d50554b) rq lq ed dt))))&&(((((V (Z xp) jq ku dt dt)&&(V (Z 0x78c8d1) mx rx dt dt))&&((V (Z xp) pr sg dt dt)&&(V (Z 0x61b495009088047) nt nr dt du)))&&((V (Z 0x81a7987d9) pk nt dt dt)&&(V (Z 0x61e65f6a3085) an2 pt dw dy)))&&((V (Z 0x81a7987d9) sd an2 dw dw)&&(V (Z 0x2078205f) sd sd dt dw)))))=AC:=by decide +kernel
abbrev qbv:=I b7
abbrev q4o:=F b7
abbrev q4q:=H b7
abbrev q4A:=H (G b7)
abbrev q4G:=G (H q4q)
abbrev q4N:=F qbv
abbrev q52:=I q4o
abbrev q53:=G q4q
abbrev q54:=H (H q4o)
abbrev q59:=G b7
abbrev q5k:=I qbv
abbrev q5n:=N (H q4N)
abbrev q5o:=N (I q4A)
abbrev q5u:=H qbv
abbrev q5y:=F q4o
abbrev q66:=O (F q5k)
abbrev q67:=G qbv
abbrev q6w:=O q4G
abbrev q6x:=N (G q53)
abbrev q6U:=F q4q
abbrev q6V:=I q4q
abbrev q6W:=H q4o
abbrev q6X:=G q4o
abbrev q6Y:=F q59
abbrev q6Z:=I q59
abbrev q70:=G q59
abbrev q7t:=N q54
abbrev q7u:=N (I q52)
abbrev q7x:=N (F q52)
abbrev q7z:=N (H q52)
abbrev q7A:=O (H q5y)
abbrev q7B:=N (G q4N)
abbrev q7C:=N (F q4N)
abbrev q7D:=N (F q5u)
abbrev q7E:=O (H q67)
abbrev q8c:=H q4q
abbrev q8d:=N q4G
abbrev q8t:=O (G q53)
abbrev q8u:=O (F q53)
abbrev q8v:=O (G q52)
abbrev q8x:=O (I q6W)
abbrev q8y:=N (G q5y)
abbrev q8z:=O (H q5k)
abbrev q8A:=N (I q4N)
abbrev q8B:=O (G q4N)
abbrev q8C:=N (I q5u)
abbrev q8E:=N (H q4A)
abbrev q8F:=O (I q4A)
lemma b6:(((((((((((V (Z 0x29c1162da1541dd057) 3250 xv dz dz)&&(V (Z 0x478a7c78cb) pt 3250 dt dz))&&((V (Z 0x7da4d47988dd) ad0 sg dt dt)&&(V (Z 0x8630c5557) jt lx dt dt)))&&((V (Z 0x8196d48474c37831836020407c0240540480) kd jt ee dt)&&(V (Z 0x61b4950090880c6) jv lm ed ed)))&&((V (Z 0x51b0836954d8040652) lf jv ee ed)&&(V (Z 0x2552140401d24c6) wg yg a5 a5)))&&(((((V (Z 0x1834950092021c1) ao2 wg a5 a5)&&(V (Z aj9) uz aj7 a5 a5))&&((V (Z 0x61b1834952021c1) lr lf ee ee)&&(V (Z uo) vw kp dy dy)))&&((V (Z 0x9005614a50d5c770569165774b) vq vw ed dy)&&(V (Z 0x79c00449681a7d98dd) lx vq dv ed)))&&((V (Z 0x6a061e65f763) zz lx ed dv)&&(V (Z 0x55a0c26d44d80406525dd) se zz ee ed))))&&(((((V (Z 0x60365505285d7857d7) vk se eb ee)&&(V (Z xt) kd vk eb eb))&&((fm.all (fun a=>eb.contains a))&&(V (Z 0x2405520c61c10c555724b) ry md fb ex)))&&((V (Z 0x61b183009202) ko ko ev ei)&&(V (Z 0x21b083689198) ko ko en ei)))&&((V (Z 0xdb85501a794188098812) ma lm dt dw)&&(V (Z 0x8196c88476877866065034c2480) kf lr dt dt))))&&(((((dt.all (fun a=>a==4032||ei.contains a))&&([4032,fr].all (fun r=>(4032::[fr]).contains r)))&&((dt.all (fun a=>a==fr||en.contains a))&&([fr].all (fun r=>(fr::[]).contains r))))&&((V (Z 0x5610db4a001a60218851e) rq ju dw dt)&&(fj.all (fun a=>dw.contains a))))&&((V (Z 0x38830644b) nq nj a5 a5)&&(V (Z xp) ki nq a5 a5))))&&((((((((V (Z 0x8600c23ce) kr ki a5 a5)&&(V (Z 0x6cf60c751) pp kr a5 a5))&&((V (Z 0x7516cf60c8cb849786) oe pp a5 a5)&&(V (Z 0x54904034c4c65cb) uk oe a5 a5)))&&((V (Z 0x6cf25510170d2937512d7) zm uk a5 a5)&&(V (Z 0x61c00418a) pe zm a5 a5)))&&((V (Z 0xdb54909868050611d70558b) rd pe a5 a5)&&(V (Z ag3) jv rd a5 a5)))&&(((((V (Z 0x51b20369549a1826144d81c0652) lr jv a5 a5)&&(V (Z 0x82369d085) kf pp a5 a5))&&((V (Z 0x79c8166528440c26c26024c2502040540680) L3 ln a5 a5)&&(V (Z ag3) tx L3 a5 a5)))&&((ec.all (fun a=>a==fs||fj.contains a))&&([fv,ft,fs,fu].all (fun r=>(fs::[fv,ft,fu]).contains r))))&&((ec.all (fun a=>a==fu||ev.contains a))&&([fv,ft,fu].all (fun r=>(fu::[fv,ft]).contains r)))))&&(((((ec.all (fun a=>a==fv||fb.contains a))&&([fv,ft].all (fun r=>(fv::[ft]).contains r)))&&((ec.all (fun a=>a==ft||fm.contains a))&&([ft].all (fun r=>(ft::[]).contains r))))&&((V (Z 0x61b1834950092021c1) gp gp ea ec)&&(V (Z 0x1e121b2832556607022144de218580252) L0 ln a5 a5)))&&((V (Z 0x61c49618a) ld L0 a5 a5)&&(V (Z 0x5490444ca508) 3670030 1820 du du))))&&(((((V (Z 0x6c368420a641) nl 1690 du du)&&(V (Z 0x886d85520c6047) lf lr a5 a5))&&((V (Z xt) rr lp a5 a5)&&(a5.all (fun a=>a==fu||du.contains a))))&&(([63,4032,fw,fr,fv,ft,fs,fu].all (fun r=>(fu::[63,4032,fw,fr,fv,ft,fs]).contains r))&&(a5.all (fun a=>a==fv||dt.contains a))))&&(([63,4032,fw,fr,fv,ft,fs].all (fun r=>(fv::[63,4032,fw,fr,ft,fs]).contains r))&&(a5.all (fun a=>a==fs||dw.contains a))))))&&(((((((([63,4032,fw,fr,ft,fs].all (fun r=>(fs::[63,4032,fw,fr,ft]).contains r))&&(a5.all (fun a=>a==ft||eb.contains a)))&&(([63,4032,fw,fr,ft].all (fun r=>(ft::[63,4032,fw,fr]).contains r))&&(a5.all (fun a=>a==63||ec.contains a))))&&(([63,4032,fw,fr].all (fun r=>(63::[4032,fw,fr]).contains r))&&(a5.all (fun a=>a==4032||ea.contains a))))&&(([4032,fw,fr].all (fun r=>(4032::[fw,fr]).contains r))&&(a5.all (fun a=>a==fw||ee.contains a))))&&((((([fw,fr].all (fun r=>(fw::[fr]).contains r))&&(a5.all (fun a=>a==fr||ed.contains a)))&&((V (Z 0x718100592286) ya gp a5 a5)&&(V (Z 0x2988805921d97c1) tb pc dz dt)))&&((V (Z 0x65a4d4) al0 xv dz dz)&&(V (Z 0x5894c62832c15c01c0) 13110400 715 dz du)))&&((V (Z 0x38830644b) nq nj dt dt)&&(V (Z 0x71810040c) ak9 nq dz dt))))&&(((((V (Z 0x29020e2d1) vr ak9 dz dz)&&(V (Z 0x6a071e10059265f763) vq lx dz dt))&&((V (Z 0x718100286) np lq dz dt)&&(V (Z vy) ly jw dz du)))&&((V (Z 0x58471048060c85f5416cd0d32478630c565155724b) lk iz ed dx)&&(V (Z 0x8a1595) ox lc dv dv)))&&((V (Z vo) s9 ox dv dv)&&(V (Z 0x7988d24c5101640880) ny pc dv dt))))&&(((((V (Z 0x5e248446030241415e) po nx dy dv)&&(V (Z 0x1e20443507d629e04034c1d22e32d7) ac0 po dy dy))&&((V (Z 0x2621c41906de64060c70685f8416cd2475634c549158b) ji li ee dy)&&(fl.all (fun a=>ee.contains a))))&&((V (Z ag1) oy je a5 a5)&&(V (Z 0x29c1981d9) ae6 oy a5 a5)))&&((V (Z 0x11601285f0d3247) kk ae6 a5 a5)&&(V (Z 0x2e121b28376070215e7181008df759881) mi xf a5 a5)))))&&((((((((V (Z 0x6215c0040ca66075a6026c81e32dd18524b) zw mi a5 a5)&&(V (Z 0x3db3034493181465594815c745d) ai7 zw a5 a5))&&((V (Z 0x85510040c8922868d7) mh ai7 a5 a5)&&(V (Z 0x3db41c45d) ah5 zm a5 a5)))&&((V (Z 0x8e11432c9) kv kk a5 a5)&&(V (Z 0x6cf71060c751) ss nv a5 a5)))&&((er.all (fun a=>dz.contains a))&&([4032,fw,fr,fq].all (fun r=>(fq::[4032,fw,fr]).contains r))))&&(((((dz.all (fun a=>a==fw||fl.contains a))&&(V (Z 0x7c48d678a1c02d2153) im im ee dy))&&((V (Z 0x431049618a) oa we eo ef)&&(V (Z 0x3db318) 37449 ru ea ea)))&&((V (Z 0xc524b) 715 2275 ea ea)&&(V (Z 0x1150493c24143481005924c6293) we uz a5 a5)))&&((V (Z 0x84900431049678a7c7) mb we a5 a5)&&(V (Z xt) oa mb a5 a5))))&&((((([63,4032,gi,fw].all (fun r=>(4032::[63,gi,fw]).contains r))&&(V (Z 0x401d24c62d7) md md ey em))&&((dt.all (fun a=>a==fw||ey.contains a))&&([63,gi,fw].all (fun r=>(fw::[63,gi]).contains r))))&&((dt.all (fun a=>a==63||fb.contains a))&&([63,gi].all (fun r=>(63::[gi]).contains r))))&&((dt.all (fun a=>a==gi||eo.contains a))&&(V (Z zf) js ig ec dt))))&&(((((V (Z 0x6614c30551c96a050261e48075f5c11532c7) tq js ee ec)&&(V (Z 0x81a7987d98dd) ii tq ee ee))&&((V (Z 0x4c31c9584502) 5768576 1820 dz dz)&&(V (Z 0x58429050220e48018c7e34c51d1057) 24702092759 uv er ef)))&&((V (Z 0x100286) 3380 2405 dz dt)&&(V (Z 0x29020e18c) 22548579669 ob er ef)))&&((V (Z 0x29020e18c2d1) 56922213749 uv er ef)&&(V (Z 0x5845024808df5c11532c7) jj jj ec ee)))))=AC:=by decide +kernel
abbrev qbt:=G (F b6)
abbrev qbu:=H (I b6)
abbrev q4k:=O (G (H (G b6)))
abbrev q4n:=N (F (G (H b6)))
abbrev q4H:=F (I b6)
abbrev q4I:=G b6
abbrev q4K:=H b6
abbrev q4T:=N (F qbt)
abbrev q4U:=F b6
abbrev q4Z:=N (I qbt)
abbrev q55:=N (G qbt)
abbrev q5g:=N (H qbu)
abbrev q5p:=N (H q4H)
abbrev q5q:=N (F qbu)
abbrev q5r:=G (I b6)
abbrev q5w:=I (I b6)
abbrev q5z:=I q4I
abbrev q5W:=G q4K
abbrev q5X:=I q4U
abbrev q68:=N (G qbu)
abbrev q6l:=F q4U
abbrev q6m:=F q4I
abbrev q6y:=N (I qbu)
abbrev q71:=H q4K
abbrev q72:=F q4K
abbrev q73:=I q4K
abbrev q74:=H q4U
abbrev q75:=G q4I
abbrev q7F:=N (F q5X)
abbrev q7G:=H q4I
abbrev q8G:=O (F q5W)
abbrev q8I:=H q5W
abbrev q8J:=N (G q6l)
abbrev q8K:=O (H q4H)
abbrev q8L:=O (I q5z)
abbrev q8M:=O (F q5z)
abbrev q8N:=O (H q6m)
lemma c8:(((((((((((V (Z 0x7e04d4) 20406075392 ox dv dv)&&(V (Z 0x8df4c55845025c1480) 24702091287 nx dv dv))&&((ek.all (fun a=>dv.contains a))&&(V (Z 0x5610db4a001a7940985a311d897) wx rn a5 a5)))&&((V (Z 0x8e11435d5) nx wx a5 a5)&&([63,4032,fw,fq].all (fun r=>(fq::[63,4032,fw]).contains r))))&&(([63,4032,fw].all (fun r=>(63::[4032,fw]).contains r))&&([4032,fw].all (fun r=>(4032::[fw]).contains r))))&&((((([fw].all (fun r=>(fw::[]).contains r))&&(V (Z 0x21b5036891984802d95c17474c5) 664537536 zw a5 a5))&&((V (Z 0x59a7142887185922865596d32475dd) aj8 664537536 a5 a5)&&([63,4032,fw,fr,fq].all (fun r=>(63::[4032,fw,fr,fq]).contains r))))&&(([4032,fw,fr,fq].all (fun r=>(4032::[fw,fr,fq]).contains r))&&([fw,fr,fq].all (fun r=>(fw::[fr,fq]).contains r))))&&(([fr,fq].all (fun r=>(fq::[fr]).contains r))&&(i3 ix 13 14 er))))&&(((((i3 pm 10 14 ek)&&(i3 am0 9 14 fi))&&((i3 ak8 9 14 fl)&&(i3 ix 13 14 dz)))&&((V (Z 0x81a79885d0c5557) kn ku ez en)&&(V (Z 0x6997596d85054c2540) aa2 vs du dt)))&&((fh.all (fun a=>du.contains a))&&(V (Z 0x51b083695499001613) jv lf fa fh))))&&(((((V (Z 0xdb85501a602794812) kf jv fb fa)&&(en.all (fun a=>dt.contains a)))&&((en.all (fun a=>ed.contains a))&&(V (Z 0x21783495) ph ph dt du)))&&((V (Z 0x50248085f5410d3) kn pk dt dt)&&(V (Z 0x8a3597) ox pr dt dt)))&&((V (Z 0x584502480) je ks dw dw)&&(V (Z 0x79c81649a) je je ee dw))))&&((((((((ey.all (fun a=>dt.contains a))&&(ey.all (fun a=>ee.contains a)))&&(([63,fw,fr,fq].all (fun r=>(fw::[63,fr,fq]).contains r))&&([63,fr,fq].all (fun r=>(fr::[63,fq]).contains r))))&&(([63,fq].all (fun r=>(63::[fq]).contains r))&&(dt.all (fun a=>a==fq||ez.contains a))))&&((V (Z vn) ja ir ed dt)&&(V (Z 0x50248065d4c5057) nt ku en en)))&&(((((i3 ae8 11 14 en)&&(V (Z 0x718592286) tu lm dw dw))&&((V (Z 0x48085f541823505) lc pt dw dy)&&(V (Z 0x5a17038954a0602794680) je kn fe ez)))&&((V (Z af9) kl je fe fe)&&(V (Z 0x51b58921c) 340788480 yc ee du)))&&((fe.all (fun a=>dw.contains a))&&(fe.all (fun a=>ee.contains a)))))&&(((((V (Z 0x5e115b8d54498e20dc5d63ca4a001a794308098386) jw ly ez fe)&&(V (Z 0x4034c7d24c67937c78d78cb) kx kp ey em))&&((V (Z 0x8d97d78526924c55036037826c2741540800) 44722028585 pa dt du)&&(V (Z 0x3db31845d) 44034330665 44722028585 dt dt)))&&((V (Z xp) ki nq dt dt)&&(V (Z 0x79b30f49500981a0887d9047) ah4 re dt du)))&&((V (Z 0x50248085f5413cd0d3) km ah4 dt dt)&&(V (Z 0xc23ce) xe ah7 dt dt))))&&(((((V (Z 0x84900431049678a7c7) mb we eo ef)&&(V (Z ak1) od la a5 a5))&&((V (Z 0x2161b30f4950de05f) am7 od a5 a5)&&(V (Z 0x31b343455640752153) xx am7 a5 a5)))&&((V (Z 0x21b08338f1981d92dd) ao4 xx a5 a5)&&(V (Z 0x50804034c4c64875cb) 10383399 ao4 a5 a5)))&&((V (Z 0x2178305f) py py dt du)&&(V (Z xp) ac9 vs dt dt)))))&&((((((((V (Z 0x5614a0794) lc lc dt dw)&&(V (Z ak0) jx ig dt dt))&&((V (Z 0x79b18349581a2027d91c1) sc lf ey fh)&&(V (Z 0x4603423143c815e0400520c68df8c11538475e354b) jx ii fb ey)))&&(([63,gi,fw,fq].all (fun r=>(63::[gi,fw,fq]).contains r))&&([gi,fw,fq].all (fun r=>(gi::[fw,fq]).contains r))))&&((i3 jn 11 14 eo)&&(V (Z 0x2032d56807526c6) pd sp ea du)))&&(((((V (Z 0x65d1cb) nl pd ea ea)&&(V (Z 0xdb098680206) vv ru ea ea))&&((V (Z 0xdb01a602188) ko ko et ei)&&(V (Z 0x4c334f0551c9480) oa oa eg eh)))&&((V (Z 0x18320f1d508c05250d) uz oa et eg)&&(V (Z 0x49a6141885596d3247) lm lr a5 a5)))&&((V (Z 0x4db6551c949a614188) ld ld et ei)&&(et.all (fun a=>ea.contains a)))))&&(((((V (Z 0x1160948df1532c7) ux ve dv dv)&&(V (Z 0x1e204434a2600c23c82e344b) ao3 ux ea dv))&&((V (Z 0x86074b44b70a40a6893c80c2) mh mi dv dv)&&(V (Z 0x5497e20443504ca5cb) ac5 mh dv dv)))&&((V (Z 0x2611df2e3) za ac5 ea dv)&&(V (Z 0x3c3382) ty vv ea ea)))&&((V (Z 0x34f6551c930e6141886926d3) aa1 ao0 ea ea)&&(fg.all (fun a=>dv.contains a)))))&&(((((fd.all (fun a=>ee.contains a))&&(V (Z 0x18320f2c908c14648150d5c77858118cb) 39738149221 ti ew ei))&&((V (Z 0x18320f1d52c948150d5c77858117d78cb) ac7 za dy ea)&&([63,4032,fw,fq].all (fun r=>(4032::[63,fw,fq]).contains r))))&&(([63,fw,fq].all (fun r=>(63::[fw,fq]).contains r))&&(V (Z 0x4603023543c815e0520c65df54784b) jx ii dv dy)))&&((V (Z 0x26119e1df2e3) ig jx ea dv)&&(V (Z 0x7e20441d634a2143882d744b) ac8 wo dv dv)))))&&((((((((V (Z 0x2600c23ce6c81df6472e374b) sf ac8 ea dv)&&(ej.all (fun a=>ea.contains a)))&&((V (Z 0x7592c73453c3382441) oo zv ej ej)&&(V (Z 0x35b383449681747205) al1 sf dy ea)))&&((ex.all (fun a=>ea.contains a))&&(ex.all (fun a=>dy.contains a))))&&((V (Z 0x3ce4491852033433022c01c0040) xg ac4 et eh)&&(V (Z 0x2026d82403cc1c1) ns rf eh eh)))&&(((((V (Z 0x15b08f04945a3482d9) ah6 oo et eh)&&(ea.all (fun a=>a==fs||et.contains a)))&&(([ft,fs,fu,gb].all (fun r=>(fs::[ft,fu,gb]).contains r))&&(V (Z 0xcf08e75914d2c7051) 771754926 al1 eb dy)))&&((ea.all (fun a=>a==ft||em.contains a))&&([ft,fu,gb].all (fun r=>(ft::[fu,gb]).contains r))))&&((ea.all (fun a=>a==gb||ex.contains a))&&([fu,gb].all (fun r=>(gb::[fu]).contains r)))))&&(((((ea.all (fun a=>a==fu||ej.contains a))&&([fu].all (fun r=>(fu::[]).contains r)))&&((V (Z 0x2e118320f1d546030235415e052763605691657) tr jw ea du)&&([fv,ft,fs,fu,gb].all (fun r=>(ft::[fv,fs,fu,gb]).contains r))))&&((ea.all (fun a=>a==fv||ei.contains a))&&([fv,fs,fu,gb].all (fun r=>(fv::[fs,fu,gb]).contains r))))&&(([fs,fu,gb].all (fun r=>(fs::[fu,gb]).contains r))&&(i3 jf 12 14 ei))))&&(((((i3 jw 10 14 ez)&&(i3 jx 10 14 fb))&&((i3 kx 9 14 ey)&&(i3 aa6 12 14 dt)))&&((V (Z ag1) oy je eb dw)&&(V (Z af9) lp oy eb eb)))&&((V (Z ag1) 19634061312 oc eb dw)&&(V (Z ag1) ra ni eb dw)))))=AC:=by decide +kernel
abbrev q4t:=H c8
abbrev q4u:=G c8
abbrev q4C:=F c8
abbrev q4D:=I c8
abbrev q4V:=N (H (H q4u))
abbrev q5c:=F q4t
abbrev q5l:=N (G (F q4D))
abbrev q5v:=G q4t
abbrev q5A:=F q4C
abbrev q5B:=I q4u
abbrev q5Y:=H q4C
abbrev q60:=F q4u
abbrev q6n:=I q4t
abbrev q6o:=I q4D
abbrev q6p:=G q4D
abbrev q6z:=O (G q5c)
abbrev q6A:=N (I q5c)
abbrev q6C:=O (G q5A)
abbrev q6E:=H q4u
abbrev q76:=H q4t
abbrev q77:=I q4C
abbrev q78:=G q4C
abbrev q79:=H q4D
abbrev q7a:=G q4u
abbrev q7I:=N (H q5v)
abbrev q7J:=O (F q5v)
abbrev q7K:=O (H q5Y)
abbrev q7L:=F q4D
abbrev q7M:=N (H q5B)
abbrev q8O:=O (G q6n)
abbrev q8P:=N (G q6o)
lemma c7:(((((((((((V (Z 0x60f78d8896497c77441437036c32c1841440) 29444014107 sf eb ea)&&(V (Z 0x6135136d36925526521822411c0) rr nt eb dt))&&((V (Z 0x79b7d588919c1d6652) ji ji eb ee)&&(V (Z 0x82268451020a6414cd8636c555124b) rt ac0 du dy)))&&((V (Z 0x8a085f6966557146d3288247) 28360312448 rt eb du)&&(V (Z 0x85f2475844c3541480) mz mz eb du)))&&((V (Z 0x7d5783481) 3222011907 tn eb ee)&&(V (Z 0x1981d9) wc pc eb eb)))&&(((((V (Z 0x547283481581100) so tn eb ee)&&(V (Z 0x8df50a8074c57851828815c1100580480) 20406076627 nx eb dv))&&((V (Z 0x8197144ca78a7c78875874875c48441436c28c1241540) 28360312474 ut eb dv)&&(V (Z 0x85f8df6cd40a70a4496497473066065841434c35415c1480) lw lk dy eb)))&&((i3 lw 11 14 ff)&&(ff.all (fun a=>dy.contains a))))&&((i3 lw 11 14 fc)&&(i3 kp 9 14 ex))))&&(((((i3 lw 11 14 fg)&&(fg.all (fun a=>dy.contains a)))&&((V (Z 0x11a2824141582c04520591c1353) 208050 nt ew en)&&(V (Z 0x41c1168e045a154318012) jk je ew fe)))&&((ew.all (fun a=>dy.contains a))&&(i3 li 10 14 ew)))&&((i3 lw 11 14 fd)&&(fd.all (fun a=>dy.contains a)))))&&(((((i3 lw 11 14 dy)&&(V (Z 0x9b20368901a182608) ko ko ep ei))&&((V (Z 0x51b08f68955a0ce508) 204472332 ty ed ea)&&(V (Z 0x82121b689) mm mm du dw)))&&((V (Z 0x20318f68060c6c680178d84750549154b) 14180156224 ti ep ei)&&(V (Z 0x79b81584901a0940c8012786019093807) ln ld ep ei)))&&((ep.all (fun a=>ed.contains a))&&(ep.all (fun a=>du.contains a)))))&&((((((((V (Z 0x8c0520c650d5477858117d784b) jt kp fh em)&&(V (Z 0x29c11686025a0d4198012) kk je ev fe))&&((V (Z 0x71b283109202718100286) tv ko ev ei)&&(V (Z 0x8a171b283109202) ky ky el ek)))&&((V (Z 0x1d92dd) ui xy dx dx)&&(fc.all (fun a=>dx.contains a))))&&((V (Z 0x84b34a4498093c88873067860c2142101) 31138514781 ti ej fc)&&(V (Z 0x7d56147946d3692812247206) sc lm a5 a5)))&&(((((V (Z 0x6a009471e11228675f1532c7) vr sc a5 a5)&&(V (Z 0x79c00418a81a85d0c524b) ma vr a5 a5))&&((V (Z 0x29018c8630c5251) kk jk du dy)&&(du.all (fun a=>a==fr||ep.contains a))))&&(([63,4032,fr,fq].all (fun r=>(fr::[63,4032,fq]).contains r))&&(du.all (fun a=>a==4032||ej.contains a))))&&(([63,4032,fq].all (fun r=>(4032::[63,fq]).contains r))&&(du.all (fun a=>a==fq||el.contains a)))))&&((((([63,fq].all (fun r=>(fq::[63]).contains r))&&(du.all (fun a=>a==63||ev.contains a)))&&(([63].all (fun r=>(63::[]).contains r))&&(V (Z 0x48060c5416cd2474c565124b) rr oh ej em)))&&((ej.all (fun a=>du.contains a))&&(V (Z 0x48060c7865416cd8474c56517cb) lp oh el em)))&&((V (Z 0x86355724b) af0 ac7 du dy)&&(V (Z 0x81f699513) kl lp el el))))&&(((((V (Z xn) js ii du dy)&&(du.all (fun a=>a==fw||fh.contains a)))&&((i3 iw 12 14 ep)&&(V (Z 0x2611e034e4d419e2e3) 11451072 sw a5 a5)))&&((V (Z 0x6235065609e38c69211f713) yf xd a5 a5)&&(V (Z 0x61c004310) rf yf a5 a5)))&&((V (Z 0x25a0c23ce29810040c1d9) 108186 rf a5 a5)&&(V (Z 0x4c334f1c9584541) an8 108186 a5 a5)))))&&((((((((V (Z 0x31049618a) ah1 an8 a5 a5)&&([fv,ft,fu,gb].all (fun r=>(gb::[fv,ft,fu]).contains r)))&&((dx.all (fun a=>a==fu||eg.contains a))&&([fv,ft].all (fun r=>(ft::[fv]).contains r))))&&(([fv].all (fun r=>(fv::[]).contains r))&&(V (Z uo) tc ig dx dx)))&&((V (Z 0x38c3cc6032036c21826411c1680240) uc oo eh eh)&&(V (Z 0x25a0c23ce6c81981d9) rs uc eh eh)))&&(((((V (Z vo) ml jr dw dw)&&(V (Z 0x60f68918e85978d807) af3 aa1 dw ea))&&((V (Z 0x19b60330f00901a18230e608) nm nm dw dt)&&(V (Z xo) gg gg dw du)))&&((V (Z 0x40e2886846c3702) vt vt dw dz)&&(fk.all (fun a=>dw.contains a))))&&((V (Z 0x89a7d979840e288) vx oz a5 a5)&&(V (Z 0x85a3ce6c87987867d97c7) tf vx a5 a5))))&&(((((V (Z 0x18320f1d53023540527858117d7) wd yy dx dw)&&(V (Z 0x82239020a) yo oz a5 a5))&&((V (Z 0x61b18330f0092021c1) jg jg dt du)&&(V (Z 0x82108338f6896c8606647) ae9 pw dt dt)))&&((V (Z 0x6a061e65f) uc wd dx dx)&&(V (Z ak2) St uc dx dx)))&&((V (Z 0x29c25a0c23ce6c81d9) yd St dx dx)&&(V (Z 0x61c00431018a) rs yd dx dx))))&&(((((V (Z 0x8497867c7) rv rs dx dx)&&(V (Z 0x8603ce70a6896c86476060c2) ip ip eg fk))&&((V (Z 0x8a171b40f) vf tf a5 a5)&&(V (Z 0x2626dc3d029e6d83cc1df) am1 vf a5 a5)))&&((V (Z 0x6dc2443d00ca2021c1) oo St dx dx)&&(V (Z 0x61c31018a) yi am1 a5 a5)))&&((V (Z 0x9b38f6890d838c086059047) aa3 yi a5 a5)&&(V (Z 0x1e24dc35021e51838c25f5593cd) ag9 vf a5 a5)))))&&((((((((V (Z 0x34f0551c90940d3) 58254 ag9 a5 a5)&&(V (Z 0x6dc2443d02021c1) ns yf a5 a5))&&((V (Z 0x1832551c93023d4348001193007) ac4 wg a5 a5)&&(V (Z 0x29c86025a3ce6c81981d9) vb xc dx dx)))&&((V (Z 0x8626dc3d0) xh s8 a5 a5)&&(V (Z vo) ml jr a5 a5)))&&((V (Z 0x12128340f8950621c43507d602018230e79429e24034c1d2) s6 rp a5 a5)&&(V (Z 0x79b85a7d93cc38c2031c1240) xm ns a5 a5)))&&((((([ft,fx].all (fun r=>(fx::[ft]).contains r))&&(V (Z 0x82121b08338f68929c1981d9) 25082033623 ll dx dx))&&((V (Z 0x21b08338f6891981d9) jg jg dw du)&&(V (Z 0x3ce6896c86476060c2) jg jg ed ea)))&&((V (Z 0x8578117cb3c87854c31833420401c0240540) 16106128335 za eb ea)&&(V (Z 0x21c2441906c260e81984178d) te yf a5 a5)))&&((V (Z 0x2e121b76015e0980c6) xw te a5 a5)&&(V (Z 0x60368918285d78580b) ju lq dv dy))))&&(((((a5.all (fun a=>a==fq||dv.contains a))&&([gi,fr,fq,fv,ft,fs,fu].all (fun r=>(fq::[gi,fr,fv,ft,fs,fu]).contains r)))&&(([gi,fr,fv,ft,fs,fu].all (fun r=>(ft::[gi,fr,fv,fs,fu]).contains r))&&(a5.all (fun a=>a==gi||dx.contains a))))&&(([gi,fr,fv,fs,fu].all (fun r=>(gi::[fr,fv,fs,fu]).contains r))&&([fr,fv,fs,fu].all (fun r=>(fr::[fv,fs,fu]).contains r))))&&(([fv,fs,fu].all (fun r=>(fs::[fv,fu]).contains r))&&([fv,fu].all (fun r=>(fu::[fv]).contains r)))))&&((((([fv,ft,fs,fu,fx].all (fun r=>(fu::[fv,ft,fs,fx]).contains r))&&([fv,ft,fs,fx].all (fun r=>(fv::[ft,fs,fx]).contains r)))&&((dx.all (fun a=>a==fs||fk.contains a))&&([ft,fs,fx].all (fun r=>(fs::[ft,fx]).contains r))))&&((eg.all (fun a=>dx.contains a))&&(i3 kd 9 14 ej)))&&((i3 jt 9 14 el)&&(i3 gg 10 14 ev)))))=AC:=by decide +kernel
abbrev q4r:=I (G c7)
abbrev q4s:=N (I (F (I c7)))
abbrev q4y:=F c7
abbrev q4E:=H c7
abbrev q4F:=I c7
abbrev q4W:=G c7
abbrev q5h:=F q4y
abbrev q5m:=H q4F
abbrev q5s:=O (H q4r)
abbrev q5D:=N (F q4r)
abbrev q61:=I q4E
abbrev q62:=I q4y
abbrev q64:=G q4W
abbrev q6b:=G q4E
abbrev q6c:=O (I q5m)
abbrev q6F:=N (F q5h)
abbrev q6G:=F q4W
abbrev q7b:=H q4E
abbrev q7c:=F q4E
abbrev q7d:=H q4y
abbrev q7e:=G q4y
abbrev q7f:=I q4F
abbrev q7g:=G q4F
abbrev q7h:=H q4W
abbrev q7O:=N (I q5h)
abbrev q7P:=O (F q5m)
abbrev q7Q:=F q4F
abbrev q7R:=N (H q61)
abbrev q7W:=O (I q64)
abbrev q8Q:=N (H q62)
abbrev q8R:=N (G q5h)
abbrev q8S:=O (G q6b)
abbrev q8T:=O (I q62)
abbrev q8V:=N (G q4r)
lemma d6:(((((((((((i3 iw 12 14 fh)&&(i3 iw 12 14 du))&&((V (Z 0x7516cf70d60c8cb849887786101) ab3 ti ff fc)&&(V (Z 0x82369d085) ad2 ab3 fa ff)))&&((V (Z 0x718100592) rd jv fa fa)&&(fa.all (fun a=>dw.contains a))))&&((i3 ir 10 14 fa)&&(V (Z zf) js ig dw dx)))&&(((((V (Z vy) ly jw dw dt)&&(V (Z vo) ks je a5 a5))&&((V (Z 0x79c8048d601a154752) gm gm ed dt)&&(V (Z os) jl gm ed ed)))&&((V (Z 0x5e251c48476060215e) gm gm ec dt)&&(V (Z os) jl gm ee ec)))&&((V (Z ak3) ab7 im ee ee)&&(V (Z ze) kp kd ec ee))))&&(((((V (Z ag2) kx kp ec ec)&&(ff.all (fun a=>ed.contains a)))&&((V (Z 0x8e114344940a306) jk kk ec ec)&&(V (Z 0x29018c2d1) kv jk ec ec)))&&((V (Z 0x8c478a71e74060674b) ot kv dy ec)&&(V (Z 0x8e28c476070215e8c0) mt s9 dy dv)))&&((V (Z 0x8e15d5) pr lc dv dv)&&(V (Z 0x71060c751) sv po dy dy))))&&(((((V (Z 0x1e14db65521e51869225f) nr lp em el)&&(V (Z 0x79b01548981a0940888d91535c7) jq nr fd em))&&((V (Z 0x61b0154890940887591535c7) ku nr fd em)&&(ew.all (fun a=>ec.contains a))))&&(([63,fw,fr,fq].all (fun r=>(63::[fw,fr,fq]).contains r))&&(dy.all (fun a=>a==fr||ff.contains a))))&&((V (Z 0x5e251c48476060215e) gm gm dv dy)&&(V (Z os) jl gm dv dv))))&&((((((((V (Z 0x5e215c8c47564a001a78261461e48075f8d95c1153) gm jl ee dv)&&(V (Z os) jl gm ec ee))&&((V (Z ak3) lw iz eb eb)&&(V (Z 0x79c8048d601a154752) gm gm dw ec)))&&((V (Z ag2) kx kp dy dy)&&(V (Z 0x6209c0166606144de) jl jl dz ec)))&&((V (Z 0x5845024808df7595c1153) gm jl dz dz)&&(V (Z 0x71810040c) 839065650 F2 a5 a5)))&&(((((V (Z 0x71060c751) sv po a5 a5)&&(V (Z os) jl gm a5 a5))&&((V (Z 0x82121b08368929c1982dd) uu ss a5 a5)&&(V (Z 0x40a38830644b) wm uu a5 a5)))&&(([63,gi,fw,fr,fq,fv,ft,fs,fx,gb].all (fun r=>(fv::[63,gi,fw,fr,fq,ft,fs,fx,gb]).contains r))&&(a5.all (fun a=>a==fx||dz.contains a))))&&(([63,gi,fw,fr,fq,ft,fs,fx,gb].all (fun r=>(fx::[63,gi,fw,fr,fq,ft,fs,gb]).contains r))&&([63,gi,fw,fr,fq,ft,fs,gb].all (fun r=>(gi::[63,fw,fr,fq,ft,fs,gb]).contains r)))))&&(((((a5.all (fun a=>a==gb||dy.contains a))&&([63,fw,fr,fq,ft,fs,gb].all (fun r=>(gb::[63,fw,fr,fq,ft,fs]).contains r)))&&(([63,fw,fr,fq,ft,fs].all (fun r=>(fs::[63,fw,fr,fq,ft]).contains r))&&([63,fw,fr,fq,ft].all (fun r=>(ft::[63,fw,fr,fq]).contains r))))&&(([fw,fr,fq].all (fun r=>(fq::[fw,fr]).contains r))&&(V (Z 0x8630c5557) jt lx dv dv)))&&((eu.all (fun a=>dv.contains a))&&(V (Z yl) ie ie ee dt))))&&(((((V (Z yl) ie ie ec du)&&(fj.all (fun a=>ec.contains a)))&&((V (Z af9) kl je dw dw)&&(V (Z 0x51b0838154d80407d27d979381d085857) jt se dw du)))&&((dw.all (fun a=>a==fr||fa.contains a))&&([63,fw,fr,fq].all (fun r=>(fr::[63,fw,fq]).contains r))))&&((dw.all (fun a=>a==63||fj.contains a))&&(dw.all (fun a=>a==fw||fe.contains a))))))&&((((((((dw.all (fun a=>a==fq||eu.contains a))&&(V (Z yl) ie ie ed dw))&&((V (Z 0x85a3ce74b8cb6c86477c76067860c2) tr wv dx dx)&&(V (Z 0x45a3023c81580c65d948150d5478dd78581184b) jw tr dw dx)))&&((V (Z 0x5610db5e215c7448d64a001a602794) rm ir dw dt)&&(V (Z ak0) jx ig dx dx)))&&((V (Z ak0) jx ig a5 a5)&&([63,gi,fw,fr,fq,fv,ft,fs,fu,gb].all (fun r=>(fv::[63,gi,fw,fr,fq,ft,fs,fu,gb]).contains r))))&&((((([63,gi,fw,fr,fq,ft,fs,fu,gb].all (fun r=>(fu::[63,gi,fw,fr,fq,ft,fs,gb]).contains r))&&([63,gi,fw,fr,fq,ft,fs,gb].all (fun r=>(ft::[63,gi,fw,fr,fq,fs,gb]).contains r)))&&(([63,gi,fw,fr,fq,fs,gb].all (fun r=>(gb::[63,gi,fw,fr,fq,fs]).contains r))&&([63,gi,fw,fr,fq,fs].all (fun r=>(gi::[63,fw,fr,fq,fs]).contains r))))&&(([63,fw,fr,fq,fs].all (fun r=>(fs::[63,fw,fr,fq]).contains r))&&(V (Z 0x71859240c100) 1022607420 zr dw dw)))&&((V (Z xn) js ii ee ee)&&(du.all (fun a=>a==gi||eg.contains a)))))&&(((((V (Z 0x7d781150d84b3c8547785183302481) xj pv ea du)&&(V (Z 0x25504034c1d24c62d7) ig ig eb dt))&&((V (Z 0x8338f6956d404034c652757) zq yy du dw)&&(V (Z 0x21b08338f25a1d92dd) ah6 zq dw du)))&&((V (Z 0x25521404034c1d24c62d7) yx xk a5 a5)&&(V (Z 0x18320f1d53023544817858117d784b) vg yx a5 a5)))&&((V (Z 0x2e118320f1d515e08c0525df50d811) ii jx dw dx)&&(V (Z 0x20e18c2d1) ww ki a5 a5))))&&(((((V (Z 0x18320f2551c930221434800130d1930077858118577cb) pw yx a5 a5)&&(V (Z 0x2e118320f1d515e08c0525df50d763605691657) tq jx a5 a5))&&((V (Z 0x81a7987d98dd) ii tq a5 a5)&&(V (Z xn) js ii a5 a5)))&&(([63,4032,gi,fw,fq,fv,ft,fs,fu,gb].all (fun r=>(fv::[63,4032,gi,fw,fq,ft,fs,fu,gb]).contains r))&&([63,4032,gi,fw,fq,ft,fs,fu,gb].all (fun r=>(gb::[63,4032,gi,fw,fq,ft,fs,fu]).contains r))))&&(([63,4032,gi,fw,fq,ft,fs,fu].all (fun r=>(fu::[63,4032,gi,fw,fq,ft,fs]).contains r))&&([63,4032,gi,fw,fq,ft,fs].all (fun r=>(gi::[63,4032,fw,fq,ft,fs]).contains r))))))&&(((((((([63,4032,fw,fq,ft,fs].all (fun r=>(fs::[63,4032,fw,fq,ft]).contains r))&&([63,4032,fw,fq,ft].all (fun r=>(ft::[63,4032,fw,fq]).contains r)))&&((V (Z an6) gq gq ed ea)&&(V (Z 0x7617036892e028215e718100286) np ju ec dt)))&&((V (Z 0x61c00418a) lq np ec ec)&&(V (Z 0x1e119b2d566261c75618a06001a1540c835e3184523c6) tp ly ec dw)))&&((V (Z 0x21b08338f6891d92dd) gv gv ed ea)&&(V (Z xr) gv gv eb ed)))&&(((((V (Z 0x25a0c23ce6c81981d92dd) tp tr dx dx)&&(V (Z 0xc23ce6c864774b) zy xg a5 a5))&&((V (Z xr) gv gv dx du)&&(ev.all (fun a=>ec.contains a))))&&((V (Z 0x21b08338f6891d92dd) gv gv dw du)&&([4032,gi,fr,ft,fs,fu].all (fun r=>(fu::[4032,gi,fr,ft,fs]).contains r))))&&(([4032,gi,fr,ft,fs].all (fun r=>(fs::[4032,gi,fr,ft]).contains r))&&([4032,gi,fr,ft].all (fun r=>(ft::[4032,gi,fr]).contains r)))))&&((((([4032,gi,fr].all (fun r=>(gi::[4032,fr]).contains r))&&([63,4032,gi,fr].all (fun r=>(63::[4032,gi,fr]).contains r)))&&((V (Z an6) gq gq dw du)&&(V (Z xr) gv gv dy ea)))&&(([63,4032,gi,fr,fv,ft,fs,fu,gb].all (fun r=>(gi::[63,4032,fr,fv,ft,fs,fu,gb]).contains r))&&([63,4032,fr,fv,ft,fs,fu,gb].all (fun r=>(gb::[63,4032,fr,fv,ft,fs,fu]).contains r))))&&(([63,4032,fr,fv,ft,fs,fu].all (fun r=>(fu::[63,4032,fr,fv,ft,fs]).contains r))&&([63,4032,fr,fv,ft,fs].all (fun r=>(fv::[63,4032,fr,ft,fs]).contains r)))))&&((((([63,4032,fr,ft,fs].all (fun r=>(fs::[63,4032,fr,ft]).contains r))&&([63,4032,fr,ft].all (fun r=>(ft::[63,4032,fr]).contains r)))&&(([63,4032,fr].all (fun r=>(63::[4032,fr]).contains r))&&(V (Z ak2) aj6 gq a5 a5)))&&((i3 jf 12 14 et)&&(i3 gu 11 14 eu)))&&((V (Z xo) gg gg fj ev)&&(i3 gg 10 14 fj)))))=AC:=by decide +kernel
abbrev q4w:=F d6
abbrev q4J:=H d6
abbrev q4M:=I d6
abbrev q4P:=G d6
abbrev q5d:=I q4w
abbrev q5E:=N (I (F q4w))
abbrev q6e:=G q4J
abbrev q6f:=O (H q5d)
abbrev q6g:=F q4M
abbrev q6q:=H q4J
abbrev q6H:=O (G q5d)
abbrev q6I:=I q4P
abbrev q7i:=F q4J
abbrev q7j:=I q4J
abbrev q7k:=H q4w
abbrev q7l:=G q4w
abbrev q7m:=H q4M
abbrev q7n:=I q4M
abbrev q7o:=G q4M
abbrev q7p:=H q4P
abbrev q7q:=F q4P
abbrev q7r:=G q4P
abbrev q7S:=O (I q6e)
abbrev q7T:=F q4w
abbrev q7V:=N (G q6g)
abbrev q93:=N (I q6q)
lemma e6:((((((((((i3 ly 10 14 fe)&&(ez.all (fun a=>dt.contains a)))&&(V (Z 0x6916cf70d80b849887142101) wy ao3 dv ea))&&((V (Z 0x8630c524b) wz ux dv dv)&&(V (Z 0x82269620a71485f6d3247) s4 ve dv dv)))&&((((dv.all (fun a=>a==fu||el.contains a))&&(([fv,fs,fu,fx].all (fun r=>(fu::[fv,fs,fx]).contains r))&&(dv.all (fun a=>a==fs||eu.contains a))))&&([fv,fs,fx].all (fun r=>(fs::[fv,fx]).contains r)))&&((dv.all (fun a=>a==fv||ez.contains a))&&(dv.all (fun a=>a==fx||ek.contains a)))))&&((((V (Z 0x6cf25584910170d2938877512d78cb) lv za dv ea)&&(V (Z 0x718100286) np lq dy dy))&&([fq,fv,fs,fu,fx].all (fun r=>(fx::[fq,fv,fs,fu]).contains r)))&&(([fq,fv,fs,fu].all (fun r=>(fq::[fv,fs,fu]).contains r))&&([63,fr,fq,fv,fs,fu,fx,gb].all (fun r=>(fv::[63,fr,fq,fs,fu,fx,gb]).contains r)))))&&(((([63,fr,fq,fs,fu,fx,gb].all (fun r=>(gb::[63,fr,fq,fs,fu,fx]).contains r))&&(([63,fr,fq,fs,fu,fx].all (fun r=>(fx::[63,fr,fq,fs,fu]).contains r))&&([63,fr,fq,fs,fu].all (fun r=>(fs::[63,fr,fq,fu]).contains r))))&&([63,fr,fq,fu].all (fun r=>(fu::[63,fr,fq]).contains r)))&&(([63,fr,fq].all (fun r=>(63::[fr,fq]).contains r))&&(ed.all (fun a=>a==fv||en.contains a)))))&&((((((([fq,fv,fs,fu,fx,gb].all (fun r=>(fv::[fq,fs,fu,fx,gb]).contains r))&&(ed.all (fun a=>a==gb||ff.contains a)))&&([fq,fs,fu,fx,gb].all (fun r=>(gb::[fq,fs,fu,fx]).contains r)))&&((ed.all (fun a=>a==fu||ep.contains a))&&([fq,fs,fu,fx].all (fun r=>(fu::[fq,fs,fx]).contains r))))&&((((ed.all (fun a=>a==fs||fa.contains a))&&(([fq,fs,fx].all (fun r=>(fs::[fq,fx]).contains r))&&(ed.all (fun a=>a==fx||es.contains a))))&&([fq,fx].all (fun r=>(fx::[fq]).contains r)))&&(([fr,fq].all (fun r=>(fr::[fq]).contains r))&&(V (Z 0x2e128320f1d515e10008c0525df58150d763705691657) 920128950 jx dw dx))))&&((((i3 lk 11 14 (B 3951))&&(((B 3951).all (fun a=>eb.contains a))&&(V (Z 0x8497867c7) mb oa eg eg)))&&(V (Z 0x85f3cd4c3541480) mb mb eh eg))&&((V (Z 0x6556146d36923cd38c247206) si si eh eg)&&(i3 kp 9 14 em))))&&((((i3 lk 11 14 fo)&&((fo.all (fun a=>eb.contains a))&&(V (Z 0x5406cc2520c624160d0d35470c565155724b) kd kp fm ex)))&&(i3 kd 9 14 fm))&&((V (Z 0x58471048060c85f5416cd2478634c565124b) ji li fp ew)&&(i3 ji 10 14 fp)))))&&(((((((i3 lk 11 14 eb)&&([63,fw,fr,fq,fv,ft,fs,fu,fx].all (fun r=>(fv::[63,fw,fr,fq,ft,fs,fu,fx]).contains r)))&&([63,fw,fr,fq,ft,fs,fu,fx].all (fun r=>(fu::[63,fw,fr,fq,ft,fs,fx]).contains r)))&&(([63,fw,fr,fq,ft,fs,fx].all (fun r=>(fs::[63,fw,fr,fq,ft,fx]).contains r))&&([63,fw,fr,fq,ft,fx].all (fun r=>(fx::[63,fw,fr,fq,ft]).contains r))))&&((((V (Z 0x70a64774b) 852172850 vw dx dx)&&((V (Z 0x2626dc3d05561e065a34e4d429e6d83cc552) al9 jr a5 a5)&&(V (Z 0x61c31049618a) tz al9 a5 a5)))&&(V (Z 0x7e14c334f1c9584480541) xb s6 a5 a5))&&((V (Z ak1) ta jr a5 a5)&&(V (Z 0x5610db4a001a6027945a311d705897) ir rm a5 a5))))&&((((V (Z vn) ja ir a5 a5)&&((V (Z 0x84961c00431049678a7c78cb) 46903767083 zk dx dx)&&(V (Z 0x3ce40d8cb8098877860c2101) 56908533813 ti fc fc)))&&(V (Z 0x10040c592) 7454748 ah0 a5 a5))&&(([fv,fs,fu,fx,gb].all (fun r=>(fv::[fs,fu,fx,gb]).contains r))&&([fs,fu,fx,gb].all (fun r=>(fu::[fs,fx,gb]).contains r)))))&&(((([fs,fx,gb].all (fun r=>(gb::[fs,fx]).contains r))&&(([fs,fx].all (fun r=>(fs::[fx]).contains r))&&(V (Z 0x40f5951090ca047) 6922266 an8 a5 a5)))&&(i3 jf 12 14 ea))&&((V (Z 0x7e14c334f0551c9584480) kj kj eb du)&&(V (Z uo) tc ig a5 a5)))))&&((((((([63,4032,gi,fw,fq,fv,ft,fu,fx,gb].all (fun r=>(63::[4032,gi,fw,fq,fv,ft,fu,fx,gb]).contains r))&&([4032,gi,fw,fq,fv,ft,fu,fx,gb].all (fun r=>(gb::[4032,gi,fw,fq,fv,ft,fu,fx]).contains r)))&&([4032,gi,fw,fq,fv,ft,fu,fx].all (fun r=>(4032::[gi,fw,fq,fv,ft,fu,fx]).contains r)))&&(([gi,fw,fq,fv,ft,fu,fx].all (fun r=>(fw::[gi,fq,fv,ft,fu,fx]).contains r))&&([gi,fq,fv,ft,fu,fx].all (fun r=>(fq::[gi,fv,ft,fu,fx]).contains r))))&&(((([gi,fv,ft,fu,fx].all (fun r=>(gi::[fv,ft,fu,fx]).contains r))&&((V (Z uo) tc ig dz dt)&&([fv,ft,fu,fx].all (fun r=>(fx::[fv,ft,fu]).contains r))))&&(V (Z 0x82108338f68970a74b) wn mh dv dv))&&((V (Z 0x8626dc5440d050250e7e365d4c5051) pa wn dv dv)&&(V (Z 0x82151b08369589f599101713) pu pa dv dv))))&&((((V (Z 0x8a171b283595244202) ad3 pu dv dv)&&(([fs,fu].all (fun r=>(fu::[fs]).contains r))&&([fs].all (fun r=>(fs::[]).contains r))))&&(V (Z 0x7cb34a8093c84478873067864c5503581480) 24702092736 ti ez ei))&&((V (Z 0x5845024807e365d4c51cb) ae3 uu a5 a5)&&(V (Z 0x79b7d588919c1d6652) ji ji dv du))))&&((((dv.all (fun a=>a==ft||fo.contains a))&&(([fv,ft,fs,fu,fx].all (fun r=>(ft::[fv,fs,fu,fx]).contains r))&&([fv,fs,fx].all (fun r=>(fx::[fv,fs]).contains r))))&&([fv,fs].all (fun r=>(fs::[fv]).contains r)))&&((V (Z 0x1e26444d07d621e68050c8122636c5551857) rt po a5 a5)&&(V (Z 0x8df85f2c72475844c31435c1541480) mz im ec ee)))))=AC:=by decide +kernel
abbrev q4Y:=H e6
abbrev q5a:=F e6
abbrev q5e:=I e6
abbrev q5f:=G e6
abbrev q5F:=F q4Y
abbrev q7X:=G q5a
abbrev q8k:=F q5a
abbrev q8l:=G q4Y
abbrev q8m:=F q5e
abbrev q8n:=I q5e
abbrev q8o:=G q5e
abbrev q8p:=F q5f
abbrev q8q:=I q5f
abbrev q8r:=G q5f
abbrev q8s:=I q5a
abbrev q8X:=H q4Y
abbrev q8Y:=N (F q5F)
abbrev q8Z:=I q4Y
abbrev q90:=H q5a
abbrev q91:=H q5e
abbrev q92:=H q5f
lemma k6:((((((((d8 xz 536872961 16777312 511 0 0 3 oK)&&(d8 jq 38663356417 aj2 mn 0 0 5 oL))&&((d8 ny 51539607569 1073741856 255 0 0 4 nA)&&(d8 ni 12954107904 135266304 255 0 0 4 nB)))&&((d8 xe 131073 36904 255 0 0 4 nC)&&(d8 ko 67109377 150995276 yk 2080 2210 7 nD)))&&((d8 kr 42949804033 1073778728 mn 0 0 6 nE)&&(d8 ri 616562704 am5 mn 2080 2210 7 nF)))&&(((((d8 nf 21479292928 1074876416 mn 0 0 5 nG)&&(d8 sn 100925443 18378756 ia 32 33 7 nH))&&((d8 pa 15135145986 an1 ia ke 0x228a0 7 nI)&&(d8 wk 65043434001 1494222188 gf it 0x249249649e79a6 12 nJ)))&&((d8 se 581173251 151519272 ia ke 0x22861 7 nK)&&(d8 ag7 8652801 1048932 mn 0 0 4 nL)))&&((d8 uw 56451137552 am5 rc 32 32 6 nM)&&(d8 md ag8 524384 yk 0 0 5 nN))))&&(((((d8 rl 53700067347 1074343968 ic ij 0x8a28a38a1862 8 Vs)&&(d8 s8 21541945344 1359040512 yk 0 0 3 Vu))&&((d8 km af5 1074843660 ia 2080 2208 6 Vv)&&(d8 af6 10773332608 1225261120 ia 2080 2145 6 Vy)))&&((d8 ji vc ai0 gc jb 0x8618e3 8 Vz)&&(d8 kn af5 1074790412 mn 32 33 6 Wa)))&&((d8 re 102761088 135848192 ia 2080 2208 7 Wb)&&(d8 md ag8 524384 yk ke ah2 7 Wc))))&&(((((d8 an9 4456576 525376 511 0 0 4 Wh)&&(d8 ku 612630529 17825828 mn ke 0x21861 6 Wi))&&((d8 lk ad9 ah9 gj iv 0x218a5961824 10 Wk)&&(d8 kp 8784003 536672 ia ij 0x8e38618e38e3 8 Wl)))&&((d8 sw 47255519232 1074843648 ia 0 0 5 Wn)&&(d8 wr 47859499008 1225838592 gc ke 0x20821 7 Wo)))&&((d8 nm 67109377 151048524 0x7ffffff 2080 2145 6 Wq)&&(d8 ky ad5 am3 kc 2080 2275 8 Wv))))=AC:=by decide +kernel
abbrev q7Y:=H k6
abbrev q7Z:=F k6
abbrev q80:=I k6
abbrev q81:=G k6
lemma k7:((((((((d8 oa 2359939 569416 kc 32 34 8 Wz)&&(d8 si yj 152629568 ic 2080 2145 9 Xa))&&((d8 ae2 23727440000 1360622912 gj jb 0x8a28e2 10 Xb)&&(d8 pu 30138171408 403701772 ia ke 0x238e3 8 Xe)))&&((d8 pm ab0 ye gc ib 0x21865961 10 Xf)&&(d8 aa7 67209530002 ye jm 32 32 11 Xg)))&&((d8 jt 15034744835 1075314700 ia iv 0x24924921922 9 Xi)&&(d8 zu 614730241 152043884 gk it 0x259638e5966962 10 Xk)))&&(((((d8 oh 133251 12384 mn 2080 2145 6 Xm)&&(d8 kp 8784003 536672 ia ij 0x924864924922 9 Xn))&&((d8 lq al6 an0 ia gn 0x8618e38e3 8 Xp)&&(d8 lx 40810840067 ai9 ia iv 0x238e38638e1 8 Xr)))&&((d8 aj7 ag8 1573220 kc ke 0x21860 6 Xs)&&(d8 nj 603981825 16777572 mn 32 33 5 Yc)))&&((d8 ln vj 1225785356 kc jb 0x861861 7 Yd)&&(d8 jw ac3 aj1 gk ib 0x228e38a1 8 Yk))))&&(((((d8 pm ab0 ye gc gn 0x921824924 9 Yl)&&(d8 nx 55847419921 aj2 rc jb 0x8a28a0 7 Yn))&&((d8 xf 15133048835 1224736780 ia 32 32 6 Yq)&&(d8 nv ab4 aj4 gk iq 0x9248a28a28a2861 8 Yr)))&&((d8 ji vc ai0 gc 32 35 8 Yt)&&(d8 ti 133763 45160 kc ib ak4 8 Yz)))&&((d8 uv 55847550993 1074876452 gc ke 0x228a3 8 Ze)&&(d8 ut 57994903571 ai9 0x3ffffffffffff iv 0x21860924924 9 Zg))))&&(((((d8 lf 102760450 an1 mn 2080 2210 7 Zl)&&(d8 ae8 15135408771 1226309964 fz iv 0x238668a48e5 11 Zq))&&((d8 ly ad4 1494222144 gk ij 0x9658a29658e3 10 Zr)&&(d8 jw ac3 aj1 gk ij 0x8649249218a2 9 Zu)))&&((d8 ac6 40810971139 1075343396 gk gn 0x8608a4923 9 Zv)&&(d8 al2 581175939 151519336 ic 32 32 10 aA)))&&((d8 ld yj am8 kc ke 0x218e2 8 aD)&&(d8 am6 mg 152629580 gj 32 32 11 aG))))=AC:=by decide +kernel
abbrev q82:=H k7
abbrev q83:=F k7
abbrev q84:=I k7
abbrev q85:=G k7
lemma k8:((((((((d8 ve 23626514560 1574144 mn 0 0 5 aJ)&&(d8 mi 56438556688 268436772 ia 32 33 7 aK))&&((d8 ao0 2359936 1634624 rc 32 33 6 aL)&&(d8 xk 10881537 1102188 gc gn 0x8e28628e0 7 aS)))&&((d8 wo 55847159824 1049892 ia 32 33 7 aT)&&(d8 zv 604113408 134267180 ia 2080 2210 7 aU)))&&((d8 oo 100663938 134275340 ia 32 33 7 aY)&&(d8 rz al5 am9 ic ib 0x238a28e3 8 bC)))&&(((((d8 aa6 66587066387 1075441708 xq 32 32 12 bF)&&(d8 ad8 27917288083 1073742920 rc 32 32 6 bG))&&((d8 tn 2359299 524296 255 0 0 4 bH)&&(d8 lk ad9 ah9 gj kq zj 11 bI)))&&((d8 af2 12954370561 1225785676 0xffffffffffffff ib 0x21865962 10 bK)&&(d8 ti 133763 45160 kc ke 0x238e1 8 bV)))&&((d8 ld yj am8 kc ib 0x218e38e1 8 cB)&&(d8 yy 10878977 1101868 ia ke 0x228a1 6 cQ))))&&(((((d8 pw 15032386179 1073803596 gc 32 33 8 cS)&&(d8 xc 23722983552 1359050048 ic jb 0x8a28a2 6 cW))&&((d8 rp 30071324689 1074909196 gk jb 0x8228a0 7 cZ)&&(d8 lq al6 an0 ia ke 0x22861 7 dI)))&&((d8 ad1 ad4 1494340928 gj gn 0x8e38e28a0 10 dQ)&&(d8 zn 616693776 269565988 kc 32 32 6 eC)))&&((d8 wv 45667713027 1224781864 gk iv 0x22862863923 8 eW)&&(d8 zr 614858753 152096812 gc jb 0x922861 8 eX))))&&(((((d8 pv af1 ai8 fz 32 33 10 fK)&&(d8 pv af1 ai8 fz 32 32 10 fL))&&((d8 ac2 49392257667 1073803628 gh ib 0x218a38e2 9 fQ)&&(d8 xj rb 1634668 fz kq zi 9 fR)))&&((d8 rz al5 am9 ic gn 0x8a2922920 9 Qk)&&(d8 ky ad5 am3 kc ke 0x21861 7 Rb)))&&((d8 ad6 vc 1493808192 fz iq 0x8a28a18a58a4922 9 Sj)&&(d8 rm 47859367937 1225785388 gc ib 0x228628a0 8 Sk))))=AC:=by decide +kernel
abbrev q86:=H k8
abbrev q87:=F k8
abbrev q88:=I k8
abbrev q89:=G k8
lemma B8:(((((d8 ae7 vh 1226371392 fz ag0 af8 9 Sl)&&(d8 rk ab2 631848 jm 32 32 10 Sm))&&((d8 zk 585239186 403285032 fz 32 32 10 Sn)&&(d8 pl ab1 aj0 fz 32 33 9 Sy)))&&((d8 pl ab1 aj0 fz ib 0x248e4921 9 Sz)&&(d8 rk ab2 631848 jm gn 0x8a0965965 10 Tt)))&&((d8 wt 47848753664 134267136 rc 0 0 5 Tx)&&((d8 aa8 65028622848 402769152 gc 2080 2145 7 Ty)&&(d8 nv ab4 aj4 gk gn 0x8a28a28a2 9 Uh))))=AC:=by decide +kernel
lemma b9:((((((((i0 iz wq yr gj)&&(i0 li ac1 aj5 gc))&&((i0 im su um oq)&&(i0 lz jo ai1 jm)))&&((i0 gg jo kt gc)&&(i0 d0 iy lg ga)))&&((i0 ix sq ud il)&&(i0 gp mg nn gk)))&&(((((i0 ju af4 ai6 ia)&&(i0 jp ur wh jy))&&((i0 ig rb wf gc)&&(i0 jj wl yq gj)))&&((i0 ir nz uh gc)&&(i0 jn uy wi gh)))&&((i0 ii sx ul gc)&&(i0 jf rj sk fy))))&&(((((i0 gv ts ub gk)&&(i0 jg aa5 aa4 ic))&&((i0 iw sy ue gf)&&(i0 ie td uj gc)))&&((i0 ja vh ai4 gc)&&(i0 kz vj ai5 vz)))&&((i0 ip ov rg gf)&&(i0 ik pb px fz))))&&(((((i0 ll ae0 ai2 fz)&&(i0 gm pn rh ic))&&((i0 gy mr oi gf)&&(i0 ms ab6 ai3 fz)))&&((i0 gr mv oj fy)&&(i0 kh wu yp gh)))&&((i0 gz mw ok fy)&&(i0 gq pf pg fz))))=AC:=by decide +kernel
abbrev qbw:=I (H b9)
abbrev q4m:=G b9
abbrev q4v:=N (G (H b9))
abbrev q4x:=F b9
abbrev q4z:=I b9
abbrev q4X:=G q4m
abbrev q50:=O (F q4m)
abbrev q51:=O (I q4m)
abbrev q56:=O (F q4x)
abbrev q5b:=O qbw
abbrev q5i:=N (G q4z)
abbrev q5j:=H b9
abbrev q5t:=N (H q4m)
abbrev q5C:=O (H q4z)
abbrev q5Z:=G q4x
abbrev q63:=F q4z
abbrev q65:=O (F q5j)
abbrev q69:=O (G q5j)
abbrev q6a:=O (I q4x)
abbrev q6d:=O (G q4z)
abbrev q6h:=O q4X
abbrev q6i:=N q4X
abbrev q6j:=N qbw
abbrev q6B:=N (H q4x)
abbrev q6D:=N (I q4x)
abbrev q7v:=O (H q5j)
abbrev q7H:=N (F q4x)
abbrev q7N:=N (H q4z)
abbrev q7U:=N (I q4m)
abbrev q8f:=O q5Z
abbrev q8g:=N q5Z
abbrev q8h:=N q63
abbrev q8i:=I q4z
abbrev q8j:=O q63
abbrev q8w:=N (H q5j)
abbrev q8D:=N (F q5j)
abbrev q8H:=O (H q4x)
abbrev q8U:=O (H q4m)
abbrev q8W:=N (F q4m)
lemma g4:(((((i0 gu my og gj)&&(i0 gl lh mf gh))&&((i0 jc sr ug fy)&&(i0 lj nz ah8 fz)))&&((i0 kj ae1 aj3 fz)&&(i0 gx mq ol gw)))&&((i0 lu aa9 am2 gh)&&(i0 jd s3 uf fz)))=AC:=by decide +kernel
abbrev q4S:=N (H g4)
abbrev q57:=O (H g4)
abbrev q58:=N (I g4)
abbrev q6r:=O (F g4)
abbrev q6s:=N (G g4)
lemma f8:((((((((((b3 iz ij 0x9649249628a1 10 Vt)&&(b3 li ke 0x22922 8 Vw))&&(b3 iz iv 0x218a28e4966 10 Vx))&&(b3 im 32 33 9 Wd))&&((((b3 im 32 33 9 We)&&(b3 im 32 33 9 Wf))&&(b3 im 32 33 9 Wg))&&(b3 im gn 0x8a4924924 9 Wj)))&&((((b3 iz 32 33 10 Wm)&&(b3 iz iq 0x9a29649248a2963 10 Wp))&&(b3 lz ib 0x22922923 10 Wr))&&(b3 gg 32 33 9 Ws)))&&((((b3 gg ib 0x249228a4 9 Wt)&&(b3 gg gn 0x9248a4922 9 Wu))&&(b3 gg 32 32 9 Ww))&&(b3 gg 32 33 9 Wx)))&&(((((((b3 lz 32 32 10 Wy)&&(b3 d0 gn 0x8e39258e3 14 Xc))&&(b3 ix 32 32 13 Xd))&&(b3 ix 32 33 13 Xh))&&((((b3 ix 32 35 13 Xj)&&(b3 ix 32 34 13 Xl))&&(b3 ix 32 35 13 Xo))&&(b3 gp ib 0x248a2860 9 Xq)))&&((((b3 gp jb 0x8228a2 9 Xt)&&(b3 gp 2080 2016 9 Xu))&&(b3 gp 32 32 9 Xv))&&(b3 gp 32 33 9 Xw)))&&((((b3 gp 32 33 9 Xx)&&(b3 ju 32 32 8 Xy))&&(b3 ju 32 32 8 Xz))&&(b3 ju jb 0x8638e1 8 Ya))))&&(((((((b3 gp 32 32 9 Yb)&&(b3 gp ij 0x8649228e38e3 9 Ye))&&(b3 gp 32 32 9 Yf))&&(b3 gp 32 32 9 Yg))&&((((b3 gp it 0x249249238e2861 9 Yh)&&(b3 gp mo an4 9 Yi))&&(b3 gp tg 0x8a49239238e38e3861 9 Yj))&&(b3 jp 32 32 11 Ym)))&&((((b3 li gn 0x9228648a2 9 Yo)&&(b3 jp 32 33 11 Yp))&&(b3 im jb 0x8e38e3 8 Ys))&&(b3 jp it 0x268a28a69a68e6 11 Yu)))&&((((b3 jp 32 34 11 Yv)&&(b3 jp iq 0x9a69a59648e38a2 11 Yw))&&(b3 ig 32 32 9 Yx))&&(b3 ig 32 33 9 Yy))))&&(((((((b3 ig 32 32 9 Za)&&(b3 ig gn 0x9238e38a2 9 Zb))&&(b3 ig 32 33 9 Zc))&&(b3 jj 2080 2080 10 Zd))&&((((b3 jj ij 0x864961965961 10 Zf)&&(b3 jj 32 32 10 Zh))&&(b3 jj gn 0x865965963 10 Zi))&&(b3 ix kq zg 13 Zj)))&&((((b3 ir 32 33 9 Zk)&&(b3 ir 32 33 9 Zm))&&(b3 ir jb 0x8a38e2 9 Zn))&&(b3 ir gn 0x9249238a2 9 Zo)))&&((((b3 ir jb 0x8a2923 9 Zp)&&(b3 jn 32 32 11 Zs))&&(b3 jn 32 33 11 Zt))&&(b3 jn gn 0x8669218a4 11 Zw))))=AC:=by decide +kernel
abbrev q5G:=H f8
abbrev q5H:=F f8
abbrev q5I:=I f8
abbrev q5J:=G f8
lemma f9:((((((((((b3 jn me ak7 11 Zx)&&(b3 ii ib 0x249638a2 10 Zy))&&(b3 jn 32 32 11 Zz))&&(b3 jf 32 33 12 aB))&&((((b3 jf 32 34 12 aC)&&(b3 gp iv 0x258618a5964 10 aE))&&(b3 jf 32 32 12 aH))&&(b3 jf 32 33 12 aI)))&&((((b3 ii 32 32 9 aM)&&(b3 ii 32 31 9 aO))&&(b3 ii 32 32 9 aP))&&(b3 ii 32 33 9 aQ)))&&((((b3 ii ib 0x24924921 9 aR)&&(b3 gv gn 0x8618e4921 9 aV))&&(b3 gv jb 0x864864 9 aW))&&(b3 gv jb 0x9218e4 9 aX)))&&(((((((b3 gv ib 0x218e4924 9 aZ)&&(b3 gv jb 0x864921 9 bA))&&(b3 jg ib ak4 8 bB))&&(b3 jf jh vp 12 bD))&&((((b3 jf 32 34 12 bE)&&(b3 li jb 0x8e28a2 10 bJ))&&(b3 iw 32 33 12 bM))&&(b3 iw 32 34 12 bN)))&&((((b3 iw 32 34 12 bO)&&(b3 iw 32 34 12 bP))&&(b3 gg ke ah2 10 bQ))&&(b3 iw 32 33 12 bS)))&&((((b3 gg 32 33 9 bT)&&(b3 gg 32 32 9 bU))&&(b3 gg 32 32 9 bW))&&(b3 gg gn 0x9249238e2 9 bX))))&&(((((((b3 gg 32 33 9 bY)&&(b3 ie 32 32 9 bZ))&&(b3 ie iq 0x8649219249248e2 9 cA))&&(b3 ja 32 32 9 cC))&&((((b3 ja ib 0x218628a4 9 cD)&&(b3 ja ij 0x9249248e18e2 9 cE))&&(b3 iw yn ym 12 cF))&&(b3 kz 2080 2145 9 cG)))&&((((b3 ig 32 32 9 cH)&&(b3 ig 32 32 9 cI))&&(b3 ig 32 32 9 cJ))&&(b3 ig ij 0x9218e38e38a3 9 cK)))&&((((b3 jg gn 0x8618638e3 9 cL)&&(b3 ip 32 33 11 cM))&&(b3 ip 32 32 11 cN))&&(b3 lz ib 0x208e38e2 10 cO))))&&(((((((b3 ip 32 32 11 cP)&&(b3 jg ke 0x23863 8 cR))&&(b3 ik ij 0x8e18619a19a3 10 cT))&&(b3 ip 32 32 11 cU))&&((((b3 ip 32 32 11 cV)&&(b3 ll 32 33 9 cX))&&(b3 ll 32 33 9 cY))&&(b3 ll it 0x249218a28a2962 9 dB)))&&((((b3 ik 2080 2208 9 dC)&&(b3 ik jb 0x8248e4 9 dD))&&(b3 ik jb 0x924823 9 dE))&&(b3 ik 32 32 9 dF)))&&((((b3 ik it 0x228a28e5965925 9 dG)&&(b3 ik 32 33 9 dH))&&(b3 ik 32 33 9 dJ))&&(b3 jg ke ah2 7 dK))))=AC:=by decide +kernel
abbrev q5K:=H f9
abbrev q5L:=F f9
abbrev q5M:=I f9
abbrev q5N:=G f9
lemma g0:((((((((((b3 ik jb 0x8628e4 9 dL)&&(b3 ip iu th 11 dM))&&(b3 d0 gn 0x926964922 14 dN))&&(b3 ir gn 0x8a18e5962 10 dP))&&((((b3 gm 32 33 9 dR)&&(b3 gm tg 0x9249249249238e38a2 9 dS))&&(b3 gy 2080 2145 11 dT))&&(b3 gy 2080 2145 11 dU)))&&((((b3 gm 32 31 9 dV)&&(b3 gm ib 0x22924922 9 dW))&&(b3 gm ib 0x228a28a1 9 dX))&&(b3 gm 32 31 9 dY)))&&((((b3 gm ib 0x249248a1 9 dZ)&&(b3 gy 2080 2146 11 eA))&&(b3 gy 32 32 11 eB))&&(b3 ms gn 0x8228a3924 10 eD)))&&(((((((b3 gy 32 32 11 eE)&&(b3 gy 32 34 11 eF))&&(b3 gy 32 32 11 eG))&&(b3 ms gn 0x8a18a3964 10 eH))&&((((b3 ms 32 32 10 eI)&&(b3 gy 32 32 11 eJ))&&(b3 gy 32 34 11 eK))&&(b3 gm iq 0x8618618a28a28a2 8 eL)))&&((((b3 gy ao6 ao5 11 eM)&&(b3 gy 32 33 11 eN))&&(b3 ie 32 32 9 eO))&&(b3 ie gn 0x9238e28a0 9 eP)))&&((((b3 ie 32 33 9 eQ)&&(b3 ie iv 0x218a2924923 9 eR))&&(b3 gr 2080 2209 11 eS))&&(b3 gr 2080 2210 11 eT))))&&(((((((b3 gr 2080 2146 11 eU)&&(b3 gr 2080 2209 11 eV))&&(b3 kh ij 0x8218e18a4923 10 eY))&&(b3 gr 32 32 11 eZ))&&((((b3 gr 32 33 11 fB)&&(b3 gr 32 34 11 fC))&&(b3 gr 32 33 11 fD))&&(b3 gr 32 34 11 fE)))&&((((b3 ig ij 0x8618a28a28a2 8 fF)&&(b3 gr iq 0x9659658a38e5964 11 fG))&&(b3 gr 32 34 11 fH))&&(b3 gz 2080 2210 11 fI)))&&((((b3 gz 2080 2145 11 fJ)&&(b3 gz 32 32 11 fM))&&(b3 gz 2080 2146 11 fN))&&(b3 gz 32 33 11 fP))))&&(((((((b3 gz it 0x278618619628e4 11 fS)&&(b3 gz 32 33 11 Qf))&&(b3 gz 32 33 11 Qg))&&(b3 gz 32 34 11 Qh))&&((((b3 gz 32 34 11 Qi)&&(b3 gz mo an5 11 Qj))&&(b3 gq 32 32 10 Ql))&&(b3 gq 32 32 10 Qm)))&&((((b3 gq 2080 2081 10 Qn)&&(b3 gq 32 32 10 Qo))&&(b3 gv iv 0x239248e38e1 8 Qp))&&(b3 gq gn 0x8618e3921 10 Qq)))&&((((b3 gq 32 32 10 Qr)&&(b3 gv ib 0x248e38e3 8 Qs))&&(b3 gq iv 0x21965864923 10 Qt))&&(b3 gq 32 32 10 Qu))))=AC:=by decide +kernel
abbrev q5O:=H g0
abbrev q5P:=F g0
abbrev q5Q:=I g0
abbrev q5R:=G g0
lemma g1:((((((((((b3 gq 32 32 10 Qv)&&(b3 gq iq 0x8638e59618669a5 10 Qw))&&(b3 gq ag5 ag4 10 Qx))&&(b3 d0 me ak5 14 Qy))&&((((b3 gu iv 0x218a49a49a2 11 Qz)&&(b3 gg 32 32 9 Ra))&&(b3 gg gn 0x9238e3861 9 Rc))&&(b3 gg 32 32 9 Rd)))&&((((b3 gl gn 0x8228a4925 10 Re)&&(b3 gl 2080 2145 10 Rf))&&(b3 gl 32 32 10 Rg))&&(b3 gl 32 32 10 Rh)))&&((((b3 gl 32 33 10 Ri)&&(b3 gl ib 0x228a38e4 10 Rj))&&(b3 gl 32 33 10 Rk))&&(b3 gg 32 31 8 Rl)))&&(((((((b3 gg 32 32 8 Rm)&&(b3 gg 32 32 8 Rn))&&(b3 gg ib 0x238a28a2 8 Ro))&&(b3 gl iq 0x8e4964865924861 10 Rp))&&((((b3 gl 32 34 10 Rq)&&(b3 gl 32 33 10 Rr))&&(b3 gl 32 34 10 Rs))&&(b3 gl 32 33 10 Rt)))&&((((b3 gl 32 33 10 Ru)&&(b3 gl it 0x21965921921924 10 Rv))&&(b3 d0 iq 0xa649249e59639e2 14 Rw))&&(b3 d0 jb 0x9258e4 14 Rx)))&&((((b3 gu 2080 2080 10 Ry)&&(b3 gu 2080 2081 10 Rz))&&(b3 gu 2080 2080 10 Sa))&&(b3 gu 2080 2080 10 Sb))))&&(((((((b3 gu 32 33 10 Sc)&&(b3 gu 32 32 10 Sd))&&(b3 gu 32 32 10 Se))&&(b3 gu 32 32 10 Sf))&&((((b3 gu 32 33 10 Sg)&&(b3 gu ij 0x8619229248a2 10 Sh))&&(b3 d0 tj 0x239259e49e59638e6 14 Si))&&(b3 jc 32 32 11 So)))&&((((b3 jc 32 32 11 Sp)&&(b3 jc 32 34 11 Sq))&&(b3 kh 32 32 10 Sr))&&(b3 jc 32 32 11 Ss)))&&((((b3 kz 32 32 8 Su)&&(b3 kz 32 32 8 Sv))&&(b3 kh 32 32 9 Sw))&&(b3 kh gn 0x8228e38e2 9 Sx))))&&(((((((b3 lj 2080 2146 9 Ta)&&(b3 lj 32 32 9 Tb))&&(b3 lj it 0x218a59238a2920 9 Tc))&&(b3 jc me ak6 11 Td))&&((((b3 jc 32 33 11 Te)&&(b3 kj ij 0x8619228a28a2 9 Tf))&&(b3 d0 jz vm 14 Tg))&&(b3 kj 32 33 10 Th)))&&((((b3 kj 32 32 10 Ti)&&(b3 gx 32 32 11 Tj))&&(b3 gx 2080 2145 11 Tk))&&(b3 gx 32 32 11 Tl)))&&((((b3 gx 32 33 11 Tm)&&(b3 gx 32 33 11 Tn))&&(b3 gx 32 33 11 To))&&(b3 gx 32 33 11 Tp))))=AC:=by decide +kernel
abbrev q5S:=H g1
abbrev q5T:=F g1
abbrev q5U:=I g1
abbrev q5V:=G g1
lemma p4:(((((((b3 gx 32 33 11 Tq)&&(b3 gx mo an3 11 Tr))&&(b3 gx 32 34 11 Ts))&&(b3 gx 32 32 11 Tu))&&((((b3 lu 32 33 10 Tv)&&(b3 lu 32 33 10 Tw))&&(b3 lu it 0x229228a28a4924 10 Tz))&&(b3 jd 32 33 10 Ua)))&&((((b3 jd 32 32 10 Ub)&&(b3 jd 32 32 10 Uc))&&(b3 jd 32 32 10 Ud))&&(b3 jd gn 0x864921862 10 Ue)))&&((((b3 jd 32 33 10 Uf)&&(b3 d0 zd zb 14 Ug))&&(b3 d0 gn 0x925964925 14 Ui))&&((b3 d0 tj 0x259e79249a49248e4 14 Uj)&&(b3 d0 kg wj 14 Uk))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 xz 536872961 16777312 511 0 0 3 [] oK a5)&&(a7 jq 38663356417 aj2 mn 0 0 5 [] oL a5))&&(a7 ny 51539607569 1073741856 255 0 0 4 [] nA dy))&&(a7 ni 12954107904 135266304 255 0 0 4 [] nB du))&&((((a7 xe 131073 36904 255 0 0 4 [] nC dy)&&(a7 ko 67109377 150995276 yk 2080 2210 7 [] nD ei))&&(a7 kr 42949804033 1073778728 mn 0 0 6 [] nE ec))&&(a7 ri 616562704 am5 mn 2080 2210 7 [] nF es)))&&((((a7 nf 21479292928 1074876416 mn 0 0 5 [] nG ef)&&(a7 sn 100925443 18378756 ia 32 33 7 [] nH eh))&&(a7 pa 15135145986 an1 ia ke 0x228a0 7 [] nI du))&&(a7 se 581173251 151519272 ia ke 0x22861 7 [] nK du)))&&((((a7 ag7 8652801 1048932 mn 0 0 4 [] nL a5)&&(a7 uw 56451137552 am5 rc 32 32 6 [] nM a5))&&(a7 md ag8 524384 yk 0 0 5 [] nN a5))&&(a7 iz wq yr gj ij 0x9649249628a1 10 [] Vt ef)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 s8 21541945344 1359040512 yk 0 0 3 [] Vu a5)&&(a7 km af5 1074843660 ia 2080 2208 6 [] Vv a5))&&(a7 li ac1 aj5 gc ke 0x22922 8 [] Vw eo))&&(a7 af6 10773332608 1225261120 ia 2080 2145 6 [] Vy du))&&((((a7 ji vc ai0 gc jb 0x8618e3 8 [] Vz du)&&(a7 kn af5 1074790412 mn 32 33 6 [] Wa dv))&&(a7 re 102761088 135848192 ia 2080 2208 7 [] Wb du))&&(a7 md ag8 524384 yk ke ah2 7 [] Wc em)))&&((((a7 im su um oq 32 33 9 [] Wd fg)&&(a7 im su um oq 32 33 9 [fq] We fd))&&(a7 im su um oq 32 33 9 [fw,fq] Wf ex))&&(a7 im su um oq 32 33 9 [4032,fw,fq] Wg ew)))&&((((a7 an9 4456576 525376 511 0 0 4 [] Wh eb)&&(a7 ku 612630529 17825828 mn ke 0x21861 6 [] Wi dt))&&(a7 im su um oq gn 0x8a4924924 9 [63,4032,fw,fq] Wj dy))&&(a7 lk ad9 ah9 gj iv 0x218a5961824 10 [] Wk du)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 iz wq yr gj 32 33 10 [fv,ft,fx] Wm fc)&&(a7 sw 47255519232 1074843648 ia 0 0 5 [] Wn a5))&&(a7 wr 47859499008 1225838592 gc ke 0x20821 7 [] Wo a5))&&(a7 nm 67109377 151048524 0x7ffffff 2080 2145 6 [] Wq du))&&((((a7 gg jo kt gc 32 33 9 [] Ws er)&&(a7 gg jo kt gc ib 0x249228a4 9 [4032,fr,fq] Wt fi))&&(a7 ky ad5 am3 kc 2080 2275 8 [] Wv eu))&&(a7 gg jo kt gc 32 32 9 [4032,fr] Ww ek)))&&((((a7 gg jo kt gc 32 33 9 [4032] Wx es)&&(a7 lz jo ai1 jm 32 32 10 [gi] Wy dz))&&(a7 ix sq ud il 32 32 13 [] Xd es))&&(a7 pu 30138171408 403701772 ia ke 0x238e3 8 [] Xe eu)))&&((((a7 aa7 67209530002 ye jm 32 32 11 [] Xg ek)&&(a7 ix sq ud il 32 33 13 [fr] Xh ek))&&(a7 ix sq ud il 32 35 13 [fr,fq] Xj fl))&&(a7 ix sq ud il 32 34 13 [fw,fr,fq] Xl er)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 oh 133251 12384 mn 2080 2145 6 [] Xm em)&&(a7 ix sq ud il 32 35 13 [4032,fw,fr,fq] Xo fi))&&(a7 lq al6 an0 ia gn 0x8618e38e3 8 [] Xp dt))&&(a7 gp mg nn gk ib 0x248a2860 9 [] Xq ed))&&((((a7 lx 40810840067 ai9 ia iv 0x238e38638e1 8 [] Xr dt)&&(a7 aj7 ag8 1573220 kc ke 0x21860 6 [] Xs a5))&&(a7 gp mg nn gk jb 0x8228a2 9 [] Xt ee))&&(a7 gp mg nn gk 2080 2016 9 [fr] Xu ee)))&&((((a7 gp mg nn gk 32 32 9 [] Xv fm)&&(a7 gp mg nn gk 32 33 9 [ft] Xw fb))&&(a7 gp mg nn gk 32 33 9 [fv,ft] Xx ev))&&(a7 ju af4 ai6 ia 32 32 8 [] Xy en)))&&((((a7 ju af4 ai6 ia 32 32 8 [fr] Xz ei)&&(a7 gp mg nn gk 32 32 9 [fv,ft,fu] Yb fj))&&(a7 nj 603981825 16777572 mn 32 33 5 [] Yc a5))&&(a7 ln vj 1225785356 kc jb 0x861861 7 [] Yd a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u0:(((((a7 gp mg nn gk 32 32 9 [63,4032,fw,fr] Yf eb)&&((a7 gp mg nn gk 32 32 9 [63,4032,fw,fr,ft] Yg dw)&&(a7 gp mg nn gk it 0x249249238e2861 9 [63,4032,fw,fr,ft,fs] Yh dt)))&&((((a7 gp mg nn gk mo an4 9 [63,4032,fw,fr,fv,ft,fs] Yi du)&&(a7 pm ab0 ye gc gn 0x921824924 9 [] Yl dz))&&(a7 jp ur wh jy 32 32 11 [] Ym es))&&(a7 nx 55847419921 aj2 rc jb 0x8a28a0 7 [] Yn dv)))&&((((a7 li ac1 aj5 gc gn 0x9228648a2 9 [] Yo dy)&&(a7 jp ur wh jy 32 33 11 [fr] Yp fl))&&(a7 xf 15133048835 1224736780 ia 32 32 6 [] Yq a5))&&(a7 im su um oq jb 0x8e38e3 8 [] Ys dz)))&&((((a7 ji vc ai0 gc 32 35 8 [] Yt er)&&(a7 jp ur wh jy 32 34 11 [4032,fw,fr] Yv ek))&&(a7 ig rb wf gc 32 32 9 [] Yx eo))&&(a7 ig rb wf gc 32 33 9 [gi] Yy fb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 ti 133763 45160 kc ib ak4 8 [] Yz ei)&&(a7 ig rb wf gc 32 32 9 [63,gi,fw] Za ei))&&(a7 ig rb wf gc 32 33 9 [63,gi] Zc ey))&&(a7 jj wl yq gj 2080 2080 10 [] Zd ee))&&((((a7 uv 55847550993 1074876452 gc ke 0x228a3 8 [] Ze ef)&&(a7 ut 57994903571 ai9 0x3ffffffffffff iv 0x21860924924 9 [] Zg dv))&&(a7 jj wl yq gj 32 32 10 [63,4032,fw] Zh ek))&&(a7 ir nz uh gc 32 33 9 [] Zk ez)))&&((((a7 lf 102760450 an1 mn 2080 2210 7 [] Zl fh)&&(a7 ir nz uh gc 32 33 9 [fq] Zm fb))&&(a7 ir nz uh gc jb 0x8a38e2 9 [63,fq] Zn en))&&(a7 ir nz uh gc jb 0x8a2923 9 [63,fr,fq] Zp ey)))&&((((a7 ae8 15135408771 1226309964 fz iv 0x238668a48e5 11 [] Zq en)&&(a7 jn uy wi gh 32 32 11 [] Zs ez))&&(a7 jn uy wi gh 32 33 11 [fq] Zt ey))&&(a7 jw ac3 aj1 gk ij 0x8649249218a2 9 [] Zu dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a7 ac6 40810971139 1075343396 gk gn 0x8608a4923 9 [] Zv dt)&&(a7 ii sx ul gc ib 0x249638a2 10 [] Zy ey))&&(a7 jn uy wi gh 32 32 11 [gi,fw,fq] Zz fb))&&(a7 al2 581175939 151519336 ic 32 32 10 [] aA ej))&&((((a7 jf rj sk fy 32 33 12 [] aB ej)&&(a7 jf rj sk fy 32 34 12 [fu] aC ex))&&(a7 ld yj am8 kc ke 0x218e2 8 [] aD ei))&&(a7 am6 mg 152629580 gj 32 32 11 [] aG et)))&&((((a7 jf rj sk fy 32 32 12 [fu,gb] aH et)&&(a7 jf rj sk fy 32 33 12 [fs,fu,gb] aI ei))&&(a7 ve 23626514560 1574144 mn 0 0 5 [] aJ dv))&&(a7 mi 56438556688 268436772 ia 32 33 7 [] aK dv)))&&((((a7 ao0 2359936 1634624 rc 32 33 6 [] aL ea)&&(a7 ii sx ul gc 32 32 9 [] aM fg))&&(a7 ii sx ul gc 32 31 9 [fq] aO fd))&&(a7 ii sx ul gc 32 32 9 [fw,fq] aP ew)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a7 ii sx ul gc 32 33 9 [63,fw,fq] aQ ex)&&(a7 xk 10881537 1102188 gc gn 0x8e28628e0 7 [] aS a5))&&(a7 zv 604113408 134267180 ia 2080 2210 7 [] aU ej))&&(a7 gv ts ub gk gn 0x8618e4921 9 [] aV ej))&&((((a7 oo 100663938 134275340 ia 32 33 7 [] aY eh)&&(a7 jg aa5 aa4 ic ib ak4 8 [] bB ea))&&(a7 rz al5 am9 ic ib 0x238a28e3 8 [] bC ea))&&(a7 jf rj sk fy 32 34 12 [fv,fs,fu,gb] bE em)))&&((((a7 aa6 66587066387 1075441708 xq 32 32 12 [] bF dt)&&(a7 ad8 27917288083 1073742920 rc 32 32 6 [] bG a5))&&(a7 tn 2359299 524296 255 0 0 4 [] bH ee))&&(a7 li ac1 aj5 gc jb 0x8e28a2 10 [] bJ ew)))&&((((a7 af2 12954370561 1225785676 0xffffffffffffff ib 0x21865962 10 [] bK ep)&&(a7 iw sy ue gf 32 33 12 [] bM ep))&&(a7 iw sy ue gf 32 34 12 [fr] bN el))&&(a7 iw sy ue gf 32 34 12 [fr,fq] bO fh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((a7 iw sy ue gf 32 34 12 [fw,fr,fq] bP ej)&&(a7 gg jo kt gc ke ah2 10 [] bQ ev))&&(a7 iw sy ue gf 32 33 12 [4032,fw,fr,fq] bS ev))&&(a7 gg jo kt gc 32 33 9 [] bT ev))&&((((a7 gg jo kt gc 32 32 9 [63] bU el)&&(a7 ti 133763 45160 kc ke 0x238e1 8 [] bV fc))&&(a7 gg jo kt gc 32 32 9 [63,fq] bW ej))&&(a7 gg jo kt gc 32 33 9 [63,4032,fq] bY ep)))&&((((a7 ie td uj gc 32 32 9 [] bZ ep)&&(a7 ld yj am8 kc ib 0x218e38e1 8 [] cB ej))&&(a7 ja vh ai4 gc 32 32 9 [fr] cC ej))&&(a7 ja vh ai4 gc ib 0x218628a4 9 [4032,fr] cD el)))&&((((a7 ig rb wf gc 32 32 9 [fv] cH eh)&&(a7 ig rb wf gc 32 32 9 [fv,ft] cI eg))&&(a7 ig rb wf gc 32 32 9 [fv,ft,fu] cJ fc))&&(a7 jg aa5 aa4 ic gn 0x8618638e3 9 [] cL eh)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((((a7 ip ov rg gf 32 33 11 [] cM eh)&&(a7 ip ov rg gf 32 32 11 [ft] cN ef))&&(a7 ip ov rg gf 32 32 11 [ft,fx] cP fk))&&(a7 yy 10878977 1101868 ia ke 0x228a1 6 [] cQ dw))&&((((a7 jg aa5 aa4 ic ke 0x23863 8 [] cR du)&&(a7 pw 15032386179 1073803596 gc 32 33 8 [] cS dt))&&(a7 ip ov rg gf 32 32 11 [ft,fs,fx] cU eo))&&(a7 ip ov rg gf 32 32 11 [] cV fk)))&&((((a7 xc 23722983552 1359050048 ic jb 0x8a28a2 6 [] cW dx)&&(a7 ll ae0 ai2 fz 32 33 9 [] cX eh))&&(a7 ll ae0 ai2 fz 32 33 9 [ft] cY ef))&&(a7 rp 30071324689 1074909196 gk jb 0x8228a0 7 [] cZ a5)))&&((((a7 ik pb px fz 2080 2208 9 [] dC dt)&&(a7 ik pb px fz jb 0x8248e4 9 [fv] dD du))&&(a7 ik pb px fz jb 0x924823 9 [fv,fu] dE dw))&&(a7 ik pb px fz 32 32 9 [fv,fs,fu] dF ed)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a7 ik pb px fz it 0x228a28e5965925 9 [fr,fv,fs,fu] dG dx)&&(a7 ik pb px fz 32 33 9 [gi,fr,fv,fs,fu] dH eb))&&(a7 lq al6 an0 ia ke 0x22861 7 [] dI dy))&&(a7 ik pb px fz 32 33 9 [gi,fr,fv,ft,fs,fu] dJ dv))&&((((a7 jg aa5 aa4 ic ke ah2 7 [] dK a5)&&(a7 ik pb px fz jb 0x8628e4 9 [gi,fr,fq,fv,ft,fs,fu] dL a5))&&(a7 ir nz uh gc gn 0x8a18e5962 10 [] dP fa))&&(a7 gm pn rh ic 32 33 9 [] dR en)))&&((((a7 gy mr oi gf 2080 2145 11 [] dT ed)&&(a7 gy mr oi gf 2080 2145 11 [fr] dU ee))&&(a7 gm pn rh ic 32 31 9 [] dV ff))&&(a7 gm pn rh ic ib 0x22924922 9 [fr] dW fg)))&&((((a7 gm pn rh ic ib 0x228a28a1 9 [fr,fq] dX fd)&&(a7 gm pn rh ic 32 31 9 [fw,fr,fq] dY ew))&&(a7 gy mr oi gf 2080 2146 11 [fw,fr,fq] eA ec))&&(a7 gy mr oi gf 32 32 11 [63,fw,fr,fq] eB eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a7 zn 616693776 269565988 kc 32 32 6 [] eC a5)&&(a7 gy mr oi gf 32 32 11 [63,fw,fr,fq,ft] eE dw))&&(a7 gy mr oi gf 32 34 11 [63,fw,fr,fq,ft,fs] eF dy))&&(a7 gy mr oi gf 32 32 11 [63,fw,fr,fq,ft,fs,gb] eG dx))&&((((a7 ms ab6 ai3 fz gn 0x8a18a3964 10 [] eH ef)&&(a7 ms ab6 ai3 fz 32 32 10 [gi] eI dz))&&(a7 gy mr oi gf 32 32 11 [63,gi,fw,fr,fq,ft,fs,gb] eJ dz))&&(a7 gy mr oi gf 32 34 11 [63,gi,fw,fr,fq,ft,fs,fx,gb] eK dt)))&&((((a7 gm pn rh ic iq 0x8618618a28a28a2 8 [] eL a5)&&(a7 gy mr oi gf 32 33 11 [fw,fr] eN dv))&&(a7 ie td uj gc 32 32 9 [] eO eu))&&(a7 ie td uj gc gn 0x9238e28a0 9 [] eP dt)))&&((((a7 ie td uj gc 32 33 9 [63,fw,fq] eQ fa)&&(a7 ie td uj gc iv 0x218a2924923 9 [63,fw,fr,fq] eR dw))&&(a7 gr mv oj fy 2080 2209 11 [] eS ed))&&(a7 gr mv oj fy 2080 2210 11 [fr] eT dv)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a7 gr mv oj fy 2080 2146 11 [fr,fq] eU ee)&&(a7 gr mv oj fy 2080 2209 11 [fw,fr,fq] eV ec))&&(a7 wv 45667713027 1224781864 gk iv 0x22862863923 8 [] eW dx))&&(a7 zr 614858753 152096812 gc jb 0x922861 8 [] eX dw))&&((((a7 gr mv oj fy 32 32 11 [63,fw,fr,fq] eZ dw)&&(a7 gr mv oj fy 32 33 11 [63,fw,fr,fq,fs] fB dx))&&(a7 gr mv oj fy 32 34 11 [63,gi,fw,fr,fq,fs] fC dy))&&(a7 gr mv oj fy 32 33 11 [63,gi,fw,fr,fq,ft,fs,gb] fD du)))&&((((a7 gr mv oj fy 32 34 11 [63,gi,fw,fr,fq,ft,fs,fu,gb] fE dt)&&(a7 gr mv oj fy 32 34 11 [63,gi,fw,fr,fq,fs,gb] fH eb))&&(a7 gz mw ok fy 2080 2210 11 [] fI dv))&&(a7 gz mw ok fy 2080 2145 11 [fq] fJ ee)))&&((((a7 pv af1 ai8 fz 32 33 10 [] fK eg)&&(a7 pv af1 ai8 fz 32 32 10 [gi] fL du))&&(a7 gz mw ok fy 32 32 11 [fw,fq] fM ea))&&(a7 gz mw ok fy 2080 2146 11 [4032,fw,fq] fN ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a7 gz mw ok fy 32 33 11 [63,4032,fw,fq] fP eb)&&(a7 ac2 49392257667 1073803628 gh ib 0x218a38e2 9 [] fQ dw))&&(a7 gz mw ok fy 32 33 11 [63,4032,fw,fq,ft,fs] Qf dx))&&(a7 gz mw ok fy 32 33 11 [63,4032,gi,fw,fq,ft,fs] Qg du))&&((((a7 gz mw ok fy 32 34 11 [63,4032,gi,fw,fq,ft,fs,fu] Qh dy)&&(a7 gz mw ok fy 32 34 11 [63,4032,gi,fw,fq,ft,fs,fu,gb] Qi dt))&&(a7 rz al5 am9 ic gn 0x8a2922920 9 [] Qk dt))&&(a7 gq pf pg fz 32 32 10 [] Ql ei)))&&((((a7 gq pf pg fz 32 32 10 [fv] Qm ea)&&(a7 gq pf pg fz 2080 2081 10 [4032,fr] Qn ec))&&(a7 gq pf pg fz 32 32 10 [63,4032,fr] Qo eb))&&(a7 gq pf pg fz 32 32 10 [4032,gi,fr] Qr ev)))&&((((a7 gq pf pg fz 32 32 10 [63,4032,fr,ft,fs] Qu dt)&&(a7 gq pf pg fz 32 32 10 [63,4032,fr,fv,ft,fs,fu] Qv dy))&&(a7 gu my og gj iv 0x218a49a49a2 11 [] Qz eu))&&(a7 gg jo kt gc 32 32 9 [] Ra dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 ky ad5 am3 kc ke 0x21861 7 [] Rb dv)&&(a7 gg jo kt gc 32 32 9 [fv,fx] Rd eu))&&(a7 gl lh mf gh 2080 2145 10 [fr,fq] Rf ec))&&(a7 gl lh mf gh 32 32 10 [63,fr,fq] Rg du))&&((((a7 gl lh mf gh 32 32 10 [63,fr,fq,fu] Rh dw)&&(a7 gl lh mf gh 32 33 10 [63,fr,fq,fs,fu] Ri dz))&&(a7 gl lh mf gh ib 0x228a38e4 10 [63,fr,fq,fs,fu,fx] Rj dy))&&(a7 gl lh mf gh 32 33 10 [63,fr,fq,fs,fu,fx,gb] Rk dt)))&&((((a7 gg jo kt gc 32 31 8 [] Rl dt)&&(a7 gg jo kt gc 32 32 8 [fv] Rm du))&&(a7 gg jo kt gc 32 32 8 [fv,fs,fu] Rn dv))&&(a7 gg jo kt gc ib 0x238a28a2 8 [fq,fv,fs,fu,fx] Ro a5)))&&((((a7 gl lh mf gh 32 34 10 [fq] Rq es)&&(a7 gl lh mf gh 32 33 10 [fq,fx] Rr fa))&&(a7 gl lh mf gh 32 34 10 [fq,fs,fx] Rs ep))&&(a7 gl lh mf gh 32 33 10 [fq,fs,fu,fx] Rt ff)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 gl lh mf gh 32 33 10 [fq,fs,fu,fx,gb] Ru en)&&(a7 gu my og gj 2080 2080 10 [] Ry ed))&&(a7 gu my og gj 2080 2081 10 [fr] Rz dv))&&(a7 gu my og gj 2080 2080 10 [fr,fq] Sa ee))&&((((a7 gu my og gj 2080 2080 10 [fw,fr,fq] Sb ec)&&(a7 gu my og gj 32 33 10 [63,fw,fr,fq] Sc eb))&&(a7 gu my og gj 32 32 10 [63,fw,fr,fq,ft] Sd dz))&&(a7 gu my og gj 32 32 10 [63,fw,fr,fq,ft,fx] Se dw)))&&((((a7 gu my og gj 32 32 10 [63,fw,fr,fq,ft,fs,fx] Sf du)&&(a7 gu my og gj 32 33 10 [63,fw,fr,fq,ft,fs,fu,fx] Sg dt))&&(a7 rm 47859367937 1225785388 gc ib 0x228628a0 8 [] Sk a5))&&(a7 rk ab2 631848 jm 32 32 10 [] Sm dx)))&&((((a7 zk 585239186 403285032 fz 32 32 10 [] Sn dx)&&(a7 jc sr ug fy 32 32 11 [] So ef))&&(a7 jc sr ug fy 32 32 11 [fx] Sp fk))&&(a7 jc sr ug fy 32 34 11 [fs,fx] Sq fc)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 kh wu yp gh 32 32 10 [] Sr eg)&&(a7 jc sr ug fy 32 32 11 [fs,fx,gb] Ss eg))&&(a7 kz vj ai5 vz 32 32 8 [] Su eg))&&(a7 kz vj ai5 vz 32 32 8 [gi] Sv du))&&((((a7 kh wu yp gh 32 32 9 [] Sw du)&&(a7 kh wu yp gh gn 0x8228e38e2 9 [fu] Sx a5))&&(a7 pl ab1 aj0 fz 32 33 9 [] Sy eg))&&(a7 pl ab1 aj0 fz ib 0x248e4921 9 [fu] Sz dx)))&&((((a7 lj nz ah8 fz 2080 2146 9 [] Ta dt)&&(a7 lj nz ah8 fz 32 32 9 [fv] Tb du))&&(a7 jc sr ug fy 32 33 11 [fs,fu,fx,gb] Te eo))&&(a7 kj ae1 aj3 fz ij 0x8619228a28a2 9 [] Tf dx)))&&((((a7 kj ae1 aj3 fz 32 33 10 [] Th eg)&&(a7 kj ae1 aj3 fz 32 32 10 [gi] Ti du))&&(a7 gx mq ol gw 32 32 11 [] Tj eb))&&(a7 gx mq ol gw 2080 2145 11 [ft] Tk dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 gx mq ol gw 32 32 11 [fv,ft] Tl du)&&(a7 gx mq ol gw 32 33 11 [fv,ft,fu,fx] Tm dx))&&(a7 gx mq ol gw 32 33 11 [gi,fv,ft,fu,fx] Tn dv))&&(a7 gx mq ol gw 32 33 11 [gi,fq,fv,ft,fu,fx] To ee))&&((((a7 gx mq ol gw 32 33 11 [gi,fw,fq,fv,ft,fu,fx] Tp ea)&&(a7 gx mq ol gw 32 33 11 [4032,gi,fw,fq,fv,ft,fu,fx] Tq dy))&&(a7 gx mq ol gw 32 34 11 [4032,gi,fw,fq,fv,ft,fu,fx,gb] Ts ec))&&(a7 gx mq ol gw 32 32 11 [fv,ft,fu] Tu dz)))&&((((a7 lu aa9 am2 gh 32 33 10 [] Tv eu)&&(a7 lu aa9 am2 gh 32 33 10 [fs] Tw el))&&(a7 wt 47848753664 134267136 rc 0 0 5 [] Tx dv))&&(a7 aa8 65028622848 402769152 gc 2080 2145 7 [] Ty dv)))&&((((a7 jd s3 uf fz 32 33 10 [] Ua ez)&&(a7 jd s3 uf fz 32 32 10 [fv] Ub eu))&&(a7 jd s3 uf fz 32 32 10 [fv,fs,fx] Uc el))&&(a7 jd s3 uf fz 32 32 10 [fv,fs,fu,fx] Ud fo)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma fT:((a7 jd s3 uf fz 32 33 10 [fv,fs] Uf ek)&&(a7 nv ab4 aj4 gk gn 0x8a28a28a2 9 [] Uh ec))=AC:=by decide +kernel
lemma s0:c5 xz 3:=m6 (O (H q7Y)) a6 (H (H q9))
lemma s1:c5 2665 3:=d5 (a3 (O (H q6J)) (a9 s0))
lemma Eq:c5 jq 5:=m6 (N (H q7Y)) a6 (F (H q9))
lemma Er:c5 ku 5:=d5 (a3 (N (H q6J)) (a9 Eq))
lemma Es:c5 pk 5:=d5 (a3 (O (F q6J)) (a9 Er))
lemma Na:c5 zx 5:=d5 (a3 (N (F q6J)) (a9 Es))
lemma N8:c5 ua 5:=d5 (a3 (O (I q6J)) (a9 Na))
lemma W1:c5 lp 5:=d5 (a3 (N (I q6J)) (a9 N8))
lemma I2:c5 kl 5:=d5 (a3 (O (G q6J)) (a9 W1))
lemma N4:c5 je 5:=d5 (a3 (N (G q6J)) (a9 I2))
lemma Me:c5 F2 5:=d5 (a3 (O (H q6K)) (a9 Na))
lemma D8:c5 oh 5:=d5 (a3 (N (H q6K)) (a9 Me))
lemma H6:c5 ps 5:=d5 (a3 (O (F q6K)) (a9 D8))
lemma B9:c5 jk 5:=d5 (a3 (N (F q6K)) (a9 H6))
lemma Mf:c5 ot 5:=d5 (a3 (O (I q6K)) (a9 B9))
lemma Mg:U ny dy 4:=e0 (O (F q7Y)) a6 (I (H q9))
lemma H7:U 715 du 4:=a3 (N (I q6K)) Mg
lemma Mh:U 1690 du 4:=a3 (O (G q6K)) H7
lemma nO:U pd du 4:=a3 (N (G q6K)) Mh
lemma H8:U sg dt 4:=a3 (O (H q6L)) nO
lemma Dv:U xv dz 4:=a3 (N (H q6L)) H8
lemma Mi:U ni du 4:=e0 (N (F q7Y)) a6 (G (H q9))
lemma nP:U sh dy 4:=a3 (O (F q6L)) Mi
lemma Dw:U ng dw 4:=a3 (N (F q6L)) nP
lemma Dx:U va dy 4:=a3 (O (I q6L)) Dw
lemma Mj:U tm dy 4:=a3 (N (I q6L)) Dx
lemma Dy:U tm eb 4:=a3 (O (G q6L)) Mj
lemma Mk:U pc eb 4:=a3 (N (G q6L)) Dy
lemma H9:U pc dt 4:=a3 (O (H q6M)) Mk
lemma nQ:U wc dt 4:=a3 (N (H q6M)) H9
lemma I0:U 2275 ea 4:=a3 (O (F q6M)) nQ
lemma Ml:U sh dt 4:=a3 (N (F q6M)) I0
lemma Mm:U zp dz 4:=a3 (O (I q6M)) Ml
lemma nR:U xe dy 4:=e0 (O (I q7Y)) a6 (H (F q9))
lemma V1:U ah7 dt 4:=a3 (N (I q6M)) nR
lemma Dz:U 2405 dt 4:=a3 (O (G q6M)) V1
lemma V2:U 845 dt 4:=a3 (N (G q6M)) Dz
lemma Ea:U 1820 dz 4:=a3 (O (H q6N)) V2
lemma Eb:U 1820 du 4:=a3 (N (H q6N)) Ea
lemma Ec:U yc du 4:=a3 (O (F q6N)) Eb
lemma nS:U al8 dz 4:=a3 (N (F q6N)) Ec
lemma nT:U tw ed 4:=a3 (O (I q6N)) nS
lemma nU:U tw ec 4:=a3 (N (I q6N)) nT
lemma Mn:U ah3 ed 4:=a3 (O (G q6N)) nU
lemma D9:U ru ea 4:=a3 (N (G q6N)) Mn
lemma C0:U ko ei 7:=e0 (N (I q7Y)) (E (b8 q6t V2) (E (b8 q6u D9) a6)) (F (F q9))
lemma Mo:U tv es 7:=a3 (O (F q8a)) C0
lemma nV:U kr ec 6:=e0 (O (G q7Y)) a6 (I (F q9))
lemma nW:U oe ec 6:=a3 (N (F q8a)) nV
lemma V3:U lf du 6:=a3 (O (I q8a)) nW
lemma nX:U ah5 ec 6:=a3 (N (I q8a)) V3
lemma nY:U rd dw 6:=a3 (O (G q8a)) nX
lemma Ed:U jv dw 6:=a3 (N (G q8a)) nY
lemma V4:U lm dw 6:=a3 (O (H q7s)) Ed
lemma Ee:U lm ed 6:=a3 (N (H q7s)) V4
lemma nZ:U tu ed 6:=a3 (O (F q7s)) Ee
lemma oA:U ri es 7:=e0 (N (G q7Y)) (E (b8 q5x Dv) (E (b8 q5x Mm) a6)) (G (F q9))
lemma oB:U nf ef 5:=e0 (O (H q7Z)) a6 (H (I q9))
lemma V5:U ob ef 5:=a3 (O (I q7s)) oB
lemma Mp:U rf eh 5:=a3 (N (I q7s)) V5
lemma Mq:U km eg 7:=a3 (O (G q7s)) (e0 (N (H q7Z)) (E Mp a6) (F (I q9)))
lemma Ef:U mj ef 7:=a3 (N (G q7s)) Mq
lemma Eg:U vl du 4:=a3 (N (H q6v)) Dx
lemma Mr:U pa du 7:=e0 (O (F q7Z)) (E V3 (E Mi (E Eg a6))) (I (I q9))
lemma oC:U mh dz 7:=a3 (O (F q6v)) Mr
lemma Ms:U lv dz 7:=a3 (N (F q6v)) oC
lemma Eh:U xu dz 7:=a3 (O (I q6v)) Ms
set_option maxHeartbeats 0 in
lemma qbs:a7 wk 65043434001 1494222188 gf it 0x249249649e79a6 12 [] nJ es=AC:=by decide +kernel
lemma oD:U wk es 12:=e0 (N (F q7Z)) (E (a8 3055 N4) (E (a8 3055 Mf) (E (b8 q5x Dv) (E (b8 q5x Mm) (E Mo (E (b8 (N (I q6v)) nZ) (E oA (E (a3 (O (H q6v)) Ef) (E (b8 q5x Eh) a6))))))))) qbs
lemma Mt:U nh ef 7:=a3 (N (G q6v)) Ef
lemma Ei:U 2275 dy 4:=a3 (O (H q6O)) H7
lemma oE:U 9175075 dy 4:=a3 (N (H q6O)) Ei
lemma Ej:U tn du 4:=a3 (O (F q6O)) oE
lemma oF:U se du 7:=e0 (O (I q7Z)) (E (a8 3583 N8) (E (a8 3583 Na) (E Ej a6))) (G (I q9))
lemma Ek:U kd ed 7:=a3 (N (F q6O)) oF
lemma El:U kp dx 7:=a3 (O (I q6O)) Ek
lemma Mu:U vw dx 7:=a3 (N (I q6O)) El
lemma N5:c5 tk 5:=d5 (a3 (O (G q6O)) (a9 D8))
lemma Em:c5 yv 5:=d5 (a3 (N (G q6O)) (a9 N5))
lemma Mv:c5 ag7 4:=m6 (N (I q7Z)) a6 (H (G q9))
lemma N6:c5 yg 4:=d5 (a3 (O (H q6P)) (a9 Mv))
lemma En:c5 ag6 4:=d5 (a3 (N (H q6P)) (a9 N6))
lemma V6:c5 xg 4:=d5 (a3 (O (F q6P)) (a9 En))
lemma oG:c5 ob 4:=d5 (a3 (N (F q6P)) (a9 V6))
lemma Eo:c5 ow 4:=d5 (a3 (O (I q6P)) (a9 oG))
lemma V7:c5 nf 4:=d5 (a3 (N (I q6P)) (a9 Eo))
lemma Mw:c5 xd 4:=d5 (a3 (O (G q6P)) (a9 V7))
lemma Mx:c5 ri 5:=d5 (a3 (N (G q6P)) (a9 Er))
lemma My:c5 uw 6:=m6 (O (G q7Z)) (E Mx a6) (F (G q9))
lemma N7:c5 rn 6:=d5 (a3 (O (H q6Q)) (a9 My))
lemma oH:c5 al3 6:=d5 (a3 (O (F q6Q)) (a9 (d5 (a3 (N (H q6Q)) (a9 N7)))))
lemma oI:c5 ab8 6:=d5 (a3 (N (F q6Q)) (a9 oH))
lemma oJ:c5 ab9 6:=d5 (a3 (O (I q6Q)) (a9 oI))
lemma Mz:c5 po 6:=d5 (a3 (N (I q6Q)) (a9 oJ))
lemma V8:c5 md 5:=m6 (N (G q7Z)) a6 (I (G q9))
lemma I1:c5 ry 5:=d5 (a3 (O (G q6Q)) (a9 V8))
lemma fU:c5 6817434 5:=d5 (a3 (N (G q6Q)) (a9 I1))
lemma Ih:c5 zo 5:=d5 (a3 (O (H q6R)) (a9 fU))
lemma fV:c5 al7 5:=d5 (a3 (N (H q6R)) (a9 Ih))
lemma Ii:c5 ro 5:=d5 (a3 (O (F q6R)) (a9 fV))
set_option maxHeartbeats 0 in
lemma q3l:a7 rl 53700067347 1074343968 ic ij 0x8a28a38a1862 8 [] Vs a5=AC:=by decide +kernel
lemma Q7:c5 rl 8:=m6 (O (H q80)) (E B9 (E Mz (E oJ (E N5 (E Mw (E H6 (E Em (E Ii a6)))))))) q3l
lemma An:U rx dy 4:=a3 (N (F q6R)) Mm
lemma Q8:U rx dt 4:=a3 (O (I q6R)) An
lemma Q9:U xi dz 4:=a3 (N (I q6R)) Q8
lemma G2:U mu dz 4:=a3 (O (G q6R)) Q9
lemma L2:U mt dz 4:=a3 (N (G q6R)) G2
lemma fW:U ou dz 4:=a3 (O (H q8b)) L2
lemma Ao:U yw dx 4:=a3 (N (H q8b)) H8
lemma fX:U kx dx 7:=a3 (O (I q8b)) El
lemma Ap:c5 s8 3:=m6 (N (H q80)) a6 (H (H r3))
lemma Aq:c5 yz 3:=d5 (a3 (N (I q8b)) (a9 Ap))
lemma Ar:c5 vi 3:=d5 (a3 (O (G q8b)) (a9 Aq))
lemma As:c5 vd 3:=d5 (a3 (N (G q8b)) (a9 Ar))
lemma D5:c5 oz 3:=d5 (a3 (O (H q6S)) (a9 As))
lemma fY:c5 kn 5:=d5 (a3 (N (H q6S)) (a9 Eq))
lemma Ij:c5 ao1 3:=d5 (a3 (O (F q6S)) (a9 Ar))
lemma At:c5 ah0 3:=d5 (a3 (N (F q6S)) (a9 Ij))
lemma L4:c5 km 6:=m6 (O (F q80)) (E fY (E At a6)) (F (H r3))
lemma Ik:c5 sn 6:=d5 (a3 (O (I q6S)) (a9 L4))
lemma Il:c5 re 6:=d5 (a3 (N (I q6S)) (a9 Ik))
lemma Im:c5 nd 6:=d5 (a3 (O (G q6S)) (a9 Il))
lemma R0:c5 mj 6:=d5 (a3 (N (G q6S)) (a9 Im))
lemma R1:c5 nh 6:=d5 (a3 (O (H q6k)) (a9 R0))
set_option maxHeartbeats 0 in
lemma q3m:a7 iz wq yr gj iv 0x218a28e4966 10 [fx] Vx eo=AC:=by decide +kernel
lemma R2:c5 s5 8:=d5 (a3 (N (F q6k)) (a9 Q7))
lemma Au:U ng dz 4:=a3 (O (I q6k)) L2
lemma fZ:U oc dz 4:=a3 (N (I q6k)) Au
lemma G3:U sj du 4:=a3 (O (G q6k)) fZ
lemma Av:U ra du 4:=a3 (N (G q6k)) G3
lemma gA:c5 ab5 6:=d5 (a3 (O (H q6T)) (a9 N7))
lemma gB:c5 ad7 6:=d5 (a3 (N (H q6T)) (a9 gA))
lemma In:U ji du 8:=e0 (O (I q80)) (E Av (E G3 (E (a8 3583 gB) (E (e0 (N (F q80)) (E G3 (E Av a6)) (G (H r3))) a6)))) (H (F r3))
lemma R3:U oc dw 4:=a3 (O (F q6T)) Dw
lemma Io:U xl dv 4:=a3 (N (F q6T)) R3
lemma R4:U lc dv 4:=a3 (O (I q6T)) Io
lemma Ip:U kn dv 6:=e0 (N (I q80)) (E R4 a6) (F (F r3))
lemma Iq:U jq dv 6:=a3 (N (I q6T)) Ip
lemma gC:U nt ed 6:=a3 (O (G q6T)) Iq
lemma gD:U nr ed 6:=a3 (N (G q6T)) gC
lemma Aw:U nr du 6:=a3 (O (H q8c)) gD
lemma Ir:U re du 7:=e0 (O (G q80)) (E Aw (E G3 a6)) (I (F r3))
lemma Is:U la dw 7:=a3 (N (H q8c)) Ir
lemma R5:U jr dw 7:=a3 (O (F q8c)) Is
lemma gE:U nd du 7:=a3 (N (F q8c)) R5
lemma R6:U yu ea 4:=a3 (O (I q8c)) Io
lemma It:U an7 ea 4:=a3 (N (I q8c)) R6
lemma Ax:U md em 7:=e0 (N (G q80)) (E (b8 q6w I0) (E (b8 q6w It) (E (b8 q8d Dy) a6))) (G (F r3))
lemma Ay:U md ex 7:=a3 (O (H q6U)) Ax
lemma gF:U af7 el 7:=a3 (N (H q6U)) Ay
lemma Az:U ku en 7:=a3 (O (I q6U)) oA
lemma gG:U kv ew 7:=a3 (N (I q6U)) Az
lemma Iu:U pt dy 4:=a3 (O (G q6U)) Mg
lemma Iv:U uq dy 4:=a3 (N (G q6U)) An
lemma L5:U sp du 4:=a3 (O (H q6V)) An
lemma Iw:U mx dy 4:=a3 (N (H q6V)) L5
lemma gH:U an9 eb 4:=e0 (O (H q81)) a6 (H (G r3))
lemma gI:U 200753 dy 4:=a3 (N (F q6V)) gH
lemma gJ:U 1625 du 4:=a3 (O (I q6V)) gI
lemma Ix:U aa0 dw 4:=a3 (N (I q6V)) gJ
lemma R7:U vs dt 4:=a3 (O (G q6V)) Ix
lemma Iy:U ku dt 6:=e0 (N (H q81)) (E H8 (E R7 (E Ml a6))) (F (G r3))
lemma Ba:U ks dw 6:=a3 (N (G q6V)) Iy
lemma Bb:U jk dy 6:=a3 (O (H q53)) Ba
lemma Iz:U kv dy 6:=a3 (N (H q53)) Bb
lemma gK:U im dy 9:=h6 (c4 fq (O q54) (b5 (b4 q65 (G (H q5G))) (E (a3 (O (F q6U)) gF) a6) (H (I r3))) (c0 q7t (c4 fw q8t (b5 (b4 q65 (H (F q5G))) (E (a3 (N (F q6U)) Ax) a6) (F (I r3))) (c0 q6x (c4 4032 (O (I q53)) (b5 (b4 q65 (F (F q5G))) (E Ay a6) (I (I r3))) (c0 (N (I q53)) (c4 63 q8u (b5 (b4 q65 (I (F q5G))) (E gG a6) (G (I r3))) (c0 (N (F q53)) (b5 (b4 q65 (G (F q5G))) (E Ei (E Iv (E Iw (E (a3 (O (F q6V)) L5) (E Iu (E Iz a6)))))) (I (G r3)))))))))))
lemma Bc:U mz du 9:=a3 (O (F q6W)) gK
lemma Ja:U iz eb 10:=a3 (N (F q6W)) (e0 (O (F q81)) (E (a8 3583 N8) (E Bc (E (a8 3583 R2) (E Av (E G3 (E gE (E In a6))))))) (G (G r3)))
lemma R8:U oh dy 6:=a3 (N (I q6W)) Bb
lemma gL:U ui dy 4:=a3 (O (G q6W)) Dx
lemma q3n:a7 kp 8784003 536672 ia ij 0x8e38618e38e3 8 [] Wl dy=AC:=by decide +kernel
lemma Bd:U kp dy 8:=e0 (N (F q81)) (E gL (E An (E Iv (E Mj (E R8 (E (a3 (N (G q6W)) R8) (E oE (E Ei a6)))))))) q3n
lemma Be:U xy dx 4:=a3 (N (H q5y)) H8
lemma Bf:U ou dx 4:=a3 (O (F q5y)) Be
lemma Bg:c5 sw 5:=m6 (O (I q81)) a6 (F (H r4))
lemma gM:c5 ae5 6:=d5 (a3 (N (F q5y)) (a9 Im))
lemma G4:c5 jr 6:=d5 (a3 (O (I q5y)) (a9 gM))
lemma Bh:c5 la 6:=d5 (a3 (N (I q5y)) (a9 G4))
lemma gN:c5 wr 7:=m6 (N (I q81)) (E Bg (E Bh (E N7 a6))) (I (H r4))
lemma Jb:c5 wp 7:=d5 (a3 (O (G q5y)) (a9 gN))
set_option maxHeartbeats 0 in
lemma q3o:a7 iz wq yr gj iq 0x9a29649248a2963 10 [fv,ft,fx,gb] Wp dx=AC:=by decide +kernel
lemma Bi:U iz dx 10:=h6 (c4 fx q7u (b5 (b4 q7v (H (H q5G))) (E (a8 3067 Q7) (E Mt (E (b8 q8e Mu) (E (b8 q7w fW) (E (a8 3067 B9) (E (a8 3067 D8) (E (a8 3067 Em) (E (b8 q8e Ao) a6)))))))) (G (G q9))) (c0 q8v (c4 fv q7x (b5 (b4 q7v (I (H q5G))) (E (a8 4027 D5) (E (b8 q4B Q8) (E (a8 4027 B9) (E (a8 4027 R1) (E (b8 q7y fX) (E (b8 q7y El) (E (e0 (b4 q8w (F (H q5G))) (E (a8 4027 B9) (E (a8 4027 D5) (E (a8 4027 D8) a6))) (I (H r3))) a6))))))) q3m) (c0 (O (I q52)) (c4 ft q7z (m7 [fv,fx] (b8 q8x Ja)) (c0 (O (F q52)) (c4 gb q8y (b5 (b4 q7v (H (I q5G))) (E (b8 q7A Bd) a6) (H (H r4))) (c0 (O (H q52)) (b5 (b4 q7v (F (I q5G))) (E (a8 4091 R1) (E (a8 4091 Mw) (E fX (E (a8 4091 Jb) (E (a8 4091 B9) (E (a8 4091 H6) (E (a8 4091 Em) (E Bf (E Mu (E (a8 4091 D5) a6)))))))))) q3o)))))))))
lemma Bj:U 845 du 4:=a3 (N (G q52)) Eb
lemma R9:U vu du 4:=a3 (O (H q6X)) Ec
lemma Jc:U nm du 6:=e0 (O (G q81)) (E Bj (E R9 a6)) (G (H r4))
lemma Jd:U nm dt 6:=a3 (N (H q6X)) Jc
lemma gO:U vt dz 6:=a3 (O (F q6X)) Jd
lemma gP:U ow ef 5:=a3 (N (F q6X)) V5
lemma gQ:U ta ef 7:=a3 (O (I q6X)) Mt
lemma Bk:U jr ef 7:=a3 (N (I q6X)) gQ
lemma gR:U ml ef 7:=a3 (O (G q6X)) Bk
set_option maxHeartbeats 0 in
lemma q3p:a7 lz jo ai1 jm ib 0x22922923 10 [] Wr ef=AC:=by decide +kernel
lemma gS:U ks ec 6:=a3 (O (H q5u)) Ba
lemma Je:U kk ec 6:=a3 (N (H q5u)) gS
lemma S2:U s7 dz 4:=a3 (O (I q5u)) G2
set_option maxHeartbeats 0 in
lemma q3q:a7 gg jo kt gc gn 0x9248a4922 9 [63,4032,fr,fq] Wu dz=AC:=by decide +kernel
lemma G5:U so dz 4:=a3 (N (G q5u)) H9
lemma Jf:U mm dw 4:=a3 (O (H q4N)) G5
lemma Jg:U ky eu 8:=e0 (N (G q81)) (E (b8 q5n Jf) (E (b8 q5n Dw) a6)) (I (F r4))
lemma Jh:U ky ek 8:=a3 (O (F q4N)) Jg
lemma Bl:U gg dz 9:=h6 (c4 4032 q7B (b5 (b4 q5b (G (I q5G))) (E (a3 (N (G q6X)) C0) a6) (H (F r4))) (c0 q8z (c4 fr q8A (b5 (b4 q5b (G (G q5G))) (E Mo a6) (H (I r4))) (c0 q8B (c4 fq q7C (b5 (b4 q5b (I (G q5G))) (E Jh a6) (G (F r4))) (c0 (O (I q4N)) (c4 63 q8C (b5 (b4 q5b (H (G q5G))) (E (b8 (O (F q5u)) Ea) (E (b8 q7D gS) (E (b8 q7D Je) (E (b8 q7D nU) (E (b8 (O (F q5u)) Au) a6))))) (F (F r4))) (c0 (O (G q5u)) (b5 (b4 q5b (F (G q5G))) (E (a8 3071 gM) (E Au (E S2 (E (a8 3071 Im) (E nS (E Ea a6)))))) q3q)))))))))
lemma gT:U lz dz 10:=h6 (c4 gi (N (H q5k)) (b5 (b4 q8D (I (I q5G))) (E (b8 q7w gO) (E V5 (E Ef (E gP (E gR a6))))) q3p) (c0 q66 (b5 (b4 q8D (H (H q5H))) (E Bl a6) (F (I r4)))))
lemma Ji:U ac4 eh 5:=a3 (N (F q5k)) gP
set_option maxHeartbeats 0 in
lemma q3r:a7 oa 2359939 569416 kc 32 34 8 [] Wz eh=AC:=by decide +kernel
lemma Jj:U oa eh 8:=e0 (O (H q82)) (E Ji a6) q3r
lemma Jk:U we ef 8:=a3 (O (I q5k)) Jj
lemma Jl:U la eg 7:=a3 (N (I q5k)) Bk
lemma gU:U od eg 7:=a3 (O (G q5k)) Jl
set_option maxHeartbeats 0 in
lemma q3s:a7 si yj 152629568 ic 2080 2145 9 [] Xa eg=AC:=by decide +kernel
lemma Jm:U si eg 9:=e0 (N (H q82)) (E (b8 q7E Ir) (E (a3 (N (G q5k)) gU) a6)) q3s
lemma Bm:U lr dt 6:=a3 (O (F q67)) V3
lemma gV:U am4 dz 6:=a3 (N (F q67)) Bm
set_option maxHeartbeats 0 in
lemma q3t:a7 ae2 23727440000 1360622912 gj jb 0x8a28e2 10 [] Xb ef=AC:=by decide +kernel
lemma gW:U lw dx 10:=a3 (O (I q67)) Bi
abbrev Vq:=l5 d0 iy Xc ef
abbrev q3f:=u7 d0 iy lg ga gn
abbrev q4i:List g9:=[⟨0,BO 0x8e39258e3 (g3 Vq),Vq⟩]
lemma q3u:q4i.all (q3f 14)=AC:=by decide +kernel
lemma Bn:U ni dw 4:=a3 (N (I q67)) R3
lemma gX:U pu eu 8:=e0 (N (F q82)) (E (b8 q5n Dw) (E (b8 q5n R3) (E (b8 q5n Bn) a6))) (G (I r4))
lemma gY:U ae4 ek 8:=a3 (O (G q67)) gX
lemma gZ:U mi ek 8:=a3 (N (G q67)) gY
lemma hD:U lv ek 8:=a3 (O (H q4A)) gZ
lemma q3v:a7 pm ab0 ye gc ib 0x21865961 10 [] Xf ek=AC:=by decide +kernel
lemma hE:U pm ek 10:=e0 (O (I q82)) (E Jh (E (b8 q8E G2) (E (b8 q8E L2) (E gZ (E hD a6))))) q3v
lemma Bo:U ph du 4:=a3 (O (F q4A)) L5
lemma Bp:U py du 4:=a3 (N (F q4A)) Ej
set_option maxHeartbeats 0 in
lemma q3w:a7 jt 15034744835 1075314700 ia iv 0x24924921922 9 [] Xi el=AC:=by decide +kernel
lemma Jn:U jt el 9:=e0 (O (G q82)) (E (b8 q8F Ip) (E (b8 q5o Bo) (E gF (E (b8 q8F Io) (E (b8 q8F R4) (E (b8 q5o Eg) (E (b8 q5o Bp) a6))))))) q3w
lemma Bq:U kp ex 9:=a3 (O (G q4A)) Jn
lemma hH:U ak8 fl 9:=a3 (N (G q4A)) Bq
lemma hI:U kr dt 6:=a3 (O (H q6Y)) Bm
lemma Br:U oe dt 6:=a3 (N (H q6Y)) hI
lemma Jo:U pe dt 6:=a3 (O (F q6Y)) Br
lemma Jp:U nj dt 6:=a3 (N (F q6Y)) Jo
lemma Jq:U 2665 dt 4:=a3 (O (I q6Y)) R7
lemma Jr:U uq ea 4:=a3 (N (I q6Y)) Bf
lemma hJ:U sp ea 4:=a3 (O (G q6Y)) Jr
set_option maxHeartbeats 0 in
lemma q3x:a7 zu 614730241 152043884 gk it 0x259638e5966962 10 [] Xk ei=AC:=by decide +kernel
lemma hM:U zu ei 10:=e0 (N (G q82)) (E C0 (E (b8 q6t Jq) (E (a8 4029 s0) (E (b8 q6u Jr) (E (b8 q6u hJ) (E (b8 q6t Jo) (E (b8 q6t Jp) (E (b8 q6t Dz) (E (b8 q6u D9) a6))))))))) q3x
lemma Js:U ui eb 4:=a3 (O (H q6Z)) Dy
lemma Jt:U oh em 6:=e0 (O (H q83)) (E (b8 q8d Js) (E (b8 q6w I0) a6)) (H (H r5))
lemma hP:U wc ea 4:=a3 (O (F q6Z)) H7
set_option maxHeartbeats 0 in
lemma q3y:a7 kp 8784003 536672 ia ij 0x924864924922 9 [] Xn em=AC:=by decide +kernel
lemma S3:U kp em 9:=e0 (N (H q83)) (E Jt (E (b8 q6w I0) (E (b8 q8d Js) (E (b8 q6w It) (E (b8 q8d Dy) (E Ax (E (b8 q6w (a3 (N (H q6Z)) D9)) (E (b8 q6w hP) a6)))))))) q3y
lemma Bs:U kd ej 9:=a3 (N (F q6Z)) S3
lemma hQ:U am0 fi 9:=a3 (O (I q6Z)) Bs
lemma hU:U al4 dt 4:=a3 (N (I q6Z)) Bj
lemma Bt:U yh dt 4:=a3 (O (G q6Z)) hU
lemma Bu:U lq dt 8:=e0 (O (F q83)) (E Bt (E V2 (E Dz (E hU (E Jo (E Jp a6)))))) (I (H r5))
lemma hV:U rq ed 8:=a3 (N (G q6Z)) Bu
lemma S4:U jq dt 6:=a3 (O (H q70)) Iy
lemma S5:U mx dt 4:=a3 (N (H q70)) Q8
lemma Bv:U pr dt 4:=a3 (O (F q70)) H8
lemma Bw:U nt dt 6:=a3 (N (F q70)) Aw
lemma hW:U pk dt 6:=a3 (O (I q70)) Bw
lemma hZ:U an2 dw 4:=a3 (N (I q70)) Iu
lemma iA:U sd dw 4:=a3 (O (G q70)) hZ
lemma iB:U sd dt 4:=a3 (N (G q70)) iA
lemma iC:U 3250 dz 4:=a3 (O (H q71)) Dv
lemma iD:U pt dt 4:=a3 (N (H q71)) iC
lemma iE:U ad0 dt 4:=a3 (O (F q71)) H8
lemma S6:U lx dt 8:=e0 (N (F q83)) (E S4 (E S5 (E Bv (E hW (E iB (E iD (E iE a6))))))) (H (F r5))
lemma L6:U jt dt 8:=a3 (N (F q71)) S6
lemma Ju:U kd ee 8:=a3 (O (I q71)) L6
lemma iF:U jv ed 6:=a3 (N (I q71)) Ee
lemma iG:U lf ee 6:=a3 (O (G q71)) iF
lemma G6:c5 wg 4:=d5 (a3 (N (G q71)) (a9 N6))
lemma Jv:c5 ao2 4:=d5 (a3 (O (H q72)) (a9 G6))
lemma iH:c5 aj7 6:=m6 (O (I q83)) (E V8 (E Mv (E Jv a6))) (F (F r5))
lemma S7:c5 uz 6:=d5 (a3 (N (H q72)) (a9 iH))
lemma iI:U vq ed 8:=a3 (O (I q72)) (a3 (N (F q72)) Bd)
lemma L7:U lx dv 8:=a3 (N (I q72)) iI
lemma Jw:U zz ed 8:=a3 (O (G q72)) L7
lemma iJ:U se ee 8:=a3 (N (G q72)) Jw
lemma Bx:U vk eb 8:=a3 (O (H q73)) iJ
lemma Jx:U kd eb 8:=a3 (N (H q73)) Bx
lemma iK:U ry fb 7:=a3 (N (F q73)) Ay
lemma iL:U ko ev 7:=a3 (O (I q73)) C0
lemma Jy:U ma dt 6:=a3 (O (G q73)) V4
lemma S8:U kf dt 6:=a3 (N (G q73)) Bm
set_option maxHeartbeats 0 in
lemma q3z:a7 ju af4 ai6 ia jb 0x8638e1 8 [4032,fr] Ya dt=AC:=by decide +kernel
lemma G7:U ju dt 8:=h6 (c4 fr q8G (b5 (b4 q8H (F (G q5H))) (E (a3 (N (I q73)) C0) a6) (G (I r5))) (c0 q4n (c4 4032 (O q8I) (b5 (b4 q8H (I (G q5H))) (E C0 a6) (H (G r5))) (c0 (N q8I) (b5 (b4 q8H (G (G q5H))) (E S8 (E Bt (E V2 (E Jy a6)))) q3z)))))
lemma By:U rq dw 8:=a3 (O (I q5W)) G7
lemma G8:c5 nj 5:=m6 (N (I q83)) (E s0 a6) (I (G r5))
lemma G9:c5 nq 5:=d5 (a3 (O (G q5W)) (a9 G8))
lemma A4:c5 ki 5:=d5 (a3 (N (G q5W)) (a9 G9))
lemma L8:c5 kr 5:=d5 (a3 (O (H q74)) (a9 A4))
lemma H0:c5 pp 5:=d5 (a3 (N (H q74)) (a9 L8))
lemma y6:c5 oe 5:=d5 (a3 (O (F q74)) (a9 H0))
lemma H1:c5 uk 5:=d5 (a3 (N (F q74)) (a9 y6))
lemma Jz:c5 zm 5:=d5 (a3 (O (I q74)) (a9 H1))
lemma S9:c5 pe 5:=d5 (a3 (N (I q74)) (a9 Jz))
lemma iM:c5 rd 5:=d5 (a3 (O (G q74)) (a9 S9))
lemma B7:c5 jv 5:=d5 (a3 (N (G q74)) (a9 iM))
lemma H2:c5 lr 5:=d5 (a3 (O (H q6l)) (a9 B7))
lemma H3:c5 kf 5:=d5 (a3 (N (H q6l)) (a9 H0))
lemma D6:c5 ln 7:=m6 (O (G q83)) (E B7 (E fY (E I2 (E H3 a6)))) (G (G r5))
lemma Ka:c5 L3 7:=d5 (a3 (O (F q6l)) (a9 D6))
lemma L9:c5 tx 7:=d5 (a3 (N (F q6l)) (a9 Ka))
set_option maxHeartbeats 0 in
lemma q3A:a7 gp mg nn gk ij 0x8649228e38e3 9 [fv,ft,fs,fu] Ye ec=AC:=by decide +kernel
lemma iN:U gp ec 9:=h6 (c4 ft (O (F q5X)) (b5 (b4 q4v (I (I q5H))) (E (b8 (O (F q73)) Jx) a6) (H (I r5))) (c0 q7F (c4 fv (O (H q5X)) (b5 (b4 q4v (G (I q5H))) (E iK a6) (F (I r5))) (c0 (N (H q5X)) (c4 fu (O (G q6l)) (b5 (b4 q4v (H (G q5H))) (E iL a6) (I (I r5))) (c0 q8J (c4 fs (O (I q6l)) (b5 (b4 q4v (H (H q5I))) (E (b8 (N (I q5W)) By) a6) (F (G r5))) (c0 (N (I q6l)) (b5 (b4 q4v (F (H q5I))) (E (a8 4094 B7) (E (a8 4094 H2) (E (a8 4094 N8) (E (a8 4094 I1) (E (a8 4094 S7) (E (a8 4094 N6) (E (a8 4094 G6) (E (a8 4094 L9) a6)))))))) q3A)))))))))
lemma iO:U gp ea 9:=a3 (O (I q5X)) iN
lemma Kb:c5 L0 7:=d5 (a3 (N (I q5X)) (a9 D6))
lemma M0:c5 ld 7:=d5 (a3 (O (G q5X)) (a9 Kb))
lemma iP:U 3670030 du 4:=a3 (N (G q5X)) Eb
lemma T0:U nl du 4:=a3 (O (H qbt)) Mh
lemma iQ:c5 lf 5:=d5 (a3 (N (H qbt)) (a9 H2))
lemma iR:c5 rr 5:=d5 (a3 (O (F qbt)) (a9 W1))
set_option maxHeartbeats 0 in
lemma q3B:a7 gp mg nn gk tg 0x8a49239238e38e3861 9 [63,4032,fw,fr,fv,ft,fs,fu] Yj a5=AC:=by decide +kernel
lemma Kc:c5 gp 9:=d5 (h6 (c4 fr q5p (b5 (b4 q4v (G (F q5H))) (E hV (E Ek (E gC (E gD (E Mn a6))))) (G (H r5))) (c0 q4n (c4 fw q68 (b5 (b4 q4v (F (I q5H))) (E Ju (E (e0 (b4 q4v (H (I q5H))) (E (a8 4087 S7) (E (a3 (O (F q72)) iG) (E iG (E Ju a6)))) (I (F r5))) a6)) (G (F r5))) (c0 q8K (c4 4032 q6y (m7 [fw,fr] iO) (c0 (O (G qbu)) (c4 63 q5q (m7 [4032,fw,fr] iN) (c0 (O (I qbu)) (c4 ft q5g (b5 (b4 q4v (I (H q5I))) (E Jx a6) (O (H u0))) (c0 (O (F qbu)) (c4 fs q55 (b5 (b4 q4v (G (H q5I))) (E By a6) (O (N (H u0)))) (c0 (O (H qbu)) (c4 fv q4Z (b5 (b4 q4v (H (F q5I))) (E (a8 4031 M0) (E (a8 4031 L9) (E Bw (E (a8 4031 B7) (E (a8 4031 I1) (E H9 (E V2 (E nQ (E Bt a6))))))))) (N (N (H u0)))) (c0 (O (G qbt)) (c4 fu q4T (b5 (b4 q4v (F (F q5I))) (E (a8 3583 M0) (E (a8 3583 L9) (E V3 (E (a8 3583 B7) (E (a8 3583 N8) (E (a8 3583 I1) (E H7 (E L5 (E G3 (E Bj (E T0 (E R9 (E Ej (E iP a6)))))))))))))) (H (F u0))) (c0 (O (I qbt)) (b5 (b4 q4v (I (F q5I))) (E (a9 L9) (E (a9 M0) (E (a9 B7) (E (a9 I1) (E (a9 N8) (E (a9 iQ) (E (a9 iR) (E (a9 N6) (E (a9 H2) (E (a9 Jv) (E (a9 G6) (E (a9 S7) a6)))))))))))) q3B))))))))))))))))))
lemma Bz:c5 ya 9:=d5 (a3 (O (F q4H)) (a9 Kc))
lemma T1:U tb dz 4:=a3 (N (F q4H)) H9
lemma iS:U al0 dz 4:=a3 (O (I q4H)) Dv
lemma Kd:U nq dt 6:=a3 (O (G q4H)) Jp
lemma iT:U ak9 dz 6:=a3 (N (G q4H)) Kd
lemma Ke:U np dz 8:=a3 (O (F q5w)) Bu
lemma q3C:a7 jw ac3 aj1 gk ib 0x228e38a1 8 [] Yk du=AC:=by decide +kernel
lemma iU:U jw du 8:=e0 (N (G q83)) (E (a8 3583 L4) (E (a8 3583 L8) (E Bo (E (a8 3583 En) (E (a8 3583 Bg) a6))))) q3C
lemma iV:U lk ed 10:=a3 (O (I q5w)) Bi
lemma Ca:U ox dv 4:=a3 (N (I q5w)) R4
lemma T2:U s9 dv 4:=a3 (O (G q5w)) Ca
lemma Kf:U ny dv 4:=a3 (N (G q5w)) H9
lemma Cb:U nx dv 7:=e0 (N (H q84)) (E Iq (E T2 (E Kf (E Ca a6)))) (G (F u0))
lemma iW:U po dy 7:=a3 (O (H q5r)) Cb
lemma iX:U ac0 dy 7:=a3 (N (H q5r)) iW
lemma iY:U li dy 9:=e0 (b4 q8w (H (I q5I))) (E Bb (E Iz (E Dx (E iX (E R8 (E gI a6)))))) (H (I u0))
lemma Kg:U ji ee 9:=a3 (O (F q5r)) iY
lemma Cc:c5 oy 5:=d5 (a3 (O (I q5r)) (a9 N4))
lemma iZ:c5 ae6 5:=d5 (a3 (N (I q5r)) (a9 Cc))
lemma T3:c5 kk 5:=d5 (a3 (O (G q5r)) (a9 iZ))
lemma jA:c5 xf 6:=m6 (O (F q84)) (E H3 a6) (I (I u0))
lemma jB:c5 mi 6:=d5 (a3 (N (G q5r)) (a9 jA))
lemma Kh:c5 zw 6:=d5 (a3 (O (H q7G)) (a9 jB))
lemma Ki:c5 ai7 6:=d5 (a3 (N (H q7G)) (a9 Kh))
set_option maxHeartbeats 0 in
lemma q3D:a7 nv ab4 aj4 gk iq 0x9248a28a28a2861 8 [] Yr a5=AC:=by decide +kernel
lemma Cd:c5 nv 8:=m6 (N (F q84)) (E R0 (E (d5 (a3 (O (F q7G)) (a9 Ki))) (E y6 (E B9 (E L8 (E T3 (E (d5 (a3 (O (I q7G)) (a9 T3))) (E (d5 (a3 (N (F q7G)) (a9 Jz))) (E As (E s1 a6)))))))))) q3D
lemma T4:c5 ss 8:=d5 (a3 (N (I q7G)) (a9 Cd))
lemma Ce:U im dz 8:=e0 (b4 q65 (I (I q5I))) (E Q9 (E G2 (E T1 (E G5 a6)))) (G (I u0))
lemma q3E:a7 jp ur wh jy it 0x268a28a69a68e6 11 [fw,fr] Yu er=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3F:a7 jp ur wh jy iq 0x9a69a59648e38a2 11 [4032,fw,fr,fq] Yw dz=AC:=by decide +kernel
lemma Cf:U im ee 9:=a3 (N (H q6m)) gK
lemma jC:a4 ig eo 9 []:=b5 (b4 q56 (I (G q5I))) (E (a3 (O (F q6m)) Jk) a6) (I (G u0))
lemma jD:U 37449 ea 4:=a3 (N (F q6m)) D9
lemma Kj:U 715 ea 4:=a3 (O (I q6m)) I0
lemma Cg:U ti ei 8:=e0 (N (I q84)) (E (b8 q6t Br) (E (b8 q6t Jq) (E (b8 q6u I0) (E (b8 q6u Kj) (E (b8 q6u jD) a6))))) (H (H r6))
lemma jE:c5 we 6:=d5 (a3 (N (I q6m)) (a9 S7))
lemma Kk:c5 mb 6:=d5 (a3 (O (G q6m)) (a9 jE))
lemma T5:c5 oa 6:=d5 (a3 (N (G q6m)) (a9 Kk))
set_option maxHeartbeats 0 in
lemma q3G:a7 ig rb wf gc gn 0x9238e38a2 9 [63,4032,gi,fw] Zb dt=AC:=by decide +kernel
lemma jF:U md ey 7:=a3 (N (H q5z)) Ax
lemma T6:U ig dt 9:=h6 (c4 gi (O (G q5z)) jC (c0 q66 (c4 63 q8L (b5 (b4 q56 (G (G q5I))) (E iK a6) (G (G u0))) (c0 (N (I q5z)) (c4 fw q8M (b5 (b4 q56 (I (H q5J))) (E jF a6) (I (H r6))) (c0 (N (F q5z)) (c4 4032 (O q8I) (b5 (b4 q56 (H (H q5J))) (E Cg a6) (F (H r6))) (c0 (O (H q5z)) (b5 (b4 q56 (F (H q5J))) (E Br (E (a8 4031 T5) (E (a8 4031 D8) (E (a8 4031 N5) (E (a8 4031 V8) (E Jq a6)))))) q3G)))))))))
lemma jG:U js ec 9:=a3 (N (G q5z)) T6
lemma jH:U tq ee 9:=a3 (O (H q75)) jG
lemma Ch:U ii ee 9:=a3 (N (H q75)) jH
lemma jI:U jj ee 10:=e0 (b4 q7H (G (H q5J))) (E Cf (E Ch a6)) (G (H r6))
lemma Kl:U uv ef 8:=e0 (O (G q84)) (E (b8 q8e Ao) (E V5 (E oB a6))) (H (F r6))
set_option maxHeartbeats 0 in
lemma q3H:a7 jj wl yq gj ij 0x864961965961 10 [fw] Zf er=AC:=by decide +kernel
lemma Km:U ut dv 9:=e0 (N (G q84)) (E Ca (E T2 (E Kf (E (a3 (O (H q76)) Ca) (E L7 (E Cb (E (a3 (N (H q76)) Cb) a6))))))) (F (F r6))
lemma Kn:c5 wx 6:=d5 (a3 (N (F q76)) (a9 N7))
lemma jJ:c5 nx 6:=d5 (a3 (O (I q76)) (a9 Kn))
set_option maxHeartbeats 0 in
lemma q3I:a7 jj wl yq gj gn 0x865965963 10 [63,4032,fw,fq] Zi dz=AC:=by decide +kernel
lemma jK:c5 aj8 6:=d5 (a3 (O (F q5c)) (a9 (d5 (a3 (N (H q5c)) (a9 Kh)))))
set_option maxHeartbeats 0 in
lemma q3J:a7 ix sq ud il kq zg 13 [63,4032,fw,fr,fq] Zj dz=AC:=by decide +kernel
lemma jL:U ix dz 13:=h6 (c4 fr q8A (b5 (b4 q69 (I (H q5H))) (E oD a6) (I (I r4))) (c0 q4n (c4 fq q7C (b5 (b4 q69 (G (H q5H))) (E (e0 (N (I q82)) (E hE a6) (H (G r4))) a6) (F (G r4))) (c0 q6z (c4 fw q8N (b5 (b4 q69 (H (F q5H))) (E hH a6) (I (G r4))) (c0 q6A (c4 4032 q7B (b5 (b4 q69 (F (F q5H))) (E (a3 (N (G q6Y)) hM) a6) (G (G r4))) (c0 (O (I q5c)) (c4 63 q8C (b5 (b4 q69 (I (F q5H))) (E hQ a6) (F (H r5))) (c0 (N (F q5c)) (b5 (b4 q69 (G (F q5J))) (E G5 (E (a8 3071 R2) (E Eh (E L2 (E (a8 3071 Bz) (E Bl (E gV (E T1 (E iS (E fZ (E (a3 (N (I q4H)) H7) (E (a3 (O (H q5w)) iT) (E (a3 (N (H q5w)) S6) (E Ke (E (a3 (N (F q5w)) iU) (E (e0 (O (H q84)) (E G2 (E L2 (E S2 (E Ke (E Ms (E Au a6)))))) (F (F u0))) (E (h6 (c4 fr q8A (b5 (b4 q6B (G (F q5I))) (E (b8 (N (I q6v)) iV) a6) (I (F u0))) (c0 q4n (c4 fw q8N (b5 (b4 q6B (F (I q5I))) (E (b8 (N (F q5r)) Kg) a6) (F (I u0))) (c0 q8K (c4 4032 q7B (b5 (b4 q6B (G (I q5I))) (E (b8 q4k S2) (E (b8 q4k Eh) (E (b8 q4k iS) (E (b8 q4k iC) (E (b8 q4k G5) (E (a8 3069 T4) (E (b8 q4k Ce) (E (e0 (O (I q84)) (E (b8 q4k T1) a6) (H (G u0))) (E (b8 q4k Q9) a6))))))))) q3E) (c0 (O (G qbu)) (c4 fq q7C (b5 (b4 q6B (H (G q5I))) (E hD a6) (F (G u0))) (c0 (N (G q7G)) (b5 (b4 q6B (F (G q5I))) (E (a8 3071 R2) (E Ce (E Ms (E Eh (E (a8 3071 gB) (E (a8 3071 Cc) (E (a8 3071 Ih) (E S2 (E L2 (E G5 a6)))))))))) q3F)))))))))) (E (h6 (c4 fw q8N (m7 [] (b8 (N (F q5r)) jI)) (c0 (O (H q5c)) (c4 4032 q7B (b5 (b4 q7H (H (F q5J))) (E (b8 q4k Ce) (E (b8 q4k G5) (E (b8 q4k (a3 (O (F q75)) Ea)) (E (b8 q4k Q9) (E (a3 (N (F q75)) Kl) (E (b8 q4k (a3 (O (I q75)) Dz)) (E (a3 (N (I q75)) V5) (E (a3 (O (G q75)) Kl) a6)))))))) q3H) (c0 (N (G q76)) (c4 63 q8C (m7 [4032,fw] (b8 q7D (a3 (N (G q75)) jI))) (c0 (O (G q76)) (c4 fq q7C (b5 (b4 q7H (F (F q5J))) (E (b8 (O (F q76)) Km) a6) (I (F r6))) (c0 (N (I q76)) (b5 (b4 q7H (I (F q5J))) (E (a8 3071 jJ) (E T1 (E G2 (E G5 (E Q9 (E Ce a6)))))) q3I)))))))))) (E (a8 3071 jK) a6))))))))))))))))))) q3J)))))))))))
lemma jM:U kn ez 7:=a3 (O (I q6n)) Az
lemma Ko:U aa2 du 4:=a3 (N (I q6n)) R7
lemma jN:U lf fh 7:=e0 (O (H q85)) (E (b8 q8O Ko) (E (b8 q8O iP) a6)) (H (I r6))
lemma Ci:U jv fa 7:=a3 (N (G q6n)) jN
lemma jO:U ph dt 4:=a3 (N (F q5v)) Bo
lemma jP:U kn dt 6:=a3 (O (I q5v)) hW
lemma jQ:U ox dt 4:=a3 (N (I q5v)) Bv
set_option maxHeartbeats 0 in
lemma q3K:a7 ir nz uh gc gn 0x9249238a2 9 [63,fw,fr,fq] Zo dt=AC:=by decide +kernel
lemma M1:U je dw 6:=a3 (O (G q5v)) Ba
lemma jR:U je ee 6:=a3 (N (G q5v)) M1
lemma jS:U ir dt 9:=h6 (c4 fq (N (I q5Y)) (b5 (b4 q6a (H (I q5J))) (E jM a6) (G (F r6))) (c0 q7t (c4 63 q8L (b5 (b4 q6a (F (I q5J))) (E (a3 (O (H q5v)) Ci) a6) (F (I r6))) (c0 (O (I q5Y)) (c4 fr q8G (b5 (b4 q6a (I (I q5J))) (E (b8 q7I S8) (E (a8 4015 I2) (E (a8 4015 N4) (E (b8 q7J iF) a6)))) (I (I r6))) (c0 (N (F q5Y)) (c4 fw q8M (b5 (b4 q6a (H (G q5J))) (E (a8 4023 B7) (E (b8 q7K jO) (E (b8 q7K jP) (E (b8 (N (H q5Y)) jR) a6)))) (G (I r6))) (c0 (O (F q5Y)) (b5 (b4 q6a (G (I q5J))) (E S8 (E jP (E (a8 4031 I2) (E jO (E Bt (E jQ a6)))))) q3K)))))))))
lemma Kp:U ja ed 9:=a3 (O (G q5Y)) jS
lemma jT:U nt en 7:=a3 (N (G q5Y)) Az
lemma jU:U tu dw 6:=a3 (N (H q5A)) V4
lemma Cj:U lc dw 4:=a3 (O (F q5A)) Iu
lemma Ck:U je fe 7:=a3 (N (F q5A)) jM
set_option maxHeartbeats 0 in
lemma q3L:a7 ly ad4 1494222144 gk ij 0x9658a29658e3 10 [] Zr fe=AC:=by decide +kernel
lemma jV:U ly fe 10:=e0 (O (F q85)) (E (b8 q6C jU) (E (b8 q6C V4) (E (b8 q6C Cj) (E (b8 q6C Bn) (E (a3 (O (I q5A)) Ck) (E Ck (E (b8 (N (G q5A)) (a3 (N (I q5A)) Ec)) (E (b8 q6C Ix) a6)))))))) q3L
lemma jW:U jw ez 10:=a3 (O (H q77)) jV
lemma jX:U kx ey 9:=a3 (N (H q77)) S3
lemma Cl:U ki dt 6:=a3 (O (I q77)) Kd
lemma jY:U ah4 dt 7:=a3 (N (I q77)) Ir
lemma jZ:U km dt 7:=a3 (O (G q77)) jY
lemma Kq:U xe dt 4:=a3 (N (G q77)) V1
lemma Cm:U jw dt 9:=e0 (N (F q85)) (E S4 (E Cl (E jZ (E Kq (E Bv (E Q8 (E S5 (E (a3 (N (F q77)) (a3 (O (F q77)) Mr)) a6)))))))) (G (G r6))
lemma T7:c5 od 6:=d5 (a3 (N (H q78)) (a9 Bh))
lemma kA:c5 am7 6:=d5 (a3 (O (F q78)) (a9 T7))
lemma Cn:c5 xx 6:=d5 (a3 (N (F q78)) (a9 kA))
lemma Co:c5 ao4 6:=d5 (a3 (O (I q78)) (a9 Cn))
lemma kB:c5 10383399 6:=d5 (a3 (N (I q78)) (a9 Co))
set_option maxHeartbeats 0 in
lemma q3M:a7 jn uy wi gh gn 0x8669218a4 11 [fw,fq] Zw eo=AC:=by decide +kernel
lemma kC:U ac9 dt 4:=a3 (N (G q78)) R7
lemma kD:U jx dt 9:=a3 (N (H q79)) T6
set_option maxHeartbeats 0 in
lemma q3N:a7 jn uy wi gh me ak7 11 [63,gi,fw,fq] Zx dt=AC:=by decide +kernel
lemma kE:U jx fb 10:=a3 (N (F q79)) (e0 (b4 q8f (F (H q5K))) (E jF (E (a3 (O (F q79)) jN) (E (b8 q7K S4) (E (b8 q7K S5) (E (a8 4023 Ii) a6))))) (F (H r7)))
lemma kF:U jn dt 11:=h6 (c4 fq (N (I q5Y)) (b5 (b4 q6D (F (G q5J))) (E jW a6) (F (G r6))) (c0 q7t (c4 fw q8M (b5 (b4 q6D (I (G q5J))) (E jX a6) (I (G r6))) (c0 q6x (c4 gi (O (G q5z)) (b5 (b4 q6D (G (G q5J))) (E (a8 4027 kB) (E (a3 (O (H q78)) Jk) (E (b8 q4B Cm) (E (b8 q4B Cl) (E (b8 q4B Kq) (E (b8 q4B (e0 (O (I q85)) (E (a8 4031 H6) (E V1 (E Q8 (E Cl (E S6 (E jY a6)))))) (H (H r7)))) a6)))))) q3M) (c0 (N (I q79)) (c4 63 q8L (b5 (b4 q6D (I (H q5K))) (E kE a6) (I (H r7))) (c0 (O (I q79)) (b5 (b4 q6D (H (H q5K))) (E iD (E hI (E Cl (E S4 (E Cm (E iE (E L6 (E S6 (E S5 (E V1 (E kC (E iB (E (a3 (O (G q78)) Bp) (E (a3 (O (H q79)) Cj) (E kD a6))))))))))))))) q3N)))))))))
lemma M2:U pd ea 4:=a3 (N (G q79)) L5
lemma M3:U nl ea 4:=a3 (O (H q7L)) M2
lemma T8:U vv ea 4:=a3 (N (H q7L)) D9
lemma M4:U oa eg 8:=a3 (N (F q7L)) Jj
lemma Cp:c5 lm 5:=d5 (a3 (N (I q7L)) (a9 H2))
lemma kG:U ld ei 8:=e0 (O (G q85)) (E (a8 4029 Cp) (E (b8 q6u R6) (E (b8 q6t Bm) a6))) (I (F r7))
set_option maxHeartbeats 0 in
lemma q3O:a7 gp mg nn gk iv 0x258618a5964 10 [] aE et=AC:=by decide +kernel
lemma Kr:U ve dv 5:=e0 (O (H q86)) a6 (I (I r7))
lemma Cq:U ux dv 5:=a3 (O (H q6o)) Kr
lemma Cr:U ao3 ea 5:=a3 (N (H q6o)) Cq
lemma kH:U mi dv 7:=e0 (N (H q86)) (E Cq a6) (G (I r7))
lemma Cs:U mh dv 7:=a3 (O (F q6o)) kH
lemma kI:U ac5 dv 7:=a3 (N (F q6o)) Cs
lemma Ct:U za ea 7:=a3 (O (I q6o)) kI
lemma M5:U ty ea 4:=a3 (N (I q6o)) T8
lemma kJ:U ao0 ea 6:=e0 (O (F q86)) (E R6 a6) (H (G r7))
lemma Ks:U aa1 ea 6:=a3 (O (G q6o)) kJ
lemma kK:U ac7 dy 7:=a3 (O (F q6p)) Ct
set_option maxHeartbeats 0 in
lemma q3P:a7 ii sx ul gc ib 0x24924921 9 [63,4032,fw,fq] aR dy=AC:=by decide +kernel
lemma kL:U ii dy 9:=h6 (c4 fq (O q54) (b5 (b4 q8f (H (I q5K))) (E (b8 q8P L7) a6) (F (G r7))) (c0 q7t (c4 fw q8t (b5 (b4 q8f (F (I q5K))) (E (b8 (O (H q6p)) Ch) a6) (I (G r7))) (c0 q6x (c4 63 q8u (b5 (b4 q8f (I (I q5K))) (E (a3 (N (H q6p)) Cg) a6) (G (G r7))) (c0 (O (I q6p)) (c4 4032 (O (I q53)) (b5 (b4 q8f (G (I q5K))) (E Ay a6) (H (H r8))) (c0 (N (F q6p)) (b5 (b4 q8f (H (G q5K))) (E kK (E Ei (E Iw (E Iv (E Mj a6))))) q3P)))))))))
lemma kM:U jx dv 9:=a3 (N (I q6p)) kL
lemma kN:U ig ea 9:=a3 (O (G q6p)) kM
lemma Cu:c5 xk 7:=m6 (N (F q86)) (E Ki (E Ij (E En (E y6 (E N6 (E Aq a6)))))) (F (H r8))
set_option maxHeartbeats 0 in
lemma q3Q:a7 wo 55847159824 1049892 ia 32 33 7 [] aT dv=AC:=by decide +kernel
lemma kO:U wo dv 7:=e0 (O (I q86)) (E Cq a6) q3Q
lemma kP:U ac8 dv 7:=a3 (N (G q6p)) kO
lemma H4:U sf ea 7:=a3 (O (H q6E)) kP
lemma kQ:U zv ej 7:=e0 (N (I q86)) (E (b8 q4V T8) (E (b8 q4V M5) a6)) (I (H r8))
lemma kR:U al1 dy 7:=a3 (N (F q6E)) H4
set_option maxHeartbeats 0 in
lemma q3R:a7 gv ts ub gk jb 0x864864 9 [fu] aW ex=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3S:a7 gv ts ub gk jb 0x9218e4 9 [ft,fs,fu,gb] aX ea=AC:=by decide +kernel
lemma kS:U ns eh 5:=a3 (N (G q6E)) Mp
lemma Kt:U oo eh 7:=e0 (O (G q86)) (E kS a6) (H (F r8))
set_option maxHeartbeats 0 in
lemma q3T:a7 gv ts ub gk ib 0x218e4924 9 [ft,fu,gb] aZ et=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3U:a7 gv ts ub gk jb 0x864921 9 [fu,gb] bA em=AC:=by decide +kernel
lemma T9:U gv ea 9:=h6 (c4 fu (O (H q5B)) (b5 (b4 q5C (F (G q5K))) (E (b8 q4V H4) (E (b8 q4V M5) (E (b8 q4V M2) (E (b8 q4V Cr) (E (a3 (O (F q6E)) kQ) (E kQ a6)))))) (G (H r8))) (c0 q7M (c4 gb (O (G q60)) (b5 (b4 q5C (I (G q5K))) (E (b8 (O (I q6E)) M2) (E (b8 (O (I q6E)) H4) (E (b8 (N (I q6E)) gL) (E (b8 (N (I q6E)) kR) a6)))) q3R) (c0 (N (G q60)) (c4 ft (O (I q60)) (b5 (b4 q5C (F (H q5L))) (E (b8 q6w H4) (E (b8 q6w M3) (E (b8 q8d Js) (E (b8 q8d (a3 (N (F q60)) kR)) a6)))) q3U) (c0 (N (I q60)) (c4 fs (N (H q60)) (b5 (b4 q5C (H (H q5L))) (E (b8 q5l T8) (E (b8 q5l M3) (E (b8 q5l M5) (E (a3 (O (G q6E)) Ji) (E (a3 (O (H q60)) Kt) a6))))) q3T) (c0 (O (F q60)) (b5 (b4 q5C (G (G q5K))) (E M3 (E Cr (E H4 (E M2 a6)))) q3S)))))))))
lemma kT:U jg ea 8:=e0 (b4 q7N (I (H q5L))) (E Ks (E M3 (E D9 (E Kj (E T8 a6))))) (F (F r8))
abbrev q3d:=l5 jf rj bD ea
abbrev q3g:=u7 jf rj sk fy jh
abbrev Ie:=v5 fy jh vp 12 [fv,ft,fs,fu,gb] jf q3d
abbrev Hy:=Ie.flatMap (fun s=>u6 jf fy jh 11 (AC,s))
abbrev Gz:=Ae jf rj sk fy jh 11
set_option maxHeartbeats 0 in
lemma uO:(Hy.take 14).all (Gz)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uQ:(Hy.drop 14).all (Gz)=AC:=by decide +kernel
lemma wO:Hy.all (Gz)=AC:=Ep uO uQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3V:Ie.all (q3g 12)=AC:=X0 jf rj sk fy jh 9 Ie (by decide +kernel) wO
lemma Ku:U jf ea 12:=h6 (c4 fu (O (H q5B)) (b5 (b4 q8g (G (H q5K))) (E (e0 (N (I q85)) (E Bs a6) (G (H r7))) a6) (H (F r7))) (c0 q7M (c4 gb (O (G q60)) (b5 (b4 q8g (H (F q5K))) (E Bq a6) (F (F r7))) (c0 (N (G q60)) (c4 fs (N (H q60)) (b5 (b4 q8g (I (F q5K))) (E (e0 (N (G q85)) (E (e0 (b4 q4v (F (F q5K))) (E (a8 3837 H2) (E (b8 q5l T8) (E (b8 q5l M3) (E (a3 (O (F q7L)) C0) (E (a3 (O (I q7L)) M4) (E (a3 (O (G q7L)) kG) (E (a8 3837 G6) a6))))))) q3O) a6) (G (F r7))) a6) (H (I r7))) (c0 (O (G q5B)) (c4 fv (O (I q5B)) (b5 (b4 q8g (G (F q5K))) (E hM a6) (F (I r7))) (c0 (N (I q5B)) (c4 ft (O (I q60)) (b5 (b4 q8g (H (F q5L))) (E S3 a6) (G (F r8))) (c0 (N (F q5B)) (b5 (b4 q8g (G (H q5L))) (E (a8 4093 H2) (E Jr (E iO (E M2 (E T9 (E H4 (E M3 (E kT (E hJ (E R6 (E Kj (E (a8 4093 oH) (E (a8 4093 G8) (E (a8 4093 Cp) (E It (E I0 (E (a8 4093 Cu) (E kN (E (a8 4093 M0) (E jD (E D9 (E hP (E M5 (E Cr (E Ct (E kJ (E Ks (E (a3 (O (F q5B)) iU) (E (e0 (N (G q86)) (E M2 (E D9 (E (a8 4093 G8) (E (a8 4093 y6) (E M5 a6))))) (I (F r8))) a6))))))))))))))))))))))))))))) q3V)))))))))))
lemma kU:U oy eb 6:=a3 (O (I q7a)) M1
lemma kV:U ji eb 9:=a3 (O (F q7b)) Kg
lemma kW:U rt du 7:=a3 (N (F q7b)) iX
lemma kX:U tn ee 4:=e0 (O (F q87)) a6 (I (I r8))
set_option maxHeartbeats 0 in
lemma q3W:a7 lk ad9 ah9 gj kq zj 11 [] bI eb=AC:=by decide +kernel
lemma Cv:U lk eb 11:=e0 (N (F q87)) (E (a3 (O (I q7b)) kW) (E Jx (E kV (E Bx (E (a3 (N (I q7a)) kU) (E (a3 (N (I q7b)) Bc) (E Mk (E gH (E (a3 (N (G q7a)) Bn) (E (a3 (O (G q7a)) R3) (E (a3 (O (G q7b)) kX) (E (a3 (N (G q7b)) Mk) (E (a3 (O (H q7c)) kX) (E (a3 (N (H q7b)) Bw) (E kU (E (a3 (O (H q7b)) H4) (E (a3 (N (H q7c)) Cb) (E (a8 3967 (m6 (N (H q87)) (E T3 a6) (F (I r8)))) (E (a3 (O (F q7c)) Km) a6))))))))))))))))))) q3W
lemma U0:U lw dy 11:=a3 (N (F q7c)) Cv
lemma kY:U li ew 10:=e0 (b4 q8w (F (F q5L))) (E (a3 (O (F q61)) jT) (E (a3 (N (F q61)) Ck) (E gG (E (b8 (O (I q61)) R8) a6)))) (G (I r8))
lemma Kv:U ko ep 7:=a3 (N (H q6b)) C0
lemma M6:U mm du 4:=a3 (N (F q6b)) Jf
lemma kZ:U ln ep 8:=a3 (N (I q6b)) kG
lemma lA:U tv ev 7:=a3 (O (F q7d)) C0
lemma Kw:U gg ev 10:=e0 (b4 q5b (I (I q5L))) (E lA (E iL (E (a3 (N (H q7d)) Ck) a6))) (F (H r9))
lemma lB:U ky el 8:=a3 (N (F q7d)) Jh
lemma lC:U ui dx 4:=a3 (O (I q7d)) Be
lemma Cw:U ti fc 8:=e0 (N (I q87)) (E (b8 q7A R8) (E (b8 (N (I q7d)) lC) (E (b8 q7A nR) a6))) (F (F r9))
lemma Kx:c5 sc 5:=d5 (a3 (N (G q7d)) (a9 Cp))
lemma lD:c5 vr 5:=d5 (a3 (O (H q5h)) (a9 Kx))
lemma H5:c5 ma 5:=d5 (a3 (N (H q5h)) (a9 lD))
set_option maxHeartbeats 0 in
lemma q3X:a7 gg jo kt gc gn 0x9249238e2 9 [63,4032,fr,fq] bX du=AC:=by decide +kernel
lemma Cx:U gg du 9:=h6 (c4 63 q8Q (b5 (b4 q5b (H (G q5L))) (E lA a6) (G (H r9))) (c0 (O (F q62)) (c4 fq q8R (b5 (b4 q5b (F (G q5L))) (E lB a6) (H (F r9))) (c0 (O (H q62)) (c4 4032 q7O (b5 (b4 q5b (I (G q5L))) (E (a3 (O (G q7d)) Cw) a6) (I (F r9))) (c0 (O (G q5h)) (c4 fr q6F (b5 (b4 q5b (H (H q5M))) (E Kv a6) (G (F r9))) (c0 (O (I q5h)) (b5 (b4 q5b (G (G q5L))) (E (a3 (O (F q5h)) Bb) (E (a8 3583 H5) (E (a8 3583 H3) (E M6 (E gJ (E Bj a6)))))) q3X)))))))))
set_option maxHeartbeats 0 in
lemma q3Y:a7 ie td uj gc iq 0x8649219249248e2 9 [fr] cA du=AC:=by decide +kernel
lemma Cy:U ie du 9:=h6 (c4 fr q6F (b5 (b4 q8h (F (H q5M))) (E kZ a6) (H (I r9))) (c0 q4n (b5 (b4 q8h (I (H q5M))) (E V3 (E (a8 3583 B7) (E Bo (E Bp (E Ko (E Av (E (a8 3583 D6) (E Eg (E Ej (E Mr a6)))))))))) q3Y)))
lemma Ky:U lp el 6:=a3 (N (I q62)) Jt
lemma lE:U af0 du 7:=a3 (O (G q62)) kK
set_option maxHeartbeats 0 in
lemma q3Z:a7 ja vh ai4 gc ij 0x9249248e18e2 9 [4032,fr,fq] cE du=AC:=by decide +kernel
lemma lF:U ja du 9:=h6 (c4 fr q6F (m7 [] (b8 q8S Kp)) (c0 q4n (c4 4032 q7O (b5 (b4 (O q8i) (G (H q5M))) (E (e0 (O (G q87)) (E (b8 q8T Aw) (E (b8 q8T T0) (E (b8 q8T R9) (E (b8 q4V R6) (E (a3 (N (F q62)) Jt) a6))))) (F (I r9))) a6) (I (I r9))) (c0 (N q8I) (c4 fq q8R (b5 (b4 (O q8i) (H (F q5M))) (E (b8 q5o M6) (E Ky (E (a3 (N (G q62)) Ky) (E (b8 q5o kW) (E (b8 q5o lE) a6))))) (G (I r9))) (c0 (O (I q4N)) (b5 (b4 (O q8i) (F (F q5M))) (E Aw (E (a8 3583 Cp) (E lE (E (a8 3583 W1) (E G3 (E M6 (E Mi (E Ko a6)))))))) q3Z)))))))
lemma Kz:U js du 9:=a3 (O (H q7e)) kL
set_option maxHeartbeats 0 in
lemma q40:a7 iw sy ue gf yn ym 12 [63,4032,fw,fr,fq] cF du=AC:=by decide +kernel
lemma La:U iw du 12:=h6 (c4 fr q6F (b5 (b4 q8j (I (F q5L))) (E (e0 (O (I q87)) (E Kv (E (b8 q8S (a3 (O (F q6b)) M5)) (E (b8 (N (G q6b)) M6) (E (a3 (O (I q6b)) Cg) (E kZ a6))))) (H (G r8))) a6) (F (G r8))) (c0 q4n (c4 fq q8R (b5 (b4 q8j (G (F q5L))) (E Jn a6) (I (G r8))) (c0 q6z (c4 fw (N (H q7e)) (b5 (b4 q8j (H (I q5L))) (E (a3 (O (H q7d)) S3) a6) (G (G r8))) (c0 q6A (c4 4032 q7O (b5 (b4 q8j (F (I q5L))) (E Bs a6) (H (H r9))) (c0 (O (I q5c)) (c4 63 q8Q (b5 (b4 q8j (G (I q5L))) (E Kw a6) (I (H r9))) (c0 (N (F q5c)) (b5 (b4 q8j (I (F q5M))) (E (a8 3583 H3) (E (a8 3583 Kn) (E (a8 3583 Bz) (E Bc (E (a8 3583 Kc) (E Cy (E lF (E M6 (E R9 (E In (E Cx (E (a8 3583 W1) (E (a8 3583 I2) (E (a8 3583 D6) (E (a8 3583 B7) (E L5 (E Mh (E Eb (E H7 (E Eg (E Ec (E Kz a6)))))))))))))))))))))) q40)))))))))))
set_option maxHeartbeats 0 in
lemma q41:a7 kz vj ai5 vz 2080 2145 9 [] cG eg=AC:=by decide +kernel
lemma lG:U kz eg 9:=e0 (b4 (N q8i) (G (F q5M))) (E Mq (E Jl a6)) q41
lemma lH:c5 11451072 5:=d5 (a3 (N (F q7e)) (a9 Bg))
lemma Cz:c5 yf 4:=d5 (a3 (O (I q7e)) (a9 Mw))
lemma Da:c5 rf 4:=d5 (a3 (N (I q7e)) (a9 Cz))
lemma Lb:c5 108186 4:=d5 (a3 (O (G q7e)) (a9 Da))
lemma Lc:c5 an8 4:=d5 (a3 (N (G q7e)) (a9 Lb))
lemma Db:c5 ah1 4:=d5 (a3 (O (H q5m)) (a9 Lc))
set_option maxHeartbeats 0 in
lemma q42:a7 ig rb wf gc ij 0x9218e38e38a3 9 [fv,ft,fu,gb] cK dx=AC:=by decide +kernel
lemma Dc:U ig dx 9:=h6 (c4 fv q7x jC (c0 q6c (c4 ft q7z (b5 (b4 q56 (H (I q5M))) (E Jj a6) (H (G r9))) (c0 (N (F q5m)) (c4 fu q7P (b5 (b4 q56 (F (I q5M))) (E M4 a6) (F (G r9))) (c0 q8J (c4 gb q8y (b5 (b4 q56 (I (I q5M))) (E Cw a6) (I (G r9))) (c0 (N (H q5m)) (b5 (b4 q56 (G (I q5M))) (E (a8 4091 lH) (E (a8 4091 T5) (E (a8 4091 y6) (E (a8 4091 D8) (E (a8 4091 H1) (E (a8 4091 N5) (E El (E (a8 4091 Db) a6)))))))) q42)))))))))
lemma Dd:U tc dx 9:=a3 (N (I q5m)) Dc
lemma lI:U uc eh 7:=a3 (O (G q5m)) Kt
lemma lJ:U rs eh 7:=a3 (N (G q5m)) lI
lemma lK:U ml dw 7:=a3 (O (H q7Q)) R5
lemma lL:U af3 dw 6:=a3 (N (H q7Q)) Ks
lemma lM:U nm dw 6:=a3 (O (F q7Q)) Jd
lemma Ld:U gg dw 9:=a3 (N (F q7Q)) Cx
set_option maxHeartbeats 0 in
lemma q43:a7 lz jo ai1 jm ib 0x208e38e2 10 [] cO dw=AC:=by decide +kernel
lemma Le:U lz dw 10:=e0 (b4 q8D (G (G q5M))) (E lK (E lM (E (a3 (O (I q7Q)) gO) (E lL (E Ld a6))))) q43
lemma U1:c5 vx 3:=d5 (a3 (O (G q7Q)) (a9 D5))
lemma U2:c5 tf 3:=d5 (a3 (N (G q7Q)) (a9 U1))
lemma Lf:U yy dw 6:=e0 (N (G q87)) (E (a8 3839 En) (E (a8 3839 Aq) (E (a8 3839 At) a6))) (G (H t0))
lemma De:U wd dx 6:=a3 (O (H q7f)) Lf
lemma Lg:c5 yo 3:=d5 (a3 (N (H q7f)) (a9 D5))
lemma U3:U jg du 8:=e0 (b4 q7N (F (H q5N))) (E H7 (E Jc (E T0 a6))) (H (F t0))
lemma lN:U pw dt 8:=e0 (O (H q88)) (E Jy a6) (F (F t0))
lemma lO:U ae9 dt 8:=a3 (N (F q7f)) lN
lemma lP:U uc dx 6:=a3 (O (I q7f)) De
lemma Lh:U St dx 6:=a3 (N (I q7f)) lP
lemma Df:U yd dx 6:=a3 (O (G q7f)) Lh
lemma Dg:U rs dx 6:=a3 (N (G q7f)) Df
lemma M7:U rv dx 6:=a3 (O (H q7g)) Dg
set_option maxHeartbeats 0 in
lemma q44:a7 ik pb px fz ij 0x8e18619a19a3 10 [] cT eo=AC:=by decide +kernel
lemma Dh:c5 vf 3:=d5 (a3 (O (F q7g)) (a9 U2))
lemma lQ:c5 am1 3:=d5 (a3 (N (F q7g)) (a9 Dh))
lemma lR:U oo dx 6:=a3 (O (I q7g)) Lh
lemma Di:c5 yi 3:=d5 (a3 (N (I q7g)) (a9 lQ))
lemma Li:c5 aa3 3:=d5 (a3 (O (G q7g)) (a9 Di))
lemma Dj:c5 ag9 3:=d5 (a3 (N (G q7g)) (a9 Dh))
lemma Lj:c5 58254 3:=d5 (a3 (O (H q7h)) (a9 Dj))
lemma D7:c5 ns 4:=d5 (a3 (N (H q7h)) (a9 Cz))
lemma Lk:c5 ac4 4:=d5 (a3 (O (F q7h)) (a9 G6))
lemma lS:U xc dx 6:=e0 (N (H q88)) (E (a8 4091 D5) (E (a8 4091 U1) (E (a8 4091 Dh) (E (a8 4091 Ap) a6)))) (H (I t0))
lemma Dk:U vb dx 6:=a3 (N (F q7h)) lS
lemma Ll:c5 xh 3:=d5 (a3 (O (I q7h)) (a9 Ap))
lemma Lm:c5 ml 6:=d5 (a3 (N (I q7h)) (a9 G4))
lemma U4:c5 rp 7:=m6 (O (F q88)) (E L4 (E Eo (E V7 (E Kn a6)))) (G (I t0))
lemma U5:c5 s6 7:=d5 (a3 (O (G q7h)) (a9 U4))
lemma Ln:c5 xm 4:=d5 (a3 (N (G q7h)) (a9 D7))
set_option maxHeartbeats 0 in
lemma q45:a7 ll ae0 ai2 fz it 0x249218a28a2962 9 [ft,fx] dB dx=AC:=by decide +kernel
lemma lT:U ll dx 9:=h6 (c4 ft q7z (b5 (b4 q8U (F (F q5N))) (E lJ a6) (F (I t0))) (c0 q7F (c4 fx q7u (b5 (b4 q8U (I (F q5N))) (E Ef a6) (I (I t0))) (c0 (O (H q6G)) (b5 (b4 q8U (G (F q5N))) (E Dg (E (a8 4091 D5) (E Dk (E M7 (E Df (E (a8 4091 R0) (E (a8 4091 U5) (E (a8 4091 Ln) (E (a8 4091 Lb) a6))))))))) q45)))))
lemma lU:U jg dw 8:=a3 (O (F q6G)) U3
lemma U6:c5 te 4:=d5 (a3 (N (I q6G)) (a9 Cz))
lemma Dl:c5 xw 4:=d5 (a3 (O (G q6G)) (a9 U6))
lemma Lo:U lq dy 7:=e0 (N (F q88)) (E (a8 2047 G8) (E (a8 2047 S9) (E (a8 2047 Dl) a6))) (I (H q1))
lemma Lp:U ju dv 7:=a3 (N (G q6G)) Lo
lemma lV:c5 jg 7:=m6 (b4 q7N (G (G q5N))) (E Da (E D7 (E Lk a6))) (H (F q1))
lemma lW:c5 ik 9:=d5 (h6 (c4 fv q4Z (b5 (b4 q5i (H (I q5N))) (E lO (E Jy a6)) (H (G t0))) (c0 q6c (c4 fu q4T (b5 (b4 q5i (F (I q5N))) (E M6 (E (a8 3583 H3) (E Bp (E U3 a6)))) (F (G t0))) (c0 q8V (c4 fs q55 (b5 (b4 q5i (I (I q5N))) (E (a8 3839 H5) (E lU (E Jf (E iA a6)))) (I (G t0))) (c0 (O (G q4r)) (c4 fr q5p (b5 (b4 q5i (G (I q5N))) (E (a3 (N (F q6G)) kT) a6) (G (G t0))) (c0 (N (I q4r)) (c4 gi q5D (b5 (b4 q5i (H (G q5N))) (E (a8 4091 Ll) (E (a8 4091 D7) (E (a8 4091 Di) (E (a8 4091 U1) (E (a8 4091 Lj) (E (a8 4091 H5) (E lR (E De (E M7 a6))))))))) (H (H q1))) (c0 (O (I q4r)) (c4 ft q5g (b5 (b4 q5i (F (G q5N))) (E (a3 (O (I q6G)) Ct) a6) (F (H q1))) (c0 (O (F q4r)) (c4 fq q5s (b5 (b4 q5i (I (G q5N))) (E Lp a6) (G (H q1))) (c0 (N (H q4r)) (b5 (b4 q5i (H (H q5O))) (E (a9 U6) (E (a9 H5) (E (a9 jA) (E (a9 lV) a6)))) (F (F q1))))))))))))))))))
abbrev q3e:=l5 ip ov dM dx
abbrev q3h:=u7 ip ov rg gf iu
abbrev If:=v5 gf iu th 11 [fv,ft,fs,fu,fx] ip q3e
abbrev Al:=If.flatMap (fun s=>u6 ip gf iu 10 (AC,s))
abbrev Ah:=Ae ip ov rg gf iu 10
set_option maxHeartbeats 0 in
lemma uR:(Al.take 26).all (Ah)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uS:((Al.drop 26).take 33).all (Ah)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uT:(Al.drop 59).all (Ah)=AC:=by decide +kernel
lemma wP:Al.all (Ah)=AC:=Ep uR (E0 uS uT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q46:If.all (q3h 11)=AC:=X0 ip ov rg gf iu 8 If (by decide +kernel) wP
lemma lX:U ip dx 11:=h6 (c4 ft q7z (b5 (b4 q6d (F (G q5M))) (E (e0 (b4 q7N (H (G q5M))) (E kS (E Mp (E Ji (E lJ (E Kt (E lI a6)))))) (G (G r9))) a6) (H (H t0))) (c0 q7F (c4 fx q7u (b5 (b4 q6d (I (G q5M))) (E (b8 q7w gT) a6) (F (H t0))) (c0 (O (H q6G)) (c4 fs (O (F q64)) (b5 (b4 q6d (H (H q5N))) (E (b8 q4s Le) a6) (I (H t0))) (c0 (N (F q64)) (c4 fv q7x (b5 (b4 q6d (G (H q5N))) (E (e0 (b4 q5i (I (H q5N))) (E (b8 q7y De) (E (a8 4027 U2) (E (b8 q4B (a3 (O (F q7f)) U3)) (E (a8 4027 Lg) (E (b8 q4B G7) (E (b8 q4B lN) (E (b8 q4B lO) (E (b8 q7y M7) a6)))))))) q44) a6) (I (F t0))) (c0 (N (H q64)) (c4 fu q7P (m7 [fv,ft,fs,fx] (a3 (N (H q7g)) (e0 (b4 q6d (H (F q5N))) (E (b8 q4s Le) a6) (G (F t0))))) (c0 (O (H q64)) (b5 (b4 q6d (F (H q5O))) (E (a3 (N (H q6G)) lT) (E (a8 4091 lW) (E lT (E (a8 4091 Lm) (E (a8 4091 R0) (E De (E Lh (E Dg (E M7 (E lR (E (a8 4091 H3) (E (a8 4091 H5) (E Dk (E lS (E (a8 4091 Lk) (E (a8 4091 Eo) (E (a8 4091 oG) (E (a8 4091 Ln) (E (a8 4091 Cz) (E (a8 4091 Lb) (E (a8 4091 D7) (E (a8 4091 Lj) (E (a8 4091 Lg) (E (a8 4091 As) (E (a8 4091 D5) (E (a8 4091 U2) (E (a8 4091 Ap) (E (a8 4091 Ar) (E (a8 4091 Ll) (E Df (E (a8 4091 U5) (E (a8 4091 Da) (E (a8 4091 Dh) (E (a8 4091 lQ) (E (a8 4091 Li) a6))))))))))))))))))))))))))))))))))) q46)))))))))))
abbrev Vr:=l5 d0 iy dN eg
abbrev q3i:=u7 d0 iy lg ga gn
abbrev q4j:List g9:=[⟨0,BO 0x926964922 (g3 Vr),Vr⟩]
lemma q47:q4j.all (q3i 14)=AC:=by decide +kernel
lemma lY:U ab3 ff 8:=a3 (O (F q6q)) Cw
lemma lZ:U ad2 fa 8:=a3 (N (F q6q)) lY
lemma Lq:U js dw 9:=a3 (N (G q6q)) Dc
lemma Dm:U ly dw 9:=a3 (O (H q7i)) Cm
set_option maxHeartbeats 0 in
lemma q48:a7 ad1 ad4 1494340928 gj gn 0x8e38e28a0 10 [] dQ dw=AC:=by decide +kernel
lemma U7:c5 ks 5:=d5 (a3 (N (H q7i)) (a9 N4))
set_option maxHeartbeats 0 in
lemma q49:a7 gm pn rh ic tg 0x9249249249238e38a2 9 [fr] dS dt=AC:=by decide +kernel
lemma mA:U gm dt 9:=h6 (c4 fr q8G (b5 (b4 q5t (H (F q5O))) (E Az a6) (G (F q1))) (c0 q4n (b5 (b4 q5t (F (F q5O))) (E S4 (E Iy (E (a8 4031 N4) (E (a8 4031 U7) (E (a8 4031 Mf) (E H8 (E R7 (E S5 (E Bv (E kC (E Ml (E jQ a6)))))))))))) q49)))
lemma Dn:U gm ed 9:=a3 (O (F q7i)) mA
lemma mB:U jl ed 9:=a3 (N (F q7i)) Dn
lemma Do:U gm ec 9:=a3 (O (I q7i)) mA
lemma mC:U jl ee 9:=a3 (N (I q7i)) Do
lemma mD:U ab7 ee 9:=a3 (O (G q7i)) Cf
lemma U8:U kx ec 8:=a3 (O (H q7j)) (a3 (N (G q7i)) Ju)
lemma mE:U jk ec 6:=a3 (O (F q7j)) Je
lemma mF:U kv ec 6:=a3 (N (F q7j)) mE
lemma Lr:U ot dy 6:=a3 (O (I q7j)) mF
lemma mG:U mt dy 4:=a3 (N (I q7j)) T2
lemma mH:U sv dy 7:=a3 (N (G q7j)) iW
lemma mI:U nr em 6:=a3 (O (H q6e)) Ky
set_option maxHeartbeats 0 in
lemma q4a:a7 gm pn rh ic ib 0x249248a1 9 [63,fw,fr,fq] dZ dy=AC:=by decide +kernel
lemma mJ:U gm dv 9:=a3 (O (G q6e)) (h6 (c4 fr (N (I q6e)) (b5 (b4 q5t (H (I q5O))) (E (b8 (N (H q7j)) Dn) a6) (I (I q1))) (c0 q4n (c4 fq (O q54) (b5 (b4 q5t (F (I q5O))) (E (b8 q7R Lr) (E (b8 q7R Mg) (E (b8 q7R mG) (E (b8 q8P (a3 (O (G q7j)) R4)) (E (b8 q8P Iq) a6))))) (G (I q1))) (c0 q6z (c4 fw q8t (b5 (b4 q5t (I (I q5O))) (E (b8 (N (G q61)) mH) (E (a3 (N (H q6e)) mI) (E (a3 (O (F q6e)) mI) (E (b8 (O (H q6p)) jR) (E (a8 2039 My) a6))))) (H (G q1))) (c0 q6A (c4 63 q8u (b5 (b4 q5t (G (I q5O))) (E (b8 (N (F q6e)) Do) a6) (F (G q1))) (c0 q7S (b5 (b4 q5t (H (G q5O))) (E mH (E Lr (E nP (E Iw (E mG a6))))) q4a))))))))))
lemma Ls:U jl dv 9:=a3 (N (G q6e)) mJ
lemma mK:U gm ee 9:=a3 (O (H q7k)) Ls
lemma Lt:U jl ec 9:=a3 (N (H q7k)) mK
lemma mL:c5 zn 6:=m6 (N (I q88)) (E Mx a6) (H (H q2))
set_option maxHeartbeats 0 in
lemma q4b:a7 ms ab6 ai3 fz gn 0x8228a3924 10 [] eD dw=AC:=by decide +kernel
lemma mM:U ms dw 10:=e0 (b4 q8W (G (G q5O))) (E (a8 3839 G9) (E (a8 3839 A4) (E (a8 3839 mL) (E R5 (E lK (E (a3 (N (F q7k)) Do) a6)))))) q4b
lemma mN:U kx dy 8:=a3 (O (I q7k)) Bd
lemma mO:U jl dz 9:=a3 (N (I q7k)) Lt
lemma mP:U ms dz 10:=h6 (c4 gi (N (H q5k)) (b5 (b4 q8W (G (H q5P))) (E (a8 3067 B9) (E (b8 q8e Ao) (E (b8 q7w iT) (E Bk (E Kl (E gR a6)))))) (H (F q2))) (c0 q66 (b5 (b4 q8W (H (F q5P))) (E (a3 (O (G q7k)) mO) a6) (F (F q2)))))
lemma mQ:c5 gm 8:=m6 (b4 q5t (G (F q5P))) (E Eq (E Er (E Mx (E U7 (E Mf (E N4 (E My (E (d5 (a3 (O (H q7T)) (a9 Mz))) (E gA (E jJ a6)))))))))) (H (I q2))
lemma mR:c5 jl 8:=d5 (a3 (N (H q7T)) (a9 mQ))
lemma Dp:c5 uu 8:=d5 (a3 (O (F q7T)) (a9 T4))
lemma Lu:c5 wm 8:=d5 (a3 (N (F q7T)) (a9 Dp))
set_option maxHeartbeats 0 in
lemma q4c:a7 gy mr oi gf ao6 ao5 11 [63,gi,fw,fr,fq,fv,ft,fs,fx,gb] eM a5=AC:=by decide +kernel
lemma mS:c5 gy 11:=d5 (h6 (c4 fr q5p (b5 (b4 q50 (I (F q5O))) (E Dn (E mB a6)) (H (I q1))) (c0 q4n (c4 fw q68 (b5 (b4 q50 (G (F q5O))) (E mC (E mD a6)) (F (I q1))) (c0 q8K (c4 fq q5s (b5 (b4 q50 (F (I q5P))) (E Km a6) (F (I q2))) (c0 (O (I q5d)) (c4 63 q5q (b5 (b4 q50 (F (G q5O))) (E U8 (E Lt a6)) (I (G q1))) (c0 q7S (c4 ft q5g (b5 (b4 q50 (I (G q5O))) (E (a3 (O (F q7k)) Ja) a6) (G (G q1))) (c0 (N (F q5d)) (c4 fs q55 (b5 (b4 q50 (H (H q5P))) (E mM a6) (F (H q2))) (c0 (O (F q5d)) (c4 gb q6f (b5 (b4 q50 (F (H q5P))) (E mN a6) (I (H q2))) (c0 (N (H q5d)) (c4 gi q5D (b5 (b4 q50 (I (H q5P))) (E gW a6) (G (H q2))) (c0 (N (G q7T)) (c4 fx q5E (b5 (b4 q50 (F (F q5P))) (E mP a6) (I (F q2))) (c0 (O (G q7T)) (c4 fv q4Z (b5 (b4 q50 (I (F q5P))) (E S6 a6) (G (F q2))) (c0 (O (I q7T)) (b5 (b4 q50 (H (I q5P))) (E (a9 Em) (E (a9 Q7) (E (a9 mR) (E (a9 mQ) (E (a9 Lu) (E (a9 Cc) (E (a9 fV) (E (a9 Es) (E (a9 H6) (E (a9 N5) (E (a9 (d5 (a3 (N (G q7k)) (a9 Me)))) (E (a9 Ih) (E (a9 oI) a6))))))))))))) q4c))))))))))))))))))))))
lemma M8:U jt dv 8:=a3 (N (I q5d)) L7
lemma Lv:U ie ee 9:=a3 (N (G q5d)) (e0 (b4 q8h (G (I q5P))) (E L6 (E S8 (E Bw (E (a8 4031 I2) (E (a8 4031 W1) (E H9 a6)))))) (G (I q2)))
lemma Lw:U ie ec 9:=a3 (O (H q7l)) Cy
lemma mT:U ie dw 9:=h6 (c4 fq (O (H q7m)) (b5 (b4 q8h (I (I q5P))) (E (b8 q6H M8) a6) (I (I q2))) (c0 q7t (c4 fw (N (G q7l)) (m7 [fq] (b8 (N (G q5A)) Lv)) (c0 q6x (c4 63 (O (G q7l)) (m7 [fw,fq] (b8 (N (H q7l)) Lw)) (c0 (O (I q6p)) (c4 fr (O (I q7l)) (b5 (b4 q8h (H (G q5P))) (E Ci a6) (H (G q2))) (c0 (N (I q7l)) (b5 (b4 q8h (F (G q5P))) (E (a8 3839 Es) (E hZ (E Cj (E Bn (E Ed (E (a3 (O (F q7l)) M1) (E (a3 (N (F q7l)) oF) a6))))))) (F (G q2)))))))))))
lemma mU:U ie ed 9:=a3 (N (H q7m)) mT
lemma mV:U wv dx 8:=e0 (O (G q88)) (E Be (E (a8 4091 U2) (E (a8 4091 Ln) (E (a8 4091 Cn) (E (a8 4091 L8) (E M7 (E (a8 4091 H6) a6))))))) (I (H q3))
lemma Lx:U tr dx 8:=a3 (O (F q7m)) mV
lemma Ly:U jw dw 8:=a3 (N (F q7m)) Lx
lemma mW:U zr dw 8:=e0 (N (G q88)) (E Ed (E Lf (E (a8 3839 G9) (E (a8 3839 Aq) a6)))) (G (H q3))
set_option maxHeartbeats 0 in
lemma q4d:a7 kh wu yp gh ij 0x8218e18a4923 10 [] eY dw=AC:=by decide +kernel
lemma Dq:U jx dx 9:=a3 (N (I q7m)) Dc
set_option maxHeartbeats 0 in
lemma q4e:a7 ig rb wf gc ij 0x8618a28a28a2 8 [] fF a5=AC:=by decide +kernel
lemma U9:c5 ig 8:=m6 (b4 q56 (H (I q5Q))) (E y6 (E H1 (E D8 (E N5 (E V8 (E I1 (E T5 (E Ki a6)))))))) q4e
lemma Dr:c5 jx 8:=d5 (a3 (O (G q7m)) (a9 U9))
set_option maxHeartbeats 0 in
lemma q4f:a7 gr mv oj fy iq 0x9659658a38e5964 11 [63,gi,fw,fr,fq,fv,ft,fs,fu,gb] fG a5=AC:=by decide +kernel
lemma Lz:c5 gr 11:=d5 (h6 (c4 fr q5p (b5 (b4 q51 (I (G q5P))) (E mU (E Jw a6)) (I (G q2))) (c0 q4n (c4 fq q5s (b5 (b4 q51 (G (G q5P))) (E L7 (E M8 a6)) (G (G q2))) (c0 q6z (c4 fw q68 (b5 (b4 q51 (H (H q5Q))) (E iJ (E Lv a6)) (H (H q3))) (c0 q6A (c4 63 q5q (b5 (b4 q51 (F (H q5Q))) (E Lw (E U8 a6)) (F (H q3))) (c0 q7S (c4 fs q55 (b5 (b4 q51 (G (H q5Q))) (E (e0 (b4 q7U (I (H q5Q))) (E (a8 3839 L4) (E (a8 3839 G9) (E (a8 3839 A4) (E Is (E Ly (E Ed (E mW (E (a3 (O (I q7m)) jS) a6)))))))) q4d) a6) (H (F q3))) (c0 (O (I q6g)) (c4 gi q5D (b5 (b4 q51 (H (F q5Q))) (E Dq a6) (F (F q3))) (c0 (N (F q6g)) (c4 gb q6f (b5 (b4 q51 (F (F q5Q))) (E mN a6) (I (F q3))) (c0 (O (F q6g)) (c4 ft q5g (b5 (b4 q51 (I (I q5Q))) (E Bx a6) (F (I q3))) (c0 (N (H q6g)) (c4 fu q4T (b5 (b4 q51 (I (F q5Q))) (E Cy a6) (G (F q3))) (c0 (O (H q6g)) (c4 fv q4Z (b5 (b4 q51 (G (F q5Q))) (E L6 a6) (H (I q3))) (c0 (N (G q7m)) (b5 (b4 q51 (F (I q5Q))) (E (a9 T7) (E (a9 H6) (E (a9 Ii) (E (a9 L9) (E (a9 D6) (E (a9 Dr) (E (a9 H0) (E (a9 iQ) (E (a9 H1) (E (a9 A4) a6)))))))))) q4f))))))))))))))))))))))
lemma mX:U js ee 9:=a3 (O (G q6g)) Ch
lemma Ma:U zq du 6:=a3 (O (F q7n)) Lf
lemma mY:U ah6 dw 6:=a3 (N (F q7n)) Ma
lemma Ds:c5 yx 7:=d5 (a3 (O (I q7n)) (a9 Cu))
lemma Dt:c5 vg 7:=d5 (a3 (N (I q7n)) (a9 Ds))
lemma Mb:c5 ww 5:=d5 (a3 (N (G q7n)) (a9 A4))
lemma mZ:c5 pw 7:=d5 (a3 (O (H q7o)) (a9 Ds))
set_option maxHeartbeats 0 in
lemma q4g:a7 xj rb 1634668 fz kq zi 9 [] fR a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4h:a7 gz mw ok fy it 0x278618619628e4 11 [63,4032,fw,fq,ft] fS dw=AC:=by decide +kernel
lemma Um:c5 tq 8:=d5 (a3 (N (H q7o)) (a9 Dr))
lemma Hc:c5 ii 8:=d5 (a3 (O (F q7o)) (a9 Um))
lemma Un:c5 js 8:=d5 (a3 (N (F q7o)) (a9 Hc))
set_option maxHeartbeats 0 in
lemma vK:a7 gz mw ok fy mo an5 11 [63,4032,gi,fw,fq,fv,ft,fs,fu,gb] Qj a5=AC:=by decide +kernel
lemma Uo:c5 gz 11:=d5 (h6 (c4 fq q5s (b5 (b4 q6h (G (I q5Q))) (E L7 (E M8 a6)) (I (I q3))) (c0 q7t (c4 fw q68 (b5 (b4 q6h (H (G q5Q))) (E Ch (E mX a6)) (G (I q3))) (c0 q6x (c4 4032 q6y (b5 (b4 q6h (F (G q5Q))) (E (a3 (O (H q7n)) (h6 (c4 gi q7V (b5 (O (H q89)) (E M4 a6) (H (G q3))) (c0 q66 (b5 (N (H q89)) (E Kz a6) (F (G q3))))))) a6) (I (G q3))) (c0 (N (I q53)) (c4 63 q5q (b5 (b4 q6h (I (G q5Q))) (E U8 (E jG a6)) (G (G q3))) (c0 (N (F q53)) (c4 ft q5g (b5 (b4 q6h (G (G q5Q))) (E (a3 (N (H q7n)) T6) a6) (H (H q4))) (c0 (N (H q7p)) (c4 fs q55 (b5 (b4 q6h (H (H q5R))) (E mY (E (a8 3839 Dt) (E Ly (E (a8 3839 A4) (E (a3 (O (G q7n)) Dq) (E Lq (E (e0 (O (F q89)) (E (a8 3839 Co) (E (a8 3839 A4) (E (a8 3839 Mb) (E mY (E (a8 3839 mZ) a6))))) (F (H q4))) (E (a8 3839 (m6 (N (F q89)) (E U9 (E Cu (E Ds (E S7 (E Co (E iH (E kB (E y6 (E H1 (E lH (E N6 (E G6 (E Db (E Mv (E Jv (E s1 (E Ij (E Dj (E At a6))))))))))))))))))) q4g)) (E (a8 3839 Dj) a6))))))))) q4h) (c0 (O (H q7p)) (c4 gi q5D (b5 (b4 q6h (F (H q5R))) (E Dq a6) (I (H q4))) (c0 (N (G q7o)) (c4 fu q4T (b5 (b4 q6h (I (H q5R))) (E Kz a6) (G (H q4))) (c0 (O (G q7o)) (c4 gb q6f (b5 (b4 q6h (G (H q5R))) (E Bd a6) (H (F q4))) (c0 (N (I q7o)) (c4 fv q4Z (b5 (b4 q6h (H (F q5R))) (E L6 a6) (F (F q4))) (c0 (O (I q7o)) (b5 (b4 q6h (F (F q5R))) (E (a9 U9) (E (a9 Dr) (E (a9 Hc) (E (a9 Un) (E (a9 y6) (E (a9 H5) (E (a9 H1) (E (a9 V8) (E (a9 Kx) (E (a9 G6) (E (a9 Db) (E (a9 Dt) (E (a9 Cu) (E (a9 Ds) a6)))))))))))))) vK))))))))))))))))))))))
lemma Up:U rz dt 9:=e0 (O (I q89)) (E Bu (E Kq (E Br (E V1 (E Kd (E Jd a6)))))) (I (F q4))
lemma Uq:a4 gq ea 10 []:=c4 fv (O (I q5B)) (b5 (b4 q6i (I (F q5R))) (E (b8 q6t Up) a6) (G (F q4))) (c0 q6c (b5 (b4 q6i (G (F q5R))) (E T9 a6) (H (I q4))))
lemma Ur:U gq ea 10:=h6 Uq
lemma Us:U gq ed 10:=a3 (O (F q7p)) Ur
lemma Hd:U np ec 8:=a3 (N (F q7p)) G7
lemma He:U lq ec 8:=a3 (O (I q7p)) Hd
lemma Ut:U tp ec 9:=a3 (N (I q7p)) Dm
lemma Uu:U gv ed 9:=a3 (O (G q7p)) T9
lemma Hf:U gv eb 9:=a3 (N (G q7p)) Uu
lemma Uv:U tp dx 8:=a3 (O (H q7q)) Lx
lemma Hg:c5 zy 4:=d5 (a3 (N (H q7q)) (a9 V6))
set_option maxHeartbeats 0 in
lemma vL:a7 gv ts ub gk iv 0x239248e38e1 8 [] Qp du=AC:=by decide +kernel
lemma Hh:U gv du 8:=e0 (b4 q5C (I (I q5R))) (E Ma (E T0 (E (a8 3583 V6) (E (a8 3583 Hg) (E (a8 3583 Li) (E (a8 3583 Lj) (E nO a6))))))) vL
lemma Uw:U gv dx 8:=a3 (O (F q7q)) Hh
set_option maxHeartbeats 0 in
lemma vM:a7 gq pf pg fz gn 0x8618e3921 10 [4032,fr] Qq eg=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma vN:a7 gv ts ub gk ib 0x248e38e3 8 [4032,gi,fr,ft,fs,fu] Qs a5=AC:=by decide +kernel
lemma Hi:c5 gv 8:=d5 (h6 (c4 fr q5p (m7 [] (V9 (by decide) (Uu))) (c0 q4n (c4 4032 q6y (m7 [fr] (V9 (by decide) (T9))) (c0 (N q8I) (c4 gi q5D (m7 [4032,fr] Uw) (c0 (O (H q6I)) (c4 ft q5g (m7 [4032,gi,fr] (V9 (by decide) (Hf))) (c0 (N (G q7q)) (c4 fs q55 (m7 [4032,gi,fr,ft] (a3 (O (I q7q)) Hh)) (c0 (O (G q7q)) (c4 fu q4T (m7 [4032,gi,fr,ft,fs] Hh) (c0 (N (I q7q)) (b5 (b4 q5C (F (G q5R))) (E (a9 D7) (E (a9 Dl) (E (a9 V6) (E (a9 Hg) (E (a9 Li) a6))))) vN))))))))))))))
set_option maxHeartbeats 0 in
lemma vO:a7 gq pf pg fz iv 0x21965864923 10 [63,4032,gi,fr] Qt du=AC:=by decide +kernel
lemma Ux:U gq du 10:=h6 (c4 4032 q7O (m7 [] (b8 q4V Ur)) (c0 q8z (c4 fr q6F (m7 [4032] (b8 q8S Us)) (c0 q8B (c4 gi q7V (b5 (b4 q6i (G (I q5R))) (E (b8 q7E U3) (E (a8 3579 y6) (E (b8 q7E Ma) (E (b8 q7E Jc) (E (b8 q7W Uv) (E (b8 q7W Uw) a6)))))) vM) (c0 (O (H q6I)) (c4 63 q8Q (b5 (b4 q6i (H (G q5R))) (E (b8 (N (F q7q)) Ut) a6) (G (I q4))) (c0 (N (H q6I)) (b5 (b4 q6i (I (G q5R))) (E (a8 3583 Cn) (E (a8 3583 y6) (E (a8 3583 S9) (E U3 (E T0 (E R9 (E (a8 3583 Hi) a6))))))) vO)))))))))
set_option maxHeartbeats 0 in
lemma vQ:a7 gq pf pg fz iq 0x8638e59618669a5 10 [63,4032,fr,fv,ft,fs,fu,gb] Qw dx=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma vR:a7 gq pf pg fz ag5 ag4 10 [63,4032,gi,fr,fv,ft,fs,fu,gb] Qx a5=AC:=by decide +kernel
lemma Uy:c5 gq 10:=d5 (h6 (c4 4032 q6y Uq (c0 q8z (c4 fr q5p (m7 [4032] Us) (c0 q8B (c4 63 q5q (b5 (b4 q6i (H (I q5R))) (E He (E Ut a6)) (F (I q4))) (c0 (O (F q7r)) (c4 ft q5g (b5 (b4 q6i (F (I q5R))) (E Hf a6) (I (I q4))) (c0 (N (H q7r)) (c4 fs q55 (m7 [63,4032,fr,ft] (a3 (O (F q6I)) Ux)) (c0 (O (H q7r)) (c4 fv q4Z (b5 (b4 q6i (G (G q5R))) (E Up a6) (H (G q4))) (c0 (N (G q6I)) (c4 fu q4T (m7 [63,4032,fr,fv,ft,fs] Ux) (c0 (O (G q6I)) (c4 gb q6f (b5 (b4 q6i (H (H q5S))) (E (a3 (N (F q6I)) T9) a6) (F (G q4))) (c0 (N (I q6I)) (c4 gi q5D (b5 (b4 q6i (F (H q5S))) (E (a8 4091 D7) (E (a8 4091 Di) (E (a8 4091 U1) (E (a8 4091 Hi) (E Lx (E Be (E lC (E lP (E Dg (E Uv a6)))))))))) vQ) (c0 (O (I q6I)) (b5 (b4 q6i (I (H q5S))) (E (a9 Me) (E (a9 Hg) (E (a9 G8) (E (a9 Co) (E (a9 G9) (E (a9 Da) (E (a9 S9) (E (a9 Lk) (E (a9 Dl) (E (a9 D7) (E (a9 lV) (E (a9 V6) (E (a9 D8) (E (a9 y6) (E (a9 Kh) (E (a9 Cn) (E (a9 Hi) a6))))))))))))))))) vR))))))))))))))))))))
lemma Uz:c5 aj6 10:=d5 (a3 (N (F q7r)) (a9 Uy))
abbrev Pw:=l5 d0 iy Qy fk
abbrev uZ:=u7 d0 iy lg ga me
abbrev wQ:List g9:=[⟨0,BO ak5 (g3 Pw),Pw⟩]
set_option maxHeartbeats 0 in
lemma vS:wQ.all (uZ 14)=AC:=by decide +kernel
lemma Hj:U wy dv 5:=a3 (I q8X) Cr
lemma Hk:U wz dv 5:=a3 (O (G q8X)) Cq
lemma Q6:U s4 dv 5:=a3 (N (G q8X)) Kr
lemma Hl:U ky dv 7:=e0 (N (I q89)) (E Hj (E Q6 (E Hk a6))) (H (H q5))
set_option maxHeartbeats 0 in
lemma vT:a7 gg jo kt gc gn 0x9238e3861 9 [fv,fs,fu,fx] Rc dv=AC:=by decide +kernel
lemma Va:U gg dv 9:=h6 (c4 fx (N (G q5F)) (m7 [] (b8 q8E Bl)) (c0 q8v (c4 fv (O (G q5F)) (m7 [fx] (b8 (F q8X) (e0 (b4 q5b (F (F q5S))) (E G7 a6) (G (G q4))))) (c0 (O (I q52)) (c4 fs q8Y (b5 (b4 q5b (G (F q5S))) (E Jg a6) (F (H q5))) (c0 (I q5F) (c4 fu (H q5F) (m7 [fv,fs,fx] (b8 q5o Cx)) (c0 (O (F q5F)) (b5 (b4 q5b (I (F q5S))) (E Lp (E Hl (E Q6 (E Hj (E Hk (E T2 a6)))))) vT)))))))))
lemma Hm:U lv dv 7:=a3 (H q8Z) Ct
set_option maxHeartbeats 0 in
lemma vU:a7 gl lh mf gh gn 0x8228a4925 10 [] Re dv=AC:=by decide +kernel
lemma Hn:c5 gg 8:=d5 (h6 (c4 fv q4Z (b5 (b4 q5b (G (G q5S))) (E G7 a6) (H (I q5))) (c0 q6c (c4 fu q4T (b5 (b4 q5b (H (H q5T))) (E gE a6) (F (I q5))) (c0 q8V (c4 fs q55 (m7 [fv,fu] (V9 (by decide) (Ld))) (c0 (O (G q4r)) (c4 fq q5s (b5 (b4 q5b (F (H q5T))) (E Hl a6) (I (I q5))) (c0 (O (G q8Z)) (c4 fx q5E (m7 [fq,fv,fs,fu] (V9 (by decide) (Bl))) (c0 (I q8Z) (b5 (b4 q5b (I (H q5T))) (E (a9 U7) (E (a9 H5) (E (a9 H3) (E (a9 T3) (E (a9 U6) a6))))) (G (I q5))))))))))))))
set_option maxHeartbeats 0 in
lemma vV:a7 gl lh mf gh iq 0x8e4964865924861 10 [63,fr,fq,fv,fs,fu,fx,gb] Rp a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma vW:a7 gl lh mf gh it 0x21965921921924 10 [fq,fv,fs,fu,fx,gb] Rv ed=AC:=by decide +kernel
lemma Ho:c5 gl 10:=d5 (h6 (c4 fq q5s (b5 (b4 q4S (H (I q5S))) (E Kf (E (a8 4063 Mb) (E (a8 4063 H0) (E kH (E Hm (E Va a6)))))) vU) (c0 q7t (c4 fr q5p (c4 fx (N (F q8k)) (b5 (b4 q4S (H (F q5T))) (E Mo a6) (H (G q5))) (c0 (I q8k) (c4 fs (H q8k) (b5 (b4 q4S (F (F q5T))) (E lZ a6) (F (G q5))) (c0 (O (F q8k)) (c4 fu (O (G q90)) (b5 (b4 q4S (I (F q5T))) (E Kv a6) (I (G q5))) (c0 (N (G q90)) (c4 gb (F q90) (b5 (b4 q4S (G (F q5T))) (E lY a6) (G (G q5))) (c0 (I q90) (c4 fv (N (G q8l)) (b5 (b4 q4S (H (I q5T))) (E (b8 q7I G7) a6) (H (H q6))) (c0 (H q90) (b5 (b4 q4S (F (I q5T))) (E (a8 4079 S9) (E (a8 4079 Jz) (E (a8 4079 Hn) (E (a8 4079 U7) (E (a8 4079 T4) (E (a8 4079 H0) (E Mn (E nT (E (a8 4079 Dp) a6))))))))) vW))))))))))) (c0 (O (G q8k)) (c4 63 q5q (b5 (b4 q4S (F (I q5S))) (E He (E Hd a6)) (I (H q5))) (c0 (O (G q8l)) (c4 fu q4T (b5 (b4 q4S (I (I q5S))) (E Cx a6) (G (H q5))) (c0 (I q8l) (c4 fs q55 (b5 (b4 q4S (G (I q5S))) (E Ld a6) (H (F q5))) (c0 (N (F q8l)) (c4 fx q5E (b5 (b4 q4S (H (G q5S))) (E Ke a6) (F (F q5))) (c0 (O (F q8l)) (c4 gb q6f (b5 (b4 q4S (F (G q5S))) (E (a8 2047 G8) (E Lr (E Iz (E (a3 (F q8Z) Lo) (E Lo a6))))) (I (F q5))) (c0 (H q8l) (c4 fv q4Z (b5 (b4 q4S (I (G q5S))) (E Bu a6) (G (F q5))) (c0 (N (G q8Z)) (b5 (b4 q4S (G (H q5T))) (E (a9 T4) (E (a9 Hn) (E (a9 Mb) (E (a9 G8) (E (a9 U6) (E (a9 Dp) (E (a9 H0) (E (a9 Dl) (E (a9 lD) (E (a9 jB) a6)))))))))) vV))))))))))))))))))
abbrev Px:=l5 d0 iy Rw dw
abbrev vA:=u7 d0 iy lg ga iq
abbrev wR:List g9:=[⟨0,BO 0xa649249e59639e2 (g3 Px),Px⟩]
set_option maxHeartbeats 0 in
lemma vX:wR.all (vA 14)=AC:=by decide +kernel
abbrev Py:=l5 d0 iy Rx eh
abbrev vB:=u7 d0 iy lg ga jb
abbrev wS:List g9:=[⟨0,BO 0x9258e4 (g3 Py),Py⟩]
lemma vY:wS.all (vB 14)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma vZ:a7 gu my og gj ij 0x8619229248a2 10 [63,fw,fr,fq,fv,ft,fs,fu,fx] Sh a5=AC:=by decide +kernel
lemma Hp:c5 gu 10:=d5 (h6 (c4 fr q5p (b5 (b4 q57 (H (G q5T))) (E mU (E mB a6)) (F (H q6))) (c0 q4n (c4 fq q5s (b5 (b4 q57 (F (G q5T))) (E M8 (E Ls a6)) (I (H q6))) (c0 q6z (c4 fw q68 (b5 (b4 q57 (I (G q5T))) (E Lv (E mC a6)) (G (H q6))) (c0 q6A (c4 63 q5q (b5 (b4 q57 (G (G q5T))) (E Lt (E Lw a6)) (H (F q6))) (c0 q7S (c4 ft q5g (b5 (b4 q57 (H (H q5U))) (E Bx a6) (F (F q6))) (c0 (N (F q5d)) (c4 fx q5E (b5 (b4 q57 (F (H q5U))) (E mO a6) (I (F q6))) (c0 (N (G q91)) (c4 fs q55 (b5 (b4 q57 (I (H q5U))) (E mT a6) (G (F q6))) (c0 (O (G q91)) (c4 fu q4T (b5 (b4 q57 (G (H q5U))) (E Cy a6) (H (I q6))) (c0 (I q91) (c4 fv q4Z (b5 (b4 q57 (H (F q5U))) (E L6 a6) (F (I q6))) (c0 (F q91) (b5 (b4 q57 (F (F q5U))) (E (a9 L9) (E (a9 Ka) (E (a9 Es) (E (a9 U7) (E (a9 D6) (E (a9 Cc) (E (a9 mR) (E (a9 R2) a6)))))))) vZ))))))))))))))))))))
abbrev Pz:=l5 d0 iy Si ed
abbrev vC:=u7 d0 iy lg ga tj
abbrev wT:List g9:=[⟨0,BO 0x239259e49e59638e6 (g3 Pz),Pz⟩]
set_option maxHeartbeats 0 in
lemma wA:wT.all (vC 14)=AC:=by decide +kernel
lemma Vb:c5 al9 6:=d5 (a3 (O (F q8m)) (a9 G4))
lemma Hq:c5 tz 6:=d5 (a3 (N (F q8m)) (a9 Vb))
lemma Hr:c5 xb 7:=d5 (a3 (I q8m) (a9 U5))
set_option maxHeartbeats 0 in
lemma wB:a7 ad6 vc 1493808192 fz iq 0x8a28a18a58a4922 9 [] Sj dx=AC:=by decide +kernel
lemma Vc:c5 rm 8:=m6 (N (G q89)) (E D6 (E Er (E H0 (E N7 (E Eq a6))))) (I (I q6))
lemma Hs:c5 ir 8:=d5 (a3 (N (G q8m)) (a9 Vc))
lemma Ak:c5 ja 8:=d5 (a3 (H q8n) (a9 Hs))
set_option maxHeartbeats 0 in
lemma wC:a7 ae7 vh 1226371392 fz ag0 af8 9 [] Sl a5=AC:=by decide +kernel
lemma Vd:U zk dx 10:=e0 (O (F B8)) (E Dd a6) (H (G q6))
lemma Ve:U kz du 8:=h6 (c4 gi q7V (b5 (b4 (N q8i) (H (G q5U))) (E Jl a6) (I (H q7))) (c0 q66 (b5 (b4 (N q8i) (F (G q5U))) (E (a8 3583 D6) a6) (G (H q7)))))
set_option maxHeartbeats 0 in
lemma wD:a7 lj nz ah8 fz it 0x218a59238a2920 9 [fv,fu] Tc a5=AC:=by decide +kernel
lemma Vf:c5 lj 9:=d5 (h6 (c4 fv q4Z (b5 (b4 (N (F g4)) (H (H q5V))) (E S8 (E jZ a6)) (H (I q7))) (c0 q6c (c4 fu q4T (b5 (b4 (N (F g4)) (F (H q5V))) (E Ve a6) (F (I q7))) (c0 q8V (b5 (b4 (N (F g4)) (I (H q5V))) (E (a9 Hs) (E (a9 Eo) (E (a9 L4) (E (a9 G4) (E (a9 iM) (E (a9 V7) (E (a9 (d5 (a3 (I q8n) (a9 At)))) (E (a9 Lm) (E (a9 U4) a6))))))))) wD))))))
set_option maxHeartbeats 0 in
lemma wE:a7 jc sr ug fy me ak6 11 [fv,fs,fu,fx,gb] Td dx=AC:=by decide +kernel
lemma Vg:c5 6922266 4:=d5 (a3 (N (F q8o)) (a9 Lc))
abbrev Qa:=l5 d0 iy Tg dx
abbrev vD:=u7 d0 iy lg ga jz
abbrev Ha:List g9:=[⟨0,BO vm (g3 Qa),Qa⟩]
abbrev F8:=Ha.flatMap (fun s=>u6 d0 ga jz 13 (AC,s))
abbrev F6:=Ae d0 iy lg ga jz 13
set_option maxHeartbeats 0 in
lemma tZ:(F8.take 1).all (F6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uA:((F8.drop 1).take 1).all (F6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uB:((F8.drop 2).take 3).all (F6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uC:((F8.drop 5).take 8).all (F6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uD:((F8.drop 13).take 6).all (F6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uE:(F8.drop 19).all (F6)=AC:=by decide +kernel
lemma uV:F8.all (F6)=AC:=Ep tZ (E0 uA (E0 uB (E0 uC (E0 uD uE))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wF:Ha.all (vD 14)=AC:=X0 d0 iy lg ga jz 11 Ha (by decide +kernel) uV
lemma Vh:U kj du 10:=h6 (c4 gi q7V (b5 (b4 (O (I g4)) (G (F q5V))) (E M4 a6) (H (G q7))) (c0 q66 (b5 (b4 (O (I g4)) (H (I q5V))) (E Bc a6) (F (G q7)))))
lemma Vi:c5 tc 8:=d5 (a3 (N (G q8o)) (a9 U9))
set_option maxHeartbeats 0 in
lemma wG:a7 gx mq ol gw mo an3 11 [63,4032,gi,fw,fq,fv,ft,fu,fx,gb] Tr a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma wH:a7 rk ab2 631848 jm gn 0x8a0965965 10 [] Tt dz=AC:=by decide +kernel
lemma Vj:c5 gx 11:=d5 (h6 (c4 ft q5g (b5 (b4 q58 (F (I q5V))) (E (a3 (O (G q8o)) Vh) a6) (I (G q7))) (c0 q7F (c4 fv q4Z (b5 (b4 q58 (I (I q5V))) (E kD (E T6 a6)) (G (G q7))) (c0 (N (H q5X)) (c4 fu q4T (b5 (b4 q58 (G (I q5V))) (E Vh a6) (H (H q8))) (c0 q8J (c4 fx q5E (b5 (b4 q58 (G (H p4))) (E (e0 (N (I B8)) (E T1 (E S2 (E G2 (E fW (E (a3 (O (F q8p)) T6) (E oC a6)))))) wH) a6) (G (F q8))) (c0 (N (F q8p)) (c4 gi q5D (b5 (b4 q58 (H (G q5V))) (E Dd a6) (F (H q8))) (c0 (H q8p) (c4 fq q5s (b5 (b4 q58 (F (G q5V))) (E kM a6) (I (H q8))) (c0 (N (G q92)) (c4 fw q68 (b5 (b4 q58 (I (G q5V))) (E Cf a6) (G (H q8))) (c0 (O (G q92)) (c4 4032 q6y (b5 (b4 q58 (G (G q5V))) (E kN a6) (H (F q8))) (c0 (I q92) (c4 gb q6f (b5 (b4 q58 (H (H p4))) (E iY a6) (F (F q8))) (c0 (F q92) (c4 63 q5q (b5 (b4 q58 (I (H p4))) (E U8 a6) (I (F q8))) (c0 (H q92) (b5 (b4 q58 (F (H p4))) (E (a9 I1) (E (a9 H1) (E (a9 U5) (E (a9 Hr) (E (a9 U9) (E (a9 Cd) (E (a9 Q7) (E (a9 Jb) (E (a9 Vi) (E (a9 T3) (E (a9 iZ) (E (a9 fU) (E (a9 Dr) (E (a9 Vg) a6)))))))))))))) wG))))))))))))))))))))))
lemma Ht:U wn dv 7:=a3 (I q8p) Cs
lemma Vk:U pa dv 7:=a3 (O (G q8p)) Ht
lemma Vl:U pu dv 7:=a3 (N (G q8p)) Vk
lemma Vm:U ad3 dv 7:=a3 (H q8q) Vl
lemma Vn:U wt dv 5:=e0 (O (G B8)) a6 (I (I q8))
set_option maxHeartbeats 0 in
lemma wI:a7 lu aa9 am2 gh it 0x229228a28a4924 10 [fs,fu] Tz dv=AC:=by decide +kernel
lemma Vo:c5 ae3 8:=d5 (a3 (O (G q8q)) (a9 Dp))
set_option maxHeartbeats 0 in
lemma wJ:a7 jd s3 uf fz gn 0x864921862 10 [fv,ft,fs,fu,fx] Ue dv=AC:=by decide +kernel
lemma Vp:c5 rt 6:=d5 (a3 (O (G q8r)) (a9 Mz))
abbrev Qb:=l5 d0 iy Ug dv
abbrev vE:=u7 d0 iy lg ga zd
abbrev wU:List g9:=[⟨0,BO zb (g3 Qb),Qb⟩]
set_option maxHeartbeats 0 in
lemma wK:wU.all (vE 14)=AC:=by decide +kernel
abbrev Qc:=l5 d0 iy Ui ec
abbrev vF:=u7 d0 iy lg ga gn
abbrev wV:List g9:=[⟨0,BO 0x925964925 (g3 Qc),Qc⟩]
lemma wL:wV.all (vF 14)=AC:=by decide +kernel
abbrev Qd:=l5 d0 iy Uj ee
abbrev vG:=u7 d0 iy lg ga tj
abbrev wW:List g9:=[⟨0,BO 0x259e79249a49248e4 (g3 Qd),Qd⟩]
lemma wM:wW.all (vG 14)=AC:=by decide +kernel
abbrev Qe:=l5 d0 iy Uk (B 4095)
abbrev vH:=u7 d0 iy lg ga kg
abbrev Hb:List g9:=[⟨0,BO wj (g3 Qe),Qe⟩]
abbrev K8:=Hb.flatMap (fun s=>u6 d0 ga kg 13 (AC,s))
abbrev K6:=Ae d0 iy lg ga kg 13
set_option maxHeartbeats 0 in
lemma uF:(K8.take 6).all (K6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uG:((K8.drop 6).take 12).all (K6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uH:((K8.drop 18).take 11).all (K6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uI:((K8.drop 29).take 8).all (K6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma uJ:(K8.drop 37).all (K6)=AC:=by decide +kernel
lemma uW:K8.all (K6)=AC:=Ep uF (E0 uG (E0 uH (E0 uI uJ)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:Hb.all (vH 14)=AC:=X0 d0 iy lg ga kg 11 Hb (by decide +kernel) uW
abbrev tK:List ℕ:=[3055,3067,3069,3039,3070,3063,3071,4015,4027,4029,3999,4030,4023,4031,2031,2043,2045,2015,2046,2039,2047,3567,3579,3581,3551,3582,3575,3583,3823,3835,3837,3807,3838,3831,3839,3951,3963,3965,3935,3966,3959,3967,4079,4091,4093,4063,4094,4087,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:d8 d0 i1 lg ga 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sG:(v5 ga 0 0 14 [] d0 (l5 d0 i1 [] a5)).all (fun s=>tK.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sK:c5 d0 14:=sI tO i6 sG (E (i9 i6 j0 (O (G q6v)) oD) (E (x5 (b4 q6j (F (H q5H))) (E (b8 q8e Bi) (E (b8 q7w gT) (E Jk (E (a3 (N (H q67)) Jm) (E (e0 (O (F q82)) (E gQ (E (b8 q7w gV) (E Bk (E Mt a6)))) q3t) (E (b8 q8e gW) a6)))))) q3u) (E (i9 i6 j0 (N (G q5c)) (b8 q4k jL)) (E (i9 i6 j0 (O (H q6n)) hE) (E (i9 i6 j0 (N (H q6n)) hQ) (E (i9 i6 j0 (O (F q6n)) hH) (E (i9 i6 j0 (N (F q6n)) jL) (E (i9 i6 j0 (O (H q5A)) (e0 (N (H q85)) (E (a8 4015 I2) (E (b8 q7J Ek) (E (b8 q7J Ee) (E (b8 q7I G7) (E (b8 q7I H9) (E (b8 q7J Kp) (E jT a6))))))) (H (G r6)))) (E (i9 i6 j0 (O (G q79)) (b8 q4B kF)) (E (i9 i6 j0 (N (G q5B)) (b8 q6u Ku)) (E (i9 i6 j0 (O (H q7a)) jW) (E (i9 i6 j0 (N (H q7a)) kE) (E (i9 i6 j0 (O (F q7a)) jX) (E (i9 i6 j0 (N (F q7a)) (e0 (O (H q87)) (E kF a6) (H (I r8)))) (E (i9 i6 j0 (O (I q7c)) (b8 (N (I q7c)) U0)) (E (i9 i6 j0 (O (G q7c)) (b8 q7A U0)) (E (i9 i6 j0 (N (G q7c)) Bq) (E (i9 i6 j0 (O (H q61)) (b8 q7R U0)) (E (i9 i6 j0 (N (I q61)) kY) (E (i9 i6 j0 (O (G q61)) (b8 (N (G q61)) U0)) (E (i9 i6 j0 (O (H q6b)) U0) (E (i9 i6 j0 (O (F q7e)) (b8 (N (G q6b)) La)) (E (x5 (b4 q6j (I (H q5O))) (E (b8 q7W lX) (E lG (E (b8 q7W Dd) (E M4 (E gU (E Jm a6)))))) q47) (E (i9 i6 j0 (N (I q64)) Bs) (E (i9 i6 j0 (O (G q64)) Jn) (E (i9 i6 j0 (N (G q64)) Kw) (E (i9 i6 j0 (O (H q6q)) (b8 q8O La)) (E (i9 i6 j0 (N (H q6q)) La) (E (i9 i6 j0 (O (G q6q)) (e0 (b4 q6a (G (H q5O))) (E Ci (E (b8 q93 Ix) (E (b8 q93 R3) (E (b8 q93 M1) (E lZ (E (a3 (O (I q6q)) Ci) a6)))))) (I (F q1)))) (E (x5 (b4 q6j (G (H q5S))) (E (b8 q4s By) (E (b8 q4s R5) (E (b8 q4s Lq) (E (b8 q4s lU) (E (b8 q4s (e0 (O (I q88)) (E Dm (E R5 (E Is (E V4 (E jU (E lL a6)))))) q48)) (E (a8 3835 mS) (E (a8 3835 Lz) (E (a8 3835 Uo) (E (b8 q4s Le) (E (b8 q4s (a3 (N (I q6g)) mW)) (E (a8 3835 Uz) (E (a8 3835 Ik) (E (a8 3835 U4) (E (b8 q4s lM) (E (a8 3835 mZ) a6))))))))))))))) vS) (E (i9 i6 j0 (O (I q7r)) (b8 q5l Ku)) (E (i9 i6 j0 (N (I q7r)) (e0 (b4 q57 (H (F q5S))) (E (b8 q6H M8) (E (b8 q6H R4) (E (b8 q5n Ba) (E (b8 q6H T2) (E (b8 q5n M1) (E gX (E (b8 q6H Ls) a6))))))) (I (G q4)))) (E (i9 i6 j0 (N (G q7r)) (a3 (O (G q7r)) Kw)) (E (i9 i6 j0 (H q8X) jV) (E (x5 (b4 q6j (I (I q5T))) (E (a8 3839 Lz) (E nY (E (a8 3839 Ho) (E By (E Ly (E M1 (E (a3 (N (G q8k)) Dq) (E Lq (E Dm (E Cj a6)))))))))) vX) (E (i9 i6 j0 (H q8s) (b8 (O (F q8s)) Cv)) (E (x5 (b4 q6j (G (I q5T))) (E (b8 q8x Hf) (E (b8 q8x Ja) (E (a3 (I q8s) (a3 (N (F q8s)) M4)) (E (a3 (O (G q8s)) Jm) a6)))) vY) (E (i9 i6 j0 (N (G q8s)) S3) (E (i9 i6 j0 (H q7X) (b8 (O (F q7X)) Cv)) (E (i9 i6 j0 (I q7X) (a3 (N (F q7X)) Bq)) (E (i9 i6 j0 (N (G q7X)) (a3 (O (G q7X)) kY)) (E (i9 i6 j0 (H q91) Cv) (E (x5 (b4 q6j (I (F q5U))) (E Ek (E (a8 4079 Hp) (E (a8 4079 Ho) (E Jw (E hV (E Ee (E Kp (E nZ (E iI (E Dn (E iV a6))))))))))) wA) (E (x5 (b4 q6j (I (F q5V))) (E Bf (E (a3 (H q8m) Mu) (E (a8 4091 Cd) (E (a8 4091 Kc) (E (e0 (O (G q89)) (E (a8 4091 T7) (E (a8 4091 Lc) (E (a8 4091 Db) (E (a8 4091 R1) (E (a8 4091 As) (E Dk (E (a8 4091 Hr) (E (a8 4091 (d5 (a3 (O (G q8m)) (a9 G4)))) (E (a8 4091 Hq) (E (a8 4091 Vb) a6)))))))))) wB) (E (a8 4091 (m6 (O (H B8)) (E Ak (E M0 (E Dt (E T7 (E Bh (E Il (E Hq (E H2 (E Kx (E D7 (E U6 (E Ar (E U1 (E Di (E Lg (E U2 (E Dj (E Ll a6)))))))))))))))))) wC)) (E (e0 (N (H B8)) (E Dd a6) (G (I q6))) (E (a3 (O (F q8n)) Vd) (E Vd (E Dc (E Bi (E (h6 (c4 fx q7u (b5 (b4 q6r (G (F q5U))) (E (b8 q7w mP) a6) (F (G q6))) (c0 q8v (c4 fs (O (F q64)) (b5 (b4 q6r (H (I q5U))) (E (b8 q4s mM) a6) (I (G q6))) (c0 (O (F q8o)) (c4 gb q8y (b5 (b4 q6r (F (I q5U))) (E (a3 (N (F q8n)) Cw) a6) (G (G q6))) (c0 (H q8o) (c4 fu q7P (b5 (b4 q6r (G (I q5U))) (E (e0 (b4 q7U (I (I q5U))) (E lG a6) (H (H q7))) a6) (F (H q7))) (c0 (N (G q8n)) (c4 fv q7x (b5 (b4 q6r (H (F q5V))) (E (b8 q4B Cm) a6) (I (I q7))) (c0 (O (G q8n)) (b5 (b4 q6r (G (H q5V))) (E (a8 4091 Bg) (E (a8 4091 gN) (E (a8 4091 U4) (E (a8 4091 Lu) (E (a8 4091 V7) (E (a8 4091 A4) (E (a8 4091 G9) (E (a8 4091 B9) (E (a8 4091 L8) (E (a8 4091 G4) (E (a8 4091 Lm) (E (h6 (c4 fu q7P (b5 (N (F B8)) (E Mq a6) (I (F q7))) (c0 q7M (b5 (O (I B8)) (E (a8 4091 U4) (E (a8 4091 V7) (E Bf (E (a8 4091 A4) (E Ao a6))))) (G (F q7)))))) (E (a8 4091 (d5 (h6 (c4 fu q4T (b5 (b4 q7U (I (G q5U))) (E Ve a6) (H (F q7))) (c0 q7M (b5 (b4 q7U (G (G q5U))) (E (a9 Bh) (E (a9 G9) (E (a9 A4) (E (a9 L8) (E (a9 L4) (E (a9 Vc) a6)))))) (F (F q7)))))))) (E (a8 4091 Vf) (E (a8 4091 mL) a6))))))))))))))) wE)))))))))))) (E lX (E (a8 4091 G4) (E (a8 4091 Dt) (E (a8 4091 kA) (E (a8 4091 T5) (E Dk (E Df (E (a8 4091 Ik) (E mV (E (a8 4091 R1) (E (a8 4091 Jb) (E (a8 4091 Vf) (E (a8 4091 Il) (E (a8 4091 Kk) (E (a8 4091 T7) (E (a8 4091 Hq) (E M7 (E (e0 (b4 (O (I g4)) (F (F q5V))) (E (a8 4091 R1) (E (a8 4091 jE) (E (a8 4091 Kk) (E (a8 4091 T5) (E (a8 4091 R0) (E (a8 4091 Vg) (E (a8 4091 U5) (E (a8 4091 Hr) a6)))))))) (G (I q7))) a6)))))))))))))))))))))))))))))) wF) (E (i9 i6 j0 (I q8o) Ku) (E (x5 (b4 q6j (F (G p4))) (E M8 (E (a8 4063 Vj) (E Lp (E (a8 4063 Ak) (E Va (E Ht (E Vm (E Vl (E Vk (E kI (E kP (E mJ (E (h6 (c4 fs q8Y (b5 (b4 (O (G g4)) (H (F p4))) (E Jg a6) (H (I q8))) (c0 (N (F q8q)) (c4 fu (H q5F) (b5 (b4 (O (G g4)) (F (F p4))) (E lB a6) (F (I q8))) (c0 (O (F q8q)) (b5 (b4 (O (G g4)) (I (F p4))) (E Hj (E Q6 (E Hk (E Hl (E Ht (E Hm (E Cs (E Vn (E (e0 (O (N (G B8))) (E Q6 (E Vn a6)) (G (I q8))) a6))))))))) wI)))))) (E (h6 (c4 fv (O (G q5F)) (b5 (b4 q6s (G (F p4))) (E (a3 (I q8q) Cg) a6) (H (G q8))) (c0 q6c (c4 fs q8Y (b5 (b4 q6s (H (I p4))) (E (b8 q5n Dm) a6) (F (G q8))) (c0 (I q8r) (c4 fx (N (G q5F)) (b5 (b4 q6s (H (G p4))) (E gY a6) (O fT)) (c0 (N (F q8r)) (c4 fu (H q5F) (b5 (b4 q6s (F (I p4))) (E (b8 q5o lF) a6) (I (G q8))) (c0 (O (F q5F)) (c4 ft (H q8r) (b5 (b4 q6s (I (I p4))) (E (b8 (O (F q7X)) kV) a6) (G (G q8))) (c0 (O (F q8r)) (b5 (b4 q6s (G (I p4))) (E Vm (E (a8 4063 Vo) (E (a8 4063 Ak) (E Q6 (E Kr (E (a3 (N (G q8q)) In) a6)))))) wJ)))))))))))) (E kO (E Hm (E Cs (E (a8 4063 N7) (E (a8 4063 Vp) (E Ip a6)))))))))))))))))))) wK) (E (x5 (b4 q6j (I (G p4))) (E Hd (E (a3 (N (G q8r)) Cf) (E Do (E He (E U8 (E (e0 (N (N (G B8))) (E Je (E mF (E mE (E nX (E nV (E nW a6)))))) (N fT)) a6)))))) wL) (E (x5 (b4 q6j (O (G (G p4)))) (E mD (E (a8 4087 Hp) (E jH (E mX (E (a8 4087 Bz) (E (a8 4087 Kb) (E Kg (E mK (E (a8 4087 Vp) (E (a8 4087 jK) (E (a8 4087 Ak) a6))))))))))) wM) (E (x5 (b4 q6j (N (G (G p4)))) (E (a8 4095 Lu) (E (a8 4095 Hs) (E (a8 4095 Q7) (E (a8 4095 Ka) (E (a8 4095 Kb) (E (a8 4095 lW) (E (a8 4095 Cd) (E (a8 4095 iR) (E (a8 4095 M0) (E (a8 4095 T4) (E (a8 4095 Vo) (E (a8 4095 R2) (E (a8 4095 Hc) (E (a8 4095 Vi) (E (a8 4095 Un) (E (a8 4095 Um) (E (a8 4095 Hn) (E (a8 4095 Hp) (E (a8 4095 Bz) (E (a8 4095 Ho) (E (a8 4095 Vj) (E (a8 4095 Uz) (E (a8 4095 Uy) (E (a8 4095 mS) (E (a8 4095 Lz) (E (a8 4095 Uo) a6)))))))))))))))))))))))))) wN) a6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Ad:List (Nat×Nat):=[(15,13),(13,16),(15,17),(27,25),(27,28),(25,29),(13,33),(15,31),(17,34),(14,32),(16,35),(12,30),(17,21),(16,19),(15,22),(14,20),(13,23),(12,18),(3,1),(4,5),(5,9),(4,7),(3,10),(2,8),(1,11),(0,6)]
abbrev C3:Nat:=2533013106
lemma Oo:C3≠0/\C3≠d0:=by decide +kernel
lemma rG:y7 (Pp.map (fun p=>(C3:ℕ).testBit (6*p.1.val+p.2.val)))=C3:=by decide +kernel
lemma sS:m8 Ad d0=d0:=by decide +kernel
lemma sE:m8 Ad C3=i1&&&d0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sD:(N0 d0).image (m8 Ad)=N0 d0:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Gs g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(2533013106:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j4 d0 (N0 d0) (h8 B6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp tP i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h8 B6 i=0
      . exact Or.inl hx0
      . by_cases hx1:h8 B6 i=d0
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (sO Ps (Nat.le_of_not_lt h))
 have hfin:h8 (Q0 C.gates B6) C.output=C3:=by
  rw [← rG,h8,sV,List.map_map]
  congr 1;unfold B6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O6 (nu2:=1) (sW C3 C.gates hF Oo.1 Oo.2 12 B6 (N0 d0) Ps uN hinv C.output hfin) hs (by rw [oW];exact hN)
 have moved:=Ns Ad d0 C3 14 1 (N0 d0) hb
 rw [sS,sE,sD] at moved
 exact sK moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem vI (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (2533013106:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124705__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Gv:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,1]⟩,⟨.or,[8,11]⟩,⟨.or,[9,11]⟩,⟨.or,[2,7]⟩,⟨.and,[12,13]⟩,⟨.or,[1,8]⟩,⟨.and,[3,14]⟩,⟨.or,[15,16]⟩,⟨.or,[10,17]⟩,⟨.or,[5,19]⟩,⟨.or,[18,20]⟩,⟨.or,[19,22]⟩,⟨.and,[21,22]⟩,⟨.not,[24]⟩,⟨.and,[23,25]⟩],26⟩
theorem uY:PEqualNP.MetaComplexity.FanInTwo Gv:=by
 intro g hg
 simp only [Gv,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124705__k15_aux
open PEqualNP.Outside.V_meta_124705__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124705__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2533013106 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Gv, uY, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => vI C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
