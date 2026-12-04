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
namespace PEqualNP.Outside.V_meta_124940__k15_aux
open Bool renaming rec → AA, false → AB, true → AC, or_eq_false_iff → BO, toNat_true → BP, and_self → CA
open List renaming rec → AD, singleton_append → AF, range → AH, eq_nil_of_length_eq_zero → AI, append_nil → AK, reverse_append → AL, reverse_perm → AM, reverse_reverse → AO, any_map → AP, Perm → AV, getD_cons_zero → BB, getD_cons_succ → BC, map_append → BD, append_of_mem → BE, any_eq_false → BG, getElem?_eq_none → BH, mem_append_right → BJ, mem_flatMap → BK, filter_cons → BL, reverse_nil → BM, perm_middle → BN, reverse → BT, toFinset_cons → BV, mem_singleton → BW, getElem?_map → BY
open Nat renaming rec → AE, zero_lt_succ → AG, pred → AN, testBit_mod_two_pow → AS, testBit_div_two_pow → AT, succ_lt_succ → BA, testBit_shiftRight → BF, le_succ_of_le → BX, xor_assoc → BZ, mul → CB, sub → CC, pow → CD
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
def l6:ℕ->ℕ->ac α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l6 k (nu - 1) (insert z av))
def n7:ℕ->ℕ->ac α->ac α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n7 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n7 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n7 u (un - 1) (insert z d) av)
def Mm (isU:aa) (A:ac α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def u0 (isU:aa) (s:ac α) (z:α) (s':ac α):Prop:=∃ A d:ac α,Mm bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j0:ℕ->W α->ac α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (u0 bop uop AB s z s'/\j0 nu zs s') \/
   (0 < nu/\u0 bop uop AC s z s'/\j0 (nu - 1) zs s')
variable {bop uop goal}
lemma H0 {k e d:ℕ} {o:ac α} (h:l6 bop uop goal k e o) (g:e<=d):l6 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma Y6 {k n c nu2:ℕ} {f:ac α} (h:l6 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l6 bop uop goal n nu2 f:=by
 have i:l6 bop uop goal k nu2 f:=H0 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma L5 {k nu:ℕ} {f e:ac α} (h:l6 bop uop goal k nu f) (c:f ⊆ e):l6 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bR z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bR z c)⟩)
lemma Cr {u un:ℕ} {d j i:ac α} (h:n7 bop uop u un d j) (f:i ⊆ j):n7 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Lc {u un m f:ℕ} {d r:ac α} (p:n7 bop uop u un d r) (s:l6 bop uop goal m f r):l6 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using H0 (L5 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Kp {u un:ℕ} {c d:ac α} (h:n7 bop uop u un c d):n7 bop uop (u+1) un c d:=inl h
lemma Kr {u un:ℕ} {d g:ac α} (h:n7 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n7 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bR z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Ks {u un:ℕ} {d m:ac α} (h:n7 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n7 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AG un,a,h r,z,p,bR z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AG un,x,i,w,j,by simpa[l] using f c⟩)
lemma Kn {u un:ℕ} {h s m:ac α} {z:α} {e:aa} (o:n7 bop uop u un h s) (p:u0 bop uop e s z m):n7 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cm;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);have q:b ∈ s:=c ▸ bs _ (by simp);simpa using Cr (Kr o l q j i) (bR z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bs _ (by simp);simpa using Cr (Ks o l i) (bR z d)
lemma Ko {d c:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal d g s) (i:d<=c):j0 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma La {k nu:ℕ} {l:ac α} (h:l6 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,j0 bop uop goal nu m s:=by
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
    . exact ⟨m,BX d,t,sub,Ko g (by omega)⟩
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
lemma Kg {nu:ℕ} {j:W α} {s:ac α} (h:j0 bop uop goal nu j s):l6 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cx goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bs _ (by simp),
     b,c ▸ bs _ (by simp),o,z,l,L5 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bR z (c ▸ cm);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bs _ (by simp),z,l,L5 m e⟩)
lemma q0 {nu:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a,b}:ac α) c;have o:=cp a {b};simp only[bL] at o;simp only[bc];omega
  . have e:z ∉ c:=fun j=>d (br _ j);have i:=l f;rw[bq e] at i;have m:=ca ({a}:ac α) c;simp only[bL,bc] at m ⊢;omega
lemma kT (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ac α} (h:j0 bop uop goal nu j s):∃ w ∈ s,D w:=by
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
lemma kU (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ac α} (h:j0 bop uop goal 0 e s):∃ w ∈ s,D w:=by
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
lemma Cz (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ac α} (h:j0 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=q0 f;rw[bq e] at l;have o:=ca ({a,b}:ac α) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bq e];simp only[bc] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases bd.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bs _ (by simp),ha⟩
      . exact ⟨b,bs _ (by simp),y⟩
    . exact ⟨w,br _ j,q⟩
  . have e:z ∉ c:=fun m=>d (br _ m);have l:=q0 f;rw[bq e] at l;have o:=ca ({a}:ac α) c;simp only[bL,bc] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ) (goal:ℕ)
def Q2 (isU:aa) (ls:ℕ) (s:ac ℕ) (z:ℕ) (s':ac ℕ):Prop:=∃ A d:ac ℕ,Mm bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n5:ℕ->ℕ->W ℕ->ac ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (Q2 bop uop AB ls s z s'/\n5 nu z zs s') \/
   (0 < nu/\Q2 bop uop AC ls s z s'/\n5 (nu - 1) z zs s')
variable {bop uop goal}
lemma o8 {nu p:ℕ} {j:W ℕ} {s:ac ℕ} (h:n5 bop uop goal nu p j s):j0 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma lA {nu m:ℕ} {i:W ℕ} {s:ac ℕ} (h:n5 bop uop goal nu m i s) (l:s.card=i.length+1):n5 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=q0 (o8 f);rw[bq e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=ca ({a,b}:ac ℕ) c;have h1:=cp a {b};simp only[bL] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bq e];rw[j] at l;simp only[bc] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ br _ q);have o:=q0 (o8 f);rw[bq e] at o;rcases g with ⟨a,rfl,_⟩;have t:=ca ({a}:ac ℕ) c;rw[j] at l;simp only[bL,bc] at t l;omega
lemma mH {o m:aa} {s0 s1 g8:ac ℕ} {c j:ℕ} (h1:u0 bop uop o s0 c s1) (h2:u0 bop uop m s1 j g8) (b2:¬ Q2 bop uop m c s1 j g8):(∃ d2 ⊆ s0,u0 bop uop o d2 c g8)\/(j < c/\∃ sm,u0 bop uop m s0 j sm/\u0 bop uop o sm c g8):=by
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
def M7:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\M7 xs ys)
 | _,_=>False
lemma kZ (c:W ℕ) {e d:W ℕ} (h:M7 e d):M7 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma mX:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ M7 m h:=by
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
def u8 (bop:ℕ->ℕ->ac ℕ) (uop:ℕ->ac ℕ):ℕ->W ℕ->ac ℕ->ac ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (u0 bop uop AB s0 z sm/\u8 bop uop un zs sm s) \/
   (0 < un/\u0 bop uop AC s0 z sm/\u8 bop uop (un - 1) zs sm s)
lemma lN {d e:ℕ} {p q:W ℕ} {f l j:ac ℕ} (r:u8 bop uop d p f l) (s:u8 bop uop e q l j):u8 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma mI {un:ℕ} {c:aa} {p:W ℕ} {f e d:ac ℕ} {z:ℕ} (h:u8 bop uop un p f e) (g:u0 bop uop c e z d):u8 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply lN h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma kJ {d e:ℕ} {p q:W ℕ} {f j:ac ℕ} (o:u8 bop uop d p f j) (r:j0 bop uop goal e q j):j0 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma kW {un:ℕ} {p:W ℕ} {f r s:ac ℕ} (m:r ⊆ f) (h:u8 bop uop un p r s):n7 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ac ℕ),
   n7 bop uop u d f o->u8 bop uop c p o l ->
   n7 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Kn q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Kn q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[bc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma kP:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ac ℕ),u8 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ac ℕ),c+f.toNat=un/\u8 bop uop c L e d/\u0 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[cl] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BP];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AG _,l,by simpa using h⟩⟩,j⟩
lemma lL {o t:ℕ} {d3 s0:ac ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ j0 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,j0 bop uop goal o ys l3)->¬ M7 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ac ℕ),h+f<=o->m++l=g->g.length=t->u8 bop uop h m s0 s->j0 bop uop goal f l s->n5 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ac ℕ),
    p.toNat+i<=f ->
    u0 bop uop p s z2 c ->
    j0 bop uop goal i l c ->
    Q2 bop uop p (m.getLastD 0) s z2 c /\
    n5 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:Q2 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,g8,hz,hs,s1⟩;exact ⟨A,m0,g8,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg BT h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      kP d.reverse h z1 s0 s (hp ▸ b0)
     rcases mH o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n7 bop uop d.reverse.length e1 d3 l3 :=
        Cr (kW p0 a0) e4
       have a2:j0 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BP];omega,q,by simpa using e⟩⟩
       have l1:l6 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Kg a2
       have h0:l6 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        H0 (Lc k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=La h0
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
        Ko (kJ a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,bc,length_nil] at a1 ⊢;omega
       have r0:M7 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact kZ d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u8 bop uop (h+p.toNat) (m++[z2]) s0 c:=mI b0 r;have heq':(m++[z2])++l=g:=by simpa[aN] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma mK {k nu:ℕ} {g:ac ℕ} (h:l6 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n5 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=La h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j0 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,j0 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ j0 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  mX t (fun xs=>∃ s ⊆ g,j0 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=lL y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma oQ {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma pE {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=AC) (h2:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC:=by
 have h2':((L.drop s).drop c).all f=AC:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma Js {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 oQ L f c e d
lemma G5 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=AC) (d:(L.drop (s+c)).all f=AC):(L.drop s).all f=AC :=
 pE L f s c e d
lemma a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma oS {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aF.mp h).elim (fun e=>e ▸ d) (c _)
lemma W7 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bv g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma pC {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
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
lemma x9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma i7 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d8 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Z0 (x l:ℕ):d8 x l=(x/64^l) % 64:=by
 unfold d8;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,Nat.and_two_pow_sub_one_eq_mod,c]
lemma q3 (x:ℕ):d8 x 0=x % 64:=by rw[Z0];simp
lemma q2 (x l:ℕ):d8 x (l+1)=d8 (x/64) l:=by rw[Z0,Z0,Nat.div_div_eq_div_mul,ch,ci]
lemma y6 (x y l:ℕ):d8 (x&&&y) l=d8 x l&&&d8 y l:=by unfold d8;apply au;intro r;simp only[aq,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma w7 (x y l:ℕ):d8 (x|||y) l=d8 x l|||d8 y l:=by unfold d8;apply au;intro r;simp only[aq,ar,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Cv:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d8 x l+d8 y l < 64)->x+y < 64^L/\∀ l < L,d8 (x+y) l=d8 x l+d8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using o);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using j);have h0:x % 64+y % 64 < 64:=by simpa[q3] using c 0 (AG L)
  have d:∀ l < L,d8 (x/64) l+d8 (y/64) l < 64:=fun l h=>by
   simpa[q2] using c (l+1) (BA h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ch,ci]
    omega
  . cases l with
    | zero=>rw[q3,q3,q3,f]
    | succ l=>rw[q2,q2,q2,g];exact e l (cw h)
lemma n6:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d8 y l<=d8 x l)->x - y < 64^L/\∀ l < L,d8 (x - y) l=d8 x l - d8 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using m);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using q);have h0:y % 64<=x % 64:=by simpa[q3] using g 0 (AG L)
  have c:∀ l < L,d8 (y/64) l<=d8 (x/64) l:=fun l e=>by
   simpa[q2] using g (l+1) (BA e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d8 b l<=d8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cf (by simpa[ch,ci] using v);have hb':b/64 < 64^k:=cf (by simpa[ch,ci] using t);have hhd:b % 64<=a % 64:=by simpa[q3] using h 0 (AG k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q2] using h (l+1) (BA e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q3,q3,q3,f]
  | succ l=>rw[q2,q2,q2,j];exact d l (cw e)
def g6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g6 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma w6:∀ (L x:ℕ),x < 64^L->(x&&&g6 L=g6 L<->∀ l < L,32<=d8 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g6]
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
  rw[d];unfold g6;have t:(32+64*g6 L) % 64=32:=by omega
  have y:(32+64*g6 L)/64=g6 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q3];exact z
    | succ l=>rw[q2];exact m l (cw p)
  . intro h;exact ⟨by simpa[q3] using h 0 (AG L),
     fun l p=>by simpa[q2] using h (l+1) (BA p)⟩
lemma X0 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d8 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m2],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (cc _ m));have i:32+K - p.2 < 64:=by omega
  unfold m2;refine ⟨?_,fun l h=>?_⟩
  . simp only[bc,ch,ci];omega
  . cases l with
    | zero=>rw[q3];simp only[BB];omega
    | succ l =>
     rw[q2];have f:((32+K - p.2)+64*m2 K d)/64=m2 K d:=by omega
     rw[f];simpa[BC] using e l (cw h)
lemma w5 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Ee {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Z6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma nF {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma lW {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma mJ {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma nG {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma nO {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v5 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def p3:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*p3 n
lemma mO (L:ℕ):p3 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold p3;rw[ch,ci];omega
lemma Ct (L l:ℕ) (e:l < L):d8 (p3 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold p3;cases l with
  | zero=>rw[q3];omega
  | succ l =>
   rw[q2];have c:(1+64*p3 L)/64=p3 L:=by omega
   rw[c];exact d l (cw e)
lemma kO (L:ℕ):g6 L=32*p3 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g6 p3;rw[c];omega
lemma mB (L:ℕ):shiftRight (g6 L) 5=p3 L:=by
 change (g6 L)>>>5=p3 L;rw[Nat.shiftRight_eq_div_pow,kO];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Dv (x y l:ℕ):d8 (x^^^y) l=d8 x l^^^d8 y l:=by unfold d8;apply au;intro r;simp only[aq,ax,BF];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma lX:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d8 x l=d8 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cf (by simpa[ch,ci] using e);have hy':y/64 < 64^L:=cf (by simpa[ch,ci] using d);have h0:x % 64=y % 64:=by simpa[q3] using c 0 (AG L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q2] using c (l+1) (BA h))
  omega
lemma nP {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma oA {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cv.mp o with rfl | rfl <;>
 rcases cv.mp m with rfl | rfl <;>
 rcases cv.mp l with rfl | rfl <;>
 rcases cv.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Y2 (a b:ℕ):a<=a|||b:=by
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
lemma K7 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply au;intro r;simp only[ar,aq];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Y2 (a&&&b) a
lemma Da (a b:ℕ):a&&&b<=b:=by rw[bj];exact K7 b a
lemma Dy {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply au;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Y2 a b
end BitPacked
section MaskOps
def f6 (M a b:ℕ):ac ℕ:=({a&&&b,a|||b}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M a:ℕ):ac ℕ:=({M^^^a}:ac ℕ).filter (fun z=>z≠0/\z≠M)
def j3 (M:ℕ) (av:ac ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma oU (M a b:ℕ):f6 M a b=f6 M b a:=by simp[f6,bj,bh,Finset.pair_comm]
lemma E5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply au;intro r;simp only[aq];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply au;intro r;simp only[aq,ar];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma Q4 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply au;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[aq,ax] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma Q3 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply au;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[aq,ar] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Kt {M c:ℕ} (o:ac ℕ) {a b z:ℕ} (r:j3 c o (a&&&c)) (p:j3 c o (b&&&c)) (q:z ∈ f6 M a b):j3 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ f6 c t s):=by
 simp only[f6,be,bd,bf] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[E5] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bj,E5];simpa[cg] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bi,cg];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cg];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
     . rw[H6] at l f ⊢;rcases r with j | i | e
       . left;rw[j,Nat.zero_or];exact p
       . rw[i,bh,Q3 (by rw[bi,cg])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,co];exact inr (inr e)
         . rw[g,Q3 (by rw[bi,cg])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              be.mpr ⟨by simp,l,f⟩⟩
lemma Ku {M c:ℕ} (d:c&&&M=c) (h:ac ℕ) {a z:ℕ} (m:j3 c h (a&&&c)) (i:z ∈ g7 M a):j3 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g7 c o):=by
 simp only[g7,be,bf] at i;rcases i with ⟨rfl,_⟩;rw[Q4 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,be.mpr ⟨cx _,l,j⟩⟩
def h6 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma C1 (c w:ℕ):h6 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold h6;simp
lemma Ds {d x y:ℕ} {c:ac ℕ} (h:j3 d c y):j3 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AQ e))))
lemma W9 {c a b z:ℕ} {h:ac ℕ} (d:h6 c a=AC) (e:j3 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j3 c h (z&&&c):=by
 rcases (C1 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[E5,g];exact inl (by simp)
 . rw[H6,g,Nat.zero_or];exact e
 . rw[E5,f,bj,bi,cg];exact e
 . rw[H6,f,bh,Q3 (by rw[bi,cg])];exact inr (inl rfl)
lemma Kb {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ) (t:ac ℕ),j0 (f6 M) (g7 M) f nu zs s->(∀ w ∈ s,j3 d t (w&&&d))->∃ m,m+(s.filter (fun w=>h6 d w=AC)).card<=zs.length/\l6 (f6 d) (g7 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:h6 d f=AB:=by cases h:h6 d f;rfl;exact ((C1 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ac ℕ).filter (fun w=>h6 d w=AC)=∅:=by ext x;simp only[be,bf,BR,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cx _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ac ℕ},(∀ w ∈ c,j3 d t (w&&&d))->∀ w ∈ insert z c,j3 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (bd.mp hw).elim (fun he=>he ▸ inr (inr (cb _ _))) (fun k1=>Ds (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j3 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have a1:=p b (hs ▸ bs _ (by simp))
    have g:(s.filter (fun w=>h6 d w=AC)).card <= (c.filter (fun w=>h6 d w=AC)).card+(if h6 d a=AC then 1 else 0)+(if h6 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=ca (({a,b}:ac ℕ).filter (fun w=>h6 d w=AC)) (c.filter (fun w=>h6 d w=AC))
     have k2:(({a,b}:ac ℕ).filter (fun w=>h6 d w=AC)).card <= (if h6 d a=AC then 1 else 0)+(if h6 d b=AC then 1 else 0):=by
      rw[AX,Finset.filter_singleton];split_ifs;exact le_trans (cp _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>h6 d w=AC)).card=(c.filter (fun w=>h6 d w=AC)).card+(if h6 d z=AC then 1 else 0):=by
     rw[AX];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[f6] using (be.mp hz).1
    have v:h6 d a=AC->h6 d b=AC->h6 d z=AC:=fun j l=>by
     rw[C1] at j l ⊢;rcases d3 with rfl | rfl
     . rw[E5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[H6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:h6 d a=AC\/h6 d b=AC\/h6 d z=AC
    . have i:j3 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact W9 j a1 d3
       . exact W9 l o (d3.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh])))
       . exact ((C1 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[bc];cases j:h6 d a<;>cases l:h6 d b
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ad,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cz.mpr j,cz.mpr l,cz.mpr b2,ad,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Kt t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ br _ hm);have e:∀ w ∈ c,j3 d t (w&&&d):=fun w hw=>p w (hs ▸ br _ hw);have o:=p a (hs ▸ bs _ (by simp));have e3:z=M^^^a:=bf.mp (be.mp hz).1
    have q:h6 d z=h6 d a:=by
     rw[e3,Bool.eq_iff_iff,C1,C1,Q4 c3];constructor
     . rintro (h0 | h1);right;simpa[<- BZ] using congrArg (d^^^·) h0;left;simpa[<- BZ] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>h6 d w=AC)).card <= (c.filter (fun w=>h6 d w=AC)).card+(if h6 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=ca (if h6 d a=AC then {a} else ∅) (c.filter (fun w=>h6 d w=AC));split_ifs at hu ⊢<;>simp only[bL,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>h6 d w=AC)).card=(c.filter (fun w=>h6 d w=AC)).card+(if h6 d a=AC then 1 else 0):=by
     rw[AX,q];split_ifs with hf;exact bq (fun hm=>d2 (be.mp hm).1);simp
    by_cases j:h6 d a=AC
    . have i:j3 d t (z&&&d):=((C1 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,H0 r (by omega)⟩
    . rcases Ku c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(bd.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[bc];omega,H0 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[bc];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def A0:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*A0 l
lemma Dw (l:W aa) (i:ℕ):(A0 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[A0]
 | cons b l c =>
  cases i with
  | zero=>simp only[A0,Nat.testBit_zero,BB];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BC,<- c i];congr 1;simp only[A0];cases b
   . simp
   . simp;omega
lemma Ag (w p:ℕ):beq (land w (CD 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ai,beq_iff_eq];apply au;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ah,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.1)) 0)) d
def u5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CB 2 ih)) (CB 2 ih) (beq (land w (CD 2 pq.2)) 0)) d
lemma yW (c:W (ℕ×ℕ)) (w:ℕ):u6 c w=A0 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (u6 e w))) (CB 2 (u6 e w)) (beq (land w (CD 2 d.1)) 0)=_;rw[Ag,f,bu,A0];cases w.testBit d.1<;>simp
lemma yV (c:W (ℕ×ℕ)) (w:ℕ):u5 c w=A0 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CB 2 (u5 e w))) (CB 2 (u5 e w)) (beq (land w (CD 2 d.2)) 0)=_;rw[Ag,f,bu,A0];cases w.testBit d.2<;>simp
lemma Ll {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cq,BY];by_cases h:r < l.length<;>simp[h]
lemma v7 (c:W (ℕ×ℕ)) (w r:ℕ):(u6 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[yW,Dw,Ll]
lemma v6 (c:W (ℕ×ℕ)) (w r:ℕ):(u5 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[yV,Dw,Ll]
lemma pL (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a&&&b)=u6 c a&&&u6 c b:=by apply au;intro r;rw[aq,v7,v7,v7];split_ifs<;>simp
lemma qC (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a|||b)=u6 c a|||u6 c b:=by apply au;intro r;rw[ar,v7,v7,v7];split_ifs<;>simp
lemma pJ (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a&&&b)=u5 c a&&&u5 c b:=by apply au;intro r;rw[aq,v6,v6,v6];split_ifs<;>simp
lemma pR (c:W (ℕ×ℕ)) (a b:ℕ):u5 c (a|||b)=u5 c a|||u5 c b:=by apply au;intro r;rw[ar,v6,v6,v6];split_ifs<;>simp
lemma pM {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):u6 c (M^^^a)=(2^c.length - 1)^^^u6 c a:=by
 apply au;intro r;rw[ax,aw,v7,v7];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
lemma pK {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):u5 c (M^^^a)=(2^c.length - 1)^^^u5 c a:=by
 apply au;intro r;rw[ax,aw,v6,v6];by_cases d:r < c.length
 . simp[d,f _ (bz d)]
 . simp[d]
def Q9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dz (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def w3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dz (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dz (p,q)).map fun q=>(p,q))
lemma Df (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ w3 M c d<->g ∈ Q9 M c d:=by
 simp only[w3,Q9,bk,BK,ay,bw];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Dz (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Dp (M c:ℕ) (e:W ℕ):∀ f ∈ w3 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Df] at d;simp only[Q9,BK,ay,bw,ag,ce] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
structure h5 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive j8 where
 | nil:j8
 | cons:J->ℕ->ℕ->j8->j8
inductive g3 where
 | nil:g3
 | cons:J->ℕ->ℕ->ℕ->g3->g3
inductive e9 where
 | nil:e9
 | cons:J->aa->ℕ->ℕ->e9->e9
section FastEval
def A4 (n:ℕ) (f:ℕ->aa):aa:=f n
def V8 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma j4 (n:ℕ) (f:ℕ->aa):A4 n f=f n:=rfl
lemma Eu {α:Type} (n:ℕ) (f:ℕ->α):V8 n f=f n:=rfl
lemma g1 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma R5 (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma f5 {c t:aa} (h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma g5 {c t:aa} (e:c=AC) (d:t=AC):AA AB t c=AC:=by rw[e];exact d
def j2 (ls a b s:ℕ):aa:=AA (AA (AA (AA AC AB (ble s ls)) AC (beq b ls)) AC (beq a ls)) AC (beq ls 0)
def I2 (ls a s:ℕ):aa:=AA (AA (AA AC AB (ble s ls)) AC (beq a ls)) AC (beq ls 0)
lemma pN (c a b s:ℕ) (h:c=0\/c=a\/c=b\/c < s):j2 c a b s=AC:=by
 unfold j2;simp only[i7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma oY (c a s:ℕ) (h:c=0\/c=a\/c < s):I2 c a s=AC:=by
 unfold I2;simp only[i7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have d:ble s c=AB:=by
    cases e:ble s c
    . rfl
    . have:=ble_eq.mp e;omega
   split_ifs<;>simp_all
lemma E9 (c a b s:ℕ):j2 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by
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
def e6 (d:aa) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def c0 (d:aa) (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z3 (d:aa):c0 d []=0:=rfl
lemma p4 (d:aa) (w:J) (c:W J):c0 d (w::c)=(e6 d w)|||c0 d c:=rfl
lemma C2 (d:aa) (c e:W J):c0 d (c++e)=c0 d c|||c0 d e:=by
 induction c with
 | nil=>simp[z3]
 | cons x xs f=>simp[p4,f,bg]
lemma A5 (d:aa) (l:W J):c0 d l.reverse=c0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs c=>rw[ba,C2,c,p4,p4,z3,co,bh]
lemma n4 (d:aa) (c:W J) (r:ℕ):(c0 d c).testBit r=c.any (fun w=>(e6 d w).testBit r):=by
 induction c with
 | nil=>simp[z3]
 | cons w c e=>simp[p4,e]
def c8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def e7 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def M9 (d:aa):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=M9 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g8::_=>lor (e6 d w2) g8::e
  | _,[]=>[0]
lemma oE (d:aa):∀ c:W J,M9 d c=match c with | []=>[] | _::e=>c0 d e::M9 d e:=by
 intro c;induction c with
 | nil=>rfl
 | cons _ e f =>
  cases e with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold M9
   simp only[f];rfl
lemma g9 (c:W J):c8 c=c0 AB c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s0 (c8 c)=lor w.s0 (c0 AB c);rw[d]
lemma k5 (c:W J):e7 c=c0 AC c:=by
 induction c with
 | nil=>rfl
 | cons w c d=>change lor w.s1 (e7 c)=lor w.s1 (c0 AC c);rw[d]
def i8:W J->ℕ
 | []=>0
 | w::tl=>lor w.tt (i8 tl)
lemma W3 {w:J} {c:W J} (e:w ∈ c) {r:ℕ} (g:w.tt.testBit r=AC):(i8 c).testBit r=AC:=by
 induction c with
 | nil=>cases e
 | cons x tl f =>
  simp only[i8,i4,ar,ae];rcases aF.mp e with rfl | d
  . exact inl g
  . exact inr (f d)
lemma Lf {w:J} {ws:W J} (d:w ∈ ws):w.tt<=i8 ws :=
 Dy (fun _ c=>W3 d c)
lemma mM {x:ℕ} {w:J} {ws:W J} (e:w ∈ ws):lor x w.tt<=lor x (i8 ws) :=
 Dy fun r h=>by
  simp only[i4,ar,ae] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (W3 e d)
lemma mN {a b:J} {ws:W J} (d:a ∈ ws) (c:b ∈ ws):lor a.tt b.tt<=i8 ws :=
 Dy fun r h=>by
  simp only[i4,ar,ae] at h
  rcases h with f | e
  . exact W3 d f
  . exact W3 c e
def f2:W J->W J
 | []=>[]
 | a::tl=>a::tl.reverse
lemma L7 (c:W J):AV (f2 c) c:=by
 cases c with
 | nil=>exact List.Perm.refl _
 | cons a d=>exact List.Perm.cons a (AM d)
lemma nH (d:aa) (c:W J):c0 d (f2 c)=c0 d c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,p4,A5]
lemma H1 (c:W J):c8 (f2 c)=c8 c:=by rw[g9,g9,nH]
def j6:W J->j8
 | []=>.nil
 | w::tl=>.cons w (c8 tl) (lor w.tt (i8 tl)) (j6 tl)
def e5:W J->g3
 | []=>.nil
 | w::tl=>.cons w (e7 tl) (c8 tl) (lor w.tt (i8 tl)) (e5 tl)
def f3 (ck:J->aa):W J->e9
 | []=>.nil
 | w::tl=>.cons w (ck w) (e7 tl) (lor w.tt (i8 tl)) (f3 ck tl)
def R3 (l:j8):W J:=j8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
def m9 (l:g3):W J:=g3.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
def m5 (l:e9):W J:=e9.rec (motive:=fun _=>W J) [] (fun w _ _ _ _ ih=>w::ih) l
lemma mL (c:W J):R3 (j6 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::R3 (j6 d)=w::d;rw[e]
lemma k4 (c:W J):m9 (e5 c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::m9 (e5 d)=w::d;rw[e]
lemma o9 (e:J->aa) (c:W J):m5 (f3 e c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d f=>change w::m5 (f3 e d)=w::d;rw[f]
def Z2 (ws:W J) (s0 tt:ℕ) (sl:j8) (k:ℕ->ℕ->j8->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->j8->aa) (fun s0 tt sl=>k s0 tt sl)
  (fun w _ ih s0 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) ntt (.cons w s0 ntt sl)) ws s0 tt sl
def Z3 (ws:W J) (s0 s1 tt:ℕ) (sl:g3) (k:ℕ->ℕ->ℕ->g3->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->g3->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w s1 s0 ntt sl)) ws s0 s1 tt sl
def Y3 (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) ntt (.cons w AB s1 ntt sl)) ws s0 s1 tt sl
def X1 (ws:W J) (s0 s1 dup tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 dup tt sl=>k s0 s1 dup tt sl)
  (fun w _ ih s0 s1 dup tt sl=>let ntt:=lor w.tt tt;ih (lor w.s0 s0) (lor w.s1 s1) (lor dup (land w.s1 s1)) ntt (.cons w AB s1 ntt sl)) ws s0 s1 dup tt sl
def Q6 (pz d:ℕ) (ws:W J) (s0 s1 tt:ℕ) (sl:e9) (k:ℕ->ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>ℕ->ℕ->ℕ->e9->aa) (fun s0 s1 tt sl=>k s0 s1 tt sl)
  (fun w _ ih s0 s1 tt sl =>
   let ns0:=lor w.s0 s0;let ns1:=lor w.s1 s1;let ntt:=lor w.tt tt
   AA (ih ns0 ns1 ntt (.cons w AB s1 ntt sl)) (ih ns0 ns1 ntt (.cons w AC s1 ntt sl)) (beq (land (sub pz w.c) d) d)) ws s0 s1 tt sl
def S2 (ws:W J) (k:ℕ->g3->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Z3 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a s1 s0 (lor a.tt tt) sl)) ws
def Er (pz d:ℕ) (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Q6 pz d tl 0 0 0 .nil fun s0 s1 tt sl =>
   let ka:=beq (land (sub pz a.c) d) d
   k (lor a.s0 s0) (.cons a ka s1 (lor a.tt tt) sl)) ws
def Mb (ws:W J) (k:ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Y3 tl 0 0 0 .nil fun s0 s1 tt sl=>k (lor a.s0 s0) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Ln (ws:W J) (k:ℕ->ℕ->e9->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 0 .nil)
  (fun a tl _=>X1 tl 0 0 0 0 .nil fun s0 s1 dup tt sl =>
   k (lor a.s0 s0) (lor dup (land a.s1 s1)) (.cons a AB s1 (lor a.tt tt) sl)) ws
def Et (ws:W J) (k:ℕ->j8->aa):aa :=
 AD (motive:=fun _=>aa) (k 0 .nil)
  (fun a tl _=>Z2 tl 0 0 .nil fun s0 tt sl=>k (lor a.s0 s0) (.cons a s0 (lor a.tt tt) sl)) ws
lemma nI (d:W J):∀ c k,Z2 d (c8 c) (i8 c) (j6 c) k=k (c8 (d.reverse++c)) (i8 (d.reverse++c)) (j6 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Z2 e (c8 (w::c)) (i8 (w::c)) (j6 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma nJ (d:W J):∀ c k,Z3 d (c8 c) (e7 c) (i8 c) (e5 c) k=k (c8 (d.reverse++c)) (e7 (d.reverse++c)) (i8 (d.reverse++c)) (e5 (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Z3 e (c8 (w::c)) (e7 (w::c)) (i8 (w::c)) (e5 (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma lT (d:W J):∀ c k,Y3 d (c8 c) (e7 c) (i8 c) (f3 (fun _=>AB) c) k=k (c8 (d.reverse++c)) (e7 (d.reverse++c)) (i8 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f=>intro c k;change Y3 e (c8 (w::c)) (e7 (w::c)) (i8 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[f];simp only[ba,aN,AF]
lemma nA (e c:ℕ) (f:W J):∀ d k,Q6 e c f (c8 d) (e7 d) (i8 d) (f3 (fun w=>beq (land (sub e w.c) c) c) d) k=k (c8 (f.reverse++d)) (e7 (f.reverse++d)) (i8 (f.reverse++d)) (f3 (fun w=>beq (land (sub e w.c) c) c) (f.reverse++d)):=by
 induction f with
 | nil=>intro _ _;rfl
 | cons w g h =>
  intro d k
  have l:∀ (b:aa),beq (land (sub e w.c) c) c=b ->
    f3 (fun w=>beq (land (sub e w.c) c) c) (w::d) =
     .cons w b (e7 d) (lor w.tt (i8 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d):=fun b j=>by
   simp only[f3,j]
  change AA (motive:=fun _=>aa)
   (Q6 e c g (c8 (w::d)) (e7 (w::d)) (i8 (w::d)) (.cons w AB (e7 d) (lor w.tt (i8 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (Q6 e c g (c8 (w::d)) (e7 (w::d)) (i8 (w::d)) (.cons w AC (e7 d) (lor w.tt (i8 d)) (f3 (fun w=>beq (land (sub e w.c) c) c) d)) k)
   (beq (land (sub e w.c) c) c)=_
  cases i:beq (land (sub e w.c) c) c <;>
  . rw[<- l _ i,h];simp only[ba,aN,AF]
lemma Z7 (c:W J) (k:ℕ->j8->aa):Et c k=k (c8 c) (j6 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Z2 d (c8 []) (i8 []) (j6 []) _=_;rw[nI];simp only[AK,f2,j6];congr 1;change lor a.s0 (c8 d.reverse)=lor a.s0 (c8 d);rw[g9,g9,A5]
lemma I0 (c:W J) (k:ℕ->g3->aa):S2 c k=k (c8 c) (e5 (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Z3 d (c8 []) (e7 []) (i8 []) (e5 []) _=_;rw[nJ];simp only[AK,f2,e5];congr 1;change lor a.s0 (c8 d.reverse)=lor a.s0 (c8 d);rw[g9,g9,A5]
lemma Z1 (e c:ℕ) (d:W J) (k:ℕ->e9->aa):Er e c d k=k (c8 d) (f3 (fun w=>beq (land (sub e w.c) c) c) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a f=>change Q6 e c f (c8 []) (e7 []) (i8 []) (f3 (fun w=>beq (land (sub e w.c) c) c) []) _=_;rw[nA];simp only[AK,f2,f3];congr 1;change lor a.s0 (c8 f.reverse)=lor a.s0 (c8 f);rw[g9,g9,A5]
lemma Lo (c:W J) (k:ℕ->e9->aa):Mb c k=k (c8 c) (f3 (fun _=>AB) (f2 c)):=by
 cases c with
 | nil=>rfl
 | cons a d=>change Y3 d (c8 []) (e7 []) (i8 []) (f3 (fun _=>AB) []) _=_;rw[lT];simp only[AK,f2,f3];congr 1;change lor a.s0 (c8 d.reverse)=lor a.s0 (c8 d);rw[g9,g9,A5]
def f1:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f1 tl
def e0:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f1 tl)|||e0 tl
lemma Q5 (c d:W J):f1 (c++d)=f1 c|||f1 d:=by
 induction c with
 | nil=>simp[f1]
 | cons w tl e=>simp[f1,e,bg]
lemma Y8 (d c:W J):e0 (d++c)=(f1 d&&&f1 c)|||e0 d|||e0 c:=by
 induction d with
 | nil=>simp[f1,e0]
 | cons w e f=>simp only[cd,e0,f1,Q5,f];apply au;intro r;simp only[ar,aq];cases w.s1.testBit r<;>cases (f1 e).testBit r<;>cases (f1 c).testBit r<;>cases (e0 e).testBit r<;>cases (e0 c).testBit r<;>rfl
lemma L6 (l:W J):f1 l.reverse=f1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,Q5,c];simp[f1,bh]
lemma Ld (c:W J):f1 c=e7 c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w.s1|||f1 d=lor w.s1 (e7 d);rw[e];rfl
lemma Q1 (l:W J):e0 l.reverse=e0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl c=>rw[ba,Y8,L6,c];simp only[f1,e0,co,Nat.and_zero];rw[bj,bh]
lemma Dr (c:W J):e0 (f2 c)=e0 c:=by
 cases c with
 | nil=>rfl
 | cons a tl=>simp[f2,e0,L6,Q1]
lemma kV (d:W J):∀ c k,X1 d (c8 c) (e7 c) (e0 c) (i8 c) (f3 (fun _=>AB) c) k=k (c8 (d.reverse++c)) (e7 (d.reverse++c)) (e0 (d.reverse++c)) (i8 (d.reverse++c)) (f3 (fun _=>AB) (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:lor (e0 c) (land w.s1 (e7 c))=e0 (w::c):=by
   rw[<- Ld];change e0 c|||(w.s1&&&f1 c)=(w.s1&&&f1 c)|||e0 c;exact bh _ _
  change X1 e (c8 (w::c)) (e7 (w::c)) (lor (e0 c) (land w.s1 (e7 c))) (i8 (w::c)) (f3 (fun _=>AB) (w::c)) k=_;rw[g,f];simp only[ba,aN,AF]
lemma Kw (d:W J) (k:ℕ->ℕ->e9->aa):Ln d k=k (c8 d) (e0 d) (f3 (fun _=>AB) (f2 d)):=by
 cases d with
 | nil=>rfl
 | cons a c =>
  change X1 c (c8 []) (e7 []) (e0 []) (i8 []) (f3 (fun _=>AB) []) _=_;rw[kV];simp only[AK,f2,f3]
  have e:lor a.s0 (c8 c.reverse)=c8 (a::c):=by
   change lor a.s0 (c8 c.reverse)=lor a.s0 (c8 c);rw[g9,g9,A5]
  have f:lor (e0 c.reverse) (land a.s1 (e7 c.reverse))=e0 (a::c):=by
   rw[<- Ld,L6,Q1];change e0 c|||(a.s1&&&f1 c)=(a.s1&&&f1 c)|||e0 c;exact bh _ _
  rw[e,f]
lemma Dt (c:W J) (r:ℕ):(f1 c).testBit r=c.any (fun w=>w.s1.testBit r):=by
 induction c with
 | nil=>simp[f1]
 | cons w tl d=>simp[f1,d]
lemma K5 (i:W J) (r:ℕ):(e0 i).testBit r=AB->∀ e ∈ i,∀ w2 ∈ i,e.s1.testBit r=AC->w2.s1.testBit r=AC->e=w2:=by
 induction i with
 | nil=>intro _ _ h;cases h
 | cons w q s =>
  intro h e l w2 j p o;simp only[e0,ar,aq,BO,Bool.and_eq_false_iff] at h;rcases aF.mp l with rfl | d<;>rcases aF.mp j with rfl | c
  . rfl
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[Dt,bt];exact ⟨w2,c,o⟩
    rcases h.1 with g | f
    . rw[p] at g;cases g
    . rw[m] at f;cases f
  . exfalso
    have m:(f1 q).testBit r=AC:=by
     rw[Dt,bt];exact ⟨e,d,p⟩
    rcases h.1 with g | f
    . rw[o] at g;cases g
    . rw[m] at f;cases f
  . exact s h.2 e d w2 c p o
def w9 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=AD (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma A6 (c:W J):∀ s d k,w9 c s d k=k (s|||f1 c) (d|||(s&&&f1 c)|||e0 c):=by
 induction c with
 | nil=>intro s d k;simp[w9,f1,e0]
 | cons w e f =>
  intro s d k;change w9 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1
  . simp only[f1,i4,bg]
  . simp only[f1,e0,i4,i6];apply au;intro r;simp only[ar,aq];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f1 e).testBit r<;>cases (e0 e).testBit r<;>rfl
def Md (ws:g3) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=g3.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma nS (c:g3):∀ s d k,Md c s d k=w9 (m9 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def l7 (d:ℕ) (w:J):aa:=beq (land d w.s0) 0||beq (land d w.a0) 0
def B0 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n0 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>B0 d w|||n0 d tl
lemma Y0 (c:ℕ) (d e:W J):n0 c (d++e)=n0 c d|||n0 c e:=by
 induction d with
 | nil=>simp[n0]
 | cons w tl f=>simp[n0,f,bg]
lemma De (c:ℕ) (l:W J):n0 c l.reverse=n0 c l:=by
 induction l with
 | nil=>rfl
 | cons w tl d=>rw[ba,Y0,d];simp[n0,bh]
lemma mR (c:ℕ) (d:W J) (r:ℕ):(n0 c d).testBit r=d.any (fun w=>(B0 c w).testBit r):=by
 induction d with
 | nil=>simp[n0]
 | cons w tl e=>simp[n0,e]
def p5 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->aa):aa:=AD (motive:=fun _=>ℕ->aa) k (fun w _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Y7 (c:ℕ) (e:W J):∀ d k,p5 c e d k=(e.all (l7 c)&&k (d|||n0 c e)):=by
 induction e with
 | nil=>intro d k;simp[p5,n0]
 | cons w f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (p5 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (p5 c f (lor d w.a0) k) (p5 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[i7,g,all_cons,l7,B0,n0,i4,bg];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
def R2 (d:ℕ) (ws:g3) (e:ℕ) (k:ℕ->aa):aa:=g3.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma nR (c:ℕ) (e:g3):∀ d k,R2 c e d k=p5 c (m9 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (R2 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (R2 c f (lor d w.a0) k) (R2 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def l5 (f:ℕ) (ws:W J):aa:=w9 ws 0 0 fun _ d=>let e:=xor f d;p5 e ws 0 fun g=>beq g f
lemma H5 (c:ℕ) (d:W J):l5 c d=(d.all (l7 (c^^^e0 d))&&beq (n0 (c^^^e0 d) d) c):=by unfold l5;rw[A6,Y7];simp
def Di (k h g f:ℕ) (i j:W J) (e:g3):aa :=
 w9 i g 0 fun s1 d1 =>
 w9 j s1 d1 fun g8 d2 =>
 Md e g8 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):aa :=
    p5 d i l fun c1 =>
    p5 d j c1 fun c2 =>
    R2 d e c2 fun c3=>beq c3 k
   AA
    (AA AB (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def B5 (e d f g ks0 ka0:ℕ):aa:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AC (beq (lor o1 ks0) e)) AC (beq (lor o0 ka0) e)) AC (beq (lor o0 ks0) e)
def f4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma W8 (g:ℕ) (f:J) (d e:W J) (c:g3):Di g f.s0 f.s1 f.a0 d e c=l5 g (f::f4 d e (m9 c)):=by
 unfold Di;rw[A6,A6,nS,A6,H5]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m9 c))|||e0 (m9 c))) =
   e0 (f::f4 d e (m9 c)):=by
  simp only[f4,e0,Y8,Q5,Q1,L6];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m9 c)).testBit r<;>cases (e0 (m9 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m9 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m9 c))
 simp only[i7,nR,Y7,f4,all_cons,all_append,all_reverse,
  l7,B0,n0,Y0,De,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0 <;>
 simp
def Dx (ws:e9) (s d:ℕ) (k:ℕ->ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->ℕ->aa) (fun s d=>k s d) (fun w _ _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Lj (c:e9):∀ s d k,Dx c s d k=w9 (m5 c) s d k:=by
 induction c with
 | nil=>intro _ _ _;rfl
 | cons w _ _ _ tl e=>intro s d k;exact e _ _ k
def E7 (d:ℕ) (ws:e9) (e:ℕ) (k:ℕ->aa):aa:=e9.rec (motive:=fun _=>ℕ->aa) k (fun w _ _ _ _ ih e=>AA (AA AB (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Li (c:ℕ) (e:e9):∀ d k,E7 c e d k=p5 c (m5 e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>aa)
   (AA AB (E7 c f (lor d w.s0) k) (beq (land c w.a0) 0))
   (AA (E7 c f (lor d w.a0) k) (E7 c f (lor d w.s1) k) (beq (land c w.a0) 0))
   (beq (land c w.s0) 0)=_
  simp only[g];rfl
def K4 (j m k l:ℕ) (e:J) (h i:W J) (f:e9):aa :=
 w9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 w9 i s1 d1 fun g8 d2 =>
 Dx f g8 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):aa :=
   AA
    (AA AB
     (p5 d h (lor g e.s0) fun c1 =>
      p5 d i c1 fun c2 =>
      E7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (p5 d h (lor g e.a0) fun c1 =>
      p5 d i c1 fun c2 =>
      E7 d f c2 fun c3=>beq c3 j)
     (p5 d h (lor g e.s1) fun c1 =>
      p5 d i c1 fun c2 =>
      E7 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AB (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma Kd (i:ℕ) (h c:J) (e f:W J) (d:e9):K4 i h.s0 h.s1 h.a0 c e f d=l5 i (h::c::f4 e f (m5 d)):=by
 unfold K4;rw[A6,A6,Lj,A6,H5]
 have j :
   ((((land h.s1 c.s1|||(lor h.s1 c.s1&&&f1 e)|||e0 e) |||
    ((lor h.s1 c.s1|||f1 e)&&&f1 f)|||e0 f) |||
    (((lor h.s1 c.s1|||f1 e)|||f1 f)&&&f1 (m5 d))|||e0 (m5 d))) =
   e0 (h::c::f4 e f (m5 d)):=by
  simp only[f4,e0,f1,Y8,Q5,Q1,L6,i6,i4];apply au;intro r;simp only[ar,aq];cases h.s1.testBit r<;>cases c.s1.testBit r<;>cases (f1 e).testBit r <;>
  cases (e0 e).testBit r<;>cases (f1 f).testBit r<;>cases (e0 f).testBit r <;>
  cases (f1 (m5 d)).testBit r<;>cases (e0 (m5 d)).testBit r<;>rfl
 rw[show xor i _=i^^^e0 (h::c::f4 e f (m5 d)) from congrArg (i^^^·) j];set g:=i^^^e0 (h::c::f4 e f (m5 d))
 simp only[i7,Li,Y7,f4,all_cons,all_append,all_reverse,
  l7,B0,n0,Y0,De,i4,bg,Bool.and_assoc]
 cases beq (land g h.s0) 0<;>cases beq (land g h.a0) 0 <;>
 cases beq (land g c.s0) 0<;>cases beq (land g c.a0) 0 <;>
 simp
def W4 (k h g f:ℕ) (i j:W J) (e:e9):aa :=
 w9 i g 0 fun s1 d1 =>
 w9 j s1 d1 fun g8 d2 =>
 Dx e g8 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):aa :=
   p5 d i l fun c1 =>
   p5 d j c1 fun c2 =>
   E7 d e c2 fun c3=>beq c3 k
  AA
   (AA AB (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma W0 (g:ℕ) (f:J) (d e:W J) (c:e9):W4 g f.s0 f.s1 f.a0 d e c=l5 g (f::f4 d e (m5 c)):=by
 unfold W4;rw[A6,A6,Lj,A6,H5]
 have i :
   ((((0|||(f.s1&&&f1 d)|||e0 d) |||
    ((f.s1|||f1 d)&&&f1 e)|||e0 e) |||
    (((f.s1|||f1 d)|||f1 e)&&&f1 (m5 c))|||e0 (m5 c))) =
   e0 (f::f4 d e (m5 c)):=by
  simp only[f4,e0,Y8,Q5,Q1,L6];apply au;intro r;simp only[ar,aq,cj];cases f.s1.testBit r<;>cases (f1 d).testBit r<;>cases (e0 d).testBit r <;>
  cases (f1 e).testBit r<;>cases (e0 e).testBit r <;>
  cases (f1 (m5 c)).testBit r<;>cases (e0 (m5 c)).testBit r<;>rfl
 rw[show xor g _=g^^^e0 (f::f4 d e (m5 c)) from congrArg (g^^^·) i];set h:=g^^^e0 (f::f4 d e (m5 c))
 simp only[i7,Li,Y7,f4,all_cons,all_append,all_reverse,
  l7,B0,n0,Y0,De,bg,Bool.and_assoc]
 cases beq (land h f.s0) 0<;>cases beq (land h f.a0) 0<;>simp
def Ek (d:ℕ) (ws:W J)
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
lemma Lp (c:ℕ) (s:W J) (r:aa) (q:ℕ->aa) (p:ℕ->ℕ->aa) (o:aa):Ek c s r q p o=match s.filter (fun w=>!l7 c w) with | []=>r | [d]=>q d.tt | [d,j]=>p d.tt j.tt | _::_::_::_=>o:=by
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
 unfold Ek;exact t s [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def Ly (d:ℕ) (ws:e9)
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
lemma Lh (d:ℕ) (m:e9) (j:aa) (i:ℕ->aa) (h:ℕ->ℕ->aa) (g:aa):Ly d m j i h g=Ek d (m5 m) j i h g:=by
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
def I5 (z:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun x _ ih=>AA ih AC (beq z x.tt)) ws
lemma qD (z:ℕ) (c:W J):I5 z c=(c.map J.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d e=>change AA (motive:=fun _=>aa) (I5 z d) AC (beq z x.tt)=_;rw[i7,e,bu,List.contains_cons];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def x5 (d z:ℕ) (ws:W J):aa:=AA (AA (AA AC AB (I5 z ws)) AB (beq z d)) AB (beq z 0)
def o5 (z:ℕ) (ws:W J):aa:=AA (AA AC AB (I5 z ws)) AB (beq z 0)
def o6 (d z:ℕ) (ws:W J):aa:=AA (AA AC AB (I5 z ws)) AB (beq z d)
lemma Lm {c z:ℕ} {d:W J} (g:z≠0) (f:z≠c) (e:z ∉ d.map J.tt):x5 c z d=AC:=by
 unfold x5;simp only[i7,qD]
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
lemma kX {c z:ℕ} {d:W J} (h:x5 c z d=AC):o5 z d=AC:=by unfold x5 at h;unfold o5;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:I5 z d<;>simp_all
lemma lG {c z:ℕ} {d:W J} (h:x5 c z d=AC):o6 c z d=AC:=by unfold x5 at h;unfold o6;simp only[i7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:I5 z d<;>simp_all
def Fp (xs d:W J) (k:W J->aa):aa:=AD (motive:=fun _=>W J->aa) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma Ml (d:W J):∀ c k,Fp d c k=k (d.reverse++c):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons x d e=>intro c k;change Fp d (x::c) k=_;rw[e];simp
def Ev (xs ys:W J) (k:W J->aa):aa :=
 AD (motive:=fun _=>(W J->aa)->aa) (fun k=>k ys) (fun x _ ih k=>ih fun r=>k (x::r)) xs k
lemma Mh (d c:W J):∀ k,Ev d c k=k (d++c):=by
 induction d with
 | nil=>intro _;rfl
 | cons x e f=>intro k;change Ev e c (fun r=>k (x::r))=_;rw[f];rfl
def Ef (l:j8) (d:W J) (k:W J->aa):aa :=
 j8.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ ih d=>ih (w::d)) l d
def Eg (l:g3) (d:W J) (k:W J->aa):aa :=
 g3.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
def Ea (l:e9) (d:W J) (k:W J->aa):aa :=
 e9.rec (motive:=fun _=>W J->aa) k (fun w _ _ _ _ ih d=>ih (w::d)) l d
lemma Lu (l:j8):∀ c k,Ef l c k=k ((R3 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ d e=>intro c k;change Ef d (w::c) k=_;rw[e];simp[R3]
lemma Lv (l:g3):∀ c k,Eg l c k=k ((m9 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Eg d (w::c) k=_;rw[e];simp[m9]
lemma Lt (l:e9):∀ c k,Ea l c k=k ((m5 l).reverse++c):=by
 induction l with
 | nil=>intro _ _;rfl
 | cons w _ _ _ d e=>intro c k;change Ea d (w::c) k=_;rw[e];simp[m5]
def t9:W J->Option (J×W J)
 | []=>none
 | [h]=>some (h,[])
 | x::y::xs =>
  match t9 (y::xs) with
  | none=>none
  | some (h,tl)=>some (h,x::tl)
lemma Dg (c:W J) (h:J):t9 (c++[h])=some (h,c):=by
 induction c with
 | nil=>rfl
 | cons x e f =>
  cases e with
  | nil=>rfl
  | cons y d=>change (match t9 ((y::d)++[h]) with | none=>none | some (h',t)=>some (h',x::t))=_;rw[f]
def m3 (f e d:W J):W J :=
 match t9 f with
 | none=>d.reverse++e
 | some (h,initP)=>h::(d.reverse++(e++initP))
lemma nY (c:W J) (h:J) (e d:W J):m3 (c++[h]) e d=h::(d.reverse++(e++c)):=by simp[m3,Dg]
lemma C3 (f e c:W J):AV (m3 f e c) (f4 f e c):=by
 unfold m3 f4;cases f with
 | nil=>simp only[t9,BM,cl];exact (List.perm_append_comm.trans ((AM e).symm.append (AM c)))
 | cons x g =>
  have i:∃ d h,x::g=d++[h]:=by
   have:=List.dropLast_append_getLast (l:=x::g) (by simp);exact ⟨(x::g).dropLast,(x::g).getLast (by simp),this.symm⟩
  rcases i with ⟨d,h,j⟩;rw[j,Dg,AL,List.reverse_singleton,AF];apply List.Perm.cons h
  exact ((AM c).append ((AM e).symm.append (AM d).symm)).trans
   (List.perm_append_comm.trans
    ((List.Perm.append_right c List.perm_append_comm).trans
     (by rw[aN];exact List.Perm.refl _)))
def Q0 (d e:W J) (k:aa->J->W J->aa):aa :=
 AD (motive:=fun _=>(aa->J->W J->aa)->aa)
  (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
  (fun x tl ih c =>
   AD (motive:=fun _=>aa)
    (c AC x [])
    (fun _ _ _=>ih fun hasH h tail=>c hasH h (x::tail))
    tl)
  d (fun hasH h initP=>Ev e initP fun m=>k hasH h m)
lemma Dd (f g:W J) (k:aa->J->W J->aa):Q0 f g k=match t9 f with | none=>k AB ⟨0,0,0,0,0,0,0,0,0,0⟩ g | some (h,initP)=>k AC h (g++initP):=by
 have v:∀ (l:W J) (c:aa->J->W J->aa),
   AD (motive:=fun _=>(aa->J->W J->aa)->aa)
    (fun c=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ [])
    (fun x m o c=>AD (motive:=fun _=>aa) (c AC x []) (fun _ _ _=>o fun e h d=>c e h (x::d)) m)
    l c =
   match t9 l with
   | none=>c AB ⟨0,0,0,0,0,0,0,0,0,0⟩ []
   | some (h,initP)=>c AC h initP:=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons x m o =>
   intro c;cases m with
   | nil=>rfl
   | cons y j =>
    have q:∃ t s,t9 (y::j)=some (t,s):=by
     have i:=(List.dropLast_append_getLast (l:=y::j) (by simp)).symm;exact ⟨(y::j).getLast (by simp),(y::j).dropLast,(congrArg t9 i).trans (Dg _ _)⟩
    obtain ⟨t,s,r⟩:=q;exact (o (fun e h d=>c e h (x::d))).trans (by simp[t9,r])
 unfold Q0;rw[v];cases t9 f with
 | none=>simp[Mh]
 | some p=>simp[Mh]
def Ab (e f:W J) (d:j8) (k:W J->aa):aa :=
 Q0 e f fun hasH h m=>Ef d m fun r0=>AA (k r0) (k (h::r0)) hasH
def B1 (e f:W J) (d:g3) (k:W J->aa):aa :=
 Q0 e f fun hasH h m=>Eg d m fun r0=>AA (k r0) (k (h::r0)) hasH
def A9 (e f:W J) (d:e9) (k:W J->aa):aa :=
 Q0 e f fun hasH h m=>Ea d m fun r0=>AA (k r0) (k (h::r0)) hasH
lemma oM (d e:W J) (c:j8) (k:W J->aa):Ab d e c k=k (m3 d e (R3 c)):=by
 unfold Ab m3;rw[Dd];cases t9 d with
 | none=>simp[Lu]
 | some p=>simp[Lu]
lemma t8 (d e:W J) (c:g3) (k:W J->aa):B1 d e c k=k (m3 d e (m9 c)):=by
 unfold B1 m3;rw[Dd];cases t9 d with
 | none=>simp[Lv]
 | some p=>simp[Lv]
lemma A7 (d e:W J) (c:e9) (k:W J->aa):A9 d e c k=k (m3 d e (m5 c)):=by
 unfold A9 m3;rw[Dd];cases t9 d with
 | none=>simp[Lt]
 | some p=>simp[Lt]
lemma oW {f e:W J} (h:AV f e):f1 f=f1 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>simp[f1,g]
 | swap x y l=>simp[f1,Nat.or_left_comm]
 | trans _ _ d c=>exact d.trans c
lemma oV {f e:W J} (h:AV f e):e0 f=e0 e:=by
 induction h with
 | nil=>rfl
 | cons x _ g=>have i:=oW ‹_›;simp[e0,i,g]
 | swap x y l=>simp only[e0,f1];apply au;intro r;simp only[ar,aq];cases x.s1.testBit r<;>cases y.s1.testBit r<;>cases (f1 l).testBit r<;>cases (e0 l).testBit r<;>rfl
 | trans _ _ d c=>exact d.trans c
lemma nQ (c:ℕ) {g f:W J} (h:AV g f):n0 c g=n0 c f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[n0,i]
 | swap x y l=>simp[n0,Nat.or_left_comm]
 | trans _ _ e d=>exact e.trans d
lemma Lk (c:ℕ) {e d:W J} (h:AV e d):l5 c e=l5 c d:=by
 rw[H5,H5,oV h,nQ _ h]
 have f:e.all (l7 (c^^^e0 d))=d.all (l7 (c^^^e0 d)):=by
  cases i:e.all (l7 (c^^^e0 d))<;>cases g:d.all (l7 (c^^^e0 d))
  . rfl
  . exfalso;rw[bo] at g;have:e.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>g x (h.subset j));rw[this] at i;cases i
  . exfalso;rw[bo] at i;have:d.all (l7 (c^^^e0 d))=AC:=bo.mpr (fun x j=>i x (h.symm.subset j));rw[this] at g;cases g
  . rfl
 rw[f]
lemma E3 (f:ℕ) (g:J) (d e c:W J):l5 f (g::m3 d e c)=l5 f (g::f4 d e c) :=
 Lk f (List.Perm.cons g (C3 d e c))
lemma W1 (g:ℕ) (h c:J) (e f d:W J):l5 g (h::c::m3 e f d)=l5 g (h::c::f4 e f d) :=
 Lk g (List.Perm.cons h (List.Perm.cons c (C3 e f d)))
lemma M1 (d:aa) {g f:W J} (h:AV g f):c0 d g=c0 d f:=by
 induction h with
 | nil=>rfl
 | cons x _ i=>simp[p4,i]
 | swap x y l=>simp[p4,Nat.or_left_comm]
 | trans _ _ e c=>exact e.trans c
def x6 (d:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (beq a.tt d) (fun _ _ _=>AB) t) ws
lemma Lz (c:ℕ) (d:W J):x6 c d=(d.map J.tt==[c]):=by
 cases d with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[x6];rfl
  | cons _ _=>simp[x6]
def x7 (nb:aa) (d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (AA (beq (lor a.tt b.tt) d) AC (beq (land a.tt b.tt) d)) (fun _ _ _=>AB) t2) t) ws
def D0 (nb:aa) (f d e:ℕ) (ws:W J):aa:=AD (motive:=fun _=>aa) AB (fun a t _=>AD (motive:=fun _=>aa) (AA (AA AB (beq a.tt e) nb) AC (beq a.tt d)) (fun b t2 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AB (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AC (beq (land a.tt nbw) d)) AC (beq (lor na b.tt) d)) AC (beq (land na b.tt) d)) AC (beq aob e)) AC (beq ab e)) nb) AC (beq aob d)) AC (beq ab d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun c t3 _=>AD (motive:=fun _=>aa) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AC (beq (lor (land b.tt c.tt) a.tt) d)) AC (beq (land (lor a.tt c.tt) b.tt) d)) AC (beq (lor (land a.tt c.tt) b.tt) d)) AC (beq (land aob c.tt) d)) AC (beq (lor ab c.tt) d)) AC (beq (lor aob c.tt) d)) AC (beq (land ab c.tt) d)) AC (beq c.tt d)) AC (beq b.tt d)) AC (beq a.tt d)) (fun _ _ _=>AB) t3) t2) t) ws
def h8 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma z5 (c:W J):h8 c=c.length:=by
 induction c with
 | nil=>rfl
 | cons _ _ d=>change h8 _+1=_+1;rw[d]
def j5 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j7 (d tt g h f e i:ℕ) (a b:J) (k:J->aa):aa:=AE (motive:=fun _=>aa) AB (fun tt _=>AE (motive:=fun _=>aa) AB (fun g _=>AE (motive:=fun _=>aa) AB (fun h _=>AE (motive:=fun _=>aa) AB (fun f _=>AE (motive:=fun _=>aa) AB (fun e _=>AE (motive:=fun _=>aa) AB (fun i _=>AE (motive:=fun _=>aa) AB (fun x _=>AE (motive:=fun _=>aa) AB (fun y _=>AE (motive:=fun _=>aa) AB (fun zc _=>AE (motive:=fun _=>aa) AB (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def El (k i d ls pz:ℕ) (e:aa) (g:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (l j:W J):aa :=
 let tt:=xor k a.tt;
 AA AB
  (let f:=sub pz a.c;
   AA AB
    (AA AB
     (let baseZ0:=lor (lor (c8 l) (c8 j)) a.a0;
      AE (motive:=fun _=>aa) AB (fun tt _ =>
      AE (motive:=fun _=>aa) AB (fun m _ =>
      AE (motive:=fun _=>aa) AB (fun n _ =>
       Fp l j fun r =>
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
     (x5 k tt ws))
    (beq (land f d) d))
  (I2 ls a.tt tt)
def u9 (k j h e ls pz:ℕ) (d:aa) (g:ℕ->ℕ->W J->aa) (ws:W J):W J->W J->aa:=fun l f=>AD (motive:=fun _=>W J->aa) (fun _=>AB) (fun a i ih f=>AA (ih (a::f)) AC (AA AB (El k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
abbrev t7:=J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->g3->ℕ->aa
abbrev v3:=J->aa->J->aa->ℕ->ℕ->W J->W J->e9->ℕ->aa
abbrev O9:=J->J->W J->W J->j8->ℕ->ℕ->ℕ->ℕ->ℕ->aa
def B9 (j m:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (m a b g d h e k i f (lor a.tt b.tt))) AC (j a b g d h e k i f (land a.tt b.tt)))
  l m0 p1 p0
def P3 (ls:ℕ) (m j:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (AA
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls))
     (AA (j a b g d h e k i f (lor a.tt b.tt)) AC (m a b g d h e k i f (land a.tt b.tt)))
     (beq b.tt ls)))
  l m0 p1 p0
def P2 (ls:ℕ) (g m:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih j h i =>
   AA (AA (ih (b::j) (lor h b.s1) (lor i b.s0)) AC (m a b h d i e k j f (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (g a b h d i e k j f tt) AB (ble tt ls)) AB (ble b.tt ls))
     (g a b h d i e k j f (land a.tt b.tt))
     (beq b.tt ls)))
  l m0 p1 p0
def F5 (ls:ℕ) (j:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e q f ih i g h =>
   AA
    (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC
     (let tt:=lor a.tt b.tt;AA (j a b g d h e k i f tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  l m0 p1 p0
def F1 (j:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b d e _ f ih i g h =>
   AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g d h e k i f (lor a.tt b.tt)))
  l m0 p1 p0
def F4 (ls:ℕ) (m j:t7) (a:J) (k:W J) (l:g3) (m0:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun b e f q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (m a b g e h f k i d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (F1 j a k d (b::i) (lor g b.s1) (lor h b.s0)) AC (j a b g e h f k i d (lor a.tt b.tt)))
    (ble q ls))
  l m0 p1 p0
def F6 (f i:t7) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih h e d =>
   AA (ih (a::h) (lor e a.s1) (lor d a.s0)) AC (B9 f i a h g [] e d))
  l2 d p1 p0
def N1 (ls:ℕ) (e h:t7) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a _ _ _ g ih i f d =>
   AA (ih (a::i) (lor f a.s1) (lor d a.s0)) AC (AA
     (AA (P2 ls e h a i g [] f d) (P3 ls e h a i g [] f d) (ble a.tt ls))
     (B9 e h a i g [] f d) (beq a.tt ls)))
  l2 d p1 p0
def F7 (ls:ℕ) (i g:t7) (l2:g3) (d:W J) (p1 p0:ℕ):aa :=
 g3.rec (motive:=fun _=>W J->ℕ->ℕ->aa) (fun _ _ _=>AB)
  (fun a2 _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (lor f a2.s1) (lor d a2.s0)) AC
     (AA (F4 ls i g a2 h e [] f d) (F5 ls g a2 h e [] f d) (ble a2.tt ls)))
    AB (ble q ls))
  l2 d p1 p0
def p7 (ls:ℕ) (d e:t7) (l2:g3):aa :=
 AA
  (g3.rec (motive:=fun _=>aa) AB
   (fun a _ _ _ f _ =>
    AA (N1 ls d e l2 [] 0 0)
     (AA (F7 ls d e f [a] a.s1 a.s0) AC (B9 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (F6 d e l2 [] 0 0)
  (beq ls 0)
def X2 (e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (n o:W J) (i:j8) (tt k l h g:ℕ):aa :=
 let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
 AA AB
  (AA AB
   (let m:=xor g h
    j5 d tt k l h g m a b fun nw =>
     Ab n o i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o5 tt ws))
  (beq (land f e) e)
def X8 (k e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J)
  (a b:J) (o p:W J) (i:j8) (tt l m h g:ℕ):aa :=
 let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
 AA AB
  (AA AB
   (let n:=xor g h
    j7 d tt l m h g n a b fun nw =>
     Ab o p i fun r =>
      AE (motive:=fun _=>aa) AB (fun f _=>j nw.tt f (nw::r)) (add f 1))
   (o6 k tt ws))
  (beq (land f e) e)
def H3 (p f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n j:ℕ) (m o:W J) (k:j8) (tt:ℕ):aa :=
 let e:=land a.lo b.lo;let i:=land a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (X2 f d pz l ws a b m o k tt e i h g) (beq (lor (lor n j) h) p)
def C4 (m q f d pz:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (o j:ℕ) (n p:W J) (k:j8) (tt:ℕ):aa :=
 let e:=lor a.lo b.lo;let i:=lor a.hi b.hi;let g:=xor e i;let h:=land e g
 AA AB (X8 m f d pz l ws a b n p k tt e i h g) (beq (lor (lor o j) h) q)
def Ce (m:ℕ) (dA dO:O9) (a:J) (zt zl zh:ℕ) (l:W J) (n:j8) (m0:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA
    (AA (ih (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
    AC
    (let d:=land zl b.lo;let g:=land zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dA a b l k i (land zt b.tt) d g f e) (beq (lor (lor j h) f) m)))
  n m0 p0
def Fd (n ls:ℕ) (dO:O9) (a:J) (zt zl zh:ℕ) (m:W J) (l:j8) (m0:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
def En (n:ℕ) (dO:O9) (a:J) (zt zl zh:ℕ) (m:W J) (l:j8) (m0:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b h _ i ih k j =>
   AA (ih (b::k) (lor j b.s0)) AC
    (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
     AA AB (dO a b m k i (lor zt b.tt) d g f e) (beq (lor (lor j h) f) n)))
  l m0 p0
def Fc (m ls:ℕ) (dA dO:O9) (a:J) (zt zl zh:ℕ) (l:W J) (n:j8) (m0:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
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
    (AA (En m dO a zt zl zh l h (b::k) (lor j b.s0)) AC
     (let d:=lor zl b.lo;let g:=lor zh b.hi;let e:=xor d g;let f:=land d e
      AA AB (dO a b l k h (lor zt b.tt) d g f e) (beq (lor (lor j i) f) m)))
    (ble q ls))
  n m0 p0
def Ff (g ls:ℕ) (dA dO:O9) (l1:j8) (d:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 _ q e ih f d =>
   AA
    (AA (ih (a2::f) (lor d a2.s0)) AC
     (AA (Fc g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Fd g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    AB (ble q ls))
  l1 d p0
def Fe (g:ℕ) (dA dO:O9) (l1:j8) (d:W J) (p0:ℕ):aa :=
 j8.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a _ _ e ih f d =>
   AA (ih (a::f) (lor d a.s0)) AC (Ce g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d p0
def H4 (k i e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (o:j8):aa :=
 let dA:=X2 e d pz f ws
 let dO:=X8 k e d pz f ws
 AA
  (j8.rec (motive:=fun _=>aa) AB
   (fun a _ _ j _ =>
    AA
     (S2 ws fun _ l2 =>
      p7 ls
       (fun a b _ _ m g l n h tt=>H3 i e d pz f ws a b m g l n (j6 (m9 h)) tt)
       (fun a b _ _ m g l n h tt=>C4 k i e d pz f ws a b m g l n (j6 (m9 h)) tt)
       l2)
     (AA (Ff i ls dA dO j [a] a.s0) AC (Ce i dA dO a a.tt a.lo a.hi [] j [] 0))
     (beq a.tt ls))
   o)
  (Fe i dA dO o [] 0)
  (beq ls 0)
def Z9 (z0 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (t:aa) (a b:J) (z1 y:ℕ) (v z:W J) (s:g3) (tt i n u:ℕ):aa :=
 let l:=xor n u
 let m:=land n l
 let f:=lor (lor z1 y) m
 let q (k:J->W J->aa):aa :=
  AA AB
   (let x:=xor l m
    AA
     (j5 e tt n u m l x a b fun nw=>B1 v z s fun r=>k nw r)
     (j7 e tt n u m l x a b fun nw=>B1 v z s fun r=>k nw r)
     t)
   (AA (o5 tt ws) (o6 z0 tt ws) t)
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
def Q7 (k o d e f sz ls pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 p7 ls
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA AB (Z9 k o d e f sz pz j ws AB a b m g l n i tt h (land a.lo b.lo) (land a.hi b.hi)) (beq (land h d) d))
  (fun a b _ _ m g l n i tt =>
   let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA AB (Z9 k o d e f sz pz j ws AC a b m g l n i tt h (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land h d) d))
  l2
def V1 (h j:v3) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (AA (ih (b::g) (lor f b.s1)) AC (j a ka b kb f d i g e (lor a.tt b.tt))) AC (h a ka b kb f d i g e (land a.tt b.tt)))
  k m0 p1
def Jf (ls:ℕ) (j h:v3) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (AA
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d i g e tt) AB (ble tt ls))
     (AA (h a ka b kb f d i g e (lor a.tt b.tt)) AC (j a ka b kb f d i g e (land a.tt b.tt)))
     (beq b.tt ls)))
  k m0 p1
def Je (ls:ℕ) (f j:v3) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih h g =>
   AA (AA (ih (b::h) (lor g b.s1)) AC (j a ka b kb g d i h e (lor a.tt b.tt))) AC (AA
     (AA (let tt:=land a.tt b.tt;AA (f a ka b kb g d i h e tt) AB (ble tt ls)) AB (ble b.tt ls))
     (f a ka b kb g d i h e (land a.tt b.tt))
     (beq b.tt ls)))
  k m0 p1
def Fj (ls:ℕ) (h:v3) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d q e ih g f =>
   AA
    (AA (ih (b::g) (lor f b.s1)) AC
     (let tt:=lor a.tt b.tt;AA (h a ka b kb f d j g e tt) AB (ble tt ls)))
    AB (ble (lor a.tt q) ls))
  i m0 p1
def Eq (h:v3) (a:J) (ka:aa) (j:W J) (i:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb d _ e ih g f =>
   AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f d j g e (lor a.tt b.tt)))
  i m0 p1
def Fi (ls:ℕ) (j h:v3) (a:J) (ka:aa) (i:W J) (k:e9) (m0:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun b kb e q d ih g f =>
   AA
    (AA (AA (ih (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt))) AC (AA
      (let tt:=land a.tt b.tt;AA (j a ka b kb f e i g d tt) AB (ble tt ls))
      AB (ble b.tt ls)))
    (AA (Eq h a ka i d (b::g) (lor f b.s1)) AC (h a ka b kb f e i g d (lor a.tt b.tt)))
    (ble q ls))
  k m0 p1
def Fk (e i:v3) (l1:e9) (g:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h d=>AA (ih (a::h) (lor d a.s1)) AC (V1 e i a ka h f [] d))
  l1 g p1
def Fl (ls:ℕ) (d g:v3) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a ka _ _ f ih h e =>
   AA (ih (a::h) (lor e a.s1)) AC (AA
     (AA (Je ls d g a ka h f [] e) (Jf ls d g a ka h f [] e) (ble a.tt ls))
     (V1 d g a ka h f [] e) (beq a.tt ls)))
  l1 i p1
def Fm (ls:ℕ) (h f:v3) (l1:e9) (i:W J) (p1:ℕ):aa :=
 e9.rec (motive:=fun _=>W J->ℕ->aa) (fun _ _=>AB)
  (fun a2 ka2 _ q d ih g e =>
   AA
    (AA (ih (a2::g) (lor e a2.s1)) AC
     (AA (Fi ls h f a2 ka2 g d [] e) (Fj ls f a2 ka2 g d [] e) (ble a2.tt ls)))
    AB (ble q ls))
  l1 i p1
def y9 (ls:ℕ) (d e:v3) (l1:e9):aa :=
 AA
  (e9.rec (motive:=fun _=>aa) AB
   (fun a ka _ _ f _ =>
    AA (Fl ls d e l1 [] 0)
     (AA (Fm ls d e f [a] a.s1) AC (V1 d e a ka [] f [] 0))
     (beq a.tt ls))
   l1)
  (Fk d e l1 [] 0)
  (beq ls 0)
def Q8 (d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (m n:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j5 d tt f i h e l a b fun nw=>A9 m n j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o5 tt ws)
def R1 (l d:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (n o:W J) (j:e9) (tt g:ℕ):aa :=
 AA AB (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let m:=xor e h;j7 d tt f i h e m a b fun nw=>A9 n o j fun r=>AE (motive:=fun _=>aa) AB (fun g _=>k nw.tt g (nw::r)) (add g 1)) (o6 l tt ws)
def H7 (q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt t m s g:ℕ):aa :=
 let i:=sub t d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j5 e tt m s h g l a b fun nw=>A9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o5 tt ws)) (K4 q h g l d n p k)) (B5 q j h l d.s0 d.a0)) (beq (land i f) f)
def H9 (s q f e:ℕ) (o:ℕ->ℕ->W J->aa) (ws:W J) (a b d:J) (j:ℕ) (n p:W J) (k:e9) (tt u m t g:ℕ):aa :=
 let i:=sub u d.c;AA AB (let h:=land m g;let l:=xor g h;AA AB (AA AB (AA AB (j7 e tt m t h g l a b fun nw=>A9 n p k fun r=>AE (motive:=fun _=>aa) AB (fun i _=>o nw.tt i (nw::d::r)) (add i 1)) (o6 s tt ws)) (K4 q h g l d n p k)) (B5 q j h l d.s0 d.a0)) (beq (land i f) f)
def Dq (m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j q:W J) (k:e9) (tt p i n g:ℕ):aa :=
 let d:=sub (sub p a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let o:=xor g h;j5 e tt i n h g o a b fun nw=>A9 j q k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o5 tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def Du (n m f e:ℕ) (l:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (j s:W J) (k:e9) (tt q i o g:ℕ):aa :=
 let d:=sub (sub q a.c) b.c;AA AB (let h:=land i g;AA AB (AA AB (let p:=xor g h;j7 e tt i o h g p a b fun nw=>A9 j s k fun r=>AE (motive:=fun _=>aa) AB (fun d _=>l nw.tt d (AA (nw::b::a::r) (nw::a::b::r) j.isEmpty)) (add d 1)) (o6 n tt ws)) (beq (lor m h) m)) (beq (land d f) f)
def K9 (m e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (Q8 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def L4 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->aa) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:e9) (tt:ℕ):aa :=
 AA AB (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (R1 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def X6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:e9) (tt:ℕ):aa:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AB (H7 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AC (AA AB (Q8 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def X9 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->aa) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AB (H9 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AC (AA AB (R1 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p9 (j e d pz:ℕ) (k:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (s r:ℕ) (p q:W J) (h:e9) (tt:ℕ):aa:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AB (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AB (Dq j e d i ws a b p q h tt l n o m) k) AC (AA AB (AA AB (H7 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AC (AA AB (AA AB (H7 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AC (AA AB (Q8 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def q1 (j k e d pz:ℕ) (l:aa) (i:ℕ->ℕ->W J->aa) (ws:W J) (a:J) (ka:aa) (b:J) (kb:aa) (t s:ℕ) (q r:W J) (h:e9) (tt:ℕ):aa:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AB (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AB (Du j k e d i ws a b q r h tt m o p n) l) AC (AA AB (AA AB (H9 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AC (AA AB (AA AB (H9 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AC (AA AB (R1 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def R6 (l e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (j f:ℕ) (i k:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (K9 l e d pz h ws a b j f i k g tt)
       (X6 l e d pz h ws a b b j f i k g tt) kb)
  (AA (X6 l e d pz h ws a b a j f i k g tt)
       (p9 l e d pz AB h ws a AC b AC j f i k g tt) kb) ka
def R9 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->aa) (ws:W J)
  (a:J) (ka:aa) (b:J) (kb:aa) (k f:ℕ) (j l:W J) (g:e9) (tt:ℕ):aa :=
 AA
  (AA (L4 i m e d pz h ws a b k f j l g tt)
       (X9 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (X9 i m e d pz h ws a b a k f j l g tt)
       (q1 i m e d pz AB h ws a AC b AC k f j l g tt) kb) ka
def Dk (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (l1:e9):aa :=
 y9 ls (fun a _ b _=>K9 g e d pz f ws a b)
        (fun a _ b _=>L4 h g e d pz f ws a b) l1
def Eh (h g e d ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J):aa :=
 Er pz e ws fun _ i =>
  y9 ls (R6 g e d pz f ws) (R9 h g e d pz f ws) i
def Ei (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=K9 l e d pz k ws
 let drO:=L4 m l e d pz k ws
 let doA:=R6 l e d pz k ws
 let doO:=R9 m l e d pz k ws
 y9 ls
  (fun a _ b _ i f h j g tt =>
   AA (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doA a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v1))
    (doO a (ck a) b (ck b) i f h j g tt) (beq a.tt v1))
  l1d
def Ej (m l e d ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9) (v1 v2:ℕ):aa :=
 let ck (w:J):=beq (land (sub pz w.c) e) e
 let drA:=K9 l e d pz k ws
 let drO:=L4 m l e d pz k ws
 let doA:=R6 l e d pz k ws
 let doO:=R9 m l e d pz k ws
 y9 ls
  (fun a _ b _ i f h j g tt =>
   AA (drA a b i f h j g tt)
    (AA (drA a b i f h j g tt) (doA a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  (fun a _ b _ i f h j g tt =>
   AA (drO a b i f h j g tt)
    (AA (drO a b i f h j g tt) (doO a (ck a) b (ck b) i f h j g tt) (beq b.tt v2))
    (beq a.tt v1))
  l1d
def N0 (g i e d h dup ls pz:ℕ) (j f:ℕ->ℕ->W J->aa) (ws:W J) (l1d:e9):aa :=
 AA
  (Ly (xor i dup) l1d
   (AA (u9 g i e h ls pz AC j ws ws []) AC (Eh g i e d ls pz f ws))
   (fun v1=>AA (u9 g i e h ls pz AC j ws ws []) AC (Ei g i e d ls pz f ws l1d v1))
   (Ej g i e d ls pz f ws l1d)
   (Dk g i e d ls pz f ws l1d))
  (AA (u9 g i e h ls pz AC j ws ws []) AC
   (Er pz e ws fun _ k =>
    y9 ls (p9 i e d pz AC f ws) (q1 g i e d pz AC f ws) k))
  (beq h i)
def Dh (j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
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
       (j5 e tt l n h f m a b fun nw =>
        A9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o5 tt ws))
      (W4 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Dl (t j g e pz:ℕ) (q:ℕ->ℕ->W J->aa) (ws:W J)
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
       (j7 e tt l n h f m a b fun nw =>
        A9 p s k fun r =>
         AE (motive:=fun _=>aa) AB (fun i _=>q nw.tt i (nw::r)) (add i 1))
       (o6 t tt ws))
      (W4 j h f m p s k))
     (AA (beq (lor d m) j) AC (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ed (zb q d g ls pz:ℕ) (u:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 let bOneG (z:aa) (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt e w z0:ℕ):aa :=
  let i:=xor w z0
  let j:=land w i
  let v:=lor (lor t m) j
  let z1 (p:ℕ) (k:J->W J->aa):aa :=
   AA AB
    (AA
     (j5 g tt w z0 j i p a b fun nw=>B1 n o f fun r=>k nw r)
     (j7 g tt w z0 j i p a b fun nw=>B1 n o f fun r=>k nw r)
     z)
    (AA (o5 tt ws) (o6 zb tt ws) z)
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
       (Di q j i p n o f))
      (AA (beq (lor h p) q) AC (beq (lor h j) q)))
     (beq (lor h i) q))
 let z2 (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AB (bOneG AB a b s l t m n o f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let za (a b:J) (s l t m:ℕ) (n o:W J) (f:g3) (tt:ℕ):aa :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AB (bOneG AC a b s l t m n o f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 p7 ls z2 za l2
def S4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->aa) (ws:W J) (j:e9):aa :=
 AA
  (y9 ls (fun a _ b _=>Dh h e d pz f ws a b)
          (fun a _ b _=>Dl i h e d pz f ws a b) j)
  (S2 ws fun _ l2=>Ed i h e d ls pz f ws l2)
  (beq g h)
def S5 (za u d g ls pz:ℕ) (y:aa) (j:ℕ->ℕ->W J->aa) (ws:W J) (l2:g3):aa :=
 let bOneG (v:aa) (a b:J) (s i:ℕ) (m o:W J) (f:g3) (tt e h l:ℕ):aa :=
  let p:=xor h l
  let n:=lor (lor s i) p
  let t (k:J->W J->aa):aa :=
   AA AB
    (let w:=land h p
     let z:=xor p w
     AA
      (j5 g tt h l w p z a b fun nw=>B1 m o f fun r=>k nw r)
      (j7 g tt h l w p z a b fun nw=>B1 m o f fun r=>k nw r)
      v)
    (AA (o5 tt ws) (o6 za tt ws) v)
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
 p7 ls x z2 l2
def Z4 (k i j h e nk:ℕ) (g:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let d:=succ nk
 AA (AA AB
  (AA
   (S2 ws fun f l2=>AA AB (Q7 k j h e d sz ls pz g ws l2) (beq f j))
   (Et ws fun f l0=>AA AB (H4 k j h e ls pz g ws l0) (beq f j))
   (beq sz (succ d)))
  (ble sz (succ d))) AC (x6 i ws)
def Z8 (h l k g f nk:ℕ) (i j:ℕ->ℕ->W J->aa) (ls pz:ℕ) (ws:W J):aa :=
 let sz:=h8 ws;let e:=succ nk
 AA (AA AB (AA (AA (AA
  (S2 ws fun d l2=>AA (u9 h k g d ls pz AC i ws ws []) AC (S5 h k g f ls pz (beq (succ (succ sz)) e) j ws l2))
  (Ln ws fun d dup l1d=>N0 h k g f d dup ls pz i j ws l1d) (beq (succ sz) e))
  (Mb ws fun d m=>AA (u9 h k g d ls pz AB i ws ws []) AC (S4 h k g f d ls pz j ws m)) (beq sz e))
  (Et ws fun d l0=>AA AB (H4 h k g f ls pz i ws l0) (beq d k)) (beq sz (succ e)))
  (ble sz (succ e))) AC (x6 l ws)
def y8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa):=let e:=shiftRight g 5;AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>x6 d ws,fun _ _ ws=>x6 d ws) (fun k ih=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>x7 AB d f ws,fun _ _ ws=>x7 AC d f ws) (fun k1 _=>AE (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun _ _ ws=>D0 AB h d f ws,fun _ _ ws=>D0 AC h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->aa)×(ℕ->ℕ->W J->aa)) (fun ih0 ih1=>(Z4 h d i g e (succ (succ k2)) ih0,Z8 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l8 (g d e h f:ℕ) (k:ℕ) (nb:aa) (ls pz:ℕ) (ws:W J):aa:=if nb then (y8 g d e h f k).2 ls pz ws else (y8 g d e h f k).1 ls pz ws
lemma X4 (e d f g c k:ℕ):y8 e d f g c (k+3)=(Z4 e d g c (shiftRight c 5) (k+2) (y8 e d f g c (k+2)).1,Z8 e d g c (shiftRight c 5) (k+2) (y8 e d f g c (k+2)).1 (y8 e d f g c (k+2)).2):=by rfl
def v8 (d:ℕ) (chkT chkS:aa) (ls pz:ℕ) (c:W J):W h5:=if chkT then (if beq (c0 AB c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def u4 (v g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:aa):W h5 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o6 v tt ws else o5 tt ws) then [] else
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
  then v8 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B5 g other j n a.s0 a.a0)
  then v8 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B5 g other j n b.s0 b.a0)
  then v8 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v8 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def E8 (h i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W h5
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=f4 j k g
  u4 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  u4 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  E8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l4 (g i f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h5
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  E8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def M3 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W h5 :=
 let tt:=xor h a.tt
 if !I2 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !x5 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c0 AB k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def x8 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h5
 | [],_,_=>[]
 | a::post,h,d =>
  M3 g i f e sz ls pz ws a d (h.reverse++post) post ++
  x8 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def v9 (f g e nk:ℕ) (p:aa×h5):W (aa×h5) :=
 let sz:=h8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c0 AB p.2.ws) g then
   (l4 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
  else []
 else
  (l4 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s)) ++
  (x8 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s))
lemma o3 {α:Type} (c:aa) (l:W α) (f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma o4 (d:ℕ) (e g:aa) (i h:ℕ) (c:W J) (f:h5->aa):(v8 d e g i h c).any f=if e then (beq (c0 AB c) d&&f ⟨i,h,c⟩) else if g then (l5 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold v8;cases e<;>cases g<;>cases beq (c0 AB c) d<;>cases l5 d c<;>simp
lemma lJ (f a b:J) (d e c:W J):c0 AB (f::a::b::f4 d e c)=lor (c8 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[f4,g9,p4,C2,A5,e6,i4];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c0 AB d).testBit r<;>cases (c0 AB e).testBit r<;>cases (c0 AB c).testBit r<;>rfl
lemma lP (f a:J) (d e c:W J):c0 AB (f::a::f4 d e c)=lor (lor (lor (lor (c8 d) (c8 e)) (c8 c)) f.s0) a.s0:=by
 simp only[f4,g9,p4,C2,A5,e6,i4];apply au;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c0 AB d).testBit r<;>cases (c0 AB e).testBit r<;>cases (c0 AB c).testBit r<;>rfl
def l9 (w g f:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (v z p:W J) (h:aa):W h5 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !j2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then o6 w tt ws else o5 tt ws) then [] else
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
 let other:=lor pmCut (c0 d p)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then v8 g AB (d&&beq sz e) tt l (nw::r) else []) ++
 (let u:=sub l a.c
  if ble sz e&&beq (land u f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B5 g other j n a.s0 a.a0)
  then v8 g (d&&beq sz e) (d&&beq (succ sz) e) tt u (nw::a::r) else []) ++
 (let t:=sub l b.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B5 g other j n b.s0 b.a0)
  then v8 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then v8 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (AA (nw::b::a::r) (nw::a::b::r) v.isEmpty) else [])
lemma kL (i j g:ℕ) (d:aa) (f o q p:ℕ) (m:W J) (a b:J) (e c:W J) (h:aa) (P:h5->aa):(l9 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (c0 d []) (c0 d e)) [] e c h).any P=(u4 i j g d f o q p m a b (e6 d a) (e6 d b) (lor (c0 d []) (c0 d c)) (f4 [] c e) e h).any P:=by
 have l:lor (lor (c0 d []) (c0 d e)) (c0 d c)=lor (lor (c0 d []) (c0 d c)) (c0 d e):=by
  simp only[z3,i4,Nat.zero_or];exact bh _ _
 have r:m3 [] e c=f4 [] c e:=by simp[m3,f4,t9]
 unfold l9 u4;simp only[l,r,List.isEmpty_nil]
lemma R7 (c:aa) (x y:ℕ):(if c then lor x y else land x y)=(if c then lor y x else land y x):=by cases c<;>simp[bj,bh]
lemma kH (l s i:ℕ) (d:aa) (j sz m p:ℕ) (ws:W J) (h a b:J) (e g f:W J) (c:aa) (P:h5->aa):(l9 l s i d j sz m p ws a b (e6 d a) (e6 d b) (lor (c0 d (e++[h])) (c0 d g)) (e++[h]) g f c).any P=(u4 l s i d j sz m p ws b a (e6 d b) (e6 d a) (lor (c0 d (f++[h])) (c0 d g.reverse)) (f4 (f++[h]) g.reverse e) e c).any P:=by
 have y:lor (lor (c0 d (e++[h])) (c0 d g)) (c0 d f) =
   lor (lor (c0 d (f++[h])) (c0 d g.reverse)) (c0 d e):=by
  simp only[C2,p4,z3,A5,i4,co];apply au;intro r;simp only[ar];cases (c0 d e).testBit r<;>cases (e6 d h).testBit r<;>cases (c0 d g).testBit r<;>cases (c0 d f).testBit r<;>rfl
 have hr:m3 (e++[h]) g f=f4 (f++[h]) g.reverse e:=by simp[nY,f4]
 have a1:(e++[h]).isEmpty=AB:=by cases e<;>rfl
 have v:j2 m a.tt b.tt (if c then lor a.tt b.tt else land a.tt b.tt) =
   j2 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt):=by
  rw[R7 c a.tt b.tt];cases h1:j2 m a.tt b.tt _<;>cases h2:j2 m b.tt a.tt _
  . rfl
  . exfalso;rw[E9] at h2;rw[(E9 m a.tt b.tt _).mpr (by tauto)] at h1;cases h1
  . exfalso;rw[E9] at h1;rw[(E9 m b.tt a.tt _).mpr (by tauto)] at h2;cases h2
  . rfl
 have t:(if c then sub p (lor (land a.b b.nc) (land b.b a.nc)) else sub p (lor (land a.a b.nc) (land b.a a.nc))) =
   (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))):=by
  cases c<;>simp[bh]
 have q:∀ x,sub (sub x a.c) b.c=sub (sub x b.c) a.c:=fun x=>by change (x - a.c) - b.c=(x - b.c) - a.c;omega
 have o:∀ x1 x2 x3 z:aa,(((x1||x2)||x3)||z)=(((x1||x3)||x2)||z):=fun x1 x2 x3 z=>by
  cases x1<;>cases x2<;>cases x3<;>cases z<;>rfl
 have a0:(if c then land a.a b.a else lor a.a b.a)=(if c then land b.a a.a else lor b.a a.a):=by cases c<;>simp[bj,bh]
 unfold l9 u4;dsimp only;rw[v]
 simp only[y,hr,a1,R7 c a.tt b.tt,t,a0,R7 c a.b b.b,
  R7 c a.lo b.lo,R7 c a.hi b.hi,q]
 cases j2 m b.tt a.tt (if c then lor b.tt a.tt else land b.tt a.tt)
 . rfl
 . simp only[ah,ad,↓reduceIte];cases beq (land (if c then sub p (lor (land b.b a.nc) (land a.b b.nc)) else sub p (lor (land b.a a.nc) (land a.a b.nc))) i) i
   . rfl
   . simp only[ah,ad,↓reduceIte];cases (if c then o6 l (if c then lor b.tt a.tt else land b.tt a.tt) ws else o5 (if c then lor b.tt a.tt else land b.tt a.tt) ws)
     . rfl
     . simp only[ah,ad,↓reduceIte,ap];exact o _ _ _ _
lemma H2 {x:J} {c m r:W J} (h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by
 cases d:m.reverse with
 | nil=>left;have f:m=[]:=(by simpa using congrArg BT d);exact ⟨f,by simpa[f] using h⟩
 | cons y g=>rw[d] at h;simp only[cd,cn] at h;exact inr ⟨g.reverse,by have:=congrArg BT d;simpa[ba,h.1] using this,by simpa using h.2⟩
lemma v4 {c a b z:ℕ} (h:j2 c a b z=AC) (g:c≠0) (f:a≠c) (e:b≠c):c < z:=by
 rcases (E9 ..).mp h with rfl | rfl | rfl | d
 . exact absurd rfl g
 . exact absurd rfl f
 . exact absurd rfl e
 . exact d
lemma M6 {c a b z:ℕ} (h:c < z):j2 c a b z=AC:=(E9 ..).mpr (inr (inr (inr h)))
lemma Mf {c a b z:ℕ} (h:b=c):j2 c a b z=AC:=(E9 ..).mpr (inr (inr (inl h)))
lemma kK (q v i:ℕ) (d:aa) (e sz ls pz:ℕ) (ws:W J) (a:J) (l:W J) (P:h5->aa):∀ j g,(E8 q v i d e sz ls pz ws a (e6 d a) l j g (lor (c0 d l) (c0 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(u4 q v i d e sz ls pz ws a b (e6 d a) (e6 d b) (lor (c0 d l) (c0 d (o++g))) (f4 l (o++g) c) c t).any P=AC:=by
 have z:∀ (p m:W J) (b:J),lor (lor (c0 d p) (c0 d m)) (e6 d b)=lor (c0 d p) (c0 d (b::m)):=fun p m b=>by
  change (c0 d p|||c0 d m)|||e6 d b=c0 d p|||(e6 d b|||c0 d m);rw[bg,bh (c0 d m) (e6 d b)]
 intro j;induction j with
 | nil=>intro _;simp only[E8,any_nil,ad,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h
 | cons b c ih =>
  intro g;simp only[E8,ap,ae,z,ih (b::g)];constructor
  . rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩)
    . exact ⟨[],b,c,rfl,AB,by simpa using h1⟩
    . exact ⟨[],b,c,rfl,AC,by simpa using h2⟩
    . exact ⟨o++[b],a0,f,by simpa[AL,aN] using s,t,by simpa[aN] using y⟩
  . rintro ⟨o,a0,f,s,t,y⟩;rcases H2 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t
      . exact inl (inl (by simpa using y))
      . exact inl (inr (by simpa using y))
    . exact inr ⟨a1,a0,f,r,t,by simpa[aN] using y⟩
lemma kM (p r j:ℕ) (d:aa) (i sz ls pz:ℕ) (ws:W J) (P:h5->aa):∀ l f,(l4 p r j d i sz ls pz ws l f (c0 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(u4 p r j d i sz ls pz ws a b (e6 d a) (e6 d b) (lor (c0 d (m++f)) (c0 d g)) (f4 (m++f) g c) c o).any P=AC:=by
 have q:∀ (x:J) (v:W J),lor (c0 d v) (e6 d x)=c0 d (x::v):=fun x v=>bh _ _;have h0:∀ f:W J,c0 d f=lor (c0 d f) (c0 d []):=fun f=>by change c0 d f=c0 d f|||0;simp
 intro l;induction l with
 | nil=>intro _;simp only[l4,any_nil,ad,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h
 | cons a a0 ih =>
  intro f;simp only[l4,ap,ae,q,ih (a::f)];rw[h0 f,kK];constructor
  . rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩)
    . exact ⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩
    . exact ⟨m++[a],z,g,b,c,by simpa[AL,aN] using congrArg (a::·) e,o,by simpa[aN] using h2⟩
  . rintro ⟨m,z,g,b,c,y,o,t⟩;rcases H2 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩
    . simp only[cn] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩
    . exact inr ⟨a1,z,g,b,c,e,o,by simpa[aN] using t⟩
lemma Jw (j m i:ℕ) (d:aa) (f y ls z:ℕ) (p:W J) (P:h5->aa):(l4 j m i d f y ls z p p [] 0).any P=AC<->∃ g a e b c,f2 p=g.reverse++a::(e.reverse++b::c)/\∃ s:aa,(l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (c0 d g) (c0 d e)) g e c s).any P=AC:=by
 have o:=kM j m i d f y ls z p P p [];simp only[z3,AK] at o;rw[o]
 let K (l:aa) g a e b c:=∃ s:aa,
  (if l then u4 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (c0 d g) (c0 d e)) (f4 g e c) c s
   else l9 j m i d f y ls z p a b (e6 d a) (e6 d b) (lor (c0 d g) (c0 d e)) g e c s).any P=AC
 have q:∀ (h:J) (v:W J) (l:aa),
   (∃ g a e b c,h::v=g.reverse++a::(e.reverse++b::c)/\K l g a e b c) ->
   (∃ g a e b c,h::v.reverse=g.reverse++a::(e.reverse++b::c)/\K (!l) g a e b c):=by
  rintro h v l ⟨g,a,e,b,c,a0,s,r⟩;rcases H2 a0 with ⟨rfl,h0⟩ | ⟨a1,rfl,t⟩
  . simp only[cn] at h0;rcases h0 with ⟨rfl,t⟩;refine ⟨[],h,c,b,e,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simpa using this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,kL] using r
  . refine ⟨c++[h],b,e.reverse,a,a1,?_,s,?_⟩
    . have:=congrArg BT t;simp only[AL,ba,AO,aN,cd,cl] at this;simp only[AL,List.reverse_singleton,AF,AO];exact congrArg (h::·) this
    . cases l<;>simpa only[↓reduceIte,ad,ah,ai,kH,AO] using r
 cases p with
 | nil=>simp only[f2];constructor<;>(rintro ⟨p1,_,_,_,_,h,_⟩;cases p1.reverse<;>simp at h)
 | cons h v =>
  simp only[f2];constructor
  . exact fun hx=>by simpa only[K,ah,ad,↓reduceIte] using q h v AC (by simpa only[K,↓reduceIte] using hx)
  . exact fun hx=>by simpa only[K,ai,↓reduceIte,AO] using q h v.reverse AB (by simpa only[K,ad,↓reduceIte] using hx)
lemma Ae (x:J) (c:W J):lor (e7 c) x.s1=e7 (x::c):=bh _ _
lemma I4 (x:J) (c:W J):lor (c8 c) x.s0=c8 (x::c):=bh _ _
lemma B3 (p m:W J) (x:J):lor (lor (e7 p) (e7 m)) x.s1=lor (e7 p) (e7 (x::m)):=by change (e7 p|||e7 m)|||x.s1=e7 p|||(x.s1|||e7 m);rw[bg,bh (e7 m) x.s1]
lemma q4 (p m:W J) (x:J):lor (lor (c8 p) (c8 m)) x.s0=lor (c8 p) (c8 (x::m)):=by change (c8 p|||c8 m)|||x.s0=c8 p|||(x.s0|||c8 m);rw[bg,bh (c8 m) x.s0]
lemma Ad (p:W J):e7 p=lor (e7 p) (e7 []):=by change e7 p=e7 p|||0;simp
lemma I3 (p:W J):c8 p=lor (c8 p) (c8 []):=by change c8 p=c8 p|||0;simp
lemma qU (a:J):a.s1=e7 [a]:=by change a.s1=a.s1|||0;simp
lemma Pn (a:J):a.s0=c8 [a]:=by change a.s0=a.s0|||0;simp
lemma I1 {x y:ℕ} (h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (cs d)] at h;cases h
lemma C8 {x y:ℕ} (h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma A8 {x y:ℕ} (h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma M4 {x y:ℕ} (h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
lemma Kh (o:ℕ) (k2:W J) (y v:t7):let S1 p m:=lor (e7 p) (e7 m)
  let S0 p m:=lor (c8 p) (c8 m)
  let Hit a b e c d :=
   (j2 o a.tt b.tt (land a.tt b.tt)=AC /\
    y a b (S1 e c) (e7 d) (S0 e c) (c8 d) e c (e5 d) (land a.tt b.tt)=AC) \/
   (j2 o a.tt b.tt (lor a.tt b.tt)=AC /\
    v a b (S1 e c) (e7 d) (S0 e c) (c8 d) e c (e5 d) (lor a.tt b.tt)=AC)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (p7 o y v (e5 k2)=AC->Ex) /\
  ((k2.map J.tt).Nodup->Ex->p7 o y v (e5 k2)=AC):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,c2,j,hr,hh⟩;rcases H2 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,c2,j,c1,by simpa[aN] using hh⟩
  . rintro (hh | ⟨l3,c2,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨p1,r1,c,b,d,hr,hh⟩;rcases H2 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[aN] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[ba,aN] using c1,by simpa[aN] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o) ->
   (B9 y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[B9,e5,d2]
  | cons b d ih =>
   intro c o0;unfold B9 at ih ⊢;dsimp only[e5];rw[g1,g1,ae,ae,s];dsimp only[S1,S0];rw[B3,q4,ih (b::c) o0];have hp:∀ t,j2 o a.tt b.tt t=AC:=fun t=>(E9 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o ->
   (P3 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[P3,e5,d2]
  | cons b d ih =>
   intro c g l e1;unfold P3 at ih ⊢;dsimp only[e5];rw[g1,ae,s];dsimp only[S1,S0];rw[B3,q4,ih (b::c) g l e1];apply or_congr_left;simp only[i7,R5,Hit,S1,S0];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,ae,Mf (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o
     . simp only[ad,↓reduceIte,M6 (I1 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (v4 i g l e2) (Nat.not_lt.mpr (le_trans (K7 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ad,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (v4 i g l e2) (Nat.not_lt.mpr (le_trans (K7 a.tt b.tt) e1))
       . exact absurd (v4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (P2 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[P2,e5,d2]
  | cons b d ih =>
   intro c g l e3;unfold P2 at ih ⊢;dsimp only[e5];rw[g1,g1,ae,ae,s];dsimp only[S1,S0];rw[B3,q4,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:j2 o a.tt b.tt (lor a.tt b.tt)=AC:=M6 (lt_of_lt_of_le e3 (Y2 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[i7];by_cases e4:beq b.tt o=AC
   . simp only[e4,↓reduceIte,Mf (beq_eq.mp e4),true_and]
   . simp only[e4,ad,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o
     . simp only[ad,↓reduceIte];cases l1:ble (land a.tt b.tt) o
       . simp only[ad,↓reduceIte,M6 (I1 l1),true_and]
       . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (v4 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ad,false_iff];rintro ⟨i,_⟩;exact absurd (v4 i g l e2) (Nat.not_lt.mpr (le_trans (Da a.tt b.tt) (ble_eq.mp p2)))
 have t2:∀ a e f c,
   (F5 o v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->F5 o v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold F5;simp only[e5];constructor
   . intro h;cases c3:ble (lor a.tt (lor b.tt (i8 d))) o
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[i7] at h1;cases q:ble (lor a.tt b.tt) o
         . simp only[q,ad,↓reduceIte] at h1;exact inr ⟨M6 (I1 q),h1⟩
         . simp only[q,↓reduceIte,ad] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[B3,q4] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro g l e1 b1 l0;obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
     have m0:o < lor a.tt c2.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (v4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (K7 a.tt c2.tt) e1))
      . exact v4 i g l (b1 c2 b2)
     have c3:ble (lor a.tt (lor b.tt (i8 d))) o=AB:=C8 (lt_of_lt_of_le m0 (mM (ws:=b::d) b2));simp only[c3,g1,ae];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2
     . left;simp only[i7];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (v4 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (K7 a.tt b.tt) e1))
       . simp only[C8 (v4 i g l (b1 b (by simp))),ad,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[B3,q4];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (F1 v a e (e5 f) c (S1 e c) (S0 e c)=AC <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (e7 d) (S0 e (m1++c)) (c8 d) e (m1++c) (e5 d) (lor a.tt b.tt)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[F1,e5,ad,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold F1 at ih ⊢;dsimp only[e5];rw[g1,ae];dsimp only[S1,S0];rw[B3,q4,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,c2,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],c2,j,by simpa[ba,aN] using c1,by simpa[S1,S0,aN] using h2⟩
   . rintro ⟨m1,c2,j,hr,h2⟩;rcases H2 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,aN] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (F4 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->F4 o y v a e (e5 f) c (S1 e c) (S0 e c)=AC):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:J,j2 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>M6 (lt_of_lt_of_le e3 (Y2 a.tt x.tt));unfold F4;simp only[e5];constructor
   . intro h;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[i7] at h1;cases p2:ble b.tt o
         . simp only[p2,ad,↓reduceIte] at h1;cases l1:ble (land a.tt b.tt) o
           . simp only[l1,ad,↓reduceIte] at h1;exact inl ⟨M6 (I1 l1),h1⟩
           . simp only[l1,↓reduceIte,ad] at h1
         . simp only[p2,↓reduceIte,ad] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[B3,q4] at h3;exact inr (ih1 h3)
     . simp only[c3,g1,ae,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[B3,q4] at h2;obtain ⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩
   . intro b1 l0;cases c3:ble (lor b.tt (i8 d)) o
     . simp only[g1,ae];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[i7];have s1:=v4 i g l (b1 b (by simp));simp only[C8 (lt_of_lt_of_le s1 (Da a.tt b.tt)),C8 s1,ad,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[B3,q4];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by rw[hr];simp
       have hble_b':c2.tt<=o:=le_trans (Lf (ws:=b::d) b2) (ble_eq.mp c3)
       have o1:v a c2 (S1 e (m1++c)) (e7 j) (S0 e (m1++c)) (c8 j) e (m1++c) (e5 j) (lor a.tt c2.tt)=AC:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (v4 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Da a.tt c2.tt) hble_b'))
        . exact h2
       simp only[g1,ae];rcases H2 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cn] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[B3,q4];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[aN] using o1⟩
 have w0:∀ f r,o=0->(F6 y v (e5 f) r (e7 r) (c8 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[F6,e5,d1]
  | cons a a1 ih=>intro r o0;unfold F6 at ih ⊢;dsimp only[e5];rw[g1,ae,b0,Ae,I4,ih (a::r) o0,Ad r,I3 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(N1 o y v (e5 f) r (e7 r) (c8 r)=AC<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[N1,e5,d1]
  | cons a a1 ih =>
   intro r g;unfold N1 at ih ⊢;dsimp only[e5];rw[g1,ae,b0,Ae,I4,ih (a::r) g,Ad r,I3 r,i7];apply or_congr_left;by_cases h4:beq a.tt o=AC
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ad,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (I1 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (F7 o y v (e5 f) r (e7 r) (c8 r)=AC->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->F7 o y v (e5 f) r (e7 r) (c8 r)=AC):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold F7;simp only[e5];constructor
   . intro h;cases c3:ble (lor a2.tt (i8 a0)) o
     . simp only[c3,g1,ae,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[Ad r,I3 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (I1 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[Ae,I4] at h2;exact inr (ih1 h2)
     . simp only[c3,i7,ad] at h
   . intro b1 l0;obtain ⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:c2 ∈ a2::a0:=by rw[hr];simp
     have c3:ble (lor a2.tt (i8 a0)) o=AB:=by
      apply C8;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (v4 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (K7 r1.tt c2.tt) (Lf (ws:=a2::a0) k0))
      . exact lt_of_lt_of_le (v4 i g (b1 r1 k0) (b1 c2 k3)) (mN (ws:=a2::a0) k0 k3)
     simp only[c3,g1,ae];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with g8 | s0
     . left;rw[Ad r,I3 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (I1 q)).2 (fun z hz=>b1 z (by simp[hz])) g8
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) g8
     . right;rw[Ae,I4];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AK]
 unfold p7;rw[i7];by_cases h0:beq o 0=AC
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ad,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[e5];rw[i7];by_cases h4:beq a.tt o=AC
    . simp only[h4,↓reduceIte];rw[g1,ae,<- r0,b0,qU,Pn];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz he=>(bb.mp u2).1 (ay.mpr ⟨z,hz,he.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ad,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma mF (p:J->aa) (r:ℕ) (h j:v3) (l o:t7) (hA:∀ a b f c e g tt,h a (p a) b (p b) f (e7 g) c e (f3 p g) tt=l a b f (e7 g) (lor (c8 c) (c8 e)) (c8 g) c e (e5 g) tt) (hO:∀ a b f c e g tt,j a (p a) b (p b) f (e7 g) c e (f3 p g) tt=o a b f (e7 g) (lor (c8 c) (c8 e)) (c8 g) c e (e5 g) tt) (ws:W J):y9 r h j (f3 p ws)=p7 r l o (e5 ws):=by
 have t:∀ a c d e f,V1 h j a (p a) c (f3 p d) e f=B9 l o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[V1,B9,f3,e5] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have b0:∀ a c d e f,Jf r h j a (p a) c (f3 p d) e f=P3 r l o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Jf,P3,f3,e5] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have b1:∀ a c d e f,Je r h j a (p a) c (f3 p d) e f=P2 r l o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Je,P2,f3,e5] at m ⊢;rw[hA,hO,q4,m (b::e) (lor f b.s1)]
 have a0:∀ a c d e f,Fj r j a (p a) c (f3 p d) e f=F5 r o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Fj,F5,f3,e5] at m ⊢;rw[hO,q4,m (b::e) (lor f b.s1)]
 have s:∀ a c d e f,Eq j a (p a) c (f3 p d) e f=F1 o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Eq,F1,f3,e5] at m ⊢;rw[hO,q4,m (b::e) (lor f b.s1)]
 have a1:∀ a c d e f,Fi r h j a (p a) c (f3 p d) e f=F4 r l o a c (e5 d) e f (lor (c8 c) (c8 e)):=by
  intro a c d;induction d with | nil=>intro _ _;rfl | cons b g m=>intro e f;dsimp only[Fi,F4,f3,e5] at m ⊢;rw[hA,hO,q4,s,m (b::e) (lor f b.s1)]
 have z:∀ d c i,Fk h j (f3 p d) c i=F6 l o (e5 d) c i (c8 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Fk,F6,f3,e5] at m ⊢;rw[I4,m,I3 c,t]
 have y:∀ d c i,Fl r h j (f3 p d) c i=N1 r l o (e5 d) c i (c8 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a q m=>intro c i;dsimp only[Fl,N1,f3,e5] at m ⊢;rw[I4,m,I3 c,b1,b0,t]
 have v:∀ d c i,Fm r h j (f3 p d) c i=F7 r l o (e5 d) c i (c8 c):=by
  intro d;induction d with | nil=>intro _ _;rfl | cons a2 b2 m=>intro c i;dsimp only[Fm,F7,f3,e5] at m ⊢;rw[I4,m,I3 c,a1,a0]
 unfold y9 p7;cases beq r 0
 . cases ws with
   | nil=>rfl
   | cons a q=>have hg:=y (a::q) [] 0;dsimp only[f3,e5] at hg ⊢;rw[Pn a,hg,v q [a] a.s1,t a [] q [] 0];rfl
 . exact z ws [] 0
lemma Jv (r m i d t pz:ℕ) (k:ℕ->ℕ->W J->aa) (s:W J):H4 r m i d t pz k s (j6 (f2 s))=p7 t (fun a b _ _ f o c g h tt=>H3 m i d pz k s a b f o c g (j6 (m9 h)) tt) (fun a b _ _ f o c g h tt=>C4 r m i d pz k s a b f o c g (j6 (m9 h)) tt) (e5 (f2 s)):=by
 let dA:=X2 i d pz k s;let z:=X8 r i d pz k s;let fA:t7:=fun a b _ _ f o c g h tt=>H3 m i d pz k s a b f o c g (j6 (m9 h)) tt;let v:t7:=fun a b _ _ f o c g h tt=>C4 r m i d pz k s a b f o c g (j6 (m9 h)) tt
 have hF:∀ a c e g j f,Ce m dA z a a.tt a.lo a.hi c (j6 e) g f=B9 fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Ce,B9,j6,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[fA,v,dA,z,H3,C4];rw[k4]
 have c2:∀ a c e g j f,Fd m t z a a.tt a.lo a.hi c (j6 e) g f=F5 t v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Fd,F5,j6,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,C4];rw[k4]
 have a0:∀ a c e g j f,En m z a a.tt a.lo a.hi c (j6 e) g f=F1 v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[En,F1,j6,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0)];dsimp only[v,z,C4];rw[k4]
 have c3:∀ a c e g j f,Fc m t dA z a a.tt a.lo a.hi c (j6 e) g f=F4 t fA v a c (e5 e) g j f:=by
  intro a c e;induction e with | nil=>intro _ _ _;rfl | cons b h q=>intro g j f;dsimp only[Fc,F4,j6,e5] at q ⊢;rw[q (b::g) (lor j b.s1) (lor f b.s0),a0];dsimp only[fA,v,dA,z,H3,C4];rw[k4]
 have c1:∀ e c p l,Fe m dA z (j6 e) c l=F6 fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a y q=>intro c p l;dsimp only[Fe,F6,j6,e5] at q ⊢;rw[q (a::c) (lor p a.s1) (lor l a.s0),hF]
 have a1:∀ e c p l,Ff m t dA z (j6 e) c l=F7 t fA v (e5 e) c p l:=by
  intro e;induction e with | nil=>intro _ _ _;rfl | cons a2 b0 q=>intro c p l;dsimp only[Ff,F7,j6,e5] at q ⊢;rw[q (a2::c) (lor p a2.s1) (lor l a2.s0),c3,c2]
 change H4 r m i d t pz k s (j6 (f2 s))=p7 t fA v (e5 (f2 s));unfold H4;cases h0:beq t 0
 . cases b1:f2 s with
   | nil=>unfold p7;simp only[h0,j6,e5]
   | cons a y =>
    dsimp only[j6];cases b2:beq a.tt t
    . rw[I0,b1]
    . unfold p7;simp only[h0,e5,b2];dsimp only[dA,z,fA,v] at a1 hF ⊢;rw[a1 y [a] a.s1 a.s0,hF a [] y [] 0 0]
 . unfold p7;simp only[h0];exact c1 (f2 s) [] 0 0
lemma K6 (m p i:ℕ) (d:aa) (g y q z:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (j l:t7) (v:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j2 q a.tt b.tt (land a.tt b.tt)=AC->j a b (lor (e7 e) (e7 f)) (e7 c) (lor (c8 e) (c8 f)) (c8 c) e f (e5 c) (land a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (c0 d e) (c0 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC) (a0:∀ a b e f c,f2 o=e.reverse++a::(f.reverse++b::c)->j2 q a.tt b.tt (lor a.tt b.tt)=AC->l a b (lor (e7 e) (e7 f)) (e7 c) (lor (c8 e) (c8 f)) (c8 c) e f (e5 c) (lor a.tt b.tt)=AC->(l9 m p i d g y q z o a b (e6 d a) (e6 d b) (lor (c0 d e) (c0 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC):p7 q j l (e5 (f2 o))=AC->(l4 m p i d g y q z o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by intro h;obtain ⟨e,a,f,b,c,r,t⟩:=(Kh q (f2 o) j l).1 h;rw[Jw];exact ⟨e,a,f,b,c,r,t.elim (fun ⟨hp,hd⟩=>⟨AB,v a b e f c r hp hd⟩) (fun ⟨hp,hd⟩=>⟨AC,a0 a b e f c r hp hd⟩)⟩
lemma K3 (o q h:ℕ) (d:aa) (g y r z:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a0:(p.map J.tt).Nodup) (i m:t7) (v:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (c0 d e) (c0 d f)) e f c AB).any (fun s=>k s.ls s.pz s.ws)=AC->j2 r a.tt b.tt (land a.tt b.tt)=AC/\i a b (lor (e7 e) (e7 f)) (e7 c) (lor (c8 e) (c8 f)) (c8 c) e f (e5 c) (land a.tt b.tt)=AC) (a1:∀ a b e f c,f2 p=e.reverse++a::(f.reverse++b::c)->(l9 o q h d g y r z p a b (e6 d a) (e6 d b) (lor (c0 d e) (c0 d f)) e f c AC).any (fun s=>k s.ls s.pz s.ws)=AC->j2 r a.tt b.tt (lor a.tt b.tt)=AC/\m a b (lor (e7 e) (e7 f)) (e7 c) (lor (c8 e) (c8 f)) (c8 c) e f (e5 c) (lor a.tt b.tt)=AC):(l4 o q h d g y r z p p [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->p7 r i m (e5 (f2 p))=AC:=by
 intro l;rw[Jw] at l;obtain ⟨e,a,f,b,c,t,io,j⟩:=l
 exact (Kh r (f2 p) i m).2 (((L7 p).map J.tt).nodup_iff.mpr a0)
  ⟨e,a,f,b,c,t,by cases io;exact inl (v a b e f c t j);exact inr (a1 a b e f c t j)⟩
lemma X5 (g:J->aa) (o:ℕ) (c f:v3) (l:W J):y9 o c f (f3 g l)=p7 o (fun a b i d _ _ h j e m=>c a (g a) b (g b) i d h j (f3 g (m9 e)) m) (fun a b i d _ _ h j e m=>f a (g a) b (g b) i d h j (f3 g (m9 e)) m) (e5 l) :=
 mF g o c f _ _ (fun _ _ _ _ _ _ _=>by simp only[k4]) (fun _ _ _ _ _ _ _=>by simp only[k4]) l
lemma X3 (l h d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (f:aa) (a b:J) (g:ℕ) (m o e:W J):(AA AB (if f then C4 l h d (shiftRight d 5) q k p a b g (c8 e) m o (j6 e) (lor a.tt b.tt) else H3 h d (shiftRight d 5) q k p a b g (c8 e) m o (j6 e) (land a.tt b.tt)) (j2 r a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)))=(l9 l h d AB c (succ c) r q p a b a.s0 b.s0 g m o e f).any (fun s=>k s.ls s.pz s.ws):=by
 have j:ble (succ c) c=AB:=C8 (by omega);have i:ble (succ (succ c)) c=AB:=C8 (by omega)
 cases f<;>(
  unfold H3 X2 C4 X8 j5 j7 l9;simp only[i7,oM,mL,g9,ak,ad,↓reduceIte];first
  | (cases j2 r a.tt b.tt (land a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c0 AB e)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.a b.nc) (land b.a a.nc))) d) d<;>cases o5 (land a.tt b.tt) p<;>simp[j,i,o4])
  | (cases j2 r a.tt b.tt (lor a.tt b.tt);(case false=>simp);cases beq (lor (lor g (c0 AB e)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h<;>cases beq (land (sub q (lor (land a.b b.nc) (land b.b a.nc))) d) d<;>cases o6 l (lor a.tt b.tt) p<;>simp[j,i,o4]))
lemma Kz (e f d c r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J):H4 e f d (shiftRight d 5) r q k o (j6 (f2 o))=AC->(l4 e f d AB c (succ c) r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;rw[Jv] at h;refine K6 e f d AB c (succ c) r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m p;simp only[k4] at p
 all_goals first
  | (have g:=X3 e f d c r q k o AB a b (lor (c8 i) (c8 j)) i j l;simp only[ad,↓reduceIte,e6,g9] at g ⊢;rw[<- g];exact g5 m p)
  | (have g:=X3 e f d c r q k o AC a b (lor (c8 i) (c8 j)) i j l;simp only[↓reduceIte,e6,g9] at g ⊢;rw[<- g];exact g5 m p)
lemma Ki (e f d c q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (t:(j.map J.tt).Nodup):(l4 e f d AB c (succ c) q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->H4 e f d (shiftRight d 5) q p k j (j6 (f2 j))=AC:=by
 intro m;rw[Jv];refine K3 e f d AB c (succ c) q p k j t _ _ ?_ ?_ m;all_goals intro a b h i l _ o
 all_goals first
  | (have g:=X3 e f d c q p k j AB a b (lor (c8 h) (c8 i)) h i l;simp only[ad,↓reduceIte,e6,g9] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g9] using v⟩)
  | (have g:=X3 e f d c q p k j AC a b (lor (c8 h) (c8 i)) h i l;simp only[↓reduceIte,e6,g9] at g o;rw[<- g] at o;obtain ⟨r,v⟩:=f5 o;exact ⟨r,by simpa only[k4,g9] using v⟩)
lemma X7 (i a0 d e p ls r:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (b0:p<=e) (f:aa) (a b:J) (y:ℕ) (t z g:W J):(AA AB (let q:=sub r (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))
    AA AB
     (Z9 i a0 d (shiftRight d 5) e p r k ws f a b y (c8 g) t z (e5 g)
      (if f then lor a.tt b.tt else land a.tt b.tt) q
      (if f then lor a.lo b.lo else land a.lo b.lo) (if f then lor a.hi b.hi else land a.hi b.hi))
     (beq (land q d) d))
   (j2 ls a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt))) =
  (l9 i a0 d AB e p ls r ws a b a.s0 b.s0 y t z g f).any (fun s=>k s.ls s.pz s.ws):=by
 have o:ble (sub p 1) e=AC:=M4 (by omega);have m:ble p e=AC:=ble_eq.mpr b0;have h:∀ c:aa,(if c=AC then AB else AB)=AB:=fun c=>by cases c<;>rfl
 have h1:∀ c v:aa,(if c=AC then v else AB)=(c&&v):=fun c v=>by cases c<;>rfl
 have h2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((l&&j)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a2:∀ l j v:aa,(if l=AC then if j=AC then v else AB else AB)=((j&&l)&&v):=fun l j v=>by cases l<;>cases j<;>rfl
 have a1:∀ x1 x2 x3 x4:aa,(x1||(x2||(x3||x4)))=(((x1||x2)||x3)||x4):=fun x1 x2 x3 x4=>by cases x1<;>cases x2<;>cases x3<;>cases x4<;>rfl
 unfold Z9 j5 j7 l9
 simp only[i7,R5,t8,k4,g9,o,m,
  ak,aj,ai,al,an,ao]
 cases f<;>(
  simp only[ad,↓reduceIte];first
  | (cases j2 ls a.tt b.tt (land a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.a b.nc) (land b.a a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o5 (land a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  | (cases j2 ls a.tt b.tt (lor a.tt b.tt);(case false=>simp);simp only[↓reduceIte,ah,ad];cases beq (land (sub r (lor (land a.b b.nc) (land b.b a.nc))) d) d;(case false=>simp);simp only[↓reduceIte,ah,ad];cases o6 i (lor a.tt b.tt) ws;(case false=>simp only[ai,ad,↓reduceIte,h,bl,any_nil]))
  simp only[↓reduceIte,ah,ad,ap,o3,o4];rw[a1];exact congrArg₂ (·||·) (congrArg₂ (·||·) (congrArg₂ (·||·) (h1 _ _) (a2 _ _ _)) (a2 _ _ _)) (h2 _ _ _))
lemma mU (e f d c p r q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (t:p<=c):Q7 e f d (shiftRight d 5) c p r q k o (e5 (f2 o))=AC->(l4 e f d AB c p r q o o [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 intro h;unfold Q7 at h;refine K6 e f d AB c p r q k o _ _ ?_ ?_ h;all_goals intro a b i j l _ m v
 all_goals first
  | (have g:=X7 e f d c p r q k o t AB a b (lor (c8 i) (c8 j)) i j l;simp only[ad,↓reduceIte,e6,g9] at g ⊢;rw[<- g];exact g5 m v)
  | (have g:=X7 e f d c p r q k o t AC a b (lor (c8 i) (c8 j)) i j l;simp only[↓reduceIte,e6,g9] at g ⊢;rw[<- g];exact g5 m v)
lemma lD (e f d c o r q:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (y:(j.map J.tt).Nodup) (t:o<=c):(l4 e f d AB c o r q j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->Q7 e f d (shiftRight d 5) c o r q k j (e5 (f2 j))=AC:=by
 intro m;unfold Q7;refine K3 e f d AB c o r q k j y _ _ ?_ ?_ m;all_goals intro a b h i l _ p
 all_goals first
  | (have g:=X7 e f d c o r q k j t AB a b (lor (c8 h) (c8 i)) h i l;simp only[ad,↓reduceIte,e6,g9] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g9] using z⟩)
  | (have g:=X7 e f d c o r q k j t AC a b (lor (c8 h) (c8 i)) h i l;simp only[↓reduceIte,e6,g9] at g p;rw[<- g] at p;obtain ⟨v,z⟩:=f5 p;exact ⟨v,by simpa only[g9] using z⟩)
lemma Do (l o g i d y ls pz:ℕ) (c:aa) (f:ℕ->ℕ->W J->aa) (z:W J) (a0:y<=d) (a2:c=ble (succ y) d):∀ m e,u9 l o g i ls pz c f z m e=AC->(x8 l o g d y ls pz z m e (c8 e)).any (fun s=>f s.ls s.pz s.ws)=AC:=by
 have q:ble y d=AC:=ble_eq.mpr a0;intro m;induction m with
 | nil=>intro _ h;cases h
 | cons a r ih =>
  intro e h;change AA (motive:=fun _=>aa) (u9 l o g i ls pz c f z r (a::e)) AC _=AC at h;rw[g1,ae] at h;simp only[x8,ap,ae];rcases h with j | h2
  . left;unfold M3;simp only[El,Ml,g9] at j;obtain ⟨_,j⟩:=f5 j;obtain ⟨hp,j⟩:=f5 j;obtain ⟨hg,j⟩:=f5 j;obtain ⟨hf,j⟩:=f5 j;rw[g1,ae] at j;simp only[hp,hg,hf,ah,ad,↓reduceIte,ap,o3,List.any_cons,any_nil,bl,q,aj,<- a2,g9,ae];rcases j with hd | p
    . obtain ⟨hb,hd⟩:=f5 hd;exact inl (af.mpr ⟨hb,hd⟩)
    . obtain ⟨ha,p⟩:=f5 p;obtain ⟨t,p⟩:=f5 p;obtain ⟨a1,p⟩:=f5 p;exact inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨ha,t⟩,a1⟩,p⟩)
  . right;have v:c8 (a::e)=lor (c8 e) a.s0:=bh _ _;rw[<- v];exact ih (a::e) h2
lemma G8 (h d c l:ℕ) (k:ℕ->ℕ->W J->aa) (m:W J) (a b:J) (g e:ℕ) (i j:W J) (f:e9) (o:ℕ):K9 h d c l k m a b g e i j f o=p9 h d c l AB k m a AB b AB g e i j f o:=by
 unfold K9 p9;dsimp only;cases beq (land (sub l (lor (land a.a b.nc) (land b.a a.nc))) d) d <;>
 cases beq (lor (lor g e) (xor (land a.lo b.lo) (land a.hi b.hi))) h<;>simp[i7]
lemma G9 (g i d c m:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a b:J) (h e:ℕ) (j l:W J) (f:e9) (p:ℕ):L4 g i d c m k o a b h e j l f p=q1 g i d c m AB k o a AB b AB h e j l f p:=by
 unfold L4 q1;dsimp only;cases beq (land (sub m (lor (land a.b b.nc) (land b.b a.nc))) d) d <;>
 cases beq (lor (lor h e) (xor (lor a.lo b.lo) (lor a.hi b.hi))) i<;>simp[i7]
lemma L9 (j d c q:ℕ) (k:ℕ->ℕ->W J->aa) (o:W J) (a:J) (m:aa) (b:J) (l:aa) (h e:ℕ) (g i:W J) (f:e9) (p:ℕ):R6 j d c q k o a m b l h e g i f p=p9 j d c q AB k o a m b l h e g i f p:=by
 unfold R6;cases m<;>cases l
 . exact G8 ..
 . simp[X6,p9,i7]
 . simp[X6,p9,i7]
 . rfl
lemma M2 (g l d c r:ℕ) (k:ℕ->ℕ->W J->aa) (p:W J) (a:J) (o:aa) (b:J) (m:aa) (i e:ℕ) (h j:W J) (f:e9) (q:ℕ):R9 g l d c r k p a o b m i e h j f q=q1 g l d c r AB k p a o b m i e h j f q:=by
 unfold R9;cases o<;>cases m
 . exact G9 ..
 . simp[X9,q1,i7]
 . simp[X9,q1,i7]
 . rfl
lemma Cs {l d c o:ℕ} {m:aa} {k:ℕ->ℕ->W J->aa} {p:W J} {a:J} {s:aa} {b:J} {r:aa} {i e:ℕ} {g j:W J} {f:e9} {q:ℕ}:p9 l d c o m k p a AB b AB i e g j f q=AC->p9 l d c o m k p a s b r i e g j f q=AC:=by
 unfold p9;dsimp only;cases beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) d) d
 . intro h;cases h
 . cases s<;>cases r<;>cases m<;>simp[i7]<;>tauto
lemma Cu {g m d c p:ℕ} {o:aa} {k:ℕ->ℕ->W J->aa} {q:W J} {a:J} {t:aa} {b:J} {s:aa} {j e:ℕ} {i l:W J} {f:e9} {r:ℕ}:q1 g m d c p o k q a AB b AB j e i l f r=AC->q1 g m d c p o k q a t b s j e i l f r=AC:=by
 unfold q1;dsimp only;cases beq (land (sub p (lor (land a.b b.nc) (land b.b a.nc))) d) d
 . intro h;cases h
 . cases t<;>cases s<;>cases o<;>simp[i7]<;>tauto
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
abbrev H8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->aa) (ws:W J) (isOr:aa) (a b:J) (pre mid post:W J):aa :=
 A4 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AB
   (A4 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    A4 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    A4 (xor zlo zhi) fun zs1 =>
    A4 (lor (lor (lor (e7 pre) (e7 mid)) (e7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->aa):aa :=
      AA AB (A4 (land zlo zs1) fun zs0=>A4 (xor zs1 zs0) fun za0=>AA (j5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>B1 pre mid (e5 post) fun r=>k nw r) (j7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>B1 pre mid (e5 post) fun r=>k nw r) isOr) (AA (o5 tt ws) (o6 cell tt ws) isOr)
     AA (AA (AA (A4 (sub (sub pz0 a.c) b.c) fun pzab=>AA AB (mkC fun nw r=>let c:=AA (nw::b::a::r) (nw::a::b::r) pre.isEmpty;AA (next tt pzab c) (AA AB (next tt pzab c) (l5 m60 c)) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AC (AA AB (A4 (sub pz0 b.c) fun pzb=>AA AB (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AC (AA AB (A4 (sub pz0 a.c) fun pza=>AA AB (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AC (AA AB (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma Ke (f a b:J) (d e c:W J):c0 AB (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)=lor (c8 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 have g:AV (AA (f::b::a::m3 d e c) (f::a::b::m3 d e c) d.isEmpty)
   (f::a::b::f4 d e c):=by
  cases d.isEmpty
  . exact (List.Perm.cons f (List.Perm.swap a b _)).trans (List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (C3 d e c))))
  . exact List.Perm.cons f (List.Perm.cons a (List.Perm.cons b (C3 d e c)))
 rw[M1 AB g];exact lJ f a b d e c
lemma E1 (f a:J) (d e c:W J):c0 AB (f::a::m3 d e c)=lor (lor (lor (lor (c8 d) (c8 e)) (c8 c)) f.s0) a.s0:=by rw[M1 AB (List.Perm.cons f (List.Perm.cons a (C3 d e c)))];exact lP f a d e c
lemma W5 {g t c:ℕ} {d:aa} {f y p o:ℕ} {k:ℕ->ℕ->W J->aa} {j:W J} {a b:J} {z:ℕ} {q r l:W J} {e:aa} (h:(l9 g t c d f y p o j a b (e6 d a) (e6 d b) z q r l e).any (fun s=>k s.ls s.pz s.ws)=AC):j2 p a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\beq (land (sub o (if e then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) c) c=AC/\(if e then o6 g (lor a.tt b.tt) j else o5 (land a.tt b.tt) j)=AC:=by
 unfold l9 at h;cases e
 . simp only[ad,↓reduceIte] at h ⊢;cases i:j2 p a.tt b.tt (land a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.a b.nc) (land b.a a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o5 (land a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
 . simp only[↓reduceIte] at h ⊢;cases i:j2 p a.tt b.tt (lor a.tt b.tt);(case false=>rw[i] at h;simp at h)
   cases m:beq (land (sub o (lor (land a.b b.nc) (land b.b a.nc))) c) c;(case false=>rw[i,m] at h;simp at h)
   cases v:o6 g (lor a.tt b.tt) j;(case false=>rw[i,m,v] at h;simp at h)
   exact ⟨rfl,rfl,rfl⟩
lemma V9 (a2 c3 a0 c sz ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J) (hsz:succ sz < c) (e:aa) (a b:J) (b0 b1 a1:W J):(j2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC/\H8 a2 c3 a0 c sz pz k ws e a b b0 b1 a1=AC)<->(l9 a2 c3 a0 AC c sz ls pz ws a b a.s1 b.s1 (lor (e7 b0) (e7 b1)) b0 b1 a1 e).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have v:ble (sub sz 1) c=AC:=M4 (by omega);have t:ble sz c=AC:=ble_eq.mpr (by omega);have r:ble (succ sz) c=AC:=ble_eq.mpr (by omega);have z:beq sz c=AB:=A8 (by omega);have y:beq (succ sz) c=AB:=A8 (by omega);constructor
 . rintro ⟨d,h⟩
   cases e<;>(
    simp only[H8,ad,↓reduceIte] at d h;rw[j4] at h;obtain ⟨q,h⟩:=f5 h;rw[j4,j4,j4,j4,g1,g1,g1,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,d,q,ah,v,t,r,z,y,ai,aj,al,an,ao,k5];rcases h with h1 | m | l | g
    . obtain ⟨f,h1⟩:=f5 h1;obtain ⟨j,h1⟩:=f5 h1;simp only[k5] at f;rw[j4,j4] at h1
      (first | unfold j5 at h1 | unfold j7 at h1);simp only[t8,k4] at h1
      simp only[j,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inl (inl (af.mpr ⟨f,h1⟩)))
    . obtain ⟨f,m⟩:=f5 m;simp only[k5] at f;rw[j4] at m;obtain ⟨p,m⟩:=f5 m;obtain ⟨j,m⟩:=f5 m;rw[j4,j4] at m;(first | unfold j5 at m | unfold j7 at m);simp only[t8,k4] at m;simp only[j,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨p,f⟩,m⟩)))
    . obtain ⟨f,l⟩:=f5 l;simp only[k5] at f;rw[j4] at l;obtain ⟨o,l⟩:=f5 l;obtain ⟨j,l⟩:=f5 l;rw[j4,j4] at l;(first | unfold j5 at l | unfold j7 at l);simp only[t8,k4] at l;simp only[j,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨o,f⟩,l⟩))
    . rw[j4] at g;obtain ⟨i,g⟩:=f5 g;obtain ⟨j,g⟩:=f5 g;rw[j4,j4] at g
      (first | unfold j5 at g | unfold j7 at g);simp only[t8,k4] at g
      simp only[j,ah,ad,↓reduceIte,ap,o3,o4,ae];right;rw[ag];refine ⟨i,?_⟩;cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at g ⊢
      . exact g
      . obtain ⟨b2,g⟩:=f5 g;exact af.mpr ⟨b2,g⟩)
 . intro h;obtain ⟨d,q,j⟩:=W5 (by simpa only[e6] using h)
   cases e<;>(
    simp only[ad,↓reduceIte] at d q j;unfold l9 at h;simp only[ad,↓reduceIte,d,q,j,v,t,r,z,y,ah,ai,aj,al,an,ao,k5,ap,o3,o4,ae] at h;refine ⟨d,?_⟩;simp only[H8,ad,↓reduceIte];rw[j4];apply g5 q;rw[j4,j4,j4,j4,g1,g1,g1,ae,ae,ae];rcases h with ((h1 | m) | l) | g
    . left;obtain ⟨f,hn⟩:=af.mp h1;simp only[<- k5] at f;apply g5 f;apply g5 j;rw[j4,j4];(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn
    . right;left;obtain ⟨c2,hn⟩:=af.mp m;obtain ⟨p,f⟩:=af.mp c2;simp only[<- k5] at f;apply g5 f;rw[j4];apply g5 p;apply g5 j;rw[j4,j4];(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn
    . right;right;left;obtain ⟨c2,hn⟩:=af.mp l;obtain ⟨o,f⟩:=af.mp c2;simp only[<- k5] at f;apply g5 f;rw[j4];apply g5 o;apply g5 j;rw[j4,j4];(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn
    . right;right;right;obtain ⟨i,c1⟩:=af.mp g;rw[j4];apply g5 i;apply g5 j;rw[j4,j4];(first | unfold j5 | unfold j7);simp only[t8,k4]
      cases hc:beq (succ (succ sz)) c<;>simp only[hc,ad,↓reduceIte] at c1 ⊢
      . exact c1
      . obtain ⟨b2,hn⟩:=af.mp c1;exact g5 b2 hn)
lemma pA (p j c d sz ls pz:ℕ) (a1 i:ℕ->ℕ->W J->aa) (m:W J) (m0:succ sz=d):N0 p j c (shiftRight c 5) (c8 m) (e0 m) ls pz a1 i m (f3 (fun _=>AB) (f2 m))=AC->(l4 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC\/u9 p j c (c8 m) ls pz AC a1 m m []=AC:=by
 have e4:ble (sub sz 1) d=AC:=M4 (by omega);have e3:ble sz d=AC:=ble_eq.mpr (by omega);have e2:ble (succ sz) d=AC:=ble_eq.mpr (by omega);have k1:beq sz d=AB:=A8 (by omega);have k0:beq (succ sz) d=AC:=beq_eq.mpr m0;have h0:beq (succ (succ sz)) d=AB:=A8 (by omega);let ck (w:J):=beq (land (sub pz w.c) c) c
 have b1:∀ (o:J->aa) (l:aa) a b f g e,
   f2 m=f.reverse++a::(g.reverse++b::e) ->
   j2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AC ->
   (if l then q1 p j c (shiftRight c 5) pz (beq (c8 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (lor a.tt b.tt)
    else p9 j c (shiftRight c 5) pz (beq (c8 m) j) i m a (ck a) b (ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 o e) (land a.tt b.tt))=AC ->
   (l9 p j c AC d sz ls pz m a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e l).any (fun s=>i s.ls s.pz s.ws)=AC:=by
  intro o l a b f g e a2 c3 h
  have d3:∀ kw:J,K4 j (f0 c l a b).s0 (f0 c l a b).s1 (f0 c l a b).a0 kw f g (f3 o e)=l5 j (f0 c l a b::kw::m3 f g e):=fun kw=>by
   rw[Kd,o9,<- W1]
  have d1:c0 AB (AA (f0 c l a b::b::a::m3 f g e) (f0 c l a b::a::b::m3 f g e) f.isEmpty)=lor (c8 (f2 m)) (f0 c l a b).s0:=by
   rw[Ke,<- a2]
  cases l<;>(
   simp only[p9,q1,ad,↓reduceIte] at c3 h;simp only[f0,ad,↓reduceIte] at d3 d1;obtain ⟨m1,h⟩:=f5 h;rw[g1,g1,g1,ae,ae,ae] at h;unfold l9;simp only[ad,↓reduceIte,c3,m1,ah,e4,e3,e2,k1,k0,h0,ai,aj,al,an,ao,k5];rcases h with h1 | v | t | h4
   . obtain ⟨q,h1⟩:=f5 h1;(first | unfold Q8 at h1 | unfold R1 at h1);obtain ⟨hf,h1⟩:=f5 h1;simp only[k5] at q
     (first | unfold j5 at h1 | unfold j7 at h1);simp only[A7,o9] at h1
     simp only[hf,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inl (inl (af.mpr ⟨q,h1⟩)))
   . obtain ⟨_,v⟩:=f5 v;obtain ⟨q,v⟩:=f5 v;simp only[k5] at q;(first | unfold H7 at v | unfold H9 at v);obtain ⟨l1,v⟩:=f5 v;obtain ⟨b0,v⟩:=f5 v;simp only[k5] at b0;obtain ⟨c1,v⟩:=f5 v;obtain ⟨hf,v⟩:=f5 v
     (first | unfold j5 at v | unfold j7 at v);simp only[A7,o9] at v;rw[d3 a] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l1,q⟩,b0⟩,af.mpr ⟨c1,v⟩⟩)))
   . obtain ⟨_,t⟩:=f5 t;obtain ⟨q,t⟩:=f5 t;simp only[k5] at q;(first | unfold H7 at t | unfold H9 at t);obtain ⟨l0,t⟩:=f5 t;obtain ⟨b0,t⟩:=f5 t;simp only[k5] at b0;obtain ⟨c1,t⟩:=f5 t;obtain ⟨hf,t⟩:=f5 t
     (first | unfold j5 at t | unfold j7 at t);simp only[A7,o9] at t;rw[d3 b] at c1
     simp only[hf,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inl (inr (af.mpr ⟨af.mpr ⟨af.mpr ⟨l0,q⟩,b0⟩,af.mpr ⟨c1,t⟩⟩))
   . obtain ⟨k3,h4⟩:=f5 h4;have e1:c8 (f2 m)=j:=by rw[H1];exact beq_eq.mp k3
     (first | unfold Dq at h4 | unfold Du at h4);obtain ⟨d2,h4⟩:=f5 h4;obtain ⟨k2,h4⟩:=f5 h4;obtain ⟨hf,h4⟩:=f5 h4
     conv at k2=>arg 1;arg 1;rw[<- e1]
     rw[<- d1] at k2;(first | unfold j5 at h4 | unfold j7 at h4);simp only[A7,o9] at h4;simp only[hf,ah,ad,↓reduceIte,ap,o3,o4,ae];exact inr (af.mpr ⟨d2,af.mpr ⟨k2,h4⟩⟩))
 have b2:∀ (o:J->aa) (fA fO:v3),
   (∀ a b a0 y f g e tt,fA a (o a) b (o b) a0 y f g e tt=AC->p9 j c (shiftRight c 5) pz (beq (c8 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   (∀ a b a0 y f g e tt,fO a (o a) b (o b) a0 y f g e tt=AC->q1 p j c (shiftRight c 5) pz (beq (c8 m) j) i m a (ck a) b (ck b) a0 y f g e tt=AC) ->
   y9 ls fA fO (f3 o (f2 m))=AC->(l4 p j c AC d sz ls pz m m [] 0).any (fun s=>i s.ls s.pz s.ws)=AC:=fun o fA fO o1 o0 c2=>by
  rw[X5] at c2
  exact K6 p j c AC d sz ls pz i m _ _
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AB a b f g e a2 hp (by simpa only[k4,ad,↓reduceIte] using o1 a b _ _ f g _ _ hd))
   (fun a b f g e a2 hp hd=>by simpa only[e6,k5] using b1 o AC a b f g e a2 hp (by simpa only[k4,↓reduceIte] using o0 a b _ _ f g _ _ hd)) c2
 unfold N0;cases r:beq (c8 m) j
 . rw[Lh,o9,Lp];cases (f2 m).filter (fun w=>!l7 (xor j (e0 m)) w) with
   | nil =>
    rw[g1,ae];rintro (q | hu)
    . left;unfold Eh at q;rw[Z1] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r,L9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r,M2];exact id) q
    . exact inr hu
   | cons u1 l3 =>
    cases l3 with
    | nil =>
     rw[g1,ae];rintro (q | hu)
     . left;unfold Ei at q
       exact b2 (fun _=>AB) _ _
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[L9] at h;exact h) | (rw[G8] at h;exact Cs h))
        (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u1.tt<;>simp only[ha,z] at h<;>first | (rw[M2] at h;exact h) | (rw[G9] at h;exact Cu h)) q
     . exact inr hu
    | cons u2 l2 =>
     cases l2 with
     | nil =>
      intro q;left;unfold Ej at q
      exact b2 (fun _=>AB) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[L9] at h;exact h) | (rw[G8] at h;exact Cs h))
       (fun a b _ _ _ _ _ _ h=>by rw[r];cases ha:beq a.tt u1.tt<;>cases z:beq b.tt u2.tt<;>simp only[ha,z] at h<;>first | (rw[M2] at h;exact h) | (rw[G9] at h;exact Cu h)) q
     | cons _ _=>intro q;left;unfold Dk at q;exact b2 (fun _=>AB) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[G8] at h;exact Cs h) (fun _ _ _ _ _ _ _ _ h=>by rw[r];rw[G9] at h;exact Cu h) q
 . rw[g1,ae];rintro (q | hu)
   . left;rw[Z1] at q;exact b2 ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) (fun _ _ _ _ _ _ _ _=>by rw[r];exact id) q
   . exact inr hu
lemma oZ (o i d c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (ws:W J):S4 o i d (shiftRight d 5) (c8 ws) ls pz k ws (f3 (fun _=>AB) (f2 ws))=AC->(l4 o i d AC c c ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 have z:ble (sub c 1) c=AC:=M4 (le_refl _);have y:ble c c=AC:=ble_eq.mpr (le_refl _);have v:ble (succ c) c=AB:=C8 (by omega);have a1:beq c c=AC:=beq_eq.mpr rfl;have a0:beq (succ c) c=AB:=A8 (by omega);unfold S4;cases beq (c8 ws) i
 . intro a2;rw[X5] at a2;refine K6 o i d AC c c ls pz k ws _ _ ?_ ?_ a2
   all_goals (
    intro a b f g e _ q h;dsimp only[Dh,Dl] at h;simp only[k4] at h;obtain ⟨hb,h⟩:=f5 h;obtain ⟨b0,h⟩:=f5 h;obtain ⟨j,h⟩:=f5 h;obtain ⟨l,h⟩:=f5 h;obtain ⟨hf,h⟩:=f5 h;simp only[k5] at hb j;rw[g1] at j;(first | unfold j5 at h | unfold j7 at h);simp only[A7,o9] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,hf,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,ap,any_nil,o3,o4,ae,bl,e6];first
    | (have r:=W0 i (f0 d AB a b) f g (f3 (fun _=>AB) e);simp only[o9,<- E3,f0,ad,↓reduceIte] at r;rw[r] at l)
    | (have r:=W0 i (f0 d AC a b) f g (f3 (fun _=>AB) e);simp only[o9,<- E3,f0,↓reduceIte] at r;rw[r] at l)
    exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,h⟩⟩)))
 . rw[I0];unfold Ed;refine K6 o i d AC c c ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b f g e _ q h;dsimp only at h;obtain ⟨b0,h⟩:=f5 h;rw[g1,ae] at h;unfold l9;simp only[ad,↓reduceIte,q,b0,ah,z,y,v,a1,a0,ai,aj,ak,al,an,ao,e6];rcases h with p | c1
    . obtain ⟨hb,p⟩:=f5 p;simp only[k5] at hb;obtain ⟨j,p⟩:=f5 p;simp only[k5] at j;obtain ⟨l,p⟩:=f5 p;obtain ⟨hf,p⟩:=f5 p
      (first | unfold j5 at p | unfold j7 at p);simp only[t8,k4] at p
      simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o3,o4,ae,bl];first
      | (have r:=W8 i (f0 d AB a b) f g (e5 e);simp only[k4,<- E3,f0,ad,↓reduceIte] at r;rw[r] at l)
      | (have r:=W8 i (f0 d AC a b) f g (e5 e);simp only[k4,<- E3,f0,↓reduceIte] at r;rw[r] at l)
      rw[g1] at j;exact inl (inl (af.mpr ⟨af.mpr ⟨hb,j⟩,af.mpr ⟨l,p⟩⟩))
    . rw[g1,ae] at c1;rcases c1 with h2 | h3
      . obtain ⟨m,h2⟩:=f5 h2;obtain ⟨b2,h2⟩:=f5 h2;obtain ⟨hf,h2⟩:=f5 h2
        (first | unfold j5 at h2 | unfold j7 at h2);simp only[t8,k4] at h2
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o3,o4,ae,bl];first
        | (have t:=(E1 (f0 d AB a b) a f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(E1 (f0 d AC a b) a f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inl (inr (af.mpr ⟨b2,af.mpr ⟨m,h2⟩⟩))
      . obtain ⟨m,h3⟩:=f5 h3;obtain ⟨b1,h3⟩:=f5 h3;obtain ⟨hf,h3⟩:=f5 h3
        (first | unfold j5 at h3 | unfold j7 at h3);simp only[t8,k4] at h3
        simp only[hf,ah,ad,↓reduceIte,ap,any_nil,o3,o4,ae,bl];first
        | (have t:=(E1 (f0 d AB a b) b f g e).symm;simp only[f0,ad,↓reduceIte] at t;rw[t] at m)
        | (have t:=(E1 (f0 d AC a b) b f g e).symm;simp only[f0,↓reduceIte] at t;rw[t] at m)
        exact inr (af.mpr ⟨b1,af.mpr ⟨m,h3⟩⟩))
lemma pB (e g d c o q p:ℕ) (k:ℕ->ℕ->W J->aa) (j:W J) (r:succ o < c):S5 e g d (shiftRight d 5) q p (beq (succ (succ o)) c) k j (e5 (f2 j))=AC->(l4 e g d AC c o q p j j [] 0).any (fun s=>k s.ls s.pz s.ws)=AC:=by
 unfold S5
 exact K6 e g d AC c o q p k j _ _
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (V9 e g d c o q p k j r AB a b l m f).mp ⟨i,by simpa only[H8,j4,ad,↓reduceIte] using h⟩)
  (fun a b l m f _ i h=>by simpa only[e6,k5] using (V9 e g d c o q p k j r AC a b l m f).mp ⟨i,by simpa only[H8,j4,↓reduceIte] using h⟩)
lemma oN (e i r g d f:ℕ) (p:aa×h5):l8 e i r g d (succ (succ (succ f))) p.1 p.2.ls p.2.pz p.2.ws=AC->(x6 i p.2.ws||(v9 e g d (succ (succ f)) p).any (fun q=>l8 e i r g d (succ (succ f)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by
 cases z:p.1
 . unfold l8 v9;simp only[z,ad,↓reduceIte,ai,al,X4];unfold Z4;simp only[g1,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;cases s:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[s] at c;simp only[I0,g9] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn]
       have b1:h8 p.2.ws<=succ (succ (succ f)):=by
        have h1:=ble_eq.mp t;have hne:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at s;cases s
        omega
       exact mU e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b1 c
     . rw[s] at c;simp only[Z7,g9] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp s];exact Kz e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
 . unfold l8 v9;simp only[z,↓reduceIte,ah,an,X4];unfold Z8;simp only[g1,Z7,I0,Lo,Kw,g9,ae];intro h;rcases h with hg | c
   . exact inl hg
   . right;obtain ⟨t,c⟩:=f5 c;have a0:h8 p.2.ws<=succ (succ (succ (succ f))):=ble_eq.mp t;cases j:beq (h8 p.2.ws) (succ (succ (succ (succ f))))
     . rw[j] at c;simp only[↓reduceIte,ad,ap,AP,bn,ae];have c2:h8 p.2.ws≠succ (succ (succ (succ f))):=fun v=>by rw[beq_eq.mpr v] at j;cases j
       cases m:beq (h8 p.2.ws) (succ (succ (succ f)))
       . rw[m] at c;have d1:h8 p.2.ws≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at m;cases m
         cases l:beq (succ (h8 p.2.ws)) (succ (succ (succ f)))
         . rw[l] at c;rw[ae] at c;have c3:succ (h8 p.2.ws)≠succ (succ (succ f)):=fun v=>by rw[beq_eq.mpr v] at l;cases l
           have b0:succ (h8 p.2.ws) < succ (succ (succ f)):=by omega
           rcases c with hb | y
           . left;exact pB e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ p.2.ws b0 hb
           . right;exact Do e g d (c0 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] y
         . rw[l] at c;have a1:succ (h8 p.2.ws)=succ (succ (succ f)):=beq_eq.mp l;rcases pA e g d (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz _ _ p.2.ws a1 (by simpa[g9] using c) with hb | y
           . exact inl hb
           . exact inr (Do e g d (c0 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] (by simpa[g9] using y))
       . rw[m] at c;rw[ae] at c;have a2:h8 p.2.ws=succ (succ (succ f)):=beq_eq.mp m;rcases c with hb | y
         . left;rw[a2];exact oZ e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws (by simpa[g9] using hb)
         . right
           have c1:AB=ble (succ (h8 p.2.ws)) (succ (succ (succ f))):=by
            cases b2:ble (succ (h8 p.2.ws)) (succ (succ (succ f))) with
            | false=>rfl
            | true=>have:=ble_eq.mp b2;omega
           exact Do e g d (c0 AB p.2.ws) (succ (succ (succ f))) (h8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) c1 p.2.ws [] y
     . rw[j] at c;obtain ⟨o,c⟩:=f5 c;simp only[o,↓reduceIte,AP,bn];rw[beq_eq.mp j];exact Kz e g d (succ (succ (succ f))) p.2.ls p.2.pz _ p.2.ws c
lemma lB (e c f g d m:ℕ) (o:W (aa×h5)) (j:o.all (fun p=>!x6 c p.2.ws)=AC) (i:(o.flatMap (v9 e g d (succ (succ m)))).all (fun q=>!l8 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by
 rw[bo] at j i ⊢;intro p s;have y:x6 c p.2.ws=AB:=by simpa using j p s
 rw[ce];cases h:l8 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=oN e c f g d m p h;rw[y,an,bt] at l;obtain ⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (v9 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this
lemma Cw (f c e g d l:ℕ) (j:W h5) (i:j.all (fun s=>!x6 c s.ws)=AC) (h:(j.flatMap (fun s=>v9 f g d (succ (succ l)) (AC,s))).all (fun q=>!l8 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!l8 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by
 have m:=lB f c e g d l (j.map (fun s=>(AC,s)))
  (by simpa[List.all_map,Function.comp] using i)
  (by simpa[List.flatMap_map,Function.comp] using h)
 simpa[List.all_map,Function.comp] using m
def g2 (ws:W J):ℕ:=AD (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def B4 (f d e k:ℕ) (l:W J):aa:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g2 l)) d) d&&beq (c0 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else AC)
end FastEval
section Soundness
def R4 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d8 x l<=1/\(d8 x l=1->P l)
structure e8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u6 pairs w.tt
 hhi:w.hi=u5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:R4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:R4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=p3 lanes.length^^^w.c
lemma p6 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (e:e8 M d c w):R4 w.c c.length (fun l=>h6 (c.getD l (0,0)).1 w.tt=AC):=by
 refine ⟨e.hc ▸ v5 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,w7];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain ⟨m,j⟩:=Ee p n;refine ⟨m,fun g=>(C1 _ _).mpr ?_⟩;rcases j g with i | h
 . exact inl (o i)
 . exact inr (k h)
lemma n9 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by
 rw[e.hs0,e.hs1,e.hlo,e.hhi,aq,ax,v7,v6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma o2 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v7,v6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma y5 {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by
 rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,ax,aq,ax,v7,v6];split_ifs with hr
 . cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl
 . rfl
lemma nN {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply au;intro r;simp only[ar,ax,aq];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma pP {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt&&&b.tt
  let o:=a.lo&&&b.lo
  let v:=a.hi&&&b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a|||b.a
  let r:=a.b&&&b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,p3 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[E5,e.sub,f.sub]
 . rw[e.hlo,f.hlo,pL]
 . rw[e.hhi,f.hhi,pJ]
 . refine ⟨v5 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[w7];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Ee u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E5];rcases j i with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨w5 e.hb.1,fun l g=>?_⟩;rw[y6];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Z6 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[E5,uP (j i).1,vP (j i).2,cg]
lemma qE {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (e:e8 M d c a) (f:e8 M d c b):let y:=a.tt|||b.tt
  let o:=a.lo|||b.lo
  let v:=a.hi|||b.hi
  let m:=o^^^v
  let t:=o&&&m
  let z:=m^^^t
  let s:=a.a&&&b.a
  let r:=a.b|||b.b
  let q:=s|||r
  e8 M d c ⟨y,o,v,t,m,z,s,r,q,p3 c.length^^^q⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[H6,e.sub,f.sub]
 . rw[e.hlo,f.hlo,qC]
 . rw[e.hhi,f.hhi,pR]
 . refine ⟨w5 e.ha.1,fun l g=>?_⟩;rw[y6];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain ⟨p,j⟩:=Z6 u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[H6,uP (j i).1,vP (j i).2];rfl
 . refine ⟨v5 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[w7];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain ⟨p,j⟩:=Ee u1 v1;refine ⟨p,fun i=>?_⟩;dsimp only;rw[H6];rcases j i with h | h
   . rw[uP h,bh,Q3 (by rw[bi,cg])]
   . rw[vP h,Q3 (by rw[bi,cg])]
lemma pQ {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a:J} (j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC) (f:∀ p ∈ d,p.1&&&M=p.1) (e:e8 M c d a):let q:=2^c.length - 1
  let z:=q^^^a.lo
  let hi:=q^^^a.hi
  e8 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[aq,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[e.hlo,pM (fun o h=>(j o h).1)]
 . rw[e.hhi,pK (fun o h=>(j o h).2)]
 . rw[e.hs1];apply au;intro r;simp only[ax];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply au;intro r;simp only[aq,ax,aw,v7,v6];by_cases y:r < c.length
   . simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl
   . simp[y]
 . rw[e.ha0];apply au;intro r;simp only[ax];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨e.hb.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.hb.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[Q4 (f _ g),t s,Nat.xor_self]
 . refine ⟨e.ha.1,fun l m=>?_⟩;obtain ⟨v,t⟩:=e.ha.2 l m;refine ⟨v,fun s=>?_⟩
   have g:d.getD l (0,0) ∈ d:=by
    rw[cq,cr m];exact bz m
   dsimp only;rw[Q4 (f _ g),t s,Nat.xor_zero]
 . rw[e.hc,bh]
 . exact e.hnc
lemma oC {M:ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} {r:ℕ} (a2:∀ p ∈ c,p.1≠0) (i:e8 M j c a) (q:e8 M j c b) (o:r < 64^c.length) (g:∀ l < c.length,32<=d8 r l) (a0:∀ l < c.length,d8 r l<=62) (m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:J),e8 M j c w->∀ l < c.length,¬(d8 w.a l=1/\d8 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cq,cr e];exact bz e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Cv c.length r (a.c&&&b.c) o (w5 (p6 i).1) (fun l e=>by
  rw[y6];have h0:=a0 l e;have h1:=((p6 i).2 l e).1;have h2:=((p6 q).2 l e).1;have h3:=(Z6 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d8 d l<=1/\d8 d l+d8 (a.c&&&b.c) l=d8 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=n6 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=n6 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact lX c.length _ _ t.1 s.1 (fun l e=>by
   change d8 (r - d) l=d8 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d8 a.nc l=1^^^(d8 a.a l|||d8 a.b l)/\d8 b.nc l=1^^^(d8 b.a l|||d8 b.b l) /\
   d8 a.c l=d8 a.a l|||d8 a.b l/\d8 b.c l=d8 b.a l|||d8 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Dv,Ct _ _ e,w7],
   by rw[q.hnc,q.hc,Dv,Ct _ _ e,w7],
   by rw[i.hc,w7],by rw[q.hc,w7]⟩
 cases m<;>simp only[↓reduceIte,ad,i6,i4]
 . exact b0 _ _ (v5 (w5 i.ha.1) (w5 q.ha.1))
    (v5 (v5 i.ha.1 q.ha.1) (w5 i.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w7,y6,e1,e2,e3,e4] using nP (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (v5 (w5 i.hb.1) (w5 q.hb.1))
    (v5 (w5 i.ha.1) (v5 i.hb.1 q.hb.1))
    (fun l e=>by obtain ⟨e1,e2,e3,e4⟩:=v l e;simpa[w7,y6,e1,e2,e3,e4] using oA (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma lE {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {a b:J} (h:e8 M d c a) (g:e8 M d c b) (e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a
   let q:=if e then a.b|||b.b else a.b&&&b.b
   let p:=r|||q
   d8 (a.c&&&b.c) l<=d8 p l:=by
 intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ad,y6,w7]
 . exact lW o m j i
 . exact mJ o m j i
lemma pG (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma pO (M p q:ℕ) (e:M.testBit p=AC) (d:M.testBit q=AC) (a z:ℕ) (c:z ∈ g7 M a) (f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g7,be,bf] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[ax,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma M5 (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma oT (M p q a b z:ℕ) (c:z ∈ f6 M a b) (d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f6,be,bd,bf] at c
 rcases c.1 with rfl | rfl<;>revert d <;>
  simp only[aq,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma P9 {M e:ℕ} {c:W (ℕ×ℕ)} {g:W (ℕ×ℕ)} (y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {nu:ℕ} {s:W ℕ} {m:W J} (j:∀ w ∈ m,e8 M c g w) (h:j0 (f6 M) (g7 M) e nu s (m.map J.tt).toFinset):c0 AC m=2^c.length - 1:=by
 apply au;intro r;rw[n4,aw];by_cases l:r < c.length
 . simp only[l,decide_true,bt];have f:=y _ (bz l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,v,z⟩:=kT (fun w=>w.testBit c[r].1≠w.testBit c[r].2)
    q (pG M c[r].1 c[r].2) (pO M c[r].1 c[r].2 f.1 f.2.2.1) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp v);refine ⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[o2 (j w p)];simp[l,z]
 . simp only[l,decide_false];cases h1:m.any (fun w=>(e6 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,i⟩:=bt.mp h1;change w.s1.testBit r=AC at i;rw[o2 (j w p)] at i;simp[l] at i
lemma Db {M e:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB) {v:W ℕ} {m:W J} (i:∀ w ∈ m,e8 M c f w) (h:j0 (f6 M) (g7 M) e 0 v (m.map J.tt).toFinset):c0 AB m=2^c.length - 1:=by
 apply au;intro r;rw[n4,aw];by_cases j:r < c.length
 . simp only[j,decide_true,bt];have l:=z _ (bz j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,y,s⟩:=kU (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    q (M5 M c[r].1 c[r].2) h
   obtain ⟨w,p,rfl⟩:=ay.mp (az.mp y);refine ⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[n9 (i w p)];simp[j,s.1,s.2]
 . simp only[j,decide_false];cases h1:m.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,p,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n9 (i w p)] at g;simp[j] at g
lemma K8 {M d:ℕ} {c:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB) {k nu:ℕ} {v:W ℕ} {i:W J} (p:(i.map J.tt).Nodup) (l:∀ w ∈ i,e8 M c f w) (h:j0 (f6 M) (g7 M) d nu v (i.map J.tt).toFinset) (hle:v.length<=k) (hc:i.length=k+1):c0 AB i=2^c.length - 1:=by
 have e:=q0 h;rw[bv p,bx,hc] at e;have j:v.length=k:=by omega
 apply au;intro r;rw[n4,aw];by_cases m:r < c.length
 . simp only[m,decide_true,bt];have o:=hp _ (bz m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩
   obtain ⟨t,ht,z⟩:=Cz (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB)
    y (M5 M c[r].1 c[r].2) h (by rw[bv p,bx,hc,j])
   obtain ⟨w,s,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[n9 (l w s)];simp[m,z.1,z.2]
 . simp only[m,decide_false];cases h1:i.any (fun w=>(e6 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,s,g⟩:=bt.mp h1;change w.s0.testBit r=AC at g;rw[n9 (l w s)] at g;simp[m] at g
lemma Jz {M f:ℕ} {c:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ac ℕ),j0 (f6 M) (g7 M) f nu zs s->s.card=zs.length->∃ R S:ac ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=q0 a0;rw[bq y] at l;have hs':s=insert a (insert b d):=by rw[hs];ext x;simp
    by_cases m:a ∈ d\/b ∈ d
    . have hrc:d.card >= zs.length:=by
       rw[hs'] at hc;simp only[bc] at hc;rcases m with l1 | k3
       . rw[BU,AJ l1] at hc;have:=cp b d;omega
       . rw[AJ k3] at hc;have:=cp a d;omega
      have g:(insert z d).card=zs.length+1:=by rw[bq y];omega
      refine ⟨s,∅,cy _,BS _,AW _,fun r hr=>?_⟩;have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Cz (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M5 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
      . exact (M5 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)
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
        . by_cases a1:w=z;subst a1;exact (M5 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩)
          exact inl ⟨w,by simp[a1,hw],c1⟩
        . exact inr ⟨w,hw,b2⟩
      . by_cases h0:z ∈ e3
        . have v:=e e1 c3;refine ⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bR a (bR b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩
          rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩
          . exact inl ⟨w,hw,c1⟩
          . by_cases a1:w=z;subst a1;exact (oT M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩)
            exact inr ⟨w,by simp[a1,hw],b2⟩
        . exact ⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩
  . have y:z ∉ d:=fun hm=>a2 (hs ▸ br _ hm);have l:=q0 a0;rw[bq y] at l;have hs':s=insert a d:=by rw[hs];ext x;simp
    have j:a ∉ d:=fun hm=>by rw[hs',AJ hm] at hc;simp only[bc] at hc;omega
    have k1:s.card=d.card+1:=by rw[hs',bq j]
    have g:(insert z d).card=zs.length+1:=by rw[bq y];simp only[bc] at hc;omega
    have e2:z=M^^^a:=bf.mp (be.mp hz).1;refine ⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have q:=hp _ (bz hr);obtain ⟨w,hw,hd⟩:=Cz (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M5 M c[r].1 c[r].2) a0 g;rcases bd.mp hw with rfl | d1
    . right;refine ⟨a,cx _,?_⟩;rw[e2,ax,ax,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all
    . exact inl ⟨w,d1,hd⟩
lemma Kq {M:ℕ} {c:W (ℕ×ℕ)} {b2:W (ℕ×ℕ)} (ws:W J) (f:∀ w ∈ ws,e8 M c b2 w) (R S:ac ℕ) (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (z:Disjoint R S) (b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):l5 (2^c.length - 1) ws=AC:=by
 rw[H5,ag];set c2:=2^c.length - 1;set d:=c2^^^e0 ws
 have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by
  intro v w j b0
  have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by
   by_contra k;push Not at k;apply b0;apply au;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)
   rw[i6,cj,h0]
  obtain ⟨r,g⟩:=c3;rw[aq,ag] at g
  have s:∀ h:r < c.length,(e0 ws).testBit r=AB:=fun h=>by
   have ho:=g.1;simp only[d,c2,ax,aw,h,decide_true] at ho;cases hd:(e0 ws).testBit r<;>simp[hd] at ho ⊢
  cases v<;>simp only[ad,↓reduceIte] at g ⊢
  . have p:=g.2;rw[n9 (f w j)] at p;split_ifs at p with h;rw[ag,ce] at p;have m:w.s1.testBit r=AC:=by rw[o2 (f w j)];simp[h,p.1,p.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));exact (K5 ws r (s h) w j a2 o m (by rw[o2 (f a2 o)];simp[h,e,i])) ▸ y
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));have c1:=K5 ws r (s h) w j a2 o m (by rw[o2 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e
  . have q:=g.2;rw[y5 (f w j)] at q;split_ifs at q with h;rw[ag,ce] at q;have m:w.s1.testBit r=AC:=by rw[o2 (f w j)];simp[h,q.1,q.2]
    rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hR y));have c1:=K5 ws r (s h) w j a2 o m (by rw[o2 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e
    . obtain ⟨a2,o,rfl⟩:=ay.mp (az.mp (hS y));exact (K5 ws r (s h) w j a2 o m (by rw[o2 (f a2 o)];simp[h,e,i])) ▸ y
 constructor
 . rw[bo];intro w j;unfold l7;rw[ae];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact ct.mp z (l AB w j h1) (l AC w j h2))
 . rw[beq_eq];apply au;intro r;rw[mR,aw];by_cases h:r < c.length
   . simp only[h,decide_true,bt];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hR y));refine ⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact ct.mp z y (l AC w j b0));unfold B0;simp only[a0,↓reduceIte];by_cases a1:beq (land d w.s0) 0=AC
       . simp only[a1,↓reduceIte];rw[o2 (f w j)];simp[h,e,i]
       . simp only[a1,ad,↓reduceIte];rw[n9 (f w j)];simp[h,e,i]
     . obtain ⟨w,j,rfl⟩:=ay.mp (az.mp (hS y));refine ⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold B0;simp only[a1,↓reduceIte];by_cases a0:beq (land d w.a0) 0=AC
       . simp only[a0,↓reduceIte];rw[o2 (f w j)];simp[h,e,i]
       . simp only[a0,ad,↓reduceIte];rw[y5 (f w j)];simp[h,e,i]
   . simp only[h,decide_false];cases ha:ws.any (fun w=>(B0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,j,t⟩:=bt.mp ha;unfold B0 at t;split_ifs at t
       . rw[o2 (f w j)] at t;simp[h] at t
       . rw[y5 (f w j)] at t;simp[h] at t
       . rw[n9 (f w j)] at t;simp[h] at t
lemma Cx {M c:ℕ} {e:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB) {k nu:ℕ} {q:W ℕ} {i:W J} (m:(i.map J.tt).Nodup) (j:∀ w ∈ i,e8 M e l w) (h:j0 (f6 M) (g7 M) c nu q (i.map J.tt).toFinset) (hle:q.length<=k) (hc:i.length=k):l5 (2^e.length - 1) i=AC:=by
 have f:=q0 h;rw[bv m,bx,hc] at f;by_cases y:q.length+1=k
 . have p:=K8 hp m j h (Nat.le_refl _) (by omega);refine Kq i j (i.map J.tt).toFinset ∅ (cy _) (BS _) (AW _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n4,aw] at g;simp only[hr,decide_true,bt] at g;obtain ⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[n9 (j w z)] at d;simp only[hr,↓reduceDIte,ag,ce] at d;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,z,rfl⟩),d.1,d.2⟩
 . have s:q.length=k:=by omega
   obtain ⟨R,S,hR,hS,o,t⟩ :=
    Jz hp q nu (i.map J.tt).toFinset h (by rw[bv m,bx,hc,s])
   exact Kq i j R S hR hS o t
lemma Kc {M d:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB) {k nu:ℕ} {q:W ℕ} {j:W J} (m:(j.map J.tt).Nodup) (p:∀ w ∈ j,e8 M c l w) (h:j0 (f6 M) (g7 M) d nu q (j.map J.tt).toFinset) (hle:q.length<=k) (z:j.length=k):∃ R S:ac ℕ,R ⊆ (j.map J.tt).toFinset/\S ⊆ (j.map J.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by
 have f:=q0 h;rw[bv m,bx,z] at f;by_cases s:q.length+1=k
 . have o:=K8 y m p h (Nat.le_refl _) (by omega);refine ⟨(j.map J.tt).toFinset,∅,cy _,BS _,AW _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n4,aw] at g;simp only[t,decide_true,bt] at g;obtain ⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[n9 (p w v)] at e;simp only[t,↓reduceDIte,ag,ce] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,v,rfl⟩),e.1,e.2⟩
 . exact Jz y q nu _ h (by rw[bv m,bx,z];omega)
lemma mS {M e:ℕ} {c:W (ℕ×ℕ)} {l:W (ℕ×ℕ)} (hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {j:J} {r:W J} (b0:((j::r).map J.tt).Nodup) (s:∀ w ∈ j::r,e8 M c l w) (h:j0 (f6 M) (g7 M) e nu zs ((j::r).map J.tt).toFinset) (c2:zs.length<=k) (hc:(j::r).length=k):(beq (lor (c0 AC r) j.s0) (2^c.length - 1)||beq (lor (c0 AC r) j.a0) (2^c.length - 1))=AC:=by
 obtain ⟨R,S,hR,hS,v,a1⟩:=Kc hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,e8 M c l w:=fun w t=>s w (by simp[t])
 have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (c0 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by
  intro y b2 c1;apply au;intro i;rw[i4,ar,aw];by_cases q:i < c.length
  . simp only[q,decide_true,ae];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hR z));rcases aF.mp t with rfl | m
      . cases y;exact absurd z (c1 rfl);right;simp only[↓reduceIte];rw[n9 d];simp[q,p,o]
      . left;rw[n4,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[o2 (f w m)];simp[q,p,o]⟩
    . obtain ⟨w,t,rfl⟩:=ay.mp (az.mp (hS z));rcases aF.mp t with rfl | m
      . cases y;right;simp only[↓reduceIte,ad];rw[y5 d];simp[q,p,o];exact absurd z (b2 rfl)
      . left;rw[n4,bt];exact ⟨w,m,by change w.s1.testBit i=AC;rw[o2 (f w m)];simp[q,p,o]⟩
  . simp only[q,decide_false];have a2:(c0 AC r).testBit i=AB:=by rw[n4,BG];intro w t;change ¬ w.s1.testBit i=AC;rw[o2 (f w t)];simp[q]
    rw[a2,an];cases y<;>simp only[↓reduceIte,ad]
    . rw[y5 d];simp[q]
    . rw[n9 d];simp[q]
 rw[ae,beq_eq,beq_eq];by_cases a0:j.tt ∈ R
 . exact inl (g AC (fun _=>ct.mp v a0) (by simp))
 . exact inr (g AB (by simp) (fun _=>a0))
lemma mT {M g:ℕ} {e:W (ℕ×ℕ)} {t:W (ℕ×ℕ)} (hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB) {k nu:ℕ} {zs:W ℕ} {q s:J} {r:W J} (c1:((q::s::r).map J.tt).Nodup) (y:∀ w ∈ q::s::r,e8 M e t w) (h:j0 (f6 M) (g7 M) g nu zs ((q::s::r).map J.tt).toFinset) (d1:zs.length<=k) (hc:(q::s::r).length=k):B5 (2^e.length - 1) (c0 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by
 obtain ⟨R,S,hR,hS,j,a2⟩:=Kc hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,e8 M e t w:=fun w hw=>y w (by simp[hw])
 have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R) ->
   lor (lor (c0 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by
  intro b1 b2 c2 c3 d2 d3;apply au;intro i;rw[i4,i4,ar,ar,aw];by_cases p:i < e.length
  . simp only[p,decide_true,ae];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases aF.mp hw with rfl | a1
      . cases b1;exact absurd hu (c3 rfl);left;right;simp only[↓reduceIte];rw[n9 c];simp[p,o,m]
      . rcases aF.mp a1 with rfl | v
        . cases b2;exact absurd hu (d3 rfl);right;simp only[↓reduceIte];rw[n9 d];simp[p,o,m]
        . left;left;rw[n4,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[o2 (l w v)];simp[p,o,m]⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases aF.mp hw with rfl | a1
      . cases b1;left;right;simp only[↓reduceIte,ad];rw[y5 c];simp[p,o,m];exact absurd hu (c2 rfl)
      . rcases aF.mp a1 with rfl | v
        . cases b2;right;simp only[↓reduceIte,ad];rw[y5 d];simp[p,o,m];exact absurd hu (d2 rfl)
        . left;left;rw[n4,bt];exact ⟨w,v,by change w.s1.testBit i=AC;rw[o2 (l w v)];simp[p,o,m]⟩
  . simp only[p,decide_false];have b0:(c0 AC r).testBit i=AB:=by rw[n4,BG];intro w hw;change ¬ w.s1.testBit i=AC;rw[o2 (l w hw)];simp[p]
    rw[b0,an];cases b1<;>cases b2<;>simp only[↓reduceIte,ad]
    . rw[y5 c,y5 d];simp[p]
    . rw[y5 c,n9 d];simp[p]
    . rw[n9 c,y5 d];simp[p]
    . rw[n9 c,n9 d];simp[p]
 unfold B5;simp only[g1,ae,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R
 . left;exact f AC AC (fun _=>ct.mp j z) (by simp) (fun _=>ct.mp j a0) (by simp)
 . right;left;exact f AC AB (fun _=>ct.mp j z) (by simp) (by simp) (fun _=>a0)
 . right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>ct.mp j a0) (by simp)
 . right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)
lemma Dc {M c:ℕ} {nb:aa} {t:W ℕ} {m:W J} (i:(m.map J.tt).Nodup) (h:j0 (f6 M) (g7 M) c nb.toNat t (m.map J.tt).toFinset) (b1:t.length<=1):x7 nb c (M^^^c) m=AC:=by
 cases t with
 | nil=>obtain ⟨a,rfl,ha⟩:=W7 i h;simp[x7,ha]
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
     . rcases r.1 with s | s<;>simp[x7,g1,l,j,<- s]
     . rcases r.1 with s | s
       . simp only[x7,g1,ae,beq_eq,i6];left;rw[l,j,bj,<- s]
       . simp only[x7,g1,ae,beq_eq,i4];right;rw[l,j,bh,<- s]
  . cases nb with
    | false=>simp at k
    | true =>
     change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ br _ hm)
     have q:d=∅:=by
      have hc:=congrArg Finset.card e;rw[bq o,bL] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst q;have p:z=c:=AY (by simpa using e);subst p;have hs':(m.map J.tt).toFinset={a}:=by simpa using v
     obtain ⟨x,rfl,hx⟩:=W7 i hs';simp only[g7,be,bf] at r
     have b2:a=M^^^z:=by
      have:=congrArg (M^^^·) r.1;simpa[<- BZ] using this.symm
     simp[x7,g1,hx,b2]
lemma Kx {M e:ℕ} {nb:aa} {zs:W ℕ} {ws:W J} (u3:(ws.map J.tt).Nodup) (k3:∀ w ∈ ws,w.tt&&&M=w.tt) (p1:e≠0) (p0:e≠M) (h:j0 (f6 M) (g7 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2):D0 nb M e (M^^^e) ws=AC:=by
 have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by
  constructor<;>(apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[aq,ar,ax,cj] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)
 have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ac ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by
  have hu:u=p\/u=q:=by simpa using (he ▸ (by simp:u ∈ ({u,v}:ac ℕ)):u ∈ ({p,q}:ac ℕ))
  have hv:v=p\/v=q:=by simpa using (he ▸ (by simp:v ∈ ({u,v}:ac ℕ)):v ∈ ({p,q}:ac ℕ))
  rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
 have m:∀ {p q z:ℕ},z ∈ f6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by
  simpa[f6] using (be.mp hz).1
 by_cases h1:zs.length<=1
 . have l1:=Dc u3 h h1;cases ws with
   | nil=>simp[x7] at l1
   | cons a t=>cases t with
    | nil=>simpa[D0,x7] using l1
    | cons b t2=>cases t2 with
     | nil=>simp only[x7,D0,g1,ae,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))
     | cons _ _=>simp[x7] at l1
 . have l3:zs.length=2:=by omega
   have b2:=q0 h;rw[bv u3,bx,l3] at b2
   match zs,l3 with
   | [z1,z2],_ =>
    have z0:∃ a1 o s1 g8,a1.toNat+o.toNat<=nb.toNat /\
      u0 (f6 M) (g7 M) a1 (ws.map J.tt).toFinset z1 s1 /\
      u0 (f6 M) (g7 M) o s1 z2 g8/\g8={e}:=by
     rcases h with ⟨s1,⟨d1,⟨g8,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨za,d1,⟨g8,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩
     . exact ⟨AB,AB,s1,g8,by simp,d1,d2,b1⟩
     . exact ⟨AB,AC,s1,g8,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AB,s1,g8,by simp;omega,d1,d2,b1⟩
     . exact ⟨AC,AC,s1,g8,by cases nb<;>simp at za y2,d1,d2,b1⟩
    obtain ⟨a1,o,s1,g8,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ br _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bq x3,bL] at hc;omega);subst y1;have hz2g:z2=e:=AY (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by simpa using d1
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
       simp only[D0,g1,ae,beq_eq,i6,i4];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h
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
        simp only[D0,g1,ae,beq_eq,i6,i4,x9];rcases e3 with he | he<;>simp[he.symm.trans m1]
     | true =>
      cases nb with
      | false=>simp at c1
      | true=>cases o with
       | true=>simp at c1
       | false =>
        rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bs _ (by simp));have f:z1=M^^^a:=bf.mp (be.mp c2).1;obtain ⟨w,hw,c3⟩:=a2 j hs1' l;simp only[D0,g1,ae,beq_eq,i6,i4,x9];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[D0,g1,ae,beq_eq,i6,i4];rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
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
def i5 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>d8 w.c l).sum
lemma lM {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {h:W J} (o:(h.map J.tt).Nodup) (j:∀ w ∈ h,e8 M d c w) {l:ℕ} (y:l < c.length):i5 h l<=((h.map J.tt).toFinset.filter (fun t=>h6 (c.getD l (0,0)).1 t=AC)).card:=by
 induction h with
 | nil=>simp[i5]
 | cons w e r =>
  have hnd':=bb.mp o;have f:=j w (by simp);have g:∀ x ∈ e,e8 M d c x:=fun x s=>j x (cc _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(p6 f).2 l y;simp only[i5,bu,cu,BV,AX]
  have m:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>h6 (c.getD l (0,0)).1 t=AC) :=
   fun v=>hnd'.1 (az.mp (be.mp v).1)
  by_cases p:h6 (c.getD l (0,0)).1 w.tt=AC
  . simp only[p,↓reduceIte,bq m];unfold i5 at i;omega
  . have q:d8 w.c l=0:=by
     by_contra hne;exact p (k (by omega))
    simp only[p,q,Nat.zero_add];exact i
def p8 (f:ℕ->ac ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  d8 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ac ℕ,
   un+nu<=1 /\
   n7 (f6 e) (g7 e) u un (f e) av /\
   (∀ w ∈ ws,j3 e av (w.tt&&&e)) /\
   d8 pz l+lb_l+i5 ws l=32+u+k
lemma mA {c:ℕ->ac ℕ} {d:W (ℕ×ℕ)} {k f e o:ℕ} {m:W J} (h:p8 c d k e o m) (hle:f<=e):p8 c d k f o m:=by refine ⟨h.1,fun l q=>?_⟩;obtain ⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact ⟨j,u,un,r,by omega,p,i,g⟩
lemma L1 {M d:ℕ} {avM_fn:ℕ->ac ℕ} {j:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) {k nu pz:ℕ} {zs:W ℕ} {v:W J} (b2:(v.map J.tt).Nodup) (a1:∀ w ∈ v,e8 M j c w) (i:p8 avM_fn c k nu pz v) (b0:j0 (f6 M) (g7 M) d nu zs (v.map J.tt).toFinset) (hle:zs.length<=k):pz&&&g6 c.length=g6 c.length:=by
 rw[w6 c.length pz i.1];intro l hl
 have y:c.getD l (0,0) ∈ c:=by
  rw[cq,cr hl];exact bz hl
 obtain ⟨e,q,o,c2,b1⟩:=s _ y;obtain ⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl
 have h:∀ t ∈ (v.map J.tt).toFinset,j3 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact g w hw
 obtain ⟨m,c1,z⟩:=Kb e q o zs nu (v.map J.tt).toFinset av b0 h;have f:=Lc r z
 have a0:(c.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact b1 (Y6 f (by omega) a2)
 have hfc:=lM b2 a1 hl;omega
lemma lH {l o i:ℕ} {d:aa} {g s v t:ℕ} {r m:W J} {a b:J}:∀ (p j:W J) (e:ℕ) (f:W J) (c:h5),(c ∈ u4 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (c0 d p)) (f4 m (p.reverse++j) f) f AB\/c ∈ u4 l o i d g s v t r a b (e6 d a) (e6 d b) (lor e (c0 d p)) (f4 m (p.reverse++j) f) f AC)->c ∈ E8 l o i d g s v t r a (e6 d a) m (p++(b::f)) j e:=by
 intro p;induction p with
 | nil =>
  intro j e f c q;simp only[cl,E8,bk,BM,z3,i4,co] at q ⊢;rcases q with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys z=>intro j e f c q;simp only[cd,E8,bk];right;apply z (y::j) (lor e (e6 d y)) f c;simpa[ba,aN,p4,i4,bg] using q
lemma lI {j m h:ℕ} {d:aa} {g r t s:ℕ} {q:W J} {a b:J}:∀ (o i:W J) (e:ℕ) (l f:W J) (c:h5),(c ∈ u4 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (c0 d o)) (c0 d l)) (f4 (o.reverse++i) l.reverse f) f AB\/c ∈ u4 j m h d g r t s q a b (e6 d a) (e6 d b) (lor (lor e (c0 d o)) (c0 d l)) (f4 (o.reverse++i) l.reverse f) f AC)->c ∈ l4 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by
 intro o;induction o with
 | nil=>intro i e l f c p;simp only[cl,l4,bk,BM,z3,i4,co] at p ⊢;left;exact lH l [] e f c (by simpa using p)
 | cons y ys v=>intro i e l f c p;simp only[cd,l4,bk];right;apply v (y::i) (lor e (e6 d y)) l f c;simpa[ba,aN,p4,i4,bg] using p
lemma mY {i j g:ℕ} {f p r q:ℕ} {o:W J} {a:J}:∀ (l h:W J) (d:ℕ) (e:W J) (c:h5),c ∈ M3 i j g f p r q o a (lor d (c0 AB l)) ((l.reverse++h).reverse++e) e->c ∈ x8 i j g f p r q o (l++(a::e)) h d:=by
 intro l;induction l with
 | nil=>intro h d e c m;simp only[cl,x8,bk,BM,z3,i4,co] at m ⊢;left;exact m
 | cons y ys s=>intro h d e c m;simp only[cd,x8,bk];right;apply s (y::h) (lor d y.s0) e c;simpa[ba,aN,p4,e6,i4,bg] using m
lemma Lq {d c:W J} (e:d.Perm c) (l:ℕ):i5 d l=i5 c l :=
 (e.map _).sum_eq
lemma kS {M:ℕ} {s:ℕ->ac ℕ} {k1:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {k nu pz:ℕ} {ws r:W J} {a b nw:J} (t:aa) (i:e8 M k1 c a) (m:e8 M k1 c b) (z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt) (d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b)) (m0:nw.tt ∈ f6 M a.tt b.tt) (y:ws.Perm (a::b::r)) (e2:p8 s c (k+1) nu pz ws) (l0:∀ l < c.length,32<=d8 pz l) (c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c
  let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r
  p8 s c k nu pz' y2 /\
  (b1 < 64^c.length/\∀ l < c.length,d8 b1 l<=62/\d8 b1 l+d8 nw.c l=d8 pz l+d8 (a.c&&&b.c) l):=by
 have f:=p6 i;have g:=p6 m
 have l3:nw.c < 64^c.length:=by
  rw[d1];cases t<;>simp only[↓reduceIte,ad]
  . exact v5 (v5 i.ha.1 m.ha.1) (w5 i.hb.1)
  . exact v5 (w5 i.ha.1) (v5 i.hb.1 m.hb.1)
 have a1:∀ l < c.length,d8 nw.c l<=1:=fun l e=>by
  rw[d1];cases t<;>simp only[↓reduceIte,ad,y6,w7]
  . exact nG (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
  . exact nO (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1
 have k0:∀ l < c.length,d8 (a.c&&&b.c) l<=1:=fun l e=>by rw[y6];exact (Z6 (f.2 l e).1 (g.2 l e).1).1
 have l2:=Cv c.length pz (a.c&&&b.c) e2.1 (w5 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega)
 have v:=n6 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega)
 have x1:=lE i m t
 have d:∀ l < c.length,d8 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   d8 ((pz+(a.c&&&b.c)) - nw.c) l+d8 nw.c l=d8 pz l+d8 (a.c&&&b.c) l:=fun l e=>by
  rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d8 (a.c&&&b.c) l<=d8 nw.c l:=d1 ▸ x1 l e;omega
 have o:∀ l (e:l < c.length),
   let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2
   ∃ m1 a0:ℕ,∃ q:ac ℕ,a0+nu<=1/\n7 (f6 za) (g7 za) m1 a0 (s za) q /\
    (∀ w ∈ (nw::a::b::r),j3 za q (w.tt&&&za))/\d8 ((pz+(a.c&&&b.c)) - nw.c) l+s1+i5 (nw::r) l=32+m1+k:=by
  intro l e;obtain ⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:i5 ws l=d8 a.c l+d8 b.c l+i5 r l:=by rw[Lq y l];simp only[i5,bu,cu];omega
  have s0:i5 (nw::r) l=d8 nw.c l+i5 r l:=by simp only[i5,bu,cu]
  have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1
  have p:∀ {q:ac ℕ},j3 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j3 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::b::r),j3 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)
  by_cases h0:d8 a.c l=0/\d8 b.c l=0
  . have z1:d8 (a.c&&&b.c) l=0:=by rw[y6,h0.1,h0.2];rfl
    rcases Kt av (j a d3) (j b d2) m0 with c2 | ⟨a',x3,z2,x2,v1,v2⟩
    . exact ⟨u+1,un,av,p2,Kp c3,p c2 j,by omega⟩
    . exact ⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Kr c3 x3 x2 v1 v2,
       p (inr (inr (cb _ _))) (fun w hw=>Ds (j w hw)),by omega⟩
  . have o1:d8 a.c l=1\/d8 b.c l=1:=by omega
    have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by cases t<;>simp only[↓reduceIte,ad] at z;exact inl z;exact inr z
    have c2:j3 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim
     (fun u3=>W9 ((f.2 l e).2 u3) (j b d2) e1)
     (fun u1=>W9 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bj])) (fun h=>inr (by rw[h,bh]))))
    have z0:=(nF u2 t3).2 o1;rw[y6] at n;exact ⟨u,un,av,p2,c3,p c2 j,by omega⟩
 refine ⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩
 have e4:∀ (x:J),x.c < 64^c.length->(∀ l < c.length,d8 x.c l<=1)->(x=a\/x=b) ->
   p8 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by
  have g8:=n6 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega)
  refine ⟨g8.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[g8.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aF] at hw ⊢;tauto)),?_⟩;have r0:i5 (nw::x::r) l=d8 x.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
  rw[r0];omega
 cases c1<;>cases b2
 . exact ⟨v.1,fun l e=>by obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact ⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aF] at hw ⊢;tauto),e3⟩⟩
 . exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)
 . exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)
 . have r1:=n6 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega)
   have o0:=n6 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega)
   refine ⟨o0.1,fun l e=>?_⟩;obtain ⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine ⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:i5 (nw::a::b::r) l=d8 a.c l+d8 b.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
   dsimp only at e3 ⊢;rw[r0];omega
lemma kY {M:ℕ} {o:ℕ->ac ℕ} {d2:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (z:∀ p ∈ c,p.1&&&M=p.1) {k pz:ℕ} {ws r:W J} {a nw:J} (d3:e8 M d2 c a) (c2:nw.tt=M^^^a.tt) (e3:nw.c=a.c) (c1:nw.tt ∈ g7 M a.tt) (y:ws.Perm (a::r)) (q:p8 o c (k+1) 1 pz ws) (m:∀ l < c.length,32<=d8 pz l) (s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r
  p8 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d8 a1 l<=62/\d8 a1 l=d8 pz l - d8 a.c l):=by
 have e:=p6 d3;have d:=n6 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega)
 have h:∀ l (g:l < c.length),
   let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2
   ∃ e4 a0:ℕ,∃ j:ac ℕ,a0+0<=1/\n7 (f6 n) (g7 n) e4 a0 (o n) j /\
    (∀ w ∈ (nw::a::r),j3 n j (w.tt&&&n))/\d8 (pz - a.c) l+h4+i5 (nw::r) l=32+e4+k:=by
  intro l g;have c3:c.getD l (0,0) ∈ c:=by rw[cq,cr g];exact bz g
  obtain ⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:i5 ws l=d8 a.c l+i5 r l:=by rw[Lq y l];simp only[i5,bu,cu]
  have h3:i5 (nw::r) l=d8 a.c l+i5 r l:=by simp only[i5,bu,cu,e3]
  have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g]
  have f:∀ {j:ac ℕ},j3 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1) ->
    (∀ w ∈ ws,j3 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1)) ->
    ∀ w ∈ (nw::a::r),j3 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by
   simp only[aF] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)
  by_cases m1:d8 a.c l=0
  . rcases Ku (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩
    . exact ⟨u+1,un,av,by omega,Kp v,f t i,by omega⟩
    . exact ⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Ks v l1 k2,
       f (inr (inr (cb _ _))) (fun w hw=>Ds (i w hw)),by omega⟩
  . have t:j3 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by
     rw[c2,Q4 (z _ c3)];rcases (C1 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1
     . exact inr (inl (by rw[h0,Nat.xor_zero]))
     . exact inl (by rw[h1,Nat.xor_self])
    exact ⟨u,un,av,by omega,v,f t i,by omega⟩
 refine ⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩
 cases s<;>simp only[↓reduceIte,ad]
 . exact ⟨d.1,fun l g=>by obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact ⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aF] at hw ⊢;tauto),b0⟩⟩
 . have k1:=n6 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega)
   refine ⟨k1.1,fun l g=>?_⟩;obtain ⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine ⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:i5 (nw::a::r) l=d8 a.c l+i5 (nw::r) l:=by simp only[i5,bu,cu];omega
   rw[d.2 l g] at b0;omega
lemma Cy {M:ℕ} {c a2:W (ℕ×ℕ)} (g e sz ls pz:ℕ) (d:aa) (l:ℕ->ℕ->W J->aa) (o:W J) (c1:∀ w ∈ o,e8 M c a2 w) (d2:sz<=e) (e1:d=ble (succ sz) e):∀ p f,o=f.reverse++p->(x8 M (2^c.length - 1) g e sz ls pz o p f (c8 f)).any (fun s=>l s.ls s.pz s.ws)=AC->u9 M (2^c.length - 1) g (c8 o) ls pz d l o p f=AC:=by
 have b2:ble sz e=AC:=ble_eq.mpr d2;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f b0 h;simp only[x8,ap,ae] at h;change AA (motive:=fun _=>aa) (u9 M (2^c.length - 1) g (c8 o) ls pz d l o m (a::f)) AC _=AC;rw[g1,ae];rcases h with v | h2
  . left;unfold M3 at v;dsimp only at v;cases t:I2 ls a.tt (xor M a.tt);(case false=>rw[t] at v;simp at v)
    cases z:beq (land (sub pz a.c) g) g;(case false=>rw[t,z] at v;simp at v)
    cases b1:x5 M (xor M a.tt) o;(case false=>rw[t,z,b1] at v;simp at v)
    simp only[t,z,b1,ah,ad,↓reduceIte,ap,o3,List.any_cons,any_nil,bl,b2,aj,<- e1,g9,ae] at v;simp only[El,i7,R5,Ml,g9]
    have y:beq (lor (c0 AB o) a.s1) (2^c.length - 1)=AC:=by
     have q:=c1 a (b0 ▸ by simp)
     have i:∀ (x:ℕ),lor (lor (c0 AB f) (c0 AB m)) a.a0=x->(x=2^c.length - 1\/lor x a.s0=2^c.length - 1)->lor (c0 AB o) a.s1=2^c.length - 1:=by
      intro x hx d1;apply au;intro r;rw[i4,aw];by_cases hr:r < c.length
      . simp only[hr,decide_true];have a1:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,ar,aw];simp[hr]) (fun h=>by rw[<- i4,h,aw];simp[hr])
        rw[<- hx] at a1
        have a0:c0 AB o|||a.s1=((c0 AB f|||c0 AB m)|||a.a0)|||a.s0:=by
         rw[b0,C2,A5,p4,<- nN q];apply au;intro j;simp only[ar,e6];cases (c0 AB f).testBit j<;>cases (c0 AB m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[a0];exact a1
      . simp only[hr,decide_false];rw[ar,n4,o2 q];have h0:o.any (fun w=>(e6 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AC;rw[n9 (c1 w hw)];simp[hr]
        simp[h0,hr]
     exact beq_eq.mpr (v.elim (fun hd=>i _ rfl (inl (beq_eq.mp (af.mp hd).1))) (fun hk=>i _ rfl (inr (beq_eq.mp (af.mp (af.mp hk).1).2))))
    simp only[y,t,z,b1,↓reduceIte];rw[ae];rcases v with hd | hk
    . left;obtain ⟨hb,hn⟩:=af.mp hd;simp only[hb,↓reduceIte];exact hn
    . right;obtain ⟨e3,hn⟩:=af.mp hk;obtain ⟨e2,d3⟩:=af.mp e3;obtain ⟨ha,c2⟩:=af.mp e2;simp only[ha,c2,d3,↓reduceIte];exact hn
  . right;have c3:c8 (a::f)=lor (c8 f) a.s0:=bh _ _;rw[<- c3] at h2;exact ih (a::f) (by simpa[ba,aN] using b0) h2
lemma W2 {L pz δ c:ℕ} (q:pz < 64^L) (m:∀ l < L,32<=d8 pz l) (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,d8 δ l<=1) (o:c < 64^L) (p:∀ l < L,d8 c l<=1) (s:beq (land (sub pz δ) (g6 L)) (g6 L)=AC) (r:beq (land (sub (sub pz δ) c) (g6 L)) (g6 L)=AC):beq (land (sub pz c) (g6 L)) (g6 L)=AC:=by
 have d:=n6 L pz δ q hδ_lt (fun l e=>by have:=m l e;have:=hδ_le l e;omega)
 have j:∀ l < L,32<=d8 (pz - δ) l :=
  (w6 L (pz - δ) d.1).mp (by simpa[i6,beq_eq] using s)
 have g:=n6 L (pz - δ) c d.1 o (fun l e=>by have:=j l e;have:=p l e;omega)
 have i:∀ l < L,32<=d8 (pz - δ - c) l :=
  (w6 L (pz - δ - c) g.1).mp (by simpa[i6,beq_eq] using r)
 have f:=n6 L pz c q o (fun l e=>by have:=m l e;have:=p l e;omega)
 exact beq_eq.mpr ((w6 L (pz - c) f.1).mpr fun l e=>by
  have hA:=d.2 l e;have hB:=g.2 l e;have hC:=f.2 l e;have hG:=i l e;omega)
lemma Kv {L g e f d:ℕ} (m:g < 64^L/\∀ l < L,d8 g l<=1) (i:e < 64^L/\∀ l < L,d8 e l<=1) (j:f < 64^L/\∀ l < L,d8 f l<=1) (h:d < 64^L/\∀ l < L,d8 d l<=1):lor (land g e) (land f d) < 64^L/\∀ l < L,d8 (lor (land g e) (land f d)) l<=1:=by
 have c:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b y t;have v:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[v] at y t ⊢;constructor
  . exact Nat.and_lt_two_pow a t
  . exact Nat.or_lt_two_pow y t
 have h1:=(c g e m.1 i.1).1;have z:=(c f d j.1 h.1).1;refine ⟨(c _ _ h1 z).2,fun l o=>?_⟩;simp only[i4,i6,w7,y6];have a1:=m.2 l o;have b1:=i.2 l o;have a2:=j.2 l o;have b2:=h.2 l o
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma Z5 {M:ℕ} {d c:W (ℕ×ℕ)} {w:J} (f:e8 M d c w):w.nc < 64^c.length/\∀ l < c.length,d8 w.nc l<=1:=by
 have h:=p6 f;have i:p3 c.length < 64^c.length:=mO c.length;have e:(64:ℕ)^c.length=2^(6*c.length):=by rw[Nat.pow_mul]
 rw[f.hnc];refine ⟨by rw[e];exact Nat.xor_lt_two_pow (e ▸ i) (e ▸ h.1),fun l g=>?_⟩;rw[Dv,Ct c.length l g];have hcl:=(h.2 l g).1
 interval_cases d8 w.c l<;>decide
lemma Km {M:ℕ} {d j:W (ℕ×ℕ)} {i:W J} {a b:J} (e:aa) (l:∀ w ∈ i,e8 M d j w) (s:a ∈ i) (q:b ∈ i) (h:lor (c8 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c8 i=2^d.length - 1:=by
 apply au;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[i4,i6,x9,ar,aq,ax] at f;rw[<- f];cases c:(c8 i).testBit r
 . simp only[an]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c8 i).testBit r=AC:=by
     rw[g9,n4,bt];exact ⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c8 i).testBit r=AC:=by
     rw[g9,n4,bt];exact ⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,aq,ax] at p;rw[hb'.hs0,hb'.hs1,aq,ax] at o;cases e<;>simp only[ad,↓reduceIte,i6,i4,aq,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma nD {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,
   i6,i4,x9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma nE {M:ℕ} {c d:W (ℕ×ℕ)} {a b:J} (i:e8 M c d a) (h:e8 M c d b) (e:aa) (r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo
   let g:=if e then lor a.hi b.hi else land a.hi b.hi
   xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by
 cases e <;>
  simp only[ad,↓reduceIte,i.hs1,h.hs1,
   i6,i4,x9,aq,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Y1 {g d e c:W J} {a b w:J} (f:g=d.reverse++a::(e.reverse++b::c)) (h:w ∈ f4 d e c):w ∈ g:=by rw[f];unfold f4 at h;simp only[bk,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma W6 {M:ℕ} {c e:W (ℕ×ℕ)} {guard:ℕ} {q h i g:W J} {a b k:J} {isOr:aa} (j:∀ w ∈ q,e8 M c e w) (f:q=h.reverse++a::(i.reverse++b::g)) (z:k=a\/k=b) (o:c0 AB (f0 guard isOr a b::k::f4 h i g)=2^c.length - 1):c8 q=2^c.length - 1:=by
 rw[g9];have ha:e8 M c e a:=j a (f ▸ by simp)
 have hb:e8 M c e b:=j b (f ▸ by simp)
 apply au;intro r;rw[aw,n4];by_cases p:r < c.length
 . simp only[p,decide_true,bt]
   have m:(c0 AB (f0 guard isOr a b::k::f4 h i g)).testBit r=AC:=by
    rw[o,aw];simp[p]
   rw[n4,bt] at m;rcases m with ⟨w,l,d⟩;simp only[aF] at l;rcases l with rfl | rfl | s
   . rcases nD ha hb isOr r d with v | t
     . exact ⟨a,f ▸ by simp,v⟩
     . exact ⟨b,f ▸ by simp,t⟩
   . rcases z with rfl | rfl
     . exact ⟨w,f ▸ by simp,d⟩
     . exact ⟨w,f ▸ by simp,d⟩
   . exact ⟨w,Y1 f s,d⟩
 . simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=AC;rw[n9 (j w y)];simp[p]
lemma kN (m:W J) (r:ℕ):(e0 m).testBit r=AC<->∃ g f e w2 d,m=g++f::e++w2::d/\f.s1.testBit r=AC/\w2.s1.testBit r=AC:=by
 induction m with
 | nil=>simp only[e0,cj,ad,false_iff,not_exists];intro g f e w2 d ⟨h,_⟩;cases g<;>cases h
 | cons w tl q =>
  simp only[e0,ar,aq,ae,ag,Dt,bt,q];constructor
  . rintro (⟨s,⟨w2,o,i⟩⟩ | ⟨g,f,e,w2,d,p,l,j⟩)
    . obtain ⟨e,d,rfl⟩:=BE o;exact ⟨[],w,e,w2,d,by simp,s,i⟩
    . exact ⟨w::g,f,e,w2,d,by simp[p],l,j⟩
  . rintro ⟨g,f,e,w2,d,c,l,j⟩;cases g with
    | nil=>simp only[cl] at c;rcases c with ⟨rfl,rfl⟩;left;exact ⟨l,⟨w2,by simp,j⟩⟩
    | cons x l1'=>simp only[cd,cn] at c;rcases c with ⟨rfl,rfl⟩;right;exact ⟨l1',f,e,w2,d,rfl,l,j⟩
lemma Ju {M:ℕ} {d s:W (ℕ×ℕ)} {o:ℕ} {ws j l c:W J} {a b g w:J} {q:aa} (o0:(ws.map J.tt).Nodup) (e2:∀ u ∈ ws,e8 M d s u) (a1:ws=j.reverse++a::(l.reverse++b::c)) (e4:g=a\/g=b) (v:w ∈ f4 j l c) (y:l7 ((2^d.length - 1)^^^e0 ws) w=AB):l5 (2^d.length - 1) (f0 o q a b::g::f4 j l c)=AB:=by
 set p:=2^d.length - 1;have ha:e8 M d s a:=e2 a (a1 ▸ by simp)
 have hb:e8 M d s b:=e2 b (a1 ▸ by simp)
 have c3:w ∈ ws:=Y1 a1 v;have t:e8 M d s w:=e2 w c3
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
  rw[kN] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>K5 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z a (a1 ▸ by simp) h)).symm k2
  have hb0:b.s1.testBit r=AB:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (z b (a1 ▸ by simp) h)).symm k1
  have h3:(f0 o q a b).s1.testBit r=AB:=by
   cases h:(f0 o q a b).s1.testBit r with
   | false=>rfl
   | true=>rcases nE ha hb q r h with r2 | r1<;>simp_all
  have p1:g.s1.testBit r=AB:=by rcases e4 with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩
  have d2:∃ c2,l1=f0 o q a b::g::c2:=by
   cases l1 with
   | nil=>simp only[f,cl] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1
   | cons x1 k0 =>
    cases k0 with
    | nil=>simp only[f,cd,cl] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1
    | cons x2 c2=>simp only[f,cd] at a0;exact ⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩
  rcases d2 with ⟨c2,rfl⟩;simp only[f,cd,cn] at a0;have a2:f4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Y1 a1 (a2 ▸ by simp)) d1
  have p2:u2=w:=z u2 (Y1 a1 (a2 ▸ by simp)) m0
  subst r0;subst p2;rw[a2] at b0;simp only[aN,BD,bu,List.nodup_append,bb,bk,aF] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have c1:l7 (p^^^e0 f) w=AB:=by
  unfold l7 at y ⊢;simp only[BO] at y ⊢
  have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC) ->
    beq (land (p^^^e0 ws) e) 0=AB->beq (land (p^^^e0 f) e) 0=AB:=by
   intro e o1 h4;have m1:land (p^^^e0 ws) e≠0:=fun hz=>by rw[beq_eq.mpr hz] at h4;cases h4
   by_contra htr;have hz':land (p^^^e0 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^e0 f) e) 0<;>simp_all);apply m1;apply au;intro r;rw[cj,i6,aq];cases hm:e.testBit r
   . simp
   . simp only[ao];have b1:=o1 r hm;have p0:r < d.length:=by have hs:=o2 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs
     have e1:p.testBit r=AC:=by simp[p,p0]
     have h0':((p^^^e0 f)&&&e).testBit r=AB:=by rw[<- i6,hz',cj]
     rw[aq,hm,ao,ax,e1] at h0';cases hd:(e0 ws).testBit r
     . rw[b2 r b1 hd] at h0';cases h0'
     . rw[ax,e1,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩
  . rw[t.hs0,aq,ag] at hr;exact hr.2
  . rw[t.ha0,t.hs0,ax,aq] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl
 rw[H5]
 have d3:f.all (l7 (p^^^e0 f))=AB:=by
  rw[List.all_eq_false];exact ⟨w,cc _ (cc _ v),by simp[c1]⟩
 simp[d3]
lemma L2 {l d e c:W J} {a b w:J} (f:l=d.reverse++a::(e.reverse++b::c)) (j:w ∈ l) (i:w.tt≠a.tt) (g:w.tt≠b.tt):w ∈ f4 d e c:=by
 rw[f] at j;unfold f4;simp only[bk,aF] at j ⊢;rcases j with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl i
 . exact inr (inl h)
 . exact absurd rfl g
 . exact inr (inr h)
lemma Kf {g:W J} (c:(g.map J.tt).Nodup) {x y:J} (h:x ∈ g) (j:y ∈ g) (e:x.tt=y.tt):x=y:=by
 induction g with
 | nil=>cases h
 | cons z zs i =>
  simp only[bu,bb,ay] at c;rcases aF.mp h with rfl | f<;>rcases aF.mp j with rfl | d
  . rfl
  . exact absurd ⟨y,d,e.symm⟩ c.1
  . exact absurd ⟨x,f,e⟩ c.1
  . exact i c.2 f d
lemma lZ {r p s m:W J} {a b i h:J} (f:(r.map J.tt).Nodup) (g:r=p.reverse++a::(s.reverse++b::m)) (P:J->aa) (l:r.filter P=[i,h]) (t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ f4 p s m,P w=AC:=by
 have d:i ∈ r.filter P:=by rw[l];simp
 have c:h ∈ r.filter P:=by rw[l];simp
 by_cases h1:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,L2 g (bw.mp d).1 h1.1 h1.2,(bw.mp d).2⟩
 by_cases h2:h.tt≠a.tt/\h.tt≠b.tt
 . exact ⟨h,L2 g (bw.mp c).1 h2.1 h2.2,(bw.mp c).2⟩
 exfalso;have e:((r.filter P).map J.tt).Nodup:=f.sublist (List.filter_sublist.map J.tt);rw[l] at e;have o:i.tt≠h.tt:=by simp only[bu,List.map_nil,bb,BW] at e;exact e.1
 have b2:i.tt=a.tt\/i.tt=b.tt:=by by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩
 have b1:h.tt=a.tt\/h.tt=b.tt:=by by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩
 rcases b2 with a1 | q<;>rcases b1 with a0 | z
 . exact o (a1.trans a0.symm)
 . exact t ⟨a1.symm,z.symm⟩
 . rw[g] at l f
   have j:a.tt≠b.tt:=by
    rw[BD,bu,BD,bu] at f;exact fun he=>(bb.mp (List.nodup_append.mp f).2.1).1 (by simp[he])
   have b0:P a=AC:=by rw[<- Kf f (g ▸ (bw.mp c).1) (by simp) a0];exact (bw.mp c).2
   have a2:P b=AC:=by rw[<- Kf f (g ▸ (bw.mp d).1) (by simp) q];exact (bw.mp d).2
   simp only[List.filter_append,BL,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with
   | nil=>rw[hp,cl] at l;exact j ((List.cons.inj l).1 ▸ q)
   | cons x xs=>rw[hp,cd] at l;have v:=congrArg List.length l;simp at v;omega
 . exact o (q.trans z.symm)
lemma lY {m p q l:W J} {a b j i g:J} {us:W J} (s:(m.map J.tt).Nodup) (o:m=p.reverse++a::(q.reverse++b::l)) (P:J->aa) (r:m.filter P=j::i::g::us):∃ w ∈ f4 p q l,P w=AC:=by
 have c:((m.filter P).map J.tt).Nodup:=s.sublist (List.filter_sublist.map J.tt);rw[r] at c;simp only[bu,bb,aF,not_or] at c;have f:j ∈ m.filter P:=by rw[r];simp
 have e:i ∈ m.filter P:=by rw[r];simp
 have d:g ∈ m.filter P:=by rw[r];simp
 by_cases c1:j.tt≠a.tt/\j.tt≠b.tt
 . exact ⟨j,L2 o (bw.mp f).1 c1.1 c1.2,(bw.mp f).2⟩
 by_cases c2:i.tt≠a.tt/\i.tt≠b.tt
 . exact ⟨i,L2 o (bw.mp e).1 c2.1 c2.2,(bw.mp e).2⟩
 by_cases z:g.tt≠a.tt/\g.tt≠b.tt
 . exact ⟨g,L2 o (bw.mp d).1 z.1 z.2,(bw.mp d).2⟩
 exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:i.tt=a.tt\/i.tt=b.tt:=by by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:g.tt=a.tt\/g.tt=b.tt:=by by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩
 rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t <;>
  first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Mc {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J} (e:e8 M c d w) (r:ℕ) (hr:c.length<=r):w.s1.testBit r=AB:=by
 rw[e.hs1,e.hlo,e.hhi,ax,v7,v6];have f:¬ r < c.length:=by omega
 simp[f]
lemma kG {M:ℕ} {c y:W (ℕ×ℕ)} {d1 a2 ls pz:ℕ} {f:aa} {v:ℕ->ℕ->W J->aa} {d:W J} {u1 u2:J} (b2:∀ w ∈ d,e8 M c y w) (h1:u1 ∈ d) (h2:u2 ∈ d) (e3:u1≠u2) (d3:l7 ((2^c.length - 1)^^^e0 d) u1=AB) (d2:l7 ((2^c.length - 1)^^^e0 d) u2=AB):∀ p q,(∀ a ∈ p,a ∈ d)->u9 d1 (2^c.length - 1) a2 (c8 d) ls pz f v d p q=AB:=by
 set e:=2^c.length - 1
 have o:∀ u ∈ d,l7 (e^^^e0 d) u=AB ->
   ∃ r,e.testBit r=AC/\(c8 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by
  intro u hu hv;unfold l7 at hv;simp only[BO] at hv
  have h4:∃ r,(land (e^^^e0 d) u.a0).testBit r=AC:=by
   by_contra k;push Not at k
   have hz:land (e^^^e0 d) u.a0=0:=au fun r=>by
    rw[cj];cases h:(land (e^^^e0 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)
   rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2
  rcases h4 with ⟨r,hr⟩;rw[i6,aq,ag,ax] at hr;have j:=b2 u hu
  have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by
   have h2':=hr.2;rw[j.ha0,ax] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(ag .. |>.mp (by rwa [j.hs0,aq] at h0)).2
   cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all
  have s:e.testBit r=AC:=by
   have h3:r < c.length:=by by_contra n;rw[Mc j r (cs n)] at g;cases g.1
   change (2^c.length - 1).testBit r=AC;rw[aw];exact decide_eq_true h3
  have z:(e0 d).testBit r=AB:=by
   have h1':=hr.1;rw[s] at h1';cases hd:(e0 d).testBit r<;>simp_all
  have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by
   cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (K5 d r z a ha u hu c2 g.1) c3
  refine ⟨r,s,?_,i⟩;rw[g9,n4];cases h:d.any (fun w=>(e6 AB w).testBit r)
  . rfl
  . exfalso;obtain ⟨a,ha,a1⟩:=bt.mp h;by_cases c1:a=u
    . subst c1;exact absurd a1 (by simp[e6,g.2])
    . have b1:=b2 a ha;rw[e6,b1.hs0,aq,ag] at a1;exact absurd a1.2 (by simp[i a ha c1])
 obtain ⟨r1,s,k1,e2⟩:=o u1 h1 d3;obtain ⟨r2,e4,k0,e1⟩:=o u2 h2 d2
 have m:∀ a ∈ d,beq (lor (c8 d) a.s1) e=AB:=fun a ha=>A8 fun a0=>by
  by_cases t:a=u1
  . rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[i4,ar,k0,e1 u1 h1 e3,e4] at h';cases h'
  . have h':=congrArg (·.testBit r1) a0;rw[i4,ar,k1,e2 a ha t,s] at h';cases h'
 intro p;induction p with
 | nil=>intro _ _;rfl
 | cons a b0 ih =>
  intro q l
  change AA (motive:=fun _=>aa) (u9 _ _ _ _ _ _ _ _ _ b0 (a::q)) AC
   (AA AB _ (beq (lor (c8 d) a.s1) e))=AB
  rw[m a (l a (by simp))];exact ih (a::q) (fun x hx=>l x (by simp[hx]))
lemma nL {M:ℕ} {a2 o:W (ℕ×ℕ)} (i sz ls pz:ℕ) (d1 q:ℕ->ℕ->W J->aa) (p:W J) (x2:(p.map J.tt).Nodup) (x1:∀ w ∈ p,e8 M a2 o w) (b1:pz < 64^o.length) (d2:∀ l < o.length,32<=d8 pz l) (z2:succ sz=i):((l4 M (2^a2.length - 1) (g6 o.length) AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC\/u9 M (2^a2.length - 1) (g6 o.length) (c8 p) ls pz AC d1 p p []=AC)->N0 M (2^a2.length - 1) (g6 o.length) (shiftRight (g6 o.length) 5) (c8 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC:=by
 let d:=g6 o.length;let m:=2^a2.length - 1;let ck (w:J):=beq (land (sub pz w.c) d) d;have hnd':((f2 p).map J.tt).Nodup:=((L7 p).map J.tt).nodup_iff.mpr x2;have hwf':∀ w ∈ f2 p,e8 M a2 o w:=fun w hw=>x1 w ((L7 p).subset hw);have t2:ble (sub sz 1) i=AC:=M4 (by omega);have g8:ble sz i=AC:=ble_eq.mpr (by omega);have s1:ble (succ sz) i=AC:=ble_eq.mpr (by omega);have v2:beq sz i=AB:=A8 (by omega);have v1:beq (succ sz) i=AC:=beq_eq.mpr z2;have t3:beq (succ (succ sz)) i=AB:=A8 (by omega)
 have v:∀ {j a b f g e w},f2 p=f.reverse++a::(g.reverse++b::e) ->
   w ∈ f4 f g e->l7 (m^^^e0 (f2 p)) w=AB ->
   ¬ (l5 m (f0 d j a b::a::f4 f g e)=AC\/l5 m (f0 d j a b::b::f4 f g e)=AC):=by
  intro j a b f g e w r c3 p2 hd;rcases hd with y1 | x4
  . rw[Ju hnd' hwf' r (inl rfl) c3 p2] at y1;cases y1
  . rw[Ju hnd' hwf' r (inr rfl) c3 p2] at x4;cases x4
 have l1:∀ (b0:J->aa) (j:aa) (c:J->J->aa) a b f g e,
   f2 p=f.reverse++a::(g.reverse++b::e) ->
   ((l5 m (f0 d j a b::a::f4 f g e)=AC \/
    l5 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (l9 M m d AC i sz ls pz p a b a.s1 b.s1 (lor (e7 f) (e7 g)) f g e j).any (fun s=>q s.ls s.pz s.ws)=AC ->
   j2 ls a.tt b.tt (if j then lor a.tt b.tt else land a.tt b.tt)=AC /\
   (if j then q1 M m d (shiftRight d 5) pz (beq (c8 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (lor a.tt b.tt)
    else p9 m d (shiftRight d 5) pz (beq (c8 p) m) q p a (c a b&&ck a) b (c a b&&ck b) (lor (e7 f) (e7 g)) (e7 e) f g (f3 b0 e) (land a.tt b.tt))=AC:=by
  intro b0 j c a b f g e r e2 h;have k0:a ∈ f2 p:=r ▸ by simp
  have h0:b ∈ f2 p:=r ▸ by simp
  have a0:=hwf' a k0;have z:=hwf' b h0;have c1:a.c < 64^o.length/\∀ l < o.length,d8 a.c l<=1:=⟨(p6 a0).1,fun l hl=>((p6 a0).2 l hl).1⟩;have b2:b.c < 64^o.length/\∀ l < o.length,d8 b.c l<=1:=⟨(p6 z).1,fun l hl=>((p6 z).2 l hl).1⟩;have hδ_and:=Kv ⟨a0.ha.1,fun l hl=>(a0.ha.2 l hl).1⟩ (Z5 z) ⟨z.ha.1,fun l hl=>(z.ha.2 l hl).1⟩ (Z5 a0);have hδ_or:=Kv ⟨a0.hb.1,fun l hl=>(a0.hb.2 l hl).1⟩ (Z5 z) ⟨z.hb.1,fun l hl=>(z.hb.2 l hl).1⟩ (Z5 a0)
  have s0:∀ kw:J,K4 m (f0 d j a b).s0 (f0 d j a b).s1 (f0 d j a b).a0 kw f g (f3 b0 e)=l5 m (f0 d j a b::kw::m3 f g e):=fun kw=>by
   rw[Kd,o9,<- W1]
  have r0:c0 AB (AA (f0 d j a b::b::a::m3 f g e) (f0 d j a b::a::b::m3 f g e) f.isEmpty)=lor (c8 (f2 p)) (f0 d j a b).s0:=by
   rw[Ke,<- r]
  obtain ⟨m1,e3,hf⟩:=W5 h
  cases j<;>(
   simp only[ad,↓reduceIte] at m1 e3 hf;simp only[f0,ad,↓reduceIte] at s0 r0;unfold l9 at h;simp only[ad,↓reduceIte,m1,e3,hf,t2,g8,s1,v2,v1,t3,ah,ai,aj,al,an,ao,k5,ap,o3,o4,ae] at h;refine ⟨m1,?_⟩;simp only[p9,q1,ad,↓reduceIte];apply g5 e3;rw[g1,g1,g1,ae,ae,ae];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=af.mp h1;simp only[<- k5] at hb;apply g5 hb;(first | unfold Q8 | unfold R1);apply g5 hf;(first | unfold j5 | unfold j7);simp only[A7,o9];exact hn
   . right;left;obtain ⟨w1,o1⟩:=af.mp h2;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨m0,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inl (by rw[<- W1];simpa[f0] using e4));have n:ck a=AC:=by first | exact W2 b1 d2 hδ_and.1 hδ_and.2 c1.1 c1.2 e3 m0 | exact W2 b1 d2 hδ_or.1 hδ_or.2 c1.1 c1.2 e3 m0
     apply g5 (by simp[w0,n]);simp only[<- k5] at hb;apply g5 hb;(first | unfold H7 | unfold H9);apply g5 m0;simp only[<- k5] at l0;apply g5 l0;rw[<- s0 a] at e4;apply g5 e4;apply g5 hf;(first | unfold j5 | unfold j7);simp only[A7,o9];exact hn
   . right;right;left;obtain ⟨w1,o1⟩:=af.mp h3;obtain ⟨p0,l0⟩:=af.mp w1;obtain ⟨l2,hb⟩:=af.mp p0;obtain ⟨e4,hn⟩:=af.mp o1;have w0:c a b=AC:=e2 (inr (by rw[<- W1];simpa[f0] using e4));have k:ck b=AC:=by first | exact W2 b1 d2 hδ_and.1 hδ_and.2 b2.1 b2.2 e3 l2 | exact W2 b1 d2 hδ_or.1 hδ_or.2 b2.1 b2.2 e3 l2
     apply g5 (by simp[w0,k]);simp only[<- k5] at hb;apply g5 hb;(first | unfold H7 | unfold H9);apply g5 l2;simp only[<- k5] at l0;apply g5 l0;rw[<- s0 b] at e4;apply g5 e4;apply g5 hf;(first | unfold j5 | unfold j7);simp only[A7,o9];exact hn
   . right;right;right;obtain ⟨l3,o1⟩:=af.mp h4;obtain ⟨k1,hn⟩:=af.mp o1;rw[r0] at k1;first
     | (have y:=Km AB hwf' k0 h0 (beq_eq.mp k1);rw[H1] at y;apply g5 (beq_eq.mpr y);unfold Dq;apply g5 l3;rw[H1,y] at k1;apply g5 k1)
     | (have y:=Km AC hwf' k0 h0 (beq_eq.mp k1);rw[H1] at y;apply g5 (beq_eq.mpr y);unfold Du;apply g5 l3;rw[H1,y] at k1;apply g5 k1)
     apply g5 hf;(first | unfold j5 | unfold j7);simp only[A7,o9];exact hn)
 have a1:∀ (b0:J->aa) (c:J->J->aa) (fA fO:v3),
   (∀ j a b f g e,f2 p=f.reverse++a::(g.reverse++b::e) ->
    (l5 m (f0 d j a b::a::f4 f g e)=AC\/l5 m (f0 d j a b::b::f4 f g e)=AC)->c a b=AC) ->
   (∀ a b k2 e1 f g e tt,p9 m d (shiftRight d 5) pz (beq (c8 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fA a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (∀ a b k2 e1 f g e tt,q1 M m d (shiftRight d 5) pz (beq (c8 p) m) q p a (c a b&&ck a) b (c a b&&ck b) k2 e1 f g e tt=AC->fO a (b0 a) b (b0 b) k2 e1 f g e tt=AC) ->
   (l4 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC->y9 ls fA fO (f3 b0 (f2 p))=AC:=fun b0 c fA fO e2 x u t=>by
  rw[X5]
  exact K3 M m d AC i sz ls pz q p x2 _ _
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AB c a b f g e r (e2 AB a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using x a b _ _ f g _ _ (by simpa only[ad,↓reduceIte] using hd)⟩)
   (fun a b f g e r h=>by have ⟨hp,hd⟩:=l1 b0 AC c a b f g e r (e2 AC a b f g e r) (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[k4] using u a b _ _ f g _ _ (by simpa only[↓reduceIte] using hd)⟩) t
 intro d3;change N0 M m d (shiftRight d 5) (c8 p) (e0 p) ls pz d1 q p (f3 (fun _=>AB) (f2 p))=AC;unfold N0;cases c2:beq (c8 p) m
 . rw[Lh,o9,Lp,show xor m (e0 p)=m^^^e0 (f2 p) from by rw[Dr];rfl]
   cases hf:(f2 p).filter (fun w=>!l7 (m^^^e0 (f2 p)) w) with
   | nil =>
    rw[g1,ae];rcases d3 with t | hu
    . left;unfold Eh;rw[Z1];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,L9];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj,M2];exact id) t
    . exact inr hu
   | cons u1 z1 =>
    cases z1 with
    | nil =>
     rw[g1,ae];rcases d3 with t | hu
     . left;unfold Ei
       exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _
        (fun j a b f g e r hd=>by
         rw[ae,beq_eq,beq_eq];by_contra o0;push Not at o0;have x3:=bw.mp (hf ▸ (by simp:u1 ∈ [u1]));exact v r (L2 r x3.1 o0.1.symm o0.2.symm) (by simpa using x3.2) hd)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,L9,G8];all_goals exact id)
        (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[an,al,ak,aj,M2,G9];all_goals exact id) t
     . exact inr hu
    | cons u2 p1 =>
     have r1:u9 M m d (c8 p) ls pz AC d1 p p []=AB:=by
      have r2:((u1::u2::p1).map J.tt).Nodup:=hf ▸ hnd'.sublist (List.filter_sublist.map J.tt);have o0:u1≠u2:=fun he=>(bb.mp r2).1 (by simp[he]);have z0:=bw.mp (hf ▸ (by simp:u1 ∈ u1::u2::p1));have y2:=bw.mp (hf ▸ (by simp:u2 ∈ u1::u2::p1))
      exact kG x1 ((L7 p).subset z0.1) ((L7 p).subset y2.1) o0
       (by rw[<- Dr];simpa using z0.2) (by rw[<- Dr];simpa using y2.2) p [] (fun _ hx=>hx)
     have t:(l4 M m d AC i sz ls pz p p [] 0).any (fun s=>q s.ls s.pz s.ws)=AC :=
      d3.elim id (fun hu=>by rw[r1] at hu;cases hu)
     cases p1 with
     | nil =>
      unfold Ej
      exact a1 (fun _=>AB) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _
       (fun j a b f g e r hd=>by
        rw[ag,beq_eq,beq_eq];by_contra hnot;obtain ⟨w,c3,k3⟩:=lZ hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf hnot;exact v r c3 (by simpa using k3) hd)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,L9,G8];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[c2];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[ak,aj,M2,G9];all_goals exact id) t
     | cons u3 tl3 =>
      unfold Dk
      exact a1 (fun _=>AB) (fun _ _=>AB) _ _
       (fun j a b f g e r hd=>by
        obtain ⟨w,c3,k3⟩:=lY hnd' r (fun w=>!l7 (m^^^e0 (f2 p)) w) hf;exact (v r c3 (by simpa using k3) hd).elim)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,G8];exact id)
       (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[ak,G9];exact id) t
 . rw[g1,ae];rcases d3 with t | hu
   . left;rw[Z1];exact a1 ck (fun _ _=>AC) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) (fun _ _ _ _ _ _ _ _=>by rw[c2];simp only[aj];exact id) t
   . exact inr hu
lemma nK {M:ℕ} {i t:W (ℕ×ℕ)} (guard c ls pz:ℕ) (k:ℕ->ℕ->W J->aa) (r:W J) (d2:(r.map J.tt).Nodup) (d3:∀ w ∈ r,e8 M i t w):(l4 M (2^i.length - 1) guard AC c c ls pz r r [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->S4 M (2^i.length - 1) guard (shiftRight guard 5) (c8 r) ls pz k r (f3 (fun _=>AB) (f2 r))=AC:=by
 set l:=2^i.length - 1;have hwf':∀ w ∈ f2 r,e8 M i t w:=fun w hw=>d3 w ((L7 r).subset hw);have a2:ble (sub c 1) c=AC:=M4 (le_refl _);have a1:ble c c=AC:=ble_eq.mpr (le_refl _);have a0:ble (succ c) c=AB:=C8 (by omega)
 have b1:beq c c=AC:=beq_eq.mpr rfl;have b0:beq (succ c) c=AB:=A8 (by omega);intro v;unfold S4;cases c1:beq (c8 r) l
 . rw[X5];refine K3 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d b2 h;obtain ⟨j,p,hf⟩:=W5 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,o3,o4,ae,bl] at h;refine ⟨j,?_⟩;(first | unfold Dh | unfold Dl);simp only[k4];rcases h with (h1 | h2) | h3
    . obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g1] at o;apply g5 hb;apply g5 p;apply g5 o;first
      | (have z:=W0 l (f0 guard AB a b) e f (f3 (fun _=>AB) d);simp only[o9,<- E3,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=W0 l (f0 guard AC a b) e f (f3 (fun _=>AB) d);simp only[o9,<- E3,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g5 q;apply g5 hf;(first | unfold j5 | unfold j7);simp only[A7,o9];exact hn
    . exfalso;obtain ⟨_,m⟩:=af.mp h2;obtain ⟨g,_⟩:=af.mp m
      have y:c8 (f2 r)=l:=by
       first
       | exact W6 hwf' b2 (inl rfl) (isOr:=AB) (guard:=guard) (by rw[<- M1 AB (List.Perm.cons _ (List.Perm.cons a (C3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact W6 hwf' b2 (inl rfl) (isOr:=AC) (guard:=guard) (by rw[<- M1 AB (List.Perm.cons _ (List.Perm.cons a (C3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[H1] at y;rw[beq_eq.mpr y] at c1;cases c1
    . exfalso;obtain ⟨_,e1⟩:=af.mp h3;obtain ⟨g,_⟩:=af.mp e1
      have y:c8 (f2 r)=l:=by
       first
       | exact W6 hwf' b2 (inr rfl) (isOr:=AB) (guard:=guard) (by rw[<- M1 AB (List.Perm.cons _ (List.Perm.cons b (C3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
       | exact W6 hwf' b2 (inr rfl) (isOr:=AC) (guard:=guard) (by rw[<- M1 AB (List.Perm.cons _ (List.Perm.cons b (C3 e f d)))];exact beq_eq.mp (by simpa[f0] using g))
      rw[H1] at y;rw[beq_eq.mpr y] at c1;cases c1)
 . rw[I0];unfold Ed;refine K3 M l guard AC c c ls pz k r d2 _ _ ?_ ?_ v
   all_goals (
    intro a b e f d _ h;obtain ⟨j,p,hf⟩:=W5 h;simp only[ad,↓reduceIte] at j p hf;unfold l9 at h;simp only[ad,↓reduceIte,j,p,hf,a2,a1,a0,b1,b0,ah,ai,aj,ak,al,ao,e6,ap,any_nil,o3,o4,ae,bl] at h;refine ⟨j,?_⟩;dsimp only;apply g5 p;rw[g1,ae];rcases h with (h1 | h2) | h3
    . left;obtain ⟨c2,m⟩:=af.mp h1;obtain ⟨hb,o⟩:=af.mp c2;obtain ⟨q,hn⟩:=af.mp m;simp only[<- k5] at hb o;rw[<- g1] at o;apply g5 hb;apply g5 o;first
      | (have z:=W8 l (f0 guard AB a b) e f (e5 d);simp only[k4,<- E3,f0,ad,↓reduceIte] at z;rw[<- z] at q)
      | (have z:=W8 l (f0 guard AC a b) e f (e5 d);simp only[k4,<- E3,f0,↓reduceIte] at z;rw[<- z] at q)
      apply g5 q;apply g5 hf;(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn
    . right;rw[g1,ae];left;obtain ⟨d1,m⟩:=af.mp h2;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(E1 (f0 guard AB a b) a e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(E1 (f0 guard AC a b) a e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g5 g;apply g5 d1;apply g5 hf;(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn
    . right;rw[g1,ae];right;obtain ⟨c3,m⟩:=af.mp h3;obtain ⟨g,hn⟩:=af.mp m;first
      | (have hc:=(E1 (f0 guard AB a b) b e f d).symm;simp only[f0,ad,↓reduceIte] at hc;rw[<- hc] at g)
      | (have hc:=(E1 (f0 guard AC a b) b e f d).symm;simp only[f0,↓reduceIte] at hc;rw[<- hc] at g)
      apply g5 g;apply g5 c3;apply g5 hf;(first | unfold j5 | unfold j7);simp only[t8,k4];exact hn)
lemma nM (e g d c m p o:ℕ) (k:ℕ->ℕ->W J->aa) (i:W J) (r:(i.map J.tt).Nodup) (q:succ m < c):(l4 e g d AC c m p o i i [] 0).any (fun s=>k s.ls s.pz s.ws)=AC->S5 e g d (shiftRight d 5) p o (beq (succ (succ m)) c) k i (e5 (f2 i))=AC:=by
 unfold S5
 exact K3 e g d AC c m p o k i r _ _
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(V9 e g d c m p o k i q AB a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[H8,j4,ad,↓reduceIte] using hd⟩)
  (fun a b j l f _ h=>by have ⟨hp,hd⟩:=(V9 e g d c m p o k i q AC a b j l f).mpr (by simpa only[e6,k5] using h);exact ⟨hp,by simpa only[H8,j4,↓reduceIte] using hd⟩)
lemma nC {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (g k:ℕ) (nb:aa) (c:h5) (f:(c.ws.map J.tt).Nodup) (i:∀ w ∈ c.ws,e8 M pairs lanes w) (p:c.pz < 64^lanes.length) (s:∀ l < lanes.length,32<=d8 c.pz l) (a1:c.ws.length<=k+4):(x6 target c.ws||(v9 M (2^pairs.length - 1) (g6 lanes.length) (k+2) (nb,c)).any (fun q=>l8 M target g (2^pairs.length - 1) (g6 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->l8 M target g (2^pairs.length - 1) (g6 lanes.length) (k+3) nb c.ls c.pz c.ws=AC:=by
 have r:ble (h8 c.ws) (succ (succ (k+2)))=AC:=by rw[z5];exact ble_eq.mpr a1
 cases nb
 . unfold l8 v9;simp only[ad,↓reduceIte,ai,al,X4];unfold Z4;simp only[i7,R5,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases v:beq (c0 AB c.ws) (2^pairs.length - 1)
     . simp[v] at d
     . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;cases o:beq (h8 c.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ad,I0,g9,v]
         have b2:h8 c.ws<=succ (k+2):=by
          rw[z5] at o ⊢;have hne:c.ws.length≠k+4:=fun t=>by rw[beq_eq.mpr t] at o;cases o
          omega
         exact lD M (2^pairs.length - 1) (g6 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b2 d
       . simp only[↓reduceIte,Z7,g9,v];rw[beq_eq.mp o] at d;exact Ki M (2^pairs.length - 1) (g6 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
 . unfold l8 v9;simp only[↓reduceIte,ah,an,X4];unfold Z8;simp only[i7,R5,Z7,I0,Lo,Kw,g9,r,ae];intro h;rcases h with hg | d
   . exact inl hg
   . right;cases e:beq (h8 c.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ad,ap,AP,bn,ae] at d ⊢;have a0:h8 c.ws≠k+4:=fun t=>by rw[beq_eq.mpr t] at e;cases e
       rw[z5] at a0;cases m:beq (h8 c.ws) (succ (k+2))
       . simp only[↓reduceIte,ad];have d1:c.ws.length≠k+3:=fun t=>by rw[z5,beq_eq.mpr t] at m;cases m
         cases j:beq (succ (h8 c.ws)) (succ (k+2))
         . simp only[↓reduceIte,ad,ae];have c3:succ c.ws.length≠k+3:=fun t=>by rw[z5,beq_eq.mpr t] at j;cases j
           have b1:succ (h8 c.ws) < succ (k+2):=by rw[z5];omega
           rcases d with y | z
           . left;exact nM M (2^pairs.length - 1) (g6 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz _ c.ws f b1 y
           . right;rw[<- g9];exact Cy (g6 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[z5];omega) (ble_eq.mpr (by rw[z5];omega)).symm c.ws [] rfl z
         . simp only[↓reduceIte];have a2:succ (h8 c.ws)=succ (k+2):=beq_eq.mp j;rw[<- g9];apply nL (succ (k+2)) (h8 c.ws) c.ls c.pz _ _ c.ws f i p s a2;rcases d with y | z
           . exact inl y
           . exact inr (Cy (g6 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AC _ c.ws i (by rw[z5];omega) (ble_eq.mpr (by rw[z5];omega)).symm c.ws [] rfl z)
       . simp only[↓reduceIte,ae];have b0:h8 c.ws=succ (k+2):=beq_eq.mp m;rcases d with y | z
         . left;rw[b0] at y;rw[<- g9];exact nK (g6 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f i y
         . right
           have c2:AB=ble (succ (h8 c.ws)) (succ (k+2)):=by
            cases c1:ble (succ (h8 c.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp c1;omega
           rw[<- g9];exact Cy (g6 lanes.length) (succ (k+2)) (h8 c.ws) c.ls c.pz AB _ c.ws i (by omega) c2 c.ws [] rfl z
     . simp only[e,↓reduceIte] at d ⊢;cases v:beq (c0 AB c.ws) (2^pairs.length - 1)
       . simp[v] at d
       . simp only[v,↓reduceIte,AP,bn,ad] at d ⊢;rw[beq_eq.mp e] at d;exact Ki M (2^pairs.length - 1) (g6 lanes.length) (succ (k+2)) c.ls c.pz _ c.ws f d
lemma oF {M o:ℕ} {m0:ℕ->ac ℕ} {q:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} (hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB) (u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)) {k ls pz:ℕ} {nb:aa} {zs:W ℕ} {t:W J} (zi:(t.map J.tt).Nodup) (zf:∀ w ∈ t,e8 M q f w) (z2:p8 m0 f (k+3) nb.toNat pz t) (xd:n5 (f6 M) (g7 M) o nb.toNat ls zs (t.map J.tt).toFinset) (yc:zs.length<=k+3) (yl:t.map J.tt≠[o]):∃ (c:h5) (nb':aa),(if !nb||beq t.length (k+4) then c0 AB t=2^q.length - 1/\nb'=AB/\c ∈ l4 M (2^q.length - 1) (g6 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ l4 M (2^q.length - 1) (g6 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ x8 M (2^q.length - 1) (g6 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w)/\p8 m0 f (k+2) nb'.toNat c.pz c.ws/\n5 (f6 M) (g7 M) o nb'.toNat c.ls k3 (c.ws.map J.tt).toFinset:=by
 have ya:=o8 xd;cases zs with
 | nil=>obtain ⟨x,rfl,hx⟩:=W7 zi xd;exact absurd (by simp[hx]) yl
 | cons z k3 =>
  let y:=2^q.length - 1;let gd:=g6 f.length;have x4:∀ l < f.length,32<=d8 pz l:=(w6 f.length pz z2.1).mp (L1 u2 zi zf z2 ya yc);have hle':k3.length<=k+2:=by simp only[bc] at yc;omega
  have t3:∀ (nu_c:ℕ) (m:ac ℕ) (l3:j0 (f6 M) (g7 M) o nu_c k3 (insert z m))
    (chkT chkS:aa) (cls b0:ℕ) (g:W J),
    (g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m ->
    (chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2) ->
    ⟨cls,b0,g⟩ ∈ v8 y chkT chkS cls b0 g:=by
   intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold v8;cases chkT
   . simp only[ad,↓reduceIte];cases chkS
     . simp
     . simp[Cx hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]
   . simp[K8 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]
  have n:∀ d (nw x:J) (r:W J),c0 d (nw::x::r)=y->beq (lor (e6 d nw|||c0 d r) (e6 d x)) y=AC:=by
   intro d nw x r hc;rw[beq_eq,i4,<- hc,p4,p4];apply au;intro i;simp only[ar];cases (e6 d nw).testBit i<;>cases (c0 d r).testBit i<;>cases (e6 d x).testBit i<;>rfl
  rcases xd with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xv,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩ |
            ⟨yj,⟨A,m,⟨a_tt,rfl,hz⟩,zc,u3,hs,rfl⟩,k0⟩⟩
  . have l3:=o8 k0;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=q0 l3;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));have xu:b_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨wa,xm,rfl⟩:=ay.mp zd;obtain ⟨wb,xl,rfl⟩:=ay.mp xu;have ye:wa≠wb:=fun he=>xv (congrArg J.tt he)
    have go:∀ {d:aa} {nu_out:ℕ} {a b:J} {l0 l1 a1:W J},
      nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1))) ->
      (t.map J.tt).toFinset=({a.tt,b.tt}:ac ℕ) ∪ m->z ∈ f6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n5 (f6 M) (g7 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->c0 d g=y) ->
      ∃ c ∈ l4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p8 m0 f (k+2) nu_out c.pz c.ws/\n5 (f6 M) (g7 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 a1 xr za zz hz' xc s0 hcut_c;have b2:=o8 s0;let r:=l0++l1++a1
     have c3:t.Perm (a::b::r):=by
      rw[za];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BN;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by simpa[r,aN] using (BN (l₁:=l0++l1) (a:=b) (l₂:=a1))
      exact p1.trans (p2.cons a)
     have s1:((a::b::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=fun hm=>(bb.mp s1).1 (cc _ hm);have zn:b.tt ∉ r.map J.tt:=(bb.mp (bb.mp s1).2).1;have r0:(r.map J.tt).Nodup:=(bb.mp (bb.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(bb.mp s1).1 (by simp[he]);have xn:t.length=r.length+2:=by simpa using c3.length_eq
     have d2:=zf a (c3.mem_iff.mpr (by simp));have p0:=zf b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));have b1:=be.mp hz';have xt:x5 M z t=AC:=Lm b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xp:j2 ls a.tt b.tt z=AC:=pN ls a.tt b.tt z xc
     obtain ⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bd,bf] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)
     let nw:J:=f0 gd e a b;have v2:nw.tt=z:=by cases e<;>simp[nw,o0]
     have e3:e8 M q f nw:=by
      have yh:shiftRight gd 5=p3 f.length:=mB f.length;cases e<;>(simp only[nw,f0,ad,↓reduceIte,yh] at o0 ⊢;subst o0;first | exact pP d2 p0 | exact qE d2 p0)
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
       have ha':=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at ha' hb';simp only[g,c2,l2,bu,BV,bd,az,y2,v2];constructor
       . rintro (rfl | h)
         . exact inl rfl
         . try (rcases h with rfl | h;exact inr ha')
           try (rcases h with rfl | h;exact inr hb')
           exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv ha' | exact inr (inl rfl))
         by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩)))
     have zj:=kS (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (mA z2 xr) x4 s k1;have a2:p8 m0 f (k+2) nu_out b0 g:=zj.1;have e2:=zj.2.1;have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv r1,e1,bq ze];omega
     have c1:b0&&&gd=gd:=L1 u2 r1 a0 a2 (e1 ▸ b2) hle'
     have x2:d1&&&gd=gd:=by
      rw[w6 f.length d1 e2];intro l hl;have zr:=(w6 f.length b0 a2.1).mp c1 l hl;have e4:=p6 d2;have w0:=p6 p0
      have xw:∀ j < f.length,31<=d8 d1 j:=fun j hj=>by
       have hq:d8 d1 j+d8 nw.c j=d8 pz j+d8 (a.c&&&b.c) j:=(zj.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((p6 e3).2 j hj).1;omega
      have hsub_le:d8 b0 l<=d8 d1 l:=by
       cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2]
       . exact le_refl _
       . rw[(n6 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xw j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega
       . rw[(n6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega
       . have xa:=n6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xw j hj;have h2:=(e4.2 j hj).1;omega)
         have yi:=n6 f.length (d1 - a.c) b.c xa.1 w0.1 (fun j hj=>by rw[xa.2 j hj];have h1:=xw j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega)
         rw[yi.2 l hl,xa.2 l hl];omega
      omega
     have zq:c0 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d a1)=c0 d r:=by simp[r,C2,bg]
     have xz:⟨z,b0,g⟩ ∈ u4 M y gd d (k+3) t.length ls pz t a b (e6 d a) (e6 d b) (lor (lor 0 (c0 d l0)) (c0 d l1)) r a1 e:=by
      unfold u4;have hpor':j2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by cases e<;>simp only[↓reduceIte,ad] at o0 ⊢<;>simpa[i6,i4,<- o0] using xp
      have hfr':(if e then o6 M z t else o5 z t)=AC:=by cases e<;>simp only[↓reduceIte,ad];exact kX xt;exact lG xt
      have xb:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by
       have h1:=oC (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,Nat.and_zero])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e
       cases e<;>simpa[d1,nw,f0] using h1
      have zl:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',xb,zl,ah,ad,↓reduceIte];have xq:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by cases e<;>rfl
      have zv:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by cases e<;>rfl
      have zw:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by cases e<;>rfl
      have zu:lor (lor (lor (lor 0 (c0 d l0)) (c0 d l1)) (c0 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=e6 d nw|||c0 d r:=by
       rw[k2,i4,bh];cases e<;>cases d<;>rfl
      rw[xq,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],zu,k2,zw,zv]
      simp only[hfr',ah,ad,↓reduceIte,bk]
      have zp:∀ (x:J),g=nw::x::r->b0=d1 - x.c ->
        ⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (e6 d nw|||c0 d r) (e6 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||B5 y (c0 d r) nw.s0 nw.a0 x.s0 x.a0) then v8 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by
       intro x v1 z0;rw[v1] at r1 a0 e1 d3 zq;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have g8:=n d nw x r zq
       have yf:(!(d&&beq (succ t.length) (k+3))||B5 y (c0 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by
        cases yd:d&&beq (succ t.length) (k+3)
        . simp
        . simp only[ah,an];obtain ⟨rfl,h1⟩:=af.mp yd;have:=beq_eq.mp h1;exact mT hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
       rw[v1,z0];simp only[r2,y1,g8,yf,Bool.or_true,CA,↓reduceIte]
       exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1
        (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (af.mp h).2;simp;omega)
      cases c2:s<;>cases l2:k1
      . have v1:g=nw::r:=by simp[g,c2,l2]
        have z0:b0=d1:=by simp[b0,c2,l2]
        rw[v1] at r1 a0 e1 d3 zq;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have g8:beq (e6 d nw|||c0 d r) y=AC:=by simpa[beq_eq,p4] using zq
        have yg:(!(d&&beq t.length (k+3))||(beq (lor (c0 d r) nw.s0) y||beq (lor (c0 d r) nw.a0) y))=AC:=by
         cases yd:d&&beq t.length (k+3)
         . simp
         . simp only[ah,an];obtain ⟨rfl,h0⟩:=af.mp yd;have:=beq_eq.mp h0;exact mS hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)
        simp only[r2,g8,yg,CA,↓reduceIte]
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
       apply lI l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show f4 (l0.reverse++[]) l1.reverse a1=r from by simp[f4,r]]
       cases e;exact inl xz;exact inr xz
      rwa [<- za] at zy
     exact ⟨⟨z,b0,g⟩,zt,k3,hle',r1,a0,a2,e1 ▸ s0⟩
    have zg:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases zc with h0 | hm | yb;exact inl h0
     . simp only[bd,bf] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)
     . exact inr (inr (inr yb))
    have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n5 (f6 M) (g7 M) o nu_out z k3 (insert z m) ->
      (∀ g:W J,(g.map J.tt).Nodup->(∀ w ∈ g,e8 M q f w)->(g.map J.tt).toFinset=insert z m->c0 d g=y) ->
      ∃ c ∈ l4 M y gd d (k+3) t.length ls pz t t [] 0,
       ∃ k3,k3.length<=k+2/\(c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e8 M q f w) /\
        p8 m0 f (k+2) nu_out c.pz c.ws/\n5 (f6 M) (g7 M) o nu_out c.ls k3 (c.ws.map J.tt).toFinset:=fun xh xx xy=>by
     obtain ⟨l0,l1,a1,za | za⟩:=pC xm xl ye
     . exact go xh za hs hz zg xx xy
     . exact go xh za (by rw[hs,Finset.pair_comm]) (oU M wa.tt wb.tt ▸ hz) (by tauto) xx xy
    by_cases x3:(!nb||beq t.length (k+4))=AC
    . have xi:c0 AB t=y:=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;exact Db hp zf ya;simp at hnb0
       . exact K8 hp zi zf ya yc (beq_eq.mp zb)
      have h4:n5 (f6 M) (g7 M) o 0 z k3 (insert z m):=by
       rcases Bool.or_eq_true_iff.mp x3 with hnb0 | zb
       . cases nb;simpa using k0;simp at hnb0
       . have hlen_t:=beq_eq.mp zb
         have hwr:t.length<=m.card+2:=by
          rw[<- bx J.tt,<- bv zi,hs];have:=ca ({wa.tt,wb.tt}:ac ℕ) m;have:=cp wa.tt {wb.tt};simp at this;omega
         exact lA k0 (by rw[bq ze];omega)
      obtain ⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Db hp a0 (e1 ▸ o8 h4));exact ⟨c,AB,by simp[x3,xi,hc,y,gd],w1⟩
    . cases nb with
      | false=>simp at x3
      | true =>
       have xe:beq t.length (k+4)=AB:=by cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim
       obtain ⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>P9 hp a0 (e1 ▸ l3));exact ⟨c,AC,by simp[xe,hc,y,gd],w1⟩
  . cases nb with
    | false=>simp at yj
    | true =>
     have h4:n5 (f6 M) (g7 M) o 0 z k3 (insert z m):=by simpa using k0
     have x1:=o8 h4;have ze:z ∉ m:=fun hm=>u3 (hs ▸ br _ hm);have t2:=q0 x1;rw[bq ze] at t2;have zd:a_tt ∈ t.map J.tt:=az.mp (hs ▸ bs _ (by simp));obtain ⟨a,xj,rfl⟩:=ay.mp zd;have b1:=be.mp hz;have z1:z=M^^^a.tt:=bf.mp b1.1
     have xk:t.length<=k+3:=by
      rw[<- bx J.tt,<- bv zi,hs];have:=ca ({a.tt}:ac ℕ) m;rw[bL] at this;omega
     have xt:x5 M z t=AC:=Lm b1.2.1 b1.2.2 (fun hm=>u3 (az.mpr hm));have xo:I2 ls a.tt z=AC:=oY ls a.tt z (by rcases zc with h0 | hm | yb;exact inl h0;exact inr (inl (bf.mp hm));exact inr (inr yb));obtain ⟨l0,a1,za⟩:=BE xj;let r:=l0++a1;have c3:t.Perm (a::r):=by rw[za];exact BN
     have zo:((a::r).map J.tt).Nodup:=(c3.map J.tt).nodup_iff.mp zi;have u1:a.tt ∉ r.map J.tt:=(bb.mp zo).1;have r0:(r.map J.tt).Nodup:=(bb.mp zo).2;have xn:t.length=r.length+1:=by simpa using c3.length_eq
     have d2:=zf a xj;have o1:∀ w ∈ r,e8 M q f w:=fun w hw=>zf w (c3.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:e8 M q f nw:=by subst z1;exact pQ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2
     have y2:∀ v,v ∈ r.map J.tt<->v ∈ m/\v≠a.tt:=fun v=>by
      have zm:(t.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by ext x;simp[(c3.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ac ℕ) ∪ m:=by rw[<- zm,<- hs]
      simp only[bd,AZ,bf,az] at he;constructor
      . intro hv;have xs:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 xs) (fun hr=>⟨hr,xs⟩)
      . rintro ⟨hv,xs⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 xs) id
     let s:aa:=decide (a.tt ∈ m);have zj:=kY (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=zj.1;have e2:=zj.2.1;have m1:z ∉ r.map J.tt:=fun hm=>ze (y2 z |>.mp hm).1;have u:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he])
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
       have ha':=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at ha';simp only[g,c2,↓reduceIte,ad,bu,BV,bd,az,y2,nw];constructor
       . rintro (rfl | h);exact inl rfl;try rcases h with rfl | h
         all_goals first | exact inr ha' | exact inr h.1
       . rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv ha' | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩))
     have d3:g.length<=k+3:=by rw[<- bx J.tt,<- bv zh,e1,bq ze];omega
     have c1:b0&&&gd=gd:=L1 u2 zh a0 a2 (e1 ▸ x1) hle'
     have x2:(pz - a.c)&&&gd=gd:=by
      rw[w6 f.length (pz - a.c) e2];intro l hl;have zr:=(w6 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ad] at zr
      . exact zr
      . have e4:=p6 d2;have xa:=n6 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(zj.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega)
        rw[xa.2 l hl] at zr;omega
     have zk:c0 AB g=y:=Db hp a0 (e1 ▸ x1);have k2:lor (lor 0 (c0 AB l0)) (c0 AB a1)=c0 AB r:=by simp[r,C2]
     have yk:⟨z,b0,g⟩ ∈ M3 M y gd (k+3) t.length ls pz t a (lor 0 (c0 AB l0)) r a1:=by
      unfold M3
      simp only[show I2 ls a.tt (xor M a.tt)=AC from by simpa[x9,<- z1] using xo,
       show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,
       show x5 M (xor M a.tt) t=AC from by simpa[x9,<- z1] using xt,
       ah,ad,↓reduceIte,bk]
      rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw from by simp[nw,z1],
        show lor (lor (lor 0 (c0 AB l0)) (c0 AB a1)) a.a0=e6 AB nw|||c0 AB r from by rw[k2,i4,bh];rfl,
        show xor M a.tt=z from z1.symm]
      cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ad] at d3 c1 zk ⊢
      . left;simp[ble_eq.mpr xk,show beq (e6 AB nw|||c0 AB r) y=AC from by simpa[beq_eq,p4] using zk]
      . right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have g8:beq (lor (e6 AB nw|||c0 AB r) a.s0) y=AC:=n AB nw a r zk;simp only[r2,y1,g8,CA,↓reduceIte,BW];rfl
     have xg:⟨z,b0,g⟩ ∈ x8 M y gd (k+3) t.length ls pz t t [] 0:=by
      have zy:⟨z,b0,g⟩ ∈ x8 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=mY l0 [] 0 a1 _ (by simpa[r] using yk)
      rwa [<- za] at zy
     have xf:beq t.length (k+4)=AB:=A8 (by omega);exact ⟨⟨z,b0,g⟩,AB,by simp[xf,xg,y,gd],k3,hle',zh,a0,a2,e1 ▸ h4⟩
lemma Lb {M target:ℕ} {avM_fn:ℕ->ac ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} (c1:target≠0) (b2:target≠M) (hp:∀ pq ∈ pairs,M.testBit pq.1=AC/\target.testBit pq.1=AC/\M.testBit pq.2=AC/\target.testBit pq.2=AB) (a0:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1/\1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W J),(i.map J.tt).Nodup->(∀ w ∈ i,e8 M pairs lanes w)->p8 avM_fn lanes k r.toNat pz i->n5 (f6 M) (g7 M) target r.toNat ls zs (i.map J.tt).toFinset->zs.length<=k->l8 M target (M^^^target) (2^pairs.length - 1) (g6 lanes.length) k r ls pz i=AC:=by
 intro k;induction k with
 | zero =>
  intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain ⟨x,rfl,hx⟩:=W7 e d;cases r<;>simp[l8,y8,Lz,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro r ls pz zs i e _ _ d f;cases r
   . unfold l8 y8;simp only[ad,↓reduceIte];exact Dc e (o8 d) f
   . unfold l8 y8;simp only[↓reduceIte];exact Dc e (o8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro r ls pz zs i e o _ d f;cases r
    . unfold l8 y8;simp only[ad,↓reduceIte];exact Kx e (fun w hw=>(o w hw).sub) c1 b2 (o8 d) f
    . unfold l8 y8;simp only[↓reduceIte];exact Kx e (fun w hw=>(o w hw).sub) c1 b2 (o8 d) f
   | succ k =>
    intro r ls pz zs i e o m d f
    have s:i.length<=k+4:=by
     have hc:=q0 (o8 d);rw[bv e,bx] at hc;omega
    have q:∀ l < lanes.length,32<=d8 pz l :=
     (w6 lanes.length pz m.1).mp (L1 a0 e o m (o8 d) f)
    apply nC (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k r ⟨ls,pz,i⟩
     e o m.1 q s
    rw[ae];by_cases hg:i.map J.tt=[target]
    . left;simp[Lz,hg]
    . right;obtain ⟨c,d1,j,a2,y,b0,t,h,g⟩:=oF hp a0 e o m d f hg;unfold v9;simp only[z5];by_cases v:(!r||beq i.length (k+4))=AC
      . simp only[v,↓reduceIte] at j ⊢;obtain ⟨z,rfl,b1⟩:=j;have a1:beq (c0 AB i) (2^pairs.length - 1)=AC:=beq_eq.mpr z;simp only[a1,↓reduceIte,AP,bn,bt];exact ⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
      . simp only[v,ad,↓reduceIte,ap,AP,bn,ae,bt] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩
        . left;exact ⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩
        . right;exact ⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩
def C6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*C6 tt rest
def C7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*C7 tt rest
lemma lQ (e:ℕ) (c:W (ℕ×ℕ)):R4 (C6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by
 induction c with
 | nil=>exact ⟨by simp[C6],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C6;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q3];simp only[BB]
     have i:((if beq (land e p.1) 0 then 1 else 0)+64*C6 e d) % 64 =
       (if beq (land e p.1) 0 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i6] using j
    | succ l =>
     rw[q2]
     have m:((if beq (land e p.1) 0 then 1 else 0)+64*C6 e d)/64 =
       C6 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma lR (e:ℕ) (c:W (ℕ×ℕ)):R4 (C7 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by
 induction c with
 | nil=>exact ⟨by simp[C7],fun l g=>by simp at g⟩
 | cons p d h =>
  unfold C7;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l g=>?_⟩
  . simp only[bc,ch,ci];have:=h.1;omega
  . cases l with
    | zero =>
     rw[q3];simp only[BB]
     have i:((if beq (land e p.1) p.1 then 1 else 0)+64*C7 e d) % 64 =
       (if beq (land e p.1) p.1 then 1 else 0):=by omega
     rw[i];refine ⟨f,fun j=>?_⟩;simpa[beq_eq,i6] using j
    | succ l =>
     rw[q2]
     have m:((if beq (land e p.1) p.1 then 1 else 0)+64*C7 e d)/64 =
       C7 e d:=by omega
     rw[m];simpa[BC] using h.2 l (cw g)
lemma R0 {M:ℕ} {f:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {g:W J} (p:∀ w ∈ g,e8 M f c w) (h:g.length<=63):g2 g < 64^c.length/\∀ l < c.length,d8 (g2 g) l=i5 g l/\i5 g l<=g.length:=by
 induction g with
 | nil=>exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g2,i5,Z0],by simp[i5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,e8 M f c x:=fun x r=>p x (cc _ r);have ⟨n,k⟩:=q o (by simp only[bc] at h;omega);have e:=p6 m
  have j:=Cv c.length w.c (g2 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[bc] at h;omega)
  refine ⟨j.1,fun l i=>?_⟩
  change d8 (w.c+g2 d) l=d8 w.c l+i5 d l /\
   d8 w.c l+i5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j1:ℕ:=36
def c9:ℕ:=68719476735
def i3:ℕ:=31911624865
lemma oX:c9=2^j1 - 1:=by decide +kernel
lemma E6 (r:ℕ):c9.testBit r=decide (r < j1):=by rw[oX,aw]
def Mg:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def qM (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def D1:W (W aa):=Mg.map qM
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def P0 (M:ℕ):ac ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ l6 (f6 M) (g7 M) (i3&&&M) k 1 (P0 M)
def M8 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (u6 e w.tt)&&beq w.hi (u5 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (C6 w.tt d)&&beq w.b (C7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (p3 d.length) w.c)
def P1 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=u6 e w
 let hi:=u5 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=C6 w d
 let b:=C7 w d
 let c:=lor a b
 let nc:=xor (p3 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w8 xs d else w8 xs (x::d)
lemma Y9 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:J} (h:M8 M d c w=AC):e8 M d c w:=by
 unfold M8 at h;simp only[ag,ce,beq_eq,i6,i4,x9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact lQ w.tt c
 . rw[p];exact lR w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AB)]
def h7 (J:W (W aa)) (i:ℕ):ℕ:=A0 (J.map fun w=>w.getD i AB)
lemma nT (J:W (W aa)) (i r:ℕ):(J.map fun w=>w.getD i AB).getD r AB=(J.getD r []).getD i AB:=by simp only[cq,BY];cases J[r]?<;>simp
lemma y7 (J:W (W aa)) (i r:ℕ):(h7 J i).testBit r=(J.getD r []).getD i AB:=by rw[h7,Dw,nT]
lemma Ec {J:W (W aa)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by simp only[cq,cr h,Option.getD_some];exact bz h
lemma Eb {J:W (W aa)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by simp[BH h]
lemma nV {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i AB=w.getD i AB:=by
 simp only[step,cq];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BH (by simp;omega),BH (by omega)]
lemma nU {w:W aa} {g:Gate}:(step w g).getD w.length AB=g.op.eval (g.inputs.map fun i=>w.getD i AB):=by simp[step]
lemma Lw (J:W (W aa)) (g:Gate) (r:ℕ):(J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cq,BY];by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Em {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):h7 (J.map (fun w=>step w g)) i=h7 J i:=by
 apply au;intro r;rw[y7,y7,Lw];by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[nV (by rw[c _ (Ec h)];exact d)]
 . simp only[h,↓reduceIte];rw[Eb (cs h)]
lemma oH {J:W (W aa)} {L:ℕ} (c:∀ w ∈ J,w.length=L) {i:ℕ} (d:L<=i):h7 J i=0:=by
 apply au;intro r;rw[y7,cj];by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Ec h)];exact d)
 . rw[Eb (cs h)];rfl
lemma pF {J:W (W aa)} (hN:J.length=j1) (i r:ℕ) (hr:j1<=r):(h7 J i).testBit r=AB:=by rw[y7,Eb (by omega)];rfl
lemma Me {x:ℕ} (c:∀ r,j1<=r->x.testBit r=AB):x&&&c9=x:=by apply au;intro r;rw[aq,E6];by_cases h:r < j1<;>simp[h];exact c r (cs h)
lemma Mi {x:ℕ} (c:∀ r,j1<=r->x.testBit r=AB):x|||c9=c9:=by apply au;intro r;rw[ar,E6];by_cases h:r < j1<;>simp[h];exact c r (cs h)
def Ep (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma C9 {J:W (W aa)} {L:ℕ} (d:∀ w ∈ J,w.length=L) (e:J.length=j1) (g:Gate) (z:ℕ) (c:∀ r,(r < j1->z.testBit r=g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AB))/\(j1<=r->z.testBit r=AB)):h7 (J.map (fun w=>step w g)) L=z:=by
 apply au;intro r;rw[y7,Lw];by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=nU (w:=J.getD r []) (g:=g);rw[d _ (Ec h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Mk:GateOp->aa
 | GateOp.not=>AC
 | _=>AB
def z4 (gs:W Gate):ℕ:=(gs.filter fun g=>Mk g.op).length
lemma kQ (C:Circuit):z4 C.gates=PEqualNP.NotBracket.notCount C:=by unfold z4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma oJ {J:W (W aa)} {L:ℕ} (t:∀ w ∈ J,w.length=L) (o:J.length=j1) (av:ac ℕ) (c:∀ i,j3 c9 av (h7 J i)) (g:Gate) (hg:Ep g):∃ z,(j3 c9 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f6 c9 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ g7 c9 a))/\h7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=pF o;have s:∀ r,j1<=r->c9.testBit r=AB:=fun r f=>by rw[E6];simp;omega
 have hmk':∀ r,r < j1->c9.testBit r=AC:=fun r f=>by rw[E6];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),C9 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),C9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),C9 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i,inl (c i),C9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y7,GateOp.eval],m i r⟩
  . refine ⟨h7 J i,inl (c i),C9 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y7,GateOp.eval],m i r⟩
  . refine ⟨c9^^^h7 J i,?_,C9 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y7,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨h7 J i&&&h7 J j,?_,C9 t o _ _ ?_⟩
    . by_cases e:h7 J i&&&h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i&&&h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bj,Me (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Me (m i)];exact c i
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,cg];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y7,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨h7 J i|||h7 J j,?_,C9 t o _ _ ?_⟩
    . by_cases e:h7 J i|||h7 J j=0
      . exact inl (inl e)
      . by_cases d:h7 J i|||h7 J j=c9
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,Nat.zero_or];exact c j
          . rw[b0,bh,Mi (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,co];exact c i
            . rw[a0,Mi (m i)] at d;exact absurd rfl d
            . by_cases he:h7 J i=h7 J j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,be.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y7,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨c9^^^h7 J i,?_,C9 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:c9^^^h7 J i=0
        . exact inl (inl e)
        . by_cases d:c9^^^h7 J i=c9
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,h7 J i,l,be.mpr ⟨cx _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,y7,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def R8 (gs:W Gate) (J:W (W aa)):W (W aa):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma oO (c:W Gate):∀ J,R8 c J=J.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro J;simp[R8]
 | cons g c d=>intro J;show R8 c (J.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma oP (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Ep g)
  (m:tgt≠0) (l:tgt≠c9) :
  ∀ (L:ℕ) (J:W (W aa)) (av:ac ℕ),(∀ w ∈ J,w.length=L)->J.length=j1 ->
   (∀ i,j3 c9 av (h7 J i))->∀ o,h7 (R8 gs J) o=tgt ->
   l6 (f6 c9) (g7 c9) tgt gs.length (z4 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=oJ hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ay.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j1:=by simp[hN]
  have e:z4 gs<=z4 (g::gs):=by
   unfold z4;rw[BL];split_ifs<;>simp
  rw[bc];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j3 c9 av (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Em hl g hi];exact d i
    exact inl (H0 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j3 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Em hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     H0 (ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j3 c9 (insert z av) (h7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cb _ _))
     . rw[Em hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AQ hm))
    have hnc_succ:z4 (g::gs)=z4 gs+1:=by
     unfold z4;rw[BL,ite_eq_left (by simp[Mk,j])];simp
    have h:z4 (g::gs) - 1=z4 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (cc _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma qF:D1.length=j1:=by decide +kernel
lemma Mj:∀ w ∈ D1,w.length=12:=by decide +kernel
lemma Le:i3≠0/\i3≠c9/\i3&&&c9=i3:=by decide +kernel
lemma pI:(AH 12).all (fun i=>let x:=h7 D1 i
 beq x 0||beq x c9||(a5.map (fun u=>land u c9)).contains x)=AC:=by decide +kernel
def Y5 (i j w:Nat):Nat:=V8 (CD 2 i) fun pi=>V8 (CD 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q9l (i j w:Nat):Y5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Y5;rw[Eu,Eu,Ag,Ag];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma mG (i j w k:Nat):(Y5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q9l];by_cases e:i=j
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
def m7:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Y5 i j (m7 xs w)
def Dn:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Dn xs)
lemma P8 (c:W (Nat×Nat)) (w k:Nat):(m7 c w).testBit k=w.testBit (Dn c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (mG i j _ k).trans (e _)
lemma mD (c:W (Nat×Nat)):Function.Injective (m7 c):=by intro x y d;apply au;intro k;obtain ⟨j,rfl⟩:=(Dn c).surjective k;simpa only[P8] using congrArg (fun z:Nat=>z.testBit j) d
lemma mC (c:W (Nat×Nat)) (a b:Nat):m7 c (a&&&b)=m7 c a&&&m7 c b:=by apply au;intro j;simp only[P8,aq]
lemma mP (c:W (Nat×Nat)) (a b:Nat):m7 c (a|||b)=m7 c a|||m7 c b:=by apply au;intro j;simp only[P8,ar]
lemma mE (c:W (Nat×Nat)) (a b:Nat):m7 c (a^^^b)=m7 c a^^^m7 c b:=by apply au;intro j;simp only[P8,ax]
lemma lS (c:W (Nat×Nat)):m7 c 0=0:=by apply au;intro j;simp[P8]
lemma Kk (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ac Nat):l6 (f6 m) (g7 m) g k nu s->l6 (f6 (m7 i m)) (g7 (m7 i m)) (m7 i g) k nu (s.image (m7 i)):=by
 let f:=m7 i;have t:Function.Injective f:=mD i;have z0:f 0=0:=lS i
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
      . exact bd.mpr (inl (mC i a b))
      . rcases bf.mp h with rfl;exact bd.mpr (inr (bf.mpr (mP i a b)))
    . simpa only[Finset.image_insert] using p nu _ n
  . obtain ⟨c,o⟩:=be.mp q
    refine inr (inr ⟨l,f a,AU f r,f z,be.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bf.mp c with rfl;exact bf.mpr (mE i m a)
    . simpa only[Finset.image_insert] using p (nu - 1) _ n
def m4 (M:ℕ) (A:W ℕ):ac ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (f6 M) (g7 M) (i3&&&M) k 1 (m4 M A)
def F0:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::F0 xs (am/2) else F0 xs (am/2)
def B (am:ℕ):W ℕ:=F0 a5 am
lemma lV {M k:ℕ} (h:d4 M k):U M a5 k:=h
lemma Ky {M k:ℕ} (h:U M a5 k):d4 M k:=h
lemma oR {M:ℕ} {A d:W ℕ} (h:∀ a ∈ A,a ∈ d):m4 M A ⊆ m4 M d:=by intro x c;simp only[m4,be,az,ay] at c ⊢;obtain ⟨⟨a,e,rfl⟩,g,f⟩:=c;exact ⟨⟨a,h a e,rfl⟩,g,f⟩
lemma Kl {M k:ℕ} {A c:W ℕ} (h:∀ a ∈ A,a ∈ c) (e:U M c k):U M A k :=
 fun d=>e (L5 d (oR h))
lemma lK {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (e:U M c k):U M A k :=
 Kl (fun a d=>bp.mp (bo.mp h a d)) e
lemma Y4 (L:W ℕ):∀ (d a:ℕ),a ∈ F0 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[F0] at c
 | cons x xs e =>
  intro d a c;simp only[F0] at c;split_ifs at c
  . rcases aF.mp c with rfl | f
    . exact aF.mpr (inl rfl)
    . exact aF.mpr (inr (e _ _ f))
  . exact aF.mpr (inr (e _ _ c))
lemma kR (c:ℕ) {M k:ℕ} (h:d4 M k):U M (B c) k :=
 Kl (fun a d=>Y4 a5 c a d) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ac ℕ),zs.length<=K->S ⊆ m4 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n5 (f6 M) (g7 M) (i3&&&M) 1 0 zs S
lemma Cp {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=mK g;exact h e S d i (fun _ f=>nomatch f) c
lemma nB (w:ℕ) {M K:ℕ} {A s e:W ℕ} (y:A.all (fun a=>a==w||s.contains a)=AC) (h1:a4 M s K e) (z:a4 M A K (w::e)):a4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aF.mp t with rfl | i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[m4,be,az,ay] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bo.mp y a v;simp only[ae,beq_iff_eq,bp] at p;rcases p with rfl | g
   . exact absurd m o
   . exact g
def S3 (M:ℕ) (d:W ℕ) (l:W J):aa:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=w3 M d (AH j1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w8 raw []).map (P1 e f)
def C5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):aa :=
 let g:=w3 M d (AH j1)
 beq (land M c9) M &&
 beq d (land i3 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g6 e.length) &&
 beq j (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i3 p.1) 0&&!beq (land i3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (M8 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=w3 M d (AH j1)
 beq (land M c9) M &&
 beq d (land i3 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g6 e.length) &&
 beq i (m2 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i3 p.1) 0&&!beq (land i3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j9 (M d f g:ℕ):aa :=
 let e:=w3 M d (AH j1)
 beq (land M c9) M &&
 beq d (land i3 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b3 (M e f K:ℕ) (d:W (ℕ×ℕ)):aa :=
 beq e (g6 d.length) &&
 beq f (m2 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i3 p.1) 0&&!beq (land i3 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b4 {M c d j f g K:ℕ} {e:W (ℕ×ℕ)} (h:j9 M c d j=AC) (i:b3 M f g K e=AC):d6 M c d j f g K e=AC:=by unfold d6;unfold j9 at h;unfold b3 at i;simp only[ag] at h i ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩,i.1.1.1⟩,i.1.1.2⟩,i.1.2⟩,i.2⟩
lemma mV (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W J) (A:W ℕ):C5 M c f i g h K e d A=(d6 M c f i g h K e&&decide (d.map J.tt).Nodup&&d.all (M8 M (w3 M c (AH j1)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map J.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ls:∀ (d c:W ℕ) (y:ℕ),y ∈ w8 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[w8]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=AC
  . have g:x ∈ c:=bp.mp e;rw[w8,ite_eq_left e,f,aF];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[w8,ite_eq_right e,f,aF,aF];tauto
lemma mW:∀ (d c:W ℕ),c.Nodup->(w8 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[w8];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=AC
  . rw[w8,ite_eq_left e];exact f c h
  . rw[w8,ite_eq_right e];exact f _ (bb.mpr ⟨fun g=>e (bp.mpr g),h⟩)
lemma qK (c d:W (ℕ×ℕ)) (w:ℕ):(P1 c d w).tt=w:=rfl
lemma oK (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (P1 c d)).map J.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bu,e,qK]
lemma Ma (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(m6 M c d A).map J.tt=w8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 oK _ _ _
lemma oI {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=AB) (f:beq y M=AB):M8 M c d (P1 c d y)=AC:=by unfold M8 P1;simp only[e,g,f,ai,Nat.beq_refl,ao]
lemma Lx {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:J} (e:w ∈ m6 M c d A):∃ x ∈ A,w=P1 (w3 M c (AH j1)) d (land x M)/\beq (land x M) 0=AB/\beq (land x M) M=AB:=by
 simp only[m6,ay] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Ls _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bw,ay,ag,
  ce] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Dm {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:d6 M c e i f g K d=AC):C5 M c e i f g K d (m6 M c d A) A=AC:=by
 rw[mV,h,aj];simp only[ag,decide_eq_true_eq,bo];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ma];exact mW _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Lx l;exact oI (by rw[i6,i6,bi,cg]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((m6 M c d A).map J.tt).contains (land x M))=AC
   rw[Ma];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[an];apply bp.mpr;apply (Ls _ _ _).mpr;left;simp only[bw,ay,ag,ce];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Lx l;exact bp.mpr (ay.mpr ⟨x,j,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=oS d c
lemma lU {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bp.mp (bo.mp e r l))) g
lemma kI {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):a4 M A K d:=by intro zs S e f _ c;exact h (L5 (Y6 (Kg (o8 c)) e (le_refl 1)) f)
lemma Lr {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W J} {A k0:W ℕ} (h2:C5 M c p0 k1 m o K d z A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>S3 M k0 l&&B4 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ n5 (f6 M) (g7 M) c 1 0 zs (l.map J.tt).toFinset):a4 M A K k0:=by
 unfold C5 at h2
 simp only[ag,ce,beq_eq,ble_eq,i6,x9,
  decide_eq_true_eq,bo,ae,bp] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=w3 M c (AH j1)
 have v:∀ pq ∈ g,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Dp M c (AH j1)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=i3&&&p.1:=by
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
  Y9 (zb w (bw.mp hw).1)
 have e4:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[m4,be,az,ay] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ay.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':n5 (f6 M) (g7 M) c 1 0 zs (l.map J.tt).toFinset:=e4 ▸ o0;have htr':=o8 hpor'
 have h3:l.length<=K+1:=by
  have:=q0 htr';rw[bv b0,bx] at this;omega
 have t2:=X0 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=R0 i (by omega)
 have b1:=n6 d.length (m2 K d) (g2 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cq,cr e];exact bz e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:p8 (fun M'=>m4 M' A) d K 1 (o - g2 l) l:=by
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
 have g8:(o - g2 l)&&&m=m:=by
  rw[l2];exact L1 (avM_fn:=fun M'=>m4 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=AB:=by
  cases hl:l
  . exfalso;have h1:=P9 v i htr';rw[hl,z3] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < j1,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra k;push Not at k;apply z1;apply au;intro b;rw[cj];by_cases h4:b < j1
      . by_cases a0:M.testBit b=AC
        . exact cz.mpr (k b h4 a0)
        . have s1:M.testBit b=AB:=cz.mpr a0;rw[j,aq,s1,bm]
      . have a0:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,E6] at this;simp[h4] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) c3;rw[aq,E6] at this;simp[h4] at this;exact this
        rw[j,aq,a0,bm]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Df,Q9,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:B4 k1 m o K l=AC:=by
  unfold B4;simp only[zi,ai,aj,ag,ble_eq,beq_eq,i6];refine ⟨⟨⟨h3,g8⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ai];exact P9 v i htr'
    . simp only[ah];exact K8 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Cx v b0 i htr' t h
    . rfl
 have k2:S3 M k0 l=AC:=by
  simp only[S3,bo,i6,bp];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact az.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>S3 M k0 l&&B4 k1 m o K l) :=
  bw.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma lC {M c b1 e1 m g K:ℕ} {d:W (ℕ×ℕ)} {e:W J} {A:W ℕ} (h4:C5 M c b1 e1 m g K d e A=AC) (hL:∀ p ∈ d,U p.1 A (p.2 - 1)) (k2:B4 e1 m g K e=AC->!l8 M c b1 e1 m K AC 0 (sub g (g2 e)) e=AC):a4 M A K A:=by
 unfold C5 at h4
 simp only[ag,ce,beq_eq,ble_eq,i6,x9,
  decide_eq_true_eq,bo,ae,bp] at h4
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d2,s⟩,o0⟩,m1⟩,l0⟩,h3⟩,d1⟩,l1⟩,hK15⟩,d3⟩,
  k⟩,zc⟩,c1⟩,za⟩:=h4
 have t2:c≠0:=fun he=>by simp[he] at o0
 have g8:c≠M:=fun he=>by simp[he] at m1
 let r:=w3 M c (AH j1)
 have o:∀ pq ∈ r,M.testBit pq.1=AC/\c.testBit pq.1=AC /\
   M.testBit pq.2=AC/\c.testBit pq.2=AB:=Dp M c (AH j1)
 have t:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (c&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,s1⟩,s0⟩,o1⟩,_⟩:=d3 p hp
  have a2:c&&&p.1=i3&&&p.1:=by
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
 have j:∀ w ∈ e,e8 M r d w:=fun w hw=>Y9 (zc w hw)
 have p1:(e.map J.tt).toFinset=S:=by
  rw[<- p2];ext x;simp only[l,az,ay,bw,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro r2;have e2:=l2 r2;simp only[m4,be,az,ay] at e2;rcases e2 with ⟨⟨u,a0,rfl⟩,w1,w0⟩;rcases c1 u a0 with (h0 | h1) | v
    . exact absurd h0 w1
    . exact absurd h1 w0
    . obtain ⟨w,m0,e3⟩:=ay.mp v;exact ⟨w,⟨m0,e3.symm ▸ r2⟩,e3⟩
 have hpor':n5 (f6 M) (g7 M) c 1 0 zs (e.map J.tt).toFinset:=p1 ▸ l3;have htr':=o8 hpor'
 have k0:e.length<=K+1:=by
  have:=q0 htr';rw[bv k,bx] at this;omega
 have r1:=X0 K d (by omega)
  (fun p hp=>⟨(z p hp).1,by have:=(z p hp).2;omega⟩)
 have e4:=R0 j (by omega)
 have b0:=n6 d.length (m2 K d) (g2 e) r1.1 e4.1 (fun i f=>by
  have v:d.getD i (0,0) ∈ d:=by
   rw[cq,cr f];exact bz f
  have:=z _ v;rw[r1.2 i f,(e4.2 i f).1];have:=(e4.2 i f).2;omega)
 have c3:p8 (fun v2=>m4 v2 A) d K 1 (g - g2 e) e:=by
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
 have r0:(g - g2 e)&&&m=m:=by
  rw[d1];exact L1 (avM_fn:=fun v2=>m4 v2 A) t k j c3 htr' y
 have zd:e.isEmpty=AB:=by
  cases hl:e
  . exfalso;have h1:=P9 o j htr';rw[hl,z3] at h1
    have k3:0 < r.length:=by
     have u2:∃ b < j1,M.testBit b=AC/\c.testBit b=AC:=by
      by_contra zb;push Not at zb;apply t2;apply au;intro b;rw[cj];by_cases k1:b < j1
      . by_cases a1:M.testBit b=AC
        . exact cz.mpr (zb b k1 a1)
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,E6] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     have u3:∃ b < j1,M.testBit b=AC/\c.testBit b=AB:=by
      by_contra zb;push Not at zb;apply g8;apply au;intro b;by_cases k1:b < j1
      . by_cases a1:M.testBit b=AC
        . have x3:c.testBit b=AC:=by
           cases h:c.testBit b
           . exact absurd h (zb b k1 a1)
           . rfl
          rw[x3,a1]
        . have p0:M.testBit b=AB:=cz.mpr a1;rw[s,aq,p0,bm]
      . have a1:M.testBit b=AB:=by
         have:=congrArg (fun n=>n.testBit b) d2;rw[aq,E6] at this;simp[k1] at this;exact this
        rw[s,aq,a1,bm]
     obtain ⟨p,o1,z1,z0⟩:=u2;obtain ⟨q,y2,y1,x4⟩:=u3
     have v:(p,q) ∈ r:=by
      simp only[r,Df,Q9,BK,ay,bw,List.mem_range,
       ag,ce]
      exact ⟨p,⟨o1,z1,z0⟩,q,⟨y2,y1,x4⟩,rfl⟩
     exact List.length_pos_of_mem v
    have hpow:1 < 2^r.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have z2:B4 e1 m g K e=AC:=by
  unfold B4;simp only[zd,ai,aj,ag,ble_eq,beq_eq,i6];refine ⟨⟨⟨k0,r0⟩,?_⟩,?_⟩
  . rw[h3];cases v1:beq e.length (K+1)
    . simp only[ai];exact P9 o j htr'
    . simp only[ah];exact K8 o k j htr' y (beq_eq.mp v1)
  . split_ifs with h
    . rw[h3];exact Cx o k j htr' y h
    . rfl
 have h1:=Lb (avM_fn:=fun v2=>m4 v2 A) t2 g8 o t K AC 0
  (g - g2 e) zs e k j c3 hpor' y
 rw[<- l0,<- h3,<- d1] at h1;have h2:=k2 z2;change !l8 M c b1 e1 m K AC 0 (g - g2 e) e=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma E2 {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d6 M c e i f g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:([⟨0,sub g (g2 (m6 M c d A)),m6 M c d A⟩]:W h5).all (fun s=>!l8 M c e i f K AC s.ls s.pz s.ws)=AC):a4 M A K A :=
 lC (Dm j) l (fun _=>by simpa using h)
lemma lF {K m:ℕ} (d:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (h:a4 c9 (B m) K (B m)) (g:W ℕ) (l:g.length<=K):¬ n5 (f6 c9) (g7 c9) i3 1 0 g (B m).toFinset:=by
 have c {x:ℕ} (e:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have f:=bo.mp d x (Y4 a5 m x e);simpa[ag,i6,and_assoc] using f
 have j:i3&&&c9=i3:=Le.2.2;rw[<- j];apply h g (B m).toFinset l
 . intro x e;have i:=az.mp e;have f:=c i;exact be.mpr ⟨az.mpr (ay.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact az.mpr e
lemma a9 {M k:ℕ} {A c:W ℕ} (h:A.all (fun a=>c.contains a)=AC) (d:U M c k):U M A k:=lK h d
lemma a8 (c:ℕ) {M k:ℕ} (h:d4 M k):U M (B c) k:=kR c h
lemma b9 {M k:ℕ} (h:d4 M k):U M a5 k:=h
lemma d9 {M k:ℕ} (h:U M a5 k):d4 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A d c:W ℕ} (e:A.all (fun a=>a==w||d.contains a)=AC) (g:a4 M d K c) (f:a4 M A K (w::c)):a4 M A K c:=nB w e g f
lemma c4 {M K:ℕ} {A d c:W ℕ} (e:c.all (fun r=>d.contains r)=AC) (h:a4 M A K c):a4 M A K d:=lU e h
lemma D3 {M K:ℕ} {A:W ℕ} (c:W ℕ) (h:U M A K):a4 M A K c:=kI c h
lemma i9 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):U M A K:=Cp h
lemma O {a b:aa} (h:(a&&b)=AC):a=AC:=(ag a b ▸ h).1
lemma N {a b:aa} (h:(a&&b)=AC):b=AC:=(ag a b ▸ h).2
lemma H {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):a=AC:=O (O (O h))
lemma F {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):b=AC:=N (O (O h))
lemma G {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):c=AC:=N (O h)
lemma I {a b c d:aa} (h:(((a&&b)&&c)&&d)=AC):d=AC:=N h
def Ac (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ka {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Ac M A<->x ∈ m4 M A:=by
 simp only[Ac,m4,bw,ay,be,az,
  ag,ce,i6]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cz.mpr (fun h=>e (beq_eq.mp h)),cz.mpr (fun h=>d (beq_eq.mp h))⟩
def Z (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Z (n/4096)
def V (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):aa:=beq (m7 xs M) M'&&beq (m7 xs (land i3 M)) (land i3 M')&&(Ac M A).all (fun x=>(Ac M' A').contains (m7 xs x))
lemma a3 {e:W (ℕ×ℕ)} {M f k:ℕ} {A g:W ℕ} (c:V e M f A g=AC) (h:U f g k):U M A k:=by unfold V at c;simp only[ag,beq_eq,i6,bo,bp] at c;obtain ⟨⟨o,m⟩,d⟩:=c;intro l;have hb':=Kk e M (i3&&&M) k 1 (m4 M A) l;rw[o,m] at hb';apply h;apply L5 hb';intro y i;obtain ⟨x,j,rfl⟩:=Finset.mem_image.mp i;exact Ka.mp (d x (Ka.mpr j))
lemma Dj:∀ (c:W ℕ) (m:ℕ),c.Nodup->(F0 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[bb] at e
  unfold F0
  split_ifs
  . rw[bb]
    exact ⟨fun d=>e.1 (Y4 c (m/2) x d),Dj c (m/2) e.2⟩
  . exact Dj c (m/2) e.2
def h9 (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub c9) M_sub&&!beq (land i3 M_sub) 0&&!beq (land i3 M_sub) M_sub&&ble K ((A.filter (fun u=>h6 M_sub u)).length+K_sub)
lemma i1 {M_sub K_sub K m:ℕ} (s:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (c3:a5.Nodup) (c:h9 M_sub K_sub K (B m)=AC) (hL:U M_sub (B m) K_sub):a4 c9 (B m) K (B m):=by
 unfold h9 at c;simp only[ag,ce,beq_eq,ble_eq,i6] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:i3&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:i3&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:i3&&&c9=i3:=Le.2.2
 have e {x:ℕ} (hx:x ∈ B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bo.mp s x (Y4 a5 m x hx);simpa[ag,i6,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[m4,be,az,ay] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact az.mpr o
  . intro hx;have o:=az.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=o8 l
 have g:∀ t ∈ (B m).toFinset,j3 M_sub (m4 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have o:=az.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=Kb j c2 c1 zs 1 (B m).toFinset (m4 M_sub (B m)) b2 g;have v:(B m).Nodup:=Dj a5 m c3
 have f:((B m).toFinset.filter (fun w=>h6 M_sub w=AC)) =
   ((B m).filter (fun w=>h6 M_sub w)).toFinset:=by
  ext x;simp
 have y:((B m).toFinset.filter (fun w=>h6 M_sub w=AC)).card =
   ((B m).filter (fun w=>h6 M_sub w)).length:=by
  rw[f,bv (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (Y6 d1 d (le_refl 1))
def M0 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W h5
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W h5) []
    (let l:=f.reverse
     AA (motive:=fun _=>W h5) [] [⟨0,pz,l⟩]
      (AA
       (AA AC (l5 e l) (beq len K))
       (beq (c0 AB l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AD (motive:=fun _=>W h5) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W h5)
       (AA (motive:=fun _=>W h5) []
        (M0 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W h5) []
       (V8 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W h5) []
         (V8 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W h5) []
           (M0 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def x0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W h5:=M0 h e K g M d (M9 AC d) 0 f 0 []
lemma oG (d c:W J):g2 (d++c)=g2 d+g2 c:=by
 induction d with
 | nil=>simp[g2]
 | cons w e ih=>change w.c+g2 (e++c)=(w.c+g2 e)+g2 c;omega
lemma Cq {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W J} (f:∀ w ∈ g,e8 M c e w) (r:ℕ) (j:c.length<=r):(c0 d g).testBit r=AB:=by
 rw[n4];simp only[BG];intro w h;have i:=Mc (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=AC);rw[(f w h).hs0,aq,i,bm];decide
 . change ¬ (w.s1.testBit r=AC);rw[i];decide
lemma Kj {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W J} (f:∀ w ∈ g,e8 M c e w) (h:c0 AB g=2^c.length - 1):c0 AC g=2^c.length - 1:=by
 apply au;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,n4,bt] at o;obtain ⟨w,j,d⟩:=o;rw[n4,bt];refine ⟨w,j,?_⟩;change w.s0.testBit r=AC at d;rw[(f w j).hs0,aq,ag] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Cq f r i,aw];simp[l]
lemma Jx {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W J} (i:p.Sublist f) (h:∀ w ∈ l,e8 M c d w) (g:∀ w ∈ f,e8 M c d w) (e:c0 AC (l++p)=2^c.length - 1):lor (c0 AC l) (c0 AC f)=2^c.length - 1:=by
 apply au;intro r;change ((c0 AC l)|||(c0 AC f)).testBit r=_;rw[ar];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=AC:=by rw[aw];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,C2,ar,ae] at t;rcases t with z | v
   . rw[z,al]
   . rw[n4,bt] at v;obtain ⟨w,y,o⟩:=v
     have m:(c0 AC f).testBit r=AC:=by
      rw[n4,bt];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Cq h r j,Cq g r j,aw];simp[q]
lemma lO {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W J} (m:∀ w ∈ p,e8 M l c w) (s:∀ w ∈ q,e8 M l c w) (v:(p++q).length<=K+1) (hg:(m2 K c - g2 (p++q))&&&g6 c.length=g6 c.length):(m2 K c - g2 p)&&&g6 c.length=g6 c.length:=by
 have y:=X0 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,e8 M l c w:=fun w hw=>by
  rcases bk.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=R0 o (by omega);have i:=R0 m (by simp at v;omega)
 have h:=n6 c.length (m2 K c) (g2 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=n6 c.length (m2 K c) (g2 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cq,cr d];exact bz d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[w6 c.length _ h.1] at hg;rw[w6 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:i5 p e<=i5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[i5]
  | cons w ws ih=>simp only[cd,i5];exact Nat.add_le_add_left ih _
 omega
lemma Jy {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W J),l2.Sublist s->((c.reverse++s).map J.tt).Nodup->(∀ w ∈ c.reverse++s,e8 M d lanes w)->S3 M c3 (c.reverse++l2)=AC->B4 (2^d.length - 1) (g6 lanes.length) (m2 K lanes) K (c.reverse++l2)=AC->(⟨0,m2 K lanes - g2 (c.reverse++l2),c.reverse++l2⟩:h5) ∈ M0 (2^d.length - 1) (g6 lanes.length) K c3 M s (M9 AC s) c.length (m2 K lanes - g2 c.reverse) (c0 AC c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AK] at t v ⊢;unfold B4 at v;simp only[ag,ce,ble_eq,beq_eq,i6] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=AC:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:c0 AC c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kj t l
  unfold M0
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
  change (⟨0,m2 K lanes - g2 c.reverse,c.reverse⟩:h5) ∈
   AA (motive:=fun _=>W h5) [] [⟨0,m2 K lanes - g2 c.reverse,c.reverse⟩]
    (AA
     (AA AC (l5 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (c0 AB c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,e8 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:e8 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,e8 M d lanes x:=fun x hx=>t x (BJ _ (cc _ hx))
  have k1:∀ x ∈ c.reverse++l2,e8 M d lanes x:=fun x hx=>by
   rcases bk.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold B4 at h;simp only[ag,ce,ble_eq,beq_eq,i6] at h
  have m:c0 AC (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Kj k1 l
  rw[oE AC (w::s)];unfold M0;simp only[bk];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=AB:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bt.mp e1;have f:=bo.mp b2 r k2;rw[bp] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[BD,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bu,bb] at h4;rw[BD,bk] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map J.tt hsub').subset c2)
   have j:lor (c0 AC c.reverse) (c0 AC s)=2^d.length - 1 :=
    Jx hsub' g i m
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
   have d3:g2 (w::c).reverse=g2 c.reverse+w.c:=by
    rw[ba,oG];change g2 c.reverse+(w.c+0)=_;omega
   have e2:sub (m2 K lanes - g2 c.reverse) w.c =
     m2 K lanes - g2 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,e8 M d lanes x:=fun x hx=>by
    rw[ba,bk,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,e8 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(m2 K lanes - g2 (w::c).reverse)&&&g6 lanes.length =
     g6 lanes.length:=by
    apply lO o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (c0 AC c.reverse) w.s1=c0 AC (w::c).reverse:=by
    rw[ba,C2];change (c0 AC c.reverse)|||w.s1=(c0 AC c.reverse)|||(w.s1|||0);simp
   have j:lor (c0 AC (w::c).reverse) (c0 AC s)=2^d.length - 1:=by
    apply Jx hsub' o i;rw[q];exact m
   simp only[y,i7,↓reduceIte,Eu,e2,i6,a2,Nat.beq_refl,b0,j]
   have hnd':(((w::c).reverse++s).map J.tt).Nodup:=by
    simpa[ba,aN] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,e8 M d lanes x:=by
    simpa[ba,aN] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma mQ {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W J} {A k2:W ℕ} (b2:C5 M d a2 c2 j f K c m A=AC) (hL:∀ p ∈ c,U p.1 A (p.2 - 1)) (k1:(x0 c2 j f K k2 M m).all (fun s=>!l8 M d a2 c2 j K AC s.ls s.pz s.ws)=AC):a4 M A K k2:=by
 have m1:=b2;unfold C5 at b2
 simp only[ag,ce,beq_eq,ble_eq,i6,x9,
  decide_eq_true_eq,bo,ae,bp] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=w3 M d (AH j1)
 have h3:∀ pq ∈ a1,M.testBit pq.1=AC/\d.testBit pq.1=AC /\
   M.testBit pq.2=AC/\d.testBit pq.2=AB:=Dp M d (AH j1)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (f6 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (m4 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=i3&&&p.1:=by
   rw[l1,bi,bj M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,e8 M a1 c w:=fun w hw=>Y9 (x w hw);apply Lr m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bw.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=ag _ _ ▸ e2
 have c1:(⟨0,f - g2 l,l⟩:h5) ∈ x0 c2 j f K k2 M m:=by
  unfold x0;rw[d3,r,t]
  have h1:=Jy p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[g2,c0] using h1
 have c3:∀ w ∈ l,e8 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map J.tt).Nodup:=k.sublist (i.map J.tt);have htr':=o8 d2
 have p1:l.length<=K+1:=by
  have:=q0 htr';rw[bv e1,bx] at this;omega
 have o0:=X0 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=R0 c3 (by omega)
 have z:=n6 c.length (m2 K c) (g2 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:p8 (fun t2=>m4 t2 A) c K 1 (f - g2 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cq,cr e];exact bz e
  have g8:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,m4 (c.getD g (0,0)).1 A,by omega,cy _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ay.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,bi,bj M _,g8.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (be.mpr ⟨az.mpr (ay.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Lb (avM_fn:=fun t2=>m4 t2 A) s0 r2 h3 o K AC 0
  (f - g2 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bo.mp k1 ⟨0,f - g2 l,l⟩ c1;change !l8 M d a2 c2 j K AC 0 (f - g2 l) l=AC at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b7 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A j:W ℕ} (l:d6 M c f i e g K d=AC) (m:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(x0 i e g K j M (m6 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):a4 M A K j :=
 mQ (Dm l) m h
lemma d7 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (j:d6 M c f i e g K d=AC) (l:∀ p ∈ d,U p.1 A (p.2 - 1)) (h:(x0 i e g K [] M (m6 M c d A)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):U M A K :=
 Cp (b7 j l h)
lemma n8 {M c f i e g K:ℕ} {d:W (ℕ×ℕ)} (j:d6 M c f i e g K d=AC) (m:∀ p ∈ d,d4 p.1 (p.2 - 1)) (h:(x0 i e g K [] M (m6 M c d a5)).all (fun s=>!l8 M c f i e K AC s.ls s.pz s.ws)=AC):d4 M K :=
 Ky (d7 j (fun p l=>lV (m p l)) h)
abbrev B2 (cell target ngoal m60 guard k:ℕ) (s:h5):aa :=
 !l8 cell target ngoal m60 guard k AC s.ls s.pz s.ws
abbrev Eo (cell target ngoal m60 guard k:ℕ) (q:aa×h5):aa :=
 !l8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a7 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):aa :=
 (x0 M60 GD BI K req M (m6 M T L A)).all (B2 M T NG M60 GD K)
lemma oB {K v t:ℕ} {g:W ℕ} (b0:d6 c9 i3 t v 0 0 K []=AC) (y:a5.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=AC) (a2:(x0 v 0 0 K [] c9 (m6 c9 i3 [] a5)).all (fun s=>g.any (fun m=>s.ws.map J.tt==B m))=AC) (a1:∀ m ∈ g,a4 c9 (B m) K (B m)):d4 c9 K:=by
 have c:=Dm (A:=a5) b0;have a0:=c;unfold C5 at c
 simp only[ag,ce,beq_eq,ble_eq,i6,x9,
  decide_eq_true_eq,bo,ae,bp] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=w3 c9 i3 (AH j1)
 have i:∀ w ∈ m6 c9 i3 [] a5,e8 c9 r [] w :=
  fun w hw=>Y9 (k w hw)
 apply Ky;apply Cp;apply Lr a0 a6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bw.mp hl;have p:l.Sublist (m6 c9 i3 [] a5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=ag _ _ ▸ j
 have f:(⟨0,0 - g2 l,l⟩:h5) ∈
   x0 v 0 0 K [] c9 (m6 c9 i3 [] a5):=by
  unfold x0
  have h1:=Jy (lanes:=[]) b1 (fun _ h=>by cases h)
   (m6 c9 i3 [] a5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g6,m2] using z)
  rw[q];simpa[g2,c0,g6,m2] using h1
 have h:=bo.mp a2 ⟨0,0 - g2 l,l⟩ f;obtain ⟨m,hm,he⟩:=bt.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact lF y (a1 m hm) zs hz hp
abbrev da:=[(11980845,9)]
abbrev db:=[(766955565,10)]
abbrev dc:=[(48330362925,10)]
abbrev dd:=[(158118,8)]
abbrev de:=[(766771245,9)]
abbrev df:=[(29451093696,10)]
abbrev dg:=[(25087968704,10)]
abbrev dh:=[(25087967255,10)]
abbrev di:=[(57797509173,9)]
abbrev dj:=[(53687094450,8)]
abbrev dk:=[(23997187456,9)]
abbrev dl:=[(903086133,9)]
abbrev dm:=[(637692326,9)]
abbrev dn:=[(10226151,9)]
abbrev dp:=B 2047
abbrev dq:=B 3839
abbrev dr:=B 4091
abbrev ds:=B 3071
abbrev dt:=B 3583
abbrev du:=B 4087
abbrev dv:=B 4031
abbrev dw:=B 4063
abbrev dx:=B 4079
abbrev dy:=B 3967
abbrev dz:=B 4094
abbrev ea:=B 4093
abbrev eb:=B 3039
abbrev ec:=B 2043
abbrev ed:=B 3063
abbrev ee:=B 3551
abbrev ef:=B 3070
abbrev eg:=B 3055
abbrev eh:=B 3579
abbrev ei:=B 3069
abbrev ej:=B 3067
abbrev ek:=B 3999
abbrev el:=B 3838
abbrev em:=B 4023
abbrev en:=B 3831
abbrev eo:=B 3807
abbrev ep:=B 2031
abbrev er:=B 4027
abbrev es:=B 3575
abbrev et:=B 3963
abbrev eu:=B 2039
abbrev ev:=B 3835
abbrev ew:=B 3959
abbrev ex:=B 3567
abbrev ey:=B 2046
abbrev ez:=B 3582
abbrev fa:=B 3951
abbrev fb:=B 4015
abbrev fc:=B 3581
abbrev fd:=B 3935
abbrev fe:=B 3837
abbrev ff:=B 3823
abbrev fg:=B 2045
abbrev fh:=B 2015
abbrev fi:=B 4029
abbrev fj:=B 4030
abbrev fk:=B 3966
abbrev fl:=67645734912
abbrev fm:=1056964608
abbrev fo:=8726282760
abbrev fp:=16515072
abbrev fq:=34905131040
abbrev fr:=17452565520
abbrev fs:=2181570690
abbrev ft:=1090785345
abbrev fu:=4363141380
abbrev fv:=0x7fffffffffffffff
abbrev fw:=0xfffffffffffffffffffffffff
abbrev fx:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fy:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fz:=0x7ffffffffffffffffffffffff
abbrev ga:=258048
abbrev gb:=0x820820820820820
abbrev gc:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gf:=33814218688
abbrev gg:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gh:=66537902141
abbrev gi:=48330362925
abbrev gj:=0x20820820820
abbrev gk:=0xffffffffffffffff
abbrev gl:=654473703
abbrev gm:=0xffffffffffffffffffffffffffffffffffff
abbrev gn:=57811402805
abbrev gp:=0x20820820
abbrev gq:=0xffffffffffffffffffffffffffffffffff
abbrev gr:=67662512127
abbrev gu:=47256174636
abbrev gv:=766955565
abbrev gw:=0xffffffffffffffffffffffff
abbrev gx:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gy:=0x820820820
abbrev gz:=801042479
abbrev ia:=0x7ffffffff
abbrev ib:=0x20820820820820
abbrev ic:=63366479611
abbrev ie:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ig:=0x7ffffffffffffffffffffff
abbrev ii:=32723437440
abbrev ij:=65514491965
abbrev ik:=59992968695
abbrev il:=64356335355
abbrev im:=64356335296
abbrev ip:=23628088704
abbrev iq:=664537575
abbrev ir:=68719476672
abbrev it:=54525955200
abbrev iu:=33294251968
abbrev iv:=0xfffffffffffffff
abbrev iw:=56706990132
abbrev ix:=54525955250
abbrev iy:=25087968704
abbrev iz:=29451093696
abbrev ja:=56922427445
abbrev jb:=33294251999
abbrev jc:=613416996
abbrev jd:=0x3fffffffffffffffffffffffffffffffffffff
abbrev je:=67628691390
abbrev jf:=42530404839
abbrev jg:=57982283190
abbrev jh:=0x820820
abbrev ji:=55848206388
abbrev jj:=53448278016
abbrev jk:=32723558430
abbrev jl:=0x820820820820
abbrev jm:=801045487
abbrev jn:=59992968640
abbrev jo:=33814216735
abbrev jp:=23991420288
abbrev jq:=20406076608
abbrev jr:=0xfffffffff
abbrev js:=57797509173
abbrev jt:=54525952050
abbrev ju:=31911624865
abbrev jv:=0x20820820820820820820820820820820820820820820
abbrev jw:=0x20820820820820820820820820820
abbrev jx:=61218459705
abbrev jy:=58888031670
abbrev jz:=52613349425
abbrev kc:=31374704768
abbrev kd:=16361718720
abbrev ke:=11998593728
abbrev kf:=12516335
abbrev kg:=10915881
abbrev kh:=800852975
abbrev ki:=55834787892
abbrev kj:=53435433009
abbrev kk:=34659831836
abbrev kl:=31878070305
abbrev km:=2439513920
abbrev kn:=11534380
abbrev ko:=0x20820
abbrev kp:=56706990080
abbrev kq:=15036056448
abbrev kr:=60129771576
abbrev ks:=53687094400
abbrev kt:=46182173419
abbrev ku:=44722028585
abbrev kv:=11995710144
abbrev kx:=0x79a6d259055088e50e84e70c44a5c98c81c54c47c2640
abbrev ky:=39728599077
abbrev kz:=20724842496
abbrev la:=0x7fffffffffffff
abbrev lc:=55616471091
abbrev ld:=53687094450
abbrev lf:=47994372140
abbrev lg:=36807851870
abbrev lh:=25087967255
abbrev li:=903086133
abbrev lj:=119275968
abbrev lk:=3461133
abbrev ll:=62174760960
abbrev lm:=61218459648
abbrev ln:=44711280681
abbrev lp:=36522639198
abbrev lq:=34370359308
abbrev lr:=31139872929
abbrev lu:=13960003617
abbrev lv:=11980845
abbrev lw:=11814044352
abbrev lx:=9699365
abbrev ly:=801045440
abbrev lz:=698781696
abbrev ma:=630607909
abbrev mb:=0xfffffffffffffffffffffffffffffffffff
abbrev md:=0xfffff
abbrev me:=0xffffffff
abbrev mf:=0x7fffffffffffffffffffffffffffffffff
abbrev mg:=3461120
abbrev mh:=57811402752
abbrev mi:=54774205683
abbrev mj:=34657533972
abbrev ml:=28998219456
abbrev mm:=23153868833
abbrev mn:=773111841
abbrev mo:=739557409
abbrev mq:=637550753
abbrev mr:=630456357
abbrev ms:=187478016
abbrev mt:=664535079
abbrev mu:=62174527545
abbrev mv:=56720621620
abbrev mw:=11998593024
abbrev mx:=11714604
abbrev my:=9663713289
abbrev mz:=620908581
abbrev nd:=604127268
abbrev nf:=511182720
abbrev ng:=187433664
abbrev nh:=16922950
abbrev ni:=119275520
abbrev nj:=63250345600
abbrev nl:=59992965175
abbrev nm:=56922213749
abbrev nn:=56922210357
abbrev np:=54539059250
abbrev nq:=36522638938
abbrev nr:=31139872801
abbrev ns:=26843840673
abbrev nt:=23997187456
abbrev nv:=23187423393
abbrev nx:=0x820820820820820820820820820
abbrev ny:=9850917
abbrev nz:=9666072576
abbrev oa:=9177315
abbrev ob:=1331205
abbrev oc:=187478720
abbrev od:=7633633728
abbrev oe:=7516221895
abbrev og:=65446871100
abbrev oh:=64440483900
abbrev oi:=59070221815
abbrev oj:=56720624896
abbrev ok:=54525952000
abbrev ol:=45108169386
abbrev oo:=40349204517
abbrev oq:=36805545302
abbrev os:=32723435520
abbrev ot:=27930638
abbrev ou:=27917395584
abbrev ov:=20401095891
abbrev ow:=16361717760
abbrev ox:=0x7545516ce485303602
abbrev oy:=906194358
abbrev oz:=834928640
abbrev pa:=766771245
abbrev pb:=732871360
abbrev pc:=698781737
abbrev pd:=391906752
abbrev pe:=255651855
abbrev pf:=119304647
abbrev pg:=0xffffffffffffff
abbrev ph:=9817030656
abbrev pk:=1073741760
abbrev pl:=838864050
abbrev pm:=637692326
abbrev pn:=630607872
abbrev po:=620910949
abbrev pp:=596379840
abbrev pr:=58888031616
abbrev ps:=57996217782
abbrev pt:=57811406144
abbrev pu:=570427554
abbrev pv:=53700201650
abbrev pw:=53687091250
abbrev px:=44722028544
abbrev py:=44711448617
abbrev ra:=36807851840
abbrev rb:=36807851610
abbrev rc:=36807851584
abbrev rd:=35987128353
abbrev re:=34374619164
abbrev rf:=31911624832
abbrev rg:=30300700800
abbrev rh:=27548483745
abbrev ri:=27548483712
abbrev rj:=25087967232
abbrev rk:=23997186070
abbrev rl:=23991418880
abbrev rm:=16110121935
abbrev rn:=11814089408
abbrev ro:=102236544
abbrev rp:=0xfffffffffffffffffffff
abbrev rq:=7720989
abbrev rr:=27398156
abbrev rs:=973319866
abbrev rt:=773111969
abbrev ru:=7516221888
abbrev rv:=732695275
abbrev rx:=664697280
abbrev ry:=6543114624
abbrev rz:=587204835
abbrev sc:=477103872
abbrev sd:=357826581
abbrev se:=2422736640
abbrev sf:=117469191
abbrev sg:=7722816
abbrev sh:=3994560
abbrev si:=0x3ffff
abbrev sj:=63250108090
abbrev sk:=62277267130
abbrev sn:=62159585337
abbrev so:=61083746360
abbrev sp:=52344913968
abbrev sq:=46892321472
abbrev sr:=42530245095
abbrev ss:=40349356069
abbrev su:=36791070494
abbrev sv:=36524144966
abbrev sw:=31139872897
abbrev sx:=31139872896
abbrev sy:=30837620896
abbrev s2:=28353601562
abbrev s3:=28353496704
abbrev s4:=24696157655
abbrev s5:=11995710155
abbrev s6:=10905191040
abbrev s7:=773111936
abbrev s8:=664694823
abbrev s9:=638845089
abbrev ta:=119275527
abbrev tb:=117469639
abbrev tc:=6006259873
abbrev td:=2154379102
abbrev te:=2154379072
abbrev tf:=11451115
abbrev tg:=10226151
abbrev th:=0x8526087c87878076876475845447024c22422818805006c0
abbrev ti:=9853285
abbrev tj:=7190208
abbrev tk:=65446871040
abbrev tm:=64340865083
abbrev tn:=58902187392
abbrev tp:=58888028214
abbrev tq:=56720621568
abbrev tr:=52626197617
abbrev ts:=51539610672
abbrev tu:=44023582761
abbrev tv:=41876093415
abbrev tw:=39258685476
abbrev tx:=38664142884
abbrev ty:=3728256
abbrev tz:=36805545280
abbrev ua:=36775660562
abbrev ub:=36507430166
abbrev uc:=31374704641
abbrev ud:=30300749824
abbrev ue:=28360312448
abbrev uf:=28360310784
abbrev ug:=27011580032
abbrev uh:=23622411648
abbrev ui:=23187423360
abbrev uj:=22650552448
abbrev uk:=21480079380
abbrev ul:=21474853024
abbrev um:=19327354002
abbrev uo:=1864128
abbrev uq:=17750294688
abbrev ur:=15270937472
abbrev ut:=11995709451
abbrev uu:=0x69975971830a1c53858051842c23427c22014418c1880
abbrev uv:=0x25a28a25a258628e39659259669a6a28a24a288e89a5
abbrev uw:=906194304
abbrev ux:=766955520
abbrev uy:=732868651
abbrev uz:=688033833
abbrev va:=596379875
abbrev vb:=587348195
abbrev vc:=562298913
abbrev vd:=357827904
abbrev ve:=25692486
abbrev vf:=167813760
abbrev vg:=15974460
abbrev vh:=119275975
abbrev vi:=10385895
abbrev vj:=0x3fffffffffffff
abbrev vk:=3993615
abbrev vl:=2439513664
abbrev vm:=2439512094
abbrev vn:=2437416256
abbrev vo:=2422808606
abbrev vp:=1864135
abbrev vq:=1056698240
abbrev vr:=0x8546cf48f68e78e60c5c98c84461c54c37c2640
abbrev vs:=0x85448f6cf78e68e60c5c98c84461c54c37c2640
abbrev vt:=67628437376
abbrev vu:=66588503998
abbrev vv:=65446874880
abbrev vw:=63265549952
abbrev vx:=63250345658
abbrev vy:=61218463296
abbrev vz:=61069295616
abbrev wc:=58902183990
abbrev wd:=55629843648
abbrev we:=52626395185
abbrev wf:=52344916992
abbrev wg:=49085153280
abbrev wh:=46892321515
abbrev wi:=44711280640
abbrev wj:=44023414825
abbrev wk:=40802191744
abbrev wl:=40358903808
abbrev wm:=35995779072
abbrev wn:=28360417280
abbrev wo:=27933518
abbrev wp:=24702186967
abbrev wq:=22554169365
abbrev wr:=15036055566
abbrev wt:=13962104845
abbrev wu:=11995709440
abbrev wv:=11811205824
abbrev ww:=11451072
abbrev wx:=11156302
abbrev wy:=0x8df81e5d3512645404704302602441380680
abbrev wz:=0x89b6857854855447036028c25c2740800500
abbrev xb:=0x8996857854854c46028c25c2701740800500
abbrev xc:=9963942
abbrev xd:=9701733
abbrev xe:=886050100
abbrev xf:=7989120
abbrev xg:=7456512
abbrev xh:=671252520
abbrev xi:=664697319
abbrev xj:=637550752
abbrev xk:=630610240
abbrev xl:=630458725
abbrev xm:=630458688
abbrev xn:=630456320
abbrev xo:=221511680
abbrev xp:=1056698302
abbrev xq:=1039650877
abbrev xr:=8255424
abbrev xt:=1835463
abbrev xu:=14110773
abbrev xv:=1360033
abbrev xw:=12249984
abbrev xx:=10383399
abbrev xy:=0x9e79a69a79e79e78a59659618a18a6
abbrev xz:=0x8df7591c52842c1
abbrev ya:=0x820820820820820820820820820820
abbrev yc:=0x25a68869a69a679a59249238e38a1
abbrev yd:=0x229e79e79e79659e69659638a2963
abbrev ye:=973319808
abbrev yf:=956534841
abbrev yg:=920128950
abbrev yh:=855641331
abbrev yi:=637692288
abbrev yj:=596377635
abbrev yk:=562434048
abbrev yl:=155686
abbrev ym:=151589
abbrev yn:=117440967
abbrev yo:=100688256
abbrev yp:=67662508095
abbrev yq:=66572251070
abbrev yr:=66537905984
abbrev yu:=65514495808
abbrev yv:=65514491904
abbrev yw:=65447120640
abbrev yx:=63250341946
abbrev yy:=62159818809
abbrev yz:=59070447095
abbrev za:=58902187446
abbrev zb:=56706993408
abbrev zd:=55834574900
abbrev ze:=55629843699
abbrev zf:=55629840435
abbrev zg:=54760836339
abbrev zi:=52613550129
abbrev zj:=51552190512
abbrev zk:=49085340480
abbrev zm:=48330178605
abbrev zn:=46903593664
abbrev zo:=46892497643
abbrev zp:=46892318763
abbrev zq:=46171077355
abbrev zr:=44034330624
abbrev zu:=44034162729
abbrev zv:=40349204480
abbrev zw:=39728447525
abbrev zx:=36805541910
abbrev zy:=36775660822
abbrev zz:=36775660544
abbrev F2:=36520332630
abbrev L0:=36518234698
abbrev L3:=34644951060
abbrev L8:=34374619160
abbrev St:=34374619136
abbrev aa0:=34372522004
abbrev aa1:=34370224140
abbrev aa2:=33814216704
abbrev aa3:=33294250015
abbrev aa4:=31632654336
abbrev aa5:=31139872768
abbrev aa6:=30804017152
abbrev aa7:=29451204288
abbrev aa8:=28991139867
abbrev aa9:=28353601536
abbrev ab0:=28353495040
abbrev ab1:=26850201600
abbrev ab2:=26843840545
abbrev ab3:=26843840512
abbrev ab4:=25081939415
abbrev ab5:=24702186944
abbrev ab6:=23628087296
abbrev ab7:=23187423265
abbrev ab8:=23153868800
abbrev ab9:=23152558113
abbrev ac0:=22549905441
abbrev ac1:=22549889185
abbrev ac2:=22112370848
abbrev ac3:=21475885056
abbrev ac4:=20719861779
abbrev ac5:=19634061312
abbrev ac6:=17750294656
abbrev ac7:=17179869344
abbrev ac8:=16361717775
abbrev ac9:=16110060495
abbrev ad0:=14194835584
abbrev ad1:=13624148000
abbrev ad2:=11995754496
abbrev ad3:=11814088704
abbrev ad4:=10740040320
abbrev ad5:=10737418890
abbrev ad6:=0x9e79259a69a69a69a68a38e38e4
abbrev ad7:=0x9a18618639638648a69a69a69a6
abbrev ad8:=0x8e38e38a2
abbrev ad9:=0x8df7595d3
abbrev ae0:=0x85b8198d85075c64852435434c2
abbrev ae1:=0x79a5958548946d21035c38c2740
abbrev ae2:=9584676
abbrev ae3:=3670912
abbrev ae4:=3461952
abbrev ae5:=9663938721
abbrev ae6:=85196805
abbrev ae7:=798912
abbrev ae8:=7516193223
abbrev ae9:=3272343552
abbrev af0:=224694
abbrev af1:=2166883136
abbrev af2:=180268
abbrev af3:=16510910
abbrev af4:=14159286
abbrev af5:=1073741823
abbrev af6:=1073737791
abbrev af7:=1056694334
abbrev af8:=1039654781
abbrev af9:=1039654720
abbrev ag0:=1022611200
abbrev ag1:=1005567739
abbrev ag2:=1005567680
abbrev ag3:=1005563963
abbrev ag4:=0x8d78147d3792
abbrev ag5:=0x6da3ce2480c2
abbrev ag6:=0x6d97188d77d589244b30a3c7
abbrev ag7:=0x5d55128453c58c3443302800
abbrev ag8:=0x238e3861
abbrev ag9:=954433536
abbrev ah0:=939757056
abbrev ah1:=920128896
abbrev ah2:=889409589
abbrev ah3:=886046772
abbrev ah4:=869007411
abbrev ah5:=773062817
abbrev ah6:=766958400
abbrev ah7:=749914880
abbrev ah8:=739295232
abbrev ah9:=704938112
abbrev ai0:=704938017
abbrev ai1:=687865897
abbrev ai2:=637689894
abbrev ai3:=637536678
abbrev ai4:=620759397
abbrev ai5:=605306880
abbrev ai6:=605290529
abbrev ai7:=605028384
abbrev ai8:=596520995
abbrev ai9:=562300992
abbrev aj0:=511305600
abbrev aj1:=443025024
abbrev aj2:=391905303
abbrev aj3:=374867328
abbrev aj4:=300629824
abbrev aj5:=221511693
abbrev aj6:=184594443
abbrev aj7:=184550091
abbrev aj8:=101990529
abbrev aj9:=0x8a18df5955d31c5283202
abbrev ak0:=0x8a181e595512745703602
abbrev ak1:=0x8a08605d155050f1020c2
abbrev ak2:=0x79d7dc81a8998d8101140
abbrev ak3:=0x75a2c85055435c24c1480
abbrev ak4:=9853248
abbrev ak5:=9439524
abbrev ak6:=8255455
abbrev ak7:=5506389
abbrev ak8:=1573254
abbrev ak9:=0x7ffffffffffffffffff
lemma i0:a5.all (fun x=>(Nat.land x c9==x)&&(x != 0)&&(x != c9))=AC:=by decide +kernel
lemma i2:a5.Nodup:=by decide +kernel
abbrev kC:List (ℕ×ℕ):=[]
abbrev kD:List (ℕ×ℕ):=[]
abbrev kE:List (ℕ×ℕ):=[]
abbrev iL:=[(sp,4),(tw,5),(kp,5)]
abbrev iM:=[(wj,5),(wi,5)]
abbrev iN:=[(px,7),(9814671369,5),(ph,5),(wi,5),(wj,5),(ln,8),(wm,4),(rd,5)]
abbrev iO:List (ℕ×ℕ):=[]
abbrev iP:List (ℕ×ℕ):=[]
abbrev iQ:=[(ks,5),(ok,5)]
abbrev iR:=[(pw,5)]
abbrev iS:=[(ks,5),(oa,7),(ov,7),(jq,7),(ld,8)]
abbrev iT:=[(kt,11)]
abbrev iU:=[(rl,5),(ok,5),(kp,5),(it,7)]
abbrev iV:List (ℕ×ℕ):=[]
abbrev iW:=[(jt,7),(ac4,6),(jz,5),(pw,5),(sp,4)]
abbrev iX:=[(ob,5),(119304199,9),(29127,8),(vh,9),(83886405,5)]
abbrev iY:=[(11998638784,11)]
abbrev iZ:=[(aa7,12)]
abbrev jA:=[(11995755211,11)]
abbrev jB:List (ℕ×ℕ):=[]
abbrev jC:List (ℕ×ℕ):=[]
abbrev jD:=[(iw,7),(kp,5),(zj,5),(52357496832,5),(uk,4)]
abbrev jE:=[(zj,5),(ts,5),(18258068544,4)]
abbrev jF:List (ℕ×ℕ):=[]
abbrev jG:=[(xm,5),(pn,6)]
abbrev jH:=[(we,7),(kg,6),(nz,5),(my,5),(zu,6)]
abbrev Qf:=[(ad2,6),(vz,6),(aa9,6),(721596459,9),(102425,5),(aa8,8),(yx,9),(my,5),(172074,5),(61203517497,9)]
abbrev Qg:=[(tm,12)]
abbrev Qh:=[(zp,10)]
abbrev Qi:=[(py,10)]
abbrev Qj:=[(sp,4)]
abbrev Qk:=[(rz,6),(pp,6),(oa,6),(yj,6)]
abbrev Ql:=dd
abbrev Qm:=[(pu,5),(nd,5)]
abbrev Qn:=dm
abbrev Qo:=dd
abbrev Qp:List (ℕ×ℕ):=[]
abbrev Qq:=[(rz,6),(pl,5)]
abbrev Qr:=[(pu,5),(rz,6),(mz,6),(vb,7),(po,7),(nd,5),(yl,5)]
abbrev Qs:=[(kv,7),(wu,5),(s6,5),(45097159296,5),(wi,5)]
abbrev Qt:=[(pr,9)]
abbrev Qu:=[(jt,7),(it,7),(um,5),(ts,5),(wf,5)]
abbrev Qv:=[(ix,9)]
abbrev Qw:=[(pl,5),(yo,5),(158080,5),(nd,5),(yl,5)]
abbrev Qx:=[(37580966115,6),(lw,6),(wj,5),(ad5,5),(ad4,5),(42949675560,5)]
abbrev Qy:=[(jt,6)]
abbrev Qz:=[(ue,7),(27924211328,7),(61083975680,7),(wn,7),(nj,9)]
abbrev Ra:=[(nz,5),(ml,9),(ke,8),(vz,6),(ad2,6),(46892497600,9),(pb,9),(29451202560,9),(vw,10),(62174764608,10)]
abbrev Rb:=[(ks,5),(ok,5),(wf,5)]
abbrev Rc:=[(ki,8)]
abbrev Rd:=[(40802191782,8)]
abbrev Re:=dd
abbrev Rf:=dd
abbrev Rg:=[(ks,5),(pw,5)]
abbrev Rh:=[(ki,7),(53687299250,7),(zd,5),(yl,5),(40802189350,5)]
abbrev Ri:=[(ae2,4),(ob,5),(ae6,5),(nd,5),(jc,5),(ny,7),(mz,7)]
abbrev Rj:=[(sj,10),(py,9),(ke,8),(s5,8),(rs,9),(tf,10),(ml,9),(29444124699,9),(ll,9),(im,12)]
abbrev Rk:=[(ae9,5),(ry,5),(ni,5),(od,7),(lj,7),(kz,8),(nt,9)]
abbrev Rl:List (ℕ×ℕ):=[]
abbrev Rm:=[(ah3,6)]
abbrev Rn:=[(mz,7)]
abbrev Ro:=[(lc,8),(ah4,8),(kz,7),(jj,7),(38168166435,7),(ac5,5),(ae9,5),(sp,4),(wm,4)]
abbrev Rp:=[(gu,7),(jc,5),(tw,5)]
abbrev Rq:=[(so,8),(lf,8),(iw,7),(ji,7),(jc,5),(tw,5),(gu,7),(kn,5),(kp,5)]
abbrev Rr:=[(rl,5),(li,9),(ah4,8),(zf,10),(jj,7),(tp,9),(lh,10)]
abbrev Rs:=[(mg,5),(ob,5)]
abbrev Rt:=[(kq,7),(ab0,5),(19332072576,5),(s3,8),(jp,8),(ad4,5),(ry,5),(ip,7),(27917289088,5)]
abbrev Ru:=[(mv,9),(jj,8),(oo,8),(oz,5)]
abbrev Rv:=[(lv,8),(xx,7),(vk,7),(mx,6),(mg,5),(lx,5)]
abbrev Rw:=[(jz,5),(kj,6),(iw,6),(kp,5)]
abbrev Rx:=[(ms,6),(aj6,6),(yj,6),(ai8,7),(pc,8)]
abbrev Ry:=[(jq,7),(ip,7)]
abbrev Rz:=[(pd,8)]
abbrev Sa:List (ℕ×ℕ):=[]
abbrev Sb:=[(gu,6)]
abbrev Sc:=[(ip,6),(jq,6),(jp,6),(kz,6),(pd,7),(od,6),(vd,4),(lj,6),(rj,7)]
abbrev Sd:=[(xx,7),(ai8,7),(sf,6),(mt,8)]
abbrev Se:=[(12513327,9),(mt,8),(ms,7),(ni,5),(uy,9),(pe,9),(s8,9)]
abbrev Sf:=de
abbrev Sg:=[(pc,9)]
abbrev Sh:=de
abbrev Si:=[(iw,7),(kp,5),(tw,5),(zw,5),(jz,5),(zv,5),(rd,5),(kj,7)]
abbrev Sj:=[(pa,9),(lk,7),(lz,7),(mz,6),(uz,6),(ob,5)]
abbrev Sk:=[(kg,8)]
abbrev Sl:=[(pa,8),(kg,7),(uz,7),(mx,6),(aj5,6),(ai1,5)]
abbrev Sm:=da
abbrev Sn:=db
abbrev So:=[(pc,8),(ny,6),(mz,6),(kg,6),(kn,5),(af2,5),(vc,5),(jc,5),(mx,7)]
abbrev Sp:=db
abbrev Sq:=[(oz,5),(sn,9),(px,6),(vc,5),(jj,7),(so,8)]
abbrev Sr:=[(gv,10),(s8,10)]
abbrev Ss:=[(mt,9),(pa,9)]
abbrev Su:=db
abbrev Sv:=[(ms,6),(aj6,6),(sf,6),(vk,8)]
abbrev Sw:=[(pe,10)]
abbrev Sx:=[(xx,7),(vk,7),(mx,6),(uy,9),(pe,9),(ms,6),(sf,6),(ni,5),(mt,8),(s8,9)]
abbrev Sy:=db
abbrev Sz:=[(ma,9)]
abbrev Ta:=db
abbrev Tb:=de
abbrev Tc:List (ℕ×ℕ):=[]
abbrev Td:=[(pc,8),(pe,9),(sf,6),(mz,6),(ta,6),(mr,6),(mx,6),(lz,6),(lv,8)]
abbrev Te:=[(oa,6),(yj,6),(ak8,5),(lx,5),(jc,5),(ni,5),(xn,5),(ak5,5),(pp,7),(lj,7)]
abbrev Tf:=[(jt,8)]
abbrev Tg:=dj
abbrev Th:=dj
abbrev Ti:=[(jt,7),(it,7)]
abbrev Tj:=dn
abbrev Tk:=[(mt,9)]
abbrev Tl:=[(mr,6),(ai4,5),(xm,5),(xd,5)]
abbrev Tm:=[(va,8),(xl,7),(oa,6),(jc,5),(lx,5),(pu,5)]
abbrev Tn:=[(mt,9)]
abbrev To:=dn
abbrev Tp:=[(va,8),(xt,6),(pp,6),(ai4,5),(yn,6),(ta,6),(xm,5),(vh,8),(mr,6),(xl,7)]
abbrev Tq:=[(sr,10),(gl,10)]
abbrev Tr:=[(sr,10),(oe,9)]
abbrev Ts:=[(mz,7),(po,8),(yl,5),(ym,5),(nd,5),(28679,5),(yo,5),(158080,5),(29120,5),(yn,6)]
abbrev Tt:=[(gl,10),(sr,10)]
abbrev Tu:=[(42530242599,9),(tb,9)]
abbrev Tv:=[(oa,6),(uo,6),(xt,6),(ae2,4),(ym,4),(ti,7),(xx,7)]
abbrev Tw:=[(vb,8)]
abbrev Tx:=[(tb,9)]
abbrev Ty:=[(gl,10)]
abbrev Tz:=[(po,8)]
abbrev Ua:=[(rz,6),(sf,6),(mz,6),(yn,6),(117469632,5)]
abbrev Ub:=[(tv,9),(gl,9),(ss,8),(vb,7),(mz,6),(sf,6),(ru,6),(24966,5),(nd,5),(149796,5)]
abbrev Uc:=[(sr,10)]
abbrev Ud:=[(s6,5)]
abbrev Ue:=[(ad5,5),(kv,7),(ut,7)]
abbrev Uf:=da
abbrev Ug:=[(lk,8)]
abbrev Uh:=[(wm,4)]
abbrev Ui:=[(tq,6),(wl,5)]
abbrev Uj:=[(lk,7),(kg,6),(ky,6),(my,5),(nz,5),(ob,5),(zm,8)]
abbrev Uk:=[(nz,5),(my,5),(lk,7)]
abbrev Ul:=[(wt,8),(zm,8),(nz,5),(tu,7),(ky,7)]
abbrev Um:=dm
abbrev Un:=dm
abbrev Uo:=[(tb,9)]
abbrev Up:=[(uo,6),(ty,6),(ae4,5),(29120,5),(ae3,5)]
abbrev Uq:=[(yi,6),(ai3,6),(ai2,6)]
abbrev Ur:=[(tb,8),(pm,8),(yi,6),(ai2,6),(ai3,6)]
abbrev Us:=[(gz,11),(xi,11),(kd,10),(mu,10),(lf,8),(jy,10),(721599211,10)]
abbrev Ut:=[(mi,11)]
abbrev Uu:=[(ze,12)]
abbrev Uv:=[(zr,5)]
abbrev Uw:=[(ip,6),(ue,7),(jp,6),(uf,5),(nf,7),(rl,5),(sc,4)]
abbrev Ux:=[(ji,7),(rk,7),(iw,6),(jt,7)]
abbrev Uy:=[(ac4,6),(rk,7),(li,9),(ji,7),(js,8),(lc,9),(jz,5),(lh,9),(wc,10)]
abbrev Uz:=[(nl,12)]
abbrev Va:List (ℕ×ℕ):=[]
abbrev Vb:=[(ji,6),(ak7,5)]
abbrev Vc:=[(ro,5),(jc,5),(af4,7)]
abbrev Vd:List (ℕ×ℕ):=[]
abbrev Ve:=[(sd,6)]
abbrev Vf:=[(jc,5)]
abbrev Vg:=[(uo,6),(58240,4),(xf,7),(sg,7),(tj,7)]
abbrev Vh:=[(it,7),(pp,7),(jq,6),(jj,6),(kz,6)]
abbrev Vi:=[(ji,6),(li,9),(iy,10),(pt,9),(yg,9),(ix,9),(aj2,8),(14421495,9),(ip,6),(wd,10)]
abbrev Vj:=[(uk,4),(ip,6),(ji,6),(ts,5),(um,5)]
abbrev Vk:=[(jt,8),(ks,5),(pw,5),(rk,8),(nt,9),(mv,9),(oj,8),(ps,9),(ts,5),(um,5)]
abbrev Vl:=[(za,12)]
abbrev Vm:=[(nl,12)]
abbrev Vn:=[(wd,10)]
abbrev Vo:=[(jq,7),(vd,4),(ip,7),(pd,7),(jp,6)]
abbrev Vp:=dg
abbrev Vq:=dk
abbrev Vr:=[(pr,9)]
abbrev Vs:=[(kr,7),(lm,7),(kg,6),(jz,5)]
abbrev Vt:=[(mh,7),(jj,6),(xm,5),(zb,5),(vd,4)]
abbrev Vu:=[(vd,4),(ah1,7),(kz,6),(it,7),(tn,9),(iy,9),(jp,6),(kp,5),(ks,5),(pt,8)]
abbrev Vv:=dl
abbrev Vw:=di
abbrev Vx:=dl
abbrev Vy:=[(js,8),(kp,5),(jj,6),(kj,6),(ji,6),(li,7),(sd,5)]
abbrev Vz:=dl
abbrev Wa:=[(pw,5),(nm,8),(nn,7),(jz,5),(ip,6),(jq,6),(ov,6)]
abbrev Wb:=[(jn,11),(iq,10),(oi,10),(gn,10),(ix,9),(ab4,9),(js,8),(jt,7),(ip,6),(kz,6)]
abbrev Wc:=[(lw,6),(oa,6),(zu,6),(46170901227,8)]
abbrev Wd:=[(tq,6)]
abbrev We:=[(oj,7),(tk,8),(zb,5)]
abbrev Wf:=[(ip,6),(uh,6),(ae8,6),(jq,6),(um,5),(3221237952,5),(oe,8),(wq,8),(s4,9),(24702185495,9)]
abbrev Wg:=[(ae7,5),(vp,8),(ro,5),(ni,5),(51130368,5),(lj,7),(51118272,5)]
abbrev Wh:=[(ae3,5),(jp,6),(os,8)]
abbrev Wi:=[(os,8),(tn,9),(vv,9),(wk,5),(ry,5),(ro,5),(ae3,5),(23997186048,6),(ip,6),(ii,9)]
abbrev Wj:=[(ke,9)]
abbrev Wk:=[(ip,6),(kq,6),(ry,5),(os,8),(jp,7)]
abbrev Wl:=[(ii,10)]
abbrev Wm:=[(mw,8)]
abbrev Wn:=[(jq,7),(ng,7),(kv,6),(ke,8),(lw,6),(ph,5)]
abbrev Wo:=[(kv,7),(jq,6),(lw,6),(ph,5),(mw,7)]
abbrev Wp:=[(ng,8)]
abbrev Wq:=[(ng,7),(kv,6),(jq,6),(323747840,5),(ph,5),(mw,7),(lw,6)]
abbrev Wr:=df
abbrev Ws:=dk
abbrev Wt:=[(jq,6),(jp,7),(wu,5),(kv,7)]
abbrev Wu:=[(zi,5),(we,7),(ob,5),(nn,8)]
abbrev Wv:=[(kd,10),(iy,9),(iz,9),(ii,9),(pd,7),(kz,7),(nf,7),(494143296,7),(460064448,7),(jp,6)]
abbrev Ww:=dg
abbrev Wx:=dk
abbrev Wy:=df
abbrev Wz:=[(ke,9)]
abbrev Xa:=[(ng,6),(od,6),(ip,7),(ke,8),(kq,7)]
abbrev Xb:=dg
abbrev Xc:=[(kg,8)]
abbrev Xd:=[(44034330665,9)]
abbrev Xe:=[(ke,8),(ur,8),(od,7),(lj,7),(lw,7),(ni,5)]
abbrev Xf:=da
abbrev Xg:=[(mx,6),(kg,7),(nz,5),(tu,7)]
abbrev Xh:=[(kd,10)]
abbrev Xi:=[(vd,4),(jp,6),(iy,9),(iz,9),(ip,6),(kz,6),(pd,7),(rl,5),(nf,7),(ii,9)]
abbrev Xj:=[(kd,10)]
abbrev Xk:=df
abbrev Xl:=[(px,6),(wl,5)]
abbrev Xm:=[(ke,8),(ow,7),(ur,7),(kq,6),(od,6),(lj,6)]
abbrev Xn:List (ℕ×ℕ):=[]
abbrev Xo:=[(ow,7),(jp,6),(ip,6),(rj,8),(ro,5),(kd,9),(aa4,6),(os,8)]
abbrev Xp:=[(s6,5),(ue,7),(uf,5),(kq,6),(sc,4)]
abbrev Xq:=[(kd,9),(iz,9),(s6,5),(ng,6),(kq,6),(ph,5),(ii,9),(lw,6)]
abbrev Xr:=[(kq,6),(kz,6),(iy,9),(221512512,5),(jp,6),(od,6),(ng,6),(ke,8),(uf,5),(mw,6)]
abbrev Xs:=[(gf,11),(wp,11),(jp,7),(jy,10),(wh,10),(js,9),(ll,9),(7633662407,10),(25088061463,11),(61069066240,5),(wf,5)]
abbrev Xt:=[(sc,4),(xg,4),(ag9,4),(ah0,4)]
abbrev Xu:=[(aj0,8),(uw,7),(ah1,7),(ye,7),(ag0,7),(ty,6),(xg,4),(sc,4),(ah0,4),(ag9,4)]
abbrev Xv:=[(xf,7),(xg,4),(vg,7),(af0,7),(241338,7)]
abbrev Xw:=[(rs,9),(oy,9),(vq,10),(af3,10),(af7,10),(xf,7),(vg,7)]
abbrev Xx:=[(yf,7),(kg,7),(uy,9)]
abbrev Xy:=[(241338,7),(112347,7),(tj,7),(rs,9),(tf,10),(yf,7),(ag3,10)]
abbrev Xz:=[(vg,7),(xu,7),(gv,10),(kg,7),(rq,8),(yf,7),(ah2,7)]
abbrev Ya:=[(gz,11),(xq,11)]
abbrev Yb:=[(tj,7),(ye,7)]
abbrev Yc:=[(xr,9),(uw,7),(xf,7),(sg,7),(ye,7),(ag2,10),(vq,10)]
abbrev Yd:=[(xq,11)]
abbrev Ye:=[(xf,7),(112347,7),(95703,7),(rq,8),(xr,9),(sg,7)]
abbrev Yf:=[(95703,7),(vg,7),(sg,7),(af0,7),(906190902,7),(973316154,7),(uw,7),(ak6,11),(oy,9),(xp,12),(af7,10),(rq,8),(af3,10),(af8,12),(af6,12),(ag1,12),(pk,12),(ah2,7)]
abbrev Yg:=[(kg,7),(mx,7),(ny,6),(ky,6),(mg,5),(af2,5),(ae2,4)]
abbrev Yh:=[(lk,7),(ny,7),(ky,7),(mx,6),(mg,5),(ae2,4)]
abbrev Yi:=[(lk,8)]
abbrev Yj:=[(lk,7),(ky,6),(mx,6),(ob,5),(mg,5),(kg,7),(my,5)]
abbrev Yk:=[(kr,7),(af2,5),(gu,7),(ki,7),(mx,7),(ji,7)]
abbrev Yl:=[(jp,6),(nf,7),(ip,7),(sc,4),(s3,6)]
abbrev Ym:=[(ky,6),(lm,7),(gi,10),(af2,5),(ki,7),(kg,7),(oh,10),(jx,10),(ja,10)]
abbrev Yn:=[(xp,12)]
abbrev Yo:=[(sj,10),(kr,6),(ou,6),(xh,5),(172074,5),(vf,5),(174720,5),(vz,6),(aa9,6),(yx,9),(nj,9),(rs,9)]
abbrev Yp:=[(vx,11)]
abbrev Yq:=[(174762,8)]
abbrev Yr:=[(58888252854,11)]
abbrev Ys:=dd
abbrev Yt:=[(os,8)]
abbrev Yu:=[(wr,4),(ab0,5)]
abbrev Yv:=[(s2,7),(wn,7)]
abbrev Yw:=[(rk,7)]
abbrev Yx:List (ℕ×ℕ):=[]
abbrev Yy:=[(s2,6),(uf,5)]
abbrev Yz:=[(kr,6),(af0,7),(58240,4)]
abbrev Za:=[(xw,7),(241338,7),(12247086,7),(vg,7),(af0,7),(kr,6),(ou,6),(24966,5),(166440,5),(yq,9)]
abbrev Zb:=[(jk,9),(xw,7),(ou,6),(xh,5),(vg,7),(xf,7),(af0,7),(oy,9),(rs,9),(vu,11)]
abbrev Zc:=[(ak6,11)]
abbrev Zd:=[(lk,8)]
abbrev Ze:=[(vp,9)]
abbrev Zf:=[(lk,7),(nz,5),(45067,5),(my,5),(aa8,8),(28998217728,8),(6656000,5),(102425,5)]
abbrev Zg:=[(aa3,11)]
abbrev Zh:=[(sh,8),(rq,8),(vk,8),(24696156183,8),(ty,6),(mg,5),(24966,5)]
abbrev Zi:=[(mg,5),(ty,6),(lw,6),(ip,6),(jq,6),(tj,7),(sg,7)]
abbrev Zj:=[(ru,6),(ip,6),(ab1,6),(ml,9)]
abbrev Zk:=[(kq,7),(jq,7)]
abbrev Zl:=[(ml,9)]
abbrev Zm:=[(uo,6),(uh,6),(wv,6),(mg,5),(sg,7),(tj,7)]
abbrev Zn:=[(uo,6),(ip,6),(uh,6),(wv,6),(ae4,5),(ad3,5)]
abbrev Zo:=[(ou,6),(mg,5),(my,5),(95703,7),(lk,7),(112347,7),(iu,10),(5368729605,5)]
abbrev Zp:=[(lz,6),(ms,6),(mg,5),(vf,5),(xw,7),(ww,7),(uo,6)]
abbrev Zq:=[(ah6,9)]
abbrev Zr:=[(ah6,9)]
abbrev Zs:=[(lm,7)]
abbrev Zt:=[(mg,5)]
abbrev Zu:=[(lm,7)]
abbrev Zv:=[(52626395136,4),(vy,8),(11983680,7),(yv,8)]
abbrev Zw:List (ℕ×ℕ):=[]
abbrev Zx:=[(af9,10),(zk,10),(yu,10),(ll,9),(yw,9),(jj,7),(lz,6),(ah7,6),(vy,8)]
abbrev Zy:=[(yr,12)]
abbrev Zz:=[(im,12)]
abbrev aA:=[(pk,12)]
abbrev aB:=[(oc,9)]
abbrev aC:=[(sh,9)]
abbrev aD:=[(rx,9),(sh,8),(255651840,8),(ux,8),(ro,5),(ae3,5),(158080,5),(yo,5),(ae4,5)]
abbrev aE:=[(ly,11)]
abbrev aG:=[(pk,12)]
abbrev aH:=[(ab5,10)]
abbrev aI:=[(rn,9)]
abbrev aJ:=[(ke,8),(nj,9)]
abbrev aK:=[(oc,9)]
abbrev aL:=[(iz,9),(nj,9)]
abbrev aM:=[(ll,9),(zn,9)]
abbrev aO:=[(ke,8)]
abbrev aP:=[(wv,6),(xw,7),(iu,10),(ms,6),(uo,6),(ru,6),(ly,10),(ou,6),(sg,7),(im,11)]
abbrev aQ:=[(je,13),(jb,12),(xi,11),(vu,11),(zo,11),(tf,10),(gv,10),(ly,10),(ja,9),(ss,8),(lk,7),(mg,5),(my,5),(nd,5),(vf,5),(ir,13),(kr,6),(20805,5),(jk,9)]
abbrev aR:=[(pa,8),(aj7,7),(12061614,7),(ai1,5),(rv,9),(12323823,9)]
abbrev aS:=[(iq,10)]
abbrev aT:=[(xo,5),(rv,9),(749912108,7),(ty,6),(oc,9),(lv,9),(tf,10),(lz,7),(ms,7),(kh,11)]
abbrev aU:=[(ob,5),(lk,7),(lv,9),(mr,8),(lz,8)]
abbrev aV:=[(gv,11)]
abbrev aW:=[(rv,10),(mt,8),(xc,8),(lj,8),(oa,7),(ni,5),(tg,9)]
abbrev aX:=[(kh,12)]
abbrev aY:=[(ma,10)]
abbrev aZ:=[(oc,9),(ww,7),(pp,7),(lz,7),(yk,5),(ai9,5)]
abbrev bA:=da
abbrev bB:=da
abbrev bC:=da
abbrev bD:=[(xc,8)]
abbrev bE:=[(xc,8)]
abbrev bF:=[(lv,8),(vp,8),(xt,6),(oa,6),(uo,6),(lx,5),(ty,6),(mg,5),(ww,7)]
abbrev bG:=[(kg,6),(gv,10),(kf,11),(pb,10),(kh,11),(lj,7),(pp,7),(lz,7),(ms,7),(pf,10),(ae7,5),(ro,5),(xo,5),(ai9,5),(jc,5),(ty,6),(ta,6),(oa,6),(xn,5),(yk,5)]
abbrev bH:=[(vc,5),(xn,5),(yk,5),(lx,5),(oa,6),(xc,8),(kg,6),(pc,9),(jc,5),(pb,10)]
abbrev Ms:=[(ac9,10),(6444024192,5),(ae7,5),(kq,7),(ru,7),(oe,9),(sh,9),(11811205835,9),(rn,9)]
abbrev Mt:=[(ij,12)]
abbrev Mu:=[(gn,11)]
abbrev Mv:=[(og,11)]
abbrev Mw:=[(js,9),(kr,7),(gv,10),(oh,10),(sn,9),(jj,7),(gu,7),(ji,7),(kg,6),(jz,5),(lm,7),(wg,7),(kp,5),(oz,5),(af2,5),(zv,5),(zw,5),(lx,5),(og,10)]
abbrev Mx:=[(gv,11)]
abbrev My:=[(kg,6),(jx,9),(pc,9),(oh,10),(mu,10),(jj,7),(ji,7),(gu,7),(ll,10),(xn,5)]
abbrev Mz:=di
abbrev Na:=[(mv,9)]
abbrev Nb:=[(ji,7),(li,7),(mr,6),(kj,6),(iw,6),(oo,6)]
abbrev Nc:=[(mr,8)]
abbrev Nd:=[(wh,10),(gl,10),(gn,10),(184595147,9),(gv,10),(yy,10),(12250030,10),(sk,10)]
abbrev Nf:=[(ja,10)]
abbrev Ng:=[(kg,7),(xu,7),(kr,6),(ki,6),(rq,8),(ja,9),(jx,9),(gi,10)]
abbrev Nh:=da
abbrev Ni:=dc
abbrev Nj:=[(ji,6),(mx,6),(ki,6),(ky,7),(ob,5),(ny,7)]
abbrev Nk:=[(aj3,6),(aj1,5),(sc,4)]
abbrev Nl:=[(rl,5),(ac5,5),(s3,6),(aj1,5),(aj3,6),(nf,8),(sc,4)]
abbrev Nm:=dh
abbrev Nn:=[(jz,5),(wq,8),(ky,7),(nn,8)]
abbrev No:=dh
abbrev Np:List (ℕ×ℕ):=[]
abbrev Nq:=[(xo,5),(ni,5)]
abbrev Nr:=[(os,8),(rj,8),(ow,8),(ni,5),(xo,5),(ab6,4)]
abbrev Ns:=[(aa2,10)]
abbrev Nt:=dh
abbrev Nu:=[(rj,8),(os,8),(ow,7),(ae6,5),(5452595205,5)]
abbrev Nv:=[(s4,9),(mh,8),(ma,9),(jy,10),(ij,11),(67628433470,11),(ux,8),(oy,9),(ly,11),(jo,11)]
abbrev Nw:=[(kd,10),(oe,9),(gz,11),(vp,9),(rn,9),(ps,10),(ab5,10)]
abbrev Nx:=[(mw,7),(ut,7),(7633633287,7),(ta,7),(14180155405,8)]
abbrev Ny:=[(ku,9),(oc,9),(mt,9),(ac8,10),(gi,10),(zo,11)]
abbrev Nz:=[(pa,9),(mu,10)]
abbrev Oa:=[(ij,11)]
abbrev Ob:=[(js,9),(sn,9)]
abbrev Oc:=[(gi,10),(yy,10)]
abbrev Od:=[(gn,10)]
abbrev Oe:=dc
abbrev Of:=de
abbrev Og:=db
abbrev Oh:=[(ma,9)]
abbrev Oi:=di
abbrev Oj:=[(nn,7),(iw,6),(li,7),(sd,5),(kj,6),(jj,6),(ji,6),(mr,6),(oo,6),(mh,7)]
abbrev Ok:=[(gu,6),(lv,8),(ln,6),(pc,8),(iw,6),(jj,6),(px,6),(aj5,6),(ki,6),(gn,9)]
abbrev Ol:=[(jx,9)]
abbrev Om:=[(tj,7),(jq,6),(pv,7)]
abbrev On:=dj
abbrev Oo:=[(tr,8)]
abbrev Op:=[(ov,7)]
abbrev Oq:List (ℕ×ℕ):=[]
abbrev Os:=[(sk,10)]
abbrev Ot:=[(rn,9)]
abbrev Ou:=[(kg,6),(lw,6),(zq,9)]
abbrev Ov:=[(lx,5),(ak8,5),(ji,6),(jq,6),(ip,6),(oa,6),(af4,7)]
abbrev Ow:=[(kf,11),(ja,9),(oi,10),(iu,10),(ic,11),(ji,6),(ip,6),(af4,7),(sg,7),(rq,7)]
abbrev Ox:=[(gi,10),(sk,10)]
abbrev Oy:=[(ac9,10),(zg,9)]
abbrev Oz:=[(jb,12),(ij,11)]
abbrev Pa:=dc
abbrev Pb:=[(jz,5),(ky,6),(ki,6),(wq,8)]
abbrev Pc:=[(wp,11),(ja,9),(tv,9),(mi,9),(jz,5),(kr,6),(gu,6),(57996217728,7)]
abbrev Pd:=[(oh,10)]
abbrev Pe:=[(ij,11)]
abbrev Pf:=[(yp,12)]
abbrev Pg:=[(gi,9),(xu,7),(rq,7),(ji,6),(kr,6),(ki,6)]
abbrev Ph:=[(vi,9),(nm,8),(nn,7),(jq,6),(ip,6),(ki,6),(ov,6),(uh,6),(tv,9)]
abbrev Pi:=[(xu,7),(rq,7),(iu,10),(ij,10),(jq,6),(ji,6),(ki,6),(oi,10),(yz,11),(ic,11)]
abbrev Pj:=[(lv,8),(zq,9),(vi,9),(tv,9),(3994575,9),(iu,10),(kq,6),(kr,6),(ou,6),(ji,6),(ip,6),(jq,6),(ae8,6),(gu,6),(rq,7),(48330181485,8),(zi,5),(zr,5)]
abbrev Pk:=dc
abbrev Pl:=dn
abbrev Pm:=[(zn,9),(lc,8),(ip,6),(xi,11),(ty,6),(mx,6),(wh,10),(gu,6),(ki,6),(mr,6),(lv,8),(vh,8),(7633633735,8),(sj,9),(3994575,9),(sr,10),(jy,9),(iy,9),(gz,11),(gf,11),(gh,12),(gr,13),(pe,9),(ou,6),(yw,9),(it,6),(kr,6),(uz,6),(gn,9)]
lemma b8:(((((((((((V (Z 0x50f80e5c98c81c5342) 58240 tx a5 a5)&&(V (Z 0x74e8cd7088873c5244) sp 58240 a5 a5))&&((V (Z 0x8df7997598456c0) wu rd dw dp)&&(V (Z 0x85d6da7d7654785602) jc wu dp dw)))&&((V (Z 0x6995cb507081) pu jc dp dp)&&(V (Z 0x6998cb807081) tw pu dp dp)))&&((V (Z 0x8d7894812745702680) kp lx dp dp)&&(V (Z 0x89d79d81b85a8d87184855c4542) px iw dv dp)))&&(((((V (Z 0x79d85a6176d40c2140) 9814671369 jc dv dp)&&(V (Z 0x79d85a6176d4485542) ph jc dv dp))&&((V (Z 0x6923855c2302500740) ob jc dq dp)&&(V (Z 0x8546d278e60c8c2740) wi ob dw dq)))&&((V (Z 0x4856855c2602500740) ae6 jc dq dp)&&(V (Z 0x85a7946038c2480140) wj ae6 dw dq)))&&((ee.all (fun a=>dw.contains a))&&(V (Z 0x85e7456036c0) ln ln ek ee))))&&(((((V (Z 0x89d79d8d87184855c4) wm sp a5 a5)&&(V (Z 0x89d79d718805680) rd kp dw dp))&&((ek.all (fun a=>dv.contains a))&&(ek.all (fun a=>dw.contains a))))&&((V (Z 0x7945d18d148e84e54c7456020c26c0680) ma ku en ek)&&(V (Z 0x6d485264e7cc5c38c2602441140740680780) zp ma ex en)))&&((V (Z 0x6da8d77548547d164e7854856020c2301) ma zp ff ex)&&(h9 ma 9 14 ff))))&&(((((V (Z 0x54b5ca5078858c37c2) ks kn ds dp)&&(V (Z 0x8d188e7cc745702640) ok ym ds dq))&&((V (Z 0x7d82c97476c78c6283701880) aj7 it dz ds)&&(V (Z 0x75b7182c92868c37c1880) it aj7 dw dz)))&&((V (Z xz) jt it dw dw)&&(V (Z 0x81d7d7654885845103702541) gu jt dp dw)))&&((V (Z 0x81e5958948525ca8c61c54c37c2) jq gu ea dp)&&(V (Z 0x8d37525ca2ca7061c58857c1640) oa it ea ds))))&&((((((((V (Z 0x5058855c47c38c2541) pw kn ds dp)&&(ef.all (fun a=>ds.contains a)))&&((V (Z 0x8df1c52842c1) ld ld ei ef)&&(V (Z 0x81e8945ca8c61c55447c20c1840) ov gu ea dp)))&&((ei.all (fun a=>ds.contains a))&&(ei.all (fun a=>ea.contains a))))&&((V (Z 0x8a1595289103) kt mi fc ei)&&(V (Z 0x88e7cd8cc2882c6102140) 29127 ld el ef)))&&(((((V (Z 0x79a8857458c4704800) jz kp ds dp)&&(V (Z 0x81e745704680) kp jz ds ds))&&((V (Z 0x7176546928857c2800) rl lx ds dp)&&(eg.all (fun a=>ds.contains a))))&&((V (Z 0x8df7591c52842022c1) tp pr eg eg)&&(V (Z 0x8d86947548127cc3856457024c2101341880) 119304199 tp el eg)))&&((V (Z 0x81d8595058855c47c37028c2541) jt gu ds dp)&&(V (Z 0x81b8598d850f5cc4854c3542342) gu ms a5 a5))))&&(((((V (Z 0x8d38121c52035421825c1500840) xt gu a5 a5)&&(V (Z 0x8947d3792708647606102) ac4 xt a5 a5))&&((V (Z 0x6138d37926477477c6685102701201880500) vh lc el ef)&&(V (Z 0x8d87c6685102201880) 83886405 pw dz ds)))&&((el.all (fun a=>dq.contains a))&&(el.all (fun a=>dz.contains a))))&&((V (Z 0x6da8543ce2485427c14c1780480) 11998638784 pf es el)&&(V (Z 0x6da8547d37923ce2480c2) 11995755211 pf ez el))))&&(((((V (Z 0x79a5d585459148f74f88e60c40c) ab1 pn dw dq)&&(V (Z 0x6156d285279288f64f40d58c7cc) ad2 ab1 dt dw))&&((V (Z 0x6da7188d78548923ce40c) vz pn dt dq)&&(V (Z 0x6da7597187d78548923ce44d40c) aa9 pn dt dq)))&&((V (Z 0x8d55d5505885583102) zj kn dw dp)&&(V (Z 0x8d55d5754885583702) 52357496832 kn dw dp)))&&((V (Z 0x81e745704602680) kj iw dp dp)&&(V (Z 0x885745785805102702602680) iw kj dw dp)))))&&((((((((eb.all (fun a=>dw.contains a))&&(eb.all (fun a=>ds.contains a)))&&((V (Z 0x8df7595d31c5284202) nt mv eb eb)&&(V (Z 0x81b75a71188f58d30a6086455057c34c11c0) 721596459 nt eh eb)))&&((V (Z 0x3c55445c3403302500) 102425 kn dt dp)&&(V (Z 0x8ca1c57c4) ts ks dw ds)))&&((V (Z 0x81e512284182) 18258068544 uk eb eb)&&(V (Z 0x81e512206745704680) oj tr eb eb)))&&(((((V (Z 0x86079a59088f50f70c34a7c85c48c32c1740) aa8 oj eh eb)&&(V (Z ag7) kg gu a5 a5))&&((V (Z 0x79d85930b3c7485541) nz pu dv dp)&&(V (Z 0x79d85a50f5cc0c2140) my jc dv dp)))&&((V (Z 0x85d79a8d85514853855c3303500) zu pn dv dq)&&(V (Z 0x79d7dc85930b34a3c74854c4541) ad3 pl a5 a5)))&&((V (Z 0x7925125cc34b4c87c63c5542840) xd ad3 a5 a5)&&(V (Z 0x2c62066854856025c2740500) xm xd a5 a5))))&&(((((V (Z 0x6da7597187d78548923ce44d40c4cb548586) wn xk dt dq)&&(V (Z 0x8df85e4d159048f5cd54c6457046c0) we wn dv dt))&&((V (Z 0x89d79a8598d854d40b3c74465863854852043045c44c3500) rx jx dq dv)&&(V (Z 0x6da7597187d78548d38923ce44d40c1c51842032c1) yx rx dt dq)))&&((V (Z 0x5053c55c3343442541) 172074 kn dt dp)&&(V (Z 0x86079a59088f50f70c44a8c81c54c47c3640) 61203517497 nt eh eb)))&&((V (Z 0x7925cc3c50c2500840) my lx dr dp)&&(eh.all (fun a=>dt.contains a)))))&&(((((eh.all (fun a=>dr.contains a))&&(V (Z 0x85e5d148f54c7456036c0) py ku ee ek))&&((V (Z 0x7948d3892747706645204604680) lj kj a5 a5)&&(V (Z 0x6173083874464856854c2500640) ny lj a5 a5)))&&((V (Z 0x61765475230b387446081140) rz ny a5 a5)&&(V (Z 0x85d8198d854b5074851835c34c2) pp gu a5 a5)))&&((V (Z ae0) ng gu a5 a5)&&(V (Z 0x54b5c94874c66c5601640) oa ng a5 a5)))))&&((((((((V (Z 0x4d14853856456025c1301500740) yj ny a5 a5)&&(V (Z 0x75b5d52c98457c1780) ke va a5 a5))&&((V (Z 0x2c82888853854448c27c1341) 158118 ld ec ef)&&(V (Z 0x5d150e) nd jc dp dp)))&&((ep.all (fun a=>dp.contains a))&&(V (Z 0x44a8853851c53442c47c28c1201) 158118 ld fg ef)))&&((V (Z 0x61769475244c140) mz ny a5 a5)&&(V (Z 0x81d8dc7d858b5c8487) oz wk dp dq)))&&(((((V (Z 0x5d148e58d745602701) yl oz dp dp)&&(V (Z 0x75260c5ca2ca7064461c5505204081640380) ti yh a5 a5))&&((V (Z 0x61769475244c2c6140) po ti a5 a5)&&(V (Z 0x61765475230b348387446081140) vb ti a5 a5)))&&((V (Z 0x8df7997598877068452446c0) kv kj dw dp)&&(V (Z 0x75b6995c95078457c2) s6 jc dt dp)))&&((V (Z 0x54b5c95078458c37c2) 45097159296 kn dt dp)&&(ee.all (fun a=>dt.contains a)))))&&(((((V (Z 0x86089e6da718248286) pr sq eo ee)&&(V (Z 0x8d789275258b70a60a) wf oz dw dp))&&((V (Z 0x7ca8c42c1) um ks dw ds)&&(dw.all (fun a=>a==fu||eo.contains a))))&&(([fu].all (fun r=>(fu::[]).contains r))&&(V (Z 0x75969971830a8053851c51847c23422c28c1441201880) gl jy dz dw)))&&((ey.all (fun a=>dz.contains a))&&(dp.all (fun a=>a==63||ey.contains a)))))&&((((([63,4032,ga,fm].all (fun r=>(63::[4032,ga,fm]).contains r))&&(dp.all (fun a=>a==4032||fg.contains a)))&&(([4032,ga,fm].all (fun r=>(4032::[ga,fm]).contains r))&&(dp.all (fun a=>a==fm||ep.contains a))))&&(([ga,fm].all (fun r=>(fm::[ga]).contains r))&&(dp.all (fun a=>a==ga||ec.contains a))))&&(([ga].all (fun r=>(ga::[]).contains r))&&(V (Z 0x75a7182c82863858053044428c23417c1880) jy gl dq dp)))))=AC:=by decide +kernel
abbrev q9u:=G b8
abbrev q9x:=F (G (H b8))
abbrev q9B:=F b8
abbrev q9C:=I b8
abbrev q9E:=N (I (G q9u))
abbrev q9F:=H (H q9u)
abbrev q1p:=H b8
abbrev q1A:=H q9B
abbrev q1D:=O (I (F q1p))
abbrev q1H:=I q9C
abbrev q1K:=N (F (F q9B))
abbrev q1W:=N (H q1A)
abbrev q1X:=N (G q1A)
abbrev q1Y:=G q9C
abbrev q2D:=O q9F
abbrev q2R:=O q9x
abbrev q2S:=I q9u
abbrev q2T:=H q9C
abbrev q2Z:=G q9B
abbrev q30:=F q9C
abbrev q3o:=H q1p
abbrev q3p:=I q1p
abbrev q3q:=I q9B
abbrev q3r:=F q9u
abbrev q40:=F q1p
abbrev q41:=F q9B
abbrev q42:=G q9u
abbrev q43:=N (G q1H)
abbrev q44:=O (I q1H)
abbrev q4F:=G q1p
abbrev q4G:=N q9x
abbrev q4H:=N q9F
abbrev q4I:=H q9u
abbrev q4O:=O (H q2S)
abbrev q4P:=O (G q2T)
abbrev q4Q:=O (G q1Y)
abbrev q4R:=N (F q1H)
abbrev q4S:=N (I q1Y)
lemma d5:(((((((((((V (Z 0x8606da2480c2) sj jy dt dq)&&(V (Z 0x75a5053855c2442) nd jc dq dp))&&((V (Z 0x65474e30b4873c5541) mg pu dr dp)&&(V (Z 0x6543ce68e54d308487) yo mg dq dr)))&&((V (Z 0x8d188e7cd288) 158080 ks dq ds)&&(V (Z 0x5053853435c2442541) yl kn dq dp)))&&((V (Z ag5) rs oy dt dq)&&(V (Z 0x85d7d7715593609487) ad4 oz dw dp)))&&(((((V (Z 0x8df81e5d35121c5243182) lw gu a5 a5)&&(V (Z 0x8d754b5058452420c2) 42949675560 kn dw dp))&&((V (Z 0x8a17c92898c32c1) ad5 ks dw ds)&&(V (Z 0x78f8cd7cc4cb4875466456016c0) 37580966115 ms a5 a5)))&&((V (Z 0x5d65508d04ca2ca8854853033412417c11813c0840780) ml kt dt dw)&&(V (Z 0x79984f6cf7cc549487) nz s6 dt dt)))&&((V (Z 0x89d54d40b3095c93c74874465866c57856048c47c3640840) 46892497600 jx dt dv)&&(V (Z 0x79b5517d184f8c93097454851c53436011812c15c14c1640) pb kt dt dw))))&&(((((V (Z 0x89d85a7176d44503ce34c58b5487876474877c66064c6) 29451202560 rx dt dq)&&(V (Z 0x68e48e60c2ca5c85884467061c54c2640) pd ti a5 a5))&&((V (Z 0x6da8546546095487084878877c64c6586286) ue pd a5 a5)&&(V (Z 0x6da7188d78547d38923ce40c248286) nj rx dt dq)))&&((V (Z 0x85d81954b5ca5078857038c37c2) it gu a5 a5)&&(V (Z xz) jt it a5 a5)))&&((V (Z 0x85d5d55937ca70a8c98876473c5344401) 27924211328 np dt dp)&&(V (Z 0x6da7188548923ce40c8cb5cb548586) 61083975680 xk dt dq))))&&(((((V (Z 0x89d8dc85b7997d845034c58b5ca5494874c6) 62174764608 vw dt dt)&&(V (Z 0x81940b44a3878857458c47047c2) ki it ey eb))&&((V (Z 0x2c82888858058c21027c1) 40802191782 ld fh ef)&&(V (Z 0x8198857458c47047c2) zd ok dp ds)))&&((V (Z 0x8a15d155050e103) ki gu dp dp)&&(V (Z 0x5d55952c92898858458c31037c1) ol pv dp ds)))&&((V (Z 0x8a15d15504cd289103) 53687299250 ol dp dp)&&(V (Z 0x8d77d58140c1) 40802189350 kn dp dp))))&&(((((((([63,4032,ga,fl].all (fun r=>(ga::[63,4032,fl]).contains r))&&([63,4032,fl].all (fun r=>(4032::[63,fl]).contains r)))&&((dp.all (fun a=>a==fl||fh.contains a))&&([63,fl].all (fun r=>(fl::[63]).contains r))))&&(([63].all (fun r=>(63::[]).contains r))&&(V (Z 0x5d048e2c92892068853c55444448c33027c14c1341800) tf jg dt dp)))&&((V (Z 0x75a7188053853048c2442880) mz iw dq dp)&&(V (Z 0x8d180e) ae2 tx a5 a5)))&&(((((V (Z 0x75a5055c2) jc jc dq dp)&&(V (Z 0x7177546928853854448c2302800) ny iw dq dp))&&((V (Z 0x6da8d78547923ce0c2) py ma dt dq)&&(V (Z 0x89d85a7176d47d36137926524503ce34c2c42031811c0) 29444124699 rx dt dq)))&&((V (Z 0x85a7996d48d36133ce34c40c44c58b5488877474877065c6) ll rx dt dq)&&(V (Z 0x7544d164e54b3c7485183602301) lv va a5 a5)))&&((V (Z 0x6d485264e7cc5493c75c3183602441140780) s5 lv a5 a5)&&(dt.all (fun a=>a==fl||ee.contains a)))))&&((((([63,4032,ga,fp,fm,fl].all (fun r=>(fl::[63,4032,ga,fp,fm]).contains r))&&(dt.all (fun a=>a==fm||ex.contains a)))&&(([63,4032,ga,fp,fm].all (fun r=>(fm::[63,4032,ga,fp]).contains r))&&(dt.all (fun a=>a==ga||eh.contains a))))&&(([63,4032,ga,fp].all (fun r=>(ga::[63,4032,fp]).contains r))&&(dt.all (fun a=>a==63||ez.contains a))))&&(([63,4032,fp].all (fun r=>(63::[4032,fp]).contains r))&&(dt.all (fun a=>a==fp||es.contains a)))))&&((((([4032,fp].all (fun r=>(fp::[4032]).contains r))&&(dt.all (fun a=>a==4032||fc.contains a)))&&(([4032].all (fun r=>(4032::[]).contains r))&&(h9 il 13 14 ex)))&&((ex.all (fun a=>dt.contains a))&&(V (Z 0x5d3512645602680) ni lx dy dp)))&&((V (Z 0x7596997cb8051c5201) ry pu dy dp)&&(V (Z 0x8df89e81e747706645204604680) od kj dy dp)))))&&((((((((V (Z 0x7597188148d38921c5184202) lj iw dy dp)&&(V (Z xz) jt it eb eb))&&((V (Z 0x79d7dc8998d84854c4581) kz jt fa eb)&&(V (Z 0x8998d3807485604182) 51118272 zd du dp)))&&((V (Z 0x7876474877c66064c6) ae9 51118272 dx du)&&(V (Z 0x6da8598197548d358b709608787887286) nt sq fa ee)))&&((fa.all (fun a=>dx.contains a))&&(fa.all (fun a=>dy.contains a))))&&(((((h9 iy 10 14 fa)&&(V (Z 0x6da75a71854b5c85863858453044438c2880) so po dp dq))&&((V (Z 0x6d485274e5cd8cc3c51034c3543702581880) vk so dr dp)&&(V (Z 0x64f74e70d60c5051034c35c2541581480) ah4 vk dx dr)))&&((V (Z 0x71164f74e60c5058855c47c38c2541480780) lc lv a5 a5)&&(V (Z 0x8d375258b60a70a787647887) kz it dx ds)))&&((V (Z ak0) jj gu dp dp)&&(V (Z 0x8d8717892) jj jj dx dp))))&&(((((V (Z 0x7dc6018c1101780880640740140) 38168166435 kj dx dp)&&(V (Z 0x7175958946454c37c2) ac5 kn dx dp))&&((V (Z 0x8a1595103) ji gu dp dp)&&(V (Z 0x75a79a81a8d88526454c37025c27c21015815418805006c0) lh og dx dp)))&&((eg.all (fun a=>dx.contains a))&&(h9 nl 11 14 eg)))&&((V (Z 0x85d81954b4ca8c97c8708887507) kq it dy ds)&&(V (Z 0x5cc385500) ob lx dr dp))))&&(((((V (Z 0x6d485264e7cc702880) ab0 ob dy dr)&&(V (Z 0x7d7553507885583282) 19332072576 kn dw dp))&&((V (Z 0x75250e68e5cc140) ob jc dv dp)&&(er.all (fun a=>dr.contains a))))&&((er.all (fun a=>dv.contains a))&&(V (Z 0x7156d465288f84e7cc2832421c0) s3 lk fd er)))&&((V (Z 0x71569465288f80e7cc2832021c0) jp lk fd er)&&(V (Z aj9) ip gu dy dp)))))&&((((((((V (Z 0x85d7ca70a8c9887647) 27917289088 ok dy ds)&&(fd.all (fun a=>dy.contains a)))&&((fd.all (fun a=>dw.contains a))&&(V (Z th) lh ii fb fd)))&&((h9 lh 10 14 fb)&&(V (Z 0x6da8198d77d775485458b709887785184602) mv sq ep ee)))&&((V (Z 0x7997598998d87187d84855c4581) jj jt ep eb)&&(V (Z 0x6c56857856028c20c2740840800) oo ln ep ee)))&&(((((h9 gn 10 14 ep)&&(V (Z 0x61734a3083874464856854c2702581500640) xx pd a5 a5))&&((V (Z 0x3484c64435c25423022c11403c0380500480) vk ti a5 a5)&&(V (Z 0x8d184f80e) mx gu a5 a5)))&&((V (Z 0x5d550f74f68e485302) mg jc du dp)&&(V (Z 0x512745602680) vc jc dp dp)))&&((V (Z 0x754485602) lx vc du dp)&&(V (Z 0x71765469244a3083878857c2800) jp ny a5 a5))))&&(((((V (Z 0x8df7591c5284202) iw jp a5 a5)&&(V (Z xb) mt js dy ds))&&((V (Z 0x81b6545d384f54d8cd485303602) ms gu du dp)&&(V (Z 0x34b4c64464853856456025c1301201500740) ai8 ti a5 a5)))&&((V (Z ox) pc lv a5 a5)&&(V (Z ak0) jj gu a5 a5)))&&((V (Z 0x79b89948f58d5cc6038c3701740) aj6 jj a5 a5)&&(V (Z 0x8197548d358b708887) ip it ea ds))))&&(((((V (Z 0x6da8597548d358a5ca708548887485184603) pd so du dp)&&(V (Z aj9) ip gu a5 a5))&&((V (Z 0x8a18df81e5955d35121c5283182) jq gu a5 a5)&&(V (Z 0x8947086476065827c14c1780480) kz xt a5 a5)))&&((V (Z 0x89e718286) od jp a5 a5)&&(V (Z 0x5937d084f80e243202281) xg wr a5 a5)))&&((V (Z 0x5915d048f50e54c2ca246) ak4 xg a5 a5)&&(V (Z 0x5d671168e60c2ca) vd ak4 a5 a5)))))=AC:=by decide +kernel
abbrev q9A:=F d5
abbrev q9J:=G d5
abbrev q1i:=I d5
abbrev q1v:=H d5
abbrev q1L:=G q9A
abbrev q1R:=H q9A
abbrev q20:=I q9A
abbrev q22:=O (G (G q9J))
abbrev q24:=N (H (H q1i))
abbrev q2E:=H q9J
abbrev q32:=F q9A
abbrev q33:=I q9J
abbrev q3s:=H q1v
abbrev q3t:=F q1v
abbrev q3u:=G q1v
abbrev q3v:=I q1v
abbrev q3w:=F q9J
abbrev q3x:=H q1i
abbrev q3y:=F q1i
abbrev q3z:=G q1i
abbrev q3A:=I q1i
abbrev q45:=O (G q1R)
abbrev q46:=O (F q20)
abbrev q47:=G q9J
abbrev q4n:=N (I q2E)
abbrev q4U:=F q1R
abbrev q4V:=N (I q1L)
abbrev q4W:=N (G q1L)
abbrev q4X:=N (F q1L)
lemma b6:(((((((((((V (Z 0x5956d48948527858056857457035c36028c2) mh lf a5 a5)&&(V (Z ad9) rj mh a5 a5))&&((a5.all (fun a=>a==fp||du.contains a))&&(a5.all (fun a=>a==4032||ea.contains a))))&&((V (Z 0x79b6157d548f64f88f50e68e80e58d4cc70c1832022811c0) pe iy a5 a5)&&(V (Z 0x81a8598d850e54d5cc0c1140) sf gu a5 a5)))&&((ew.all (fun a=>du.contains a))&&(ew.all (fun a=>dy.contains a))))&&(((((V (Z 0x8d775485455168f6cf7854856020c2302) pa py dx dt)&&(ep.all (fun a=>dx.contains a)))&&((V (Z 0x71589264f7cc5c46038c34417806c0740140) pc lc eu ef)&&(ex.all (fun a=>dx.contains a))))&&((V (Z 0x8d7814792) zw lx dp dp)&&(V (Z 0x8858c4780) jz jz dp ds)))&&((V (Z 0x8d7794812745602680) zv lx dp dp)&&(V (Z wz) pa js dv dp))))&&(((((V (Z 0x88f78e8cc485544703602740500) lk kj dv dp)&&(V (Z 0x89d81b7d859150f4cc5ca548487) lz ip dv dy))&&((V (Z 0x6d944b3c73060c1) uz rz a5 a5)&&(V (Z ox) gv gv dz dv)))&&((ez.all (fun a=>dz.contains a))&&(V (Z 0x7d188f8cc6454855447035c1740) kg jt eh eb)))&&((V (Z wz) pa js dt ds)&&(V (Z ag7) kg gu dt dp))))&&(((((V (Z 0x6da75a7188053c53048c3442880) uz iw dt dp)&&(V (Z 0x5d55126c5443302602380680) aj5 ny a5 a5))&&((V (Z 0x4856c55c3602500740) ai1 lx dt dp)&&(V (Z 0x7d188f78e8cc6454855447036025c1740500) lv lc es ef)))&&(([63,ga,fp,fm].all (fun r=>(fp::[63,ga,fm]).contains r))&&([63,ga,fm].all (fun r=>(ga::[63,fm]).contains r))))&&(([63,fm].all (fun r=>(63::[fm]).contains r))&&([fm].all (fun r=>(fm::[]).contains r)))))&&((((((((V (Z ox) gv gv dr dt)&&(ec.all (fun a=>dr.contains a)))&&((V (Z 0x8d184f80e) mx gu dp dp)&&(V (Z 0x71164f74e8857c38c2) af2 ok dp ds)))&&(([ga,fp,fm].all (fun r=>(ga::[fp,fm]).contains r))&&(dp.all (fun a=>a==fp||eu.contains a))))&&(([fp,fm].all (fun r=>(fp::[fm]).contains r))&&(V (Z ox) gv gv du dp)))&&(((((du.all (fun a=>a==fs||ew.contains a))&&([fs].all (fun r=>(fs::[]).contains r)))&&((V (Z 0x7948d15d184e48e54c7456026c0) px ny a5 a5)&&(V (Z 0x8606da0c2) sn js dp dp)))&&((V (Z 0x79a8545536d265288e58d70c4448c25c10c1740) s8 mu dz dp)&&(V (Z 0x7544d164e485602301) mt ma dx dq)))&&((et.all (fun a=>dr.contains a))&&(dy.all (fun a=>a==ga||et.contains a)))))&&((((([63,ga,fp,fm,fq].all (fun r=>(ga::[63,fp,fm,fq]).contains r))&&(V (Z 0x8998d8694814713752101140) ta iw a5 a5))&&((V (Z 0x75a8055058c25c2780480) mr oo a5 a5)&&(V (Z ag6) lz it a5 a5)))&&((a5.all (fun a=>a==ft||dv.contains a))&&([63,ga,fp,fm,ft,fs,fu,fo,fq].all (fun r=>(ft::[63,ga,fp,fm,fs,fu,fo,fq]).contains r))))&&((a5.all (fun a=>a==fo||dt.contains a))&&([63,ga,fp,fm,fs,fu,fo,fq].all (fun r=>(fo::[63,ga,fp,fm,fs,fu,fq]).contains r)))))&&(((((a5.all (fun a=>a==fu||dq.contains a))&&([63,ga,fp,fm,fs,fu,fq].all (fun r=>(fu::[63,ga,fp,fm,fs,fq]).contains r)))&&((a5.all (fun a=>a==ga||dr.contains a))&&([63,ga,fp,fm,fs,fq].all (fun r=>(ga::[63,fp,fm,fs,fq]).contains r))))&&((a5.all (fun a=>a==fs||dy.contains a))&&([63,fp,fm,fs,fq].all (fun r=>(fs::[63,fp,fm,fq]).contains r))))&&((a5.all (fun a=>a==fq||dp.contains a))&&([63,fp,fm,fq].all (fun r=>(fq::[63,fp,fm]).contains r))))))&&((((((((a5.all (fun a=>a==fm||dx.contains a))&&([63,fp,fm].all (fun r=>(fm::[63,fp]).contains r)))&&((a5.all (fun a=>a==63||dz.contains a))&&([63,fp].all (fun r=>(63::[fp]).contains r))))&&(([fp].all (fun r=>(fp::[]).contains r))&&(V (Z 0x5d31c55050c2202541) ak8 kn du dp)))&&((V (Z 0x8d7754814885702) jc kp du dp)&&(V (Z 0x7546545d3485602) ni jc du dp)))&&(((((V (Z 0x5d574f68e60c) xn mg du du)&&(V (Z 0x5d31c52022c1) ak5 ak8 du du))&&((V (Z 0x8197548d354b847485183602) pp gu du dp)&&(V (Z 0x8197548d3708887485184602) lj iw du dp)))&&((V (Z 0x75a2c85055c24c1480) iq iq dz du)&&(ds.all (fun a=>a==63||ef.contains a))))&&(([63,4032,fl].all (fun r=>(63::[4032,fl]).contains r))&&(ds.all (fun a=>a==4032||ei.contains a)))))&&((((([4032,fl].all (fun r=>(4032::[fl]).contains r))&&(ds.all (fun a=>a==fl||eb.contains a)))&&(([fl].all (fun r=>(fl::[]).contains r))&&(V (Z 0x7596d97187d58d389234b30a3c51c5184241) oc ix dv ds)))&&((V (Z 0x50f5c93086062c61c54856c53424c1541640) tg oc ea dv)&&(V (Z 0x6176947522c6140) ai4 xd a5 a5)))&&((V (Z xb) mt js dv dp)&&(V (Z 0x7d36522888875077062c21028c15c1740) tg ix dy dw))))&&(((((V (Z 0x8d37528877065052047c1081640780680) vh lc a5 a5)&&(V (Z 0x85a8198d85485075c60810c1140) yn gu a5 a5))&&(([63,4032,fp,fm,ft,fs,fq].all (fun r=>(fs::[63,4032,fp,fm,ft,fq]).contains r))&&([63,4032,fp,fm,ft,fq].all (fun r=>(ft::[63,4032,fp,fm,fq]).contains r))))&&(([63,4032,fp,fm,fq].all (fun r=>(fq::[63,4032,fp,fm]).contains r))&&([63,4032,fp,fm].all (fun r=>(fp::[63,4032,fm]).contains r))))&&(([63,4032,fm].all (fun r=>(fm::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r))))))&&((((((((V (Z ag4) sr iq a5 a5)&&(V (Z 0x79d81930b34a7c87088873878c6101081140) oe ix dy ds))&&((V (Z 0x50e3485c23022c1140) 28679 ak5 dq du)&&(V (Z 0x5c8507546385303342) 29120 kn dq dp)))&&((V (Z ak2) 42530242599 js dv dp)&&(V (Z 0x6da3ce2485424c1480) tb oc dv dv)))&&((V (Z 0x88e34a7c88c22c1) 24966 ks dr ds)&&(V (Z 0x81a7997d834c2021811c0) ru sf a5 a5)))&&(((((V (Z 0x7948d348e88e5cd58c608747706) uo jj a5 a5)&&(V (Z 0x5d18cc505385800) ym tx a5 a5))&&((V (Z ag4) tv vi a5 a5)&&(V (Z 0x69944b348387306081) vb po dy dq)))&&((V (Z 0x75969971834b30a3851c5184201) 117469632 pl a5 a5)&&([ft,fs,fu,fq].all (fun r=>(fu::[ft,fs,fq]).contains r))))&&(([ft,fs,fq].all (fun r=>(fq::[ft,fs]).contains r))&&([ft,fs].all (fun r=>(ft::[fs]).contains r)))))&&(((((V (Z 0x71188e3048c2602140740680800780) ss js dr ds)&&(V (Z 0x79a88e4448c2740) nd jz dr ds))&&((V (Z 0x88e44a8c81c57c2) 149796 ks dr ds)&&([ga,ft,fs,fu,fq].all (fun r=>(ga::[ft,fs,fu,fq]).contains r))))&&(([ft,fs,fu,fq].all (fun r=>(ft::[fs,fu,fq]).contains r))&&([fs,fu,fq].all (fun r=>(fu::[fs,fq]).contains r))))&&(([fs,fq].all (fun r=>(fs::[fq]).contains r))&&([fq].all (fun r=>(fq::[]).contains r)))))&&(((((V (Z ag4) xi jf a5 a5)&&(V (Z 0x85b7997d82431811c0) ut kv ee ex))&&((V (Z 0x5434c1480) ke s5 ee ee)&&(V (Z 0x6d44d164e7cc5c95493c7485845183602780) lv ke em ee)))&&((V (Z 0x7188928d15d180e50e58c) tq pn dq dq)&&(V (Z 0x79b6158d559148f74f88f50e68e80e5cc70c) ux mh dq dq)))&&((V (Z 0x7548d155184f80e6ce485303602) lf ux dx dq)&&(V (Z ae1) nn lf dv dx)))))=AC:=by decide +kernel
abbrev q9p:=F b6
abbrev q9w:=H (H b6)
abbrev q9y:=G b6
abbrev q9G:=I q9p
abbrev q1j:=I b6
abbrev q1y:=H b6
abbrev q1z:=O (G (G q9p))
abbrev q1C:=H q9y
abbrev q1F:=O (I (G q9p))
abbrev q1I:=O (G q9G)
abbrev q1M:=N (H (H q9p))
abbrev q1O:=O (I q9G)
abbrev q1S:=F q9y
abbrev q1T:=G q9y
abbrev q25:=O (F q9w)
abbrev q26:=N (I q9w)
abbrev q27:=O (H q9G)
abbrev q29:=G q1j
abbrev q2u:=F q9p
abbrev q2F:=G q1y
abbrev q2G:=I q1y
abbrev q34:=N (F q9w)
abbrev q35:=O (G q1C)
abbrev q36:=O (F q1C)
abbrev q37:=O (F q9G)
abbrev q38:=N (H q1T)
abbrev q3B:=F q1y
abbrev q3C:=H q9p
abbrev q3D:=I q9y
abbrev q3E:=H q1j
abbrev q3F:=F q1j
abbrev q3G:=I q1j
abbrev q48:=N (I q2G)
abbrev q49:=O (G q2F)
abbrev q4a:=O (H q1C)
abbrev q4b:=N (I q1S)
abbrev q4c:=N (G q1S)
abbrev q4J:=G q9p
abbrev q4K:=H q2u
abbrev q4Z:=O (I q9w)
abbrev q50:=O (F q1T)
abbrev q51:=N (I q29)
lemma c7:(((((((((((V (Z 0x8a1595103) zm nn dv dv)&&(V (Z 0x79d8198d830b387446081140) ky rz a5 a5))&&((dv.all (fun a=>a==ga||er.contains a))&&([ga,fp,fl].all (fun r=>(ga::[fp,fl]).contains r))))&&((V (Z 0x8d83093c74467856c57c3840640) tu kv ek ex)&&(V (Z 0x8198d83093874467856c57c2840) ky kv ek ex)))&&((dv.all (fun a=>a==fl||ek.contains a))&&([fp,fl].all (fun r=>(fl::[fp]).contains r))))&&(((((dv.all (fun a=>a==fp||em.contains a))&&(V (Z vr) kd gi dx dv))&&((V (Z 0x8d87178926c5544840) mu mu dx dp)&&(V (Z 0x75944d1c52022c1) pm pm fa ep)))&&((ff.all (fun a=>dq.contains a))&&(fb.all (fun a=>dv.contains a))))&&((V (Z 0x5d384f80e8cd1c5243202) ty gu a5 a5)&&(V (Z 0x5d55122c92063c5302380) ae4 xd a5 a5))))&&(((((V (Z 0x8d58947d32c9288) ae3 ks dq ds)&&(V (Z 0x6543ce68e3082486083425424c11c0480) tb sh dx dq))&&((V (Z 0x69981959188e70d5cb8c8747507) yi tq dx dq)&&(V (Z 0x51920c1d209105760b745685385) ai3 pn dx dq)))&&((V (Z 0x75944d1c52022c1) ai2 yi dx dx)&&(dx.all (fun a=>a==ft||fb.contains a))))&&((dx.all (fun a=>a==fu||ff.contains a))&&(dx.all (fun a=>a==fs||fa.contains a)))))&&(((((dx.all (fun a=>a==fq||ep.contains a))&&(V (Z uu) jy gl dx dx))&&((V (Z ag5) 721599211 gl dx dx)&&(V (Z 0x85e81e5d148e54c7456020c26c0680) ss ku eo ek)))&&((h9 ss 9 14 eo)&&(h9 py 9 14 ee)))&&((h9 ii 10 14 fd)&&(V (Z 0x50f54b5cb4488c6845485302780) zr xd a5 a5))))&&((((((((V (Z 0x81e85a7155128924d064f7cc5c48c2441) rk lm dz dp)&&(V (Z 0x617716694752140) li li ed eg))&&((V (Z 0x75a5055845c2480) li li ef ed)&&(V (Z 0x5958548941035c38c2) ji gu dz dp)))&&((V (Z 0x7d78948524cb5885466457026c0) uf xd a5 a5)&&(V (Z 0x8dc89b85a79950f4cc5ca589449548408487) nf lm ds dp)))&&((V (Z 0x7106cf68e) sc xg a5 a5)&&(V (Z kx) ja ii dr ds)))&&(((((V (Z wy) lh ja dz dr)&&(V (Z 0x79d8dc85b89934c40c44c4855c4543581) 973316154 lm ds dp))&&((ef.all (fun a=>dz.contains a))&&(V (Z 0x8a1595103) ji gu a5 a5)))&&((V (Z 0x79b7d561588f64f48f80e68e50e58d70c4cc1832022811c0) iy pe ed et)&&(V (Z 0x81e512206745704602680) pt nm ed ed)))&&((V (Z 0x5d36521c5505202680) ro lx du dp)&&(V (Z 0x5d68d64ca2ca7ca8455055440c2241201) af4 ol du dp))))&&(((((V (Z 0x6545d074e8cd58a4ca7ca7088873c5244541) xf np dr dp)&&(V (Z 0x51269274e5cc40b5862067063c5244542) sg xe dr dp))&&((V (Z 0x8525d08cc34b7c63c55835432814c1241) tj ol dr dp)&&(ej.all (fun a=>dr.contains a))))&&((V (Z 0x5cc2062462c64853855844045424c13415003c0) 14421495 xr ed ej)&&(ed.all (fun a=>ds.contains a))))&&((ed.all (fun a=>du.contains a))&&(V (Z 0x8df81e5d35126452847041822c1680) rk tr eb eb))))&&(((((V (Z ak1) kr gu dp dp)&&(V (Z 0x79a8595d655351240b44a3083c77458857048c47c3800) tn jx ds dp))&&((V (Z 0x89d8dc85a79950f4cc58b44b5ca40a548487) ah1 lm ds dp)&&(V (Z 0x8198876857452047042c48c1) zb pl a5 a5)))&&((ds.all (fun a=>a==fm||eg.contains a))&&([4032,fp,fm,fl].all (fun r=>(fm::[4032,fp,fl]).contains r))))&&(([4032,fp,fl].all (fun r=>(fl::[4032,fp]).contains r))&&([4032,fp].all (fun r=>(4032::[fp]).contains r))))))&&((((((((ds.all (fun a=>a==fp||ed.contains a))&&(V (Z 0x79a5514853856c55c33038c2602500840740) ku ma dv dq))&&((V (Z 0x85a7158925c48c26020c21407406c0800780) js ku dw dv)&&(V (Z 0x70b5881846025c2480500680740140) li xl a5 a5)))&&((V (Z 0x65475260b58a70a687081140) sd pl a5 a5)&&([63,fp,fm,fl].all (fun r=>(fm::[63,fp,fl]).contains r))))&&(([63,fp,fl].all (fun r=>(fp::[63,fl]).contains r))&&(V (Z 0x8df5d31c5243202) kq gu a5 a5)))&&(((((V (Z 0x8a181e2892065444c1500) ov kq a5 a5)&&(V (Z 0x6998198946d448f78e60d2ca54a58a5c98c84c8708747406) aj0 pt a5 a5))&&((V (Z 0x79a6d288f50f80e58a54a2ca5c94088c87061c54c4342640) nm aj0 a5 a5)&&(V (Z ae1) nn lf a5 a5)))&&((V (Z 0x6d955344b3493c73060c1) rv uy a5 a5)&&(V (Z 0x81d89b54a5c86852447032c21814c17c16011c0480780640) ab4 rv a5 a5)))&&(([63,4032,fp,fm,fl].all (fun r=>(fm::[63,4032,fp,fl]).contains r))&&([63,4032,fp,fl].all (fun r=>(fl::[63,4032,fp]).contains r)))))&&((((([63,4032,fp].all (fun r=>(fp::[63,4032]).contains r))&&([63,4032].all (fun r=>(63::[4032]).contains r)))&&((h9 ik 12 14 eb)&&(h9 ku 9 14 ek)))&&((V (Z 0x81a79a75a8d88526454c37c25c27025415811016c0500880) og lh fh fb)&&(h9 og 10 14 fh)))&&((V (Z 0x8df8197591c5885284202702) jp iw dw dp)&&(V (Z 0x3025421814c12013412414805003803c0) vp sh du dq))))&&(((((V (Z 0x7928cc34b4c67c63850c2201241500840) 46170901227 vp dv du)&&(V (Z 0x89255084e4ca3495c43038c22c12017c1181140800780) s4 kt dw dv))&&((V (Z 0x7943ce80e3482487c83025421814c1480) oe sh dw dq)&&(V (Z 0x8a08df7087476065825c1480) ae8 jj a5 a5)))&&((V (Z 0x7d779434b3081c5182) 3221237952 ak5 dw du)&&(V (Z 0x8a18df55050e5cd1c5283202) uh gu a5 a5)))&&((V (Z 0x79a5d651240b44a3087458857048c4800) oj we dq dv)&&(V (Z 0x79a81a8525d074e8cc34b4c97c85845447022818805006c0) 24702185495 vv dw dq)))))&&((((((((V (Z 0x79a6d259055088e50e84e70c5c48c2740) wq tk dw dq)&&(V (Z 0x6da75a2482c85058455c38c24c17c1480780) wh iq a5 a5))&&((V (Z 0x7998596d97d854d70d58b40b44b5ca3098c94878873c7747) ll nj dw dt)&&(V (Z 0x5d354d507485303182) ae7 kn du dp)))&&((V (Z 0x6545d354d485303602) 51130368 kn du dp)&&(V (Z 0x8147d3792) 7633662407 pf dw du)))&&((V (Z ad9) 23997186048 tq dq dq)&&(V (Z 0x6997595c81c55054c2) ro jc dq dp)))&&(((((V (Z 0x75a2c88057c1) ry pu dq dp)&&(V (Z ad9) os tk dq dq))&&((V (Z 0x7188928d15d180e50e7cd4cd58c286) tn rx dq dq)&&(V (Z 0x8525d074e8cc34b6087c87878076876475845447024c22422818805006c0) 25088061463 vt dw dq)))&&((V (Z 0x79d85930b34a7c97098873c78c64854c4541) rn ix dy ds)&&(V (Z 0x75278f6cf60c5cb5498c94461c57c3640) 44034330665 sq ee ee)))&&((V (Z 0x8d585489274f6ce70c) 61069066240 mg dw du)&&(eo.all (fun a=>dq.contains a)))))&&(((((eo.all (fun a=>dw.contains a))&&(V (Z 0x85464f6ce60c4c37c2542780480) mw lk fb er))&&((V (Z ae0) ng gu dv dp)&&(V (Z 0x6176546d23093874467857c2840) kv ny a5 a5)))&&((fi.all (fun a=>ea.contains a))&&(fi.all (fun a=>dv.contains a))))&&((V (Z 0x79d7dc81b85a8998d84854c4542) mw iw dv dp)&&(V (Z 0x7596d97187d58d38921c5184241) ng jt em eb))))&&(((((V (Z 0x6177156544855834c2) 323747840 kn dv dp)&&([4032,fp,fm,fl].all (fun r=>(fp::[4032,fm,fl]).contains r)))&&(([4032,fm,fl].all (fun r=>(fl::[4032,fm]).contains r))&&(dv.all (fun a=>a==4032||fi.contains a))))&&(([4032,fm].all (fun r=>(4032::[fm]).contains r))&&(dv.all (fun a=>a==fm||fb.contains a))))&&((dw.all (fun a=>a==fr||eb.contains a))&&([ft,fu,fo,fr].all (fun r=>(fr::[ft,fu,fo]).contains r))))))=AC:=by decide +kernel
abbrev q9o:=N (F (G (F c7)))
abbrev q9H:=F c7
abbrev q1k:=G c7
abbrev q1l:=I c7
abbrev q1s:=H c7
abbrev q2a:=O (F (F q9H))
abbrev q2b:=H q1k
abbrev q2v:=G q9H
abbrev q2J:=G q1l
abbrev q2V:=H q1s
abbrev q2W:=I q9H
abbrev q39:=F q1s
abbrev q3b:=F q1l
abbrev q3c:=I q1l
abbrev q3H:=G q1s
abbrev q3I:=I q1s
abbrev q3J:=H q9H
abbrev q3K:=F q1k
abbrev q3L:=G q1k
abbrev q3M:=I q1k
abbrev q3N:=H q1l
abbrev q4d:=F q9H
abbrev q4e:=N (G q2v)
abbrev q4f:=O (H q2b)
abbrev q52:=O (I q2v)
abbrev q53:=O (G q2W)
abbrev q54:=G q2J
lemma c6:(((((((((((dw.all (fun a=>a==ft||ek.contains a))&&([ft,fu,fo].all (fun r=>(ft::[fu,fo]).contains r)))&&(([fu,fo].all (fun r=>(fu::[fo]).contains r))&&(dw.all (fun a=>a==fo||ee.contains a))))&&(([fo].all (fun r=>(fo::[]).contains r))&&(V (Z 0x85d54a2ca5c95894874c68856c57037c1601780640) iz rv a5 a5)))&&((V (Z 0x79d70c8cb44a1c5885401101640) zi pl a5 a5)&&(V (Z 0x79a6d255059084e50e88e70c44a5c98c81c54c47c2640) ii ja dx dv)))&&(((((V (Z 0x7546545d35516ce58b309608708487286) nf xk dx dq)&&(V (Z 0x6175126927525862067062c66c5244542) 494143296 xe dx dp))&&((V (Z 0x8d88924ca70a5ca6477477c66c5544241) 460064448 np dx dp)&&(V (Z 0x6548147547d38d31c5885284202702581) nt tp fe eg)))&&((V (Z 0x7d38d36527927528877068452445416c0) ke lc fc ef)&&(V (Z 0x8545c98c81c54c37c2) kq gu ea dp)))&&((ea.all (fun a=>a==fo||fc.contains a))&&([fm,fl,ft,fu,fo,fr].all (fun r=>(fo::[fm,fl,ft,fu,fr]).contains r)))))&&(((((ea.all (fun a=>a==ft||fi.contains a))&&([fm,fl,ft,fu,fr].all (fun r=>(ft::[fm,fl,fu,fr]).contains r)))&&((ea.all (fun a=>a==fu||fe.contains a))&&([fm,fl,fu,fr].all (fun r=>(fu::[fm,fl,fr]).contains r))))&&((ea.all (fun a=>a==fr||ei.contains a))&&([fm,fl,fr].all (fun r=>(fr::[fm,fl]).contains r))))&&((V (Z 0x85d79954b4ca8c98874877c6706) lw it dy ds)&&(V (Z 0x8df7595d31c5243202) ur lf dy dp))))&&(((((V (Z vs) gi kd dz dy)&&(V (Z 0x85d79a8853c54448c3703302800) tu iw dt dp))&&(([63,ga,fp,fl].all (fun r=>(fp::[63,ga,fl]).contains r))&&([63,ga,fl].all (fun r=>(63::[ga,fl]).contains r))))&&(([ga,fl].all (fun r=>(fl::[ga]).contains r))&&(V (Z vr) kd gi du dt)))&&((du.all (fun a=>a==fr||ed.contains a))&&([fr].all (fun r=>(fr::[]).contains r)))))&&((((((((V (Z 0x89d79b7177d561559164f48f80e68e50e4cc) rj ux dq dq)&&(V (Z ad9) ow wg a5 a5))&&((V (Z 0x6998197997d85958946d47138525c98c8747) ur mh a5 a5)&&(V (Z 0x85d79a5d55126c5602) ph jc dt dp)))&&((V (Z 0x6cf68e60c) 221512512 ae4 a5 a5)&&(V (Z 0x7d77944d184e48e54c6456026c0) mw ny a5 a5)))&&(([4032,fp,fm,fl,ft,fs,fu,fo,fr].all (fun r=>(fo::[4032,fp,fm,fl,ft,fs,fu,fr]).contains r))&&([4032,fp,fm,fl,ft,fs,fu,fr].all (fun r=>(fu::[4032,fp,fm,fl,ft,fs,fr]).contains r))))&&((((([4032,fp,fm,fl,ft,fs,fr].all (fun r=>(ft::[4032,fp,fm,fl,fs,fr]).contains r))&&([4032,fp,fm,fl,fs,fr].all (fun r=>(fs::[4032,fp,fm,fl,fr]).contains r)))&&((a5.all (fun a=>a==fr||ds.contains a))&&([4032,fp,fm,fl,fr].all (fun r=>(fr::[4032,fp,fm,fl]).contains r))))&&(([4032,fm,fl].all (fun r=>(4032::[fm,fl]).contains r))&&([fm,fl].all (fun r=>(fm::[fl]).contains r))))&&((a5.all (fun a=>a==fl||dw.contains a))&&(V (Z 0x8606da3ce0c2) 59978772535 tm ev eh))))&&(((((h9 59978772535 11 14 ev)&&(h9 tm 11 14 eh))&&((V (Z 0x8d55905d04ca2ca34a3c58854853042417c1181840780) ml mi et ei)&&(h9 ml 10 14 et)))&&((V (Z 0x5d159050e4cd) oy yg dr du)&&(V (Z ag5) rs oy dr dr)))&&((V (Z 0x55159071050f74f6ce2c8248) ah0 xg a5 a5)&&(V (Z 0x89d8dc85a7994503ce34c58b5ca548487) uw lm ds dp))))&&(((((V (Z 0x6da3ce248) ye uw ds ds)&&(V (Z 0x6d47523ce40c44c58b5487065c6) ag9 ak4 a5 a5))&&((V (Z 0x6548d15d07d074e8853c51035834c3702541) vg np dr dp)&&(V (Z 0x8d15d07cb34b4ca8453c5544241) 241338 ol dr dp)))&&((V (Z 0x5d08cc34b4ca7c63855440c2241201840) 95703 ol dr dp)&&(V (Z 0x44c2c6140) af0 95703 dr dr)))&&((V (Z 0x7595d344d1c52842432022c1) af7 vq ds ds)&&(ej.all (fun a=>ds.contains a))))))&&((((((((V (Z 0x59088f5ca30a8c92c64c43447c31c0140) 112347 pv dr ds)&&(V (Z 0x8925d08cc34b4ca7c63853c55440c2201241800) tf jg dr dp))&&((V (Z 0x8528cc5053c54425c25420c2800) kg gu dr dp)&&(V (Z 0x6d944b40a3c73060c1) yf yh a5 a5)))&&((V (Z 0x5cc40b586385204500) xu ti a5 a5)&&(V (Z 0x6d48525d074e8cc3c5103583543702880) rq so dr dp)))&&((V (Z 0x75b85a71155159088e30a6096454c47c21c0) ah2 ue a5 a5)&&(V (Z 0x75944d1c52842022c1) 906190902 uw ds ds)))&&(((((h9 af5 13 14 ej)&&(V (Z 0x79b7d559188f30a8c97454851c53446011812c15c14c1640) pb mi er ei))&&((h9 pb 10 14 er)&&(ec.all (fun a=>dp.contains a))))&&((V (Z 0x69481274e8cc3c5103702542880) lk iw dr dp)&&(V (Z 0x79a8853854448c2702302800740) ky iw dq dp)))&&((ev.all (fun a=>dr.contains a))&&(ev.all (fun a=>dq.contains a)))))&&(((((dr.all (fun a=>a==ft||er.contains a))&&([ft,fu,fo,fq].all (fun r=>(ft::[fu,fo,fq]).contains r)))&&((dr.all (fun a=>a==fu||ev.contains a))&&([fu,fo,fq].all (fun r=>(fu::[fo,fq]).contains r))))&&((dr.all (fun a=>a==fq||ec.contains a))&&([fo,fq].all (fun r=>(fq::[fo]).contains r))))&&((dr.all (fun a=>a==fo||eh.contains a))&&(V (Z 0x85d79a5535d35935128856453c57c44448c3703302401800) jx wc ec ef))))&&(((((V (Z 0x75b7182c92868457c1880) s3 rz a5 a5)&&(V (Z kx) ja ii ec ei))&&((h9 ij 11 14 ec)&&(V (Z ak1) kr gu a5 a5)))&&((V (Z 0x85940b8ca34a7c97098877473c7) ou it a5 a5)&&(V (Z 0x6d250f5c3442740) xh lx dt du)))&&((V (Z 0x74f60d5c94876c5640) vf vc dt dp)&&(V (Z 0x71174f60d58b5c9487) 174720 oz dt dp)))))&&((((((((V (Z 0x8c91c58853c53442c37c3281441) 174762 ld et ef)&&(V (Z 0x8606da3ce2480c2) 58888252854 vx dq dt))&&((V (Z 0x79b88f4448c3740) xh jz dr ds)&&(V (Z 0x8546547d36cf68f54d409887284703203581) s2 nf dt dx)))&&(([63,fs,fu,fo].all (fun r=>(63::[fs,fu,fo]).contains r))&&([fs,fu,fo].all (fun r=>(fo::[fs,fu]).contains r))))&&(([fs,fu].all (fun r=>(fs::[fu]).contains r))&&(V (Z 0x6545d14d17d174e8cd58b7088873c5244541) xw np dr dp)))&&(((((V (Z 0x6548d174e5cd7cd8853c5103702581541) 12247086 np dr dp)&&(V (Z 0x5d174f58b709485603) 166440 oz dr dp))&&(([fs,fu,fo,fr,fq].all (fun r=>(fq::[fs,fu,fo,fr]).contains r))&&([fs,fu,fo,fr].all (fun r=>(fu::[fs,fo,fr]).contains r))))&&((dr.all (fun a=>a==fs||et.contains a))&&([fs,fo,fr].all (fun r=>(fs::[fo,fr]).contains r))))&&(([fo,fr].all (fun r=>(fo::[fr]).contains r))&&(dr.all (fun a=>a==fr||ej.contains a)))))&&(((((V (Z 0x6da81974f8cd709887) vf kp dr dp)&&(V (Z 0x6544c86084876c73873421825423012413c0) vp oc dy dv))&&((et.all (fun a=>dy.contains a))&&(V (Z 0x88f8cd7cc2832c11c0) 45067 ks dt ds)))&&((V (Z 0x86079a8d57525905d088f50f70c4cb34a7c8) 28998217728 oj eh eb)&&(V (Z 0x5d55955123c5403302) 6656000 kn dt dp)))&&((V (Z 0x79a59088e50e70c34a7c85c48c22c1740) 24696156183 oj ev eb)&&(V (Z 0x79a88e70c7c2640) 5368729605 rl dr ds))))&&(((((V (Z 0x8927cc5ca54a2c98c63c51c54044c4341) tj pv du ds)&&(V (Z 0x5d550f74f68e5892c9708408485184302) sg xe du dp))&&((V (Z 0x5d08cc34b7c63c55835432814c1241880480840) ml kt dw dv)&&(V (Z 0x89e85e2862463043413c0) wv ov a5 a5)))&&(([4032,ga,fp,fl,fo].all (fun r=>(ga::[4032,fp,fl,fo]).contains r))&&([4032,fp,fl,fo].all (fun r=>(fo::[4032,fp,fl]).contains r))))&&(([4032,fp,fl].all (fun r=>(4032::[fp,fl]).contains r))&&([ft,fs,fu,fo,fr].all (fun r=>(fu::[ft,fs,fo,fr]).contains r))))))=AC:=by decide +kernel
abbrev q9s:=F (G c6)
abbrev q9D:=F c6
abbrev q9I:=G (G c6)
abbrev q1f:=H c6
abbrev q1m:=N (I (I q9D))
abbrev q1n:=I c6
abbrev q1G:=N (F q9s)
abbrev q1P:=F q9D
abbrev q1U:=H (G c6)
abbrev q1V:=I (G c6)
abbrev q2c:=N (I (I q1f))
abbrev q2d:=O (I q9s)
abbrev q2w:=H q1f
abbrev q2x:=F q1n
abbrev q3e:=O (F q1P)
abbrev q3f:=N (I q9s)
abbrev q3g:=G q1n
abbrev q3O:=F q1f
abbrev q3P:=G q1f
abbrev q3Q:=H q9D
abbrev q3R:=G q9D
abbrev q3S:=H q1n
abbrev q3T:=I q1n
abbrev q4g:=I q1f
abbrev q4h:=O (I q1P)
abbrev q4i:=O (G q2w)
abbrev q4j:=I q9D
abbrev q4k:=O (I q9I)
abbrev q4l:=O (F q9I)
abbrev q56:=O (G q9I)
abbrev q58:=O (H q9I)
abbrev q5a:=N (I q2x)
abbrev q5b:=O (G q2x)
lemma d0:((((((((((([ft,fs,fo,fr].all (fun r=>(fo::[ft,fs,fr]).contains r))&&([ft,fs,fr].all (fun r=>(fs::[ft,fr]).contains r)))&&(([ft,fr].all (fun r=>(ft::[fr]).contains r))&&(V (Z 0x6da8d78547d37923ce2480c2) zo xi a5 a5)))&&((V (Z 0x8528cc7c63c54435c35433412c14c1241) ww ol dr dp)&&(V (Z 0x79b54d40b5cb44a58a3093c74877458857048c47c3640840) nj jx ds dp)))&&((V (Z 0x89d8dc85b7997d845034c58b5ca549487) ll nj dp ds)&&(V (Z 0x8df7595d344d2842432022c1) yw jk a5 a5)))&&(((((V (Z 0x89d81b79a8d85912c62862462063854853045c45423c0500) ah6 nm ec ed)&&(V (Z 0x79488e48e8cb5cb44b588308406) 52626395136 ak4 a5 a5))&&((V (Z 0x7998877062c48c1740) zg ix ea ds)&&(V (Z 0x88f78e7cd8cc2892c62064855444c1500) sh zg ea ea)))&&((fe.all (fun a=>ea.contains a))&&(V (Z 0x7595d344d) 255651840 ux dq dq)))&&((dq.all (fun a=>a==4032||fe.contains a))&&(V (Z 0x8df85e4d159048f50e5cd54c1c5284183202) ab5 oh dy dp))))&&(((((V (Z 0x89d8dc81b85a7997d85ca5482c42424c11814801c0) zn ab4 a5 a5)&&([ft,fs,fo,fr,fq].all (fun r=>(fq::[ft,fs,fo,fr]).contains r)))&&(([ft,fs,fo,fr].all (fun r=>(fr::[ft,fs,fo]).contains r))&&([ft,fs,fo].all (fun r=>(ft::[fs,fo]).contains r))))&&(([fs,fo].all (fun r=>(fo::[fs]).contains r))&&([ft,fs,fu,fo,fr,fq].all (fun r=>(fs::[ft,fu,fo,fr,fq]).contains r))))&&(([ft,fu,fo,fr,fq].all (fun r=>(fu::[ft,fo,fr,fq]).contains r))&&([ft,fo,fr,fq].all (fun r=>(ft::[fo,fr,fq]).contains r)))))&&((((([fo,fr,fq].all (fun r=>(fr::[fo,fq]).contains r))&&([fo,fq].all (fun r=>(fo::[fq]).contains r)))&&((V (Z 0x74e5cc708586602480) 20805 oz dr dp)&&(V (Z 0x5958946d461148f78e7456858055c37038c2) 749912108 mh a5 a5)))&&((V (Z 0x50f5c93082c66066c54851c53425414c1640) oc tg du dy)&&(V (Z 0x81b7545518d184f485303602) lz gu du dp)))&&((V (Z 0x5c97c92c88c88855051c55832821015414c1) 12061614 pv dz ds)&&(V (Z 0x5955d55122892c92063c5403302341380) 12323823 xr ez ej))))&&((((((((ez.all (fun a=>dt.contains a))&&(dz.all (fun a=>a==fo||ez.contains a)))&&((V (Z ak3) kh kh du dz)&&(V (Z 0x5d57546d4485602) xo jc du dp)))&&((es.all (fun a=>du.contains a))&&(es.all (fun a=>dt.contains a))))&&((V (Z 0x8d77948527456020c26c0680) mr ln em ee)&&(V (Z ag6) lz it em eb)))&&(((((em.all (fun a=>dv.contains a))&&(V (Z 0x5d35535128451c52c31828c1800) oa gu dy dp))&&((V (Z 0x85d2ca54a5895c94874c66c58857036017c1640780) rv iz dy dv)&&(V (Z 0x61564f48f68e50e4cc1832021c0) lj lk ew er)))&&((V (Z 0x8c81c58855054c42c27c22815c1) xc ld ew ef)&&(V (Z 0x75454b485183602) ai9 kn du dp)))&&((V (Z 0x4d18d17cd54b8473c7485183301) ww ol du dp)&&(V (Z 0x754551485303602) yk kn du dp))))&&(((((V (Z 0x85448f6cf78e60c5c94461c54c37c2640) lv ke en ee)&&(V (Z 0x2c82888855055c48c27c14c1) xc ld eu ef))&&(([ft,fs,fu,fo,fq].all (fun r=>(fs::[ft,fu,fo,fq]).contains r))&&(du.all (fun a=>a==fq||eu.contains a))))&&(([ft,fu,fo,fq].all (fun r=>(fq::[ft,fu,fo]).contains r))&&(du.all (fun a=>a==ft||em.contains a))))&&((du.all (fun a=>a==fo||es.contains a))&&([fu,fo].all (fun r=>(fo::[fu]).contains r)))))&&(((((du.all (fun a=>a==fu||en.contains a))&&(eu.all (fun a=>dp.contains a)))&&((eu.all (fun a=>du.contains a))&&([ft,fs,fu,fo,fq].all (fun r=>(fq::[ft,fs,fu,fo]).contains r))))&&(([ft,fs,fu,fo].all (fun r=>(fu::[ft,fs,fo]).contains r))&&([ft,fs,fo].all (fun r=>(fs::[ft,fo]).contains r))))&&(([ft,fo].all (fun r=>(ft::[fo]).contains r))&&(h9 jm 12 14 en)))))&&((((((((en.all (fun a=>du.contains a))&&(h9 jm 12 14 es))&&((h9 kh 11 14 ew)&&(h9 ik 12 14 ed)))&&((h9 jm 12 14 em)&&(em.all (fun a=>du.contains a))))&&((h9 jm 12 14 eu)&&(h9 jm 12 14 du)))&&(((((V (Z 0x5d550f4c92c93488454853027c1181780) rn tg ea dy)&&(V (Z 0x48f84f50f78e80e5c94488c61c55834c34027c2101880) ac9 oh ea dp))&&((V (Z 0x81d6547d38d3708887) 6444024192 ok ea ds)&&(V (Z 0x51254c5c61c53434c2) ae7 kn ea dp)))&&((V (Z 0x81974e8cd30b708887787286) ru it ea ds)&&(V (Z 0x81250e4c83485c23022c17c1181140780) oe tg ea dy)))&&((V (Z 0x85250f4c93485c33022c17c1181140780) 11811205835 tg ea dy)&&(h9 rm 11 14 fe))))&&(((((h9 rm 11 14 fc)&&(fc.all (fun a=>ea.contains a)))&&((h9 rm 11 14 (B 3965))&&((B 3965).all (fun a=>ea.contains a))))&&((h9 mi 10 14 ei)&&(h9 rm 11 14 fi)))&&((V (Z 0x5d55952c92898858458c31037c1780) kt mi fg ei)&&(h9 kt 10 14 fg))))&&(((((h9 rm 11 14 ea)&&(h9 pf 10 14 el))&&((h9 il 13 14 ez)&&(V (Z ak3) kh kh fk ew)))&&((h9 kh 11 14 fk)&&(h9 nl 11 14 ef)))&&((V (Z 0x75b5d58458c3780) ku ku fj ek)&&(h9 ku 9 14 fj)))))&&((((((((V (Z ox) gv gv ey em)&&([63,ga,fp,fm,fl].all (fun r=>(63::[ga,fp,fm,fl]).contains r)))&&(([ga,fp,fm,fl].all (fun r=>(fl::[ga,fp,fm]).contains r))&&(V (Z 0x85e5d159048f54c7457046036c0) ll jx eu ec)))&&(([ga,fp,fm].all (fun r=>(fp::[ga,fm]).contains r))&&(h9 gh 12 14 ey)))&&((ey.all (fun a=>dp.contains a))&&(V (Z 0x81d7d7654885702581) mv tp el eg)))&&(((((dz.all (fun a=>a==fu||el.contains a))&&([ft,fu,fr,fq].all (fun r=>(fu::[ft,fr,fq]).contains r)))&&((V (Z 0x6d27856855c36038c2840500740) mr ln fj ee)&&(dz.all (fun a=>a==ft||fj.contains a))))&&(([ft,fr,fq].all (fun r=>(ft::[fr,fq]).contains r))&&(dz.all (fun a=>a==fq||ey.contains a))))&&(([fr,fq].all (fun r=>(fq::[fr]).contains r))&&(dz.all (fun a=>a==fr||ef.contains a)))))&&(((((V (Z 0x89455080e3ce4ca7c82483485c48c20c24422c1) 12250030 jg dz dp)&&(V (Z 0x75b7182c92863c53048c37c1341880) 184595147 ix dz dw))&&((V (Z 0x71155159088f48f5c43048c36031407406c0840780) yy mu dz dp)&&(V (Z 0x8603ce88e34a2487c84440c28c22c1) sk jg dz dp)))&&((V (Z kx) ja ii eo eo)&&(V (Z 0x8a15d155050e103) ki gu a5 a5)))&&((V (Z 0x8925d08cc3c5544840) jx jx dr dp)&&(dq.all (fun a=>a==63||el.contains a)))))&&((((([63,ga,fp,fl].all (fun r=>(63::[ga,fp,fl]).contains r))&&(dq.all (fun a=>a==fp||en.contains a)))&&(([ga,fp,fl].all (fun r=>(fp::[ga,fl]).contains r))&&(dq.all (fun a=>a==ga||ev.contains a))))&&(([ga,fl].all (fun r=>(ga::[fl]).contains r))&&(dq.all (fun a=>a==fl||eo.contains a))))&&((V (Z 0x8df7595d31c52842432022c1) 67628433470 vt dq dq)&&(V (Z 0x6d46525484c67045842842421c0) aj1 ak7 eg ed)))))=AC:=by decide +kernel
abbrev q9z:=F d0
abbrev q1o:=I d0
abbrev q1q:=G d0
abbrev q1t:=H d0
abbrev q1u:=N (H (I q9z))
abbrev q1N:=O (G (H q9z))
abbrev q2g:=O (F (I q9z))
abbrev q2h:=O (H (H q1q))
abbrev q2L:=G q9z
abbrev q2X:=I q1o
abbrev q3h:=F q1t
abbrev q3i:=H q9z
abbrev q3j:=F q9z
abbrev q3k:=H q1o
abbrev q3l:=G q1o
abbrev q3m:=F q1o
abbrev q3U:=H q1t
abbrev q3V:=G q1t
abbrev q3W:=I q1t
abbrev q3X:=F q1q
abbrev q3Y:=G q1q
abbrev q3Z:=I q1q
abbrev q4m:=I q9z
abbrev q4o:=H q1q
abbrev q5e:=O (H q3i)
lemma g4:((((((((V (Z 0x6086874872847045844c2640500) aj3 sd eg ed)&&((V (Z th) lh ii el eg)&&(V (Z 0x8d57948923c5304380) jz mg dw du)))&&((V (Z wy) lh ja eo ek)&&((en.all (fun a=>dq.contains a))&&(ff.all (fun a=>dx.contains a)))))&&((V (Z 0x81d7856855c2602500) 5452595205 jc dq dp)&&((dq.all (fun a=>a==fm||ff.contains a))&&(V (Z 0x8603ce2485845424c1480) s4 ml dq dt))))&&((((h9 il 13 14 dt)&&(V (Z 0x5535935d351244a3081c53c58852c43447c31822418c1800) ps tf dy dt))&&(h9 ik 12 14 ds))&&(V (Z 0x8996c57857c46038c3701740840) ut kj dv dp)))&&(((((V (Z 0x79a8994854c46028c2701740500) ta kj dv dp)&&((V (Z ak2) 7633633287 iw dv dp)&&(V (Z 0x6cf68e60c) 14180155405 wt dv dv)))&&((((h9 gh 12 14 dp)&&(V (Z 0x5d55122c92063c5443302341380) 3994575 vi a5 a5))&&(V (Z 0x6477477c66068c6685102701201880800) 7633633735 lc a5 a5))&&(V (Z 0x6996d975971830a4491c53858451842c33437c22018c1880) sj gl a5 a5)))&&((V (Z uu) jy gl a5 a5)&&((V (Z 0x7158925c48c36031407406c0840780) sn ku dw dv)&&(V (Z 0x6da75a5058455c38c2480780) ln mr a5 a5))))&&(((([63,ga,fp,fm,fl,ft,fu,fo,fr,fq].all (fun r=>(fq::[63,ga,fp,fm,fl,ft,fu,fo,fr]).contains r))&&([63,ga,fp,fm,fl,ft,fu,fo,fr].all (fun r=>(fu::[63,ga,fp,fm,fl,ft,fo,fr]).contains r)))&&([63,ga,fp,fm,fl,ft,fo,fr].all (fun r=>(fp::[63,ga,fm,fl,ft,fo,fr]).contains r)))&&([63,ga,fm,fl,ft,fo,fr].all (fun r=>(ft::[63,ga,fm,fl,fo,fr]).contains r)))))&&((((([63,ga,fm,fl,fo,fr].all (fun r=>(fo::[63,ga,fm,fl,fr]).contains r))&&(([63,ga,fm,fl,fr].all (fun r=>(fr::[63,ga,fm,fl]).contains r))&&([63,ga,fm,fl].all (fun r=>(63::[ga,fm,fl]).contains r))))&&(([ga,fm,fl].all (fun r=>(fl::[ga,fm]).contains r))&&(([ga,fm].all (fun r=>(ga::[fm]).contains r))&&([63,4032,ga,fp,fl].all (fun r=>(4032::[63,ga,fp,fl]).contains r)))))&&(([63,ga,fp,fl].all (fun r=>(fl::[63,ga,fp]).contains r))&&(([63,ga,fp].all (fun r=>(63::[ga,fp]).contains r))&&([ga,fp].all (fun r=>(fp::[ga]).contains r)))))&&((((ds.all (fun a=>a==ga||ej.contains a))&&(V (Z 0x8608df4d159050f5cd1c52842032422c1) sk ps dp dy))&&(V (Z 0x8d78547d37923ce2480c2) zq vi a5 a5))&&([fs,fr,fq].all (fun r=>(fs::[fr,fq]).contains r)))))&&(((((V (Z 0x4085862c44435c25423021403c0380500480) rq ti a5 a5)&&((V (Z kx) ja ii du dt)&&(V (Z 0x59048e88e34a4ca3045c48c21817c12012c1780800140) mi s4 dw dq)))&&((((V (Z 0x81d6547d38d35d37081c58852842c1581) 57996217728 np dw dp)&&(V (Z vs) gi kd a5 a5))&&(V (Z 0x8a1595289103) 48330181485 nm a5 a5))&&([63,4032,ga,fp,fl,ft,fs,fu,fo,fr,fq].all (fun r=>(fr::[63,4032,ga,fp,fl,ft,fs,fu,fo,fq]).contains r))))&&(([63,4032,ga,fp,fl,ft,fs,fu,fo,fq].all (fun r=>(ft::[63,4032,ga,fp,fl,fs,fu,fo,fq]).contains r))&&(([63,4032,ga,fp,fl,fs,fu,fo,fq].all (fun r=>(fu::[63,4032,ga,fp,fl,fs,fo,fq]).contains r))&&([63,4032,ga,fp,fl,fs,fo,fq].all (fun r=>(fs::[63,4032,ga,fp,fl,fo,fq]).contains r)))))&&(((([63,4032,ga,fp,fl,fo,fq].all (fun r=>(fq::[63,4032,ga,fp,fl,fo]).contains r))&&([63,4032,ga,fp,fl,fo].all (fun r=>(fl::[63,4032,ga,fp,fo]).contains r)))&&([63,4032,ga,fp,fo].all (fun r=>(fo::[63,4032,ga,fp]).contains r)))&&([63,4032,fp].all (fun r=>(4032::[63,fp]).contains r)))))=AC:=by decide +kernel
abbrev q2O:=H g4
abbrev q2P:=F g4
abbrev q2Q:=I g4
abbrev q2Y:=G g4
abbrev q5f:=N (F q2O)
lemma k6:((((((((d6 tx 4296015904 34368126980 511 0 0 3 kC)&&(d6 rd 1610612769 34376515584 255 0 0 4 kD))&&((d6 lx 1310753 8388612 255 0 0 4 kE)&&(d6 iw 22078816288 34628173844 md ko 0x21862 6 iL)))&&((d6 ln 10334765089 34376515592 si 2080 2210 7 iM)&&(d6 ku 10335027233 34387001352 ia jl 0x925864924922 9 iN)))&&((d6 kn 1048608 10485772 255 0 0 4 iO)&&(d6 ym 16417 135172 511 0 0 4 iP)))&&(((((d6 it ac6 zz md 2080 2145 6 iQ)&&(d6 ld ac7 36507225106 si 32 34 7 iR))&&((d6 mi 18253873313 36520332370 iv gp 0x228e38e5 10 iS)&&(d6 pr 22112370816 36775660800 jr jh 0x8638e3 8 iU)))&&((d6 ms 168067072 19410944 md 0 0 5 iV)&&(d6 lc 18824036385 36792434706 jr gp 0x248e38a1 8 iW)))&&((d6 pf aj8 17314118 pg gp 0x25862865 10 iX)&&(d6 aa7 27011612800 2439591488 gw 32 32 11 iY))))&&(((((d6 pn ai5 25300992 md 0 0 5 jB)&&(d6 uk ac3 4194324 511 0 0 3 jC))&&((d6 mv 22079864864 34640756756 jr gp 0x248e38e1 8 jD)&&(d6 tr 18253873185 34372324432 ia ko 0x238a2 7 jE)))&&((d6 pl 570425504 268438546 md 0 0 4 jF)&&(d6 xk ai5 25303360 ia 2080 2081 6 jG)))&&((d6 jx ab2 L8 fv gp 0x228e38a1 8 jH)&&(d6 tm 27548221473 36792643610 fz gb 0x8a69a28e68a5965 11 Qf))))&&(((((d6 kj 18790481953 34644951056 md 32 33 5 Qj)&&(d6 va 570687649 25692226 jr jh 0x861861 7 Qk))&&((d6 pm xj 141574 jr 2080 2275 8 Qm)&&(d6 wk 4294967424 36507224320 255 0 0 4 Qp)))&&((d6 yh 570425505 285215826 ia 2080 2144 6 Qq)&&(d6 sq 10368319616 36524001856 jr gp 0x238e38e1 8 Qs)))&&((d6 jy ac2 zy fv 32 32 9 Qt)&&(d6 jy ac2 zy fv 32 32 9 Qv))))=AC:=by decide +kernel
abbrev q4p:=H k6
abbrev q4q:=F k6
abbrev q4r:=G k6
abbrev q4s:=I k6
lemma k7:((((((((d6 oy xj 268643606 iv gp 0x238e38e3 8 Qw)&&(d6 kt ae5 L0 iv gy ad8 8 Qx))&&((d6 np 17750294560 36788764690 me 32 32 6 Qy)&&(d6 vw 26474479744 36791070208 ig gp 0x208a28a2 9 Qz)))&&((d6 it ac6 zz md ko 0x228a2 7 Rb)&&(d6 pv ac7 36520332306 0x7ffffff 2080 2145 6 Rg)))&&((d6 ma 605306913 25300996 ia gj 0x218638e38e4 8 Ri)&&(d6 ah3 ai7 281018388 md 0 0 5 Rl)))&&(((((d6 li ai6 297795604 jr 32 34 8 Rm)&&(d6 po 603996193 16914756 ia 32 32 7 Rn))&&((d6 zf 18824298529 36805541906 fv ib 0x259649228a2861 9 Ro)&&(d6 lf ad1 aa1 ia ko 0x228a0 7 Rp)))&&((d6 og 30804017184 34642853916 gk ib 0x249229248a2861 9 Rq)&&(d6 nl ab7 zx fw gj 0x218a48638a6 11 Rr)))&&((d6 lk 1359873 2101260 md 2080 2210 7 Rs)&&(d6 12513327 1359905 11153422 vj gy 0x8e38a1860 8 Rv))))&&(((((d6 js ab9 L3 ia jh 0x8a1862 7 Rw)&&(d6 uy ai0 27930634 fv gp 0x208628a2 8 Rx))&&((d6 wr 12885950464 2150105102 si 0 0 3 Sa)&&(d6 lf ad1 aa1 ia 32 32 6 Sb)))&&((d6 s8 638861345 25833478 gk jh 0x822861 8 Sd)&&(d6 js ab9 L3 ia jl 0x8638e38e38e1 8 Si)))&&((d6 mu 27514896417 34659631128 gk gy 0x862923824 9 Sq)&&(d6 pe 236240897 19410958 gk jh 0x8638e3 9 Sv))))&&(((((d6 oo 5972688929 34376515588 si 0 0 5 Tc)&&(d6 xl ai6 25168196 jr jh 0x861860 6 Tl))&&((d6 vi 1327265 9058630 iv gj 0x218649228a2 8 Tv)&&(d6 kv 9831448704 2164261440 md 32 33 6 Ud)))&&((d6 s5 9831448705 2164261450 jr ko 0x21863 8 Ue)&&(d6 wl 5973999616 34384904192 si 32 32 4 Uh)))&&((d6 mh ab8 34657533952 ia 2080 2209 7 Ui)&&(d6 wt 13960003585 2101260 me ko 0x208a2 7 Uk))))=AC:=by decide +kernel
abbrev q4t:=H k7
abbrev q4u:=F k7
abbrev q4v:=G k7
abbrev q4w:=I k7
lemma k8:((((((((d6 sh 1360000 2634560 ia gp 0x228a2861 7 Up)&&(d6 pm xj 141574 jr ko 0x21861 7 Uq))&&((d6 ze 18824298657 36805545042 gw 32 32 11 Ut)&&(d6 lm ab3 St ia 32 33 6 Uv)))&&((d6 wc 22113419296 36788764694 fv jh 0x8a38a2 9 Ux)&&(d6 nl ab7 zx fw ib 0x218a68a3922925 11 Uy)))&&((d6 ak7 1310721 4195668 si 0 0 4 Va)&&(d6 nm 22549889057 34372324692 fv 2080 2274 8 Vb)))&&(((((d6 yg 638582944 281546006 iv ko 0x218e3 8 Vc)&&(d6 sd 68419585 289406996 md 0 0 5 Vd))&&((d6 aj2 101974017 289931286 ia 32 33 7 Ve)&&(d6 xe ai7 281021716 me 32 33 6 Vf)))&&((d6 xr 1360000 6895424 0x3ffffffffffff gp 0x21861922 8 Vg)&&(d6 wd 18824298624 36805545024 iv gp 0x238e38a2 9 Vh)))&&((d6 ps 21475885216 36520332566 la gp 0x238e28a4 8 Vj)&&(d6 za 22113419424 36788768022 gw gb 0x9a68a38a28e69a3 11 Vk))))&&(((((d6 jx ab2 L8 fv jh 0x8e2861 8 Vs)&&(d6 pt ab8 34657537344 fv gp 0x238a2860 7 Vt))&&((d6 oi ac1 F2 gw gj 0x238e3922864 9 Wa)&&(d6 kt ae5 L0 iv jh 0x8228a2 8 Wc)))&&((d6 tk aa6 34642853888 ia 32 33 7 Wd)&&(d6 vv aa6 34642857728 fv ko 0x23821 8 We)))&&((d6 wp 22549905537 2152281430 gw gb 0x8618a2965924924 10 Wf)&&(d6 pf aj8 17314118 pg gj 0x248a4924864 9 Wg))))&&(((((d6 vt 30837571712 36790865664 fz gb 0x864925965961862 10 Wi)&&(d6 kd ad0 af1 fv gy 0x9228a2861 9 Xe))&&((d6 wg 14698151936 34387001344 me 2080 2144 6 Xl)&&(d6 kd ad0 af1 fv gy 0x8a28a1860 8 Xm)))&&((d6 aa4 31341150208 291504128 me 0 0 5 Xn)&&(d6 ag0 ah8 283315968 iv jh 0x8a28a2 6 Xt)))&&((d6 vq 772849792 283848448 gw gb 0x9659658e28a28a1 9 Xu)&&(d6 af3 1097888 15413022 ak9 gp 0x228a2962 9 Xv))))=AC:=by decide +kernel
abbrev q4x:=H k8
abbrev q4y:=F k8
abbrev q4z:=G k8
abbrev q4A:=I k8
lemma k9:((((((((d6 xp 772849824 283848478 gm gj 0x249218618a2 11 Xw)&&(d6 ag3 ai0 300625946 ig ko 0x208a2 9 Xx))&&((d6 ag1 704938145 300629594 gq gj 0x219218a4924 11 Xy)&&(d6 xq mo 300093468 fz gj 0x238e28e08e3 10 Xz)))&&((d6 af6 mn 300625950 mb 2080 2080 11 Ya)&&(d6 ag2 ah9 300629568 rp 2080 2210 9 Yb)))&&((d6 pk s7 aj4 mf gj 0x21864924922 11 Yc)&&(d6 af8 mo 300097372 gm 32 32 11 Yd)))&&(((((d6 ak6 1360001 6895454 rp gy 0x8e18a38e3 10 Ye)&&(d6 af5 rt 300629854 fy nx ad7 13 Yf))&&((d6 oh 30065868832 34374615068 fv gy 0x8a28a2922 9 Yk)&&(d6 vx 26474479776 36775865882 gw 0x820820820820820820 0x861864925965964920 10 Yo)))&&((d6 s2 25937608704 2415992858 ia 0 0 5 Yx)&&(d6 yq 30064820384 36507430686 ig ko 0x24862 8 Yz)))&&((d6 vu 30065868960 36522635038 gq gb 0x8659649238e38e3 10 Za)&&(d6 aa3 31139872769 2154377246 fz jl 0x9658a2965963 10 Zf))))&&(((((d6 af9 739557376 300097344 ig 32 32 9 Zq)&&(d6 zk 14698201088 34387139392 fw 32 32 9 Zr))&&((d6 vy ab3 34374622784 la 32 32 7 Zs)&&(d6 11983680 1359872 10623808 me 32 33 6 Zt)))&&((d6 yv aa5 St pg 32 32 7 Zu)&&(d6 yu aa5 34374623040 gw jh 0x862865 9 Zv)))&&((d6 ah7 ah8 10619648 jr 0 0 5 Zw)&&(d6 yr 31878070272 34659835712 gc ib 0x239659228a1861 11 Zx))))&&(((((d6 pk s7 aj4 mf 32 32 11 aE)&&(d6 pb ah9 27933248 iv gy 0x9248a28a0 9 aZ))&&((d6 rm 13960003713 2150118222 fz ib 0x228a28a49269a1 11 Ms)&&(d6 nf 235929728 275252992 ia ko 0x238a1 7 Nk)))&&((d6 ab6 ac3 2152202240 511 0 0 3 Np)&&(d6 ow 14194835456 2166882304 me 2080 2210 7 Nq)))&&((d6 aa2 31374704640 2439512064 vj gy 0x964921861 9 Nr)&&(d6 ac8 14194835457 2166882318 fv gp 0x218a28a2 9 Nx))))=AC:=by decide +kernel
abbrev q4B:=H k9
abbrev q4C:=F k9
abbrev q4D:=G k9
abbrev q4E:=I k9
lemma Jd:((d6 oi ac1 F2 gw gj 0x228e38e3924 9 Ov)&&((d6 yp nr 36522635294 mb 32 32 11 Pe)&&(d6 yz 22549905569 36520541526 gm ib 0x219249249238a1 10 Ph)))=AC:=by decide +kernel
lemma b5:((((((((j9 il rh rb fy)&&(j9 gl mq nh fv))&&((j9 ix uq ua ia)&&(j9 im ri rc gm)))&&((j9 jg ul ub la)&&(j9 iy uj vn gk)))&&((j9 ii rg se gk)&&(j9 gn mm mj fv)))&&(((((j9 gz mn ot fw)&&(j9 gv mo rr fv))&&((j9 iq s9 ve gk)&&(j9 jf tc sv fz)))&&((j9 gi lu lq fv)&&(j9 c9 ju lg fx)))&&((j9 ik nv oq gc)&&(j9 jn ui tz fz))))&&(((((j9 gf kc km fw)&&(j9 iz ug vl fv))&&((j9 ja ac0 aa0 gk)&&(j9 ij nr re fw)))&&((j9 je sy su ie)&&(j9 jk ud vo fz)))&&((j9 jb sw td jd)&&(j9 iu sx te fz))))&&(((((j9 ly s7 27933504 fz)&&(j9 ir rf ra gx))&&((j9 kh ah5 27790158 fz)&&(j9 jm rt wo gc)))&&((j9 kf xv wx ig)&&(j9 gh kl kk gg)))&&((j9 jo uc vm fw)&&(j9 ic ns nq gq))))=AC:=by decide +kernel
abbrev q9q:=O (H (G b5))
abbrev q9r:=F b5
abbrev q9t:=H b5
abbrev q9v:=N (G (I b5))
abbrev q1g:=I b5
abbrev q1h:=G b5
abbrev q1r:=N (H q9t)
abbrev q1w:=O (H q9r)
abbrev q1x:=O (G q9r)
abbrev q1B:=N (I q9t)
abbrev q1E:=N (H q9r)
abbrev q1J:=N (I q1g)
abbrev q1Q:=N (G q9r)
abbrev q1Z:=N (F q9t)
abbrev q21:=O (H q9t)
abbrev q23:=O (I q9t)
abbrev q28:=O (F q9r)
abbrev q2e:=N (F q1h)
abbrev q2f:=N (H q1g)
abbrev q2y:=I q1h
abbrev q2H:=N (F q9r)
abbrev q2I:=O (I q9r)
abbrev q2K:=G q1h
abbrev q2M:=O (G q1g)
abbrev q2N:=N (F q1g)
abbrev q2U:=G q9t
abbrev q31:=O (F q9t)
abbrev q3a:=N (I q9r)
abbrev q3d:=N (H q1h)
abbrev q3n:=O (I q1g)
abbrev q4L:=N q2y
abbrev q4M:=O q2y
abbrev q4N:=O q2K
abbrev q4T:=O q2U
abbrev q4Y:=N q2U
abbrev q55:=O (F q1h)
abbrev q59:=N q2K
abbrev q5c:=O (H q1g)
abbrev q5d:=O (F q1g)
lemma y0:(j9 gr lr lp fy)=AC:=by decide +kernel
lemma f7:((((((((((b3 il 32 34 13 iT)&&(b3 il 32 33 13 iZ))&&(b3 il 32 34 13 jA))&&(b3 il 32 33 13 Qg))&&((((b3 il 32 35 13 Qh)&&(b3 il 32 35 13 Qi))&&(b3 gl 32 33 9 Ql))&&(b3 gl 32 32 9 Qn)))&&((((b3 gl 32 33 9 Qo)&&(b3 gl gj 0x249228a38e4 9 Qr))&&(b3 ix gp ag8 8 Qu))&&(b3 im gb 0x8618a28a59638a6 11 Ra)))&&((((b3 jg 32 33 9 Rc)&&(b3 jg 32 33 9 Rd))&&(b3 jg 32 33 9 Re))&&(b3 jg 32 33 9 Rf)))&&(((((((b3 jg gp 0x249248a2 9 Rh)&&(b3 il gb 0x8649248e4965923 13 Rj))&&(b3 iy gj 0x218a38e5965 10 Rk))&&(b3 ii ib 0x258e59628a5963 10 Rt))&&((((b3 gn jh 0x9628a1 10 Ru)&&(b3 iy 2080 2145 8 Ry))&&(b3 iy 32 32 8 Rz))&&(b3 iy ib 0x218a48a18a28a2 8 Sc)))&&((((b3 gz gj 0x218619638a1 10 Se)&&(b3 gv 32 32 9 Sf))&&(b3 gv 32 32 9 Sg))&&(b3 gv 32 32 9 Sh)))&&((((b3 gv gy 0x9238e28a0 9 Sj)&&(b3 gv 32 33 9 Sk))&&(b3 gv gy 0x9238e28a1 9 Sl))&&(b3 gv 32 32 9 Sm))))&&(((((((b3 gv 32 31 9 Sn)&&(b3 gv ib 0x229249248e38e1 9 So))&&(b3 gz 32 32 10 Sp))&&(b3 gz 2080 2080 10 Sr))&&((((b3 gz 2080 2145 10 Ss)&&(b3 gz 32 32 10 Su))&&(b3 gz 32 32 10 Sw))&&(b3 gz gb 0x8629649218648e3 10 Sx)))&&((((b3 gz 32 32 10 Sy)&&(b3 gz 32 33 10 Sz))&&(b3 gz 32 32 10 Ta))&&(b3 gz 32 33 10 Tb)))&&((((b3 gz ib 0x22924924924862 10 Td)&&(b3 iq gb 0x8a29249249248e3 9 Te))&&(b3 ix 32 32 8 Tf))&&(b3 ix 32 32 8 Tg))))&&(((((((b3 ix 32 32 8 Th)&&(b3 ix 2080 2145 8 Ti))&&(b3 iq 32 32 9 Tj))&&(b3 iq 32 32 9 Tk))&&((((b3 iq gy 0x9249238a1 9 Tm)&&(b3 iq 32 32 9 Tn))&&(b3 iq 32 32 9 To))&&(b3 iq gb 0x8a38648e39238e1 9 Tp)))&&((((b3 jf 2080 2080 10 Tq)&&(b3 jf 2080 2144 10 Tr))&&(b3 gl gb 0x8e4924924924862 9 Ts))&&(b3 jf 2080 2080 10 Tt)))&&((((b3 jf 2080 2145 10 Tu)&&(b3 gl 32 32 8 Tw))&&(b3 gl 32 31 8 Tx))&&(b3 gl 32 30 8 Ty))))=AC:=by decide +kernel
abbrev q2i:=H f7
abbrev q2j:=F f7
abbrev q2k:=G f7
abbrev q2l:=I f7
lemma f8:((((((((((b3 gl 32 32 8 Tz)&&(b3 gl gp 0x238a28a2 8 Ua))&&(b3 jf gb 0x9659649248e2861 10 Ub))&&(b3 jf 32 32 10 Uc))&&((((b3 gi 32 32 9 Uf)&&(b3 gi 32 33 9 Ug))&&(b3 gi gj 0x219249238e2 9 Uj))&&(b3 gi gp 0x228a4861 9 Ul)))&&((((b3 gl 32 32 9 Um)&&(b3 gl 32 32 9 Un))&&(b3 gl 32 32 9 Uo))&&(b3 gl gp ag8 9 Ur)))&&((((b3 c9 gj 0x249269248e3 14 Us)&&(b3 ik 32 32 12 Uu))&&(b3 ii gj 0x248e18e2862 8 Uw))&&(b3 ik 32 32 12 Uz)))&&(((((((b3 ik gb 0x8a68e48e38e28e6 12 Vi)&&(b3 ik 32 32 12 Vl))&&(b3 ik 32 32 12 Vm))&&(b3 jn 32 32 10 Vn))&&((((b3 iy gp 0x238a2962 9 Vo)&&(b3 jn 32 32 10 Vp))&&(b3 jn 32 33 10 Vq))&&(b3 jn 32 33 10 Vr)))&&((((b3 jn gb 0x8a59648618e48e6 10 Vu)&&(b3 gn 32 32 9 Vv))&&(b3 gn 32 32 9 Vw))&&(b3 gn 32 32 9 Vx)))&&((((b3 gn gj 0x248a38e3921 9 Vy)&&(b3 gn 32 32 9 Vz))&&(b3 ik gb 0x9a69648e38a28a1 12 Wb))&&(b3 ii ko 0x208a3 8 Wh))))&&(((((((b3 gf 32 33 10 Wj)&&(b3 ii gp 0x228648e3 9 Wk))&&(b3 gf 32 32 10 Wl))&&(b3 iz 32 33 9 Wm))&&((((b3 iz gy 0x9238638a2 9 Wn)&&(b3 iz gp 0x229238e2 9 Wo))&&(b3 iz 32 33 9 Wp))&&(b3 iz gj 0x238a49238e2 9 Wq)))&&((((b3 gf 32 32 10 Wr)&&(b3 gf 32 33 10 Ws))&&(b3 gf jh 0x8e58e4 10 Wt))&&(b3 ja jh 0x823863 8 Wu)))&&((((b3 gf gb 0x9238e38e3861860 10 Wv)&&(b3 gf 32 32 10 Ww))&&(b3 gf 32 33 10 Wx))&&(b3 gf 32 32 10 Wy))))&&(((((((b3 gf 32 33 10 Wz)&&(b3 gf gp 0x238a3924 10 Xa))&&(b3 gf 32 32 10 Xb))&&(b3 gi 32 33 9 Xc))&&((((b3 gi 32 32 9 Xd)&&(b3 gi 32 32 9 Xf))&&(b3 gi jh 0x8a48a3 9 Xg))&&(b3 gf 32 32 10 Xh)))&&((((b3 gf gb 0x863963924861926 10 Xi)&&(b3 gf 32 32 10 Xj))&&(b3 gf 32 32 10 Xk))&&(b3 gf jl 0x8a48658a4923 10 Xo)))&&((((b3 ii gp 0x248a3863 8 Xp)&&(b3 gf jl 0x921964925861 10 Xq))&&(b3 gf gb 0x9258a4924961924 10 Xr))&&(b3 c9 0x20820820820820820 0x29a639259649278e3 14 Xs))))=AC:=by decide +kernel
abbrev q2m:=H f8
abbrev q2n:=F f8
abbrev q2o:=G f8
abbrev q2p:=I f8
lemma f9:((((((((((b3 gi gj 0x259248e38a2 9 Yg)&&(b3 gi gy 0x9648e28a2 9 Yh))&&(b3 gi 32 33 9 Yi))&&(b3 gi gj 0x248a49238e2 9 Yj))&&((((b3 ii gp 0x239628a3 9 Yl)&&(b3 ij ib 0x218619249a1925 11 Ym))&&(b3 je 32 32 12 Yn))&&(b3 je 32 33 12 Yp)))&&((((b3 je 32 36 12 Yq)&&(b3 je 32 33 12 Yr))&&(b3 je 32 36 12 Ys))&&(b3 jk 32 32 8 Yt)))&&((((b3 jk 2080 2276 8 Yu)&&(b3 jk 2080 2145 8 Yv))&&(b3 jk 32 33 8 Yw))&&(b3 jk 2080 2274 8 Yy)))&&(((((((b3 je gb 0x8638e59659e6963 12 Zb)&&(b3 jb 32 32 11 Zc))&&(b3 jb 32 35 11 Zd))&&(b3 jb 32 34 11 Ze))&&((((b3 jb 32 32 11 Zg)&&(b3 jb gj 0x269a58e38e3 11 Zh))&&(b3 iu gj 0x228a38e38e4 9 Zi))&&(b3 iu jh 0x8238e3 9 Zj)))&&((((b3 iu 2080 2210 9 Zk)&&(b3 iu 32 32 9 Zl))&&(b3 iu gy 0x8a29238e3 9 Zm))&&(b3 iu gy 0x9248e38e3 9 Zn)))&&((((b3 jb jl 0x9a19249269a5 11 Zo)&&(b3 ly gj 0x238a29248e3 9 Zp))&&(b3 ir 32 32 12 Zy))&&(b3 ir 32 32 12 Zz))))&&(((((((b3 ir 32 32 12 aA)&&(b3 ir 32 35 12 aB))&&(b3 ly 32 33 10 aC))&&(b3 ly ib 0x259659658a28a1 10 aD))&&((((b3 ir 32 32 12 aG)&&(b3 ir 32 34 12 aH))&&(b3 im 32 33 10 aI))&&(b3 im 2080 2146 10 aJ)))&&((((b3 im 32 33 10 aK)&&(b3 im 2080 2145 10 aL))&&(b3 im 2080 2145 10 aM))&&(b3 im 32 34 10 aO)))&&((((b3 ir gb 0x8659a29a69a2966 12 aP)&&(b3 c9 jw yc 14 aQ))&&(b3 kh gy 0x8619638e2 10 aR))&&(b3 kh 32 32 10 aS))))&&(((((((b3 jm gb 0x8659628e39a58e7 12 aT)&&(b3 gv gp 0x228a18e5 10 aU))&&(b3 jm 32 33 12 aV))&&(b3 kh gj 0x229a48e38e1 11 aW))&&((((b3 jm 32 32 12 aX)&&(b3 jm 32 34 12 aY))&&(b3 kf 32 33 10 bA))&&(b3 kf 32 33 10 bB)))&&((((b3 kf 32 33 10 bC)&&(b3 kf 32 34 10 bD))&&(b3 kf 32 34 10 bE))&&(b3 kf ib 0x239649649248a2 10 bF)))&&((((b3 jm ya xy 12 bG)&&(b3 jm gb 0x8a78e69269e79e7 12 bH))&&(b3 gh 32 32 12 Mt))&&(b3 gh 32 33 12 Mu))))=AC:=by decide +kernel
abbrev q2q:=H f9
abbrev q2r:=F f9
abbrev q2s:=G f9
abbrev q2t:=I f9
lemma g0:((((((((b3 gh 32 33 12 Mv)&&((b3 gh jw yd 12 Mw)&&(b3 gh 32 33 12 Mx)))&&((((b3 gh gb 0x9e29659628a38e6 12 My)&&(b3 gn 32 32 9 Mz))&&(b3 gn 32 32 9 Na))&&(b3 gn gy ad8 9 Nb)))&&((((b3 gn 32 33 9 Nc)&&(b3 c9 jl 0x924924964924 14 Nd))&&(b3 ij 32 32 10 Nf))&&(b3 ij jl 0x8218629248e3 10 Ng)))&&((((b3 ij 32 33 10 Nh)&&(b3 ij 32 32 10 Ni))&&(b3 ij gy 0x8e58e4924 10 Nj))&&(b3 ii gj 0x25863923924 9 Nl)))&&(((((b3 jo 32 32 10 Nm)&&((b3 ja jh 0x862864 9 Nn)&&(b3 jo 32 32 10 No)))&&((((b3 jo 32 32 10 Ns)&&(b3 jo 32 32 10 Nt))&&(b3 jo gp 0x259638a2 10 Nu))&&(b3 c9 gb 0x8e39668e39259a5 14 Nv)))&&((((b3 c9 gj 0x24925963964 14 Nw)&&(b3 c9 gy 0x8e4925965 14 Ny))&&(b3 gh 2080 2146 11 Nz))&&(b3 gh 32 32 11 Oa)))&&((((b3 gh 2080 2210 11 Ob)&&(b3 gh 2080 2145 11 Oc))&&(b3 gh 32 33 11 Od))&&(b3 gh 32 33 11 Oe))))&&(((((b3 gh 32 34 11 Of)&&((b3 gh 32 33 11 Og)&&(b3 gh 32 34 11 Oh)))&&((((b3 gh 32 34 11 Oi)&&(b3 gn gb 0x8628a28a28e18a1 8 Oj))&&(b3 gh gb 0x8a59659658e58e5 11 Ok))&&(b3 ic 32 33 10 Ol)))&&((((b3 ic ko 0x23923 10 Om)&&(b3 ic 32 34 10 On))&&(b3 ic 32 34 10 Oo))&&(b3 ic 32 35 10 Op)))&&((((b3 ic 0 0 10 Oq)&&(b3 ic 32 32 10 Os))&&(b3 ic 32 33 10 Ot))&&(b3 ic ko 0x21924 10 Ou))))&&(((((b3 gr gb 0x9659669a18a28e1 12 Ow)&&((b3 gr 2080 2210 12 Ox)&&(b3 gr 2080 2274 12 Oy)))&&((((b3 gr 2080 2144 12 Oz)&&(b3 gr 32 34 12 Pa))&&(b3 ja jh 0x8228a3 8 Pb))&&(b3 gr jl 0x9669a78e38e1 12 Pc)))&&((((b3 gr 32 34 12 Pd)&&(b3 gr 32 32 12 Pf))&&(b3 ij gy 0x8e38e28a0 9 Pg))&&(b3 gr gb 0x8618a69a68a2965 12 Pi)))&&((((b3 gr nx ad6 12 Pj)&&(b3 gr 32 34 12 Pk))&&(b3 gr 32 35 12 Pl))&&(b3 c9 jv uv 14 Pm))))=AC:=by decide +kernel
abbrev q2z:=H g0
abbrev q2A:=G g0
abbrev q2B:=F g0
abbrev q2C:=I g0
set_option maxHeartbeats 0 in
lemma r6:(((((((a7 tx 4296015904 34368126980 511 0 0 3 [] kC a5)&&(a7 rd 1610612769 34376515584 255 0 0 4 [] kD dp))&&(a7 lx 1310753 8388612 255 0 0 4 [] kE dp))&&(a7 iw 22078816288 34628173844 md ko 0x21862 6 [] iL dp))&&((((a7 ln 10334765089 34376515592 si 2080 2210 7 [] iM ee)&&(a7 kn 1048608 10485772 255 0 0 4 [] iO dp))&&(a7 ym 16417 135172 511 0 0 4 [] iP dq))&&(a7 it ac6 zz md 2080 2145 6 [] iQ ds)))&&((((a7 ld ac7 36507225106 si 32 34 7 [] iR ef)&&(a7 il rh rb fy 32 34 13 [] iT fc))&&(a7 pr 22112370816 36775660800 jr jh 0x8638e3 8 [] iU eg))&&(a7 ms 168067072 19410944 md 0 0 5 [] iV a5)))&&((((a7 lc 18824036385 36792434706 jr gp 0x248e38a1 8 [] iW ef)&&(a7 pf aj8 17314118 pg gp 0x25862865 10 [] iX el))&&(a7 aa7 27011612800 2439591488 gw 32 32 11 [] iY es))&&(a7 il rh rb fy 32 33 13 [4032] iZ es)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a7 il rh rb fy 32 34 13 [4032,fp] jA ez)&&(a7 pn ai5 25300992 md 0 0 5 [] jB dq))&&(a7 uk ac3 4194324 511 0 0 3 [] jC eb))&&(a7 mv 22079864864 34640756756 jr gp 0x248e38e1 8 [] jD eb))&&((((a7 tr 18253873185 34372324432 ia ko 0x238a2 7 [] jE eb)&&(a7 pl 570425504 268438546 md 0 0 4 [] jF a5))&&(a7 xk ai5 25303360 ia 2080 2081 6 [] jG dq))&&(a7 jx ab2 L8 fv gp 0x228e38a1 8 [] jH dv)))&&((((a7 il rh rb fy 32 33 13 [63,4032,fp] Qg eh)&&(a7 il rh rb fy 32 35 13 [63,4032,ga,fp] Qh ex))&&(a7 il rh rb fy 32 35 13 [63,4032,ga,fp,fm] Qi ee))&&(a7 kj 18790481953 34644951056 md 32 33 5 [] Qj a5)))&&((((a7 va 570687649 25692226 jr jh 0x861861 7 [] Qk a5)&&(a7 gl mq nh fv 32 33 9 [] Ql ec))&&(a7 pm xj 141574 jr 2080 2275 8 [] Qm ep))&&(a7 gl mq nh fv 32 32 9 [ga] Qn ep)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a7 gl mq nh fv 32 33 9 [ga,fm] Qo fg)&&(a7 wk 4294967424 36507224320 255 0 0 4 [] Qp dq))&&(a7 yh 570425505 285215826 ia 2080 2144 6 [] Qq a5))&&(a7 sq 10368319616 36524001856 jr gp 0x238e38e1 8 [] Qs ee))&&((((a7 jy ac2 zy fv 32 32 9 [] Qt eo)&&(a7 ix uq ua ia gp ag8 8 [] Qu dw))&&(a7 jy ac2 zy fv 32 32 9 [fu] Qv dw))&&(a7 oy xj 268643606 iv gp 0x238e38e3 8 [] Qw dq)))&&((((a7 kt ae5 L0 iv gy ad8 8 [] Qx dw)&&(a7 np 17750294560 36788764690 me 32 32 6 [] Qy dp))&&(a7 vw 26474479744 36791070208 ig gp 0x208a28a2 9 [] Qz dt))&&(a7 it ac6 zz md ko 0x228a2 7 [] Rb eb)))&&((((a7 jg ul ub la 32 33 9 [] Rc ey)&&(a7 jg ul ub la 32 33 9 [63] Rd fh))&&(a7 jg ul ub la 32 33 9 [63,fl] Re fg))&&(a7 jg ul ub la 32 33 9 [63,4032,fl] Rf ec)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((a7 pv ac7 36520332306 0x7ffffff 2080 2145 6 [] Rg ds)&&(a7 iy uj vn gk gj 0x218a38e5965 10 [] Rk fa))&&(a7 ah3 ai7 281018388 md 0 0 5 [] Rl eg))&&(a7 po 603996193 16914756 ia 32 32 7 [] Rn dq))&&((((a7 zf 18824298529 36805541906 fv ib 0x259649228a2861 9 [] Ro dx)&&(a7 lf ad1 aa1 ia ko 0x228a0 7 [] Rp dp))&&(a7 og 30804017184 34642853916 gk ib 0x249229248a2861 9 [] Rq dp))&&(a7 nl ab7 zx fw gj 0x218a48638a6 11 [] Rr eg)))&&((((a7 lk 1359873 2101260 md 2080 2210 7 [] Rs er)&&(a7 gn mm mj fv jh 0x9628a1 10 [] Ru ep))&&(a7 12513327 1359905 11153422 vj gy 0x8e38a1860 8 [] Rv du))&&(a7 js ab9 L3 ia jh 0x8a1862 7 [] Rw ds)))&&((((a7 uy ai0 27930634 fv gp 0x208628a2 8 [] Rx a5)&&(a7 iy uj vn gk 2080 2145 8 [] Ry ea))&&(a7 iy uj vn gk 32 32 8 [4032] Rz du))&&(a7 wr 12885950464 2150105102 si 0 0 3 [] Sa a5)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma B8:(((((a7 lf ad1 aa1 ia 32 32 6 [] Sb a5)&&(a7 iy uj vn gk ib 0x218a48a18a28a2 8 [4032,fp] Sc a5))&&((a7 s8 638861345 25833478 gk jh 0x822861 8 [] Sd dy)&&((a7 gz mn ot fw gj 0x218619638a1 10 [] Se ew)&&(a7 gv mo rr fv 32 32 9 [] Sf ep))))&&((a7 gv mo rr fv 32 32 9 [fm] Sg eu)&&(a7 gv mo rr fv 32 32 9 [] Sh ex)))&&((a7 js ab9 L3 ia jl 0x8638e38e38e1 8 [] Si dp)&&((a7 gv mo rr fv gy 0x9238e28a0 9 [] Sj dv)&&(a7 gv mo rr fv 32 33 9 [63,fm] Sk eh))))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((((a7 gv mo rr fv gy 0x9238e28a1 9 [63,ga,fp,fm] Sl dt)&&(a7 gv mo rr fv 32 32 9 [63,ga,fm] Sm es))&&(a7 gv mo rr fv 32 31 9 [fp,fm] Sn ec))&&(a7 gv mo rr fv ib 0x229249248e38e1 9 [ga,fp,fm] So dp))&&((((a7 gz mn ot fw 32 32 10 [fs] Sp du)&&(a7 mu 27514896417 34659631128 gk gy 0x862923824 9 [] Sq dp))&&(a7 gz mn ot fw 2080 2080 10 [fp] Sr dz))&&(a7 gz mn ot fw 2080 2145 10 [63,fp] Ss dx)))&&((((a7 gz mn ot fw 32 32 10 [63,fp,fm] Su dp)&&(a7 gz mn ot fw 32 32 10 [63,fp,fm,fq] Sw et))&&(a7 gz mn ot fw 32 32 10 [63,fp,fm,fs,fq] Sy dr))&&(a7 gz mn ot fw 32 33 10 [63,ga,fp,fm,fs,fq] Sz dq)))&&((((a7 gz mn ot fw 32 32 10 [63,ga,fp,fm,fs,fu,fq] Ta dt)&&(a7 gz mn ot fw 32 33 10 [63,ga,fp,fm,fs,fu,fo,fq] Tb dv))&&(a7 oo 5972688929 34376515588 si 0 0 5 [] Tc a5))&&(a7 ix uq ua ia 32 32 8 [] Tf eb)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t1:(((((((a7 ix uq ua ia 32 32 8 [fl] Tg ei)&&(a7 ix uq ua ia 32 32 8 [4032,fl] Th ef))&&(a7 ix uq ua ia 2080 2145 8 [63,4032,fl] Ti ds))&&(a7 iq s9 ve gk 32 32 9 [63] Tj ea))&&((((a7 iq s9 ve gk 32 32 9 [63,4032] Tk dx)&&(a7 xl ai6 25168196 jr jh 0x861860 6 [] Tl a5))&&(a7 iq s9 ve gk 32 32 9 [63,4032,fp,fm,fq] Tn dv))&&(a7 iq s9 ve gk 32 32 9 [63,4032,fp,fm,ft,fq] To dy)))&&((((a7 jf tc sv fz 2080 2080 10 [] Tq dp)&&(a7 jf tc sv fz 2080 2144 10 [fq] Tr dy))&&(a7 jf tc sv fz 2080 2080 10 [fs,fq] Tt dq))&&(a7 jf tc sv fz 2080 2145 10 [fs,fu,fq] Tu dv)))&&((((a7 gl mq nh fv 32 32 8 [] Tw dy)&&(a7 gl mq nh fv 32 31 8 [fs] Tx dv))&&(a7 gl mq nh fv 32 30 8 [ft,fs] Ty dp))&&(a7 gl mq nh fv 32 32 8 [ft,fs,fq] Tz dq)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t4:(((((((a7 gl mq nh fv gp 0x238a28a2 8 [ft,fs,fu,fq] Ua a5)&&(a7 jf tc sv fz 32 32 10 [ga,ft,fs,fu,fq] Uc a5))&&(a7 kv 9831448704 2164261440 md 32 33 6 [] Ud ex))&&(a7 s5 9831448705 2164261450 jr ko 0x21863 8 [] Ue ee))&&((((a7 gi lu lq fv 32 32 9 [] Uf em)&&(a7 gi lu lq fv 32 33 9 [fp,fl] Ug er))&&(a7 wl 5973999616 34384904192 si 32 32 4 [] Uh a5))&&(a7 mh ab8 34657533952 ia 2080 2209 7 [] Ui dq)))&&((((a7 wt 13960003585 2101260 me ko 0x208a2 7 [] Uk dv)&&(a7 gi lu lq fv gp 0x228a4861 9 [fp] Ul ek))&&(a7 gl mq nh fv 32 32 9 [] Um ep))&&(a7 gl mq nh fv 32 32 9 [fq] Un fa)))&&((((a7 gl mq nh fv 32 32 9 [fs,fu,fq] Uo fb)&&(a7 sh 1360000 2634560 ia gp 0x228a2861 7 [] Up dq))&&(a7 pm xj 141574 jr ko 0x21861 7 [] Uq dx))&&(a7 ze 18824298657 36805545042 gw 32 32 11 [] Ut ei)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t5:(((((((a7 ik nv oq gc 32 32 12 [] Uu ei)&&(a7 lm ab3 St ia 32 33 6 [] Uv dp))&&(a7 ii rg se gk gj 0x248e18e2862 8 [] Uw ds))&&(a7 wc 22113419296 36788764694 fv jh 0x8a38a2 9 [] Ux ef))&&((((a7 ik nv oq gc 32 32 12 [4032] Uz ef)&&(a7 ak7 1310721 4195668 si 0 0 4 [] Va ed))&&(a7 nm 22549889057 34372324692 fv 2080 2274 8 [] Vb ed))&&(a7 yg 638582944 281546006 iv ko 0x218e3 8 [] Vc du)))&&((((a7 sd 68419585 289406996 md 0 0 5 [] Vd ed)&&(a7 aj2 101974017 289931286 ia 32 33 7 [] Ve ed))&&(a7 xe ai7 281021716 me 32 33 6 [] Vf dp))&&(a7 xr 1360000 6895424 0x3ffffffffffff gp 0x21861922 8 [] Vg ej)))&&((((a7 ps 21475885216 36520332566 la gp 0x238e28a4 8 [] Vj eb)&&(a7 ik nv oq gc 32 32 12 [63,4032,fp] Vl eb))&&(a7 ik nv oq gc 32 32 12 [63,4032,fp,fl] Vm eg))&&(a7 jn ui tz fz 32 32 10 [] Vn ed)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t6:(((((((a7 jn ui tz fz 32 32 10 [fp] Vp ei)&&(a7 jn ui tz fz 32 33 10 [4032,fp] Vq eb))&&(a7 jn ui tz fz 32 33 10 [4032,fp,fl] Vr eg))&&(a7 jx ab2 L8 fv jh 0x8e2861 8 [] Vs dp))&&((((a7 pt ab8 34657537344 fv gp 0x238a2860 7 [] Vt a5)&&(a7 gn mm mj fv 32 32 9 [] Vv ef))&&(a7 gn mm mj fv 32 32 9 [] Vw dw))&&(a7 gn mm mj fv 32 32 9 [63,fp,fl] Vx eg)))&&((((a7 gn mm mj fv 32 32 9 [63,fl] Vz ed)&&(a7 oi ac1 F2 gw gj 0x238e3922864 9 [] Wa ds))&&(a7 kt ae5 L0 iv jh 0x8228a2 8 [] Wc dv))&&(a7 vv aa6 34642857728 fv ko 0x23821 8 [] We dq)))&&((((a7 ii rg se gk ko 0x208a3 8 [] Wh dq)&&(a7 gf kc km fw 32 33 10 [] Wj ee))&&(a7 ii rg se gk gp 0x228648e3 9 [] Wk eo))&&(a7 gf kc km fw 32 32 10 [fo] Wl eo)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a7 iz ug vl fv 32 33 9 [] Wm fb)&&(a7 iz ug vl fv gy 0x9238638a2 9 [fm] Wn fi))&&(a7 iz ug vl fv gp 0x229238e2 9 [4032,fm] Wo ek))&&(a7 iz ug vl fv 32 33 9 [4032,fm,fl] Wp em))&&((((a7 iz ug vl fv gj 0x238a49238e2 9 [4032,fp,fm,fl] Wq dv)&&(a7 gf kc km fw 32 32 10 [fu,fo] Wr ek))&&(a7 gf kc km fw 32 33 10 [ft,fu,fo] Ws eb))&&(a7 ja ac0 aa0 gk jh 0x823863 8 [] Wu dv)))&&((((a7 gf kc km fw 32 32 10 [fm,fl] Ww ei)&&(a7 gf kc km fw 32 33 10 [fm,fl,fr] Wx fe))&&(a7 gf kc km fw 32 32 10 [fm,fl,fu,fr] Wy fi))&&(a7 gf kc km fw 32 33 10 [fm,fl,ft,fu,fr] Wz fc)))&&((((a7 gf kc km fw 32 32 10 [] Xb ed)&&(a7 gi lu lq fv 32 33 9 [] Xc eh))&&(a7 gi lu lq fv 32 32 9 [ga] Xd ee))&&(a7 kd ad0 af1 fv gy 0x9228a2861 9 [] Xe dy)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a7 gi lu lq fv 32 32 9 [63,ga,fl] Xf es)&&(a7 gf kc km fw 32 32 10 [fr] Xh du))&&(a7 gf kc km fw 32 32 10 [4032,fp,fm,fl,fr] Xj dy))&&(a7 gf kc km fw 32 32 10 [4032,fp,fm,fl,fs,fr] Xk dv))&&((((a7 wg 14698151936 34387001344 me 2080 2144 6 [] Xl a5)&&(a7 kd ad0 af1 fv gy 0x8a28a1860 8 [] Xm a5))&&(a7 aa4 31341150208 291504128 me 0 0 5 [] Xn dq))&&(a7 ag0 ah8 283315968 iv jh 0x8a28a2 6 [] Xt ds)))&&((((a7 af3 1097888 15413022 ak9 gp 0x228a2962 9 [] Xv ej)&&(a7 ag3 ai0 300625946 ig ko 0x208a2 9 [] Xx dr))&&(a7 af6 mn 300625950 mb 2080 2080 11 [] Ya dr))&&(a7 ag2 ah9 300629568 rp 2080 2210 9 [] Yb ej)))&&((((a7 af8 mo 300097372 gm 32 32 11 [] Yd dr)&&(a7 gi lu lq fv gj 0x259248e38a2 9 [fo] Yg ec))&&(a7 gi lu lq fv gy 0x9648e28a2 9 [fo,fq] Yh ev))&&(a7 gi lu lq fv 32 33 9 [fu,fo,fq] Yi er)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a7 oh 30065868832 34374615068 fv gy 0x8a28a2922 9 [] Yk dp)&&(a7 je sy su ie 32 32 12 [] Yn ej))&&(a7 je sy su ie 32 33 12 [fr] Yp eh))&&(a7 je sy su ie 32 36 12 [fo,fr] Yq et))&&((((a7 je sy su ie 32 33 12 [fs,fo,fr] Yr ev)&&(a7 je sy su ie 32 36 12 [fs,fu,fo,fr] Ys ec))&&(a7 jk ud vo fz 32 32 8 [] Yt dq))&&(a7 jk ud vo fz 2080 2276 8 [fu] Yu dy)))&&((((a7 jk ud vo fz 2080 2145 8 [fs,fu] Yv dt)&&(a7 jk ud vo fz 32 33 8 [fs,fu,fo] Yw dz))&&(a7 s2 25937608704 2415992858 ia 0 0 5 [] Yx a5))&&(a7 jk ud vo fz 2080 2274 8 [63,fs,fu,fo] Yy a5)))&&((((a7 yq 30064820384 36507430686 ig ko 0x24862 8 [] Yz dr)&&(a7 jb sw td jd 32 32 11 [] Zc ej))&&(a7 jb sw td jd 32 35 11 [fr] Zd er))&&(a7 jb sw td jd 32 34 11 [ft,fr] Ze et)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a7 jb sw td jd 32 32 11 [ft,fs,fr] Zg eh)&&(a7 iu sx te fz gj 0x228a38e38e4 9 [] Zi du))&&(a7 iu sx te fz jh 0x8238e3 9 [fp] Zj dw))&&(a7 iu sx te fz 2080 2210 9 [fp,fl] Zk ea))&&((((a7 iu sx te fz 32 32 9 [4032,fp,fl] Zl dt)&&(a7 iu sx te fz gy 0x8a29238e3 9 [4032,fp,fl,fo] Zm dr))&&(a7 ly s7 27933504 fz gj 0x238a29248e3 9 [] Zp dr))&&(a7 af9 739557376 300097344 ig 32 32 9 [] Zq ec)))&&((((a7 zk 14698201088 34387139392 fw 32 32 9 [] Zr ec)&&(a7 vy ab3 34374622784 la 32 32 7 [] Zs ec))&&(a7 11983680 1359872 10623808 me 32 33 6 [] Zt dr))&&(a7 yv aa5 St pg 32 32 7 [] Zu dp)))&&((((a7 ah7 ah8 10619648 jr 0 0 5 [] Zw ec)&&(a7 ir rf ra gx 32 32 12 [] Zy ec))&&(a7 ir rf ra gx 32 32 12 [fq] Zz eh))&&(a7 ir rf ra gx 32 32 12 [fo,fq] aA ej)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a7 ir rf ra gx 32 35 12 [fo,fr,fq] aB er)&&(a7 ly s7 27933504 fz 32 33 10 [] aC fe))&&(a7 pk s7 aj4 mf 32 32 11 [] aE dq))&&(a7 ir rf ra gx 32 32 12 [ft,fo,fr,fq] aG ev))&&((((a7 ir rf ra gx 32 34 12 [ft,fu,fo,fr,fq] aH et)&&(a7 im ri rc gm 32 33 10 [] aI dy))&&(a7 im ri rc gm 2080 2146 10 [fs] aJ dt))&&(a7 im ri rc gm 32 33 10 [fs,fo] aK dv)))&&((((a7 im ri rc gm 2080 2145 10 [ft,fs,fo] aL ds)&&(a7 im ri rc gm 2080 2145 10 [ft,fs,fo,fr] aM dp))&&(a7 im ri rc gm 32 34 10 [ft,fs,fo,fr,fq] aO a5))&&(a7 kh ah5 27790158 fz gy 0x8619638e2 10 [] aR ez)))&&((((a7 kh ah5 27790158 fz 32 32 10 [fo] aS dz)&&(a7 gv mo rr fv gp 0x228a18e5 10 [] aU em))&&(a7 jm rt wo gc 32 33 12 [fo] aV em))&&(a7 kh ah5 27790158 fz gj 0x229a48e38e1 11 [] aW ew)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a7 jm rt wo gc 32 32 12 [ft,fo] aX ew)&&(a7 jm rt wo gc 32 34 12 [ft,fs,fo] aY en))&&(a7 pb ah9 27933248 iv gy 0x9248a28a0 9 [] aZ du))&&(a7 kf xv wx ig 32 33 10 [] bA en))&&((((a7 kf xv wx ig 32 33 10 [fu] bB es)&&(a7 kf xv wx ig 32 33 10 [fu,fo] bC em))&&(a7 kf xv wx ig 32 34 10 [ft,fu,fo] bD eu))&&(a7 kf xv wx ig 32 34 10 [ft,fu,fo,fq] bE ew)))&&((((a7 gh kl kk gg 32 32 12 [] Mt ec)&&(a7 gh kl kk gg 32 33 12 [ga] Mu ep))&&(a7 gh kl kk gg 32 33 12 [ga,fp,fm] Mv fh))&&(a7 gh kl kk gg 32 33 12 [ga,fp,fm,fl] Mx ey)))&&((((a7 gn mm mj fv 32 32 9 [fr] Mz ey)&&(a7 gn mm mj fv 32 32 9 [ft,fr,fq] Na el))&&(a7 gn mm mj fv 32 33 9 [fr,fq] Nc fj))&&(a7 ij nr re fw 32 32 10 [] Nf eo)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((((a7 ij nr re fw 32 33 10 [ga,fl] Nh en)&&(a7 ij nr re fw 32 32 10 [ga,fp,fl] Ni el))&&(a7 nf 235929728 275252992 ia ko 0x238a1 7 [] Nk eg))&&(a7 jo uc vm fw 32 32 10 [] Nm el))&&((((a7 jo uc vm fw 32 32 10 [63] No eo)&&(a7 ab6 ac3 2152202240 511 0 0 3 [] Np en))&&(a7 ow 14194835456 2166882304 me 2080 2210 7 [] Nq en))&&(a7 jo uc vm fw 32 32 10 [63,fl] Ns en)))&&((((a7 jo uc vm fw 32 32 10 [63,fp,fl] Nt ff)&&(a7 ac8 14194835457 2166882318 fv gp 0x218a28a2 9 [] Nx dv))&&(a7 gh kl kk gg 2080 2146 11 [] Nz dx))&&(a7 gh kl kk gg 32 32 11 [fm] Oa dr)))&&((((a7 gh kl kk gg 2080 2210 11 [ga,fm] Ob dw)&&(a7 gh kl kk gg 2080 2145 11 [ga,fm,fl] Oc dz))&&(a7 gh kl kk gg 32 33 11 [63,ga,fm,fl] Od ds))&&(a7 gh kl kk gg 32 33 11 [63,ga,fm,fl,fr] Oe dt)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r5:(((((((a7 gh kl kk gg 32 34 11 [63,ga,fm,fl,fo,fr] Of dv)&&(a7 gh kl kk gg 32 33 11 [63,ga,fm,fl,ft,fo,fr] Og du))&&(a7 gh kl kk gg 32 34 11 [63,ga,fp,fm,fl,ft,fo,fr] Oh dq))&&(a7 gh kl kk gg 32 34 11 [63,ga,fp,fm,fl,ft,fu,fo,fr] Oi dp))&&((((a7 ic ns nq gq 32 33 10 [] Ol ej)&&(a7 ic ns nq gq 32 34 10 [ga,fp] On ef))&&(a7 ic ns nq gq 32 34 10 [63,ga,fp] Oo eb))&&(a7 ic ns nq gq 32 35 10 [63,ga,fp,fl] Op ei)))&&((((a7 ic ns nq gq 0 0 10 [63,4032,ga,fp,fl] Oq ds)&&(a7 ic ns nq gq 32 32 10 [fr] Os dp))&&(a7 ic ns nq gq 32 33 10 [fr,fq] Ot dy))&&(a7 ic ns nq gq ko 0x21924 10 [fs,fr,fq] Ou a5)))&&((((a7 oi ac1 F2 gw gj 0x228e38e3924 9 [] Ov du)&&(a7 gr lr lp fy 2080 2210 12 [fp] Ox dz))&&(a7 gr lr lp fy 2080 2274 12 [63,fp] Oy ea))&&(a7 gr lr lp fy 2080 2144 12 [63,4032,fp] Oz dr)))=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma D2:(((((a7 gr lr lp fy 32 34 12 [63,4032,ga,fp] Pa dt)&&(a7 ja ac0 aa0 gk jh 0x8228a3 8 [] Pb dw))&&((a7 gr lr lp fy jl 0x9669a78e38e1 12 [63,4032,ga,fp,fo] Pc dw)&&(a7 gr lr lp fy 32 34 12 [63,4032,ga,fp,fl,fo] Pd dp)))&&((a7 yp nr 36522635294 mb 32 32 11 [] Pe dq)&&(a7 gr lr lp fy 32 32 12 [63,4032,ga,fp,fl,fs,fo,fq] Pf dq)))&&((a7 yz 22549905569 36520541526 gm ib 0x219249249238a1 10 [] Ph a5)&&((a7 gr lr lp fy 32 34 12 [63,4032,ga,fp,fl,fs,fu,fo,fq] Pk dv)&&(a7 gr lr lp fy 32 35 12 [63,4032,ga,fp,fl,fo,fq] Pl dy))))=AC:=by decide +kernel
lemma s0:d4 tx 3:=n8 (O (H q4p)) a6 (H (H r6))
lemma s1:d4 58240 3:=d9 (a3 (O (H q3o)) (b9 s0))
lemma g8:d4 sp 3:=d9 (a3 (N (H q3o)) (b9 s1))
lemma kF:U rd dp 4:=d7 (N (H q4p)) a6 (F (H r6))
lemma Jt:U wu dw 4:=a3 (O (F q3o)) kF
lemma m8:U jc dp 4:=a3 (N (F q3o)) Jt
lemma G6:U pu dp 4:=a3 (O (G q3o)) m8
lemma Co:U tw dp 4:=a3 (N (G q3o)) G6
lemma y4:U lx dp 4:=d7 (O (F q4p)) a6 (G (H r6))
lemma G7:U kp dp 4:=a3 (O (I q3o)) y4
lemma u7:U iw dp 6:=d7 (N (F q4p)) (E (a8 2047 g8) (E Co (E G7 a6))) (I (H r6))
lemma Cf:U ph dv 4:=a3 (N (H q40)) m8
lemma Cg:U ob dq 4:=a3 (O (F q40)) m8
lemma Jg:U wi dw 4:=a3 (N (F q40)) Cg
lemma Jh:U ae6 dq 4:=a3 (O (G q40)) m8
lemma Ji:U wj dw 4:=a3 (N (G q40)) Jh
lemma Ch:U ln ee 7:=d7 (O (G q4p)) (E (a9 q1D Ji) (E (a9 q1D Jg) a6)) (H (F r6))
lemma Jj:d4 wm 3:=d9 (a3 (O (H q4F)) (b9 g8))
set_option maxHeartbeats 0 in
lemma q9m:a7 ku 10335027233 34387001352 ia jl 0x925864924922 9 [] iN ek=AC:=by decide +kernel
lemma V2:U ku ek 9:=d7 (N (G q4p)) (E (a9 q2R (a3 (N (I q3o)) u7)) (E (a9 q2R (a3 (O (H q40)) m8)) (E (a9 q2R Cf) (E (a9 q4G Jg) (E (a9 q4G Ji) (E (a3 (N (I q40)) Ch) (E (a8 3999 Jj) (E (a9 q4G (a3 (N (H q4F)) G7)) a6)))))))) q9m
lemma jI:U ma en 9:=a3 (O (G q4F)) V2
lemma jJ:U zp ex 9:=a3 (N (G q4F)) jI
lemma n1:U kn dp 4:=d7 (O (I q4p)) a6 (F (F r6))
lemma v0:U ks ds 4:=a3 (O (H q3p)) n1
lemma jK:U ym dq 4:=d7 (N (I q4p)) a6 (G (F r6))
lemma J8:U ok ds 4:=a3 (N (H q3p)) jK
lemma A3:U it ds 6:=d7 (O (H q4q)) (E v0 (E J8 a6)) (I (F r6))
lemma jL:U aj7 dz 6:=a3 (O (F q3p)) A3
lemma jM:U it dw 6:=a3 (N (F q3p)) jL
lemma jN:U jt dw 6:=a3 (O (G q3p)) jM
lemma n2:U gu dp 6:=a3 (N (G q3p)) jN
lemma V3:U jq ea 6:=a3 (O (I q3p)) n2
lemma P4:U pw ds 4:=a3 (O (H q1A)) n1
lemma C0:U ld ef 7:=d7 (N (H q4q)) (E (a9 q1W P4) a6) (H (G r6))
lemma jO:U ld ei 7:=a3 (O (F q1A)) C0
lemma jP:U ov ea 6:=a3 (N (F q1A)) n2
set_option maxHeartbeats 0 in
lemma q9n:a7 mi 18253873313 36520332370 iv gp 0x228e38e5 10 [] iS ei=AC:=by decide +kernel
lemma P5:U mi ei 10:=d7 (O (F q4q)) (E (a9 (O (G q1A)) v0) (E (a9 q1X (a3 (N (I q3p)) A3)) (E (a9 q1X jP) (E (a9 q1X V3) (E jO a6))))) q9n
lemma G3:U jz ds 4:=a3 (O (H q41)) G7
lemma V4:U kp ds 4:=a3 (N (H q41)) G3
lemma P6:U rl ds 4:=a3 (O (F q41)) y4
lemma jQ:U pr eg 8:=d7 (N (F q4q)) (E (a9 q1K P6) (E (a9 q1K J8) (E (a9 q1K V4) (E (a9 q1K A3) a6)))) (G (G r6))
lemma Ci:U tp eg 8:=a3 (O (G q41)) jQ
lemma Cj:U jt ds 6:=a3 (O (I q41)) n2
lemma J9:d4 ms 5:=n8 (O (G q4q)) a6 (I (G r6))
lemma n3:d4 gu 5:=d9 (a3 (N (I q41)) (b9 J9))
lemma V5:d4 xt 5:=d9 (a3 (O (H q2Z)) (b9 n3))
lemma jR:d4 ac4 5:=d9 (a3 (N (H q2Z)) (b9 V5))
lemma V6:U lc ef 8:=d7 (N (G q4q)) (E (a9 q1W Cj) (E (a8 3070 jR) (E (a9 q1W G3) (E (a9 q1W P4) (E (a8 3070 g8) a6))))) (H (I r6))
lemma Jk:U pf el 10:=d7 (O (I q4q)) (E (a9 (O (G q2Z)) Cg) (E (a3 (N (G q41)) Ci) (E (a3 (N (I q1A)) C0) (E (a3 (O (F q2Z)) V6) (E (a9 (N (G q2Z)) (a3 (N (F q2Z)) P4)) a6))))) (F (I r6))
lemma K0:U pn dq 5:=d7 (O (H q4r)) a6 (F (H r7))
lemma jS:U ab1 dw 5:=a3 (O (H q3q)) K0
lemma jT:U ad2 dt 5:=a3 (N (H q3q)) jS
lemma Jl:U vz dt 5:=a3 (O (F q3q)) K0
lemma jU:U aa9 dt 5:=a3 (N (F q3q)) K0
lemma jV:U zj dw 4:=a3 (O (G q3q)) n1
lemma Jm:U uk eb 3:=d7 (N (H q4r)) a6 (G (H r7))
lemma G4:U kj dp 6:=a3 (O (I q3q)) u7
lemma jW:U mv eb 8:=d7 (O (F q4r)) (E (a9 q2D (a3 (N (I q3q)) G4)) (E (a9 q4H V4) (E (a9 q2D jV) (E (a9 q2D (a3 (N (G q3q)) n1)) (E Jm a6))))) (I (H r7))
lemma V7:U nt eb 8:=a3 (O (F q4I)) jW
lemma jX:U 102425 dt 4:=a3 (O (G q4I)) n1
lemma Ck:U ts dw 4:=a3 (N (G q4I)) v0
lemma Jn:U tr eb 7:=d7 (N (F q4r)) (E (a9 q2D jV) (E (a9 q2D Ck) (E (a3 (O (I q4I)) Jm) a6))) (H (F r7))
lemma Cl:U oj eb 7:=a3 (N (I q4I)) Jn
lemma jY:U aa8 eh 7:=a3 (O (H q3r)) Cl
lemma E0:d4 kg 5:=d9 (a3 (N (H q3r)) (b9 n3))
lemma Cm:U nz dv 4:=a3 (O (F q3r)) G6
lemma Jo:U my dv 4:=a3 (N (F q3r)) m8
lemma jZ:U zu dv 5:=a3 (O (G q3r)) K0
lemma K1:d4 pl 4:=n8 (O (G q4r)) a6 (F (F r7))
lemma kA:d4 ad3 4:=d9 (a3 (N (G q3r)) (b9 K1))
lemma P7:d4 xd 4:=d9 (a3 (O (I q3r)) (b9 kA))
lemma Cn:d4 xm 4:=d9 (a3 (N (I q3r)) (b9 P7))
lemma Jp:U xk dq 6:=d7 (N (G q4r)) (E (a8 3839 Cn) (E K0 a6)) (G (F r7))
lemma Jq:U wn dt 6:=a3 (O (H q42)) Jp
lemma Jr:U we dv 6:=a3 (N (H q42)) Jq
lemma kB:U jx dv 8:=d7 (O (I q4r)) (E Jr (E (a8 4031 E0) (E Cm (E Jo (E jZ a6))))) (I (F r7))
lemma K2:U rx dq 8:=a3 (O (F q42)) kB
lemma bI:U yx dt 8:=a3 (N (F q42)) K2
lemma bJ:U 172074 dt 4:=a3 (O (G q42)) n1
lemma S7:U my dr 4:=a3 (O (I q42)) y4
set_option maxHeartbeats 0 in
lemma yX:a7 tm 27548221473 36792643610 fz gb 0x8a69a28e68a5965 11 [] Qf eh=AC:=by decide +kernel
lemma Fq:U tm eh 11:=d7 (N (I q4r)) (E (a9 q9E jT) (E (a9 q9E Jl) (E (a9 q9E jU) (E (a3 (N (F q4I)) V7) (E (a9 q9E jX) (E jY (E (a9 q9E bI) (E (a9 q4O S7) (E (a9 q9E bJ) (E (a3 (N (G q42)) V7) a6)))))))))) yX
lemma bK:U py ee 9:=a3 (N (H q2S)) V2
lemma S8:d4 kj 5:=n8 (O (H q4s)) (E g8 a6) (I (G r7))
lemma Fr:d4 lj 5:=d9 (a3 (O (F q2S)) (b9 S8))
lemma B6:d4 ny 5:=d9 (a3 (N (F q2S)) (b9 Fr))
lemma I6:d4 rz 5:=d9 (a3 (O (G q2S)) (b9 B6))
lemma bM:d4 pp 5:=d9 (a3 (N (G q2S)) (b9 n3))
lemma Ah:d4 ng 5:=d9 (a3 (O (I q2S)) (b9 n3))
lemma D4:d4 oa 5:=d9 (a3 (N (I q2S)) (b9 Ah))
lemma Fs:d4 yj 5:=d9 (a3 (O (H q2T)) (b9 B6))
lemma Ai:d4 va 7:=n8 (N (H q4s)) (E I6 (E bM (E D4 (E Fs a6)))) (H (I r7))
lemma D5:d4 ke 7:=d9 (a3 (N (H q2T)) (b9 Ai))
lemma Ft:U 158118 ec 7:=a3 (O (F q2T)) C0
lemma bN:U nd dp 4:=a3 (N (F q2T)) m8
lemma Fu:U pm ep 8:=d7 (O (F q4s)) (E (a9 q4P G6) (E (a9 q4P bN) a6)) (G (I r7))
lemma bO:U 158118 fg 7:=a3 (N (G q2T)) C0
lemma N2:d4 mz 5:=d9 (a3 (O (I q2T)) (b9 B6))
lemma bP:U wk dq 4:=d7 (N (F q4s)) a6 (F (H r8))
lemma D6:U oz dp 4:=a3 (N (I q2T)) bP
lemma bQ:U yl dp 4:=a3 (O (H q30)) D6
lemma bS:d4 yh 6:=n8 (O (G q4s)) (E I6 (E K1 a6)) (G (H r8))
lemma F8:d4 ti 6:=d9 (a3 (N (H q30)) (b9 bS))
lemma bT:d4 vb 6:=d9 (a3 (N (F q30)) (b9 F8))
set_option maxHeartbeats 0 in
lemma yY:a7 gl mq nh fv gj 0x249228a38e4 9 [63,4032,ga,fm] Qr dp=AC:=by decide +kernel
lemma Aj:U kv dw 6:=a3 (O (G q30)) G4
lemma S9:U s6 dt 4:=a3 (N (G q30)) m8
lemma Ak:U sq ee 8:=d7 (N (G q4s)) (E (a9 q1D Aj) (E (a9 q1D Jt) (E (a9 (N (I q30)) S9) (E (a9 (N (I q30)) (a3 (O (I q30)) n1)) (E (a9 q1D Jg) a6))))) (I (H r8))
lemma Fv:U wf dw 4:=a3 (N (H q1Y)) D6
lemma Al:U um dw 4:=a3 (O (F q1Y)) v0
lemma Fw:U ix dw 8:=d7 (b4 q31 (G (G q2i))) (E jN (E jM (E Al (E Ck (E Fv a6))))) (F (F r8))
lemma bU:U jy dw 9:=i9 (c5 fu (N (F q1Y)) (b7 (O (I q4s)) (E (a3 (O (H q1Y)) Ak) a6) (H (F r8))) (c4 q4Q (b7 (N (I q4s)) (E Fw a6) (G (F r8)))))
lemma bV:U gl dz 9:=a3 (N (G q1Y)) bU
lemma Fx:U gl dp 9:=i9 (c5 ga q43 (b7 (b4 q1r (G (F q2i))) (E Ft a6) (F (I r7))) (c4 q44 (c5 fm q4R (b7 (b4 q1r (I (F q2i))) (E Fu a6) (I (I r7))) (c4 (O (G q1H)) (c5 4032 (N (H q1H)) (b7 (b4 q1r (H (G q2i))) (E bO a6) (H (H r8))) (c4 (O (F q1H)) (c5 63 q4S (D3 [4032,ga,fm] (a9 (O (I q1Y)) bV)) (c4 (O (H q1H)) (b7 (b4 q1r (F (G q2i))) (E G6 (E (a8 2047 I6) (E (a8 2047 N2) (E (a8 2047 bT) (E (a8 2047 (d9 (a3 (O (F q30)) (b9 F8)))) (E bN (E bQ a6))))))) yY)))))))))
lemma bW:U jy dq 9:=a3 (N (I q1H)) Fx
lemma bX:U sj dt 9:=a3 (O (H q3s)) bW
lemma Fy:U nd dq 4:=a3 (N (H q3s)) m8
lemma z8:U mg dr 4:=a3 (O (F q3s)) G6
lemma Fz:U yo dq 4:=a3 (N (F q3s)) z8
lemma Ga:U 158080 dq 4:=a3 (O (G q3s)) v0
lemma bY:U yl dq 4:=a3 (N (G q3s)) n1
lemma bZ:U oy dq 8:=d7 (O (H q4t)) (E (a8 3839 K1) (E Fz (E Ga (E Fy (E bY a6))))) (I (F r8))
lemma cA:U rs dt 8:=a3 (O (I q3s)) bZ
lemma cB:U ad4 dw 4:=a3 (N (I q3s)) D6
lemma F9:d4 lw 5:=d9 (a3 (O (H q3t)) (b9 n3))
lemma cC:U ad5 dw 4:=a3 (O (F q3t)) v0
lemma cD:U kt dw 8:=d7 (N (H q4t)) (E (a8 4063 (d9 (a3 (N (F q3t)) (b9 J9)))) (E (a8 4063 F9) (E Ji (E cC (E cB (E (a3 (N (H q3t)) n1) a6)))))) (H (G r8))
lemma Am:U ml dt 8:=a3 (O (G q3t)) cD
lemma Gb:U nz dt 4:=a3 (N (G q3t)) S9
lemma N3:d4 pd 6:=d9 (a3 (N (H q3u)) (b9 F8))
lemma An:d4 ue 6:=d9 (a3 (O (F q3u)) (b9 N3))
lemma Ao:U nj dt 8:=a3 (N (F q3u)) K2
lemma Ap:d4 it 5:=d9 (a3 (O (G q3u)) (b9 n3))
lemma I7:U np dp 6:=d7 (O (F q4t)) (E (a8 2047 (d9 (a3 (N (G q3u)) (b9 Ap)))) a6) (F (G r8))
lemma cE:U vw dt 9:=d7 (N (F q4t)) (E (a8 3583 An) (E (a3 (O (I q3u)) I7) (E (a3 (N (I q3u)) Jp) (E Jq (E Ao a6))))) (G (G r8))
set_option maxHeartbeats 0 in
lemma yZ:a7 im ri rc gm gb 0x8618a28a59638a6 11 [] Ra dt=AC:=by decide +kernel
lemma cF:U im dt 11:=d7 (b4 q1Z (I (G q2i))) (E Gb (E Am (E (a8 3583 D5) (E Jl (E jT (E (a3 (O (I q3t)) kB) (E (a3 (N (I q3t)) cD) (E (a3 (O (H q3u)) K2) (E cE (E (a3 (O (H q3v)) cE) a6)))))))))) yZ
lemma Gc:U it eb 7:=d7 (O (G q4t)) (E (a9 q4H v0) (E (a9 q4H J8) (E (a9 q2D Fv) a6))) (I (G r8))
lemma cG:U zd dp 4:=a3 (N (F q3v)) J8
lemma Gd:U ki dp 6:=a3 (O (G q3v)) n2
lemma T0:U pv ds 6:=d7 (N (G q4t)) (E v0 (E P4 a6)) (H (H r9))
lemma I8:U ol dp 6:=a3 (N (G q3v)) T0
set_option maxHeartbeats 0 in
lemma zA:a7 jg ul ub la gp 0x249248a2 9 [63,4032,ga,fl] Rh dp=AC:=by decide +kernel
lemma Aq:U jg dp 9:=i9 (c5 63 q4S (b7 (b4 q4T (H (I q2i))) (E (a3 (N (H q3v)) Gc) a6) (H (I r8))) (c4 q45 (c5 fl (O q4U) (b7 (b4 q4T (F (I q2i))) (E (a3 (O (F q3v)) C0) a6) (F (I r8))) (c4 (N q4U) (c5 4032 (N (H q1H)) (b7 (b4 q4T (G (I q2i))) (E bO a6) (G (I r8))) (c4 (N (H q1R)) (c5 ga q43 (b7 (b4 q4T (I (I q2i))) (E Ft a6) (I (I r8))) (c4 (O (H q1R)) (b7 (b4 q4T (H (H q2j))) (E Gd (E (a3 (O (I q3v)) I8) (E cG (E bQ (E (a3 (N (I q3v)) n1) a6))))) zA)))))))))
lemma Ge:U tf dt 9:=a3 (N (G q1R)) Aq
lemma Gf:U mz dq 6:=a3 (O (I q1R)) u7
lemma Ar:d4 ae2 3:=d9 (a3 (N (I q1R)) (b9 s0))
lemma Gg:U ny dq 6:=a3 (N (H q32)) u7
lemma zB:a7 ma 605306913 25300996 ia gj 0x218638e38e4 8 [] Ri dq=AC:=by decide +kernel
lemma N4:U ma dq 8:=d7 (O (I q4t)) (E (a8 3839 Ar) (E Cg (E Jh (E Fy (E (a3 (O (H q32)) m8) (E Gg (E Gf a6))))))) zB
lemma cH:U py dt 8:=a3 (O (F q32)) N4
lemma D7:d4 lv 7:=d9 (a3 (N (G q32)) (b9 Ai))
set_option maxHeartbeats 0 in
lemma zC:a7 il rh rb fy gb 0x8649248e4965923 13 [63,4032,ga,fp,fm,fl] Rj dt=AC:=by decide +kernel
lemma Gh:U il dt 13:=i9 (c5 4032 (N (H q20)) (b7 (b4 q21 (H (H q2i))) (E (a3 (O (I q1A)) P5) a6) (F (G r6))) (c4 q46 (c5 fp q4V (b7 (b4 q21 (F (H q2i))) (E (d7 (N (I q4q)) (E (a3 (O (I q2Z)) Jk) a6) (G (I r6))) a6) (I (I r6))) (c4 (O (H q20)) (c5 63 q4W (b7 (b4 q21 (G (H q2i))) (E (a3 (N (I q2Z)) Jk) a6) (H (H r7))) (c4 (O (I q1L)) (c5 ga q4X (b7 (b4 q21 (I (H q2i))) (E Fq a6) (H (G r7))) (c4 (O (G q1L)) (c5 fm (N (H q1L)) (b7 (b4 q21 (H (F q2i))) (E jJ a6) (F (G r7))) (c4 (O (F q1L)) (c5 fl (N (I q32)) (b7 (b4 q21 (F (F q2i))) (E bK a6) (G (G r7))) (c4 (O (H q1L)) (b7 (b4 q21 (F (H q2j))) (E bX (E cH (E (a8 3583 D5) (E (a8 3583 (d9 (a3 (O (I q32)) (b9 D7)))) (E cA (E Ge (E Am (E (a3 (N (F q32)) K2) (E (a3 (O (G q32)) K2) (E cF a6)))))))))) zC)))))))))))))
lemma As:U ni dy 4:=a3 (N (G q20)) y4
lemma cI:U ry dy 4:=a3 (O (I q20)) G6
lemma cJ:U od dy 6:=a3 (N (I q20)) G4
lemma cK:U lj dy 6:=a3 (O (H q2E)) u7
lemma N5:U jt eb 7:=a3 (N (H q2E)) Gc
lemma cL:U 51118272 du 4:=a3 (N (F q2E)) cG
lemma cM:U ae9 dx 4:=a3 (O (G q2E)) cL
lemma zD:a7 li ai6 297795604 jr 32 34 8 [] Rm eg=AC:=by decide +kernel
lemma Gi:U li eg 8:=d7 (O (H q4u)) (E (d7 (N (I q4t)) a6 (G (H r9))) a6) zD
lemma At:U po dq 7:=d7 (N (H q4u)) (E Gf a6) (I (H r9))
lemma T1:U so dp 7:=a3 (N (H q3w)) At
lemma Gj:U vk dr 7:=a3 (O (F q3w)) T1
lemma cN:U ah4 dx 7:=a3 (N (F q3w)) Gj
lemma Au:d4 lc 7:=d9 (a3 (O (G q3w)) (b9 D7))
lemma cO:U kz dx 6:=a3 (N (G q3w)) A3
lemma T2:U jj dp 6:=a3 (O (I q3w)) n2
lemma cP:U jj dx 6:=a3 (N (I q3w)) T2
lemma cQ:U ac5 dx 4:=a3 (N (H q47)) n1
lemma cR:U lf dp 7:=d7 (N (F q4u)) (E n2 (E m8 (E Co a6))) (F (F r9))
lemma Av:U ji dp 6:=a3 (O (F q47)) n2
lemma cS:U og dp 9:=d7 (O (G q4u)) (E T1 (E cR (E u7 (E Av (E m8 (E Co (E n2 (E n1 (E G7 a6))))))))) (G (F r9))
lemma cT:U lh dx 9:=a3 (N (F q47)) cS
lemma cU:U nl eg 11:=d7 (N (G q4u)) (E (a9 q1K P6) (E Gi (E (a9 q22 cN) (E (a9 q22 (d7 (O (F q4u)) (E (a8 4079 Au) (E cN (E cO (E cP (E (a3 (O (H q47)) G4) (E cQ (E cM (E (a8 4079 g8) (E (a8 4079 Jj) a6))))))))) (H (F r9)))) (E (a9 q22 cP) (E Ci (E (a9 q22 cT) a6))))))) (I (F r9))
lemma cV:U ob dr 4:=a3 (N (I q47)) y4
lemma cW:U ab0 dy 4:=a3 (O (H q33)) cV
lemma T3:U ob dv 4:=a3 (O (F q33)) m8
lemma I9:U lk er 7:=d7 (O (I q4u)) (E (a9 (N (F q33)) z8) (E (a9 (O (G q33)) T3) a6)) (H (G r9))
lemma cX:U ip dy 6:=a3 (N (I q33)) n2
set_option maxHeartbeats 0 in
lemma zE:a7 ii rg se gk ib 0x258e59628a5963 10 [] Rt fd=AC:=by decide +kernel
lemma cY:U ii fd 10:=d7 (b4 q23 (I (H q2j))) (E (a9 q24 (a3 (O (I q47)) A3)) (E (a9 q24 cW) (E (a9 (O (F q3x)) (a3 (N (H q33)) n1)) (E (a3 (N (G q33)) I9) (E (a3 (O (I q33)) I9) (E (a9 (O (F q3x)) cB) (E (a9 q24 cI) (E (a9 q24 cX) (E (a9 q24 (a3 (O (H q3x)) J8)) a6))))))))) zE
lemma cZ:U lh fb 10:=a3 (N (F q3x)) cY
lemma dB:U gn ep 10:=d7 (b4 q1B (H (F q2j))) (E (a3 (N (G q3x)) Ak) (E (a3 (O (I q3x)) N5) (E (a3 (N (I q3x)) Ch) (E (a9 q4P D6) a6)))) (F (G r9))
lemma Aw:d4 xx 6:=d9 (a3 (N (H q3y)) (b9 N3))
lemma dC:d4 vk 6:=d9 (a3 (O (F q3y)) (b9 F8))
lemma D8:d4 mx 5:=d9 (a3 (N (F q3y)) (b9 n3))
lemma N6:U mg du 4:=a3 (O (G q3y)) m8
lemma T4:U vc dp 4:=a3 (N (G q3y)) m8
lemma T5:U lx du 4:=a3 (O (I q3y)) T4
lemma y3:d4 jp 5:=d9 (a3 (N (I q3y)) (b9 B6))
lemma N7:d4 iw 5:=d9 (a3 (O (H q3z)) (b9 y3))
lemma N8:U js ds 7:=d7 (O (H q4v)) (E G3 (E (a8 3071 S8) (E (a8 3071 N7) (E V4 a6)))) (I (G r9))
lemma Ax:U mt dy 7:=a3 (N (H q3z)) N8
lemma Gk:U ms du 6:=a3 (O (F q3z)) n2
lemma dD:d4 ai8 6:=d9 (a3 (N (F q3z)) (b9 F8))
lemma Ay:d4 pc 7:=d9 (a3 (O (G q3z)) (b9 D7))
lemma G0:d4 jj 5:=d9 (a3 (N (G q3z)) (b9 n3))
lemma dE:d4 aj6 5:=d9 (a3 (O (I q3z)) (b9 G0))
lemma Az:d4 uy 8:=n8 (N (H q4v)) (E J9 (E dE (E Fs (E dD (E Ay a6))))) (H (I r9))
lemma Ba:U ip ea 6:=a3 (N (I q3z)) A3
lemma o7:d4 ip 5:=d9 (a3 (N (H q3A)) (b9 n3))
lemma w4:d4 jq 5:=d9 (a3 (O (F q3A)) (b9 n3))
lemma N9:d4 kz 5:=d9 (a3 (N (F q3A)) (b9 V5))
lemma Bb:d4 od 5:=d9 (a3 (O (G q3A)) (b9 y3))
lemma dF:d4 wr 3:=n8 (O (F q4v)) a6 (I (I r9))
lemma O0:d4 xg 3:=d9 (a3 (N (G q3A)) (b9 dF))
lemma Gl:d4 ak4 3:=d9 (a3 (O (I q3A)) (b9 O0))
lemma T6:d4 vd 3:=d9 (a3 (N (I q3A)) (b9 Gl))
lemma dG:d4 lf 6:=n8 (N (F q4v)) (E n3 a6) (O (H B8))
lemma T7:d4 mh 6:=d9 (a3 (O (H q9w)) (b9 dG))
lemma O1:d4 iy 8:=d9 (i9 (c5 4032 q34 (b7 (b4 q4Y (F (F q2j))) (E V3 (E Ba a6)) (F (I r9))) (c4 q46 (c5 fp q25 (b7 (b4 q4Y (G (F q2j))) (E (a3 (O (H q3A)) T1) a6) (G (I r9))) (c4 (O (H q20)) (b7 (b4 q4Y (I (F q2j))) (E (b9 o7) (E (b9 w4) (E (b9 y3) (E (b9 N9) (E (b9 N3) (E (b9 Bb) (E (b9 T6) (E (b9 Fr) (E (b9 (d9 (a3 (N (H q9w)) (b9 T7)))) a6))))))))) (N (H B8))))))))
lemma Bc:d4 pe 8:=d9 (a3 (O (G q9w)) (b9 O1))
lemma J0:d4 sf 5:=d9 (a3 (N (G q9w)) (b9 n3))
lemma dH:U s8 dy 8:=d7 (O (G q4v)) (E (a8 3967 Aw) (E (a8 3967 dD) (E (a8 3967 J0) (E Ax a6)))) (O (F B8))
lemma Bd:U pa dx 8:=a3 (O (H q3B)) cH
lemma Gm:U pc eu 8:=a3 (O (F q3B)) V6
lemma dI:U zw dp 4:=a3 (O (G q3B)) y4
lemma Gn:U jz dp 4:=a3 (N (G q3B)) G3
lemma dJ:U zv dp 4:=a3 (O (I q3B)) y4
lemma J1:U js dp 8:=d7 (N (G q4v)) (E u7 (E G7 (E Co (E dI (E Gn (E dJ (E kF (E G4 a6)))))))) (O (I B8))
lemma Go:U pa dv 8:=a3 (N (I q3B)) J1
lemma Be:U lk dv 6:=a3 (O (H q2F)) G4
lemma dK:d4 uz 5:=d9 (a3 (O (F q2F)) (b9 I6))
lemma Gp:U gv dz 9:=a3 (N (F q2F)) (d7 (b4 q1E (H (I q2j))) (E Go (E Be (E (a3 (N (H q2F)) cX) (E (a8 4031 N2) (E (a8 4031 dK) (E T3 a6)))))) (O (N (I B8))))
lemma dL:U kg eh 7:=a3 (N (G q2F)) N5
lemma dM:U pa dt 7:=a3 (O (I q2F)) N8
lemma dN:U kg dt 6:=a3 (N (I q2F)) n2
lemma dP:d4 aj5 5:=d9 (a3 (N (H q2G)) (b9 B6))
lemma dQ:U ai1 dt 4:=a3 (O (F q2G)) y4
lemma Bf:U lv es 8:=a3 (N (F q2G)) V6
lemma dR:U gv dt 9:=i9 (c5 fm (N (H q1L)) (b7 (b4 q1E (I (G q2j))) (E (a9 (N (F q3B)) Bd) a6) (N (G B8))) (c4 q48 (c5 63 q4W (D3 [fm] (a9 q49 Gp)) (c4 (O (I q2G)) (c5 ga q4X (b7 (b4 q1E (F (I q2j))) (E dL a6) (N (N (I B8)))) (c4 (N (G q2G)) (c5 fp q4V (b7 (b4 q1E (I (I q2j))) (E Bf a6) (F (H t0))) (c4 (O (G q2G)) (b7 (b4 q1E (G (I q2j))) (E dM (E dN (E (a3 (O (H q2G)) u7) (E (a8 3583 D8) (E (a8 3583 dP) (E dQ a6)))))) (H (H t0)))))))))))
lemma Bg:U gv dr 9:=a3 (O (H q3C)) dR
lemma Gq:U mx dp 6:=a3 (O (F q3C)) n2
lemma T8:U af2 dp 4:=a3 (N (F q3C)) J8
lemma Gr:U gv dp 9:=i9 (c5 fm q4R (b7 (b4 q1E (F (G q2j))) (E (a9 (N (H q3B)) Bd) a6) (N (N (F B8)))) (c4 q48 (c5 fp (N (G q3C)) (b7 (b4 q1E (G (G q2j))) (E Gm a6) (O (G B8))) (c4 (O (I q3C)) (c5 ga q43 (b7 (b4 q1E (H (H q2k))) (E (a9 q1M Bg) a6) (G (H t0))) (c4 (O (G q3C)) (b7 (b4 q1E (F (H q2k))) (E (a8 2047 Ay) (E (a8 2047 B6) (E (a8 2047 N2) (E (a8 2047 E0) (E n1 (E T8 (E T4 (E m8 (E Gq a6))))))))) (I (H t0)))))))))
lemma Gs:U gv du 9:=a3 (N (I q3C)) Gr
lemma Gt:d4 px 5:=d9 (a3 (O (F q2u)) (b9 B6))
lemma dS:U sn dp 8:=a3 (N (F q2u)) J1
lemma Bh:U mu dp 9:=d7 (O (I q4v)) (E D6 (E dS (E (a8 2047 Gt) (E T4 (E T2 (E T1 a6)))))) (F (F t0))
lemma dT:U mt dx 8:=a3 (N (G q2u)) N4
set_option maxHeartbeats 0 in
lemma zF:a7 pe 236240897 19410958 gk jh 0x8638e3 9 [] Sv et=AC:=by decide +kernel
lemma dU:U pe et 9:=d7 (N (I q4v)) (E (a8 3963 J9) (E (a8 3963 dE) (E (a8 3963 J0) (E (a9 (O (I q2u)) Gj) a6)))) zF
set_option maxHeartbeats 0 in
lemma zG:a7 gz mn ot fw gb 0x8629649218648e3 10 [63,ga,fp,fm,fq] Sx dy=AC:=by decide +kernel
lemma Gu:d4 ta 5:=d9 (a3 (N (H q4J)) (b9 N7))
lemma Gv:d4 oo 5:=n8 (O (H q4w)) a6 (G (I t0))
lemma J2:d4 mr 5:=d9 (a3 (O (F q4J)) (b9 Gv))
lemma Gw:d4 lz 5:=d9 (a3 (N (F q4J)) (b9 Ap))
set_option maxHeartbeats 0 in
lemma zH:a7 gz mn ot fw ib 0x22924924924862 10 [63,ga,fp,fm,ft,fs,fu,fo,fq] Td a5=AC:=by decide +kernel
lemma Bi:d4 gz 10:=d9 (i9 (c5 fp q25 (c5 fs (O q4K) (b7 (b4 q1w (H (G q2j))) (E (a9 q4Z (d7 (N (I q4u)) (E (a8 4087 D7) (E (a8 4087 Aw) (E (a8 4087 dC) (E (a8 4087 D8) (E N6 (E T5 a6)))))) (G (G r9)))) (E (a9 q26 Ax) (E (a9 q4Z Gk) (E (a9 q26 As) (E (a8 3959 Az) (E (a8 3959 Bc) (E (a9 q26 dH) a6))))))) (O (N (F B8)))) (c4 (N q4K) (b7 (b4 q1w (G (H q2k))) (E Gs a6) (H (F t0))))) (c4 q35 (c5 63 q36 (b7 (b4 q1w (I (H q2k))) (E Gp (E (a3 (O (G q2u)) Bh) a6)) (G (F t0))) (c4 (N (F q1C)) (c5 fm q4a (b7 (b4 q1w (H (F q2k))) (E dT (E Bd a6)) (I (F t0))) (c4 (N (H q1C)) (c5 fq q1O (b7 (b4 q1w (F (F q2k))) (E Gr a6) (H (G t0))) (c4 (N (I q9G)) (c5 fs q1I (c5 ga (N (I q2u)) (b7 (b4 q1w (G (F q2k))) (E dU a6) (F (G t0))) (c4 (O (H q4J)) (b7 (b4 q1w (I (F q2k))) (E (a8 3967 Aw) (E (a8 3967 dC) (E (a8 3967 D8) (E (a8 3967 Az) (E (a8 3967 Bc) (E (a8 3967 J9) (E (a8 3967 J0) (E As (E Ax (E dH a6)))))))))) zG))) (c4 (N (G q9G)) (c5 ga q37 (b7 (b4 q1w (H (G q2k))) (E Bg a6) (G (G t0))) (c4 (N (F q9G)) (c5 fu q27 (b7 (b4 q1w (F (G q2k))) (E N4 a6) (I (G t0))) (c4 (N (H q9G)) (c5 fo q1F (b7 (b4 q1w (G (G q2k))) (E dR a6) (H (I t0))) (c4 (N (I q4J)) (c5 ft q1z (b7 (b4 q1w (I (G q2k))) (E Go a6) (F (I t0))) (c4 (N (G q4J)) (b7 (b4 q1w (H (I q2k))) (E (b9 Ay) (E (b9 Bc) (E (b9 J0) (E (b9 N2) (E (b9 Gu) (E (b9 J2) (E (b9 D8) (E (b9 Gw) (E (b9 D7) a6))))))))) zH))))))))))))))))))))
lemma Gx:U ak8 du 4:=a3 (N (G q1C)) n1
lemma Gy:U jc du 4:=a3 (O (I q1C)) G7
lemma T9:U ni du 4:=a3 (N (I q1C)) m8
lemma Bj:U xn du 4:=a3 (O (H q1S)) N6
lemma Gz:U ak5 du 4:=a3 (N (H q1S)) Gx
lemma Bk:U pp du 6:=a3 (O (F q1S)) n2
lemma Ha:U lj du 6:=a3 (N (F q1S)) u7
set_option maxHeartbeats 0 in
lemma zI:a7 iq s9 ve gk gb 0x8a29249249248e3 9 [] Te du=AC:=by decide +kernel
lemma dV:U iq du 9:=d7 (b4 q28 (F (I q2k))) (E (a8 4087 D4) (E (a8 4087 Fs) (E Gx (E T5 (E Gy (E T9 (E Bj (E Gz (E Bk (E Ha a6)))))))))) zI
lemma dW:U iq dz 9:=a3 (O (G q1S)) dV
lemma O2:U ix ds 8:=i9 (c5 fl q38 (b7 (b4 q31 (G (I q2k))) (E N5 a6) (I (I t0))) (c4 q50 (c5 4032 q4b (b7 (b4 q31 (I (I q2k))) (E jO a6) (H (H t1))) (c4 (O (H q1T)) (c5 63 q4c (b7 (b4 q31 (H (H q2l))) (E C0 a6) (F (H t1))) (c4 (O (I q1S)) (b7 (b4 q31 (F (H q2l))) (E Cj (E A3 a6)) (G (H t1)))))))))
lemma O3:U oc dv 8:=a3 (N (F q1T)) O2
lemma dX:d4 ai4 4:=d9 (a3 (N (G q1T)) (b9 P7))
lemma Hb:d4 xl 6:=n8 (N (H q4w)) (E J2 (E dX (E Cn (E P7 a6)))) (F (F t1))
set_option maxHeartbeats 0 in
lemma zJ:a7 iq s9 ve gk gy 0x9249238a1 9 [63,4032,fp,fm] Tm dp=AC:=by decide +kernel
lemma dY:U mt dv 8:=a3 (O (I q1T)) J1
lemma J3:U tg dy 8:=a3 (N (I q1T)) Fw
lemma dZ:d4 vh 7:=d9 (a3 (O (H q3D)) (b9 Au))
lemma Hc:d4 yn 5:=d9 (a3 (N (H q3D)) (b9 n3))
set_option maxHeartbeats 0 in
lemma zK:a7 iq s9 ve gk gb 0x8a38648e39238e1 9 [63,4032,fp,fm,ft,fs,fq] Tp a5=AC:=by decide +kernel
lemma Hd:d4 iq 9:=d9 (i9 (c5 63 q36 (D3 [] dW) (c4 q45 (c5 4032 q34 (b7 (b4 q28 (G (H q2l))) (E (a3 (O (G q1T)) O3) a6) (I (H t1))) (c4 (N (I q3D)) (c5 fm q4a (b7 (b4 q28 (I (H q2l))) (E dT a6) (H (F t1))) (c4 (O (I q3D)) (c5 fp q25 (D3 [63,4032,fm] dV) (c4 (N (G q3D)) (c5 fq q1O (b7 (b4 q28 (H (F q2l))) (E (a8 2047 Ai) (E (a8 2047 Hb) (E (a8 2047 D4) (E m8 (E y4 (E G6 a6)))))) zJ) (c4 (O (G q3D)) (c5 ft q1z (b7 (b4 q28 (F (F q2l))) (E dY a6) (G (F t1))) (c4 (N (F q3D)) (c5 fs q1I (b7 (b4 q28 (G (F q2l))) (E J3 a6) (I (F t1))) (c4 (O (F q3D)) (b7 (b4 q28 (I (F q2l))) (E (b9 Ai) (E (b9 V5) (E (b9 bM) (E (b9 dX) (E (b9 Hc) (E (b9 Gu) (E (b9 Cn) (E (b9 dZ) (E (b9 J2) (E (b9 Hb) a6)))))))))) zK))))))))))))))))
lemma U0:d4 sr 9:=d9 (a3 (O (H q3E)) (b9 Hd))
lemma eA:U oe dy 8:=a3 (N (H q3E)) O2
lemma eB:U 29120 dq 4:=a3 (N (F q3E)) n1
set_option maxHeartbeats 0 in
lemma zL:a7 gl mq nh fv gb 0x8e4924924924862 9 [] Ts dq=AC:=by decide +kernel
lemma eC:U gl dq 9:=d7 (b4 q1r (G (G q2l))) (E Gf (E At (E bY (E jK (E Fy (E (a3 (O (F q3E)) Gz) (E Fz (E Ga (E eB (E (a8 3839 Hc) a6)))))))))) zL
lemma He:U tb dv 8:=a3 (N (G q3E)) O3
lemma Hf:U 24966 dr 4:=a3 (O (I q3E)) v0
lemma Hg:d4 ru 5:=d9 (a3 (N (I q3E)) (b9 J0))
lemma G1:d4 uo 5:=d9 (a3 (O (H q3F)) (b9 G0))
set_option maxHeartbeats 0 in
lemma zM:a7 vi 1327265 9058630 iv gj 0x218649228a2 8 [] Tv a5=AC:=by decide +kernel
lemma U1:d4 vi 8:=n8 (O (F q4w)) (E D4 (E G1 (E V5 (E Ar (E (d9 (a3 (N (H q3F)) (b9 s0))) (E F8 (E Aw a6))))))) zM
lemma Bl:d4 tv 8:=d9 (a3 (O (F q3F)) (b9 U1))
lemma Hh:d4 gl 8:=d9 (i9 (c5 fs q1I (b7 (b4 q1r (F (I q2l))) (E (a3 (N (F q3F)) At) a6) (H (I t1))) (c4 (N q4K) (c5 ft q1z (b7 (b4 q1r (G (I q2l))) (E He a6) (F (I t1))) (c4 (N (I q3F)) (c5 fq q1O (b7 (b4 q1r (I (I q2l))) (E Fx a6) (G (I t1))) (c4 (O (I q3F)) (c5 fu q27 (b7 (b4 q1r (H (H q2m))) (E At a6) (I (I t1))) (c4 (N (G q3F)) (b7 (b4 q1r (F (H q2m))) (E (b9 I6) (E (b9 J0) (E (b9 N2) (E (b9 Hc) (E (b9 (d9 (a3 (O (G q3F)) (b9 K1)))) a6))))) (H (H t4))))))))))))
lemma eD:U ss dr 7:=a3 (O (H q29)) N8
lemma eE:U nd dr 4:=a3 (N (H q29)) G3
set_option maxHeartbeats 0 in
lemma zN:a7 jf tc sv fz gb 0x9659649248e2861 10 [ft,fs,fu,fq] Ub dr=AC:=by decide +kernel
lemma Bm:d4 xi 10:=d9 (a3 (O (H q3G)) (b9 (d9 (i9 (c5 fq q1O (b7 (b4 q2H (H (G q2l))) (E (a8 2047 U0) (E Fx a6)) (H (G t1))) (c4 q51 (c5 fs q1I (b7 (b4 q2H (F (G q2l))) (E (a8 3967 U0) (E eA a6)) (F (G t1))) (c4 (O (I q29)) (c5 fu q27 (b7 (b4 q2H (I (G q2l))) (E eC (E (a8 3839 U0) a6)) (G (G t1))) (c4 (N (G q29)) (c5 ft q1z (b7 (b4 q2H (H (I q2l))) (E (a3 (O (G q3E)) J1) (E He a6)) (I (G t1))) (c4 (O (G q29)) (c5 ga q37 (b7 (b4 q2H (G (H q2m))) (E (a8 4091 Bl) (E (a8 4091 Hh) (E eD (E (a8 4091 bT) (E (a8 4091 N2) (E (a8 4091 J0) (E (a8 4091 Hg) (E Hf (E eE (E (a3 (O (F q29)) v0) a6)))))))))) zN) (c4 (N (F q29)) (b7 (b4 q2H (I (H q2m))) (E (b9 U0) a6) (F (H t4)))))))))))))))))
lemma Hi:U kv ex 6:=d7 (N (F q4w)) (E (a9 (O (G q20)) S9) a6) (G (H t4))
lemma Hj:U ke ee 8:=a3 (O (F q3G)) (d7 (O (G q4w)) (E (a9 q1D cC) (E (a9 q1D Aj) (E (a3 (N (H q3G)) Hi) a6))) (I (H t4)))
lemma Hk:U lv em 8:=a3 (N (F q3G)) Hj
lemma Bn:U tq dq 5:=a3 (O (G q3G)) K0
lemma eF:d4 wl 4:=n8 (N (G q4w)) (E Jj a6) (G (F t4))
lemma eG:U mh dq 7:=d7 (O (I q4w)) (E Bn (E (a8 3839 eF) a6)) (I (F t4))
lemma U2:U ux dq 7:=a3 (N (G q3G)) eG
lemma eH:U lf dx 7:=a3 (O (I q3G)) U2
lemma Hl:U nn dv 7:=a3 (N (I q3G)) eH
lemma eI:U zm dv 7:=a3 (O (H q2V)) Hl
lemma U3:d4 ky 5:=d9 (a3 (N (H q2V)) (b9 I6))
set_option maxHeartbeats 0 in
lemma zO:a7 gi lu lq fv gj 0x219249238e2 9 [ga,fp,fl] Uj dv=AC:=by decide +kernel
lemma eJ:U wt dv 7:=d7 (N (I q4w)) (E Cm (E Jo (E Be a6))) (H (G t4))
lemma eK:U ky ek 6:=a3 (N (G q2V)) Hi
lemma Hm:U gi dv 9:=i9 (c5 fp (O (H q39)) (b7 (b4 q1x (H (F q2m))) (E Hk a6) (H (F t4))) (c4 q35 (c5 fl (O (I q2V)) (b7 (b4 q1x (I (F q2m))) (E (a9 q2R eJ) (E (a9 q2R eI) (E (a9 q2R Cm) (E (a3 (O (G q2V)) Hi) (E eK a6))))) (F (G t4))) (c4 (N (I q2V)) (c5 ga (O (F q2V)) (b7 (b4 q1x (F (F q2m))) (E I9 a6) (F (F t4))) (c4 (N (F q2V)) (b7 (b4 q1x (G (F q2m))) (E Be (E (a8 4031 E0) (E (a8 4031 U3) (E Jo (E Cm (E T3 (E eI a6))))))) zO)))))))
lemma eL:U kd dx 9:=a3 (N (H q39)) Hm
lemma eM:U mu dx 9:=a3 (O (F q39)) Bh
lemma G2:d4 ty 5:=d9 (a3 (O (I q39)) (b9 n3))
lemma Bo:d4 ae4 4:=d9 (a3 (N (I q39)) (b9 P7))
lemma Bp:U ae3 dq 4:=a3 (O (H q3H)) v0
lemma U4:U sh dq 7:=d7 (O (H q4x)) (E (a8 3839 G1) (E (a8 3839 G2) (E (a8 3839 Bo) (E eB (E Bp a6))))) (F (I t4))
lemma Hn:U yi dx 5:=a3 (O (F q3H)) Bn
lemma eN:U ai3 dx 5:=a3 (N (F q3H)) K0
lemma eO:U ai2 dx 5:=a3 (O (G q3H)) Hn
set_option maxHeartbeats 0 in
lemma zP:a7 gl mq nh fv gp ag8 9 [ft,fs,fu,fq] Ur dx=AC:=by decide +kernel
lemma eP:U gl dx 9:=i9 (c5 fq (O (H q3I)) (b7 (b4 q1r (H (G q2m))) (E Fu a6) (G (G t4))) (c4 q51 (c5 fs (N (I q3H)) (b7 (b4 q1r (F (G q2m))) (E (a3 (N (F q39)) Fu) a6) (I (G t4))) (c4 (O (I q29)) (c5 fu (O (I q3H)) (D3 [fs,fq] (a9 (O (G q39)) eC)) (c4 (N (G q29)) (c5 ft (N (G q3H)) (b7 (b4 q1r (G (G q2m))) (E (a9 (N (G q39)) He) a6) (H (I t4))) (c4 (O (G q29)) (b7 (b4 q1r (I (G q2m))) (E (a3 (N (H q3H)) U4) (E (d7 (N (H q4x)) (E Hn (E eN (E eO a6))) (G (I t4))) (E Hn (E eO (E eN a6))))) zP)))))))))
abbrev Qc:=m6 c9 ju Us dx
abbrev yR:=B2 c9 ju lg fx gj
abbrev q1d:List h5:=[⟨0,CC 0x249269248e3 (g2 Qc),Qc⟩]
set_option maxHeartbeats 0 in
lemma zQ:q1d.all (yR 14)=AC:=by decide +kernel
lemma eQ:d4 zr 4:=d9 (a3 (N (I q3I)) (b9 P7))
lemma B7:U lm dp 6:=d7 (N (F q4x)) (E (a8 2047 eQ) a6) (F (H t5))
lemma Ho:U rk dz 6:=a3 (O (H q3J)) B7
lemma Hp:U li ed 8:=a3 (N (H q3J)) Gi
lemma eR:U li ef 8:=a3 (O (F q3J)) Hp
lemma Hq:U ji dz 6:=a3 (N (F q3J)) n2
lemma Bq:d4 uf 4:=d9 (a3 (O (G q3J)) (b9 P7))
lemma Hr:U nf ds 6:=a3 (N (G q3J)) B7
lemma J4:d4 sc 3:=d9 (a3 (O (I q3J)) (b9 O0))
lemma eS:U ii ds 8:=d7 (b4 q23 (G (I q2m))) (E (a8 3071 o7) (E (a8 3071 An) (E (a8 3071 y3) (E (a8 3071 Bq) (E Hr (E P6 (E (a8 3071 J4) a6))))))) (G (H t5))
lemma Hs:U ja dr 8:=a3 (N (I q3J)) eS
lemma eT:U wc ef 9:=d7 (O (G q4x)) (E (a9 q2a Hq) (E (a9 q2a Ho) (E (a8 3070 N7) (E (a9 q1W Cj) a6)))) (I (H t5))
set_option maxHeartbeats 0 in
lemma zR:a7 nl ab7 zx fw ib 0x218a68a3922925 11 [] Uy ef=AC:=by decide +kernel
lemma eU:U nl ef 11:=d7 (N (G q4x)) (E (a8 3070 jR) (E (a9 q2a Ho) (E eR (E (a9 q2a Hq) (E (a9 q1W N8) (E V6 (E (a9 q1W G3) (E (a9 q2a (a3 (O (H q4d)) Hs)) (E eT a6))))))))) zR
lemma z9:d4 ji 5:=d9 (a3 (N (F q4d)) (b9 n3))
lemma eV:U iy ed 9:=a3 (O (G q4d)) dU
lemma eW:U ak7 ed 4:=d7 (O (I q4x)) a6 (F (F t5))
lemma eX:U nm ed 8:=d7 (N (I q4x)) (E (a8 3063 z9) (E eW a6)) (G (F t5))
lemma Ht:U ro du 4:=a3 (O (I q4d)) y4
lemma Hu:U af4 du 6:=a3 (N (I q4d)) I8
lemma eY:U yg du 8:=d7 (O (H q4y)) (E Ht (E Gy (E Hu a6))) (I (F t5))
lemma eZ:U sd ed 5:=d7 (N (H q4y)) a6 (H (G t5))
lemma O4:U xf dr 6:=a3 (O (H q2v)) I7
lemma Hv:U xe dp 6:=d7 (N (F q4y)) (E m8 a6) (G (G t5))
lemma O5:U sg dr 6:=a3 (N (H q2v)) Hv
lemma Br:U tj dr 6:=a3 (O (F q2v)) I8
lemma Bs:U xr ej 8:=d7 (O (G q4y)) (E (a8 3067 G1) (E (a8 3067 s1) (E (a9 q9o O4) (E (a9 q9o O5) (E (a9 q9o Br) a6))))) (I (G t5))
set_option maxHeartbeats 0 in
lemma zS:a7 wd 18824298624 36805545024 iv gp 0x238e38a2 9 [] Vh ed=AC:=by decide +kernel
lemma fB:U wd ed 9:=d7 (N (G q4y)) (E (a9 q4e A3) (E (a9 q52 Bk) (E (a8 3063 w4) (E (a8 3063 G0) (E (a8 3063 N9) a6))))) zS
set_option maxHeartbeats 0 in
lemma zT:a7 ik nv oq gc gb 0x8a68e48e38e28e6 12 [63,4032] Vi ed=AC:=by decide +kernel
lemma zU:a7 za 22113419424 36788768022 gw gb 0x9a68a38a28e69a3 11 [] Vk eb=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma zV:a7 iy uj vn gk gp 0x238a2962 9 [] Vo ei=AC:=by decide +kernel
lemma fC:U iy ei 9:=d7 (b4 q4Y (H (F q2n))) (E (a9 q1X V3) (E (a8 3069 T6) (E (a9 q1X Ba) (E (a8 3069 N3) (E (a8 3069 y3) a6))))) zV
lemma Hw:U kr dp 6:=a3 (O (H q2W)) n2
lemma Bt:U jx dp 8:=d7 (O (H q4z)) (E Hw (E B7 (E (a8 2047 E0) (E Gn a6)))) (I (H t6))
lemma fD:U ah1 ds 6:=a3 (O (F q2W)) B7
lemma fE:d4 zb 4:=d9 (a3 (N (F q2W)) (b9 K1))
lemma fF:d4 pt 7:=n8 (N (H q4z)) (E T7 (E G0 (E Cn (E fE (E T6 a6))))) (H (F t6))
set_option maxHeartbeats 0 in
lemma zW:a7 jn ui tz fz gb 0x8a59648618e48e6 10 [4032,fp,fm,fl] Vu ds=AC:=by decide +kernel
lemma fG:a4 gn ef 9 []:=b7 (b4 q1B (F (G q2n))) (E eR a6) (F (F t6))
lemma Hx:U ku dv 8:=a3 (N (H q2b)) N4
lemma Hy:U js dw 8:=a3 (O (F q2b)) Hx
lemma Hz:d4 li 6:=d9 (a3 (N (F q2b)) (b9 Hb))
lemma fH:d4 sd 4:=d9 (a3 (O (G q2b)) (b9 K1))
set_option maxHeartbeats 0 in
lemma zX:a7 gn mm mj fv gj 0x248a38e3921 9 [63,fp,fm,fl] Vy ds=AC:=by decide +kernel
lemma fI:U gn ds 9:=i9 (c5 63 q4c fG (c4 q45 (c5 fl q38 (D3 [63] (a9 q2D (d7 (b4 q1B (G (G q2n))) (E Hy a6) (G (F t6))))) (c4 (N q4U) (c5 fp q4f (b7 (b4 q1B (F (I q2n))) (E Hp a6) (H (G t6))) (c4 (O (I q2b)) (c5 fm q53 (b7 (b4 q1B (I (G q2n))) (E Gi a6) (I (F t6))) (c4 (N (G q2b)) (b7 (b4 q1B (H (I q2n))) (E N8 (E V4 (E (a8 3071 G0) (E (a8 3071 S8) (E (a8 3071 z9) (E (a8 3071 Hz) (E (a8 3071 fH) a6))))))) zX)))))))))
lemma J5:d4 kq 5:=d9 (a3 (N (I q2b)) (b9 n3))
lemma Ia:d4 ov 5:=d9 (a3 (O (H q3K)) (b9 J5))
lemma fJ:d4 aj0 7:=d9 (a3 (N (H q3K)) (b9 fF))
lemma Ib:d4 nm 7:=d9 (a3 (O (F q3K)) (b9 fJ))
lemma Ic:d4 nn 6:=d9 (a3 (N (F q3K)) (b9 dG))
lemma fK:U oi ds 9:=d7 (O (F q4z)) (E P4 (E (a8 3071 Ib) (E (a8 3071 Ic) (E G3 (E (a8 3071 o7) (E (a8 3071 w4) (E (a8 3071 Ia) a6))))))) (F (G t6))
lemma Bu:d4 rv 8:=d9 (a3 (O (G q3K)) (b9 Az))
lemma fL:d4 ab4 8:=d9 (a3 (N (G q3K)) (b9 Bu))
abbrev yQ:=m6 ik nv Wb ds
abbrev yS:=B2 ik nv oq gc gb
abbrev Fn:=x0 gc gb 0x9a69648e38a28a1 12 [63,4032,fp,fm,fl] ik yQ
abbrev Fg:=Fn.flatMap (fun s=>v9 ik gc gb 11 (AC,s))
abbrev Ew:=Eo ik nv oq gc gb 11
set_option maxHeartbeats 0 in
lemma qG:(Fg.take 9).all (Ew)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qH:(Fg.drop 9).all (Ew)=AC:=by decide +kernel
lemma rR:Fg.all (Ew)=AC:=Js qG qH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zY:Fn.all (yS 12)=AC:=Cw ik nv oq gc gb 9 Fn (by decide +kernel) rR
lemma q57:a4 ik ds 12 []:=c5 4032 q4b (b7 (b4 q2I (F (I q2m))) (E (d7 (O (F q4x)) (E P5 a6) (I (I t4))) a6) (H (H t5))) (c4 q46 (c5 63 q4c (b7 (b4 q2I (I (I q2m))) (E eU a6) (H (F t5))) (c4 (N (H q3L)) (c5 fp q4f (b7 (b4 q2I (H (H q2n))) (E (a8 3063 z9) (E Hp (E eV (E (a3 (N (G q4d)) eX) (E (a9 q52 eY) (E (a9 q4e O2) (E (d7 (O (F q4y)) (E eZ a6) (F (G t5))) (E (a3 (O (G q2v)) Bs) (E (a8 3063 o7) (E fB a6)))))))))) zT) (c4 (O (H q3L)) (c5 fl q38 (b7 (b4 q2I (F (H q2n))) (E (d7 (N (I q4y)) (E N5 (E (a9 q4H v0) (E (a9 q4H P4) (E (a3 (N (I q2v)) Jn) (E V7 (E jW (E Cl (E (d7 (O (I q4y)) (E Jm (E (a8 3039 o7) (E (a8 3039 z9) (E (a9 q2D Ck) (E (a9 q2D Al) a6))))) (H (I t5))) (E (a9 q2D Ck) (E (a9 q2D Al) a6)))))))))) zU) a6) (F (I t5))) (c4 (N (I q3K)) (c5 fm q53 (b7 (b4 q2I (G (H q2n))) (E cU a6) (G (I t5))) (c4 (O (I q3K)) (b7 (b4 q2I (G (I q2n))) (E (i9 (c5 fp q4f (b7 (b4 q3a (I (H q2n))) (E fB a6) (I (I t5))) (c4 q35 (c5 4032 q4b (b7 (b4 q3a (F (F q2n))) (E fC a6) (H (H t6))) (c4 (N (I q2W)) (c5 fl q38 (b7 (b4 q3a (G (F q2n))) (E V7 a6) (F (H t6))) (c4 (O (I q2W)) (c5 fm q53 (b7 (b4 q3a (I (F q2n))) (E jQ a6) (G (H t6))) (c4 (N (G q2W)) (b7 (b4 q3a (H (G q2n))) (E (a8 3071 T6) (E fD (E (a8 3071 N9) (E A3 (E (a3 (N (H q2W)) Bt) (E (a8 3071 O1) (E (a8 3071 y3) (E V4 (E v0 (E (a8 3071 fF) a6)))))))))) zW)))))))))) (E (a8 3071 Hd) (E fK (E fI (E O2 (E (a8 3071 fL) (E N8 (E Cj (E (a8 3071 o7) (E (a8 3071 N9) a6)))))))))) zY))))))))))
lemma Id:U ik ds 12:=i9 q57
lemma fM:U og fh 10:=a3 (O (G q3L)) cZ
lemma Ie:U jp dw 6:=a3 (O (I q3L)) u7
lemma If:U vp du 7:=a3 (N (I q3L)) U4
lemma fN:U kt dv 8:=d7 (N (F q4z)) (E (a8 4031 F9) (E (a8 4031 D4) (E jZ (E (a3 (O (H q3M)) If) a6)))) (G (G t6))
lemma fP:d4 ae8 5:=d9 (a3 (N (F q3M)) (b9 G0))
lemma Bv:d4 uh 5:=d9 (a3 (N (G q3M)) (b9 n3))
set_option maxHeartbeats 0 in
lemma zZ:a7 tk aa6 34642853888 ia 32 33 7 [] Wd dq=AC:=by decide +kernel
lemma Ig:U tk dq 7:=d7 (O (G q4z)) (E Bn a6) zZ
lemma fQ:U vv dq 8:=d7 (N (G q4z)) (E (a3 (O (I q3M)) Jr) (E Ig (E (a8 3839 fE) a6))) (I (G t6))
lemma Ih:U wq dw 7:=a3 (O (H q3N)) Ig
set_option maxHeartbeats 0 in
lemma qa:a7 wp 22549905537 2152281430 gw gb 0x8618a2965924924 10 [] Wf dw=AC:=by decide +kernel
lemma fR:U wp dw 10:=d7 (O (I q4z)) (E (a8 4063 o7) (E (a8 4063 Bv) (E (a8 4063 fP) (E (a8 4063 w4) (E Al (E (a3 (O (G q3M)) Gz) (E (a3 (O (F q3M)) U4) (E Ih (E (a3 (N (H q3M)) fN) (E (a3 (N (I q3M)) fQ) a6)))))))))) qa
lemma Ii:d4 wh 9:=d9 (a3 (N (H q3N)) (b9 Hd))
lemma fS:U ae7 du 4:=a3 (N (F q3N)) n1
set_option maxHeartbeats 0 in
lemma qb:a7 pf aj8 17314118 pg gj 0x248a4924864 9 [] Wg du=AC:=by decide +kernel
lemma fT:U pf du 9:=d7 (N (I q4z)) (E fS (E If (E Ht (E T9 (E (a3 (O (G q3N)) n1) (E Ha (E cL a6))))))) qb
lemma Ij:U ro dq 4:=a3 (N (I q3N)) m8
lemma fU:U ry dq 4:=a3 (O (H q3b)) G6
lemma J6:U os dq 7:=a3 (N (H q3b)) Ig
set_option maxHeartbeats 0 in
lemma qc:a7 vt 30837571712 36790865664 fz gb 0x864925965961862 10 [] Wi dq=AC:=by decide +kernel
lemma fV:U vt dq 10:=d7 (O (H q4A)) (E J6 (E (a3 (O (F q3b)) K2) (E fQ (E bP (E fU (E Ij (E Bp (E (a3 (O (I q3N)) Bn) (E (a8 3839 o7) (E (d7 (b4 q23 (I (I q2n))) (E Bp (E (a8 3839 y3) (E J6 a6))) (H (I t6))) a6)))))))))) qc
lemma Ik:U rn dy 8:=a3 (O (G q3b)) O2
lemma fW:U ii eo 9:=d7 (b4 q23 (F (H q2o))) (E (a8 3807 o7) (E (a8 3807 J5) (E (a9 (N (I q3b)) fU) (E (a9 (N (I q3b)) J6) (E (a9 (O (H q2J)) Ie) a6))))) (G (I t6))
lemma fX:U ng dv 6:=a3 (O (F q2J)) n2
lemma fY:d4 kv 5:=d9 (a3 (N (F q2J)) (b9 B6))
lemma Il:U mw dv 6:=a3 (O (I q2J)) u7
lemma Bw:U iz dv 9:=i9 (c5 fm (N (G q3c)) (b7 (b4 q3d (I (H q2o))) (E (a3 (N (H q2J)) I9) a6) (H (H q5))) (c4 q48 (c5 4032 (N (F q3c)) (b7 (b4 q3d (H (F q2o))) (E (a9 (O q54) V3) (E (a9 (N q54) fX) (E (a8 4029 fY) (E (a8 4029 D5) (E (a8 4029 F9) (E (a9 (N q54) Cf) a6)))))) (F (H q5))) (c4 (O (G q3c)) (c5 fl (O (I q2V)) (b7 (b4 q3d (F (F q2o))) (E (a9 q4G Aj) (E (a8 3999 w4) (E (a8 3999 F9) (E (a9 q2R Cf) (E (a9 q2R Il) a6))))) (G (H q5))) (c4 (O (F q3c)) (c5 fp (O (H q39)) (b7 (b4 q3d (G (F q2o))) (E (a3 (N (I q2J)) N5) a6) (I (H q5))) (c4 (N (H q3c)) (b7 (b4 q3d (I (F q2o))) (E fX (E (a8 4031 fY) (E (a8 4031 w4) (E (a3 (O (H q3c)) n1) (E Cf (E Il (E (a8 4031 F9) a6))))))) (H (F q5)))))))))))
set_option maxHeartbeats 0 in
lemma qd:a7 gf kc km fw jh 0x8e58e4 10 [ft,fu,fo,fr] Wt dw=AC:=by decide +kernel
lemma Bx:d4 iz 8:=d9 (a3 (N (G q2w)) (b9 Bu))
lemma fZ:d4 zi 4:=d9 (a3 (O (I q2w)) (b9 K1))
lemma gA:U nf dx 6:=a3 (O (H q3O)) Jp
set_option maxHeartbeats 0 in
lemma qe:a7 gf kc km fw gb 0x9238e38e3861860 10 [fl] Wv dx=AC:=by decide +kernel
lemma Im:U kq ea 6:=a3 (N (G q3O)) n2
set_option maxHeartbeats 0 in
lemma qf:a7 gf kc km fw gp 0x238a3924 10 [fm,fl,ft,fu,fo,fr] Xa ea=AC:=by decide +kernel
lemma gB:a4 gi eh 9 []:=b7 (b4 q1x (I (H q2p))) (E dL a6) (F (I q5))
lemma In:U kd dy 9:=d7 (N (H q4A)) (E (a8 3967 D5) (E (a3 (N (I q3P)) cR) (E cJ (E cK (E (a3 (O (I q3P)) A3) (E As a6)))))) (I (I q5))
lemma By:U gi dz 9:=a3 (O (H q4g)) In
lemma qg:a7 gi lu lq fv jh 0x8a48a3 9 [63,ga,fp,fl] Xg dt=AC:=by decide +kernel
lemma Io:U gi dt 9:=i9 (c5 ga q4X gB (c4 q44 (c5 fl (N (I q32)) (b7 (b4 q1x (H (F q2p))) (E (a3 (N (G q3b)) Ak) a6) (G (I q5))) (c4 (O (G q4g)) (c5 63 q4W (D3 [ga,fl] (a9 q49 By)) (c4 (N (F q4g)) (c5 fp q4V (b7 (b4 q1x (F (F q2p))) (E Bf a6) (H (H q6))) (c4 (O (F q4g)) (b7 (b4 q1x (G (F q2p))) (E (a8 3583 D8) (E dN (E Gb (E (a3 (N (H q4g)) u7) a6)))) qg)))))))))
set_option maxHeartbeats 0 in
lemma qh:a7 gf kc km fw gb 0x863963924861926 10 [4032,fp,fm,fl] Xi ds=AC:=by decide +kernel
lemma Ip:U rj dq 7:=a3 (O (H q3Q)) U2
lemma gC:d4 wg 6:=n8 (O (F q4A)) (E Gt (E eF a6)) (H (F q6))
lemma Iq:d4 ow 6:=d9 (a3 (N (H q3Q)) (b9 gC))
lemma Ir:d4 kd 8:=n8 (N (F q4A)) (E D5 (E Iq (E (d9 (a3 (O (F q3Q)) (b9 T7))) (E J5 (E Bb (E Fr a6)))))) (F (F q6))
set_option maxHeartbeats 0 in
lemma qi:a7 gf kc km fw jl 0x8a48658a4923 10 [4032,fp,fm,fl,ft,fs,fr] Xo dq=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qj:a7 ii rg se gk gp 0x248a3863 8 [] Xp dt=AC:=by decide +kernel
lemma gD:U ii dt 8:=d7 (b4 q23 (H (I q2p))) (E S9 (E (a8 3583 An) (E (a8 3583 Bq) (E (a8 3583 J5) (E (a8 3583 J4) a6))))) qj
set_option maxHeartbeats 0 in
lemma qk:a7 gf kc km fw jl 0x921964925861 10 [4032,fp,fm,fl,ft,fs,fu,fr] Xq dt=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ql:a7 gf kc km fw gb 0x9258a4924961924 10 [4032,fp,fm,fl,ft,fs,fu,fo,fr] Xr a5=AC:=by decide +kernel
lemma gE:d4 gf 10:=d9 (i9 (c5 fl q4h (c5 fo (N (F q2w)) (b7 (b4 q9q (H (H q2o))) (E Hj a6) (F (I t6))) (c4 q4i (c5 fu (N (F q1Y)) (b7 (b4 q9q (G (H q2o))) (E fW a6) (I (I t6))) (c4 (O (F q2w)) (c5 ft (O (H q2w)) (b7 (b4 q9q (H (G q2o))) (E (a9 q2R Bw) a6) (F (F q5))) (c4 (N (H q2w)) (c5 fr (O (I q3c)) (b7 (b4 q9q (F (G q2o))) (E V7 a6) (G (F q5))) (c4 (N (I q3c)) (b7 (b4 q9q (G (G q2o))) (E (a8 4063 w4) (E Ie (E Jt (E Aj a6)))) qd))))))))) (c4 q50 (c5 fm q4a (b7 (b4 q9q (H (I q2o))) (E eL (E (a8 4079 O1) (E (a8 4079 Bx) (E (a3 (N (I q2w)) (d7 (b4 q55 (I (G q2o))) (E (a8 4031 fZ) (E Jr (E T3 (E Hl a6)))) (I (F q5)))) (E (a8 4079 N3) (E cO (E gA (E (a3 (N (H q3O)) Hv) (E (a3 (O (F q3O)) I7) (E (a8 4079 y3) a6)))))))))) qe) (c4 (N (G q1P)) (c5 4032 q34 (c5 fr (O (G q3P)) (b7 (b4 q9q (F (I q2o))) (E fC a6) (H (G q5))) (c4 (N (G q3P)) (c5 fu (O (F q3P)) (b7 (b4 q9q (G (I q2o))) (E (a3 (N (F q3O)) Ci) a6) (F (G q5))) (c4 (N (F q3P)) (c5 ft (O (H q3P)) (b7 (b4 q9q (I (I q2o))) (E (a9 (N q54) Bw) a6) (G (G q5))) (c4 (N (H q3P)) (c5 fo (O (I q3O)) (b7 (b4 q9q (H (H q2p))) (E (a3 (O (G q3O)) V6) a6) (I (G q5))) (c4 (N (I q3O)) (b7 (b4 q9q (F (H q2p))) (E (a8 4093 Ah) (E (a8 4093 Bb) (E Ba (E (a8 4093 D5) (E Im a6))))) qf))))))))) (c4 (O (G q1P)) (c5 fp q25 (D3 [4032,fm,fl] (i9 (c5 fr (O (I q4g)) (b7 (b4 q9q (G (H q2p))) (E eV a6) (H (I q5))) (c4 q2c (b7 (b4 q9q (I (F q2p))) (E (a3 (N (G q4g)) Io) a6) (F (H q6))))))) (c4 (N (H q3c)) (c5 fr q3e (b7 (b4 q9q (H (G q2p))) (E (a8 3071 T6) (E (a8 3071 y3) (E (a8 3071 O1) (E (a8 3071 Bx) (E (a8 3071 o7) (E (a8 3071 N9) (E (a8 3071 N3) (E P6 (E Hr (E eS a6)))))))))) qh) (c4 (N (F q1P)) (c5 fs q1I (b7 (b4 q9q (F (G q2p))) (E In a6) (G (H q6))) (c4 (N (H q1P)) (c5 ft q1z (b7 (b4 q9q (G (G q2p))) (E Bw a6) (I (H q6))) (c4 (O (H q1P)) (c5 fu q27 (b7 (b4 q9q (I (G q2p))) (E (a8 3839 Iq) (E (a8 3839 y3) (E (a8 3839 o7) (E Ip (E Ij (E (a8 3839 Ir) (E (d7 (O (G q4A)) a6 (G (F q6))) (E J6 a6)))))))) qi) (c4 (N (I q3Q)) (c5 fo q1F (b7 (b4 q9q (F (I q2p))) (E (a8 3583 Ir) (E (a8 3583 Bx) (E S9 (E (a8 3583 Ah) (E (a8 3583 J5) (E (a3 (N (F q3Q)) m8) (E gD (E (a8 3583 F9) a6)))))))) qk) (c4 (O (I q3Q)) (b7 (b4 q9q (G (I q2p))) (E (b9 J5) (E (b9 N9) (E (b9 O1) (E (b9 (d9 (a3 (O (G q3Q)) (b9 Bo)))) (E (b9 y3) (E (b9 Bb) (E (b9 Ah) (E (b9 D5) (E (b9 Bq) (E (b9 (d9 (a3 (N (G q3Q)) (b9 B6)))) a6)))))))))) ql))))))))))))))))))))
abbrev Qd:=m6 c9 ju Xs dw
abbrev yT:=B2 c9 ju lg fx 0x20820820820820820
abbrev q1e:List h5:=[⟨0,CC 0x29a639259649278e3 (g2 Qd),Qd⟩]
set_option maxHeartbeats 0 in
lemma qm:q1e.all (yT 14)=AC:=by decide +kernel
lemma Bz:U oy dr 8:=a3 (O (G q3R)) eY
lemma Is:U rs dr 8:=a3 (N (G q3R)) Bz
lemma gF:d4 ah0 3:=d9 (a3 (O (I q3R)) (b9 O0))
lemma U5:U uw ds 6:=a3 (N (I q3R)) B7
lemma It:U ye ds 6:=a3 (O (H q4j)) U5
lemma gG:d4 ag9 3:=d9 (a3 (N (H q4j)) (b9 Gl))
set_option maxHeartbeats 0 in
lemma qn:a7 vq 772849792 283848448 gw gb 0x9659658e28a28a1 9 [] Xu ds=AC:=by decide +kernel
lemma Iu:U vq ds 9:=d7 (O (I q4A)) (E (a8 3071 fJ) (E U5 (E fD (E It (E (d7 (N (G q4A)) (E (a8 3071 J4) (E (a8 3071 O0) (E (a8 3071 gG) (E (a8 3071 gF) a6)))) (I (F q6))) (E (a8 3071 G2) (E (a8 3071 O0) (E (a8 3071 J4) (E (a8 3071 gF) (E (a8 3071 gG) a6)))))))))) qn
lemma O6:U vg dr 6:=a3 (O (F q4j)) I7
lemma Iv:U 241338 dr 6:=a3 (N (F q4j)) I8
lemma Ca:U 95703 dr 6:=a3 (O (G q4j)) I8
lemma U6:U af0 dr 6:=a3 (N (G q4j)) Ca
lemma gH:U af3 ej 9:=d7 (N (I q4A)) (E (a9 q9o O4) (E (a8 3067 O0) (E (a9 q9o O6) (E (a9 q9o U6) (E (a9 q9o Iv) a6))))) (H (G q6))
lemma gI:U af7 ds 9:=a3 (O (I q4j)) Iu
set_option maxHeartbeats 0 in
lemma qo:a7 xp 772849824 283848478 gm gj 0x249218618a2 11 [] Xw ej=AC:=by decide +kernel
lemma gJ:U xp ej 11:=d7 (O (H q4B)) (E (a9 q9o Is) (E (a9 q9o Bz) (E (a9 q1m Iu) (E gH (E (a9 q1m gI) (E (a9 q9o O4) (E (a9 q9o O6) a6))))))) qo
lemma Iw:U 112347 dr 6:=a3 (O (H q1U)) T0
lemma gK:U tf dr 9:=a3 (N (H q1U)) Aq
lemma O7:U kg dr 6:=a3 (O (F q1U)) n2
lemma Ix:d4 yf 6:=d9 (a3 (N (F q1U)) (b9 bS))
set_option maxHeartbeats 0 in
lemma qp:a7 ag1 704938145 300629594 gq gj 0x219218a4924 11 [] Xy dr=AC:=by decide +kernel
lemma Cb:d4 xu 6:=d9 (a3 (O (G q1U)) (b9 F8))
lemma U7:U rq dr 7:=a3 (N (G q1U)) T1
lemma gL:d4 ah2 6:=d9 (a3 (O (I q1U)) (b9 An))
set_option maxHeartbeats 0 in
lemma qq:a7 xq mo 300093468 fz gj 0x238e28e08e3 10 [] Xz dr=AC:=by decide +kernel
lemma gM:U xq dr 10:=d7 (N (F q4B)) (E O6 (E (a8 4091 Cb) (E Bg (E O7 (E U7 (E (a8 4091 Ix) (E (a8 4091 gL) a6))))))) qq
set_option maxHeartbeats 0 in
lemma qr:a7 pk s7 aj4 mf gj 0x21864924922 11 [] Yc ej=AC:=by decide +kernel
lemma gN:U pk ej 11:=d7 (O (I q4B)) (E Bs (E (a9 q1m U5) (E (a9 q9o O4) (E (a9 q9o O5) (E (a9 q1m It) (E (d7 (N (G q4B)) (E (a9 q9o Br) (E (a9 q1m It) a6)) (I (G q6))) (E (a9 q1m Iu) a6))))))) qr
set_option maxHeartbeats 0 in
lemma qs:a7 ak6 1360001 6895454 rp gy 0x8e18a38e3 10 [] Ye ej=AC:=by decide +kernel
lemma gO:U ak6 ej 10:=d7 (O (H q4C)) (E (a9 q9o O4) (E (a9 q9o Iw) (E (a9 q9o Ca) (E (a9 q9o U7) (E Bs (E (a9 q9o O5) a6)))))) qs
set_option maxHeartbeats 0 in
lemma qt:a7 af5 rt 300629854 fy nx ad7 13 [] Yf ej=AC:=by decide +kernel
lemma U8:U lk dr 6:=a3 (O (G q9s)) u7
lemma gP:U ky dq 6:=a3 (N (G q9s)) u7
lemma qu:a7 gi lu lq fv gj 0x248a49238e2 9 [ft,fu,fo,fq] Yj dr=AC:=by decide +kernel
lemma gQ:U gi dr 9:=i9 (c5 fo q4k gB (c4 q4i (c5 fq q56 (b7 (b4 q1x (H (H q2q))) (E (a9 q1M O7) (E (a9 q1G Gq) (E (a8 2043 B6) (E (a8 2043 U3) (E (a9 q1M z8) (E (a9 q1G T8) (E (a8 2043 Ar) a6))))))) (F (I q6))) (c4 (N (G q9I)) (c5 fu q4l (b7 (b4 q1x (F (H q2q))) (E (a9 q2d U8) (E (a9 q3f Gg) (E (a9 q3f gP) (E (a8 3835 D8) (E (a9 q2d z8) (E (a8 3835 Ar) a6)))))) (G (I q6))) (c4 (N (F q9I)) (c5 ft q58 (b7 (b4 q1x (G (H q2q))) (E I9 a6) (I (I q6))) (c4 (N (H q9I)) (b7 (b4 q1x (I (H q2q))) (E U8 (E (a8 4091 U3) (E (a8 4091 D8) (E cV (E z8 (E O7 (E S7 a6))))))) qu)))))))))
lemma O8:U oh dp 9:=d7 (O (F q4C)) (E Hw (E T8 (E n2 (E Gd (E Gq (E Av a6)))))) (H (H q7))
lemma gR:U jx ec 9:=a3 (N (I q9I)) eT
lemma gS:d4 s3 5:=d9 (a3 (O (H q1V)) (b9 I6))
set_option maxHeartbeats 0 in
lemma qv:a7 ii rg se gk gp 0x239628a3 9 [] Yl ei=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qw:a7 ij nr re fw ib 0x218619249a1925 11 [] Ym ec=AC:=by decide +kernel
lemma gT:U ij ec 11:=d7 (b4 q2e (F (F q2q))) (E (a8 2043 U3) (E (a9 q1G B7) (E (a9 q1M gQ) (E (a9 q1G T8) (E (a9 q1G Gd) (E (a9 q1M O7) (E (a9 q1G O8) (E gR (E (a3 (N (H q1V)) (d7 (b4 q23 (H (F q2q))) (E (a8 3069 y3) (E (a9 (O (G q1A)) Hr) (E (a9 q1X Ba) (E (a8 3069 J4) (E (a8 3069 gS) a6))))) qv)) a6))))))))) qw
lemma D9:d4 kr 5:=d9 (a3 (N (F q1V)) (b9 n3))
lemma J7:d4 ou 5:=d9 (a3 (O (G q1V)) (b9 Ap))
set_option maxHeartbeats 0 in
lemma qx:a7 vx 26474479776 36775865882 gw 0x820820820820820820 0x861864925965964920 10 [] Yo dt=AC:=by decide +kernel
lemma gU:U vx dt 10:=d7 (N (F q4C)) (E bX (E (a8 3583 D9) (E (a8 3583 J7) (E (a3 (N (G q1V)) T5) (E bJ (E (a3 (O (I q1V)) T4) (E (a3 (N (I q1V)) D6) (E Jl (E jU (E bI (E Ao (E cA a6)))))))))))) qx
lemma Iy:d4 jk 8:=d9 (i9 (c5 fu q27 (b7 (b4 q59 (I (G q2q))) (E J6 a6) (G (F q7))) (c4 q4Q (c5 fs q1I (b7 (b4 q59 (H (I q2q))) (E (a8 3967 dF) (E cW a6)) (I (F q7))) (c4 (O (I q3S)) (c5 fo q1F (b7 (b4 q59 (F (I q2q))) (E (a3 (N (F q3S)) gA) (E Jq a6)) (H (G q7))) (c4 (N (G q3S)) (c5 63 q36 (b7 (b4 q59 (G (I q2q))) (E Ho a6) (F (G q7))) (c4 (O (G q3S)) (b7 (b4 q59 (I (I q2q))) (E (b9 (n8 (O (G q4C)) a6 (G (G q7)))) (E (b9 Bq) a6)) (I (G q7))))))))))))
lemma Cc:U xw dr 6:=a3 (N (I q3S)) I7
lemma qy:a7 vu 30065868960 36522635038 gq gb 0x8659649238e38e3 10 [] Za dr=AC:=by decide +kernel
lemma gV:U vu dr 10:=d7 (O (I q4C)) (E Cc (E Iv (E (a3 (O (H q2x)) I7) (E O6 (E U6 (E (a8 4091 D9) (E (a8 4091 J7) (E Hf (E (a3 (N (H q2x)) D6) (E (d7 (N (G q4C)) (E (a8 4091 D9) (E U6 (E (a8 4091 s1) a6))) (H (I q7))) a6)))))))))) qy
set_option maxHeartbeats 0 in
lemma qz:a7 je sy su ie gb 0x8638e59659e6963 12 [fs,fu,fo,fr,fq] Zb dr=AC:=by decide +kernel
lemma gW:U vf dr 4:=a3 (O (H q3g)) G7
lemma gX:U vp dy 8:=a3 (N (H q3g)) O3
set_option maxHeartbeats 0 in
lemma q10:a7 aa3 31139872769 2154377246 fz jl 0x9658a2965963 10 [] Zf eh=AC:=by decide +kernel
lemma q11:a7 jb sw td jd gj 0x269a58e38e3 11 [ft,fs,fo,fr] Zh ev=AC:=by decide +kernel
lemma gY:U tj du 6:=a3 (O (H q3T)) T0
lemma gZ:U sg du 6:=a3 (N (H q3T)) Hv
lemma Iz:d4 wv 5:=d9 (a3 (N (F q3T)) (b9 Ia))
lemma q12:a7 iu sx te fz gy 0x9248e38e3 9 [4032,ga,fp,fl,fo] Zn a5=AC:=by decide +kernel
lemma U9:d4 iu 9:=d9 (i9 (c5 fp q25 (b7 (b4 q4L (G (F q2r))) (E N6 (E (a8 4087 G2) (E (a8 4087 F9) (E (a8 4087 o7) (E (a8 4087 w4) (E gY (E gZ a6))))))) (F (H q8))) (c4 q35 (c5 fl q4h (b7 (b4 q4L (I (F q2r))) (E (a8 4063 Hg) (E (a8 4063 o7) (E jS (E (a3 (O (F q3T)) fN) a6)))) (G (H q8))) (c4 (N (I q2V)) (c5 4032 q34 (b7 (b4 q4L (H (G q2r))) (E Im (E V3 a6)) (I (H q8))) (c4 (O (I q3T)) (c5 fo q1F (b7 (b4 q4L (F (G q2r))) (E Am a6) (H (F q8))) (c4 (N (G q3T)) (c5 ga q37 (b7 (b4 q4L (G (G q2r))) (E (a8 4091 G1) (E (a8 4091 Bv) (E (a8 4091 Iz) (E z8 (E O5 (E Br a6)))))) (F (F q8))) (c4 (O (G q3T)) (b7 (b4 q4L (I (G q2r))) (E (b9 G1) (E (b9 o7) (E (b9 Bv) (E (b9 Iz) (E (b9 Bo) (E (b9 kA) a6)))))) q12))))))))))))
set_option maxHeartbeats 0 in
lemma q13:a7 jb sw td jd jl 0x9a19249269a5 11 [ft,fs,fu,fo,fr] Zo dr=AC:=by decide +kernel
lemma hD:U jb dr 11:=i9 (c5 fr q5a (b7 (b4 q4M (F (H q2r))) (E gO a6) (F (I q7))) (c4 q2c (c5 ft q58 (b7 (b4 q4M (G (H q2r))) (E I9 a6) (G (I q7))) (c4 (O (F q3U)) (c5 fs q5b (b7 (b4 q4M (I (H q2r))) (E (a9 (O (F q3g)) gX) a6) (I (I q7))) (c4 (N (H q3U)) (c5 fo q4k (b7 (b4 q4M (H (F q2r))) (E (d7 (N (I q4C)) (E (a9 q4O U8) (E (a9 q9E Gb) (E (a9 q9E (a3 (N (F q3g)) v0)) (E (a9 q4O S7) (E jY (E (a3 (O (G q3g)) Cl) (E (a9 q9E (a3 (N (G q3g)) n1)) (E (a9 q9E jX) a6)))))))) q10) a6) (H (H q8))) (c4 (O (H q3U)) (c5 fu q4l (b7 (b4 q4M (F (F q2r))) (E (a9 q3f U4) (E (a9 q2d U7) (E (a9 q2d Gj) (E (a3 (O (I q3g)) Cl) (E (a8 3835 G2) (E (a9 q2d z8) (E (a9 q2d Hf) a6))))))) q11) (c4 (N (I q3T)) (b7 (b4 q4M (H (I q2r))) (E (a8 4091 J7) (E z8 (E S7 (E Ca (E U8 (E Iw (E (a8 4091 U9) (E (a3 (N (I q3g)) P6) a6)))))))) q13)))))))))))
lemma hE:d4 zo 10:=d9 (a3 (N (F q3U)) (b9 Bm))
lemma hH:U ly dr 9:=d7 (b4 q5c (F (I q2r))) (E (a8 4091 Gw) (E (a8 4091 J9) (E z8 (E gW (E Cc (E (a3 (O (G q3U)) I8) (E (a8 4091 G1) a6))))))) (G (F q8))
lemma hI:U nj ds 8:=a3 (N (G q3U)) Bt
lemma hJ:U ll dp 8:=a3 (O (I q3U)) hI
lemma hM:d4 yw 8:=d9 (a3 (N (I q3U)) (b9 Iy))
lemma hP:U ah6 ec 8:=a3 (O (H q3h)) eX
lemma hQ:U vy ec 7:=d7 (O (F q4D)) (E (a9 q1G B7) a6) (F (G q8))
set_option maxHeartbeats 0 in
lemma q14:a7 yu aa5 34374623040 gw jh 0x862865 9 [] Zv ec=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q15:a7 yr 31878070272 34659835712 gc ib 0x239659228a1861 11 [] Zx ec=AC:=by decide +kernel
lemma hU:U zg ea 8:=a3 (O (F q3h)) O2
lemma hV:U sh ea 8:=a3 (N (F q3h)) hU
set_option maxHeartbeats 0 in
lemma q16:a7 ly s7 27933504 fz ib 0x259659658a28a1 10 [4032] aD dq=AC:=by decide +kernel
lemma hW:U ly dq 10:=i9 (c5 4032 (O (I q3h)) (b7 (b4 q5c (G (H q2s))) (E (a9 (O (G q3h)) hV) a6) (F (H q9))) (c4 q46 (b7 (b4 q5c (I (H q2s))) (E K2 (E U4 (E (a3 (N (G q3h)) U2) (E U2 (E Ij (E Bp (E Ga (E Fz (E (a8 3839 Bo) a6))))))))) q16)))
lemma hZ:U ab5 dy 9:=a3 (N (I q3h)) O8
lemma iA:d4 zn 8:=d9 (a3 (O (H q3V)) (b9 fL))
set_option maxHeartbeats 0 in
lemma q17:a7 ir rf ra gx gb 0x8659a29a69a2966 12 [ft,fs,fu,fo,fr,fq] aP dr=AC:=by decide +kernel
lemma q8E:a4 ir dr 12 [fq]:=c5 fo q4k (b7 (b4 q2f (I (I q2r))) (E (a9 q9E cF) a6) (G (I q8))) (c4 (N (H q3W)) (c5 fr q5a (b7 (b4 q2f (H (H q2s))) (E gN a6) (I (I q8))) (c4 (O (H q3W)) (c5 ft q58 (b7 (b4 q2f (F (H q2s))) (E (a9 (O (G q33)) O3) a6) (H (H q9))) (c4 (N (I q3V)) (c5 fu q4l (b7 (b4 q2f (H (F q2s))) (E (a9 q3f (d7 (O (H q4E)) (E hW a6) (G (H q9)))) a6) (I (H q9))) (c4 (O (I q3V)) (c5 fs q5b (b7 (b4 q2f (F (F q2s))) (E (a9 (O (F q3g)) hZ) a6) (H (F q9))) (c4 (N (G q3V)) (b7 (b4 q2f (H (I q2s))) (E (a8 4091 Iz) (E Cc (E (a8 4091 U9) (E (a8 4091 J9) (E (a8 4091 G1) (E (a8 4091 Hg) (E hH (E (a8 4091 J7) (E O5 (E (a8 4091 (d9 (i9 (c5 fs q1I (b7 (b4 q1Z (G (F q2s))) (E Ik a6) (F (F q9))) (c4 (N q4K) (c5 fo q1F (b7 (b4 q1Z (I (F q2s))) (E (a8 3583 D5) (E Ao a6)) (G (F q9))) (c4 (O (G q3V)) (c5 ft q1z (b7 (b4 q1Z (H (G q2s))) (E O3 a6) (I (F q9))) (c4 (N (F q3V)) (c5 fr q3e (b7 (b4 q1Z (F (G q2s))) (E (a8 3071 Bx) (E hI a6)) (H (G q9))) (c4 (O (F q3V)) (c5 fq q1O (b7 (b4 q1Z (G (G q2s))) (E hJ (E (a8 2047 iA) a6)) (F (G q9))) (c4 (N (H q3V)) (b7 (b4 q1Z (I (G q2s))) (E (b9 D5) a6) (G (G q9)))))))))))))))) a6)))))))))) q17))))))))))
abbrev Qe:=m6 c9 ju aQ dr
abbrev yU:=B2 c9 ju lg fx jw
abbrev Fo:List h5:=[⟨0,CC yc (g2 Qe),Qe⟩]
abbrev Fh:=Fo.flatMap (fun s=>v9 c9 fx jw 13 (AC,s))
abbrev Ey:=Eo c9 ju lg fx jw 13
set_option maxHeartbeats 0 in
lemma qI:(Fh.take 4).all (Ey)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qJ:(Fh.drop 4).all (Ey)=AC:=by decide +kernel
lemma rS:Fh.all (Ey)=AC:=Js qI qJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q18:Fo.all (yU 14)=AC:=Cw c9 ju lg fx jw 11 Fo (by decide +kernel) rS
lemma iB:U oc du 8:=a3 (O (G q3W)) J3
lemma Ja:U lz du 6:=a3 (N (G q3W)) n2
lemma iC:U kh du 10:=a3 (O (F q3i)) (i9 (c5 fo (N (H q3i)) (b7 (b4 q5d (G (I q2s))) (E (a9 q5e dM) (E (a9 q49 jL) (E (a9 q49 (a3 (O (I q3W)) T0)) (E (a9 q5e dQ) (E (a8 3582 Bu) (E (a3 (N (I q3W)) Bs) a6)))))) (I (G q9))) (c4 q4i (b7 (b4 q5d (I (I q2s))) (E dW a6) (H (I q9))))))
lemma Cd:U xo du 4:=a3 (N (F q3i)) m8
set_option maxHeartbeats 0 in
lemma q19:a7 jm rt wo gc gb 0x8659628e39a58e7 12 [] aT es=AC:=by decide +kernel
lemma iD:U gv em 10:=d7 (b4 q1E (F (H q2t))) (E (a9 (O (H q3j)) T3) (E (a9 (O (H q3j)) Be) (E Hk (E (a3 (O (I q3i)) Ch) (E (a3 (N (I q3i)) Gc) a6))))) (F (I q9))
lemma iE:U xc ew 7:=a3 (O (G q3j)) C0
lemma Jb:U kh ew 11:=d7 (b4 q5d (I (H q2t))) (E (a9 q26 (a3 (O (F q3j)) Bw)) (E (a9 q26 Ax) (E iE (E (a3 (N (F q3j)) I9) (E (a9 q26 (a3 (N (H q3j)) n2)) (E (a9 q4Z T9) (E (a9 q26 J3) a6))))))) (I (I q9))
lemma iF:U ai9 du 4:=a3 (N (G q3j)) n1
lemma iG:U ww du 6:=a3 (O (I q3j)) I8
lemma Jc:U yk du 4:=a3 (N (I q3j)) n1
lemma iH:U pb du 9:=d7 (N (H q4E)) (E iB (E iG (E Bk (E Ja (E Jc (E iF a6)))))) (G (H r3))
lemma iI:U lv en 8:=a3 (O (H q2L)) Hj
lemma iJ:U xc eu 7:=a3 (N (H q2L)) C0
set_option maxHeartbeats 0 in
lemma q1a:a7 kf xv wx ig ib 0x239649649248a2 10 [ft,fs,fu,fo,fq] bF du=AC:=by decide +kernel
lemma iK:U kf du 10:=i9 (c5 fu (O (H q4m)) (b7 (b4 q2M (G (F q2t))) (E iI a6) (I (H r3))) (c4 q4Q (c5 fo (O (I q2L)) (b7 (b4 q2M (I (F q2t))) (E Bf a6) (H (F r3))) (c4 (N (I q2L)) (c5 ft (N (G q2L)) (b7 (b4 q2M (H (G q2t))) (E Hk a6) (F (F r3))) (c4 (N (H q2w)) (c5 fq (N (F q2L)) (b7 (b4 q2M (F (G q2t))) (E iJ a6) (G (F r3))) (c4 (O (G q2L)) (c5 fs (O q4K) (b7 (b4 q2M (G (G q2t))) (E iE a6) (I (F r3))) (c4 (O (F q2L)) (b7 (b4 q2M (I (G q2t))) (E (a8 4087 D7) (E If (E (a8 4087 V5) (E (a8 4087 D4) (E (a8 4087 G1) (E T5 (E (a8 4087 G2) (E N6 (E iG a6))))))))) q1a)))))))))))
set_option maxHeartbeats 0 in
lemma q1b:a7 jm rt wo gc ya xy 12 [ft,fs,fu,fo,fq] bG du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1c:a7 jm rt wo gc gb 0x8a78e69269e79e7 12 [ft,fs,fu,fo] bH eu=AC:=by decide +kernel
lemma V0:U jm du 12:=i9 (c5 fo (O (I q2L)) (b7 (b4 q2N (H (H q2t))) (E (a9 q1N Cd) (E (a8 3575 Bu) (E (a8 3575 (d9 (a3 (N (F q3W)) (b9 T7)))) (E (a8 3575 G2) (E (a9 q1N iB) (E Bf (E (a9 (N (G q3i)) Ge) (E (a9 q1N Ja) (E (a9 q1N Gk) (E (a9 q1N iC) a6)))))))))) q19) (c4 q4i (c5 ft (N (G q2L)) (b7 (b4 q2N (G (H q2t))) (E iD a6) (G (I q9))) (c4 (O (I q4m)) (c5 fs (O q4K) (b7 (b4 q2N (H (F q2t))) (E Jb a6) (H (H r3))) (c4 (N (G q4m)) (c5 fu (O (H q4m)) (b7 (b4 q2N (F (F q2t))) (E jI a6) (F (H r3))) (c4 (O (G q4m)) (c5 fq (N (F q2L)) (b7 (b4 q2N (F (I q2t))) (E (a9 q1u T4) (E (a9 q2g Bj) (E (a9 q2g Jc) (E (a9 q1u y4) (E (a8 2039 D4) (E iJ (E (a8 2039 E0) (E Gm (E (a9 q1u m8) (E (a9 q2g iH) a6)))))))))) q1c) (c4 (N (F q4m)) (b7 (b4 q2N (H (I q2t))) (E (a8 4087 E0) (E Gs (E iK (E iH (E iC (E Ha (E Bk (E Ja (E Gk (E fT (E fS (E Ht (E Cd (E iF (E Gy (E (a8 4087 G2) (E (a8 4087 Gu) (E (a8 4087 D4) (E Bj (E Jc a6)))))))))))))))))))) q1b)))))))))))
lemma Po:U ac9 ea 9:=a3 (N (H q3X)) O8
set_option maxHeartbeats 0 in
lemma qV:a7 rm 13960003713 2150118222 fz ib 0x228a28a49269a1 11 [] Ms ea=AC:=by decide +kernel
lemma S6:U rm ea 11:=d7 (O (F q4E)) (E Po (E (a3 (O (F q3X)) J8) (E (a3 (N (F q3X)) n1) (E Im (E (a3 (O (G q3X)) A3) (E (a3 (N (G q3X)) J3) (E hV (E (a3 (O (I q3X)) J3) (E (a3 (O (H q3X)) J3) a6))))))))) qV
set_option maxHeartbeats 0 in
lemma qW:a7 gh kl kk gg jw yd 12 [63,ga,fp,fm,fl] Mw dp=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qX:a7 gh kl kk gg gb 0x9e29659628a38e6 12 [ga,fm] My eu=AC:=by decide +kernel
lemma Pp:U gh dp 12:=i9 (c5 ga q43 (b7 (b4 q9v (G (I q2t))) (E gT a6) (H (G r3))) (c4 q44 (c5 fm q4R (b7 (b4 q9v (I (I q2t))) (E dB a6) (F (G r3))) (c4 (O (G q1H)) (c5 fp (N (G q3C)) (b7 (b4 q9v (H (F q2z))) (E (a8 2039 E0) (E (a9 q1u Bt) (E Gm (E (a9 q1u O8) (E (a9 q1u Bh) (E (a9 q1u T2) (E (a9 q1u Av) (E (a9 q1u n2) (E (a3 (N (F q3k)) gR) (E (a9 q2g Bj) a6)))))))))) qX) (c4 (O (G q3k)) (c5 fl (O q4U) (b7 (b4 q9v (O (H q2z))) (E fM a6) (G (G r3))) (c4 (O (F q3k)) (c5 63 q4S (b7 (b4 q9v (N (N (H q2z)))) (E (a3 (O (H q3k)) iD) a6) (I (G r3))) (c4 (N (H q3k)) (b7 (b4 q9v (O (N (H q2z)))) (E J1 (E Hw (E Gr (E O8 (E dS (E T2 (E n2 (E Av (E (a8 2047 E0) (E Gn (E B7 (E (a8 2047 gC) (E G7 (E D6 (E T8 (E dJ (E dI (E y4 (E cS a6))))))))))))))))))) qW)))))))))))
set_option maxHeartbeats 0 in
lemma qY:a7 gn mm mj fv gy ad8 9 [ft,fu,fr,fq] Nb dz=AC:=by decide +kernel
lemma Pq:U yy dz 9:=a3 (O (F q3l)) Bh
lemma Pr:U sk dz 9:=a3 (N (F q3l)) Aq
abbrev Mn:=m6 c9 ju Nd dz
abbrev qO:=B2 c9 ju lg fx jl
abbrev rT:List h5:=[⟨0,CC 0x924924964924 (g2 Mn),Mn⟩]
lemma qZ:rT.all (qO 14)=AC:=by decide +kernel
lemma F3:d4 ki 5:=d9 (a3 (N (G q3l)) (b9 n3))
lemma Ps:U jx dr 8:=a3 (O (I q3l)) Bt
set_option maxHeartbeats 0 in
lemma rA:a7 ij nr re fw jl 0x8218629248e3 10 [] Ng dr=AC:=by decide +kernel
lemma Fa:U ij dr 10:=d7 (b4 q2e (I (G q2z))) (E O7 (E (a8 4091 Cb) (E (a8 4091 D9) (E (a8 4091 F3) (E U7 (E Hs (E Ps (E gQ a6)))))))) rA
set_option maxHeartbeats 0 in
lemma rB:a7 ij nr re fw gy 0x8e58e4924 10 [63,ga,fp,fl] Nj dq=AC:=by decide +kernel
lemma Pt:U ij dq 10:=i9 (c5 fl (N (G q2X)) (b7 (b4 q2e (G (G q2z))) (E (a3 (O (G q3l)) fW) a6) (I (I r3))) (c4 q50 (c5 ga (N (F q2X)) (D3 [fl] (a9 q2d Fa)) (c4 (O (G q2X)) (c5 fp (N (H q2X)) (b7 (b4 q2e (H (I q2z))) (E iI a6) (H (H r4))) (c4 (O (F q2X)) (c5 63 (N (I q3l)) (b7 (b4 q2e (F (I q2z))) (E (a9 (N (G q2Z)) By) a6) (F (H r4))) (c4 (O (H q2X)) (b7 (b4 q2e (G (I q2z))) (E (a8 3839 z9) (E (a8 3839 D8) (E (a8 3839 F3) (E gP (E Cg (E Gg a6)))))) rB)))))))))
lemma Pu:U aj1 eg 4:=a3 (N (I q2X)) eW
lemma Pv:U aj3 eg 5:=a3 (O (H q2O)) eZ
set_option maxHeartbeats 0 in
lemma rC:a7 ii rg se gk gj 0x25863923924 9 [] Nl eg=AC:=by decide +kernel
lemma Fb:U jz dw 4:=a3 (N (N (H q2O))) N6
lemma rD:a7 ja ac0 aa0 gk jh 0x862864 9 [] Nn ek=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rE:a7 aa2 31374704640 2439512064 vj gy 0x964921861 9 [] Nr en=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rF:a7 jo uc vm fw gp 0x259638a2 10 [63,fp,fm,fl] Nu dq=AC:=by decide +kernel
lemma Pw:U s4 dq 8:=a3 (N (N (G q2O))) Am
abbrev Mo:=m6 c9 ju Nv dq
abbrev qP:=B2 c9 ju lg fx gb
abbrev rU:List h5:=[⟨0,CC 0x8e39668e39259a5 (g2 Mo),Mo⟩]
set_option maxHeartbeats 0 in
lemma rG:rU.all (qP 14)=AC:=by decide +kernel
lemma Px:U ps dy 9:=a3 (F (I q2O)) Ge
abbrev Mp:=m6 c9 ju Nw dy
abbrev qQ:=B2 c9 ju lg fx gj
abbrev rV:List h5:=[⟨0,CC 0x24925963964 (g2 Mp),Mp⟩]
lemma rH:rV.all (qQ 14)=AC:=by decide +kernel
abbrev Mq:=m6 c9 ju Ny dv
abbrev qR:=B2 c9 ju lg fx gy
abbrev rW:List h5:=[⟨0,CC 0x8e4925965 (g2 Mq),Mq⟩]
lemma rI:rW.all (qR 14)=AC:=by decide +kernel
lemma Py:d4 3994575 8:=d9 (a3 (F (F q2P)) (b9 U1))
lemma rJ:a7 gn mm mj fv gb 0x8628a28a28e18a1 8 [] Oj a5=AC:=by decide +kernel
lemma Pz:d4 gn 8:=n8 (b4 q1B (F (F q2A))) (E Ic (E N7 (E Hz (E fH (E S8 (E G0 (E z9 (E J2 (E Gv (E T7 a6)))))))))) rJ
set_option maxHeartbeats 0 in
lemma rK:a7 gh kl kk gg gb 0x8a59659658e58e5 11 [63,ga,fp,fm,fl,ft,fu,fo,fr,fq] Ok a5=AC:=by decide +kernel
lemma wO:d4 gh 11:=d9 (i9 (c5 fm q4a (b7 (b4 q9v (G (G q2B))) (E Bd (E eM a6)) (G (G r4))) (c4 q48 (c5 ga q37 (b7 (b4 q9v (I (G q2B))) (E Fa a6) (I (G r4))) (c4 (O (N (F q2Y))) (c5 fl q4h (b7 (b4 q9v (H (I q2B))) (E Hy (E (a3 (O (N (G q2P))) Hx) a6)) (H (I r4))) (c4 (O (F q2Y)) (c5 63 q36 (b7 (b4 q9v (F (I q2B))) (E By (E Pq a6)) (F (I r4))) (c4 (N (N (H q2Y))) (c5 fr q3e (b7 (b4 q9v (G (I q2B))) (E fI a6) (G (I r4))) (c4 (O (N (H q2Y))) (c5 fo q1F (b7 (b4 q9v (I (I q2B))) (E Io a6) (I (I r4))) (c4 (O (H q2Y)) (c5 ft q1z (b7 (b4 q9v (O (H q2A))) (E Go a6) (H (H r5))) (c4 (I (I q2P)) (c5 fp q25 (b7 (b4 q9v (O (N (H q2A)))) (E Gs a6) (F (H r5))) (c4 (G (I q2P)) (c5 fu q27 (b7 (b4 q9v (N (N (H q2A)))) (E N4 a6) (G (H r5))) (c4 (F (I q2P)) (c5 fq q1O (b7 (b4 q9v (H (F q2A))) (E J1 a6) (I (H r5))) (c4 (H (I q2P)) (b7 (b4 q9v (G (F q2A))) (E (b9 n3) (E (b9 D7) (E (b9 (d9 (a3 (N (N (G q2P))) (b9 J2)))) (E (b9 Ay) (E (b9 N7) (E (b9 G0) (E (b9 Gt) (E (b9 dP) (E (b9 F3) (E (b9 Pz) a6)))))))))) rK))))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma rL:a7 ic ns nq gq ko 0x23923 10 [ga] Om ed=AC:=by decide +kernel
lemma Qa:d4 zq 8:=d9 (a3 (G (I q2Y)) (b9 U1))
lemma Qb:d4 ic 10:=d9 (i9 (c5 fr q3e (c5 ga (H (I q2Y)) (b7 (b4 q1J (I (F q2A))) (E (a9 q9o Ps) a6) (H (F r5))) (c4 q44 (c5 fp q4f (b7 (b4 q1J (H (G q2A))) (E (a9 q52 gY) (E (a8 3063 w4) (E (a9 q4e T0) a6))) rL) (c4 (N (N (G q2Y))) (c5 63 q4c (b7 (b4 q1J (F (G q2A))) (E C0 a6) (F (F r5))) (c4 (O (N (G q2Y))) (c5 fl q38 (b7 (b4 q1J (G (G q2A))) (E Jn a6) (G (F r5))) (c4 (O (G q2Y)) (c5 4032 q4b (b7 (b4 q1J (I (G q2A))) (E (a9 q1X jP) a6) (I (F r5))) (c4 (N (N (F q2Y))) (b7 (b4 q1J (H (I q2A))) a6 (H (G r5))))))))))))) (c4 q2c (c5 fq q1O (b7 (b4 q1J (F (I q2A))) (E (a3 (F (I q2Y)) Px) a6) (F (G r5))) (c4 (O (I q3m)) (c5 fs q1I (b7 (b4 q1J (G (I q2A))) (E Ik a6) (G (G r5))) (c4 (I (I q2Y)) (b7 (b4 q1J (I (I q2A))) (E (b9 E0) (E (b9 F9) (E (b9 Qa) a6))) (I (G r5))))))))))
lemma Af:d4 rq 6:=d9 (a3 (O (H q2Q)) (b9 F8))
set_option maxHeartbeats 0 in
lemma rM:a7 gr lr lp fy gb 0x9659669a18a28e1 12 [] Ow du=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rN:a7 ij nr re fw gy 0x8e38e28a0 9 [] Pg a5=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rO:a7 gr lr lp fy gb 0x8618a69a68a2965 12 [63,4032,ga,fp,fl,ft,fs,fu,fo,fq] Pi ds=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma rP:a7 gr lr lp fy nx ad6 12 [63,4032,ga,fp,fl,ft,fs,fu,fo,fr,fq] Pj a5=AC:=by decide +kernel
lemma yM:a4 gr a5 12 [fp]:=c5 63 q36 (b7 (b4 y0 (O (N (H q2C)))) (E By (E Pr a6)) (F (I r5))) (c4 (N (F q1C)) (c5 4032 q34 (b7 (b4 y0 (N (N (H q2C)))) (E Po (E hU a6)) (G (I r5))) (c4 (I (I q2Q)) (c5 ga q37 (b7 (b4 y0 (H (F q2C))) (E hD (E Fa a6)) (I (I r5))) (c4 (O (G q1L)) (c5 fo q1F (b7 (b4 y0 (F (F q2C))) (E Io a6) (O (H D2))) (c4 (G (I q2Q)) (c5 fl q4h (b7 (b4 y0 (I (F q2C))) (E fR (E (d7 (b4 q55 (G (F q2C))) (E Fb (E (a8 4063 U3) (E (a8 4063 F3) (E Ih a6)))) (N (H D2))) (E (a8 4063 Bl) (E (a3 (N (N (H q2Q))) Pw) (E Fb (E (a8 4063 D9) (E (a8 4063 n3) (E (a3 (H (F q2Q)) I7) a6)))))))) (O (F D2))) (c4 (F (I q2Q)) (c5 fq q1O (b7 (b4 y0 (H (G q2C))) (E O8 a6) (N (F D2))) (c4 (H (I q2Q)) (c5 fs q1I (b7 (b4 y0 (G (I q2C))) (E J3 a6) (N (N (I D2)))) (c4 (N (N (G q2Q))) (c5 fu q27 (b7 (b4 y0 (F (G q2C))) (E (d7 (O (N Jd)) (E Pt a6) (O (G D2))) a6) (N (G D2))) (c4 (O (N (G q2Q))) (c5 ft q1z (b7 (b4 y0 (F (I q2C))) (E Hm a6) (O (N (I D2)))) (c4 (O (G q2Q)) (c5 fr q3e (b7 (b4 y0 (I (G q2C))) (E (a8 3071 Cb) (E (a8 3071 Af) (E (a8 3071 U9) (E (a8 3071 (n8 (b4 q2e (G (G q2C))) (E (d9 (a3 (F (F q2Q)) (b9 Ir))) (E Cb (E Af (E z9 (E D9 (E F3 a6)))))) rN)) (E (a8 3071 w4) (E (a8 3071 z9) (E (a8 3071 F3) (E fK (E (a8 3071 (n8 (N (N Jd)) (E U1 (E Ib (E Ic (E w4 (E o7 (E F3 (E Ia (E Bv (E Bl a6))))))))) (O (I D2)))) (E (a8 3071 Qb) a6)))))))))) rO) (c4 (I (F q2Q)) (b7 (b4 y0 (H (I q2C))) (E (b9 D7) (E (b9 Qa) (E (b9 U1) (E (b9 Bl) (E (b9 Py) (E (b9 U9) (E (b9 J5) (E (b9 D9) (E (b9 J7) (E (b9 z9) (E (b9 o7) (E (b9 w4) (E (b9 fP) (E (b9 n3) (E (b9 Af) (E (b9 (d9 (a3 (G (F q2Q)) (b9 Ib)))) (E (b9 fZ) (E (b9 eQ) a6)))))))))))))))))) rP))))))))))))))))))))
abbrev Mr:=m6 c9 ju Pm (B 4095)
abbrev qS:=B2 c9 ju lg fx jv
abbrev Ez:List h5:=[⟨0,CC uv (g2 Mr),Mr⟩]
abbrev z7:=Ez.flatMap (fun s=>v9 c9 fx jv 13 (AC,s))
abbrev z6:=Eo c9 ju lg fx jv 13
set_option maxHeartbeats 0 in
lemma pS:(z7.take 3).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pT:((z7.drop 3).take 5).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pU:((z7.drop 8).take 1).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pV:((z7.drop 9).take 1).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pW:((z7.drop 10).take 6).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pX:((z7.drop 16).take 4).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pY:((z7.drop 20).take 6).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma pZ:((z7.drop 26).take 4).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qA:((z7.drop 30).take 9).all (z6)=AC:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qB:(z7.drop 39).all (z6)=AC:=by decide +kernel
lemma qL:z7.all (z6)=AC:=Js pS (G5 pT (G5 pU (G5 pV (G5 pW (G5 pX (G5 pY (G5 pZ (G5 qA qB))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rQ:Ez.all (qS 14)=AC:=Cw c9 ju lg fx jv 11 Ez (by decide +kernel) qL
abbrev pD:List ℕ:=[3823,3567,3951,3055,4015,2031,4079,3807,3551,3935,3039,3999,2015,4063,3835,3579,3963,3067,4027,2043,4091,3831,3575,3959,3063,4023,2039,4087,3837,3581,3965,3069,4029,2045,4093,3838,3582,3966,3070,4030,2046,4094,3839,3583,3967,3071,4031,2047,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pH:d6 c9 i3 lg fx 0 0 14 []=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nZ:(x0 fx 0 0 14 [] c9 (m6 c9 i3 [] a5)).all (fun s=>pD.any (fun m=>s.ws.map J.tt==B m))=AC:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oD:d4 c9 14:=oB pH i0 nZ (E (i1 i0 i2 (N (I q4F)) (a3 (O (I q4F)) jJ)) (E (i1 i0 i2 (N (F q20)) (a9 (O (G q20)) Gh)) (E (i1 i0 i2 (O (H q3w)) (d7 (b4 q4Y (G (H q2j))) (E (a9 (O (I q2E)) cM) (E (a9 q4n cI) (E (a9 q4n As) (E (a9 q4n cJ) (E (a9 q4n cK) (E (a3 (O (F q2E)) N5) (E (a3 (N (G q2E)) Ak) a6))))))) (F (H r9)))) (E (i1 i0 i2 (N (G q47)) cU) (E (i1 i0 i2 (O (G q3x)) cZ) (E (i1 i0 i2 (O (H q3y)) dB) (E (E2 (b4 q1Q (H (I q2m))) (E (a8 4079 Bi) (E (a8 4079 Bm) (E eL (E eM (E eH (E (a3 (N (H q3I)) eP) (E (a3 (O (F q3I)) eP) a6))))))) zQ) (E (i1 i0 i2 (O (G q3I)) (a3 (N (F q3I)) V2)) (E (i1 i0 i2 (N (G q3I)) bK) (E (i1 i0 i2 (O (I q3I)) cY) (E (i1 i0 i2 (O (F q3L)) (a9 q4H Id)) (E (i1 i0 i2 (N (F q3L)) V2) (E (i1 i0 i2 (N (G q3L)) fM) (E (E2 (b4 q1Q (I (I q2p))) (E (a8 4063 gE) (E fR (E Ie (E bU (E (a8 4063 Ii) (E Hy (E (a3 (O (F q3N)) Ao) (E (a3 (N (G q3N)) fT) (E (a3 (N (F q3b)) fV) (E (a3 (O (I q3b)) N6) (E Fv a6))))))))))) qm) (E (i1 i0 i2 (O (H q3R)) (a3 (N (I q1P)) Fq)) (E (i1 i0 i2 (N (H q3R)) Fq) (E (i1 i0 i2 (N (F q3R)) (a3 (O (F q3R)) P5)) (E (i1 i0 i2 (O (H q9s)) (d7 (N (H q4C)) (E (a9 q9o Ca) (E (a9 q9o O6) (E (a9 q9o O5) (E (a9 q9o U6) (E (a9 q1m (a3 (N (I q1U)) U5)) (E (a9 q1m (a3 (N (H q4d)) B7)) (E (a9 q1m U5) (E gO (E (a9 q9o Bz) (E gJ (E (a9 q1m gI) (E (a9 q9o U7) (E gH (E (a9 q9o (d7 (N (I q4B)) (E gM a6) (H (I q6)))) (E (a9 q9o (d7 (O (G q4B)) (E (a8 4091 Bi) (E gM a6)) (G (G q6)))) (E (a9 q9o (d7 (O (F q4B)) (E Iv (E Iw (E Br (E Is (E gK (E (a8 4091 Ix) (E (d7 (N (H q4B)) (E (a8 4091 Ix) (E O7 (E (a8 4091 Az) a6))) (F (G q6))) a6))))))) qp)) (E gN (E (a8 3067 gL) a6)))))))))))))))))) qt)) (E (i1 i0 i2 (O (F q9s)) (a3 (N (H q9s)) P5)) (E (i1 i0 i2 (O (F q1V)) gT) (E (E2 (b4 q1Q (F (I q2s))) (E (i9 (c5 fr q5a (b7 (b4 q4N (G (F q2q))) (E gJ a6) (F (H q7))) (c4 q2c (c5 fo q4k (b7 (b4 q4N (I (F q2q))) (E (a9 q9E gU) a6) (G (H q7))) (c4 (O (I q2x)) (c5 fs q5b (b7 (b4 q4N (H (G q2q))) (E (a3 (O (H q3S)) C0) a6) (I (H q7))) (c4 (N (G q2x)) (c5 fu q4l (b7 (b4 q4N (F (G q2q))) (E (a9 q3f (a3 (N (H q3S)) gU)) a6) (H (F q7))) (c4 (N (F q2x)) (c5 fq q56 (b7 (b4 q4N (G (G q2q))) (E Ft a6) (F (F q7))) (c4 (O (F q2x)) (b7 (b4 q4N (H (H q2r))) (E (a8 4091 Iy) (E Cc (E (a8 4091 J7) (E (a3 (O (F q3S)) G3) (E O6 (E O4 (E U6 (E Bz (E Is (E gV a6)))))))))) qz)))))))))))) (E hD (E (a8 4091 Bm) (E gV (E (a8 4091 hE) (E gK (E Bg (E hH (E Hs (E eD (E U8 (E z8 (E S7 (E eE (E gW (E (i9 (c5 fq q56 (b7 (b4 q2f (G (I q2r))) (E (d7 (N (I q4D)) (E (d7 (O (H q4D)) (E hP a6) (I (F q8))) (E (d7 (N (H q4D)) (E hP a6) (H (G q8))) (E (d7 (N (G q4D)) (E (a8 2043 (d9 (a3 (N (H q3h)) (b9 Gl)))) (E hQ (E (a9 q1M (d7 (N (F q4D)) (E z8 a6) (G (G q8)))) (E (a9 q1G (d7 (O (G q4D)) (E B7 a6) (I (G q8)))) a6)))) q14) (E (a9 q1G hJ) (E (a8 2043 hM) (E (a9 q1G T2) (E (a8 2043 Gw) (E (d7 (O (I q4D)) a6 (H (I q8))) (E hQ a6))))))))) q15) a6) (F (I q8))) (c4 q51 q8E))) (E (a8 4091 D9) (E (a3 (O (F q3W)) D6) (E (a8 4091 Iy) a6))))))))))))))))))) q18) (E (i1 i0 i2 (N (I q4m)) (a9 q2h V0)) (E (i1 i0 i2 (N (H q4o)) (a9 q1N V0)) (E (i1 i0 i2 (O (F q4o)) Jb) (E (i1 i0 i2 (N (F q4o)) (a9 q4e Id)) (E (i1 i0 i2 (O (G q4o)) (a9 (N (G q4o)) V0)) (E (i1 i0 i2 (O (I q4o)) (a9 q2g V0)) (E (i1 i0 i2 (N (I q4o)) V0) (E (i1 i0 i2 (N (I q3X)) (a9 (O (G q3h)) S6)) (E (i1 i0 i2 (O (H q3Y)) (a9 (N (H q3Y)) S6)) (E (i1 i0 i2 (O (F q3Y)) (a9 (N (F q3Y)) S6)) (E (i1 i0 i2 (O (G q3Y)) P5) (E (i1 i0 i2 (N (G q3Y)) (a9 (O q54) S6)) (E (i1 i0 i2 (N (I q3Y)) (a3 (O (I q3Y)) P5)) (E (i1 i0 i2 (O (H q3Z)) S6) (E (i1 i0 i2 (N (H q3Z)) Jk) (E (i1 i0 i2 (O (F q3Z)) (a9 q5e Gh)) (E (i1 i0 i2 (O (G q3Z)) (a3 (N (F q3Z)) Jb)) (E (i1 i0 i2 (N (G q3Z)) eU) (E (i1 i0 i2 (N (I q3Z)) (a3 (O (I q3Z)) V2)) (E (i1 i0 i2 (N (G q3k)) (a9 (O (I q3k)) Pp)) (E (E2 (b4 q1Q (F (G q2z))) (E (a8 4094 Ii) (E bV (E (i9 (c5 fr (N (I q3m)) fG (c4 q2c (c5 fq (N (G q3m)) (b7 (b4 q1B (F (F q2z))) (E (a9 (O (I q3k)) J1) a6) (H (I r3))) (c4 (O (I q3m)) (c5 ft (N (F q3m)) (b7 (b4 q1B (H (G q2z))) (E (a3 (O (F q3m)) Ch) a6) (G (I r3))) (c4 (O (G q3m)) (c5 fu (O (H q3m)) (b7 (b4 q1B (G (F q2z))) (E (a3 (N (I q3k)) Ci) a6) (F (I r3))) (c4 (N (H q3m)) (b7 (b4 q1B (I (F q2z))) (E Hq (E (a8 4094 Hz) (E (a8 4094 J2) (E (a8 4094 S8) (E (a8 4094 N7) (E (a8 4094 Gv) a6)))))) qY)))))))))) (E (a3 (N (H q3l)) Fw) (E Gp (E Pq (E (a3 (O (H q3l)) Aq) (E Pr a6)))))))) qZ) (E (E2 (b4 q1Q (I (F q2B))) (E Pw (E eG (E N4 (E bW (E Pt (E (a3 (O (I q2X)) fV) (E U2 (E bZ (E hW (E (i9 (c5 63 (N (I q3l)) (b7 (b4 q3n (O (H q2B))) (E (a3 (O (N (H q2O))) (d7 (b4 q23 (I (I q2z))) (E (a9 q1K P6) (E (a9 q22 cQ) (E (a8 3055 gS) (E Pu (E Pv (E (d7 (N (F q4E)) (E Pv (E Pu (E (a8 3055 J4) a6))) (G (H r4))) (E (a8 3055 J4) a6))))))) rC)) a6) (I (H r4))) (c4 q45 (c5 fl (N (G q2X)) (b7 (b4 q3n (N (N (H q2B)))) (E (a3 (O (F q2O)) (d7 (b4 q55 (O (N (H q2B)))) (E (a9 q4G Fb) (E (a9 q4G Ih) (E eK (E (a9 q2R Hl) a6)))) rD)) a6) (H (F r4))) (c4 (N q4U) (c5 fp (N (H q2X)) (b7 (b4 q3n (H (F q2B))) (E (d7 (O (I q4E)) (E (a9 (O q5f) J6) (E (a9 (O q5f) Ip) (E (d7 (N (G q4E)) (E (a9 q2h Cd) (E (a9 q2h T9) a6)) (G (F r4))) (E (a9 q2h T9) (E (a9 q2h Cd) (E (d7 (O (G q4E)) a6 (F (F r4))) a6)))))) rE) a6) (I (F r4))) (c4 (O (I q2b)) (c5 fm (O (N (G q2O))) (b7 (b4 q3n (F (F q2B))) (E (a9 (N q5f) cT) a6) (H (G r4))) (c4 (N (G q2b)) (b7 (b4 q3n (G (F q2B))) (E Ip (E J6 (E (a8 3839 Iq) (E Jh (E (a3 (O (G q2O)) m8) a6))))) rF)))))))))) a6)))))))))) rG) (E (i1 i0 i2 (H (I q2O)) Gh) (E (E2 (b4 q1Q (H (G q2B))) (E In (E eA (E (a8 3967 Bi) (E gX (E Ik (E Px (E hZ a6))))))) rH) (E (i1 i0 i2 (G (I q2O)) Id) (E (E2 (b4 q1Q (F (G q2B))) (E Hx (E O3 (E dY (E (d7 (N (I q4E)) (E Il (E (a3 (I (I q2O)) G4) (E (a3 (O (N (H q2P))) u7) (E (a3 (O (H q2P)) G4) (E (a3 (N (N (H q2P))) eJ) a6))))) (F (G r4))) (E Hm (E (a8 4031 hE) a6)))))) rI) (E (i1 i0 i2 (H (F q2P)) Pp) (E (E2 (b4 q1Q (I (I q2C))) (E (a8 4095 iA) (E (a8 4095 Au) (E (a8 4095 o7) (E (a8 4095 Bm) (E (a8 4095 G2) (E (a8 4095 D8) (E (a8 4095 Ii) (E (a8 4095 n3) (E (a8 4095 F3) (E (a8 4095 J2) (E (a8 4095 D7) (E (a8 4095 dZ) (E (a8 4095 (d9 (a3 (G (F q2P)) (b9 Au)))) (E (a8 4095 (d9 (a3 (I (F q2P)) (b9 Hh)))) (E (a8 4095 Py) (E (a8 4095 U0) (E (a8 4095 (d9 (a3 (O (G q2P)) (b9 Hh)))) (E (a8 4095 O1) (E (a8 4095 Bi) (E (a8 4095 gE) (E (a8 4095 wO) (E (a8 4095 (d9 (i9 (c5 fp q25 (b7 (b4 y0 (O (H q2C))) (E iK (E (a3 (O (N (H q2Q))) gD) (E (d7 (O Jd) (E T5 (E Gx (E (a8 4087 z9) (E (a8 4087 w4) (E (a8 4087 o7) (E (a8 4087 D4) (E Hu a6))))))) (H (I r5))) (E (a8 4087 U9) (E (a8 4087 Qb) (E (a8 4087 z9) (E (a8 4087 o7) (E Hu (E gZ (E (a8 4087 Af) a6)))))))))) rM) (c4 q35 yM))))) (E (a8 4095 Bc) (E (a8 4095 J7) (E (a8 4095 hM) (E (a8 4095 Ap) (E (a8 4095 D9) (E (a8 4095 dK) (E (a8 4095 Pz) a6))))))))))))))))))))))))))))) rQ) a6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Aa:List (Nat×Nat):=[(30,33),(31,34),(30,32),(1,4),(18,21),(19,22),(18,20),(5,29),(1,25),(2,24),(0,27),(4,28),(3,26),(6,9),(7,10),(6,8),(5,17),(4,13),(3,12),(2,15),(1,16),(0,14)]
abbrev E4:Nat:=16779793413
lemma Lg:E4≠0/\E4≠c9:=by decide +kernel
lemma mZ:A0 (Mg.map (fun p=>(E4:ℕ).testBit (6*p.1.val+p.2.val)))=E4:=by decide +kernel
lemma oL:m7 Aa c9=c9:=by decide +kernel
lemma nX:m7 Aa E4=i3&&&c9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nW:(P0 c9).image (m7 Aa)=P0 c9:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ep g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(16779793413:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j3 c9 (P0 c9) (h7 D1 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp pI i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:h7 D1 i=0
      . exact Or.inl hx0
      . by_cases hx1:h7 D1 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (oH Mj (Nat.le_of_not_lt h))
 have hfin:h7 (R8 C.gates D1) C.output=E4:=by
  rw [← mZ,h7,oO,List.map_map]
  congr 1;unfold D1;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=Y6 (nu2:=1) (oP E4 C.gates hF Lg.1 Lg.2 12 D1 (P0 c9) Mj qF hinv C.output hfin) hs (by rw [kQ];exact hN)
 have moved:=Kk Aa c9 E4 14 1 (P0 c9) hb
 rw [oL,nX,nW] at moved
 exact oD moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem qT (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (16779793413:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124940__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Es:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,9]⟩,⟨.or,[7,12]⟩,⟨.or,[1,12]⟩,⟨.or,[4,6]⟩,⟨.or,[6,14]⟩,⟨.or,[5,11]⟩,⟨.and,[13,17]⟩,⟨.or,[8,15]⟩,⟨.or,[18,19]⟩,⟨.or,[0,17]⟩,⟨.or,[12,21]⟩,⟨.or,[3,10]⟩,⟨.and,[16,23]⟩,⟨.and,[20,22]⟩,⟨.or,[24,25]⟩],26⟩
theorem qN:PEqualNP.MetaComplexity.FanInTwo Es:=by
 intro g hg
 simp only [Es,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124940__k15_aux
open PEqualNP.Outside.V_meta_124940__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124940__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16779793413 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16779793413 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Es, qN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => qT C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
